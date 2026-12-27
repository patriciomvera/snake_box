import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (lf 12685025453) (lf 8560262142083443753096) (lf 131407277777123)) (node (node (lf 1237015) (lf 3441009) (lf 1237015) (lf 1237015)) (lf 35737953542169) (lf 1080987069898670284) (lf 1024045)) (node (node (lf 12684861589) (lf 1736788) (lf 12684861589) (lf 12684861589)) (lf 139101174472877) (lf 136903761928345) (lf 206716307046456)) (node (node (lf 98967322140834) (lf 138553095848026) (lf 98967322140834) (lf 98967322140834)) (lf 1613893) (lf 53332690001951) (lf 141303419248833))) (node (node (node (lf 147339658756124) (lf 3375433) (lf 147339658756124) (lf 147339658756124)) (lf 12819226795) (lf 5436448837) (lf 66528037642343)) (node (node (lf 18143619768329) (lf 3359103) (lf 18143619768329) (lf 18143619768329)) (lf 136902151184553) (lf 186923151433748) (lf 132507192090855)) (node (node (lf 14966579355) (lf 126456320278586) (lf 14966579355) (lf 14966579355)) (lf 106115691405487) (lf 122610245001371) (lf 1040443)) (node (node (lf 89464347826477860678582308) (lf 139653681234026) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 47834058006599) (lf 140202833862863) (lf 3514795))) (node (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 6375989319) (lf 132506789404841)) (node (node (lf 7969822190145161560200) (lf 139648178307096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911276715) (lf 52232641372183) (lf 9372026984762366017742)) (node (node (lf 123708011454617) (lf 139650862661696) (lf 123708011454617) (lf 123708011454617)) (lf 11806208975238779568160) (lf 68725987057749) (lf 8523735135)) (node (lf 8560118009301034123428) (lf 127008023109831) (lf 53332689952801) (lf 3293455))) (node (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674337476628) (lf 53331750395977) (lf 130857656139978)) (node (node (lf 2214830107) (lf 1474612) (lf 2214830107) (lf 2214830107)) (lf 35738221977629) (lf 136903762043093) (lf 132506789224625)) (node (node (lf 12013887651) (lf 136353669906516) (lf 12013887651) (lf 12013887651)) (lf 7121298999747529801888) (lf 123709890928797) (lf 141304359002305)) (node (lf 129205167022243) (lf 128107132035271) (lf 9445746397716005191840) (lf 3211553)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 129206509478091) (lf 127008828350631)) (node (node (lf 1252017190694215698) (lf 3375481) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 66524279119897) (lf 14698586323) (lf 69826572574827)) (node (node (lf 1302559) (lf 1884262) (lf 1302559) (lf 1302559)) (lf 7084401006900703232156) (lf 9150593986187843141784) (lf 136904835801273)) (node (node (lf 56627600613411) (lf 131956428636256) (lf 56627600613411) (lf 56627600613411)) (lf 5704884293) (lf 69825364451415) (lf 9482770506746634698944))) (node (node (node (lf 13691617436) (lf 3490121) (lf 13691617436) (lf 13691617436)) (lf 16040583343) (lf 630853) (lf 8121098345)) (node (node (lf 88520954929301) (lf 98966247473176) (lf 88520954929301) (lf 88520954929301)) (lf 1116998273120764072) (lf 121510330785941) (lf 140203907735783)) (node (node (lf 8191210140627843104918) (lf 138550948364346) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117023) (lf 999920078253801626) (lf 13946306041454304903226)) (node (node (lf 101716168335525) (lf 138555109113976) (lf 101716168335525) (lf 101716168335525)) (lf 56630687948871) (lf 122610245099679) (lf 3211529))) (node (node (node (lf 10403111059) (lf 3490135) (lf 10403111059) (lf 10403111059)) (lf 864788446912544936) (lf 14966989007) (lf 136905372803273)) (node (node (lf 102815008792731) (lf 105564391079976) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844221098) (lf 1540282755446259734) (lf 9372026984762097385646)) (node (node (lf 1008911880453079192) (lf 126457259802696) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115691389105) (lf 105181121517887267174711324) (lf 1720444884026638398)) (node (lf 8560118009301034107016) (lf 1035945575865450695) (lf 12986944728738600452128) (lf 3227925))) (node (node (node (lf 117108257235091) (lf 3506533) (lf 117108257235091) (lf 117108257235091)) (lf 101716973740181) (lf 12396716465226540220488) (lf 1071985919098699946)) (node (node (lf 6241394717) (lf 116560312827956) (lf 6241394717) (lf 6241394717)) (lf 106115557187765) (lf 136903762043081) (lf 1153054011731607728)) (node (node (lf 2751766563) (lf 123159664394326) (lf 2751766563) (lf 2751766563)) (lf 9445602264933327044768) (lf 139103053717661) (lf 141304358904033)) (node (lf 1053944578930204834) (lf 128107132035269) (lf 15772475619) (lf 3162407)))) (node (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 120410416439491) (lf 1044962122311188646)) (node (node (lf 118208171532435) (lf 3473785) (lf 118208171532435) (lf 118208171532435)) (lf 66524279021593) (lf 14430134467) (lf 62129856897071)) (node (node (lf 4228112407) (lf 2064508) (lf 4228112407) (lf 4228112407)) (lf 9298023808193998979228) (lf 12765570287955624935450) (lf 136904768684216)) (node (node (lf 96218610196643) (lf 128658296356966) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 105785658223678075989245982) (lf 3187075))) (node (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 14832738507) (lf 8121032745)) (node (node (lf 101715631349909) (lf 116558433779736) (lf 101715631349909) (lf 101715631349909)) (lf 4228341787) (lf 121510330671253) (lf 140203907735727)) (node (node (lf 53330676293661) (lf 117660629778496) (lf 53330676293661) (lf 53330676293661)) (lf 1144019871287689390) (lf 53332555817045) (lf 8389369917)) (node (lf 128104447402121) (lf 118210990497987) (lf 140202699579551) (lf 3244301))) (node (node (node (lf 14161240211) (lf 3162463) (lf 14161240211) (lf 14161240211)) (lf 12148170915) (lf 16040714443) (lf 1117024664621465800)) (node (node (lf 102815008776339) (lf 119858042454056) (lf 102815008776339) (lf 102815008776339)) (lf 855786745484361882) (lf 999917878962176198) (lf 62129856716849)) (node (node (lf 2885984291) (lf 138551887888456) (lf 2885984291) (lf 2885984291)) (lf 141300197744801) (lf 123709890977949) (lf 140754603065566)) (node (lf 102816082665643) (lf 57729259987013) (lf 123710025179345) (lf 3326231))) (node (node (node (lf 99516339658901) (lf 3424615) (lf 99516339658901) (lf 99516339658901)) (lf 103915996881045) (lf 132505178595529) (lf 7584178221)) (node (node (lf 85837127663781805736280084) (lf 128654940913716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399665325) (lf 136904298930389) (lf 1859763)) (node (node (lf 3557105701) (lf 136353804124246) (lf 3557105701) (lf 3557105701)) (lf 13624713411) (lf 9298167940976408625308) (lf 141304224751841)) (node (lf 401453) (lf 128106595131529) (lf 15772442787) (lf 3424553)))) (node (node (node (node (lf 110512261243017) (lf 3162439) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 981897982156300482) (lf 7584161895)) (node (node (lf 117658348609682) (lf 3187075) (lf 117658348609682) (lf 117658348609682)) (lf 101716973658265) (lf 8043744303020015894674) (lf 61030076833839)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 69823350956091) (lf 121510733439179) (lf 1024091)) (node (node (lf 95668787273890) (lf 139653412798566) (lf 95668787273890) (lf 95668787273890)) (lf 116561924366530) (lf 123710025195679) (lf 3350935))) (node (node (node (lf 1204243) (lf 3391829) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 990906280989769924) (lf 62129453998121)) (node (node (lf 7969714099905612644488) (lf 128653061865496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105016045559963) (lf 972894631594852500) (lf 140203773485263)) (node (node (lf 123705863954585) (lf 128655746220096) (lf 123705863954585) (lf 123705863954585)) (lf 1581121) (lf 51133398294605) (lf 140754468700348)) (node (lf 128104447385737) (lf 127008023060679) (lf 9371954918371161129118) (lf 3162383))) (node (node (node (lf 46731190509587) (lf 3408225) (lf 46731190509587) (lf 46731190509587)) (lf 837768498751226002) (lf 8781650092566125297862) (lf 1117024664621220008)) (node (node (lf 837756402579759250) (lf 131952670539816) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311931) (lf 999917878962077846) (lf 132507192074417)) (node (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (lf 106115557105825) (lf 139103053766861) (lf 140203706269886)) (node (lf 129205167038635) (lf 12101532530700077006856) (lf 123709890961617) (lf 3244315))) (node (node (node (lf 810733705035423890) (lf 3309933) (lf 810733705035423890) (lf 810733705035423890)) (lf 846776247694688404) (lf 132506252353741) (lf 1024113)) (node (node (lf 14832345243) (lf 139650057355316) (lf 14832345243) (lf 14832345243)) (lf 139100906021021) (lf 136903762026649) (lf 25233924200)) (node (node (lf 99517145063587) (lf 126458467762266) (lf 99517145063587) (lf 99517145063587)) (lf 14161600707) (lf 69825498701915) (lf 141304224555201)) (node (lf 11879686315) (lf 7969930299079227113608) (lf 1892455) (lf 3309867))))) (node (node (node (node (node (lf 548899) (lf 3473717) (lf 548899) (lf 548899)) (lf 12684992677) (lf 12175328513094859710530) (lf 131407277777095)) (node (node (lf 47830433718291) (lf 3457393) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023605) (lf 1080987069898670280) (lf 13429788193594112835628)) (node (node (lf 14832345237) (lf 1753174) (lf 14832345237) (lf 14832345237)) (lf 139101174472861) (lf 9150593986187843240136) (lf 141303956185305)) (node (node (lf 98967590576290) (lf 139652607492186) (lf 98967590576290) (lf 98967590576290)) (lf 5704818755) (lf 69825498701903) (lf 9482770506747171700960))) (node (node (node (lf 1417373) (lf 3408201) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 6241787981) (lf 62129454243913)) (node (node (lf 10330428900450345598996) (lf 3383707) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136902151184537) (lf 186922681532436) (lf 140203907735787)) (node (node (lf 12819095703) (lf 128655343566906) (lf 12819095703) (lf 12819095703)) (lf 106115691405471) (lf 120410684874907) (lf 876635)) (node (node (lf 89464347826477860678582280) (lf 136355548954736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630151028807) (lf 140202833862815) (lf 3547567))) (node (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (lf 132503030833321) (lf 7449862223) (lf 136904835915977)) (node (node (lf 1269787) (lf 98967321215016) (lf 1269787) (lf 1269787)) (lf 105015911276699) (lf 188022797295686) (lf 9372026984762366017710)) (node (node (lf 864779649745649816) (lf 116561655005256) (lf 864779649745649816) (lf 864779649745649816)) (lf 11806208975238511067168) (lf 53332555767837) (lf 8523735103)) (node (lf 8560081976655523119240) (lf 963883583378350274) (lf 53332555735073) (lf 3326223))) (node (node (node (lf 10182836931263069331474) (lf 3539297) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1387139475112755220) (lf 62128917192781) (lf 130857656139946)) (node (node (lf 4093878299) (lf 102266661453876) (lf 4093878299) (lf 4093878299)) (lf 68723839311925) (lf 119311441764505) (lf 1153054011731804368)) (node (node (lf 15235113123) (lf 138552693194836) (lf 15235113123) (lf 15235113123)) (lf 9445602264933595545776) (lf 139103322218701) (lf 141304358969585)) (node (lf 837765199746654370) (lf 114912455614601) (lf 9445746397716005126304) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3309885) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 87421443301523) (lf 3408249) (lf 87421443301523) (lf 87421443301523)) (lf 35737953443865) (lf 14295916739) (lf 62129856929839)) (node (node (lf 2214846487) (lf 1917034) (lf 2214846487) (lf 2214846487)) (lf 9298023808194401697964) (lf 9150593986187708924056) (lf 140754200363224)) (node (node (lf 56628003282983) (lf 136354475212896) (lf 56628003282983) (lf 56628003282983)) (lf 112713432342723) (lf 52232909938719) (lf 9482770504547611443392))) (node (node (node (lf 385055) (lf 3539273) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 761933) (lf 7584161865)) (node (node (lf 84122774184073) (lf 1245208) (lf 84122774184073) (lf 84122774184073)) (lf 1116998273120764056) (lf 121510599237829) (lf 132507192058063)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (lf 140200551866543) (lf 990912328639266970) (lf 2072701)) (node (node (lf 128104447402149) (lf 139654620758136) (lf 128104447402149) (lf 128104447402149)) (lf 12027664488512367419458) (lf 140202699612367) (lf 3227913))) (node (node (node (lf 12013723795) (lf 3391835) (lf 12013723795) (lf 12013723795)) (lf 1080961229026328744) (lf 16040730831) (lf 136905372803241)) (node (node (lf 120407194837147) (lf 109962437656616) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221082) (lf 122610110881991) (lf 1974385)) (node (node (lf 1008911880453062808) (lf 128656283091016) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 141300197744825) (lf 123709890978005) (lf 141304358887647)) (node (lf 1400875) (lf 1035945575865442498) (lf 1585320401457250336) (lf 3211543))) (node (node (node (lf 99516339626131) (lf 3539301) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995749) (lf 12396716473473078771788) (lf 925803)) (node (node (lf 4093878293) (lf 117659824472116) (lf 4093878293) (lf 4093878293)) (lf 106115557187757) (lf 119311441666201) (lf 9445818464106941382832)) (node (node (lf 3557072931) (lf 126458199326806) (lf 3557072931) (lf 3557072931)) (lf 9445602263833815416992) (lf 9298167940976811344076) (lf 141304358904001)) (node (lf 1053944579064422562) (lf 114912455598217) (lf 15504007363) (lf 3227943)))) (node (node (node (node (lf 145138219417609) (lf 3440961) (lf 145138219417609) (lf 145138219417609)) (lf 7449468967) (lf 129206509461699) (lf 1071984270166769830)) (node (node (lf 86871620378770) (lf 3506553) (lf 86871620378770) (lf 86871620378770)) (lf 106115288703145) (lf 14430134419) (lf 69826572574799)) (node (node (lf 6375858207) (lf 2080894) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 122610379350227) (lf 1153058409375531192)) (node (node (lf 127004935774371) (lf 131956831289446) (lf 127004935774371) (lf 127004935774371)) (lf 954875284611965122) (lf 123710025195735) (lf 3195139))) (node (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 14027432133) (lf 7047028777)) (node (node (lf 119307817394325) (lf 117657945423896) (lf 119307817394325) (lf 119307817394325)) (lf 11584834534455803985946) (lf 990910679573217476) (lf 140203773485287)) (node (node (lf 53330676293657) (lf 119859653066816) (lf 53330676293657) (lf 53330676293657)) (lf 1144019871287689374) (lf 53332555817037) (lf 141304224522429)) (node (lf 128104984289445) (lf 127007083520195) (lf 9371954918371161194702) (lf 3260685))) (node (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 14966972615) (lf 1117024664621465768)) (node (node (lf 120407194820755) (lf 123156577386536) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 8191327264458147414166) (lf 7583965233)) (node (node (lf 1306066984232058915) (lf 139651399532616) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115557171377) (lf 121510733455565) (lf 140754603065534)) (node (lf 129204361732267) (lf 12101532530700077023300) (lf 141302345490649) (lf 3424537))) (node (node (node (lf 117108525703317) (lf 3457383) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163571364) (lf 132506252353743) (lf 1024107)) (node (node (lf 10805813403) (lf 131953475846196) (lf 10805813403) (lf 10805813403)) (lf 103916399665309) (lf 123709622493337) (lf 1728691)) (node (node (lf 3557138469) (lf 138552827412566) (lf 3557138469) (lf 3557138469)) (lf 14161584323) (lf 1826911) (lf 141304224751809)) (node (lf 4094009381) (lf 128107668971721) (lf 1053968771877191842) (lf 3457321)))) (node (node (node (node (lf 11275534473) (lf 3211591) (lf 11275534473) (lf 11275534473)) (lf 12819243183) (lf 1053955576194228418) (lf 8121032807)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (lf 136901614280873) (lf 1744981) (lf 69826438291535)) (node (node (lf 14966595743) (lf 117660227125306) (lf 14966595743) (lf 14966595743)) (lf 69823350956079) (lf 121510733439131) (lf 1024059)) (node (node (lf 126455515512999) (lf 131957099724906) (lf 126455515512999) (lf 126455515512999)) (lf 116561924391109) (lf 123710025162959) (lf 3416479))) (node (node (node (lf 1543675923) (lf 3424597) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 1695823) (lf 66527500509225)) (node (node (lf 7969822190145161576596) (lf 131951596797976) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399648939) (lf 990909030104334484) (lf 140203773485231)) (node (node (lf 123708011454623) (lf 131954281152576) (lf 123708011454623) (lf 123708011454623)) (lf 35738356260913) (lf 68725718605909) (lf 16980345020)) (node (lf 128105521225897) (lf 118211393151171) (lf 9371954918370892693662) (lf 3211535))) (node (node (node (lf 46732801122323) (lf 3440993) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 1712209) (lf 1925227)) (node (node (lf 981871590655615122) (lf 136350717116456) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 999917328870719638) (lf 141303419363537)) (node (node (lf 11476983971) (lf 126458065109076) (lf 11476983971) (lf 11476983971)) (lf 141300197728433) (lf 139103053766813) (lf 141304359002361)) (node (lf 102816082649251) (lf 119310502125765) (lf 141302345474265) (lf 3277083))) (node (node (node (lf 954848893111279762) (lf 3342701) (lf 954848893111279762) (lf 954848893111279762)) (lf 846777897163456660) (lf 132506252353737) (lf 925773)) (node (node (lf 10805813397) (lf 1523770) (lf 10805813397) (lf 10805813397)) (lf 106115557138605) (lf 136904298930377) (lf 206716307046456)) (node (node (lf 99517413499043) (lf 128657491050586) (lf 99517413499043) (lf 99517413499043)) (lf 15235342531) (lf 53332690034719) (lf 141303956250849)) (node (lf 11611234469) (lf 8560226109437932765320) (lf 1612349146718330950) (lf 3178801))))) (node (node (node (node (node (lf 141841429446674) (lf 3506485) (lf 141841429446674) (lf 141841429446674)) (lf 846773498580123812) (lf 113813212455107) (lf 131407277777063)) (node (node (lf 47830836387863) (lf 3482023) (lf 47830836387863) (lf 47830836387863)) (lf 31339638497305) (lf 1080987069898653896) (lf 1957999)) (node (node (lf 14832607389) (lf 1785946) (lf 14832607389) (lf 14832607389)) (lf 139100905971885) (lf 8265118743802991411352) (lf 141303956185273)) (node (node (lf 98967590600869) (lf 126458870415456) (lf 98967590600869) (lf 98967590600869)) (lf 46734412161093) (lf 69825498701855) (lf 9482770506747171700928))) (node (node (node (lf 1679517) (lf 3424585) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 663629) (lf 62129454243881)) (node (node (lf 10330428900450345598984) (lf 3441023) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614182553) (lf 1531274456545656852) (lf 132507192090831)) (node (node (lf 14966579351) (lf 131953878499386) (lf 14966579351) (lf 14966579351)) (lf 140200686117051) (lf 999920078253867210) (lf 876603)) (node (node (lf 89464347826477860678565896) (lf 138554572243056) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630687899719) (lf 122610245099727) (lf 3383707))) (node (node (node (lf 12013707411) (lf 3424599) (lf 12013707411) (lf 12013707411)) (lf 132504104607917) (lf 14027448523) (lf 136904835915945)) (node (node (lf 32437673631771) (lf 1376296) (lf 32437673631771) (lf 32437673631771)) (lf 105015911211163) (lf 188022797295638) (lf 8855513644349823500462)) (node (node (lf 1008894837821505688) (lf 117661166649416) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 11806208974138999439392) (lf 68725718556701) (lf 8523604031)) (node (lf 8560118005452542083208) (lf 1035941177416278210) (lf 1585320401457348688) (lf 3178773))) (node (node (node (lf 10182981046451145187346) (lf 3391845) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11363464596172608667668) (lf 62128917192777) (lf 130857655943338)) (node (node (lf 2214830101) (lf 105565196386356) (lf 2214830101) (lf 2214830101)) (lf 95509714830349899919622172) (lf 123709622509769) (lf 1153054011731804336)) (node (node (lf 8338730055520019054755) (lf 139652204838996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9445602264933595545760) (lf 139103322218653) (lf 141304358969569)) (node (lf 1053937981860438178) (lf 128107668906183) (lf 9445746397715736690848) (lf 3457315)))) (node (node (node (node (lf 13020446866) (lf 3277119) (lf 13020446866) (lf 13020446866)) (lf 4228259887) (lf 129206375243971) (lf 1071984270166999238)) (node (node (lf 118207768879251) (lf 3424633) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023593) (lf 14295916691) (lf 69826572574823)) (node (node (lf 4228128799) (lf 1966192) (lf 4228128799) (lf 4228128799)) (lf 9298023808194401697948) (lf 1794139) (lf 140754200363192)) (node (node (lf 56628003266595) (lf 138553498501216) (lf 56628003266595) (lf 56628003266595)) (lf 117111478853827) (lf 69825364418591) (lf 9482761497348356702400))) (node (node (node (lf 647215) (lf 3162443) (lf 647215) (lf 647215)) (lf 1450033) (lf 14027432139) (lf 7584161833)) (node (node (lf 119307280507029) (lf 102264782405656) (lf 119307280507029) (lf 119307280507029)) (lf 1116998273120665752) (lf 121510599237781) (lf 132507192058031)) (node (node (lf 53330676293663) (lf 109964048269376) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866527) (lf 999919527894007962) (lf 1024093)) (node (node (lf 101716168335497) (lf 139654889193596) (lf 101716168335497) (lf 101716168335497)) (lf 12027736546106405347394) (lf 140202699612319) (lf 3178765))) (node (node (node (lf 14161207443) (lf 3178845) (lf 14161207443) (lf 14161207443)) (lf 1080969475564880044) (lf 13893198023) (lf 132506789159081)) (node (node (lf 120407060603027) (lf 116559507521576) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844155546) (lf 122610110881943) (lf 7584211025)) (node (node (lf 1335331) (lf 131954818023496) (lf 1335331) (lf 1335331)) (lf 106115691323553) (lf 123709890977997) (lf 141304358887615)) (node (lf 32438613270563) (lf 1646665) (lf 1585320401323032608) (lf 3227927))) (node (node (node (lf 117108525670547) (lf 3359079) (lf 117108525670547) (lf 117108525670547)) (lf 99517816152213) (lf 114912858317001) (lf 8389533803)) (node (node (lf 6241361941) (lf 123157382692916) (lf 6241361941) (lf 6241361941)) (lf 106115557187741) (lf 136903762043033) (lf 1153054011328954544)) (node (node (lf 29140078370853) (lf 128657222615126) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 8265136760400524181660) (lf 141304358772929)) (node (lf 1417261) (lf 128107668906181) (lf 15504007331) (lf 3309863)))) (node (node (node (node (lf 145140366901257) (lf 3506497) (lf 145140366901257) (lf 145140366901257)) (lf 7449600047) (lf 129207314800843) (lf 1071983720075411622)) (node (node (lf 117657945956498) (lf 3539321) (lf 117657945956498) (lf 117657945956498)) (lf 106115288703129) (lf 14698569923) (lf 69826572574767)) (node (node (lf 10805829787) (lf 105565599039546) (lf 10805829787) (lf 10805829787)) (lf 35738356244527) (lf 122610379350219) (lf 1040509)) (node (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 112163609419970) (lf 123710025195727) (lf 3219847))) (node (node (node (lf 1695919) (lf 3342673) (lf 1695919) (lf 1695919)) (lf 11216124826914795126824) (lf 14832771277) (lf 66528037642313)) (node (node (lf 119309428007061) (lf 123155503644696) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559987) (lf 8117540287063797563540) (lf 131407411994831)) (node (node (lf 10625612834976808796184) (lf 123158187999296) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 1144019871287591070) (lf 68725987057755) (lf 17181941980)) (node (lf 101716168319113) (lf 118211393167559) (lf 8265145767599913156766) (lf 3293453))) (node (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 16040714439) (lf 1080992019110232232)) (node (node (lf 120409073901723) (lf 126455112319016) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026805) (lf 999917878962176150) (lf 13577312605488242360368)) (node (node (lf 11208532131) (lf 117661971955796) (lf 11208532131) (lf 11208532131)) (lf 106115557171361) (lf 139103053766869) (lf 140754602934462)) (node (lf 102815948431523) (lf 12101532526851584983048) (lf 123710025179297) (lf 3490073))) (node (node (node (lf 117110136316053) (lf 3506535) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163571348) (lf 123709085556937) (lf 876621)) (node (node (lf 10537361557) (lf 136351522422836) (lf 10537361557) (lf 10537361557)) (lf 139100906021045) (lf 136903762026697) (lf 15168323762)) (node (node (lf 10773132750418941878306) (lf 139652339056726) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 15235326147) (lf 53332690034775) (lf 141304224686305)) (node (lf 368677) (lf 128107132035209) (lf 565285) (lf 3522857)))) (node (node (node (node (lf 13423018121) (lf 3227975) (lf 13423018121) (lf 13423018121)) (lf 16040468655) (lf 1053962173398221003) (lf 7047274569)) (node (node (lf 18143619768341) (lf 3277179) (lf 18143619768341) (lf 18143619768341)) (lf 136901614280857) (lf 51132995510293) (lf 69826438291503)) (node (node (lf 10671579287) (lf 119859250413626) (lf 10671579287) (lf 10671579287)) (lf 69823350956063) (lf 121510733373595) (lf 1040491)) (node (node (lf 126455515504802) (lf 136355146301546) (lf 126455515504802) (lf 126455515504802)) (lf 1630279) (lf 140202833862871) (lf 3449251))) (node (node (node (lf 1812111379) (lf 3473749) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 5436465223) (lf 136905372803303)) (node (node (lf 7969822186296669536392) (lf 136349643374616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648923) (lf 990910679573102740) (lf 140203773452495)) (node (node (lf 106113677893785) (lf 136352327729216) (lf 106113677893785) (lf 106113677893785)) (lf 35738356162593) (lf 51133398294557) (lf 140754468700348)) (node (lf 128105521160329) (lf 127007486173379) (lf 1843297) (lf 3244303))) (node (node (node (lf 29139004497941) (lf 3473761) (lf 29139004497941) (lf 29139004497941)) (lf 31339638464533) (lf 53331750412361) (lf 131407411962059)) (node (node (lf 981886983818403986) (lf 138549740404776) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860085) (lf 123709622509781) (lf 141303419314385)) (node (node (lf 12013854883) (lf 128657088397396) (lf 12013854883) (lf 12013854883)) (lf 141300197728417) (lf 123709890928845) (lf 141304359002353)) (node (lf 129204361715875) (lf 128106595147973) (lf 9445746397716005191888) (lf 3490077))) (node (node (node (lf 954862087519248530) (lf 3285391) (lf 954862087519248530) (lf 954862087519248530)) (lf 1515577) (lf 1008921229322191048) (lf 925741)) (node (node (lf 12684894365) (lf 1572928) (lf 12684894365) (lf 12684894365)) (lf 106115557138589) (lf 123709622395033) (lf 25233924152)) (node (node (lf 99517413531813) (lf 131956025983066) (lf 99517413531813) (lf 99517413531813)) (lf 14161633475) (lf 53332690001999) (lf 141303956250817)) (node (lf 12684992683) (lf 8560262138234951729288) (lf 1612349146718330918) (lf 3375413))))) (node (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 120410416455883) (lf 128108608413863)) (node (node (lf 47830836371475) (lf 3252619) (lf 47830836371475) (lf 47830836371475)) (lf 66524279119913) (lf 14430150867) (lf 62129856929895)) (node (node (lf 8117414157133615939732) (lf 1835104) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971869) (lf 9150593986187843240088) (lf 141303956054201)) (node (node (lf 1368103) (lf 128657893703776) (lf 1368103) (lf 1368103)) (lf 5704851525) (lf 52232909938767) (lf 9482770506747171569856))) (node (node (node (lf 1679533) (lf 3457353) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 6241755205) (lf 66527500755017)) (node (node (lf 10330428900450345582600) (lf 92369177608216) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 864792845361676440) (lf 1531274456545656852) (lf 132507192090799)) (node (node (lf 14966841503) (lf 136351925076026) (lf 14966841503) (lf 14966841503)) (lf 140200686117039) (lf 999920078253867162) (lf 745531)) (node (node (lf 97318121824421) (lf 139654083887216) (lf 97318121824421) (lf 97318121824421)) (lf 56630687883331) (lf 140202699612375) (lf 3178761))) (node (node (node (lf 14161191059) (lf 3473751) (lf 14161191059) (lf 14161191059)) (lf 132504104607913) (lf 14027448519) (lf 128108608430249)) (node (node (lf 10404368998033204142098) (lf 102265856147496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 102816351084699) (lf 188022327394326) (lf 9372026984762365821102)) (node (node (lf 1008911880453079196) (lf 123158724870216) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 141300197744829) (lf 105181121531399715726917660) (lf 69826438225983)) (node (lf 8560118009301034123400) (lf 1035945575462789314) (lf 1585320401457348640) (lf 3195157))) (node (node (node (lf 99516071190675) (lf 3457381) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447603) (lf 12396644407632502292552) (lf 129207784521898)) (node (node (lf 4093911069) (lf 109963242962996) (lf 4093911069) (lf 4093911069)) (lf 95509714816837451367415836) (lf 136904298930391) (lf 1085498367650955440)) (node (node (lf 1351717) (lf 119861129461846) (lf 1351717) (lf 1351717)) (lf 9445602264933595480224) (lf 139103053717709) (lf 141304358969537)) (node (lf 1053944579064430763) (lf 119311039013061) (lf 9445746396616225063072) (lf 3227941)))) (node (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 129207314784459) (lf 1071984270166999206)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (lf 66524816023577) (lf 14698602707) (lf 62129856897103)) (node (node (lf 6375612447) (lf 2031736) (lf 6375612447) (lf 6375612447)) (lf 9298023808194401632412) (lf 6376104027) (lf 140754200232120)) (node (node (lf 1324083581899038754) (lf 139653010145376) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 117111747289283) (lf 105784551419033653416149022) (lf 3162371))) (node (node (node (lf 148439304618014) (lf 3195211) (lf 148439304618014) (lf 148439304618014)) (lf 62126769446959) (lf 13758980293) (lf 8121032777)) (node (node (lf 119307817394327) (lf 109961363914776) (lf 119307817394327) (lf 119307817394327)) (lf 1531963) (lf 119311307415701) (lf 140203907735759)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (lf 864796144299262110) (lf 1810525) (lf 1024061)) (node (lf 128105521160359) (lf 113812943986883) (lf 140202699579599) (lf 3195149))) (node (node (node (lf 12013756563) (lf 3342685) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 14966972619) (lf 136904835670185)) (node (node (lf 120409073885339) (lf 117659019165736) (lf 120409073885339) (lf 120409073885339)) (lf 846779546229620890) (lf 122609976533143) (lf 7584210993)) (node (node (lf 2617548835) (lf 136352864600136) (lf 2617548835) (lf 2617548835)) (lf 141300197744817) (lf 139103322218715) (lf 141304358756543)) (node (lf 10994736874783114616866) (lf 44535120453701) (lf 141302345490653) (lf 3277079))) (node (node (node (lf 117110136283283) (lf 3408231) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447573) (lf 123709085573321) (lf 7584178253)) (node (node (lf 6241624093) (lf 126455917625396) (lf 6241624093) (lf 6241624093)) (lf 139101174472891) (lf 123709622493385) (lf 1859795)) (node (node (lf 3020234789) (lf 131955757547606) (lf 3020234789) (lf 3020234789)) (lf 13356277955) (lf 9298167940976811344028) (lf 141304224751857)) (node (lf 3288703013) (lf 119310502109321) (lf 15772442819) (lf 3408169)))) (node (node (node (node (lf 145140367032329) (lf 3522881) (lf 145140367032329) (lf 145140367032329)) (lf 11879702699) (lf 129207314768067) (lf 1908841)) (node (node (lf 117658348617879) (lf 3162491) (lf 117658348617879) (lf 117658348617879)) (lf 136902151184565) (lf 14698569875) (lf 69826438324327)) (node (node (lf 10805829783) (lf 109963645616186) (lf 10805829783) (lf 10805829783)) (lf 35738356244511) (lf 122610379350171) (lf 1024107)) (node (node (lf 127005338427555) (lf 138553901154406) (lf 127005338427555) (lf 127005338427555)) (lf 116561655931074) (lf 140202833862875) (lf 3227907))) (node (node (node (lf 13825851550) (lf 3375445) (lf 13825851550) (lf 13825851550)) (lf 97318524526761) (lf 14832738501) (lf 66528037642281)) (node (node (lf 6789122479188201341064) (lf 126454038577176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559979) (lf 990910679573217428) (lf 131407411994799)) (node (node (lf 106113677910169) (lf 126456722931776) (lf 106113677910169) (lf 106113677910169)) (lf 1144019321196232862) (lf 53332555816989) (lf 17181941948)) (node (lf 128105521160357) (lf 127007486189767) (lf 9371954918371161194654) (lf 3326221))) (node (node (node (lf 29138736029715) (lf 3375457) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 16040845519) (lf 1117020816129196200)) (node (node (lf 120409073868947) (lf 128654135607336) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026797) (lf 972895731106496662) (lf 141303419363561)) (node (node (lf 11476967587) (lf 119860995244116) (lf 11476967587) (lf 11476967587)) (lf 141300197728441) (lf 121510733455517) (lf 1153061708313116862)) (node (lf 129204227498147) (lf 12101532530700077023240) (lf 141302345490641) (lf 3162395))) (node (node (node (lf 117110136348821) (lf 3178861) (lf 117110136348821) (lf 117110136348821)) (lf 828761849185206420) (lf 132505178579145) (lf 876589)) (node (node (lf 12684861595) (lf 138550545711156) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 119311307448473) (lf 2039929)) (node (node (lf 95119098552483) (lf 123159932829786) (lf 95119098552483) (lf 95119098552483)) (lf 13624729795) (lf 53332690034767) (lf 141304224686273)) (node (lf 499757) (lf 8560262142083443769540) (lf 195720049623076) (lf 3162411)))) (node (node (node (node (lf 13423149193) (lf 3342663) (lf 13423149193) (lf 13423149193)) (lf 11745452199) (lf 1679437) (lf 7047274537)) (node (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (lf 106115288604825) (lf 186923151433796) (lf 110621361574202983892762670)) (node (node (lf 12819095707) (lf 123157785346106) (lf 12819095707) (lf 12819095707)) (lf 11732417495893935505438) (lf 122610245066907) (lf 1040475)) (node (node (lf 1384489) (lf 138554169589866) (lf 1384489) (lf 1384489)) (lf 47833655337027) (lf 123710025162911) (lf 3482023))) (node (node (node (lf 1812127763) (lf 3490133) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 6376005711) (lf 132506789404873)) (node (node (lf 7969822190145161576584) (lf 138548666662936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399583387) (lf 1761367) (lf 140203773452463)) (node (node (lf 123708011454621) (lf 138551351017536) (lf 123708011454621) (lf 123708011454621)) (lf 11806208975238779568176) (lf 53332555767885) (lf 2089087)) (node (lf 6789194545579406164104) (lf 127008023044291) (lf 53332690051105) (lf 3260687))) (node (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674337476644) (lf 62128917192783) (lf 129207851638955)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 35738221977645) (lf 119311441764553) (lf 141303419314353)) (node (node (lf 15235080355) (lf 131955623329876) (lf 15235080355) (lf 15235080355)) (lf 141300197630113) (lf 139103322218709) (lf 141304359002337)) (node (lf 129205167055019) (lf 119311039013063) (lf 8302034753247350751392) (lf 3178785))) (node (node (node (lf 954862087519273109) (lf 3342703) (lf 954862087519273109) (lf 954862087519273109)) (lf 35737953542185) (lf 1080978823360118984) (lf 1024077)) (node (node (lf 14832378013) (lf 1638472) (lf 14832378013) (lf 14832378013)) (lf 139101174472885) (lf 136904298930329) (lf 206716307046456)) (node (node (lf 94569275629730) (lf 136354072559706) (lf 94569275629730) (lf 94569275629730)) (lf 8338874188302428700867) (lf 69825498701911) (lf 141303956119745)) (node (lf 11879686309) (lf 8560262142083443769480) (lf 1612345848116068390) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19825c5c80d10ad2e263648660970f093c1654b858d0e17ea5c1c3130ea52df602a8b7c95db2bb412f4b8180de09e25bfc2a900ea0ab25bec38109712dee41c86f496f305c42fb4b77947a20da5bac63516de1e7437c4b738772190c27483fe96e313a43884b6f88ca17125b6c8a510e3223c4384b6b82e2097c5308a3894ef29dc2504b698bd219825b3c28f0df920e600380090be51e6e3cd883893ff0e941c384c313fe127a5b2c37b06ea0fea446c28f02661bf42e3879d8f3a2232574cae909411e9642087a510ae171a5b1c1330b8d18ee148863a96c32034444463b8c761bfa5afc46516bb15d42e24b5b8d0a17ea5acc49701b12bf63178afd14712d5e169873a96ab0a6c3864b53883614b25a8c75d0e6d205e3ae87348f471e8c40b4b4f8c361be25a6c3a50bfd2d2e30b86f896931a5c2fe4b478eee1cf25a2c52f070212ea5a1c75b0e692d062aa87348f27226c3c94b3f82621ebe3d7802e90db21b459ec7a511121be202ec05d04c12cee02f84a296730a0c59bc2d504bd2cd6323860c8f5b1eb40104b3380be12823c8c2890df91e3e3c8878e96630e942614b2f8df2017c44987a109412cb602f8260953f123c54f482d913220b2186c371085e0e62185c30d00460c2a595c4890a4d2ca63bb8b278e6e2a4c53a4b258096024a53ac30314e92c8e3568b21832e183a58fcb1f0ac61cd258fc7350e6e159453a4b1d946e106257ac3c115e90e4e21b8392963710dc1cc4b13962618ac31688ca96331ab43754b178e6a1cdc18089f6962b0a1400880a69627253431988d896232c444a4863311a92c4630e861f11952c3e26a83df09b527de2ad89f6961b1abc23886ea96170a7c0a080be961313f42f24b0785fe09d2582c3b70c192c0e35e803694571ab45154b01848e0d8a57fc2830df92bf650c86f88f371e6c42c85c695f705e457cc19103892bde4528aaf0df1209e442882695eb1aac3064af38aea171a578ca6511152bbe14e870e94a7294c2fd4aed85a61cda575c6a314492116447884495d327fc261480d9146210218fc02f063e1efc43e880c95cf0c1439b4ae58c422b8e1d285fa95c3153c39c4adf8aaa1cea56ec293154d2a1e1498a8690a322644284adb849e0ba413947c38526091c1b04799805e1e643e14ad988ca172a56bc86d1146208256ac6f10cc52afe06b852c956f123c55b44a7957e129a569c839113e2162568c36f07892b3e17a873a959b035c16847f58f461fd23f8c88f0fe1294e529887495971a342fd4ac98d1a18642fe4ac78b5e2b1635e875095870ee43064a7d8ea629f43aa4ac1844a00da55fc83b0b9a1e763ce885a957b18f43854abb8ffe204255cc2970e1d1ffe44f87fe956f164c26a4865913e21923eac8610fa92ad655686fa956719243854ab1872212ca557c79d11191f5e44c87d6955b223444788129557193c5314aa9882e14aa553c24706d12a9617a82ca8fe71dd439a479f8f3e1fca551c55f15431d7c39a4a9f8b4a10542964a9d85de1cda54dc38f09652a663228a9785421c3254ac6a90ea52a4e2b387349523139c3bf870a951f13843884a8d89ce1d942ce85e509aa136424884470e160f841e24a8b8b52136a544c2f50e6d2a1e123836a950312245404a8594f2097a541c7730e6d2a062a5852694ff139c5214a7d8b6229ee358803694ef29dc41c4a798ffe29de3cd888b0df929d6180802894e71bfc4458a71913e1ffc13147a18f4220fa537c7730e1d29b6251886790ce221441e4a6b84c620fc534c8611009299e4118a65913e20e2531c29b0e21298650688029143228c4504a5f8bf6297651e888894b7169c26d4a59874617ea3f5c8870fd5295e3b0873494ab0ee45234a5387aa20a63d0882894a3157c39a44438752130c22185fa949f0a5c3be870c903b221c40e4a4d874a0f52525c5870752130a524c39d0bf5291e24384df09ad291637f8a17942e1ffa521c77b0e1529063b08a3f85fe1cda51ec8a310d928ee21b802894730e1c2fb42fd8eca13fc38742fb85fa0bec0144a3788621cd251ac48709c21352519c455144d28c635f8455006d28be0f08668945b064c322861094571aac01b4a298d4219a2513c229006d28963b1875094471bcc15e8526944307441664a1f865a2876195803694371abc3ae87509433219450bc89f111521ce4428872942b27ec2964a13865a16c43ac4a11829604a2504c7ad1411283e06b8526941b1e7c4334a0b870e127a4ffc9ff1081282633e8020940f16b4502c5ab006d280e2f486f49403016c25049ff8f4a20da4fec7a51082130a4ecc00502e627624fdc49713f3125400649f78ab200a24fac2f913e70bdc01449f184aa27be12b800c93db1d6c3aa49eb881e00a24f4c6bb0f771ae401b47af8f761e5601087950f5d279e113803693cb19ac4c3478f8f1e00124f1c5ef082e199a4f0c5ef13bf17c400649dd80b601844edc00513b300843c788990f59275e17b873a93ab10542d5852493a7093c17482ca93a30ee426849cf88220dfa4e6c005005e1e4c44d87ba93971eec01749c986ea0dc433049c78922124c00649c5832618424e1c6210df5270631486fa937f01d425c49bd921a24244ddc6210df126e614188fc936f23f44dac28d118926ce47e828311c126c64d889950c32268a4d8c61b0c52264a4d7c0f50051) (ReplayFast.packedGroup 6 0x11242414c8388a60f2a640c71712f531fe38e890a98fb048406c4c7b8ce6268263cc6790ce6266a63bc46500220f5a63ac5b308ae16e401881250d92180c26b4c7388ae1b24638c0310b7516de2f882510de916ce2db80330b6531be38d8715125531b624585ef0de931ae1c883f898d30e341fc4c67824a0262632c5eb0c19318e12886f502b209ca630c27504f609440bf4c5f918a0a2c4554c59843e00da5dec4b9020612ca58fc253091a1bd2565c7190e36247244cc00704a6226244fc60f0c2a0f9432c489d804a036244dc5150cc12266037889784ee09d4101817e910f122420b840f0a2a0e54259488589ea21f6321871090c309fc0b8825e90a7105c1bf484b82660a2c1a248498ef22c7a417c4911779203e30c8aca900f085c62c4021901e00823e8c80f0fa100be429802e8f6721f43d9479790fa1e5a002c88700091f9e44387e68f9b221c3e647c9910e1f223d5c8870f551fde44d882e8f8f226c3e347b791321eda3f4c8990fed1f9644c87e88fbb227c42547c1913e201a078c86101e11efe430884882a722140a94729913a1ca23dbc8970e51054e3f2815281e31f74078402f8f8200ba3d9c7bf005d00863db80208f631ec401047978f660082002c797000928be2f88a2e96d718cc5b54051809e01425a9c49716a531763bb8b1695cb1a1c5724c2b854a30aa60fc2a5183d2a961278aa4964717b45914a298bd228a2516c5ed1459309e0fd8c2698b71dcc54e4bdb885e2f6a62cc1f90499315e099828106813156082857118a7009c1884c51803202fa627c4150a49313620a8666989711b41fc4c49882a1982623c13d06d53116372844b0dd9310e20a85e90d6a1982620c41508b130fe1b78610911f00640604801911e200261ec121059530ee0ec82c88f731ee40174c3985de2d4261bc9f101a20b2a3dac02110a61ed2068c0d1001930d629a895698670ddc3304c318cda258a617c2470c9a1b923c9c79300092b5656a82c8985b077c1644c2b8c9e14043894c29808603d403e4c2782ae060a612c019016d308e297873a984305740ad82c8983f006428080be983b14043884c1b83f60b2260cc6850eb1210642086f8982f19cc4ae4c1583c20b225dcc2571771304e1d884d09823169c3ac4c0f891e1bd2606c11501e60512605c66b12b930261c0845b07f1301e12386e4980b257c33c896297ff104c1bf48a388ee1b9a420c889114621042624bfb8bd2198a5bdc21f0cc501460288b7a9033226440c4be3863223f2199c123024e28d2198c33300620cc2264c627074a1be45b084c897bf0f0c22384550dcd2eb62b48567005115962b1856500512c462bc888c836b06dc0da8400951b15f42e5843d098529f601280270611299e30d86fb11a329742ff459d84ee09cc080807a879f192c5aa41e797fe1d8c53e81e704361ac43b187510b3a2ffc5f98be30dd1099e1e785c483cf1d8c5ef81e70c961c3414d88e083cf2ffc01b85b1180a048c1338a3502322a3450f89010ec62fcc6028bfb17fe00dc2d88aeb102e2344588819b0de61bbc5a881050ada009c4e381e702ca059c4338a53870e23fa468c52f102d099e3b185b10ea21a140918a3515d62ffc50f8bfb180a2fcc5d684d509b613b41ce83c506f61bd45a882670e1a185c32587350a5e299c52988d10e46235a529c8ab11fe24041c3801114a5299e4ad8949116e23541c38011093e299c1ea4bfb97fe1d8c2d3848f0eaa1d4457586b1006e047c09185270a5a136c2ac8bfa980b2ffc3b186a917622af431e87530b62132c5f4cac10c252f7e5ff876316a22fa45ef8c038d623006195875297ff16bc50d4bfd847a1ac43754bf389d22aca5f4cbe90d621abc3518763102e2fcc2d3848f0ab21d5401b811f024614b426d8bfb86ee106a5f9c817020a1d8c5f486af0d621aa45f98027006e16c43aa811902462a3451a856c97e7205c0828be90d621abc12d830917e62fe62d8803697ef05c45fac38710cd2fce3b186af0d622fc63aa8bef865200da5f4c7630ea21d4c2d785b117c22fa45f6c32f17d7086c3724be98ec61d4c3a885af0b622f842ce864917c60cbc5f3c21b0dd12f9624384e1096d2f8e23e84350e692f86193803697bf00dc50f85b10ea92eb65d684da97bb002c5d5437d8a4e14a41be841a8f7322643dc4bdb86e2106a5ecc7590ea20c943c647cf805e02243df887d0f9d2cf659e884090cf127c43385f697af18641c383d314ce127a5eac75b0ea12f4e3b1870a97a3146437a4bcf83c2199a41dc88f10752f3620b866097971acc3a847d3911e1f4a5e4c77d15792f1e32f852c978b187c5bc4825911e20925c8c4df17212d6e1ce8b5a97871b5c3304bc18cbe0b425dfc04f01b12ef600483bf0126136a5adcb5b0cc12eee14f8360977301241654bb786260d0a5dac465176704cc2e64bb18eba1aa43a84baf874a211e26185fb10e6211a5d6c3c50012002c1bd8bab84b21bd25d4c38117412e9e36a8883910a220a5d2c3a5174711941e94ba18df22e7e578849e973b0e945cdcb6f1716130a5ccc2530de929a624384d0907f20fc53482608933001c00584988f7b1ef40174a5f94be1be25c9c63517262dba5cbc7770dd12e5609985c717271e74380485f90c2217a5c8c48713a12d4e00480d716a52e3e37984170a5a0b1c4f14b8d8de2)) (q (ReplayFast.packedGroup 6 0x83e0c5820f0bf9389e0b7816913b538960b882629c4705ac1314e2181de07dc3d64e1f89f632fa578caf109450b7e02f82de9487192c5214e1d8bd21adc6e84deb8d661d4a536c75d0ea50b7e1c38a6d1bd5099616f817304c9386e1d28e198aea130a2c5c0850b16131270bc45b07f511ce23986e2814704cc051472d8e5a2e8270ac75d0ea9384e2ba84c49c23150424f4e0f8ee61c32706c5251c17115c3304e098d7216ac3ac4e078eb21b5c3aa4e038422380a702c14f04bd380e105833e9c0310f423546d38da60d126ffc2f504f137f63bd8abc9bf708cc6fcc4650da905b616f816c83df07bc19f4df78eb61cda694c4e31a5137d66b180129be708a419a4df183be0cac1684d778ee235da680c2e11a0137be37e8aad955a0d026f6c6450e2120fe02f883f1665170e02f85c29bd705c43198a389bd3066430a4b6196c2131a6f3c5551bcb122425d4de385ca20263cb880896031ddc5804de1903a0eb2086c5810219377e19282ef0591377617482c89a0f0c5c68340e78686039c19f44238842108c24f40e981de0d0407480e5094103be07780eb0941376e27584d49bb32d5c19f4dd78576078a6eac5970ea9374e0b982df04bd37460ef86629b9f049c09082cc9b9b168450d4b6782660d044098aaf16cd2ae63bf8ab88b8705c42e182629b9713b46e4c2a50e1d2e161d28b849b5b0a0416a8dac822f030405e8117028d371e099879b1665371601a832e9b87183c30a8dc18c860f0a6dfc0611b7b0e241c189da9b77113c2954db9823e0cba2eac14b0286175408c87549b6f046c0a34db580ea09d26d9c3a7075227326d8c305060e00a251dc7370e6a0c141838a3a99ab0bdc66a4daf85f200a26d6c05f107e128a6d5c36f079536a616581fd05a1369e08a85de9b4b08cc31b86d49b47046c0a149d982d6276267cc5e919f1044e3ca81129b430a5456d4d9f823a024a6cec5eb1b3717b400641138882044c4e54d998c621bea6acc3911ab11586350860e8abb15842ae80289b2f135c2298ad09b2b159439a4d93808201e2528c77514a1364612286e89b1f1dd46bb4d8d80be1e4450bca1704c1362e31486f89b1318d437c400580b600126c3c66d13392cb61408b2c9b0b0f741b783949b0712242a584b69b0319ac4b64d7f86ee11341e1487190e22b8a6bec66b121535ee2cf859b006d35e658b8904870b0e141e94d778a9e1cd26bac54f0b261782233c4671ae7008441a4d718a9e1cea4e8c4e513a135be1458133068535b60c485fc9ad70dc46b4c42f0729359e33e87949acb0e941e94d638f561ec26a9cd5307a535862e2810f0b99357e2d28036873f0e7c2614d5d826203b42e34d5b8cd626826acc48709be12ca6abc4890aaa12da6aac7211225354e40688209aa319e44864d4f8502345a6a6c4ed0e21352e40d83aa90fb140443e4cc785aa331a6a4cc7d0a55351e5f28d3116551f8e3f185249a8b150c6a1c06109413506335899c996b171c2e2810b026a118c65a4d3f863234f616a8c569a7711945b780e90b9534e62f886f49a6f00441ea4d359a6214aa3f1c1210a551ece09a87b30fc534ce2e584230b8d34c607a804300f134be47e877712190b6e53a873a80bb0b6c02e4d2d80da041a695c42d08f90b6616c8133068130d62a08c348fbf1ee407287de9a53121c25c4d2781fe0302692c61f0bed29e653c82609a4700ec2624cb7996e172a01fc03f0989043608685c68faf1f5c3d64a45850e2912690c8f30d1a23ba68fc7b9139633dc53b849f07120e0c3d680590f25347631f8ac29a3715fc2624b1599ee2cca2e1c8050faa1e84401882700be00441c38a0b162a170c1ec4d1982b6078a5d4c52f1751345e16a8d0c9a2b20fc250420f841e084c0d04d1380b629da688c4e9197d343e2808cbe9a1b017c62b8abb04c1342e0068d098be2075c3314d0785aa34160968340846b19ec11a4d0385b63406030826099ff00441ec4cfd8cd6268a522c1710c62291412f4cfb80ca1f243de4cb1889e2f6a29cc539196133e6350860c99ef150c29f879494c329841314ce18a7e338265dc4ed197533d62988a0a95db1ffc5764cf38d06008443d4cf189c21c2a677c17116f933b609980a499d71924674c66b134d2df643287ff0bee2df41314ce7831606244e64ce58a663382671c6f9121d338623085c499bf08cc19f4cdd94ea1cf20b6c16d04bd336e119884a99b3241466bc579120d33565d6873499a7266c232894a99a32b4c24f4ccf93fa2222666c1050ad9332e02f8caa999311743d74cc7846609fc19f471385461c4a662c4550785330e4308a1715fd330627c8cba997f190c3854cbd995e23ea65dc2a30e1d32e633589a4946f28dc1bf84370e6932de09a8cb58f2e1f8a659c53f19630e2424f4caf8e4e2412656c9570aea2552655c53109411f7e3ef81348fef1fdc2014ca999520a3414188c29953232414388e4994f231414388e090c30b544304ca58e421c7c48e4589994a329c4bb858912d1329e2bc857f12cd32964c789750aea260a651c1d30cc932862d78bf8993f112422983fe993b118c22f87ae99370f9c1f686e68523231414888aa993319cc4854c978242036a64ac11b0289324e111822702c932460cb8614991f07843314c8d889e1982645c71b0e2e248a644c6311729321e0928096990b) (ReplayFast.packedGroup 6 0x49c2d08be09f471bcc0bd830504f13e8635f87529f3f0b3c08f80da85db0bb417580289f3b27d439d4f9b8cf225ca7ccc75d102e3e5e39b82f717593e5633989729f2709cc5bf82789f231dd47374f8f8dde1af43ac84530c293a6e243890283e707dc74d41ef83e607ba7c6c0db0052047c17b8f8b83aa0b227c4c457006d3e1e1628f449f0b09f413b8ca69f071a9435380369f031a9401b4f7f80d23b2a7bec61b0c6223527bdc98b0a6225fa719c2cf0592047c7194f7984be098c2fb80eb08521ec27bbc17303ee097a7bac63f0d563dce1db86129ee3155c2a980289edf1bcc245848d1edb09dc7b5c1790019270e14189c2818b1ec406287bc9ed3080c0c147e18b5a00da3e3c5e10bca10d423f41358926024a031c4a10b8e348c072809d026a018c3e387e09ae717146ae8d729ecf190c1fd83f70a02006a7b2c4d109b613ac0494f63892a00a44fb840b0a493d8617c82f7057200a44fb840f0a513d7e2288f5d891e14b452d85251eb703e45d14f598082024a7abc32b0592088c3ac4c3d824e30f27aac6f10c2231947a9c22703313d4625b84bb09de0e525b6c74916da17f2761c68d1d862b227a7c5530a55260e7a789ad0e32260a7a7c7150e3e26027a6c6670cc2088c0f14f4b812a04a2657ccaf0e6e0bd447d4f478cc23d1c3324caf8e6a38ac6574f498d46198433287531e8f17c47a2c22103c538ae2ac8e2a9e871dcc58b487590ea1efc2bf8b309e8311341bb84189e7f103c01485510196149a79ec25500193cee35f8758974704745d14f39824e047c2934f37819e0b3a79ac1d90cc53cce1da84d0991319346444f3180d2023405d4f2f9e5223ca796c0190a0d1f5e21487d69e571abc3a84f298cd623c2793c2390dd13c960c385fc9e4709141b54f218246014a78fc2a5111d3c760968c9c9e37064c0e24f1989ce134278bc45315813c562ca80369e27105c1e14f118ce623c2787c43108353c360b888c69e17048c1974f098a5a149407c80d89e0f008c2b84f058cf224925d1c04901b125de31583871745187e2fd861f0c32236229dcc3512b214ec4bb4f0383b60b22780c4350ae13bfe222842d09013bf6186852d0a4a03e421b85708147017c14080a29df704041884ef98442198a77bc5af1deb1ae43a84ef38d761d4a6a9c619074a0e1c2328d5316613bc611486c49ddf0f2c776c3fd07fe10cc1cc4eeb8436071a774c67912dd3b9e00c81c8991300640e346c38ce619e44b686a312dd170e14285c28d831cfc6aa4633851a32222b7c6c1006a1b0a2b5c56b004a15ba2e1c6330b853a9e3438ea690db189c4364b95851e2e520b6c27f02d9323622b8c8c970b188c5c24e698d5a39a2648c5ed19212f3e2f88bce9c631acc7184d19843e3462759c44d1d65375e0b08dd69c73055c71c4d9f8092367a65cccb9133d2c1658280369dcb1acc3314cfd99fa26725cfcb9f0e013b8e4d68d1b12e53b8617787389dbf095437a4b3f825a2cfa76ec4870de93b6e2bc85350b893b66532849e80af015c1314ed785060b8c5424ed580ea3b4e14c82769da30a4c1394ecf97ca010451a4ecd82ba0662404c15702fd0b9e40482e6949329241fc4ecb89ee12da52dc48f14b53b26003807c9d8f0a6427b8075111d21fe351876b064a1d4a34fc87f0d3d3b16177873a9bc710a46f14ec396da1d22760c63300220a2c099823308ca172c42d87f1104a06942fa8cfe9d7f0e245d04ebd885610942e64ebb8f52005275cc18502c93ade1468d989d6b07240e3815503053ace1bb83c49d63084c4e54eaf800e036258ac22f162927f61d289fd10413ab619a815b05a13aae24a86f4941f125c5074ea9882e1492753c623175d3a9630a860d035e1962751cd6713951b4e36985ca9b1b0a246c64ea186f60f1274fc37b07953a7617f873a9d3707c419f46cf8d9e3762572c6f9143328642fb486d90da2b9274cc0d7059d3a5e16e826080ff02d403f4e9580d21422749c0e51ae735cc2344e9186ea0e62747c0d70a553a361ba83949d1702fc0608041013136ae03a84b698670ffc6d584008fdb0f2c1bd8c32805f00bc3f6818e9d130bd412782c89ad327246b44e87849e09cc179c2f105e600a243fc79910fd3a1619586bb0eb13a0e09380369d03035401b4e7f8c8a298a73eca3d0bf539ee14d829d003539e600d83fa9ceb121c73a4e77892e16a406985269ceb13842594e73849e36d2738c0f301b539be39a85651cdb0bdc39b4e6b88f613bc2ee4e698c82399e0ca860e9ccb0ecc3084e638ec22b1c72e8e61806e16c472fc3290ea939763b08e5b8d7e0c9c3a94e599722295409280929caf1ddc12386ec9cab0944729c2530019394623d87810bcd1cb63ff8a6505060b8c5008a850e5a34044ec4dbb891236ec5954e4f80c2392c56984a09c9b118c29f8e2c9c9704c42a185c69c93040403c439387da0e4a58ac2310f5d099602f813304ca029c58a87a9002d391e08280f90599391627b80b89c871dcc5934dd783fa375a720c20104992d9e1478b669c7f03dc06c4e3d96a2205c71dc305175938e60fd81e29c6f0e1c5d04e3581f60d9a719c0f901b538c62f486149c5f09d413c829b02fd16362c6831d0e9138b62bf85c493b30e241c189d899cf389c1078ce69c5736c439b4e29898e11042624ce799ce272c0d081f10f29))) (q (q (ReplayFast.packedGroup 6 0x2c0038ab90dde0e6418680251a92149284acc6f0e4224a2849c92712323634456508d84523be255ccb6d21260fa41ee83ed00160e041cc830d212200948468027000e00dc06c82290a52198484a852b091e32442dd909f0c9e061455c8330a143426c4d6509fa13e1cec39a87750ef2194c0bc8a7ca13f059c84ec6172131426e33c89a6a1332b9483850978f021ba284ac00701b214a401b821b04521d3c37487352071424e0058396a11b4234848c127023e14a2846c007006e2b0406c82210a561bcc0b24ceb81ea03625b6c03316da00d46758336969b25d44cc8b4d12a533ae675848916da00cc00385ab0a4a36ec20380d901ea4234847c3ed096d42360058394a11723544908937198e23ba578caf10df1422605e80bf01f601f2843c985124224dc4778d3d116d4216492893b11e626246a788baa107257c4798b3b1175420624784d0a0ff0fb41ee84d0a0d72cc44b64ceb96da00d4019800b000e0e64186802501b20cdc5bfc5ab0a512db66758b6d00162dfc3248395085e40f45e78dbb057241aa83ec5f70ce641ee478907582e2235a5bfcceb1b760ae439d8b6d16fe41d42279079979e41a283bcca70df50d261a583490dd136d614a8db4a0eb2db46758dbb05722dfc2448525082a41aa839c71d133d41c64ce906f8ce626a25bfcdbb019e1224019800b0b5640f4203844d088a0e541f683f10c9a13445bf90638ed217725bfc029064a051c25b8b7f1d1634c40bd8e8699d72db40058ceb0c920e5a826cca90e0140ee4d589ad12ca418c4c74ceb96da095401a800b07320c341cb802708662f3c31f864d20e61bbc81e904d0b2a115c28f8ceb030a055c56782cf05d240ea675c03519d641aa832d06f11f141360058b6d061a40f430b8381072e18fc32690730dde2f3c8268529058a41d40b3906520e141d612a8035033531ee63d89aca07b16ac357903ca0e72f3c2958525057216ac835507195ca26a2836c99520da2352837c9ab11be41b60b88ae4a0d71cec834d065122140ee12487870dd12db65b68dbb05721cec81d844f208531e663c8b84a0bf0a6c7d44b8592a22e144d25057853609ca81dcb6d091236ec15c873b20761492822c9ad12e615fc4c6503f930a15fc4b54ec3934e25bc2bf89889d4f3a9c4ba4b85935a25cc4cf898d132e21d45c24ea792a6269c4d08ea7133133ae12a82b703352db6822903f04aa002c189861707320c341cb802708662f3c1f683f107ba190c327856f20be15cc82b86ef18f232e4567873b030a0adc0b2818719d62db476190678cd626425b6c99313361a5c5b64ceb99d60e5a0cdc19b02c9419638a8c7a9b0f361c4d150638a822e8282fcbcf0ade1162822d0451b760ae482f841520a941864b8857f1315417e8228dbb05721cec821505d8bda1bd2822d03f061a2f3c822905b8b2a40e482cc73b0e6a0bbc3c55057979e14ac15c90558e7640e2829c27304f20a6403d505192ba19ac4af4d819b0225ba827c66b117140fe2d5904d207d4116822904da096101c7ce504b8a52412615c873aa08f181c0b2503fa07e41142d584890a4a11443a85045861a410e5e79038a083222c671503f8b56002c3a6903b207b14942448399072e10cc1ee8458a077105481ccc79197140de4d190358cf226a2819c24f1a6140c62d48036a05f00a4816c40f0cc13cde1798f36a057047402480988dff186c37f85fc9d531254754469983161a642fe5029886610dc2f35027848e19040e34ed9870e3b626ffc24f1bfd33ae18683990cc210cc4d08ceb07fd40962448dbb17b614aa53cc4bb00aa29e2811c38b07f610b41bf4fc180520bec7e04f1b82f23c6a810c1d70ccd1bfe52e86fea03f10dc17d4b0988f62c2280ec6b30eb1406e37882768927124c04884daa0333a6c2718daaa02f138c8088075096e10dc5d68db1202b05f413d4df5826204cc6fa50138cd62432808c0751a513c7678e8342a01f2434806c6791221402e3368910a01319b44854cdf851a337a7eac3b91fa9401e3318c98a00b19cc4885003861a0fea800cca117213ffe64c89109ffb237445f89a518ee26327fdc9230cda2492536c6b114d93cce26f8f329ff312e45de80788b9f174c2e784b2982f305c4b14ff7847606fa7e5c03707763f2a7b9c6bd1ee53fd633689729fe73e6c4b74ff1877e00327f7c2e306813fb61df86149fd7115c0938a269fd31adc35a80369fcf1f9c3d84fe58d521dac3ab4fe3882e3d327f0c78d0ea92ad631b8ab51add38061ea8e0107b13f7e33c89969fbb071c0e281ff04993f6e35c87589fb317ac0064fd792a219cc4a5424b83fe092a7eac6470c253f4e22383c28abb13cc2ae84b69fa31af435f80369f9f007c28180bc9f9b007c05f4fcb9942124426d4fc9876a136279fc5991e7d3f1e353823d0dcd3f16128800c88471994330816303c50e1621183849f870ca43a94b6196c21be27e0c07104e93efe36f82049f7b14c453b49eb93d6149a7ddc489165627ae29280cf13d53ee624b800c9f6f0cfc55d825e97e71df45f94fb589c229a261dc2f718753ece4558fb1851e23f26d1c5e71b4617727d7c7250e4624727d6c4f50c922f4a71dc7371c761cd2668c531070e33445ae4fab8c86383a6b7c2331add3ea60bc8272998b183c66286109f4f1abc01b41dd83ba00da7d2c7510ea6) (ReplayFast.packedGroup 6 0x14b25cfcb9f12c944b622c80369f0343941c9837106de3ae436c8375024e41a48468f8113911b66195832d006e16ac357845887270d248968393086e1b6487b855521434284890c715122143de3268394a17f25b42bf8986989b049c87b46d98692439489685550db2122432990390bd2391236cc349225a15547b884b121ca10dc1c086170db20c8419182eb048a31341279120989b244489781d9189a42fa897d12f20e11b661a48437072a0fa41c9912d1ee21554258854b091243943c38be722620cd409180d5024e43dc89a86f50db244de12a8180a26b1bc42f8910a8db3076437a86630db20ad2898cf71049e0bcc890c78503f605ec8984e4593e21bd21c9c349225a152c87283250aae0cb40a3832b1ee215542588393086e0e046c2839507e20fa48409137040607ec89a864d2242093c13a82cf055a40ac7225137865a0cac3c29121226b40e4899c037188316ac35c8c40a263438416751218c2e1934488913103b21a8c8908664a263243c897c6f91116219483e50818b4e42023c2c24f0f0944b658d8348a2572f3c0064e6d858a14b2160ce6d13ed0ad616082b5040944a60ea800ca24f093c37a51258a2a198422b86c8872712ac1c9512384e609ec129807aa173125485c5121882a00da729c6f50b6e394a85cc009082e42e288fc5510051447609385a5158200dc11486149ff71c6c7fd511b8206041413c5119a1ae3554884cba1123143d60b2800c962f1d8458b4ab5851e2ad2872d0f50692439428a90e3024e0cdc0938a04a1cb0d2487291090aaa439a88bc6f9206d31360eb80370be2313288acd5511f544261a490e522124442889cb1f001944462aa910f92223c1638d8f04a21b16dc006510b80a60032884c34921ea10dc35189c90732155488251079952317c49e51059222440e38d88faa2031c6c49350ff955e1bec48750fd85f609d287ac34921ea15546c34be784522f9a87dc679131943e605c82a6a1ef00cc08f8bdb0a5943d61a48437061a2c6c7488009092a35a46c390f50a5932ee3b98cbaa1eb42b424a800b00121d3c39b90f39b622eaa876c869141a1e8444886f9093e2582872c30d1636125400490b99ad214b27f5c6171932368e4b18ba1135135a607c811f01b1286687890dd00191e161798278869342e48518d6921ca1e1486e83491432368c1c6800c9b4735ac7f54785a1ca42e485184891ad20d2450c8381006a08a4190832b0442423487690ef0de2035c2078d6b059e0fb41ee83e91efe0bcc25b8f5900da291c01485bb05ee368c3c28649201d1e1630b87850c9a244438a9064a1e3283c00650e594320d246b48a0f21c942e685c8d689fd73fac877c6610cca1bbc162852aa1db08a44e4800ca1d7323401b4c4fa1d2003424b8c4f006d43a608f800d092e149a872cea9001935a66b48a1906924394851833714320d2487290a31ad212244ea8036a1ab122429285271ad6425c8474d6994320d2487290a309120e0411490e3139235a4207800d07da12dc84b8b2b21aa439c16d8330a1cf425448950d580de086c1108617064e1d3c39a90d502ce060432790418bee219482050e5861a4244871803713f6149464684571d22009c7a350e38452328c7a350e181ae003286fca0f219e149286ec037089e3a3e24b8e8e9703094c5c04d379296235c4c8896d1a6e22e286dc6c111f5436626d84d109da367a86bc9270d8226aa86ac06f00da0c2c10280289a6f0e9469b50d3935642de38e899c9ffb3ff44a850a99aaa24aa1a4ca190692122485490b7204943463c386e90ca1433e1b8800ca1530d2485184891b0e1cec8128735212e0d1c6ab83ed1ad642a429250cd9e1a238a865c04100194326037800ca18f2f6c29250c586de0f0a861c29904e943061f4843308f942fe0c08204a17b203438e906b929641ac4c84de98c8a37a285dc2c30de90d261a490b9861a28644fd852b216f035c16190b1a16200324dcc9b9121d42c61ba86f4869328641a490b0a16b3554859c9230cd62492858c30d21220cdc1868037214f16ac4fd852486930d248538b17068e1cea853c30d143227ec2928349214e0cc2857ce3f0e7542b685687210e3a248a856c92b0e4a2682855c0f70e75429e3a7873486930c3450c89fb0a5614941a49038a12f010c6754d87991624a4392899e913b361c4d44349806222741f883ed13f6086c11480351d722db4374874f2152425c1a483510b76135c02490a71b3d42a63a78330a14f33ac060504b8cf23b0a44ec3970736002444e4eb987d210cc1cd4b6d87ba0dbc1cb4a1996da2864851803720963ae450c902505721cec5b690a3006e0cac8344eb996da28648518eb9006d429626583c2a147049c08f8b2aa13f193481c507389e216ea75cceb9209717c48464eb980622864244800b000e409406c8ceb004a423c1ca4c7b83b6059255cc32d006d286655c825516da002c1c08399061a0e5c0128027179e0fb41f88c7b024e00dc56081db1432193c3249039159e412c75c4a19824e00dc195832103b62b0412a80070c2e41e4567807d209605940b38185036e19348398099017a2864487909d9f661bea839c48f0b2614ac3c582b90e79412e377873b057214aa63dcbcf04aa412c294852501aa0b14377803715820cac0b28167213a192463d90730cf2352638e899a9573)) (q (ReplayFast.packedGroup 6 0x218447751d1a01e1d8c7038a7b8ea616b42d58a7aa1f743ec4c451cfa322256a8a7d14f12e5473648891cba32a24028e4c9a50a8226228c8d191132d471e13c8273053a01ea6eac7651ba947165d0892e9f4f1ac47d34fc584a63f125d2c99712e626944c68ba512a1470e390891e8dc31b841b44a5d8b2a177234bc69714ba2b8a8e0c4f31b5546fe4cf89871c2225728dec45307893b4617d8ed08d831b0449251bb809200328dcc21f040946de4898be311f52a2e2478a8aa36b24a448f8541123146c609291b0a0c341844d551b3823a136a8d8c11d0a5140268048910a35f1c8438a8928a35b138c6cf84da9c1b105470651ab83ba43d2705c4151c1546a647c82831281469e07b8bbea2df46942cc916f0a4d469620a85950a4943d633189e721e921b6436890e97b7149c29585ab17b5468e00e82ab037d46863ac91550a5135968c38036937b26f444888271aca24328cfc1f10da946764ac88ed167622d2436c8ff121a2424485886d1205359647f8907120611946b2519b855202da7e2cfc50551466647f8b311211359647f8d65121146562a089069287256c4aa8b311285461e3798c9313f538d60808e34a307452c8bd9183005145ee066800ca2c3017c578514f92d215044aa4da78d7600da606d18d006d299e1b18367053e303252bd14f22f6299c6d38489092e1cd439d8399072e3ae418682d3004a0fb41f8918722c2295c3c582ff06ae0d7403e80c11aaa424e84988e294af45ec6d38489232a125c0068a670732053420f873b16da453c15a83810c2e316452b865314fa067c12d918f921e24048c4890d1fcf2b9433e8fe702e9462657880ed1741461e6d384890732009c012830d092e1bbc8bd8a67232a1984333918f1e993fa601b8c910019369e8bd8a67229e3fa401987e317b6103c6b5873b14ea0fb41f48735230e1e2c2cc8da70a4d461e8bd8a671fd21f8c1868d6b07da355c02a803317b6103c39d82d307e236c430b85ad0a4e045408e8d3111c202fc13e9165921e285e50b86fa9fd33fa48c491149fd346548bd8a67229e185c7f4865107da0fc41ee91870e760e446ab873521aa0b4c16d8db1020215cc3c583090e9607f4331890f13c23dfc8b2518794ce0e6418680250a4a14ac8a28ba30ae6461c39d8a5705a6051c05c890f22cb1be444988950f46217c7d9890d120e23f4455916382661b4a7f4d19522f6299c8a782b51886458c8b2865921aa0fb41ee8fe918b216ea8cbc2ad112d46568a79193a026242a8b0c59922c146462a08984a31f03640ee84570a51463633082230ccd462e14488aaa3131a242cb8f890a4a149c1f683e9061a177c08a90d4a30f2c6c1cc830d004a009c29587e3174631f400384d718e616ec8c2c665006a078a8c1d16b006d46067b8917f8a2a00dc8bec6bb194545ee8a7900ea2f300dc8bbc6bb22eb452c006517382ee05928b8c721135945be01886c9229145b638d8924a2d71aec8b4c1d30cc5459e069800ca2cb191c62185e922c635ac1ca8f890cc23d3c35b8121006d316680e85e9188637ac2d6874b1c6231643314fe98bd2310c26885a9006e3fa4331861503a634628b1c5e918862c6c1cc830d004e199c3f181dd1e99458629485df022a03628afc6bf032a18528aec75922aa14928adc17d04e545662c98a68a2af26e479743938726409485884b6a2ab11445ed515383fa09e278ac5991e29454637784890e6a0c345e1514fa20a299c40b9114a29b432c26b514b8be2077433150218be240828a4c0cb01a6342a8a3c1d3006d342e6858028a28b1494858852a96d335ac32b86a116d1450e86484b6a27f25cc4cb8b3112a144f60b888c4a1cb40946ab90b18242425a850c9b911c12ade26e8ab69f1335ac1ca84370a4931360b888f694cf155458d46d9847e1ba2344c54b16350e4e29290d500662f6a1a4c951132e26a44b983a51f66299a15cc2b90d1a1a244c842b993261a5c4cd42b5a1ca42847c483490726155481c90e50572428424a837506920e4c7b884b11f1231341b783710016192c36c913d066a0bac15a913703020a5c13a42b586920e4c7b890e50572428424a83751f1231341b8836f0db244f419a82450016002415a90b0a27b192c10d86f5226e0ad236cc32b0db22814512844b006d0e4e87290a11f121254626837506e20ae41a48437073619243278495072644f489f9038a283165422c513f98b60bdc19a90bb226e1bd289ec9f72071428689e8349086e0ae489c90e51b0a0e641ca855507d244fc850509b8e2a426a55fcabf001944fe195832d2265357e6af8fb4a27b0d2421b82b9227244ec1cc5137849e44da89cc649072942ee110821b04090e4e24a8a0521750ae687283931f120d2415c91392277155481c4f8986ea0dc424a8667211a2724162852d024e3e2289cc349057244c6297838122613e062a78f80a263185c897d051174233f27c0c78b0e6d28161958a0485730e4c1ba837121ca0d247c08f71226a0e4c7c083491ee215541b78371092a43941c08c4d20d2125430b832b0db200dc37084490a5a0b1415c912e9f030e4c1ba837121ca0d247c089f7226244d60ec8666a2633e04872834913ee3ae41c9836f06e212541c08c4d18ba0bdc36c8617066a088410d912f840a41060b390409f0343941c9837106ea12547c090bba176) (q (ReplayFast.packedGroup 6 0x9542ee82b52086075416482f71ffd302e826888b10ca41f452e85f6967740e439d8c7d0bba0ad413b86051aca377c59d8cb10a56033c32887e320720bdc014839105de0afc16983f107da15bc329838120b2001c03e86170b2a164c01b8191205608ac0dd90890286302a6efcd650bba31f415a8bdb01aa377c823864d1ad640f401b86b103b6064411e822aa08f377c63e85dd1aca181413b82b50cae0fa4823881717b6033c12a8a070d62076c16486d9062208e4115815f0de91b66358876b0db1411e2ee82b522b9377e63e85dd17b6033c06a8d6504aa001c3028277056a0e0430b865107da0fc41ee9081167616ac2cb803703b60b24169903905ee377c0148147072201f4605d02b1e5e455c05c890f0df6222c5329083181636348274b3b84aa2cec821c5250a4e10bc06780289acb31f42ee90df19622dfa302cc7d056a18146218e1d1aca09540f09041806e3d3e06a82d096d318fc3208b689acb181463e85e90bba324e00682570de931ee2cc803696ff3a3c00646058bba31f4302863f1ad63a3c5bf4c5995ca19cc52e46058bba31f4302902501ae2dfe5a4800c96db114c22b8614969317b476f4b3b83aa0b2417b90388c0b177463e827707320e5c1868b6d004e191c74787e30a4a0614302800d20b609542f68c7b032e00da302c5ab0c0a1bc459d4605801a17b463d86051fd12cee79e86f48bbb31f42448497061a44ac2ee89db98fe244a2eec5dd09120e5c3248b432071177624b848f091231f413b83810c2e0e641cb8eb9061a2db40128027083e0fb41f88c590bba1cd439d82ef16fe205c8a8864d1f221b5c0c2800d029a2d2437c8889101a2cec06a85290ae62404484890315ca462457884c3098a07d401d83a713b52cee2448b49092e01f40a38b3a969342dc8324b3ba0ca2cec38e88f09677122424786f9112221cc4458a65111241b45a484591e9e020405c890115ca2cec0b888a696931bcc3778c7b030e2b945a4907496ff31f4244830d092e44ac62c865318fa17742448b6d061a3ae424b8277056a00345bf90590ade475c8a09079006e309c0d98c4d835608aa5bfc38104ee1bcc24b8c5918fa1774006873b05de12241cc802500fa0e5c1f6830d0dde0ad430b8aa116fe46840a382d10a3e1d643428c4d20820592626c6530c2e061c0d7888f121e1be4445889114ca21cc84185fd20cd1776244830d092e31f489582b518fa35942448399004e09dc1cb864d030a0fb40128b6d061a3ae41c086171f7231348eb85dc989b476452e907d10d21e8433991be94bb313446e45dd8de61bbc2ee83110f0229746494d658912410a62cc4890732009c5b6830d1d720e5c63e82770c7e191c0c291c90e7631646b290589f1f387401b4d65a3ae125c377800d1aca16548234c5989120e640138277072e191c0c28b6d061a125c63e82b518b23e3c00651c989120e5c31f9043861a125c8218c7ca38347244af5047a3821bcc377852908b20afc82351c18de61bbc302845702ca0afc2944f8f8de61bbc8d091c118423e3c63d51c18de61bbc5bf82d102ca147c30287588bbb475c37986ef0596308428f8c7b0bba1b5c8a050798de61bbc8ef4f4f8ae62034262896d0e3a25d269bc80d18374664481469780aa2bc2257c1e105a109de63e82b5049e476c13b843709623dc41798c1b0f0909de8ed848918fa093c34b8d3707da12bc3848d6b04ee1bd47478159001934de63e91db0912093c25b806f1a6e41740064d37a3b6122425b806f1b5631f415a91eb1ad60e547c48f4f20f234dc00650798b4a0f147b5cd9f09ad34de34b838118fa476c56784891b560ad425b91eb1f1215cc6b58bcf2072192c30b89fd920640144a5899113fa34da34bcc7d159e476c244869707da12bc6b58f891d1e41e47b5800d0912093c82e509982f23b4a7b5c24f0cae44ac7b586571da614242d39068a0f3476c244869707da31f42578f89072a10cc0138d6b0fc63a3c567824f0702185c8e0859520f247843208b69213205fc44b827905d20ab284cc5ed23c6059c84c51e58ce624e28f0d1ef0cb141e615a8c7d0d2e0fb46b58e8f159e19448f0907900191a5e63e8acf23b6122415a84b700ee01bc34b91e723ca19045b48ffea3cb476c24484b700ee0ad463e806f23ce35ac0068bcf23251a5e8ed8489096e01bc0068c7d23b6122415a8acf1b5612dc03b806f23ca10bc2928391003a195c3f191e923da2f3c81e85a50c2e326434b51e5849e47928f4c24f23d147be006824f0bda05e40c98c7aa3db093c0bc803703b6064411e82c904de06fa8f5c06f00ee479e12791e6a3d319448f3c39123cb0bcc01491290591476e58d91da816b09e405a82728d2f26a44d6899712e6267c4a886970df1478e2ca85d3192547862cb8e06a3bf00dc0c88c7aa3bb15044ae51a181aa16b48d051db98fa0c34747800d159e2f3c7ff4c93806e31ec64982190dd147662fb8ae521da25844d485411315410e821800ca3af03542cc852896ff0afc0ed91a116fe1f8263dcc7b006d35966b28fe8a0c7165c83151d58d4640ba8c2c661231a1b2263eca57222931c601a8c7080a3149429587e318e631f42dd8007230a01428e8c489228a12da663c90d118a331c47e4b89a31a38345c44a57a3a2295c3ad8b4116361cd28e8ca57056a47428e9c8d5126e) (ReplayFast.packedGroup 6 0x25cc4a8899715c62b5c5d243e98a26177421b8d8506e20ad470385551ee2122453383e9071a27bc81c80d51d0a44ca533cd6b1d1a14b44efc9df20710dc613b85130bba10dc6c28fb50a96299c2aa855709123f8463e800906e20dd41c6852d01b200cc8c28c789fc317745338555056a40e47b8903b03b2278a533c5dd0aaa299c8344f038f0a093c0fd8f0294cf09dc3248d6b0bba10dc746855514ce3dc213bc5dd0aaa144c21b82b504ee4224328838d18fa40e47b890651fc142be4b9895115c6265a7f0c54b0aaa3dc40ec91350a3a1a247f05089856a09dc2898e0684ef17742aa82b504ee19441c68c7d207640e2841c19122e5302e0e8912c84ef17742aa8f7104ee41a41ba837114cf44d4873427794ce17742aa8437056a0e0430b8c7d04ee43dc81d8c0aa0f714b48418da904ae433a81dcf7103b240ec832c6f10be243846d44a678bba15542a58f710912144c15a906506e20dd41c6852d0cae41a412289e3178607f453350658bba3dc421b82b518fa0bb44f882cb0592035c894503b9ee2199c28e89ee9abf0914176820496f3190c1cd4a7b8c920e6a289cb790bba145421b8a7b0a26169c2d28d5f2076190c7489185232540ee6af85dd086e0e6a6afc5dd0a2e0ad47b88d5f071a40ea6afc5dd0aaa2de42898a7b0a2a10dc6c28e8d20ca357a705d16d13491a2617682cc8a272de42ee8513086e1a2470589f70eb61cdc17b8a570012002c1ba90f2974f25bc4b48945119e24c45b7846504662e9c42e4e0b8d1216b42d58a7b0bba145421b8e0b1d22419401b4e0b94f61a242ee8f710b5a16ac28a803722fa40e25c2d13520711a2653d8b790bba145c21b852f056a0e0434489f70a9e15548578c7106ea0e6c3278643224a42d430b8aa510cf244c480871d20f6219a344ca7b16f2177421b868918e22e14748839b0c86449481c4b8594f640e434485dd1ee242bc1c68b79170a191400f8375096212ac53d8573056a278c70581d903fa07e42dd8125023602e4639903da35e269c4c789531282237c76088c098e70d9c3828360970b1a242ee8f71215e0e3453d861718e642245c28673207942be2ee8517056a40ea844c5dd0a2a272433281d918f91a2653d85dd0a2a1a241ba8f1520cb463481c503b93de31f253dcb79056a40ec3b18a7aa07717745bc84370c920e6c2aa90690bba2de421b8649073615547b89139215e278a793c71b123d27964f28988973f088c10f861496f317748448b79173e44c2510c2f714412de679385dd207627dc8448b9f0a2e10dc15a8b789e4f177481d854f13ee16ac2d6875d218200dc3588f2696f30e0430b839b0c9a42b417b8b8720ca31745bc50898bba155481dcfff173f42241ba800b0bba145421b852f056a0e0430b89e31c16463478a80370b5a046c85b903b1e9a008c0fe81f90ae2434c1c086170e6e1e2c1b0827d21ea2e7c4d550f5921e1c8488450d397861cda81dc5ad0a5e07644fb903b0e2a368a85bd0890bba14541ba918d1c1600dc2d6855513c63dc4857c1d921cd42262ee82b518fa10dc1cc85171ee227be84189ef1b51420e12a81d505a141f639d852b0fc61bd415e8e3ea06316948184d5f8b52357a83cd1dd130d410e4a588d711e2257416f88b8981b19cc4a845dd8bba0dc424a80092086303429587e3215d410e60685dd06ea0dc424a852b20861cea83ac8e902e223324f9c73b071e27ca839c8f112ba24e44c380a3117141b68af86589c1b38347df505b9112203489f5043857a1bd2781c2f30591383689b82c8992707446268204981b17741b883750c0a3ffa4fec44908ae1ba2302c4950fc6383460645dd8c0a177463e8c931e0627f42929043085e0bdc89c903893fb324c30289fd0e6a1d6c4ed5047921633a638e8ce8a07b26444d0894b12da261c15c887515c527f663e85dd192632c43f1860513fa16ac01b90391f171d8c60149fd992640e46498c7d04ee17743028f03196214ac06787e31d1e15cc1c086170c92192c31e9139072e009c188877d1f16169466089fc9f171df46608079096e2f948394f039926177463e82b50e763c0c86f904304aa3e2a781ccb11d1e1f8c83485ab001a095478180369927177463e903d1926283c292852713d6288c06a8203082a00342f891aa99270ad463e906d16fe0ad463e906d0bba2f04649503d98fa0ad460a90f1056a31f460a904716fd277e33382c70de9181630285dd18fa0ad44ef906d20ea416c81e5075856a31f430289df20da2dfc30282b518fa277c823906d979e1484257505b96fe2f0637885211781305612a8c14a08f14844f782caa07b411c21790470a4212bc4f782d103b2077c0148101001a40f486e504f93e20b2a823c52b057f0afc33344af84aa12ba81ec12500a535962d6825701ae37c486e49df8c0a177463e82b5141e149429389eb082a07646b281d901aa283c511820313be43d26efc6a30eb1359679e82c8967709243744605967618146ef8d650bba31f413b82b50c2e40f42b98cb10a561f8c7ff90470c9a0e5c39d8b2919aa0afc36b86df20b600dc2d2904f21a61be485e8888a09f26ac8d4904ea0b70644115504f8df622244068953133215cc5988974a08f3ffc63e8ddf04ee185c39d838105de41945bcd0b7209a222c432871d11e22de446b4c0b981641c281ecc7d1aca))))) (q (q (q (ReplayFast.packedGroup 6 0x43de62e893486330c4c18c891f049e2b3c61d89f6a1eb053c85e50b588d21732682c617079a341448348538bde214a682c89110e643cc4458a650afe160c2c290b51a0a1ef2879c18b0d3a17f2876c8950f4607ca869c963071210ac6d150c183b200a285fc9e3001942f6207854d087142de4fb89ea9adb103c21c4d05903a42ba2eec48909de1772173c79505ce34144e5484b83f620220f8c28d0b0a160c3a3831b1ada42d43de816f03e207dc3d581a51096005285ac5851a3d42be0018189075617fa7bcc1310b992c263c08141161121de143868310f21ed40308262800b05c414386fb111621942fb8429112221cc3cf820f112a1e8c3ff80050d3621dc18e81f30d0621e468087b490ef0a1c3dc88771eee1a0a002c171050e1bec44588650bee0e0c44888730ffe35b40b68f79000a098a0a1c0f30285429e6f284f71a6139ae2a58e6aa113137425950658762003281ec06f1bc936ce6d985fa9fd71c844714cdf921a231466f88fc9f831cec2078db089a7123c2c984e509a526fe27b8489137d3c1e26d83e509a92e6620b8834970b12245c2483593f620d25c2c077170920d65cc800c88d71e6441a83d507ae10842354f039ee22caa75cc41b1d1d3a6686e8a0e8a27144c8534e918b563caa706ce0d05953a0e16184110a59383628b8e069ba30b0439a4dad84ae366e24b86f498fb0c8c190803698f300cc19a4c73a17a1c7485f4c5784ae3a62605d08d1d052f165e781e102ca105433182270d912e167b884ba96f30ec41bf4b69892a149c29280cf081600a256bc0d7141e36a4165852d1ee223d408284310ae129ee11686d51219178e2f183f30bc10a5614a8fc094771a144f649ef8de60b424f6c89110e61c5485749df8d4e374247ac54d223d22f675984da90cf105435286608bbb152c259456f896612ec03a85088aa336a47b8451388220032255c411006d0fc60138f06856b2e1c167822103c909de1bf800c83d73644014414f8bba10dc089814f0a262de42aa863d056a07ac80e903883d7044c0a786430c8a007c2ee843716f2155c2448d6b0a2614b40f58ba3096212ac1ca800901b2045405c8d851f6a152c2aa8f710c7a0ad413b89e303fa07e4639903d1d8619e482242778c7a40e20f5c113029e177421b8b790912190c7468d6b0a2614b42aa863d13bd053e08985130bba14bc15a83810c2e053c80e8e0703d6155489741eb856a044c289814f203a1d648aa86010d7a1d547038f3b0bba10dc297827718fa00240058495006e07ac29680cb00520fc42a5838d0dea1e3432c824104b205f417d820487e3185c1c08c7884ef0fa458d848904ed0fa624a8277806e0354296414f8bba053c2aa82770a5e0e0430b911884ef17740a7855513ee044c21b852f0702185c1868e91073644d431f912e829f439c2ee8513056a053c2448f7113de053c24481130a2617747b8852d01ae09dc5c283751b3509de0a781130bba10dc15a8f7109623c0c1c0861716d219044878c5907d2267a0a7c5dd086e044c289830d1d220e6c1cc863f092a4192089c513056a154408989ed0aa2044c28982770bba10dc1cc849514f60c34296855b00123a440a780d90066461485a414f84ee177421b839b0732125408985510c9e0c344fb8e910a5e0e0430b91350dea093c433411384ee0c342ee84370732125428985510a5a27dc0f6854f0ab6002c004839b07e20fb4748852f0702185c2b78c0b1746036401881151476194c89789c913c607f40fc81fb0e6e1d84342819f15ae044c12d819d037e09f44878ad721da1a145e286ff0bee19ec0a7918e822701f405c811312c224f447a88bd1b5a249a089d109238a1be44458891112a29943ff88730f46467433d8bc50bf617f40c381bf04fa2e8447488b105aa2e5462b805d1c06044a5e2cba112b528ee1cd83810c2e1d743268a3b1789302e30b82f7226a2d44897456f84ee0c342ee84370732125428985510a5a156c0048e910a5e0e0430b856f01b200cc6059185225d302e13b830d0bba10dc1cc85510ade27dc74890ad13c607f4869456f84ee0c342ee84370732125428985510a5a27dc75c8e911b0a0ad417b913501aa302c329856f08b200dc11b8c92981709dc18685dd086e0e6424a85130aa214b406a89f705ee0e6c75c8d85056a19346058736978b43b45e28ba120ea17da5e2c99511b62f1447a4c0b8dae302c70645518bba10dc13b8399092a144c15a8feb0aa2375477e4551a11209dc2ee84371fd629ec1cc849500123a4418685131dfa14b42a880d9006646147ff508984ee177421b8feb14f60e6424a8e91061a144c832cefd0aa22e140144feb84ee177421b8399092a00241cd83ed1d720c34289852f0702185c77e852d0aa241947f580d9022a17943b48c799b4631e481b50658bba10dc13b8399092a144c77e8551061a14b4004839b07da3ae4748852f07023fac06c8033022a17948328bc32309419630b8fe120e13fae13b85dd086e3a441868399092a144c77e8551005244d429783811fd52f8e5f18912a077007c8cd4fe19b4631e638d9108974b1bcc28d8da895af268c5d0895e94cf0bcc12791c694af105c00649ef8a3a41ea1f4c71513410dc64ce8ba112b909de28985dd086e0ad41c086170aaa152c13b83711c0e1d643428d851f6a0fa452b838d1e0a) (ReplayFast.packedGroup 6 0x1cac3658d8f0df2224c42f8721120e1b5c48b8919070e2bf467090888daf1cd436b8ea9141e42f6647800c8f0f1be44458a650a5e1e1c82dc721122e282c48c4e01921e06ec7008004a07f0b54141833e9c0315cc70089af829e12242aa8b2b0a4a1cec75487351bca103c36b89af22920bdc84b4e018c2e19340a78e0120b6363c81f505b8c2e1be444888731116299432d872b0c9a1b2c6c7905b0e82241c5718955070e2bf46599089a3122bda82dc9450afe251a3c3c9f7217a1e1a700c573091e38042aa8b2b0a4a12cc6f2840f09c618cc6984e018ae61be44458a65091e196c39586cb0f0e1c8448b8919070e2bf4505918908562bde0fa8cf28f0f277c85b82f704860c860ec8e00837741a448790950c2e2bdc87a81bb000a193430b8715132e1be4448888910e620340899089227e0c8475b800d095e03548474321a0b61c540dd86170df2222440680050c9a43d44cb8113112221cc844913f1126217c18987490d0a4344647800d141e39dc86e83210f0e035c5078e771d1e2a7c86e840f17cf11f45f350d1931a19342978f710b8a090c0ec8d0908b6003437490d1068e315a844c48916b5416e87a81bb000a193408990890c2e1c5482d86f8a113152c2449088a1eb4464487447988f243d288cc65b000a193436586170e2a25444b19075870e2bf437c81f5111629945059189085633ca0ddc1bb121d380662b9074837706ec8344731891212ca178c2f102fa093c13945459c0a063a009c6730cfe1cc44a5895d070e15146c687950f5220cc0098e00a1e70034847c5f110ce423a0dbc103223606dc13a4fe3801617bc7f150f184a205e482950ed801a423e01b86a722952d6e2f7841716b60dfa83ac00d02ef05dc0eb8204837706ec84a4e8780260f626afc29f02820daa56bc71b12412afe38d89168bb7094c87642eb881e2f3a0ddc0050c9a06ec2ed82eb0e2a265a175c57316f227b40ec802705d617c40bb82551a1245cc6af90f285d715cc5bc89ed04860764013848913be003406b825715ae315c29682eb040610543c3847d17ce3c84034819d2345176e244857313be152c54091a5141e0354878800c8377185c002864d0ae606ec37c888b14ca224443985db157e27ac247871520892afe2b989df1d0e07840ef8fb920ea15c42078abea0eb040c067852d082a0034790c25715ae3c8401b4e878ae6277c83a8e870ae141d60678105059e315c79e4f379476103c33349df8bde105c43389df07d13c9601482f3020609ea743c40f0cca199c35286a71d021bbc2964a3b849e3cdc01445db87e23aa450785db1292256c8c88a0a8bb7076400685f104aa34248b986851e4906ee484814f0ae6001432686170bb606ec74388f51d52283c4f586ef091e1be400681e11476198a743ce870ae6076412189e320ea423c507800d0be205dc12a8d0902ca43ce342818721421bfa878c5f113be00da847c52f211d41d61769074a11f1c5484750bd8dde146489a508f92a238dc4b15075840a315c0bb800c8377053c74389ed05e600a40dd813f150d3a1e23c90bc8377423c0d981bb1d0d27b6178824320e9176e2b980050c9a185c36b85db11ea3aa450789eb0dde198c0f0800c8bb715cc0ec8d0913c6198c33286ef21e23acc2b985db09a21be43a089eca11f093c68282f320ea00a447a80cf1d520b3c0f0822121d20cd283ac1d91f7705f41024cdd83b234244f18cdc979b323c00685ef179939b673686649d6f123c06b825715ae2a7c1688e938b5234960ef8036991f17c46474ceb84ae2b5a34dc69b075217ea234c4690b890016002890e8b93272c234812d0b91337662b800c96f33dc47dd48c98bde105c5bc40058cae31fc00282e7224215540a7873b1bca040401482f7222901de7b88489170a01dc84748c3802a069218cca570cc10b9e20784770722154c21c416f96563aa481e8de5229233aa0b6c06900190016484816f18fe195c890814f2252185c6c78005119a234c37c888b14ca1c8465988c705ce230c0b68c5d119105b637c889310be222c3ff872b0cb61b2c72582831eee33ca002cd8f029e44a4395865b079a1b2c30b8721000a246417388e920ea0c641468eb7111621943ff825f02da3494170842919e50b9e6d88633049e32bc4fb86d703b244ac3324005920e196c36586f9111622444498a650ffe21cc42f8cb3000a0b9c29781690b8a1a6c21e85fa85cf1cac365863319ba32a44728f7702e221da0b4c52f13ee12842e385c503da3a4a002c6f9112221cc879888b14ca32cc449885f0f3e1cac32d828d000a392c1738743063a44642fd852f02d210f42e2512b8a3a0b3a894c40f08ee156421c4cdd8eee3372892c40f223f11dc21c51198c6623826d7c81d187636ba319cdb10e7505a63dc87a7051a14bc4fb85c70c6607b419e80151a3e05a40d251098dba0fe2876c04304f10b9e44488a10e4222543d1874921da1a6c17350f7842e1992682c2f3049e207616582c9019e43020b7cc7f0cae448448488c50c2e20740b786fa903b0a3462e88fc82df05bc480431998ba24ba0f8c89310be04cc75e416f8c2e224443990f3111621946c783cd0d9634140b78d25070607c487b857f0b0616143de881d07561d042fd41f19116224443988950f461e7c532872b0cb600140f981f1063223b2682cd8f1a09)) (q (ReplayFast.packedGroup 6 0x19341f8800502b22cec7f58025055a3c927f5c6dd0c9a006c1f8814f000a1a8c8ea85710dde17c42f7840f0cca3dac7038c1119063f1628383f898c319346d580051fd60fc47f186a32062040c0828c6120d6198c4048fc504f141ae37885f102fe446a818c3f11fc6475418786f10be205fc13c901f80ce00327f5c0051b5619341f881591fd62cee127911b07e21a8c2b8847718062cea7f5c64d1b560fc40ac824f000a1a8c88d91d50ae21bbc2f8840f0cca077c7b58f879c121f847034f6b8e9e3e1c2964f2f8b4e00340468f069b5700146b0c6a30b2e32d63b48750858b4524162832e938701cc76544e5996a1312269c6910d9a35844e5432183b2292485f42c180b62762002c0051225050e8a28de482273a743c54005800a243a028c4b70e6234c481240058226407c81880050ca2053c02883210286416485641438bba3cbc39d82d3028636341604321800a0144089901f2062185c29785551e5e050c59782c18e3a25720a1c71d117101460a79031000a1944160814306420094013840f20d635b423691850dde41640284321800a1944818901f0226053c16082db064241ac83a4321a0ea177439d82d313ea270a0a1c2c1029e044c81880050ca2123c0a182db081e35b429583e107e63daa0a1c0050ca240c4160811320ea053c24788c920d6164c272916f0a4e050c2ef83e109a50b06089901f2062001432986170a5e15542ac89f70df2222c53282c114ea2404190872111c62ccc456432183b2278c19042c18a9e1be444a87a311161554297878b058236ac7f5909312b224bc69f8918a12729945994f819dfe12042258660864309041904d7191c60a244564a4983b2315a4e1c72121250c0e7d986fe8227243c48481131afa3e02089cf81000a194c3289031138635c400c901f02260fcc27b83ed09d60c0c53a85591ad90c0e30b86f9111222444398ac9030e222c449885f101a1cec14f8339013614bc4fb81ed048205dc0df8c2713c6240c4808a65060615fc68d84a10b8e039465a4303801a315c8e14113800a194c3289031138635c408982ef14ea0c041818559081e053c21c83e108da461437780510a562e8c26b411394923e0400286530ca240c44e18d71053e006480f86170ab227dc12086f9112221cc5648113030e3bfc24081bf0896309c3324f81800a24326bac08d001935c614f80190a9e1de40a084fd0bc635d42cc8e8a938700148688cfd000a270c7c04d4989ee12ca4e1c00521a2352483380050ca213f46b88653203e43446a48019206219ac49c88f11386224443981130e4211d44fa89229ae300146b8878b0e6e40c26b8cd7120613b2e2448ecaa1a300148688f818f163e0439a9030a1bb080c10081bea1a3001432890d11f0240c40a7906b13ea436a524c73b2061044e30b868d02262922868d0310e763e0681889f71f020bdc86d50b5926e0a0c4774f81800a3e048184807900e08dc331866708a21b2283ac78b0e69407e81880050ca2194c80f82ff20ea0bfc00c873b05260bfc4fb817d048206ec1398251215f46e40ce50758e760a4c17f855513ee156c0be9122a03f40c4002901f2062153c83a873b05ea42b283ac0050ca241d48185089804a18ca83ac54f029e1cec2a78db120d711d46b6501f8f163fde715873489a7367c2694db5a02236d41c68e549b6b4044651901f1b6906460c88ff6a06340c448845478042213c2a35031800a354279bcfdf1325380607d80fd04e9304e6098e549b571c844564d8f915a1c6c45f4ce78dd234ac3324ce1945e0032651c4f71b5505660bf815902ae3cda639c7ad0f2a1ee4419812d216917263d6879519ce20643c788330b9216048574b7fa0420032002c00512252d6612a82ce95ef08841654a398a4e3e2436b49438a4a2d64294478783a20b2236bcd311bc91a9e180873c85771a9c65141bb852605f40df4005921e0aec0dd80050f0e42b432686170dae12242aa8b29029e2b3c39d82d30e3a24e44788879850629e236bc6f90d9615cc44486d71126217c406888b0e561c744ae906b15fa164c0fa88788f0f0aec3c390ac90f3261c67086831db221e42a187b48f0f06ec30b80050c9a0aec4a18a0f0f0e122459585251f22033c6b584b31bca2b3c03c86f909c631cc44447878c9a1b2c30b86d71f221be438e872b130e257457e81f50f0e150c29f8cf2928714bc2aa86f90f0f222c53286d70e3a282c4ae46d78e3a252a15dc90f1c0206ec00282bb0dad11e64fb85150a2e26ba15dc64d0c2e363c15d89490f0e053c32d872b0d96185c567847911de261437c888b11262194532885f1286256c594873b126e3794169828300aa285a4a1cce114710aee30b864d1b1e053c15d848916521cec39a8de505a61b740808d6d0c6600a417b8feb0e4229e414189148577196c395864d0d96185c15d8721122e41d448c42bb8c2e363c0a786f911162244444886514ca21cc4068af71286123c2d4908f16fe0aec353903096ff103c5ad8b7e85770aec6d790ef082e003486e81df13ea315a57bc479120e185c32d872b0d9632cc47f8a39941628e42a18af685771bc433182bb0e7511e63ba847920b727d439e4d8f8a5e27dc2aa85150a2e1be44458a6520b626be17b81d9226a1bc416746d79c0206ec36b80048f0f1c8449046d78c2e19344d787870cb6) (ReplayFast.packedGroup 6 0x1de03180050d4601dc7f541b9865606e203bc6a30ed201dc40488b11da6033c44c885291631a8c62a8ad51133077c5038e0690131da4195832d0e9e423c4ef8a1918aa003424b82570dea0bae37780d7178e315a035c00500d60baa1a4c87f00090bae031800506920bac4fb881685d7018c175868192221c6c86685db91c63b5c48a41618be2198c330816117a10bae03183490cae053c00282eb0eba44a44fb905a85d7018c1a480050d460bac76980cf1012176c2d58681000a20242ed85ad0b561a8c3a78d2510a7198c37882d09013423c19684ae85d7001435188f518aa0bac7f54681943e1d4a175c0050d461a04012840f05d6475433286ef0de23dac7064681800a00a406786811c0e176c196908e8d031d3c28a881d0de22f0a2edc0051c0e287c20a8a1486930014351814506921d7474887510ea616b42ed8515102d176e8718036869300140a286a31a12060418583491d221d443a985ad217600da1a4c0051ac20fc40a2830b0d4634240c08fbf03a6281c7548c4f1c0d051600280778d4607643318665082a287c5e08e0680c7018c0a78077028a09160118b84828b053c2448005028a009c20785531da6050a0a2c02913da2cec8824077829e018c00286a30cae0b9c2ee89bf00ee008c1a4876b036e0bec1228d91028a11c45f0836680ef01dc0144349800a018c32b814f05ce1a8c4e9868106921d4474885da8d030b9c24486a30976275481e816f228a16b420b90ec869300143518d09029e0d247048e070bb716b48bf43498cae26fc002874f21720034156889885b3169c3a8420f9e4a00a20dbc3290b5a1d5a031c00500c601ae351876b1d2201aa04bc49510a501ae3b58fc317c21d4a031c1b71b56001459d86171476018c0118fe3012e193437c8889112a20343d1834900d6001c1288179211e16b42ce8e0704fa0c4c463896312b224bc48c82d9116101ae006806b041d0d260118fe3167601c410782512131083e8bd800d13f6094c29380530ae6169c04084c5061e25ca04bc0050d46025c3318a3b00c6008c7f18809041e0d240038251055a16721a4c00d04a60d22107c657079a018c01180050d46025c331880914763f8c01281b71b562cec365861700e2176c128908f0b5a4524293848f1f0a381c18989011222472c48886fb11160c3c44a87a31126217c444880d112221cc3cf8a651fc217d4340820e8bb701c48bd89fb001a149c12985730b4e014c04086f91222222440684c5061f1c6c48d40979476018c0118fe3036e36ac00286a30dde1bc42f889d5061e1934006806b019a149c29580530b5a169c32f8037047a339c3a7822b035631cc04b430f861e00341a4c06b232d0c3e011817f0cae001430b80711e5e09e400680f70df2149c02988890ae6020440684c51205018e51d81b7029e00140318029081e35b436e8f4880c7185c0028b3b1b56018c51d81b70d4634242ed86ef0bde0c3c4ea864d02fa090c750850b21022d9c70385ad006e074c115818711f61c6c1a44b678626043401b90bb05a6231c4ac892f16ce22c2463c6f91116299446391951221231e50590928bb71a8c68485da861f195c1e6801b000a1a8c68481ed0c2e2cec6d586f9111628ec0db814f0d961bbc37885ef061e0c4c0068291213a0ab487f88911112224c44b88130f3e21cc40680430a4e169c48188c712010c3e0028e070ea6304464186dd1f8904362d690e880c728ec0db80051676018c08691d500520c3c37786f1081e4514861410d8d4634240be8c7310ce198c330916b03fa0432639c2990bde407c80d406392020014351814f036e195c89280291a1207b451d80630bb7219c331866122d607f40fd810d882e003424b85db006e16b429340638c2e00146d58b3b0cae1be444a87a31126217c444880d112221cc3cf888b14ca0f3412d86cb0dde1bc42f78f2f001a019c44b827d1206231c4888313232a381c2508ad71e4e04342b984430cfe13146b98062918f299442f8911232a3f842fa820f95ae3c9c47e84430cfe1c6c0748c73041e231a51dc1b7000a1a8c1278cdd004a008c0678d05147637c419690ef03c23a6452b4cdd836e001476989ed19b93b4e0a786a30052103c6b690ef0dba1d4a66ec1b7029e00143518657224a00a44e9c2f319b906de6d5800516761a8c0db83f10ed6274c769810501fe2a1c83586630cc214543ab8f450652423a769c3f11e4a15c24e9c3250eae145c4e94b3b8eba3fda0dbcdab000a06dc4b18b3b0cae1c6c76989189fd7300c3a981b99d222ae20dbcdab07e2001459d865703723b4c7f18feb020a40c412881b6a1272afc4a85031820a003412981b69fd70fc47f186170df2222c532852f0d4647542b886ef0de217c42078f471c0e304428b800d190e014c7c3c05509413b4e1278ed3020a06da769c3f10d4647542b886ef0be2103c33281df1f0e0cb47b58c619d2200da0dcc3f1053231847f18ed30206041407f827b02f206e406080b71aea140a769c3f11fc6475418786f10be2407c8614c61849e3184081810521853186127829907e21a8c8ea85710dde17c42f7840f086a1994630901f1da531860d981b90dd23dac7038c110b5a36dc2818e8a967736ac1f880050d4619346308b3b1fd6040c082906b0cc62024156827a9fd70fc400285711fd63c962078f489677))) (q (q (ReplayFast.packedGroup 6 0x18e43b8005162e001443b8b370026185c07286ef0eb206f40318175a05a18ca031c19f214206f424786ef0a1a1cfc395865b0df2222c5ad87c106261cec331908d03ba0b4c53e81cb03fa3d1408482b30052053406f88fd007b1be444587ff112a1e8c444880d112221cc5328b85067e07bc01e88ef11e623b447488eb02ea08bc659844300c500f637c88950f4607bc50b803d018e1f643ed87c90f2e10ac11a41dd8e76198c46381dd03fa078a0dec6ef0a321982072cb4b000a21dc59b80130ca2067c072820916ce3fdc00289f70ab21ccc0be814f1a121fa401984810fda025c006825304f209cc03381bd1f891fa60be875921760cba104cff720fe23247838c110b6e3c2c00680490a4e27dc399817d217503960028877166e185c072415185aa40fc0a882090565073e470888b0ffe23f459c89011a0227645d040e591161ffc850850d0e7e1cac32d8b5b112a1e8c3e087510eb20c4c0e7832f02123ce429789f702c242e4399800d007223f444587ff14ca2e140b380e511d217d424f40e5912a1e8c0f6888b0f8240fc16a822d0682285c10280e503960acc06387d90fb61f243cb82359d7e25640f88064839f0c4c1038bc10a4e030c47e8151970a23840f7903f05aa0d0450b82b301ca05440e787f90fd21ed43fd8234978327dc39990bb02ce23f45c2cb3911c12d9e7e0852496b71ffc532891f1232238c48a8729050632cc7bb8d010f2d2cde24485550a4e1a6475486dd0a4909de22a845104ed293601980310d8928ee0198dc4943314b48109166942b23d479f852493bf11547af49d387623d924dfc78d0ea1267e8468036918f1ae462448b19d16226608c8123017d21fe2478527023a3c1a149c29302f209ea43bc877122121e614990fc90ef004c6a847e78d8a1d62396c24106c11b7620791488d3343540c0467f8d620c9c3ab4677865a003433ac49719d5195e50980368bab205c5a889f70ab2080423e8fa70dd1172653c88e0870b10c429642c59656379408f909683d7281c358832b179a35940dcc2570aa106de11086650a2a1cd2062c75d10a5018e3f380c48027243c0098c5d036d004e03180050372004c8028e2b102d018e031890a80271cb400281b90baa018c30b80130c9a413444585c903d60b1429790050ce907ae2ea81b9002619342e483cd0e5a001410780630d96185c1c281ea8b93178c0024385a09a224c42f8889101a2244439879f11161ffc654867318b2265c49f8963131a23dc4b988dd21a60e0c33b86991c4a110c02d849d00c217220f5c617209a222c3ff8a650d9623c44c3895d11ae1b740b8872b102e32cc4fb81ed10ed004e39680050372083c03186cb0c2e143432b819f03d616f400985db181a19fc339896321a60e1c33b91890a8d004e4c888f112ba252c4b686f915fa0e1c1d2888b112205cc1b8918914ca209c1c280130a8d07ae00285d503d6178e40b89f705ee2d420f5c6170e5a1be4444880d112221cc44580050372083c031890b0bc6453c33981ea8e5b06e45a081b68aa3145c2a846dd933e23c449c895d0d021cb236cc009083507ae0f5898c8d0341e44cf467f8ce6258c4a883871b45178e2f18675933e23c449c872d12b9178e33989631db225422edc54f102d1756031849392160d2639288fa85b300cc01a86af065e1d5a162c47b0b2e178c83184fd1d22175401280f306f9083e24785a705b23a4470386b1006e01de2d38123023e01dc29641eb932e258c221867512a244fc1d28ae3070e19dc2c085ff042646243d741b9800a1d740dbc0631ffd051616a887880ef3c1c45e406b853e0da2031c0630692001435180630ed606dc0358489029e01dc0a289d50302165c0dc80370db20fcc25941b9800a1dac35186570372091c37441818912149c84b84ba828b00143b580770d4606dc2a585571ee207ac0dc847122fe06dc5f0875680c701ac1628b41028a0014031806b058a124c44c85ad0b2e16ac03b86a3029e176c3268037211e060418586050912003433f88c7041d19fe18586a321761d4a2edc65708fa1ba411e80368927001442982c580d6053c03180050d461d7436e814506161a0432b82c50b5616b43a7908f113218146b68037001a124c014806d1bc9124e36f88b103a63132162c1450dba01ac244814f000a1a8c1628ea90a4e35b443f42c5800a1d744888617000a018c0a7806b0eba1da436e81450d02195c0cf85530d463dc468489bf058a00cc0f686f9212622543d1889110e6209c2448f2715ae1c6c33f85db11c624545ad8283001a0f142fa8e0706263fbc2498df5149a246a162c4890d4600dc620841510ce0dec332852d058a38222edc71b0bb526fe0358f710c2e051403180050df2222c3ff875d061622c40b390a1220624fc4948b3711ed231e066806d096a041c27b81489163074c7df48998b5a16ac8c0487fa292425c6f24681800a1d7403181450c9a1a02404c6a316f23a140ec86651bbe105455c414580d6122400281451ee227ac6b2860513aa16b487641b990a616ac23e4077804a009c107406b800a1a8c0dc807700d6193440488530b5616b401b823d0dd2339c23e81d31e49214e35187509013001435181b90b2e1d42302c5ef082e18120dcc00500ee1d748824077800a21fc00286a300ee1d740dc875708f2205a0dcc75d0371) (ReplayFast.packedGroup 6 0x19242808bd293ff3c14395871b123624648da8c6f0ae616ac2d68763006e1ac43a9821b13fe245c32486e49ac30ac44874d25996619f43ca8cf71a85286616a8a18872712241c94d17800e345a682c5551a09187630e8ae299bb0efc66e4c638532318a3fdc6cb0ff5267e35985e91bd62b1c3a885b1133d1dd63ba8ae71b29302e35987650ea217a42d08c0b0ea509961408264943309fc50c4393872612ca68fc0d71e4134361408d0c9a2f3e3406e471399462382370c6e10e250ad612782b49a0b43943984ceb8a86393a16cc75d05b133762f5911c98e7049c8744c63890e405a62cc00b1ea92d762988b5c989f169c7ae4c138de6304a4e1c557138531362438db4988b1aec85e41bb848206ea3fdc5f90ff530366b28a0e89bb13748ac4bf7a1723aa2502c12714092f86128905e97af12347bf4bd1890e3cca5e6c4bf20312f1e2718f308d4f1ddc353467f8ed619fa398c5550e612d2e37791869687114c85242bd857a469a59cc1151ce12cde3ca87ad139606343c74a27853e3b9a000c67d000226ec44a87a31126217c444880d1122220c4458a651a4612742c084d31a3e0c5411788d38daa17041a14317862e04b46f748cf8b0222f609685c6831b1a440c685fc8e131a4470185fc8d3b0c6c34e87488563436c15889128bb70e7470b40f78e7603dc18444118dda311423e42b196961d6c7fb8b4b007a1d6c385841105621c3413e875506263d0c5a1852f0a9e1cdc16988bd054a140448688e11202176c4908709123d176e59b88d30bb6286446748d3944e24d22edca191672234a208cb4b0bb62d2c62e887f018a00f43ad870b0e1a09f43aa8313117a09f4152850111f624045e088e1118a104447f4bc18e4a24e245ec8fb11fa240447089071a2e22aa158c75105621d5477b86bb11792e163a887551d221ac445e4b778a023c7a118c2d50266017c1408d4f165a345418b83150ffa20143ff880d10be20445468345139608c467b4b6ba31a38e43334b67854a1c325adca3b0eb11c4e3bf84ff0e252d2e4888d51222a2bac6c348bd891e13a401b811f024622f429640f5808603d403d4943854a1c423ecd045127e371c45f45198e362442251c9210e36265a160c91311fe146448141e3886a1bb203bcc29016d00f601e87d900ee12245a085550e06128a03bc7d9222a018c3ec803d222a2f54342872b0c2e14340f1864f0c9601dc5a1852f12120b044a1470992361c2448b42c192020b044818b398e1223fa513c92d0e1224c24a1c96f129a257c1c38ae316ee127a384c3a508ca2f5a0f1c9430fb200f488a875b0eaa0c4c0f186550e12243439b82d3144e238428088fb167223f241fc83f11692ce662f8a19119a234c6a788a6944f00f43ec91150eb61c3c13e894303c61c243aa83130e6e0b4c4708a2712192cde8458abb23a5289e47e88c5143308cc0b88fb6935b42144af47098fb23d0c01e41e392861f6401e911517aa1d6c3aa82290c92079c0628c5d003e205c2ac855b065e3c2c08c811f03c601f44d6870921f126b638780b70a09078e004849703c614b24a1c7d9007a4454464c75b1c562d0a160c947058225a2463c8f912a62fdc46f48bb9ada18ca43fc76f1fed0a1614288aa80ef123c03b803c90ef08940ce486f934a1a344d6415f84a2318c37a815f21b91fee15c868713411fe6244854b09e212ca03bc3f50e061d54158875100ee3bdc51347ed870e254a160c38715c621bc33e867b058115360128027081e153450a89428fb324446a8803d1ffe2bac3ec89128dc31dec324864b003e0a8c0a084ff017e179474581230dc11fa60aa800c8fb70e8c3d743f5891e0fd426a47d9807a3ffc57590948f9304cc05345198afe27fa251c14f0965104616a8b6a8583299424f82c109450fd62688eb304690ac63a882b10ea90b0607685468563277c77842358a4a3d6c296420d93ee146481042099d52459c29341ef80c20b0201ec03d121d078e228841a839f15540c041519312257c49d88f3014622ea01ec013007a464a070c0330012104406c852c807b004c3298877000a00f4031c54f154100f643b8005162e001403186bb0d0a004c32888770c2e073c37786f3092a1224247849703c600f447d80e1021200340a681792112414c0a7863305a60c14720840f1ada14a4333845b07ea030c0e58d19037e241c13e86f91112203444888731106222c3e08a650566240448686d5233e083448189090886347a070c73b0c660c1c2078942807b185c002887700c61ae435d81cf0912123c0f186f91116125c24a8013033e196c395850d03de428401b800d0e76053408486850cb6143416988fd0df222543d18151056200f4070834083df1cfc5ad41e3892e12544fb851916fd073e00280630d0a004c328819f0cb621dc395873f0c2e14340e785271d521494061865d081e1bd40a7873b0c66013c1698e3f021221fc00690a1029a1bec44581e316b6428432d88fd02a3238437d888b0ffe22543d1889110e61f0450b815112020c5402d89091b66240a0f1d0a70e61073e031887713ee073c30b86f9112221cc00286b90d76053c3428617006e078c04b839d0bf624220f1ce530cba28620e7c8770aaa14bc002865b0e561cfc30b850d0df2222c5328b5b214224044708a01039d07764458a6501cb24044708b331155)) (q (ReplayFast.packedGroup 6 0x1f4c06a8675095e00323e9c03100663642107c7711ba105660ac887f0b4e1f4c3b1820f170a1c2a3e9c15910fe169c15887d31c1a056443f85a705621f4c5268e17806e36566229038949b00cc509832d1b2a2932706cd772071380e11f86e480ff095c06b803700a62bdc080807e9bf306740e34df7806600c406a800d07d20794218868890ff21fc88a4af795ee0b3a6f8c6ed0dc60874124487f922621fc67091209a73095469c4ddfa3ca24fa596c3ff07fa10cc24049598a82244245ac91f12b224d445a88ed05aa2cb26a6c2a51a9922ee2fb8381117521fe43f91149bb31c8448a4dc583ca0b326d1c52d1e1e149a6cdc52508b215642424d6187fa0dd4776487f90fe464a673c73b087227d2051c8e111fa241c05188aa97a741f454bc73b081627d243fd09b10fd278624784d11d66149243fc159122221fc6e886f113c2035c44b8a9f059e3a4c1754a6789d22326327870a912f1ccc4fa840f1d1d21fe24786f508f3095412b800d0c0a11e45c747079b8a44d20accce702b10c863be864b152d05665e9815912050ad6423803682b30c8415a887f02b23ffa15ac1590dee05a419082b50e0e40e241ccb6900191c1e17a8df6856b056481c82b50dee05a4190824f05ea2b3c003855b13ee05ec8e342b582b240e40ac86f702d20c8412782f51ac220e42f9837b11920ad406a80cf238e212c0bf8e89004e0c4c56787370a5e414419a8907006a1204383889700aa128441b88a1122615fc5334707920e414473d87070e0a24241ff82c091931bdc0b488c90641358637b81690642093c6cd86f702d20c8417a81591ac20ad4567851b224d299e15c8748856b093c15a82cf004e008c4258a669ac31bdc0b488c985ea093c6ef905682b31bdc0b481590fc20c840ac887f178905660ac83210dee05a44648da282b31bdc0b4832102b217bc2f88a49178b44844894a4985ea3764524800c82b31bdc0b48321049e35845e286f702d20c846b0817902f605626b0c6f702d20c8412786f51ac23ee26efc17d1bb327dc56746778b5a19da6e2c51d059936d63118df89ab714bc6ec4823988a38244114d539b520792369c73b05a61b4a675c465162a1b5263bc3a70bf52d361d28c76928720ec07248478b5a0cb43aa48239b2a00da190c8e1064223f22a1c543025f04bc2e3433d914a220442d833d0b950c86481832112111fee09685ca8fe30c6c33e8c9c867b1d2419e86d48643241c6ef89011b8a36d437b816912860c842bf868d19d6354c3f888468643208c1e683208fe3231413f82330fe10c8639582af0a1a237c13f82330fe2204c42d88810ff6196c5a6857d0b020c8434889cb0cf619f43668cf70b833de43ca4321846609fc30c86d50b820d141a182d306261cec60a832113ed2d36675867b0cfa1ede3db87ac8fe305c430c883b0fe220047128d25034a017c75d49439202377c6e289431be2356c411c61912a6354c6f7857d0b02208c4108a65147a34945a68eb10c3937c641288ff1bdf0e944bb49439202377c6e289431226356e2bf868d1bdd1fee3fd8d5b0afe37be675884692870f344a1819f04ca22aa6efcce7121937166da86f702d21f4e3ad8dd084cb20ec3e9880104c936d6673900e9b6700dc6d5c32d1b29368e6bb8a1f1b2a00dc622cc4504ae035c6f849438a02193c4a14d95806216b406a8675095e00346c8c41707d1311635d81df188a17bc20b86689aef16ac70484150d7235ce51789fb1cd9211e30c88470752216c4528e4d0d3a16347514ce78dee05a46738ce18ede3742352c4150d4a35846704d6d84ae30f46d48efb00a5339e4888ce71acb1c544894d618bde3aaa60ec649183907be0f7825e99cf1bdc0b487e19f161d8c74887e10ec63e2c5f6cab90ea92f4e7a1900e92d323ec6bb82b10b2e25a20bac8a702e907160e481c504320672453c51522fa27da0b4c90f114e05a24ffc77d0dc5229e4538f4321cd229e7a1900f114e0ac20b4c8fb02d235544ff875b1fee23824ffd00f13fe146443f872111f127fe4ff887f11c127fe15885ad0b561d8c4ff891119321a8c3a9832f1707086c1108ce693ff1d8c3248d870d462fb43a9416982d2243a0dbc1b714d919b60a084ff1d1505a66b081690b2e19b44958d77235d19b60b48d770a3105a64848d6102d223ec3368f4312d31c6c8b8466d8b5a16ac4b489ff124a00dc3b383270ea61aec7a189230cda24a250cc3271de527fe7a1851892d323ec62e8518914f16ac2d6883f806e1ff619385d58ec61ac43a9416991f605a46aa411b8a0200643278c9f0b76049408d8c1e82d335840b4890113fe15cc2d585ad0baa240c47e89110eb624343fe8037118a2864189866b0ea61aec48547fd9856241c6a988fe8bab05a4480890311fa24344558231120d05a647d8d551ac227fc48081691aca16ac2d687630ffa1d8c2ea47fd806e1ac43a9821b0442339c6c341698ec616b42d58573170623f43b182d512d220fc2828bd30e1e192c13e88a702d21ff4686c80d166125a64b48037116629b41898d0c907f1d8c324870d04fa0f346b6816985aa1b2c45387fd100a20343d0885f09860ea439a852f107e32cc0b448a785aa2cb443088a69adb1d8c6b687350d4627dc12186e49adb1c944854b83931a24fc45f803705aa34343588b8296cf1dbc3258b669acb) (q (ReplayFast.packedGroup 6 0x79405c811b2072387401b80d50736003420b8661029e180c04b411b86fa079405c81592072046c2dd8e4d05623adc7f8411ba0720df489380b901aa049c1cd800d082e1f8c62a866105961a140ac87890e161c3420b87e30a5e16a42b9890102360e741d98505054a2c4c5d384c31086299424f91210fd9046e0ac811b18b10e6e09281271ad9046e2d48417012e1f8c297843712020e6c08d890d0cf226343ec88f688e7354c168437d82b2079405c8599056231ec81c83118d6e077c3348acd14ad087610e82190c1d083e2e885d70e15083610f82230c1d079605c8159006a2db422984570c1a19140f28ecd0de9079601a80330de627ec28f8eac8173056405c820d03ca17a43778311057e3672106c0b902b2083c10683118c7a1dec3558472841b0564107820d0d6a3122107c15903ca02e4188820f20d10c463bd863d0d4233e479a89eb11ea123c38584fb078508365c280b883cb364405cc159041a338405c86ef0bda17a46ce80d7141e0afc29683f1006a101c0f242bf81ae0afc50740b9841a338405c9068858731541be8249804a314a05cc0b9041a05643508c8e8173083467080b920d233840ac863d10ce05641588323049108360ac820d006a0b0c37785eb0bda17a400680d7141e14b42188311070b0fc40f2c57103ca041462b4311841a00d401980b918b60cd2161c20d05860c440ac8355a072105435a8a2e86230b0c12a86f50622061428d82550ab227dc4fa81d583aa0b3a161c0b905860832188c0b9041a00d463c42c393f636b437a8e8300190afe1c28b52841b08345e2424981aa1f4c006849704910ac67268ac11466183a124d1270a4e14b462a8431082e15c4006810304ae2bdc68f420d82b220e40ac80b90492095482e91931ec2083439d42499b5a27e46d682490dea0b0c2968e2b001a0ddc15f8229044a1852124c00d092a1bd4161852d171e0ddc5a540b982b202e431e8ce10cea09242478d9d15ea2d245088a22849302e4670867502b218f46ce8311006600d435582b1160a18341de8447001a09540c989ff0c7a09245ef431199c219d40ac863d06221df45088255164600dc06a82cb0e1a0a8c1aa8f4a94231df4670867502b218f4526800d092a28b41f88df7006e167611f86ad0dc90c46670867502b218f4511800b04aa2c8c4f780370d4203546d482cb05a2055c0ad861107860c44012810506f90c46188859d053a0254508459d983a1672511cce10cea056431e8a4d001a12545168a2306ee0fa429686ad019e183c2b88219086a1b9a516c5250a4e03547128e4c944733841f881590c7a1844306800d0d5a279c24a81e501aa449c62a82cc8173056405c8c5b174a288a4e7c3bd139d288e51180b918b640e2511c1590172316c52645238ee62a6226dcc15001906163b98ee08173056405c848f1842061433a8efd1b3a148c62184da8a47056405c848f030a19d46ce8efd1842293426dcedf07e200347f8837f086215c47238b9f03c906160ac80b91842123c2ac89f5030a0f0426884db09d22ee46ce8a2c830b15640c285e9144506164fb8559091e1c1c6078b5304aa27c40c28ff120f6148c5a54c21891e283c2938d9d030b1bd412a8ff121b102e60ac80b90de217ac2f6800d01ae19d45078da913ed02e60c28159006a00cc05c8643160a1ad48c94ba5988640e205cc18502b202e46219039145b056401a80330ab227dc1cd8ba50dea095412b89f104ee0ef42558d9a8173061451680b902b206146d79038945b00d401984950956149205cc185072e02e47e9844d19cd02e6507800d02b228b405c82f51c7d02e60c283970172114472040b9830a00cc50781591b5e003404c8e6d145a007c30a8c2105f2051c03e87350e0602e4809904291bf25944a988f911be0b7c4604e6d82b206141cb89690c1a39062258ce69b5f283c35a8ea9217906160c2903902b229365268f8e9697184430682270d8d06160ac8185107317a441c855914472d4c6ce483982b2283c6ce4185830a1c1c8c9452393ee2e94383837f0a3a288415fc6c71bd106167208159141e0afc29186431b5e1bcc24a800d13de1b1c41c8b4b05920bdc744818493df183c0cb815b2081148e0ac82bf141e120c51186f3092a0f0c1cb800d1c9e1b1c4f7852319cd393e30a8fe902b63d3a720c1591ce239040ac86451c9e27dc5d286f50e0e27c41d98e6d0c2206541f447078ab227d44fb81d90e0d393e15f89da9b5f1bd429285271c9e27c215fca230de636bc207873b057e14a2511c6f514461cea720c1591c8239c62f48d9d16a615645074e4182b239044fb8ba50dea095412b800d171e464a736c9f706ee14743068a210d8d39063228a0f1c82125429285271c9f0ddc06a8e4d8c22279c3064e41878628b40064e2586ee0032706c4950016437a4b4c451089a1832158c60f08aa18420acc15912d2165c15887651baa0cb41958c611c190bf614e82fc9be737cc71283349c572e3c0064acd84ae2b324b4c1591c5625a271fc24f170e0b2406780d71096471a5b4c02904721b9246ec96312a223dc46e82df117d092612481f904020b2247ac8f516d127be41c89ef0a4d38ae0ac8e0d1f222f12712c21b0dd520e650781db03a220e2706c1591c1a25a2336c2a30cd927ae47a89ea9c1b05646c8c20f201d2e161079038949b) (ReplayFast.packedGroup 6 0x407208dc2ed02362ec47ff411b82360bb424485ab0b5a0df41248f710a2a074401b832b037200320e8c6a90bd6281450381d1047208ac0a7860706fd09262d685ab06fa165c08d82ed058e00dc40b82b50912300c006876b04ae035c747814f15ee106c2b78248858f0bb440b85970236190435482b5140a281c54a86df029e12242b785eb0dea0b1c29083770c2a087c166907105a6329c4858a790ce623da163c5eb06fe14ac30382c704550bb608d814f02360d54137848905da152c5408525141e0354255840b20710bb608d82b50cb20bb489d82b506aa09bc08d84890a4e283c06a844588162c0c5ec440b9e7a1bd430090490eb10bb61aa826f056a1224004800b0bd6273c1f480370816211c19680d50a4e11cc7818555049e1e34176824113f10d5608d814f0b5a16ac01b82b50b5a16ac1be859709120cac7d08355088a003406b8675131f3a542594445856a165c244832b1f420d5408d86590d7e32142f5915f06ee14ac0678ce70f1a10e4176823b192600a21aacf710aa6155428b81d10d121e3208dc48902360d541378f891ad6269a1aac11b0b5616b46588321131d046e244835504de27fc3548759065a00dc08d84450a2714945078512888b00dc2448f711692003406b852d088a113430981991423090c373411b8bd6046a4ffc35504de122481c85550a4e149450780d5006e144e4b485ed0a2527e647a85091ff123d609b8bba86ab0ad42d585ad0b2e0c841aa86a911ea00dc3b5875d13de0b8e244856f1bca12cc02a850900d200342f58e6920e226cc6ef82e3119718bc31888ca85c741dc44587ff05c623dc52e826285c73c441718a1693df3dc42a9823913d711f4373435586aa27ac81c87611dc127ae1928f710aa6145c34481d1140d0d561aa89eb0e610d5615a85ab0b5a165c3c6835493d70ad42cb8509207215542d585ad0642165c24484bb00d2321400685eb077a339a11ac2350836368c0128ba2899b16ac2d684cc934f17ac08d83e8931f43144c78e8f1fb239324c7c5531d1a053c72649658d5240e24a9c1950c2523d6600803691931d6408f8da30a5a0ddc63248c78d7a2d6a456c5eb078520fe3548a24907304cc45647f9891216ac35c8415189214b42f790e08fdb0c4c60c42598012002c12c8c6c8fc328ec1978ac11dd51f6603484b88dd3053c38842b5856a1d8c3ad900e8d8f13d455546259716172a15ac2b51682403a2b8c097207a003215ac7e1056a2bac2cb8fad0d461d4c748857117061b1a15ac2b51d221892356c4f91b910bc614d82f0856b1ab415a8b411b0d1b1e51287530b5a0cba356c6ad0c4a3eb460186b10baa086c36386e509121ba40a7847d097610b48a246c78aa62f9a356c4890a961fe42cb90c68cef13d4464467589122f6c6f24625968240e22cec5ab158915c63b385710b3a286401b85ab1de916765a0859d207117463128b4c8b3b15c43b38e91107d15c63b385ad1cbd147e35b8e66899b0f0c72644078ee21c2a1dec96906ee39321cdc495082e3c221c2c6b70cd10386296852501f2038205cc15900fe02e42d6832d108e40743ad876320710b0e06a832d0b5a00c4019867708e61254127852705860fc46e240b980fe02e43b18f8b18c10df6005803707861afc64843218bda095401b8a1f0d7e27ba05cc07f017216ac0ac83210eb60d5601b832b1f410c8603f80b90b56385a107c6bf001a0ecc63240b980fe056413780b9041e00da15ece01028d02e60ac80b9057a367405c82bd02b201fc137803700fe056435e89fb001a273c5ea8efc857b056403f826f000e125c06b8a0f006e14b435e8415080e2f541c2426f86563cea107c6bd17aa0d5208dc6bd077a183205cc07f02b21d942cb8dd5158a287203fc1590172046c2f585ed0bd201fc06a812703c901fe0ac839b0c7a046c2f686ef0172083c137877d0642293c386870b0546367415e85a5099a01fa15ec5bb18e214140cc8f7484df083c1cd8ce102b218f408d85e90bda17ac37886ef0172367406b837d006a1ab46388af70a3609bc3098ac1057909be26784cb00a609bc388451b8492315475c420f82b20e6c31e80b90ef6083c2ce8f14841f056405c839b0c7a083c3bd85951be6146c01b8acd042e2c6228dc1591b3a046a1cdc159023617a48c9437d866a11ca15ec21f15990796018800d04ae11ca08dc11b18b62f1208dc0b902b2046c31e8ce103b60794591803701aa049c257906883cb056405c811b0c7a076c67089fb224e07943508f35205e033c15e839b06310c462618902857b0ac4188803683cb046c670906883b7114c22b860c823702e40ac81e51b5a046c005825520ba303c28f81db0062049c25786c713de3704727411b9b5a27e40ac811b1b5a079405c9127057a00c406a8127001a146c363837d1bd2185c322864306ee1f8c2978c7f118e259228dc70715510df608d80b903ca0af42d4859902b236b4006857316960e741d983770fc614bc63f8975131e269c5cd8952857b056405c8dad0dea003401b82bd0b763fc466e8b9f0a36288416689f706fa27d228dcdad0a2e2f4a15ec7710a9e2b844fa82bd06fb102c295411b83ca02e40ac811b0de61254247851f06fa076c018812705a212bc0ad86c71b85076e01b81db05a20ac41148643078632421bec9fb023705645a48159224e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1374251809f157e0c3c31386f91a1a222204fc98d12a224fc4b98037125223dc31383a50992081c57f828305aa285c44883170076209c1e983d508ba027c3e740ed846a16ac2cb80650d4603dc15a80130492169c2d680ec84933dc42a9851508fa050e33281f90dcd03b61e48097211e0034244898f1bc9019615a890f0b2e01942b9823509ba23fc0a180ed0a5e09247938b7522d9050e2d3859701ee144c48440ed856a169c2cb848901da142425940ed846a03dc2d385ab0792025c2d684dd01da103c6d385491bc903b6244814280cb155439a85550b2e0ad42d380f7091201942b78381136226f2032c23509ba165c2d685ab0b4e15cc07b82b500ca03b4284888681db08d415a80f70ae6169c2d585ad0b2e1d2c26e8065081e105c2aa8489013603b430085138702144c47f46019bce152603480731a1503b624d893711de24840768381028901962aa91d10a12126c2aa8489228a379c1c0809b01da15244a6892d128a251c4738917006e18844dd828305aa081c4448893062e285c406885f1aba348c03287c50f721a3c1d48e7c8a93126c2aa8489228a379c1c0809b01da144e31389bc81db24dc4a4896b130a264c4778921216a00dc31a846505aa2bfc1038b75062e285c448888901da209c40683d31a460e8467d44dd988a281a266c17d038512d63108627129912ae15a890e85c71be437e861b2169090e121817d039108d611a85551ffd08d60a980f7091208d42928eb30a4e0b8c8d689e085c70ad41714461825a2c52222c03708371ac43b58e02846b054c11a43199702003216ec8ef05ba265a171c0f710d908d615a80f70b4e21b208dc761168103de08d80f7133e0b8c3b585e910ce1da42d380c5203a08d45fb83130d660ad418c8f710aa611f43318d09211a07e400680370dce2c7c08c86170c820aa45e3910706420d5688089a886431be444a87a31b1e0c84470871b0e5e3c345424321931a24a449f8d3d11ed0c662f4848910ce40745fb86b30a4a149c207811f23050b8e08d80f7046a169c171854b058d0b8e80e85e90912275429382c5023e053c15842358d6617a42d3826f1892195a07bc0f702a707347ff40f7a27640e408d85a70912149c0a985251ad6060408e8e7715160efc0068d9d181e094407b4153823608d40a985a709120b8c35e82bf1b3a44ec2938a2d01aa0c82171c5a704de0ad42448a1317b200dc2aa8512846b169c2448ab71502137408e83c1077e28c411a8a1f1821054e89d811b0b4e122429285271ad6054c171860323661a62171c5a705c5054e24485a70a4e149415a826f141e03542558444823712240a9811b0a96165c54089d51d52407408f83c303a32b04718411b82a61acc2f4811b0912074480e8bf71f120c6443383c31c62183456082250c82047c3318f0303ae066218cd01d058a0b1e3598751203a17a415a855518920d545f7878c83a3054c35985e902360ad42d585ad140e226c0e881e91cd20c6416384cc86331acc2f48319082e0f0c1c2cb7b1c610c662f48385178608846f541d18b5616b41be81530bd21acc50382b503a20f0c004831883a341b4726415382a6046c24481d10a9608642928d6b058a1d543b49038877b3ecc37e41d1877a15544b283bd0aaa07440a9811b09121d44205876b08361d6446384610bd60ac2230c759065e231c11283c30c25106e01988c888173fec65c439f873e1be21dec2b502a6046c24485251ad615bc07b82c512ca1d621cfc62f11fd0e4e12083610352081207bc4890a4a35ac2938b410ec2379c0e780f7008600cc013841b001617ac5d541d1823607440e68d8683a344ec0e843558d7e3cec176c751064e1e320e8c1d1043240e2171c2c50eb108663af8b4083a340e415a848902a614946b5856f0a4e046c5a08de70ec21a64162804301ee00cc3ac80270c022f7420d415382a61aa42cb85ad0b56074401b89ef02a616b42d586a903a200dc0f482b50b2e07340dc837d02360b1c1e1861304320b8c1ca84330dcd0b1e00f8489001217ac1de8c65228a14ac1b784b501b240ac2b782a90a1203cc05b41d182a6073415a85970b5616b42b9811b0c2e07442978f7103da00dc10381e9058e1be464589a8858f224c42f9093191626344b9893f0b8e1714467813108c233220f4c76b1cb50746503814f0b5616b41be81e9001a0ad42cb811b03a20e4a0f4c14f056a165c0a985eb0012190435485ab0b5a0df408d84890ade07a472d875318ce089430a8377228a14ac25a80d90a1203cc81d41e98bd6073435485ad09121b7c3a781e90c2a087c803891083d300241bb86070a5608ac06c802303d107363ae8b4082a744ec0a941b98d7e065430788ad0c25054e5039039056a165c08d8d050a121cac2d582c70bd60f0c0dc85ad06fa15cc24d850d0d7e003472e8613007201a40c381951bce19d400f902b072a033420f8db7016e09f467e90b316261c0444888891126203442f8d81120e243447f8b6f073e34ec2a4884d109e1e3c01081cd03ea054a163c1b90b5a16ac08d8489099a39341de836f228a379c81c41b9a27606e2124c9a5131a2dd44a841b98b5616b401b85ab0b5a0df42cb811b056a06e42f5814f072600340e8ce951bc906e681c811b056a3414836848916860dbc1bb91451bcd046e08d85e90d6631145038c491572) (ReplayFast.packedGroup 6 0x3b411b40d9a32603640ae8dab221d057602e806d071a45e48c940d9856a01740368235048a26c41c8838d232612242aa85270236036406a80cb001a00f401485f10e760b4c10082030dea05740e782ab0382441c470890f058f1be444587ff058b44f412f41cf891215544d88ecb0e2601544dc916481b3122411a85550a4e01b402e8391215600a40e780d8848b01741c8838d23261224163901d0bd21acc4ea90a3056236147f4423580ba464c03685ad0b56369c1c69174833716b42d586b31fd2281c00683dd046905be622819a81c3464c0cd910e80db0384888919300da03840b78555033508de01984151e11066e0768db282df464c2aa82b502cb1aec0a2c2ed0eb10386036919300ba0ad424489d51d521494293840f01c2328c122903d0052051474082c5001a40742f8825102f6075c0cd81651da2061c0b78685121e0c0c48441458062311406c40e180da0c6402e406d80da14547b8919322fa281a036c4270b4e464c02e8489088a01b46518245207a37948a28417081e3bfc0ff80290b5a16ac8c9805d056a038401b800d03a617c4128908280db281c8c986bb0b4e111421384891bca45140ff8eff081e105c02e84b309ee0ad421085ad0b5603848ba806d192a00a40e99037046e0514193822b07260b4c2e4844da3162382222ca07084e1112223c9b311c223ec74b8910888b464c35985e900ba0ad424484b31bca280c8a28045082e00340a1815d113d109e26e91928843464c15a84890aaa379c26e9145081e18cc05083d5921e051647d88e1028a23f21e4c25304e90f1e2aa863286ab11341bb8da286430a7c62843198912352420d42dd86561e1a11acd9d164107fe1bb8c828303109c21085c48287191c0ca820f0bda183a07bca7d0e7503863298e7881a70d5c1ae8e8a80cb241c45587c911f9017615a890f00ca08d402e80d30d4632d2069c489046a01742a580651d522a0407080d3001a16dc032805d091208d42a589d50a4a103c23f8a8101c204542ef84f31d5228e2070c06500ba12242a58355030208d202ec065046a03dc15a805d0d46004c0a180e1091200cc1908f710aa6342423e86e703f208040ff89e3063103860a1805d079208d4351806509923dc42898d09091200d420a80e1001a19945c6806f1c72454a0a1c05d079203dc15a8013046a1a8c03282dd18222fdc0a183c5078e048c52d41438d4612244ea84151ee2313c2238142878f08d403286a3182212d401b42dd846a0174351806505ba1d62190cea908890b7611a805d0d4603dc15a801307920b7430d83c700660194062831317ee0ca408c811f02463c0c22e89b31a12007c00682a9064201a405b42dd846a017435180f7056a004c1e483c70066019406288ef12420b7452288d508ba047c3ac43c787aa08d4032805d018a0f2407b84890946186c37c8891104e144c20a80e1078e3a44620876b08b6424c38d88e3123624541d28ed70bea0f4a289c05d079203dc15a8013006e08d43518065096a1d62264c48903033aa47c48180896b12245fb821b1f120b142a989ea89470f5402e83c901ee2b5a22ec4890a5a3c0c6958a1087ab08d4032805d018a24421e4c23500ca20221aac065046a027e5bc8c4501da073c6d9405d80ba0d546a8823500ca12242db891109121554104809e861f034c29640ed8d72105451787f880bb03b4032823501ee0d541e4830f07ea138c1ea86850d7200dc48484b50df2222c44887ff110621cc782805c8837122436b852680bb12d408488f7131a25444d28929117e0a2402e8465233e36d437f867b0bf6082c3ed43d5861e03dc1aa806507ea138c00e83d5079200f40768235091230443a8890906520d3c1a584b5006e1be44ea8a9f082a22446b48c4f104e001c1ce819d038e382c33c8ffc861f0d541e4841b0d0a0c3c25a86f91122117455f8685096a1be444888730cf218744b7445d90e6254430e897288370d5420d83d500ca03b401b83290eb1111629286dd0a4d106e032823501ee12244ea841501c2154c1e3848518810f561aa83c900ca08d407b82b50f1a0f5435c841b088a1d545fb8123078a2a2a222c3550792424c07b83d5121212d437c889110e61a14222861d0d8511161e48910883703b411a87bb07ab0f2415a878d00ca1d421e4c0650912155408d85250e760b4c6b589b30b910d56076823500ca2de40e783550d7236ca1aac23500ca2de40e782b517b1073e2aa89d681db03b403282350d760c9c3ac40ed856a019411a8c450d7600c44df809f891215540e78ea91f11019603280f7056a027c50380ed13460926009841a81db0ad404f8065014240d204fc065056a03dc2d685ab013e004c22240a18ec22c9a04fc09f096a16b42d580370ae6169c2cb80650672027c11a84dd0236081c78286f91126217c4488873104e26344a88973134a2b8c1d284c91a76119434783d70b96042c05087b2813f019407b899302363f7a032c2b5046a019404f81eb039a0d5204fc5ab0b5a0c3c30d86f9006e0c3c47f8627056a169c4488827091208d42d680f700ca03b41c0809f061e09243518013211e0034129806f120615cc1d284c907a6020422d80530dce148487b430f81ee2422124c0f7046a0ad42cb80650b561a8c00982490c09027e0768381046a16ac2cb806501ee07342d385ad0ae6)) (q (ReplayFast.packedGroup 6 0x280c6be40f381d2036658a879505ae0cfa066c035097e1afc18982070062367400682b106fa185c0a186f91116225453287a311f6337c4e58cb301de0b5c3ca409d801217ac04e8614817f013c79d82251762243c48686290df2222440684c3073a38c46be409d892a0ddc784405d8466230a027ca07017e013c622805d013a175478240bf809e01740218159013a05946f5409d808605642f486bb0b5a16ac2d3822504420ac471886690c863c4a02ec04f188a017458b910480db0834331405d80ba0334027405d809e01b4027805d029202fc37885ef0be226c400688fd0086169c0278c4502d21be4444880d1126217c44a87a311161ffc04e8903008615cc2d38207009e31140b488fb007216b426289070102392c07988a712120ea48cc890d01b209f41468fb3057a23140338c2481b303645ab831681e7242404fc3a9013d02fe02e89b10292017405f40d993961f3c44681330a7e33dc58a82d7068902fe47e809d0b4e240c02185730b4e081c0278c4502d21be4444880d11f622543d1888b0ffe1aec4838909075205d404fc4c51366238416a8d8d04c2341c69187ce813b010c2b985a7009e31140b4809f0df101b635d875d036d0176487804f0bd21aec02e86f90c2e147c106860f017e19a40cb8b9880bb169c481804f111220342f486bb0ae6130c1ce8384809f010c027805d02b21d9c72d405d809e169c021806d013a05a402e824911390276036804f0492169c04e896d009e25bc58b8ff4813b01b4027824900da010c02782070ae60364079809d13361c5c4d2409d8672402c4c389910d0226ec445888911262994406885f0942131426185c7013a0ea408587de81e72c5c027405d8ec20c9c177805d0e710366021895d12be2c5c618406d809e39740f4903880a7057437c404f8086464c358804f02b217543b1863d17d5013e0298d872326013c00986b10eba1b9410d8a6c80a7464c7ff832b00ba205a027d19300da2cec02780d91646083c6c386b10656035c5668b87042e228c179404fa32601b459d8d870086169c2d5919302de0cac5368c17009e26744a5868111960e1c1b8404fa3260cac53685a71f2a010c2d3806d0b56464c0b7832b14da305c2d6837d0d6203cc027906f1196014a027d0c5009e3932079c0430b4e01b42d59193065629b460b85ad06fa1ac430b814f20e2014e12789fb0ae61be4444880d098a130c040839d01e6035c029805515e20e1c7eb40f393f63674006861506fe087c29082d080db464c2d580f301b22c8c10780fb00da23ec5e08725133a23c466188d680db1ac411e819500da03f40e183e30dcd03f63588c2704561d3c37240fb8012010c19580d704ae29b428d8af681e7010c2d391930b5a16ac1be89fb02de03f4021815303360aa40798725208503ce00f85a70086140c2d685ab1d16051c07980fb004a03fc7e7852b0db2319a0cdc927122e433457e415392c224bc48c88e91986233207ec32b14da0aa407e90430ce6237207ec01f0a063a2c0a380f301f603f47e78153059505be32081b882cb1d6c488415d8c5224320a9c04b18cd052602189008237243479482af0df2222c532873f0cd625744c386791a8a19f465987b6813f2224406831080db191c4a9405d93ee145c510404f86ea0e5a021c05d0086013c2cb87691cd5013e021804f00da073404f910481c317a458240cd988a4412036c2b500ba010c06c804f00da281c021876b00ba0b9c3518489047e0c9c5b486eb0aae38d46f283e7096d01b6503804f00860524244811b00ba328c15a85a7009e010c06c82e70d4616dc0a9838d001a094c03784b701c203340364153891216dc62285a700ba12ec81e8571228a083c0ff411b809e010c503811b02933dc428a82ba823712ac2d6805d0086013c0b2838d039e05240e6811b061605bc0f58153033600342f8815c83d70174021804f02ca073408d830b07020b9c01481d322d608142f481671212186c57241cf97ae43ca0b7c2e70472423c014800d138605240a941658086013c0b28f710a2a0aec503416582360ad424483d482bb0c2c171888b0ffe111c02a81070a4246320a9c0cd1a59046e02181eb009d02c61b380b106c504567be86fa81db0d5429640e1805208e464d40d98c7e004a05fcca90df901b66438052809f054c021c04f0b2e017454084ef00da010c6c1406da326122402785970a963aa48869193009e165c540805d0912152c4ea8ea901b213bc0368037001a428c08a901d0bbe0fac0278597043212248c9854b13aa36ac02e84ef150204542f0876d0616177c22d82b5206e26c408e8a150a4a103c7548f511a6226cc05f86fb055222444418d090d0a29ec0bb406d809e177402e404fa32601740368391009e0f1c07640d9806245da027c0d9009e0382076c16f221d036615a804f01da05948c9404f81da0364003805d00da464c15a84890aaa149c08d8209181a2f5c34c804f0086280c6ab83ef02b9070631888d881db403c8c985ab01b216b401b86bb0ae6001c036805d056a15540508bd701da243c4d885551366427444587ff0e76053c169815d03820fbc13080551aad070644a87a31126217c47988ed1152458c472415d93620aac48789b30e760b4c7b481c5058e2382076c05d091217a450180451aae0f6c1f6860c81b3464c11a80d90912) (ReplayFast.packedGroup 6 0x24ea079ca0b128d03b607f8924814b00040278013091e00dc0768c110eaa046436286db0ed603cc01e80fd008605346278a8b09a24554040808f0a163ecc1de83fb1126003c3ea8d8f014a377c6458133131905360278001002600dc0768c1102321a141ce89090c36297a08cc04f0002004c01b80ed01fa07a47f2903881db123c091811f01da296a07ec04f1c2a464a07dc48f216e076417b8c5713c62ae426d40f38002123c009804f00862ae4608875501e603ec362876b006e0354161800b1b4503ee000804f0026123c15f8ab9008607a401b80d51b46149c00583f11bed03ce02780130002385401b80d5091e14b41aa8a8b011e02040218aa5039a0ef444987d520e619ac0a840018002243a04fca650ffe07bc24f409793aa0fc47a34001800205d4882403b82b60662000c04f033605d400086b9162e2d6a000c903162e066c02780c500761acc4d8801302ea052437c8889101a2244439803d0d0a23f44838909121a23ec01b816f0c3a17f408488ff030e17ec1ce8097062a0634105818b118a000413e81b71f65000644a87a3207e19f44458a65196622444398c77111220340b780fb01d2356c59b8fe70002128204bc04f0336025c48386f9111629946598109121a22543d189cb0f7a1ee43f5809f01fa0a3407940fd808623140c78197029a00344fd830e81e708cc1a2867d02621e5204bcea91752025a01dc1750336013c07e8bf7029200ec1e58175009e00f40cd8b1700260cbc6dc820502120c4c062804313621be4445889111122254532879f104e20343d188fd120e242448688fb02de37bc65988ff032e03344da88c5001e03cc119818b034500ee0cd85e90292013c07e8b17002605d41978bf70626031447e8907121a23ec31486f91116222444a8a65101a1e8c659803b0c1e18341ce84c30afa04644d989b5032620d208cc10901d22c5481f81b1067d00ee0a4819b009e03140ba80fd06262c5c009832f17ee243431486f9112a1e8c4458a6511f6241c47e810902320f0c01d864713690466027819b162e004c0ba832f0bd22fdc1898e310232066c0ba88fb0bd2013c58b80c5198e337c0d8c8e105a606f208cc1190086191c0d781930362140c4588c73106a14bc072403b8c521be44458a65112a1e8c0748cb3111220341ce83c30986131c323857d118a03ec58a8ab50f960d0c04485bf007629da0dece53037a1cea102d091037a14b20bac1750336013c10286b9082a2f6451789fb10ce14b437880d70d49081650f81751046066a0ffc6b903fd05d60ba819a83ff105451789fb216e076433241758026013c0ba86b9143e00dc3e980d5095e37440068a0f112e0bac3834175809e004c0ba8759006e10546b941eb944e05540ce41e98eb21d54354878c839f2d3c4c2419b83363ffa0e6c761153907060738f1c836f00647ee419b92160d246be85e3121905be1d4816e82eb0cb43ac40d981ce03620b7c57d098505a609988ae82cb05940e089a282cb18b431488da828b2ec48c940bf8cd6252a04ec09d134618bc4a6409d8c5218ac4a74013809e010c00981591e760594021801302b21afc0278bd5144a40e2043c00913a5004e487809d0d76021c4818c1102ca24245a780bf002602740a2808712061464449885f009e1aec33f8c1102ca010c01e91b5122a247c10d848f006200d484790e30dce05bc695845b161e1734046883882cb17a48464145809e027435d80130289027605f8d870027013c009890d0336013c01a80bf0026464c58b86bb02ca26c404e8c110626086c0a48221008605a40b7817521c63bfc207830d036e06e6027803d120e23f40dc89b3039a26d20dcc6f911261f5424781b909d622ac55a8d4f118a23840e6cdb10c663eec4fb41b989aa1004040808d001e33b445541b780863a841fa850b011a296a0b4c6bb02d1066e05f88fa832f0c3477f80cd1e5a0fda0bac6bb211a1d620b7c031073600320b4c031006a452a0b2c04f0026464c35d8f3b0bd23be20a9c9771259050e4bb88e681ff246448f8977122d004e5d88012817f021c19580bf0d62304448140bf921a02fc6229008817f013c1378013188a464a04ec903010f02740439104813b013c195809d0d621d6204fc6f911162994710409d9b2a021e04e804f0026021c58b88fc80271ac400980be810f24341038043097e02740a480ff009e00f40b489b123261aec483809f12121be44458a65112a1e8c4488827067200c404385810afa23ec6598def11fe1d6418980f304fa0a347d988c500321f82043c207008612fc04e814902d2013c48386f9111220344458a651126217c432803d098a130c72583a7075246646598ea3025a233c04280870b9614bc455845b1176059c71388c50532006457c81c481e703cc4e5409f8df2222c44a87a3111220343ff8909120e027c2be8142813f0ce4261809f11f503fe07f890e823719bc67540ff8656311404e80430a1a26c407f82231d12046a0a1c5810df2222c53289cb1a4a238207fc32b01fb013c3ac40bf8eba2fac05f40cd9dfe400a05fc6b10eba1d5a04ece5d11fa1afc0278f3b044a00c4137809d029208845d88907017e03344d18bfb1a8103ee445889514ca1e8c65980f2819b15f42c083131cba081c0668497121a23ec4e586290df2222c44a8a650f4632cc07989b304a6))) (q (q (ReplayFast.packedGroup 6 0x54a0cdc1950476071a0cbc081011600346ce83b320460fec24a8477023d058605681070c8e0a7c00c8f1b015e09ec0a480370116048c0068d9d06c20ecc0d3861082a70edc026c46d07f50126056810701c2191c14f80191e3602bc27584f709fa14041c58437001a094c079804d00922c1c13a830d0c8e0ba40a981c7032a0cdc1b487831456326a0a9c081048e14ac08f40e1820e191c27580ad09fa1404040829f0002038413d8a2705fe0ba4123811f82a63c144d28d8b135103860838647053e006478d816105fe0ba417d80e10476069c08f40e18c8e071c0ca80e1065204947f2901d0815062e4be89891c2625ba070c0371fa211b407086e7081505860838647015a0a7c00c8f1b015e13ac0a4811f034e065c1b0411f9ee600dc045800d1b3a3992083c11f053e140427e80ad09ee13ac057801902c2066c3b0818b04f60004083836103663544076c9971352258c4b9898d13022d3c298857501d9041e000819b0ec215ac0c5827b02fa0a4c3a7874d064e0ca41a780372056053408383f307ca00a422c84092071066e1b2819786520f2404c418b8ed62a1a0b0c11f00020a7c05784eb09fa140404082ff05d2062c0b082470ed62c346448add06522b020b0c9b102c1062e00086170c9a058688b8153911220347828973131a384c4c0411f853e02b427584fd0a0202040c5811f04f60bfc17489b121f640dc37c8889101a31bc771411f853e020428084fd015a13ac0c5819702c205d417d8b0704a6026409188f50366047c0a941978de22c1c0ba418b815e02b414f8019048e19346448a2702aa053417d816108ee2d9400685f301e63e0c373416182f213ac05684fd0a0202040b0800d032e0e2c0c58174832f05e40b0800d09d602b414f801905fe2c1c3798099024623d40d9811f2045062e00c864d08ee047c1fd416189d613dc05684fd0a02020414f801904a62c1c0ba864d08ee047c0b0417593623fcc87d90370df2222440684c520963b8a0b0c17907f60e04186838b086e0034129804d160e058412386e7038e089c0ce41619362301487d903720722e845c4815b8a7614c44c0415389d640ac0bc817d0a0202b405784f709fa0a7c00c82fb005205240a68107048e14bc4d880cd02a60fec1c083990012026401981230d920d943c1912f154a108a0a9c4eb09fa1204019809902a3094c43c414d9bf2052601a80310476071c5608360828b0a7c00c888f07fe0ff409e843302870bec80a8028823f0a7c00c811f011a0ed41d8808f001a2bec01b411f853e006408f81c7144e0554086c19d006a00c4086411f873a0204123823b02860d6c1af829316ee047c129800d06ee0ebc3648b8d208d050e040829f00322d5408f825304a2071404c826b024604dc1b2411f848e0a7c58389b1023340dc5b08ff2821b0f2c07fc009013103f629d891081f71ad481c40f3811603be09b8c2480af0a2402b40ed911622244498a65101a217c24f8e190b8a0e042ed40d98916123400640ab85fe2a0a04bc5631b6101ae3a5874d0251018e2aa855f123a15e448f404f81561362021c0ef04c100060cd804f008600042cb88531219010e021900c809f00043b4890d00021d7c806404380c60002009c13700d50006000804f0086056407686b30ea21d9c2f4901d012e02e40098db91e160364247852709aa03ec381860e81b3010c00080b90026013c0ac80ed203a1acc3a88767012e0cbc5fb85e901b2190c30780fb01e6043207dc3f11a32198a06cc0430002013c0ac80ed0d6602e480e8bf70bd2004c06c83c31c6218346f480f382b6198a076c0430002056404b804f107e40e206cc043017205642ce8767118d031e3228b54818b446c8e340a386ee0f0a04bc0430002013c0ac8bd50d660512000c001121d00e606a8da28003013c0008039018e277c60880a3091e010c0628415012d031e01c8d77018b028c7ff40a5926e25246fd88d4814700e4000804f0026028c54f8e0903fe2c5c6dc40a3809e00e450d9192807302940098037007236ac8824039809e00040098037014a028c01c812314b60e7406289b101b21a1406340d98002013c2478013006e028c09180a501f62fdc01c8a5b078a03b419483bd112221cc06289b1073a03642fd80fc81b3013c05280c5121a0004027848f002600dc051812309aa029407d8bf70072296c1e280ed0652010c1de8f390a5e04240628fb313ee34240068149023e143439f84bf06260e740f680f31ca623ec07e889110e626c42ff8907042614b432f88950f460f6c1ef85590d1e06e44e5822d11fa22ac0f880d881fb00e448440f39f660ef444988950f46217c44587ff136226b484380c7116a1a3c34888fb0f3221542c885c50da2070464e8d0311c9028e01c80a5009e03144d880430002304458b801301f600dc07e8c4f1516105c040808f01e6427444987d50146240207ec039014a013c06289b100023044342839d018d03ce2478e530b6e1974187800c81db023c6ed40c794be242201cc04f0026000405280fb018a123c01b81090086143480e86b30bd20c4c5fb832902463ce452d852f13ee05841ce83b90cc6394c00681cb136600e437e888b11222994413890101da03f407980c714162532063c6fd11161ffc44888270f8229940f6814305aa340c15980c70fae127a07ec93502a6) (ReplayFast.packedGroup 6 0x5d40cb864f0315065e01e832100320a7c05e806702a2001404380b1026e0464069800d076630cc0e2817d005211dc8074175800221fc04585251e0230ca069d06509b102c6043803d1f92065c0028019053e00f405e806700ea01540a88b0b01a6000443f808b02ea068c120802908da10041c09037136202c20d1c197007a0064585829f017a01d4000887f0116019c0a881c7144e0554006817d13f60ebc6b090230051065e0a880190c8e0edc1ff846d005206460be8241144d034e01a803d064204dc14f80190322193c61580d306be2f846fc4191800a00f4190812b00320a7c05e806700ea0154585818b021a05d614f8019048e11c40e38a2707fe05541d7800c821b43ec4d8815b02ea04320c5c6170c9a043487d815b02eb1be4445888902c22994406815312aa255c2608e1882b725844bf89711ef6054c2ba879a810f001401e8019053e02f403a8055010e327c22984490c2e193432783f90702056a0b0c88b1126299442f81530b8e14ec4b1415ba06e02c65788c04810f00f4190813700320a7c05e8067161602bc08c906500320a7c01e8321026e04645858087016104660bc8191006d02c600c829f007a407c05e4087815e124426b4005807a0c8409b8019053e02f4033807502a22c2c17f8107001a00140588087005205f41208a270c8e193c08c808b148216e2058c3b1075e02be2da80010b75001600c829f007a02f4033807502a2041c0068b0b015e0ecc058800110fe3d8c002817d038902c601e832105fe02c41a88736816300f400c829f017a019c03a8151020e00341bd8379016209b437a40b180320a7c01e80bd00ce01d40a88107001a0c8409b83af006e08ec17f80b10ec22ce4552837b06ee06fc113821f01c319a485640af80320a7c01e80bd00ce01d40a88107001a0bfc043802902fa06ec1208a270c8e42ba043c38b07f2012621a873a807b012401e8c4d011a023c0a88087020e00341d884911eca012405780e10c9e022c01e8c4d02a2021c0468107001a0ec452082ff011e006408c80370b7208ec3bc8d5e823300d4224819d07f206ec1c58028810f04640b0803d011e023405780e10c9e022c024815101b60a7c00c815b02ea062c11d8225037e06ec0bc8029001a0e2c20683b1010e0dfa0c5c037066e0ed4174824f059e07640f08029001a0e2c6254175811e023414f8491001a05e40c88da1066d056e1938037076a16bc0ad8ef7182612441a38fa90019058684f80e082b716bc2684151853e01c408fc13d111d021e01e84910762023c05780e10c9e022c02480190de20dd404383f9089200dc5608327037616e423a82948233038401e808f011a1934024829f0032046408f83b109220fe40a8842d06fe17bc81c415180920a7c0a8888f027a050a0a8c29f00e202a4056411f9caa00340bc8191006e0ed41fc846d05f609ca08cc03d011e0234057829f00320464054813d023e00dc0a1838b001a05e40c8411f806a047c005838b033a06ec014411f9caa3db208cc03d01c2193c057808f01161934024829f0032223c03880ad0716432c0bc8191006e260c2d78fdb207100f6024829f007a3b1c03a8f6f026e12e46518099086e054201ec0af01c2193c045864d0c2e0124040829f003200f47458099025605040548253160e043687d810d12aa25844ab8b3d1c25043687d810d12fe25c47bd85750f4a384a086c6f9111220340c58f9b0df2224c42f8889101a222c5328b611c260e744c0853b1c2230242e6408b8002001201ec0e10c9e40ac3268617015e0124040829f003200cc018808b024604dc092888f00aa01c40568027021a0e741ee83e11d3e0f2c1bb811f007a159408c403d8016240401e83e9154a15aa01ec52f0c2e00f42b582ff09420d94532876111163d3463f814d8df226aa08fc123087202b2086c123015a0154327864d0c2e020408690cb07160fe422d8475086a10b48d88e9d0299043609180ad024a193c32686170102002c083810d023e0fe422d8eff086a46c40a6d0fb029a1be4445888914ca20340a989551c26255a0a9c15b094105364b0897f12e205167098b8b16b9047e083800b01020c3458d91b121e20ba408f410d88ea0fe458d85de820f05e412882ff20a5038605780490032041c019808f026e3b1c070800b1ddd0386024829f020e04dc4478071011e02bc00c80331866047409190cb01c207141fe826d02fa09c474f837700521f0c21a82cb16d64152083c0af0092020414f8019020e223c0a281411556043401b83b5193e115404c800704a62c1c0ce81c7048e0d7c1a6875702e904360248145015e0a7c00c823b144e071c0bc810d011a4192083c0af00920a7c00c807500ce01c40548107219603841fe83b10131041e005817915f200dc04c83b51dd90386865838b05f600a4120814c815f012414f80190c8e066c0578037076e05141ff807500ce112c6b08ac3013102be323829f00323c6c024808b024604dc006888f076601c41ff83fd086602b617d872d0051012614f80190a0213f427581070c8e3c6c056803302c20bfc17482fb0092065a056c019053e041c323819b01c202b405784eb09ee13f42808037076e054c17d81a304f6069c30886f110f1068e17d8647033600dc1db80990012094c583839906d60fec238878282a7041c32380190092)) (q (ReplayFast.packedGroup 6 0x64c0c14005853e006401e81750116191c0cd8f1b015a00a40028247204e289c0268037026e02dc033808707661fa2026c4770d561b9a002c00509ee02c4056803d0116006414f8647033613f4026825300ce03cc01b8c25076e033405981c7016a0ba468c810d0032022c323829f0336013403380f3006e02c407d40b5853e013403383c881670d6413a404d81160a7c00c86471e3601341d9800c809b05d4056802901160a7c00c86471e36066c01e800d009a03bc00280b302ea02b401480190116191c27b84fd019a02c414f819b0a0217ac0268611016a09c40d3836106d60ca43c140b5816202b4045829f0032191c78d8adb1e9a40e2058c175015a00a4045829f0032191c78d819b01da0464033800d07660e2c1fd40ad8116191c0c8408b82ea001427584f709fa140401e829f003202c406980e107da0fcc1f2808b028600a403380b30376041c43b80ac81170bfc14f808b160e0a4c129800d029a10c439d408b85fe0a7c03380b3020e0034045823b06c208a41108327208e17bc331408b80ce041c00680b301160bfc14f819d016a054c2d9814915b609cc0df80dd0de21bcc094834f146d05260a980330d92009c0d983610646411c2068422816b019c083800d01660bfc14f8037080a053405a81b302920d820a6c6f10de60dfa0a4c313006e015430b82ff053e06cc1b587610b66162422c89010d0a1cec29784a1106e2994450888b0e920532070c0b102ea001427b829f00320384120823b005204640338107001a03b41c58b6507f60de40a486f482a71d841948364829309b40e2411985fe00f414f8019160e30941498253026e0582070c0b105fe05d401e829f0032071c513817d005204645838c2502a21bc4127813702a6089c10f873b0862038208cca2702f20a7c00c81c701620bfc00280b302920672076c2ff0091034e17f8175000a13dc27e864d18ba2d1c72b84350ad902c6002850109d613dc27e803d053e02c402a8c250256056c129818b01a6091c644811904e9034e0588055053e00f4002850109fa13dc2758019184a04ac0c580d302ce26c40c389a912c6263407686f90002224c572904510be12742e34187853e02c402a80050a0226c427e803d184a04ac27b84eb030e0004602903721f61be42a0889310be412c2e34187853e02c402a80050a0226c427e803d09ee13ac612812b21f640dc37c889310be061a0adc03d053e02c402a8c250256001427b850109d613f40ad818b8c2e193404590fb206e1be4449885f030e258c4b989810a622bca0c3c53b0b8e24142ba8ee882b700f414f80b100aa309409b817502860064069817902b6071c11d8161801a01361c5804d006d056e01e829f01620154612813702ea050c00c800d0716056c560804d875e01320adc0050a0213f401e829f01620154612813701a6069c08c815302ea050c1b181510f06089c4514153800a13ac27e8151006a089c11280af0eb10466058805501a6069c01e829f184a0d740a882270dca403a069c03d053e309413d8359144d02c601e8019053e02c409580b700ce001427b850109fa034c1ce81191362301481b90fb0df2222c5328959094104660ba829f048e19346448087144e002c3f440d3816204ac00284f70a0213ac27e801901a600040b08119048e26c487d80ed02a630d44b0897f02b625c20b0c6170c9a43ec0a9896112fe25c47bd815b8aea2ba20a9c6f911162224532880d02a6255470c8956823304640a840d389d613dc27e8501053e056c0c380d3048e3222069c9b1180a40dc7f990fb0df2222c4448a65101a12842df84c28163001427584f709fa140414f80b1073a0f941ef80d3048e32240c3815b0ed62ff40a8415b82b625c40b0896a82b7056c4b089a9131641842a08ae882b7056c4ad81618c3623445a7415b82b6062c0e7818b032e0584421419789862d3c2bf89988317222c0b0ca650942186c8e7415b8df2222c4488a6510e612842ff91ce81a7034c4d88001180a40dc7f990fb0df2222c4448a65101a12842618541208902c60ba8161016200d400284eb09ee13f4280801902b505d601e829f00e204f46124161803200c400284eb09ee13f4280815b82b605440ad822d048e034c4d88001180a40dc87d86f91e6e222c4488af114ca220c1c084a107f647042a0845b10de1b520a8c29f003207ac0e340b1800a13ac27b84fd0a020a7c00c80b100ce00dc0a1823b02a2056e326808b01a5054601b81c713ce087c45180cd021b199481c40b1800a1404058810d011600dc08cc03d00320a7c05b823b029209c4513410d800a13ac27b84fd0a02043432680d2821b006414f8119000a13ac27b84fd0a02034c043c29f0032090c04380288163006414f8119000a13ac27b84fd0a0202cc0a180b101a6193404340d3a1f626c40ad86f9111605845328153195902c627e84eb015e13dc28080190116021c066800d13f60e2c292843507f5021e00c847707f60e2c0064005807a0a7c00c80bd16160544190805500ea019c0958137000a021c058811901a605d40cb810d000221fc045818a832f02c401e8321026e006414f8647033600da086c10d031730cc1fe8b2d0866090c014410d8c9a193c0864175807a006414f80bd00ce021c1908137016204640698005025601d402a8151161600341d9837906ee) (q (ReplayFast.packedGroup 6 0x36243ce8ad8835306a42b2423d828239447e641a986023c8a08cc1190c1901c60388d26826b06a459684d109b200cc09a416982d224b211cc2971f5508de39a8ccd0e6d08b62d0822c81eb03d413a42358c7237ea116c5a3006d08ae00585ed198908a613f822582e229c2111c24f059d087637782198cc6114433341a1846618b40d041bb93ea1dbc549404d817215ac0dd8907120202e4297856b00f6086410e8225017215ac5b3821d043202e42b5807b0a5e24040268dcb044a241a026c9071202087410c80b90ad601ec297822904461914026870b054a1412114cc2b044b22ac47e8dc711c1088e484821d0a5e23fc4818b9d121908865638a1f158e1d547d08bf8843b15cc05c856b043a1d443aa8229065a00dc50d86b92325087648980b919b1086605c8c5b0ad5085e0f08b58841f0ecc1c683f683b7076c726420d86460b22105c60d04ee2d2a0d9c1b306d508264828531120d032e065852a840f0ee48af9000840b1de453a836483ff17a42b041f78c52257a0f8d145206614aa0c8c4fd003206420f7c07509e6060a0f5c941000224ca0f4c62f0df1075614f8aa6839f00dc2d08ef48397243430c890883830a9c38741bd94761d4c22b875482af2eb42548fa280ff0a5c537407b95121d6c062807b0012001c544875b00fe070c5078e8f207a2924658407b80f62b3a062c1b9122501ee544876f0eb606f412782f5038638cc03d8bad03b2464a03dc0c502ae07ec0e0807b1c5d070e2aa807e8383008c0818e2e837b0bd439b82f5053a39cc05c81bb836e06e638f8904835b093c17a81ac836f1d6c48941b18a5e2b3a0d6cf9f1d1106a664f8b2c834f14c45b78ad31415068e5428ae504c603ac0fb8de28303060424f4199802211aa04bc75f1542025c39b41978ebe39ba0c8c47b0c9a0ffa0c5c5650e79061e71d82a6815b13d405641838abe12da0bac4030a2105861d28875101d057e1dc8eed1ac20dcc632861113a2089c6bd415b899e0494726415388ca18b47608cff105620943d188811ade1d1c6fd41199ea61842089ce9b096d04362bf857501fb244c07dc0011209038e09880e3068903be38f8912816302c42e840ed8ece01e650c8ef71cc1012e38a804b01da01e44ba84870e3619cc49580ef134103b602580010ec61c644b3899f1901012e25f8715009618f438d891311f61d8c35480ed0ea503de636911281df17a489340ed944a1b8c1968449015d034e2978001102e03f2066c85b1076024e529849e80f3445405c898300d31dbc544404b8eea18f43bd8b550096002c2f58fff0d42183c0cc821d0dc9012e31e877b14fe1c2c27d806907863f4c02540698eea18f467c8ffe80971aac3714045978a010627080fb0eb61dc403487111a9a298c02080cd00f2159c2aa80450bd2276a022c4e1090e1bd402581db0b72049426b83bf072a12e40228ff8809713842438fb5146a0efc02583951ff101e60348d4d01f61d6c27087110ee20104066801d14c61dcc06984871cea2f946b58107012603841b783c1072a009401380791d9e01142dc8031049a070c30486f481c3121c26b84d1024a0382049c1a901260e547468c3e812700940138079000e060a048c0ed1eb10106270806914c6353407d875b090e010473a84b90e623fe42b38bad1a62001c0048045229a1bd47a085f3135e4452020c0691a9a1384531804101f61d6c3b8838d072202445238a35076a024c2dc8333024244544fa904e812701041c887730eb613842438d57020e16a46988cb1222a11e44fa881d15ee0cd2048c4e100d2298c6a680911aae15546a381251eb102460348d4d09c2298c07d8093012215a45f28ecf1c9215a439d409180820e440498fb51e822f446cf838d0ee61d6c01480f71d9e0244025803701de1ccc57b833081ef367c3ad84e1090e003403c84b70e6640840a490ac81df1d6c0258da90231024e3ad87710ee6138424381251eb2024c2dc84b7006a1ccc19a8bb9222902d648388e1115623f469f88fa80831384077804080d303ec069864f0c8a04346318773090e02d45d68e7517ca01cc0348029071e00348c98d3901ed02d63ad877109c2121c05a84d709a2023404791930226050e0a787308227008c64b85b9089e26bc08940b5804e3acc6c280b50286464c810913506f600320a4c25503a9050e0138d8509c21cc4097c75b02333294489411384b22dfa086c64501f61c1432787710eb6034c2708487021a39d40208731175a1ccc178915b0de2044c51a84d718ea3acc33090ac8227043473a8bad0c8a1384327804101f61c14399915b0de205f4243801d02be0bc43b9875b01a62c94018819d037e201c856410d8c8a193c077c0ef01e5041e6ab85551a6903ce270848701e503ee27084870cee33c438786ad0c8a0a6c02080ef01e7365c51a40ef89c2121c07080ed806604945688fb481c33d6404984b70012159c1ca40d38c961dbc6784041890e12e47fc8041001228d48de84d6819b396452a8b91008202446ab85b9193e115c0d68fd4816b13e424687d8816719ec50440b19042203470d40ad8efa2aca045c537025d021e089873480cf1dc4737404d8c8a1c3201ec019053e066c1239027144e00dc09b803d03f6080c1c9836b11320c8c3bb804d0c160f7c508404d99f2361a01ec019000a091c14f9027144e) (ReplayFast.packedGroup 6 0x32c20b910a858b05b425c42c3801617c4042420384060404014428b930602e4873406d8d6e01b2130c48b096e12cc03989f2810b198c33384510831020e04280831399082e5ea820b04c1029e14580110c7204cc23287d51052217c0538cff176a01545a242c188a62f5215fc9391296261c5da88b8857b1d6c38542bb8bd617b486440bf817e253215cc687121507ae2ba857f03d508d646288ff046a23f215ac7510ea60cac650422d845a2fb2159d00f00cf0acc03390da8567244c0e7c001120a014439381cf11f5045e14c8116842717fc10985fa85631da4601822d0ea1076e3548a12811f28ac5f4408d823a135c268808f011a076a08ec6ef138a271a06dc0db023a0a0206dd1bb023a036a155c68f0d9a170426941d582821e040ea42a98942127c5008dbe826b0e7470c401b89d234441dc877f026a006c1508dec853713fc203429389e237f2146c4f5197d09c62c287fa829f04b413841478efe387a023c4f9008e0a9456f85550e62355c8e881470612053c10081c9003235aa0c1c42b1d7d010e0308042810f1c84492873f215a32948d78087123e155439d82d30e6a18144248915091218a40c191450526103c141828c830715542448f510306174c2a6429380aa451450b840f051b18cc4714087994a46bc2aa84890e421cfc85686f70b7a0a4c0438de7228a103c2aa828c810f155437b80870e761cd40a7829b11c635c4169878b150a29d41ad8167072200740e490cc852716f465291af0aaa1224492873f215a1bdc14984bb1d9612dc1c0891709c618d46c484651236224444488930afe209c406885f15b20f64262812b001e020405b829b8e761cd41ab878a852715542449145081e0a3616d907482bf13a4555801b1a222dcc32183b907fa04d40af85d7090e3c62131c05b04c509c63dc80b284c31d6c3a941e5892209c2083c489020d01f606881e4808f1224130400d808e0032004c00900f9037600480dc81b7002406d409580120252003c00701b90a0600380da84ff001c04a4099800e026213bc531117909ce3e8883084e3328426841cf8eca09c4196832b039d09c63b287550ea61aec116421b86d6086c1b2426f8a3e06b2135cccf0df9095e0a084fd0bbd06b601b86b5160901be0818bad0aaa01bc0fd81ac849712fc2de857504ae3b0a10dc21b049509860398557096d095e000897c84a744d47b8404d98160132046c08d1b39082e09382b0838701040e1411780ea045a0f8c1310b95070e2708cf10e220a843c441bb9156238414088fc821b241c0868902830b0efc63241478202080c138830881af007c8c940518376000483490ad003e01ec05c81c3091206141298771120e082c06b84e109f213d402881470e3a3a9c2b985251ad6106a0a3c99b134225b44c8894b19a60ae42bf862310e20cf206bc1bb000241a485681c3030a082c03d82530ee2241c05c8489003e12cc6ab8381204a015406780d701aa34c40a381f100820a946f689130e3a266c4b6899102c2252c04c8c1e83e307c4674899b11ae05c431685f704fe2982105c9390e3a25020f8c8f10e3a23e2028c1bb000242b405c848920d2070c03d80510376000485680b9091241a45a482530ee2070c00f84e10e06095c00685eb0dea07c41b790cf1c1a1f8c0ed41f1801a17ac24480011bce082c1bb81f084af122400080d704ae283c6dd8c710b763ce42394253968202e2126c723120909267cb8734843b078410e4245920a1c64488423d8eb6267a09dc0330276167c3e342218b5e3caa0f3cacb1221070638c8904837724140dbc723121506a65698bb481a706dc53340698eb60882026c5e91bd62f2c0938c8d015d007e00f826f03762402011c72711f5007e02686490c96034c00f849b04a5007e0118069009a1924325801f0ede32ec0a082a30cda13fc37081a9024a08f2011c023009a18f403486490ede070465d87350a5e09220e0c04d0c92034c011864b0936237c13081b881a701a43b78a3e804701a462d82610ede1ff406980370d5e1d4c24d8dcd0046286c2278f470489034e0348c5b04c21dbc12886a3048901a624d804d0c7a1dbc13981e704ee01a40de82930eea034c1268251070e1a1424f8837147a240c30e890880d309ac13981e709360134324864b0ede3e440348505038109ae13981e7009a0a347c8806904d615cc7038a1b065a0932146c273051a0a4a14ac73714fa08da149c26104d615cc5758244851b09dc13981e709360984026863d0c2e1dbc17e80d3037a09341288685070e127c4818837051a28f430e8978851b241c2ba8baf121109de026864911fd09ce13080c48047009c011856d0d4d038626884d701c204947ac84b884d709ac0f388e1009a192447f9115009a192c46281710c2e1dbc39a81bb0a5e2fd4480426b84d606ec137c261197909ae480804d0c9223fc3b787350a5e0134324863d070e127c69b883684c3013431e876f16820562129c8e1118a240445582df11fd06ee3b781bb0e6d02d605a891284a31d4c0938750849b00dc05786b11449092648482c1120d09167d789230e4e25ea0f1c2c511c101363b787350e6e0414385804d005227d410086ed0bb2104427a83df046e000443f8cf9000242b2026c76f0e1a041401381e30ac6159c21a83531be201341e78308848705043c0836a847f))))) (q (q (q (ReplayFast.packedGroup 6 0x11e48080150272019c4838911003e0a845378e0f0c9e011c28280ed2325011e32788ff0c962434484891300d205840208902802b005402d8302802b005427c80470e21016e02d875b002a13e407781431209016e00a84f90e16016c47f8649121a19e44888249002a13e45a0805b11fe2bbc47086ad118a05c466088fd0e16192448682fb0c2e23ec6be886104b2200c39a8237141a075c377828680b70bec00a8cc109f22bbc356870b0382244400f8b41121a016c066c66b121609242f4823680b7007c1e68654802b005402d870f0a0213b447f89010272244400f890d00ce241c232831480b7240409c89110eb6244c02d8901027224443ad8913002a007c4868067120e21f447f846501c6082466c80cd0b89038e480813912221d6c18740699226016e0ac81b8802b240409c891105361d6c18882a300ce0a7414a89010272244414d875b0622241403382a5003e2434483801511fe119418b8cd10caa01a44814015920204e4488801f121a0a94462862d053a23840b8829b0eb60c440338209054623f4119827d120e026c1e68d0f1212062402d85f710d221ac3d087f5094a069403080150cf6359c3d4405b8c5a05c41198383071206843f78811034a00543d387ab0f1e098c02d88050cfa1ec4071813105c203c20d0c389070608a433e89dc831305c40c481a115da1fba14dc3110189011e023891103c70c2c6a840478536078c2aa804683c713e415e80c4808f13e424484b700020a9414e827d01ae2b7c169860502da34e40238abb03c50c5e00f890d0e56019c48384650e1613e42768901062b240c1888cd112090c46000830f81724452185c01f0607070448842ff827224047d68d5085b327f416c42b7865a0cac01b86af1436113c33282b70e6d03fe00086a304a203fc01b85ef163a438a17dc2fb00cd0a7e14f8c4685f7073c6b242e985ae0b8e2788a431aa10b5e09c8900814725a4051428b801235d205dc12b017504e609c828a85330e747b3428b8e56126c145406780ce2442073c0e708cd088602f8a6a843f198c01dc21f0075023e3b1863d0d522af414c8a25044216c4265808e85331d8c54a420d841a2512125c24b1311045e58a834480270ca400940858df2210444888890e4221cc450880d08862b24031c7490422044418f404f890e2c9c05082d71c86138c027829905c62eb42b385550e66021485486c10a5e355486b8917123e018c5ba408583b244d40428f4108260ba4534404f964e138c05082d71c86045c82c82ef175a159c2aa81d703b2013c4f8816d1aea0b241a8834b0175013e2718487071a0ec42f782c31a523e04174804f07f1045e08b88fa85c7028416b8e4320b24452161c3bb17fd0a662f785f102da0b8c162411781423552039c073022d05262b38bad0aaa27d468b8148850f17dc1c082c483af159c5d6855503ae0b0a08fc28705f5045e14f811e80e3006414c8071022d0bf601c826e85f718c40b88a7285ef1a4c4e54153870e054a179c67d1b79024673a809117c90bc633e8b3685db11943128b30846f1cd439b810514fa0c2411b81fd04b2021210ec21d138d05360a689f082b7093c6ee40f39a3a2e4452a863f0d56056a048c09101e50bae0938f1685d3373c2dc411b826204b408d415782ae0362172c5af17a10b8e7468567096d0b4614c901485830b0448342cb8ee60a9a125c24b12dd0b0647e890d115623140868ec111fd0ac61538a8e8203040439d428f80ea0a647b78ca284a7159c1c8911e82f31bcc0bc422b8abe1cea0eec0d9032608aa0b1c1251649032e27b84bc80fb04cc1478aad0e0100e601c848900fa155454b87e280fb3ffc01c8489082e17bc12987e28073035401c8b2b0aaa077201cc03913e2122409381250aa2032c3f14039891227c40198039024e0354168807d02c61bd2065c0d5059636a420784af019600a2139cca7121d08365da88b283d724d40f58930808f23ec7a18be3003e238405a8047198d079e174820c835f32bc0f341ab9caa18540c28ecd035e06ac13d426f8c8e17a413740db81b6135a112c489120907760008bc483831c640dac9050002359209cc0010381042672a86f309ee01d4171408d8c8e0ee4275808c81ff1d443a9908d1941034603a8ec705ca006414c81391caa03fc05e40c98986089442140c3865a0b240ec82cb019200a420f8c1501a217bc1b682b1018630f480e80010212196c33087370d461d6c3af876105821cec2978bad086a10dc37a89b1138e1be4445888911261f74406885f036a26144c9897912d62d7c16385751c320eb428887f7103506d648089b1182a1bd44e386f91116299416481d90596030c24f84a100aa07746ff827504e6141c15681b514a509ce02a90c302fd077637c888b14ca1284444880d0fba196c0ee809b120e2414481816f0aea384c2888d23011209cc20141dd83ba1be2160c7370eb6243a158c1e103b20344064840d0051091608683108417191435985e904160004122420b8c1a0b0410540179ac6005a116c7690562300c357822c85cf091c14f8c8885cb0b940bcced502f20362172c0751daa05f42ae42e3871a12e216fc24100510b6e3b686b31f490b5e3bc8b2685ab31b486442c788be15dc2e242778af609da02ec1710c6e0a1c33e87b50f62202c3d5805d05c9032e4fd81050202) (ReplayFast.packedGroup 6 0x386c74d8903014e138c45540398d6617a410f889e803f403c00ac0150606006e351875d04923bdc07f8752802b067c008890f002a13dc1488d9911161ffc1818b291c7a1d7412488fd11c2218447d40158002240c3518011121e18c40cf8905002a22ac2798907021a006c444880d1c32306c1ce85e9043e38c200dc01119c5005647f89030d96004448786310002241404d863b0a12224444485bd0ed2209c439880d0b1600542b98587179624241d28213033100563b489031836130c16d8deb045a2f2c1ce8127037a0742008c3030072244c3ad801b002213d43878041002a02843ad81868023007c486803912261d6c0e789070002241400d8011121201044628015115623fc32a80b119e2240a01cc73f018a0704488801b008200547a18555007213d43988391078e0a9c37440398382244400f890d00ce006c0088015012201fa00dc901027224440088159120a1c7c489875b007223f400d807b035d00e60088901027224440ac890518b6008a00dc041002a317c00888c5120204e4455806702b2082447080e502e20882008c041118a00544558045002223f400d88ff00722434023890102722444033806d120d011e00d88ff0082231401c890d002223f4022805b002a22ac270848706660acc4838d51014e3b044888815232615cc0708d6f0bd240741df8e45236d00e600880450082005400f863d122204e402582b11201006e0088045008200543218b71054e006c00f804b1221006e00a80110082190c0228b7102be0a9a008c045002a00443218bf30035004602d8045008e241c02088c5002a22ac47f8011009a1dcc3b3877d1222244c48681390c72119448084e1090e020c01c83d907ae0e041ce84b9177a364c26b4039904e1c6c42e88fb1db600e4482404d808a013400f863d122233c416b404d808a24340268083120204e40558910809b016c0228047120e23fc02088c5002a22ac47085c301462402023ca9109ce1dfc0a3863d02750116022804700cd011602286cb00d23544488875b009a0142034c1e3122201a4086808f1e860312047c901120e005445588fd222a01ec05c88e10412371a034c1e31222244c049806880ff1b2c02080151c860b02034c911008a1b2c020801500d2023c1604069910a0b2c146405b80b6243403480ad120204e448880670ee63d0c483890500fe344473188ff122633640d3407f815a240409c8067122201a400a80b511c208e4282807e816b240c05689010272019c08680151156241c03489111e860824482805b121a01044628285166620f45328a0d10b22dbc5ae88ff08b6017c31681710bee03241c08298815b01a402d80a3921a19e4047ce431221020e14b84e114de4032034c05b0566016c02080151aa2244403489010106190c44284f5057a0a9c0498912810701a4480805b121a0104462890711fa005445588ff05823b0427084870ae613548c98b25140501a602d8d511222241c47e890d0082231400a88ab00d223fc160806d8cd6054c485823d122501a602d8643232617a403681ac80b7010400a801f0c7a28ac4888139120232642f481ff19f200ec025805b054e2a3c44280a30cc9016e31e81ff007633e42f48bc9015a13840518a2880830104022c30b121901060208679122201a447f80450cee1d6c489911503720bf406b4045808219e4488804511c2031c03d875b2229011648080410cf2244429188fd008a240c02d810d120e00544558dc7041202e411888fa80d3016c48380151156010433c89110a4623f40998045021a19141e684650b96216c431883b0f46020c48085051cfe0af407280690169020e02086791222148c02d8083018e2d0406640838082191402283cd03ba19e4488875b12261c74390890b11f617a472281b90aaa1812022c041008a244c105808f2325011639f8083121a007c4888139008a2402041c73f00b6010432286cb0386240409c89110106148c47e40838e7e016c02086450d96070c48081391222020c470809380f6436a041c05b120e005445581330672010432286cb0386240402f808311fe11941c384a7041202e447d91b71a9d020e12d83391202016c48380410c8a067c00a88ab079a13a41dc8265023a1344409885b0ae602d45b180698172082202dc2e900cd011e09c890105263542020c0470082241c17180668083016c020808300d22442041c5350369010602d80470082024c33b86c7010614bc2de875b122606e427a80150912035c0838d57082a34c429380af0072436a049c0151156010448185bd021a23f4099890911fe0c0c00f82ed1219010602d852f008e005402080910107020c488405b80b60c0a041c2ff1ac9016e00a88ab008e010448185bd021a007c486890900d223f402d81330d8e0bb447f40699c86011a02dc8e1002a22ac0238041120616f4086890911fa06ec09985c710b6215c40088451142466426284c30cee13d41d483a70eb6244c077869d120a020c6ab80551c45011e00a88ab1202056409c89051222019c4838209008e23f403488ff00b623846e3857901a6043202dc90102b204e40338209008e23f402d891116aa01ec09740699202056409c80670412011c47e805b1222007c4868907002a22ac0348bb50eb6216c5aa894280b704e4488801f121a019c48380151156193c47f81a90125)) (q (ReplayFast.packedGroup 6 0x41c0088e57121a2dd447f801907f60e7426187bf1126014a012c0b51202041c0088ba1093e185c53288590b8a116c72b811c801b2404083844d0b7a004413e845b1dfe009c01981370902120c0128435003201dc0928121016e3b24004800d0132216c5ae819e813311342de8011004e04dc08380330906006413e845b1dfe120421a8077024a02dc0128ec90012003402a8121120220ec2508531033d01de480844d097e01dc040902b028a044a03bc90104fa02dc03b80551852216c089883b1955009e2de8eff08b62404486844d04fa12fc04c8027089202bc07888ff090a362421a889310be2d7407d8113122630a42bf80bb047d02be01384491202116c2de8eff121a0264083844d003201dc42d8aaf1b1501de480827d16ba03ec489857f1c5a172c297812b00ee044a013c90108b616f477f890d0132041c226801104fa12fc2408483006e02bc0138435003208ec75a862907e61be405e88931852217c5ae8112813312fc04c84bf0b7a0204815810d098a211442d8b5d0b8a051c297819e82cb05740b241bb8312064a0d4c15d159d05960a3819881f303e40d4817b02d200a20acc16502b200da0dcc7771af106d60cc90b1033d063627b8ab0823714cc0dc40418ce219bc098811b0f2a0102096c6350e02224c42f8ad9025a2e4c297846503e203ec67288950f462224406889111061cfc70c83a119d61a7c10a86ce829f119456c81f1029d01664e0889310be2244439861b1f7a14c45d0838304ee0eac0c6881900b202ca0c6c3ab1036207c3c9818d0f3101ee1728127143e27d403d41b3938e087450f8c14814711946d286d5045e06d41d181b30af61ef43d581bb014604cc2148e868377173475e81b98a6e2c520dac4650daa08bc8cf8da507ae0f4c2148df515b217342bd85770a6e1eba0d9c4650b96339405141af889a075408341ad936a02d2070c4250da9034624380e08157137c055400581a200120d5c50d0ad9037628680dc800f143400341a98a1a0a020d3c50d09310696286841c834314342d9419f8a5624120ccc5251209064e29389048313438448241878ab624120bac51d1209033e067890481ab035448241738aaa24120b4c559120905962d4890482c7166448241618b2a24120afc593120905762a7890482b316944824153882e24120a4c40f1209051e4fd89048233123c482400b8bd6002c1df811882871bc40d5409f813e3452032c0c500c902ae08480aa81a313f4068413f81b20b1201ec647007904ee2f782c280e713dc03941398bd63fb2097c24f03cd049e2b38d5880b7095402d411d82ba02d208bc0011225035e0fb80d681a742d406941138a522412008c0112141041e0088272820b00440b240ff8022465a04ec011013903f60088f9281ef004475240f18022140a076c011055903ae008893c81c700443c540db8022142206bc01112c1034e0088994819b004432840c980221962000c001060501c6650874f1859000635180710eba1cd45a880010602032453a40018eba1cd406680710d4600040828309040207f416c86630bde2c7433240cd8eba01c43518ae70e6e1cd46d880c98ea610c47a340c78c5e38da062c0111f66243a05cc8ff120e242470d8902816b004448740b196de2432056c7270e4203f2055ce5518260ec40b18a46814f09b416a406b80d627a2051c13108c1026e0d9821a812717142e3846502d102460ec82c9059a1bc44f8913513c60ddc06d404d809a044a047c2831ba5022e3178d4519660e1c57e8a0b03ea45840b88cf719e61ea42328e86810705c408f825f01d602ca03fc075218501ee39d8ad503b22eb2038c6a30eba0adc3a9406d993a32da034c7611cba2b145f840678bde198202dc569029101465d085f702e6151a026c26102d9012e3bc8a75040a0d8c09f82de808b036454d8044800b001427b8071051d011e0ba8728808b03648a140418d16272a00ac0150073242c00dc00104990056008890f002a231400d84f309ee138c48388ff021a007c3df889303d1007e47f8001120a007c42d81c11222240c70c8c1b073a1acc2f4915f0c1a38c43208193121a03645af8a030a5e1cec6eb8662803f23fc008890f155e07a200dc011121e22ac00f89070072242402088ff0a12189c1818011121e07a444a87a31126217c448888300022414050801b11fa3ec44868133176a011433d85370ae615dc2bd8b1519d61fb41a1404595b219e409980451221010600f80391212137c08680011206241c45589050022243c020888911262254406885f0f46162c525808b0606028447e8fb102662bcc699852f0e76205c16981171219011605088fc808300445a7890e8073007c48388ab002a231400089050022243c35985e90072081c32389030c1a183c1ce83b3032638643df88930f22238472a80f6807317a400f8907115600544628001120a004448788ff0a12267c01c890d08ca07a4449889510be1e8c33c867b1222028447e8fb102662ecc2e585370ae615dc2bd901d162a2eda01cc6410eba2bd47348911006e076c881401f83822a8c4884015833e00444878631002a243400f80a111fa26dc4e088950f4600e427b84ef09be22ac483810d19b62e541698c22807300444878015121a067c00f80a1136e23f44e08889101a224c000890511fe00e44848aa3120e) (ReplayFast.packedGroup 6 0x5ec04040858ace2eb402d80848103020413c4085849e1e14040c17d01fd01de39d80ef02e5019e03a806680e740442718d6b072a0dbc8be81e480df075c71d8733175a093c4f680fd00de03fa036c2e505ba287c65090010fcd019e1c880ca800b001405a401f860a0b42002c06d018a019c631817903de0434002839f1112244c483880d1c7a007c8c9406d84fa031486d82f51ce5019e0d689b701d5018e3478a5880c308940278d31033e064c21785ce809f089425b84bb0ba610bc0cc404b80522eb408084b68093038c39a403d833e06640908bbe806b00d46478188806b054c03340278066086401340338de217bc0c482ce804f076489a8c7d02ea1a22012c69505ed006633081490051004e17781730e75002605a844d0022002400c810700261de46af82410315004e009900e8013004c486900d0e5602d400488ff0026243447089071b122244413888b14ca00944898019089a004438e890b004e0434027808b1201009e05a8c2316e9009605a8013121a002447f801101f600944888027120e36244458a6519ea0182013c011004a24443b080b50032113413e814106ca0c9400640259aa2004e00c80b5089a041c008827d048e009448980010ed6004c485829f06c60c9c01b86af200a03ec1218b4716522e5c21a81aa804b00640088025168e0c0a012c0b5001223fc226827d0032004408382470486241c0f4889310be222c532852f004a04ac2e385790a5e002447f830302e6282c480402584fa00640088107048e0dac3bb83028033004418182ef001b02b447d4009801200f401289130022403c17790da801302d401e890d089a00240128913020e0064025808d09d62424310868d201e0034019838114be0e7401383f8806700f405a844d0096004480780350066240201ac0b5089a041c025808d121200f4486862111c22b9412e8af0804f0124240400d807a009405a844d020e012c0468009120e243400689091226188427584bf00320ed401a83f91dfe112426c80a91a52240438f8027023214bc0cc4035807a02d4226804b0022403c0198011016a1134006813d0012241c01289130096041c0468909007a24343468035005207b421d8621097e0f344808399004e33dc1b68d4b14bd00d61da8035089a13ac083801908da31ac1fc830d086e1c7c08c81590331012e05a844d001204344818011001a04dc095803d121a241c0128913020e006419c827d023a362c4488889112621cc450885f0b8e172c297845b08be012c4848647033600dc1db873b07fe13dc8e6404b816a1a34564872100c62102006c0b5007a24342268009004a244c0088339001a2424310868d0096240c0868084809700f4807804b016a11340838019002209f42758321018201b4764828a80db02d401e844d002200ce0279192801b02d42268009020e023401e890d1b162224406800d073a0912006c0b5089a041c0468647007a002400c827d001a13dc74580331659003601280b5089a0024083808d007a243448389131b162224406811d1206191c00c827d120200340368d1a809702d401e890d089a002448380251226041c00c801104fa01cc480811d1b162224406804b0c8e02344818245001a346c1ce806d87f602041c086971849012e01280b5089a00244838011020e01cc01e890d1226362c449885f111222844488873023a037c00c88e105120ce413e8909201e03bc346867d101e2b240c3867b073a012c481810d10821d24088821100d9012e2758119018230a40cf830d1dfe0fe201ec011020e02d4226803d04fa19341738019048e07240aa8eb51ed2309c025403d85ce1934123822702a21aac01e404b80960b9c00c82470c9a07240aa8a1108e200f443b891119322b54881404b85ce0064123864d0392055436583391a5e2c041b58c2f10ee04dc5154025816a11340838011004a091c32682e70ed6004c58689e7180d00968078011016a1134012812b121a0024483811d009601860508900809703ec05a80110a621be4449885f0b8e2bcc2b9802700d22422012c0b50012241c07d802500aa012c48085310942299444580528097403c0508010804b0024483810704fa223c27b84eb1202240c0868531004a0c0a004c107002202d403b827d00c2002423a804b201d01de22680610012041c008827d09fa050403b8241201e1de42b285e680ef0da43bc900e801313f413e8107003200440a080c11616048c745807701360fe4004859b1af6403c560823b0ef240a404c409b820e004413e847508de00dc11d8ac10133071c0df8203201e1de404d400989fa006412b83f9020612c40048b1a80ef041c00c84fd04fa00440a08b0b02463a2c1da84cf006e2b0411d81c707c2403c3bc85e480c311340838011035e2c240c882eb05cd009e226890309d6041c00c83cd11c209f437c888b1122224c532887310be19f403b80270b9a10fc23184a100c209740108ae50d9a207c1c183ab0bf5009e37c888b14ca113413e802680ef171c013c12b1f0e0302012c0b5089a2404083827d004a009c30b86f9111622244498a65101a217c25084c50986171c02a808104ce04ac61288fe804f009405a844d020e004413e802708b600342e2824710b6211455784c30df20f4447f82e708e211dc513803d14ea055443b8b00804f00941c080b5089a))) (q (q (ReplayFast.packedGroup 6 0x6401b82f9019e077c57b866902a627c200bc0171225007e35b86b5003e058c01b4031962a19f423386d4801705742f4801f1e6a002a00fc6b70d6a00dc06a80390225005e0028901013a1be44458a6511fe1c7c2de872b070e007c24f400b82ba005c0a4815313ea00a400580cf042d007e0c18afd231207d42a34017945e059200ac71f02ba00e40af815d02320662007c0051201002e0a381ba800b00140058007804603ea002c0b5000a003c06c804f000e002c3778e9b002200547cc81cb01f6243447e86fd112a1e8c449885f11122034448887300b619f448385751212292c33d86d30e762cfc1698708802b0784772400f816a002c00a800f024e137c17289f5143e005c124807b1a721d2c4f484d1076230da00bc12713ea0b9426f8f9901f6012c0d2806d13e20e341d8814c801f23f400b8005000e004400a800b1f3203ec00f800f006202fa007c4e3097e092469c804d175a15a42b3873303b202440078a1f027604fa018c09d0df6224c42f8891104e220c4f2890d20ce0ae4051401f80163e6400280070022005c47f809d0df6224c42f889110e6209c44180fb121a241c48488ab0146018c5da86910a1e053a00bc01500163e640278a030d6627c450983bf030a04e4064819519420794271882e802b02d4481800b1f3201140e58007009200c401d8907121223f4002800700221bf4444880d001603ec26183a71496222c391889310be1f543ee83cd055e238439f872b007a19f400a8cef16fa05ac33d80b30f2e005c416878f1a4600fc03280470a5e007a022c00b01f61c8c00280110dfa2224406803109860e7401d80451215013e0058f99232501260058f991219011635985e91c622cd410f404185c202ca01dc0b511fa00140058f9900220274018803b0df634dc444403b800e002c0028f9900220274018803b120d00f6098853715e500ee37d889310be222440688911106240c2fc8f9901f6384c70c890d11fe2b6409683a102160102018c0070219002e489800b006100e60a48f9c8063445448980390062276c39d89f512261c7c0a4819f006b00d406a8f828063244c01880398e3e05ca018c049000f157c5508006803f06347ce400794a2001c05a400f9ad63a34333400b8e3e0892003c9132326001c04384f30abe0984124873b13ea1c7c0a4804f179e05b2003c55f0fe602d407780050456001c0438912800f157c4fa806119a9001647e80b5000a002c6d88567000e019c0078e3d013a2f3404b87011112464c32d8907121a240c40680fb0aea23fc70d812c801f002c17a9114800f002c6d882d3016a001400780fb1c7a007c003812711fa241c455890d077a18a4099888911262254406885f0f460d140868903172a162c546811a800f002c0078db10ace00c401c80b5000a007c0058db10ace003c71e809d0e02222440680311c760c1c0a580fb060a0bd406d80450be209fc003806b0cc6198468c8d7f1c6202e201cc4870b6e00540224031801e38f48c9401f812e003e0058db1006238ec00780e3003e094c0778148803f03bc00780311c76038c0058db105ea46dc2b3830705a602d40028225029206d401e8199033e12ec25b81210866036c757815901fe3f1c30b86fd112a1e8c483801f1bb21c8441c8340801f002c01880ef1b62159c17a8225029206d4007403180160bd4249401f928201f4460400f8ace013c71d400b816a002c007807509ee042413c807f02ce01dc71e806e801f00e439d8157175a002c00780811caa02ac1c6809b003d003e01c873b1c76075c2af85690296159c5d68173001602d40028055095a43242f780311c7a3e0401d807301ba003c0558edc801f072c2f780950e02224c3ea806b0cc20ddc634800f00c901ce12780c313d23cd201dc5ef0d660ecc10786630c2a191c01d403180721cec71d81d7219212b4258805502e6157c297800b016a0014071801f00620ec40428073001e44241fe40859226186c49b8985162222da039c6fb11261f54483871f12821f24460406f8e76055c25c8381020a2b9201cc03900ed00c615d80f2803b22945578052801702d4002873b00ee38f404e855f00162eb42b3801d00e61c04449885f02e614bc47f890d12062d7c483401d80de001439d855f016a01dc71e809d0e0222444418569029600740058bad03ae38ec0ab8173010a02043788e5501ba024c4838099019a0294018819d014e1334076890d04f607ec33186850469029e0fc86671ad6026a052c6f1164a27a48b48fca8133395437886b3077e198c0e981428127036c04a84b900d62722037c0b5000a1cec03b8e3d013a157c380889110e6220c00e800b03ae12b486485ef01263b7405380d104d20e741bb83bf0cc2033434281c5121a241c30f80a4803f157c0b981a1175a15a471d80e3003e052c037809506620374094401f8bde3e0c33086630826451a005c73b02ae159c5d6855f0a5e02d400289db1c7a026403a801f019202a480884e3072a0dbc4f2800b09a215cc08a889310be02c405f40a98e76276c71e855f013a05cc29780b5000a1c04449885f13ca24344818b5f11fd026639d855f13b638f429780b5000a026204dc0150971026604e87011126217c486866b057d024e05a80050e7638f404e855f0e02224c42f81730a5e243448380930aea08340f5408184f2) (ReplayFast.packedGroup 5 0x217c125896f003a002c2e24019800603ec0cb8022801f1c9c48c4007816a003c0038002801f23f400780190006006c00080fb0362031c17a824f018627a401284bf056a01c400f8f570eb2072c01b83130df22e8421d888b112622541c48a6510be1e8c250805504ea09f4483890d121201640f982ab14bd009600780190006006c00080fb0362031c12782f50056014c44588911112224c5328873101a217c29c849f094209dc1c180551bfe09d401281cb121a04344818909058e392c69182f0804b000c17a824f018627a400080fb0bd200944a2813501ed00ae00c8906804b0bd4001824f018603ec00285e9140609bc03981a702fd007e17a824f0366280a00dc90b0036000a00cc0970007244c38f80b5122623f40028003004a004437e889310be222c3ff8a6513b6196c00c86cb0e56241c015874511c224046a28f77003e33ca015c003120e276c00c802500221bf444a87a31116299432d86cb0e56003c4708cb303e6351467940258032276c86d803505ea2b3c111818702d2430200fc53f03010076449885f111629942988cf508d1006605a88fd003a007c00c800f121a000c07189130e3e005c31486f91126217c55780250e920cf4725831d0fe10096314867b00221d142c285830df222543d188911106222c53288e11a8a2c54469401f80a62434007889310be244c34a8693003219f433d86cd04e2009459f8cf70b9900660018906802f1cdc39a81691b61005629e8d428007244c001871f02ba1fca001c91321b6244c8c980150005002e21e843f04d5000e48990db016a0abc2de80050e56000c497893b0c521be44458a650ffe1c7c0d4801111ca19f40d18043030605ac2a382a88007006401c801f121a464c00b83cd0b7a18a46c5888b1122222444a87ff110621cc450803111d6004438f8d01001625ac2fd86ff000600b4220843d01661d246d286d50fca0cec2a240038dfe21cc31485fb0f4600bc015831d0e92043c1a1823301661f9440c818f00060eaa017c6ff005e1a742c78851016500c640688a10ffe2994314871f0b1a060c0088017079a16f439588e10c5219f468087b10062151c3e68e29165e28040444039803e24348c98017079a16f400280d712aa00644748011138222444448895110621cc45087a30cfa1c7c2c6800b12b61bfc34d802f063608bc36a80e101cd00be4e0888b0ffe1ee4041802f0082381200fc90d2326005c00c800f0d261a341e685bd0e5618a46c5888b112a219453287a30e3e1d043a1800b12d6348406980e90cfa09ac0c180510f620e0c6f040198e3e06a200bc0170169002e2f4815d0016007c0b181611e6a)) (q (ReplayFast.packedGroup 4 0x224c42f889110e628045d084e50706160459b4005922600344868d7d000a004400580070011002e0088629055e001400083390e56270444587ff000e231447081710345001e00082ef1d3a3684425815b025e088c63e80f90e3e00cc10c4005a22a24346be8003000e00140098cd70015004e00980051202238445588c500be047a002c0070006335c0024007800e1c7c00580151219002e00082ef049e005c005818702d200a40ec8c3b04460d2c07a40158006001c00981050df2224c42f888b0ffe219448382911202238445588c500be05c42a18e2300ae0bcc2fb401398fe436c008c71f00160004177818702d200a40ec824102ee009a005cec50001001e38f800580260002001c849000302d4003801900060014395801b0002196c00888e101f6002c48088fd0dfa222c5328539002a072c449885f112221cc3ff8907011e14c413b80211a26127c43d83830d060b1c59b89088017004400086fd11161ffc53288e101f6240400a8727120e14c4689849f001624ec4ec86290345002e07d88e100021bf4483888b14ca14c424f8ccb0e4e00542fc8891104e1e7c3ff865b0a72022c04f8383011e1eb43ca88330016243407288ff00ba0234462400b90321bf44458a650a7214c4449885f1112203400582c7075a0912005c5311126) (q (ReplayFast.packedGroup 2 0x1e489800580061c7c0dc8000800702d4000800514822434005800d00060014483800903961bec4459193000223843b080fb067201e40e6800f14ca332c2988903000e2422006c00501f606dc00080691cba1d8435985e904a243aa005c00501420002003c6290df22224406816f111619f45328cb31a8a) (ReplayFast.packedGroup 0 0xc0c0018005022e00040038c390925)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h61 h64 h91 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u50 := (R (R (R Z4070 u27 27) u91 91) u114 114)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1097 70),Z1851,Z2621⟩,⟨⟨Z474,Z3828,Z474,Z474⟩,Z1387,(R Z2061 u72 72),(R u54 (R u50 Z2771 50) 54)⟩,⟨⟨(R u70 Z676 70),(R (R Z4066 u27 27) u91 91),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1522,Z2269,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4138,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1693,Z2389,Z3310⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3652,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1150 71),(R u6 Z1918 6),Z2652⟩,⟨⟨Z532,Z3880,Z532,Z532⟩,Z1419,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2833⟩,⟨⟨(R u71 Z727 71),Z4084,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1562,Z2317,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z973,Z4161,Z973,Z973⟩,Z1751,Z2416,Z3337⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3716,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1200,(R u7 Z1976 7),Z2680⟩,⟨⟨Z579,Z4031,Z579,Z579⟩,Z1465,Z2188,Z2853⟩,⟨⟨Z784,Z4101,Z784,Z784⟩,(R Z1610 u64 64),Z2341,(R u61 Z3225 61)⟩,⟨Z999,Z1789,Z2444,Z3388⟩⟩,⟨⟨⟨Z440,Z3763,Z440,Z440⟩,(R (R Z1292 u25 25) u58 58),Z2022,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u6 Z635 6),(R (R Z4048 u27 27) u91 91),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1493,Z2252,Z2904⟩,⟨⟨(R u65 Z835 65),Z4120,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1634,Z2368,Z3294⟩,⟨Z1048,Z1831,Z2484,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1113 7),Z1881,Z2636⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3858,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1391,(R u121 Z2096 121),Z2808⟩,⟨⟨Z686,(R (R Z4071 u27 27) u91 91),Z686,Z686⟩,Z1528,Z2274,Z3098⟩,⟨⟨Z902,Z4143,Z902,Z902⟩,(R u50 Z1710 50),Z2394,Z3314⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3658,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1156 71),(R u54 (R u6 Z1924 6) 54),(R u50 Z2658 50)⟩,⟨⟨Z554,Z4016,Z554,Z554⟩,(R Z1423 u91 91),Z2150,Z2837⟩,⟨⟨Z735,Z4088,Z735,Z735⟩,Z1570,(R Z2326 u125 125),(R u61 Z3129 61)⟩,⟨⟨Z979,Z4165,Z979,Z979⟩,Z1763,Z2421,Z3352⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3722,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1210 u72 72),(R u71 Z1993 71),Z2690⟩,⟨⟨Z609,Z4035,Z609,Z609⟩,(R Z1476 u125 125),(R (R Z2195 u44 44) u59 59),Z2857⟩,⟨⟨(R Z790 u72 72),Z4107,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1618,Z2354,(R (R Z3236 u59 59) u64 64)⟩,⟨Z1003,(R Z1797 u67 67),(R Z2459 u64 64),Z3415⟩⟩,⟨⟨⟨Z451,Z3782,Z451,Z451⟩,Z1298,(R Z2034 u8 8),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z648 6),Z4052,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1508,Z2257,(R Z2909 u118 118)⟩,⟨⟨(R u50 Z849 50),Z4124,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1638,Z2374,Z3298⟩,⟨(R Z1055 u69 69),Z1837,(R u121 Z2525 121),Z3498⟩⟩⟩,⟨⟨⟨⟨Z161,Z3615,Z161,Z161⟩,(R u7 Z1127 7),Z1889,(R Z2644 u123 123)⟩,⟨⟨Z513,Z3862,Z513,Z513⟩,Z1395,(R u121 Z2104 121),Z2813⟩,⟨⟨(R u7 Z703 7),(R (R Z4075 u27 27) u91 91),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1533,(R Z2298 u41 41),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z925,Z4153,Z925,Z925⟩,Z1730,Z2408,Z3318⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3670,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1178,(R u70 Z1940 70),(R u50 Z2662 50)⟩,⟨⟨Z565,Z4021,Z565,Z565⟩,(R u61 Z1444 61),Z2161,Z2841⟩,⟨⟨Z755,Z4092,Z755,Z755⟩,(R Z1582 u91 91),Z2330,(R u54 Z3178 54)⟩,⟨Z987,Z1774,Z2427,Z3375⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3750,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1251 121),(R u71 Z2000 71),(R Z2694 u114 114)⟩,⟨⟨Z618,Z4039,Z618,Z618⟩,(R Z1480 u125 125),(R Z2217 u123 123),Z2869⟩,⟨⟨(R u1 Z798 1),Z4111,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1623,Z2359,(R (R Z3258 u123 123) u125 125)⟩,⟨Z1032,Z1802,Z2466,Z3430⟩⟩,⟨⟨⟨Z459,Z3787,Z459,Z459⟩,Z1312,Z2043,(R u54 Z2757 54)⟩,⟨⟨Z656,Z4058,Z656,Z656⟩,Z1512,Z2261,(R u121 Z2943 121)⟩,⟨⟨(R u50 Z860 50),Z4129,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u65 Z1673 65),Z2381,Z3302⟩,⟨(R u54 (R u6 Z1073 6) 54),Z1841,(R u121 Z2532 121),Z3510⟩⟩⟩,⟨⟨⟨⟨Z187,Z3642,Z187,Z187⟩,(R u71 Z1142 71),(R Z1900 u69 69),(R u50 Z2648 50)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3866,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1415,Z2112,Z2819⟩,⟨⟨(R u71 Z720 71),Z4079,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1538,Z2307,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4157,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R (R Z1744 u66 66) u114 114),Z2412,Z3328⟩⟩,⟨⟨⟨Z368,Z3708,Z368,Z368⟩,Z1193,(R Z1952 u118 118),Z2666⟩,⟨⟨Z575,Z4027,Z575,Z575⟩,Z1457,(R Z2167 u122 122),Z2846⟩,⟨⟨Z772,Z4097,Z772,Z772⟩,Z1587,Z2334,(R (R Z3208 u118 118) u125 125)⟩,⟨Z993,Z1780,Z2432,Z3382⟩⟩,⟨⟨⟨Z428,Z3759,Z428,Z428⟩,(R Z1263 u91 91),Z2005,(R Z2699 u114 114)⟩,⟨⟨(R Z627 u69 69),Z4044,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1485,(R Z2221 u123 123),Z2892⟩,⟨⟨(R u65 Z828 65),Z4115,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1627,Z2363,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1039,(R Z1825 u44 44),Z2472,Z3445⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3816,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1320 u122 122),Z2051,(R u54 (R u50 Z2764 50) 54)⟩,⟨⟨(R u70 Z668 70),Z4062,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1517,Z2265,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z873,Z4134,Z873,Z873⟩,(R u65 Z1681 65),Z2385,Z3306⟩,⟨(R u70 Z1086 70),Z1847,Z2594,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1100 70),(R Z1875 u5 5),Z2626⟩,⟨⟨Z478,Z3829,Z478,Z478⟩,Z1388,(R Z2062 u72 72),(R u54 Z2777 54)⟩,⟨⟨(R u70 Z677 70),(R (R Z4067 u27 27) u91 91),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1523,Z2270,Z3095⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4139,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R u50 Z1701 50),Z2390,Z3311⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3653,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),(R u6 Z1920 6),Z2653⟩,⟨⟨(R Z550 u44 44),Z3881,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1420,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2834⟩,⟨⟨(R u71 Z729 71),Z4085,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1563,Z2320,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z976,Z4162,Z976,Z976⟩,Z1752,Z2418,Z3339⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3718,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1202,(R u7 Z1978 7),Z2681⟩,⟨⟨Z580,Z4032,Z580,Z580⟩,Z1466,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2854⟩,⟨⟨(R Z786 u72 72),Z4102,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1612 u64 64),Z2342,(R u61 Z3226 61)⟩,⟨Z1000,(R Z1794 u67 67),Z2450,Z3390⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3764,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1293 u25 25) u58 58),Z2025,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u6 Z641 6),Z4049,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1494,Z2253,(R Z2906 u118 118)⟩,⟨⟨(R u65 Z837 65),Z4121,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1635,Z2369,Z3295⟩,⟨(R Z1051 u69 69),Z1832,Z2485,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3603,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),Z1883,Z2639⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,Z1392,(R u121 Z2098 121),Z2810⟩,⟨⟨(R u7 Z691 7),(R (R Z4072 u27 27) u91 91),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1529,Z2275,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z905,Z4144,Z905,Z905⟩,Z1720,Z2395,Z3315⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3660,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,(R u54 (R u6 Z1925 6) 54),(R u50 Z2659 50)⟩,⟨⟨Z555,(R (R Z4017 u27 27) u91 91),Z555,Z555⟩,(R Z1424 u91 91),Z2154,Z2838⟩,⟨⟨Z739,Z4089,Z739,Z739⟩,Z1575,(R Z2327 u125 125),Z3158⟩,⟨⟨Z981,Z4166,Z981,Z981⟩,(R Z1768 u3 3),Z2422,Z3353⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3735,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1212 u72 72),(R u71 Z1994 71),Z2691⟩,⟨⟨Z610,Z4036,Z610,Z610⟩,(R Z1477 u125 125),Z2201,Z2859⟩,⟨⟨(R Z791 u72 72),Z4108,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1620,Z2356,Z3245⟩,⟨Z1004,(R Z1798 u67 67),(R (R Z2460 u44 44) u64 64),Z3424⟩⟩,⟨⟨⟨Z453,Z3783,Z453,Z453⟩,Z1300,(R Z2035 u8 8),(R u54 (R u50 Z2754 50) 54)⟩,⟨⟨(R u6 Z650 6),Z4053,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1509,Z2258,Z2910⟩,⟨⟨(R u50 Z854 50),Z4126,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1639,Z2376,Z3299⟩,⟨(R Z1056 u69 69),Z1838,(R u121 Z2528 121),Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3616,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1129 7),Z1890,(R Z2645 u123 123)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3863,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1412,(R u121 Z2106 121),Z2814⟩,⟨⟨(R u7 Z706 7),(R (R Z4076 u27 27) u91 91),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1534,Z2303,(R Z3104 u122 122)⟩,⟨⟨Z928,Z4154,Z928,Z928⟩,(R Z1741 u66 66),Z2409,Z3319⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1181,(R u70 Z1944 70),(R u50 Z2663 50)⟩,⟨⟨Z566,Z4022,Z566,Z566⟩,(R Z1449 u25 25),(R Z2164 u122 122),Z2843⟩,⟨⟨Z758,Z4093,Z758,Z758⟩,(R Z1583 u91 91),Z2331,Z3200⟩,⟨Z990,Z1775,Z2429,Z3376⟩⟩,⟨⟨⟨Z417,Z3756,Z417,Z417⟩,(R u121 Z1252 121),(R u71 Z2002 71),(R Z2695 u114 114)⟩,⟨⟨Z619,Z4040,Z619,Z619⟩,Z1481,Z2218,(R u54 Z2875 54)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4112,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1624,Z2360,(R (R Z3259 u123 123) u125 125)⟩,⟨Z1034,(R Z1820 u44 44),Z2467,Z3434⟩⟩,⟨⟨⟨Z460,Z3789,Z460,Z460⟩,(R Z1317 u122 122),Z2045,(R u54 (R u50 Z2758 50) 54)⟩,⟨⟨(R u70 Z661 70),Z4059,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1513,Z2262,(R u121 Z2944 121)⟩,⟨⟨(R u50 Z863 50),Z4130,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u65 Z1675 65),Z2382,Z3303⟩,⟨(R u6 Z1074 6),Z1842,(R Z2537 u114 114),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3644,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1144 71),(R Z1901 u69 69),(R u50 Z2649 50)⟩,⟨⟨Z527,Z3868,Z527,Z527⟩,Z1416,Z2117,Z2823⟩,⟨⟨(R u71 Z721 71),Z4080,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1543,Z2309,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4158,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R (R Z1745 u66 66) u114 114),Z2413,Z3331⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3710,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1194,Z1958,Z2667⟩,⟨⟨Z576,Z4028,Z576,Z576⟩,Z1459,(R Z2168 u122 122),Z2847⟩,⟨⟨Z775,Z4098,Z775,Z775⟩,Z1589,Z2335,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨Z995,Z1783,Z2433,Z3384⟩⟩,⟨⟨⟨Z431,Z3760,Z431,Z431⟩,Z1269,Z2011,Z2700⟩,⟨⟨(R Z628 u69 69),Z4045,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1487,(R Z2222 u123 123),Z2893⟩,⟨⟨(R u65 Z830 65),Z4117,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1628,Z2365,Z3291⟩,⟨Z1041,Z1827,Z2473,Z3446⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3817,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1321 u122 122),Z2054,(R u54 (R u50 Z2765 50) 54)⟩,⟨⟨(R u70 Z670 70),(R (R Z4063 u27 27) u91 91),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1518,Z2266,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z876,Z4135,Z876,Z876⟩,(R u65 Z1682 65),Z2386,Z3307⟩,⟨(R u70 Z1089 70),Z1848,(R (R Z2615 u49 49) u59 59),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3569,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1105 u118 118),Z1879,Z2627⟩,⟨⟨Z481,Z3830,Z481,Z481⟩,Z1389,(R Z2063 u72 72),Z2806⟩,⟨⟨(R u70 Z679 70),(R (R Z4068 u27 27) u91 91),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1525,Z2271,Z3096⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4141,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1704,Z2392,Z3312⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3654,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),(R u54 (R u6 Z1921 6) 54),Z2654⟩,⟨⟨(R Z552 u44 44),Z3883,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1421,(R (R Z2142 u41 41) u58 58),Z2835⟩,⟨⟨(R u71 Z730 71),Z4086,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1564,(R Z2323 u125 125),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z977,Z4163,Z977,Z977⟩,Z1754,Z2419,Z3341⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3719,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1204,(R u71 Z1988 71),Z2682⟩,⟨⟨Z583,(R (R Z4033 u27 27) u91 91),Z583,Z583⟩,Z1468,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2855⟩,⟨⟨(R Z787 u72 72),Z4103,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1613 u64 64),Z2348,(R u61 Z3227 61)⟩,⟨Z1001,(R Z1795 u67 67),(R (R Z2456 u44 44) u64 64),Z3412⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3776,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1295 u58 58),Z2028,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u6 Z644 6),Z4050,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1505,Z2254,(R Z2907 u118 118)⟩,⟨⟨Z840,Z4122,Z840,Z840⟩,Z1636,Z2371,Z3296⟩,⟨(R Z1053 u69 69),Z1833,Z2486,Z3483⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3610,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1118 7),Z1884,(R Z2641 u123 123)⟩,⟨⟨Z504,Z3860,Z504,Z504⟩,Z1393,(R u121 Z2100 121),Z2811⟩,⟨⟨(R u7 Z694 7),(R (R Z4073 u27 27) u91 91),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1530,Z2276,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z911,Z4145,Z911,Z911⟩,Z1721,Z2401,Z3316⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3661,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1163,(R u70 Z1935 70),(R u50 Z2660 50)⟩,⟨⟨Z557,Z4018,Z557,Z557⟩,(R Z1426 u91 91),Z2156,Z2839⟩,⟨⟨Z749,Z4090,Z749,Z749⟩,Z1576,(R Z2328 u125 125),(R u61 (R u54 Z3166 54) 61)⟩,⟨⟨Z985,Z4167,Z985,Z985⟩,(R Z1769 u3 3),Z2424,Z3372⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3742,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1213 u72 72),(R u71 Z1997 71),Z2692⟩,⟨⟨Z613,Z4037,Z613,Z613⟩,(R Z1478 u125 125),Z2203,(R u54 Z2862 54)⟩,⟨⟨Z792,Z4109,Z792,Z792⟩,Z1621,Z2357,Z3246⟩,⟨Z1009,Z1799,(R (R Z2461 u44 44) u64 64),Z3425⟩⟩,⟨⟨⟨Z454,Z3784,Z454,Z454⟩,Z1303,Z2038,(R u54 Z2755 54)⟩,⟨⟨(R u6 Z651 6),Z4055,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1510,Z2259,(R Z2911 u118 118)⟩,⟨⟨Z856,Z4127,Z856,Z856⟩,Z1640,Z2377,Z3300⟩,⟨Z1057,Z1839,(R u121 Z2529 121),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3618,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1130 7),Z1892,(R Z2646 u123 123)⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3864,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1413,(R u121 Z2107 121),Z2815⟩,⟨⟨(R u71 Z714 71),Z4077,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1536,Z2304,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z931,Z4155,Z931,Z931⟩,(R (R Z1742 u66 66) u114 114),Z2410,Z3320⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3696,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1186 u8 8),(R u70 Z1946 70),Z2664⟩,⟨⟨Z569,Z4024,Z569,Z569⟩,Z1455,Z2165,Z2844⟩,⟨⟨(R Z760 u8 8),Z4094,(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1585 u91 91),Z2332,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨Z991,Z1777,Z2430,Z3378⟩⟩,⟨⟨⟨Z421,Z3757,Z421,Z421⟩,(R u121 Z1260 121),(R u71 Z2003 71),(R Z2696 u114 114)⟩,⟨⟨Z622,Z4042,Z622,Z622⟩,Z1482,(R Z2219 u123 123),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z821 65),Z4113,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1625,Z2361,(R (R Z3260 u123 123) u125 125)⟩,⟨Z1035,(R Z1823 u44 44),Z2468,Z3437⟩⟩,⟨⟨⟨Z463,Z3791,Z463,Z463⟩,(R Z1318 u122 122),Z2048,(R u54 (R u50 Z2759 50) 54)⟩,⟨⟨(R u70 Z664 70),Z4060,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1514,Z2263,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z866 u2 2),Z4131,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u65 Z1676 65),Z2383,Z3304⟩,⟨(R u54 (R u6 Z1076 6) 54),Z1844,(R u54 (R u50 Z2560 50) 54),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3645,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1146 71),(R Z1902 u69 69),(R u50 Z2650 50)⟩,⟨⟨Z528,Z3870,Z528,Z528⟩,Z1417,Z2135,Z2824⟩,⟨⟨(R u71 Z723 71),Z4081,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1544,Z2311,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4159,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1746,Z2414,Z3333⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3712,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1196,(R u7 Z1965 7),Z2678⟩,⟨⟨Z577,Z4029,Z577,Z577⟩,Z1460,(R Z2169 u122 122),Z2849⟩,⟨⟨Z777,Z4099,Z777,Z777⟩,Z1595,Z2336,(R (R Z3210 u118 118) u122 122)⟩,⟨Z997,Z1784,Z2435,Z3385⟩⟩,⟨⟨⟨Z433,Z3761,Z433,Z433⟩,Z1283,Z2016,Z2738⟩,⟨⟨(R Z631 u69 69),Z4046,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1488,Z2250,Z2902⟩,⟨⟨(R u65 Z832 65),Z4118,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1629,Z2366,Z3292⟩,⟨Z1043,Z1828,Z2482,Z3456⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3823,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1375,(R Z2059 u72 72),(R u54 (R u50 Z2766 50) 54)⟩,⟨⟨(R u70 Z673 70),(R (R Z4064 u27 27) u91 91),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1519,Z2267,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z882,Z4136,Z882,Z882⟩,(R u65 Z1684 65),Z2387,Z3308⟩,⟨(R u70 Z1091 70),Z1849,(R (R Z2616 u49 49) u59 59),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,Z1880,Z2630⟩,⟨⟨Z487,Z3854,Z487,Z487⟩,Z1390,(R u121 Z2093 121),Z2807⟩,⟨⟨Z682,(R (R Z4069 u27 27) u91 91),Z682,Z682⟩,Z1526,Z2272,Z3097⟩,⟨⟨Z898,Z4142,Z898,Z898⟩,(R u50 Z1707 50),Z2393,Z3313⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3656,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),(R u6 Z1923 6),Z2655⟩,⟨⟨(R Z553 u44 44),Z4015,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1422 u91 91),(R (R Z2143 u44 44) u58 58),Z2836⟩,⟨⟨(R u71 Z732 71),Z4087,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1569,(R Z2325 u125 125),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z978,Z4164,Z978,Z978⟩,Z1760,Z2420,Z3351⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3721,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1207,(R u71 Z1991 71),Z2683⟩,⟨⟨(R Z602 u5 5),Z4034,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1471,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2856⟩,⟨⟨(R Z789 u72 72),Z4105,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1617,Z2353,Z3231⟩,⟨Z1002,(R Z1796 u67 67),(R (R Z2458 u44 44) u64 64),Z3413⟩⟩,⟨⟨⟨Z450,Z3780,Z450,Z450⟩,Z1296,(R Z2033 u8 8),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4051,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1506,Z2255,(R Z2908 u118 118)⟩,⟨⟨Z845,Z4123,Z845,Z845⟩,Z1637,Z2372,Z3297⟩,⟨(R Z1054 u69 69),Z1836,Z2487,Z3491⟩⟩⟩,⟨⟨⟨⟨Z141,Z3613,Z141,Z141⟩,(R u7 Z1120 7),Z1886,(R Z2642 u123 123)⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,Z1394,(R u121 Z2102 121),Z2812⟩,⟨⟨(R u7 Z695 7),(R (R Z4074 u27 27) u91 91),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1531,(R u61 Z2279 61),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4146,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1724,Z2404,Z3317⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3663,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1172,(R u70 Z1938 70),(R u50 Z2661 50)⟩,⟨⟨Z560,Z4020,Z560,Z560⟩,Z1428,Z2158,Z2840⟩,⟨⟨Z752,Z4091,Z752,Z752⟩,(R Z1581 u91 91),Z2329,(R u61 (R u54 Z3167 54) 61)⟩,⟨Z986,Z1773,Z2425,Z3373⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3749,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1249 121),(R u71 Z1999 71),Z2693⟩,⟨⟨Z616,Z4038,Z616,Z616⟩,(R Z1479 u125 125),Z2214,(R u54 Z2863 54)⟩,⟨⟨(R u1 Z795 1),Z4110,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1622,Z2358,Z3247⟩,⟨(R Z1027 u5 5),Z1800,Z2464,Z3427⟩⟩,⟨⟨⟨Z457,Z3786,Z457,Z457⟩,Z1307,Z2042,(R u54 Z2756 54)⟩,⟨⟨(R u6 Z653 6),Z4057,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1511,Z2260,(R u121 Z2942 121)⟩,⟨⟨(R u50 Z858 50),Z4128,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u65 Z1670 65),Z2378,Z3301⟩,⟨(R u6 Z1069 6),Z1840,(R u121 Z2531 121),Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3619,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1139 71),Z1895,Z2647⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3865,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1414,(R u121 Z2109 121),Z2817⟩,⟨⟨(R u71 Z717 71),Z4078,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1537,Z2306,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z937,Z4156,Z937,Z937⟩,(R (R Z1743 u66 66) u114 114),Z2411,Z3321⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3707,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1190,(R u70 Z1949 70),Z2665⟩,⟨⟨Z574,Z4026,Z574,Z574⟩,Z1456,(R Z2166 u122 122),Z2845⟩,⟨⟨Z771,Z4096,Z771,Z771⟩,(R Z1586 u91 91),Z2333,(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨Z992,Z1778,Z2431,Z3380⟩⟩,⟨⟨⟨Z424,Z3758,Z424,Z424⟩,(R u121 Z1261 121),(R u71 Z2004 71),(R Z2697 u114 114)⟩,⟨⟨Z625,Z4043,Z625,Z625⟩,Z1483,(R Z2220 u123 123),Z2890⟩,⟨⟨(R u65 Z824 65),Z4114,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1626,Z2362,(R Z3261 u125 125)⟩,⟨Z1037,(R Z1824 u44 44),Z2469,Z3441⟩⟩,⟨⟨⟨Z466,Z3810,Z466,Z466⟩,(R Z1319 u122 122),Z2049,(R u54 (R u50 Z2760 50) 54)⟩,⟨⟨(R u70 Z667 70),Z4061,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1516,Z2264,Z3052⟩,⟨⟨Z872,Z4132,Z872,Z872⟩,(R u65 Z1679 65),Z2384,Z3305⟩,⟨(R u54 (R u6 Z1077 6) 54),Z1846,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3651,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1148 71),Z1905,(R u50 Z2651 50)⟩,⟨⟨Z529,Z3875,Z529,Z529⟩,Z1418,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2832⟩,⟨⟨(R u71 Z726 71),Z4082,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1555 u27 27),Z2315,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z951,Z4160,Z951,Z951⟩,Z1748,Z2415,Z3335⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3713,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1198,(R u7 Z1967 7),Z2679⟩,⟨⟨Z578,Z4030,Z578,Z578⟩,Z1462,Z2170,Z2850⟩,⟨⟨Z781,Z4100,Z781,Z781⟩,(R Z1609 u64 64),Z2340,Z3211⟩,⟨Z998,Z1786,Z2439,Z3386⟩⟩,⟨⟨⟨Z437,Z3762,Z437,Z437⟩,(R (R Z1291 u25 25) u58 58),Z2019,Z2745⟩,⟨⟨Z633,Z4047,Z633,Z633⟩,Z1492,Z2251,Z2903⟩,⟨⟨(R u65 Z834 65),Z4119,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1633,Z2367,Z3293⟩,⟨Z1045,Z1830,Z2483,Z3469⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3825,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1386,(R Z2060 u72 72),(R u54 (R u50 Z2770 50) 54)⟩,⟨⟨(R u70 Z674 70),(R (R Z4065 u27 27) u91 91),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1520,Z2268,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4137,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1687,Z2388,Z3309⟩,⟨(R u70 Z1095 70),Z1850,(R (R Z2618 u49 49) u59 59),Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
