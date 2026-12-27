import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140754603065534) (lf 286739) (lf 286739)) (node (lf 10846892702916925472774) (lf 13422878792) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125907840344261) (lf 69825364451359)) (node (node (lf 1433735) (lf 3522851) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 128654135607336) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12175256455500821782594) (lf 61029808365639)) (node (node (lf 18143619768341) (lf 3178833) (lf 18143619768341) (lf 18143619768341)) (lf 12617810068) (lf 941365585509941392) (lf 1071986469458493610)) (node (node (lf 4228112411) (lf 3424633) (lf 4228112411) (lf 4228112411)) (lf 16980091037) (lf 119311441764553) (lf 17248936145))) (node (node (node (lf 172037) (lf 3326211) (lf 172037) (lf 172037)) (node (lf 31339370061861) (lf 16912539772) (lf 31339370061861) (lf 31339370061861)) (lf 56630687948871) (lf 6376005665)) (node (node (lf 1543675923) (lf 3522861) (lf 1543675923) (lf 1543675923)) (node (lf 11879686309) (lf 119860189937736) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 131407143297191)) (node (node (lf 7969822186296669536392) (lf 3359067) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1405189058262794264) (lf 14430134467) (lf 15906726093)) (node (node (lf 1318945) (lf 3408255) (lf 1318945) (lf 1318945)) (lf 17114325167) (lf 1794139) (lf 811059))) (node (node (node (lf 40134926082057) (lf 3293453) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 14630920282) (lf 128104984289445) (lf 128104984289445)) (lf 8486466157489772093574) (lf 15772459235)) (node (node (lf 46730922074131) (lf 3178813) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 125358687682646) (lf 7449600047) (lf 7449600047)) (lf 15906611405) (lf 16712016101)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (lf 34638576115755) (lf 117112149942421) (lf 69826438324327)) (node (node (lf 3422855203) (lf 12482723845) (lf 3422855203) (lf 3422855203)) (lf 4765294659) (lf 120410684874907) (lf 140754200363224))) (node (node (node (lf 1286277) (lf 3277079) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 116558433779736) (lf 58827831861283) (lf 58827831861283)) (lf 128107668906183) (lf 1603340847750348836)) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 3288703017) (lf 139653278580836) (lf 3288703017) (lf 3288703017)) (lf 16040730831) (lf 59930564976683)) (node (node (lf 10537361557) (lf 3195245) (lf 10537361557) (lf 10537361557)) (lf 104466155389082) (lf 1540282755446259734) (lf 16040911023)) (node (node (lf 10773096719422698307588) (lf 16643981317) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 46734143692867) (lf 1135028616763637916) (lf 140754468831420)))) (node (node (node (node (lf 1204357) (lf 141304359002361) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 14362402902) (lf 11745435815) (lf 11745435815)) (lf 8412634141899923931268) (lf 122610245099727)) (node (node (lf 1695919) (lf 3227943) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 109963645616186) (lf 7315234859) (lf 7315234859)) (lf 120410416455883) (lf 13208364209366475784230)) (node (node (lf 10330320810210796666888) (lf 3375445) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416508055) (lf 5704933443) (lf 68726792478821)) (node (node (lf 6375858207) (lf 3539321) (lf 6375858207) (lf 6375858207)) (lf 4228341791) (lf 119311441666201) (lf 17248919761))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145800) (lf 10201735192) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 118210990497987) (lf 193520355377184)) (node (node (lf 3422740499) (lf 3309873) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 136352864600136) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 3277151) (lf 50031738724379) (lf 50031738724379)) (lf 12416524441) (lf 8043744303020015894674) (lf 130307900350637)) (node (node (lf 270367) (lf 3539327) (lf 270367) (lf 270367)) (lf 4228358177) (lf 1558297154224209946) (lf 1851602))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521225897) (lf 15436226662) (lf 128105521225897) (lf 128105521225897)) (lf 40136939708425) (lf 15504007363)) (node (node (lf 10182981046450943836164) (lf 3309887) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819243183) (lf 138552827412566) (lf 12819243183) (lf 12819243183)) (lf 5436465223) (lf 136904835899561)) (node (node (lf 981871590655615122) (lf 3359079) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 87650737709102135901454371) (lf 14227767301) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 97322144410151951708749891) (lf 990912328639266970) (lf 2072701))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 126454038577176) (lf 102816082665643) (lf 102816082665643)) (lf 128107668906181) (lf 130307497681093)) (node (node (lf 10256777031044682629126) (lf 3342663) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879686313) (lf 139653412798566) (lf 11879686313) (lf 11879686313)) (lf 14966972615) (lf 13355929156955920744490)) (node (node (lf 12684894365) (lf 3211631) (lf 12684894365) (lf 12684894365)) (lf 8389107771) (lf 119311441748119) (lf 131407411994831)) (node (node (lf 11611185315) (lf 17046683653) (lf 11611185315) (lf 11611185315)) (lf 46734412161093) (lf 6376087631) (lf 69826438225983)))) (node (node (node (node (lf 1335431) (lf 141304291885304) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 15301927012) (lf 127005338427555) (lf 127005338427555)) (lf 1630279) (lf 140202699612319)) (node (node (lf 270353) (lf 3457321) (lf 270353) (lf 270353)) (node (lf 4094009381) (lf 125356808634426) (lf 4094009381) (lf 4094009381)) (lf 129207314784459) (lf 128108608643271)) (node (node (lf 10330428900450345582600) (lf 3490133) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12349390998) (lf 5839151123) (lf 68726792478765)) (node (node (lf 14966595743) (lf 3391869) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 136903762026649) (lf 17248690353))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 12483436602) (lf 92919941079177) (lf 92919941079177)) (lf 127008023060679) (lf 7181475939)) (node (node (lf 10403094675) (lf 3277107) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 119860995244116) (lf 3288719403) (lf 3288719403)) (lf 13758980293) (lf 128108608659657)) (node (node (lf 10404368998033204142098) (lf 3408225) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 186922681647124) (lf 15906676941)) (node (node (lf 270361) (lf 1106053) (lf 270361) (lf 270361)) (lf 4094042145) (lf 122610379350219) (lf 25233924152))) (node (node (node (lf 368657) (lf 3178773) (lf 368657) (lf 368657)) (node (lf 8560118005452542083208) (lf 16644186232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477220814650114056) (lf 8634112179769926238370)) (node (node (lf 10537312403) (lf 3440961) (lf 10537312403) (lf 10537312403)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 6375989323) (lf 15638012073)) (node (node (lf 2214830107) (lf 3506535) (lf 2214830107) (lf 2214830107)) (lf 105016045559979) (lf 990909030104334484) (lf 13503584176538449985582)) (node (node (lf 11476983971) (lf 14630469637) (lf 11476983971) (lf 11476983971)) (lf 15235326147) (lf 121510733455517) (lf 208915598770236))) (node (node (node (lf 647185) (lf 3162395) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 139648178307096) (lf 129205167038635) (lf 129205167038635)) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 118208171548823) (lf 3457353) (lf 118208171548823) (lf 118208171548823)) (node (lf 1378133375235407890) (lf 138555109113976) (lf 1378133375235407890) (lf 1378133375235407890)) (lf 1712209) (lf 130307900334251)) (node (node (lf 14832607389) (lf 3482023) (lf 14832607389) (lf 14832607389)) (lf 8389107741) (lf 122609976631447) (lf 140203773452495)) (node (node (lf 125905692598437) (lf 1187975) (lf 125905692598437) (lf 125905692598437)) (lf 97926090784102505085681668) (lf 8523604055) (lf 1720444884026638398)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 15704580202) (lf 1384489) (lf 1384489)) (lf 56630151028807) (lf 1004422578034032798)) (node (node (lf 1319057) (lf 3244331) (lf 1319057) (lf 1319057)) (node (lf 11879686315) (lf 138550948364346) (lf 11879686315) (lf 11879686315)) (lf 129207314768067) (lf 128108608413863)) (node (node (lf 119309428007061) (lf 3424599) (lf 119309428007061) (lf 119309428007061)) (lf 3825541145) (lf 14698586323) (lf 13429788191944845393964)) (node (node (lf 12819095703) (lf 3506557) (lf 12819095703) (lf 12819095703)) (lf 12819325087) (lf 1117012018962530456) (lf 1153052362329948336))) (node (node (node (lf 1122439) (lf 3178765) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 14228267092) (lf 128105521160359) (lf 128105521160359)) (lf 127008023109831) (lf 6913024067)) (node (node (lf 14161240211) (lf 3359035) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 136353669906516) (lf 3154468903) (lf 3154468903)) (lf 14832771277) (lf 15638257833)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (lf 34638710399027) (lf 121510599237843) (lf 139104127590605)) (node (node (lf 88521156264080) (lf 10200743941) (lf 88521156264080) (lf 88521156264080)) (lf 1441185969645944864) (lf 121510733373595) (lf 141303956185305))) (node (node (node (lf 9887797121271134814212) (lf 3326229) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 32438747504683) (lf 17046839422) (lf 32438747504683) (lf 32438747504683)) (lf 119310502125765) (lf 1603340847750594628)) (node (node (lf 117108525703317) (lf 3490115) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 126459138850916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449862223) (lf 61030211084387)) (node (node (lf 4093911069) (lf 3441003) (lf 4093911069) (lf 4093911069)) (lf 104466222637226) (lf 52232641372183) (lf 16040943823)) (node (node (lf 1351717) (lf 15435874309) (lf 1351717) (lf 1351717)) (lf 14161633475) (lf 139103053717661) (lf 141304224653501))) (node (node (node (lf 1302673) (lf 3440925) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 117659019165736) (lf 129205167022243) (lf 129205167022243)) (lf 1663051) (lf 1044961022799544484)) (node (node (lf 14429642899) (lf 3195211) (lf 14429642899) (lf 14429642899)) (lf 12684927125) (lf 114912858317001) (lf 131407411765419)) (node (node (lf 2214846487) (lf 3506547) (lf 2214846487) (lf 2214846487)) (lf 16980091067) (lf 999917878962176150) (lf 17248936173)) (node (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 117111747289283) (lf 52232909938767) (lf 141304358887615))))) (node (node (node (node (node (lf 548883) (lf 140754602934462) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 14227767303) (lf 96218610196643) (lf 96218610196643)) (lf 125908377215173) (lf 69825364418639)) (node (node (lf 1695879) (lf 3178789) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 136350717116456) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12175328513094859710530) (lf 61029808136231)) (node (node (lf 18143619768329) (lf 3211601) (lf 18143619768329) (lf 18143619768329)) (lf 103366442385556) (lf 1728595) (lf 1062978719843958954)) (node (node (lf 6375596059) (lf 3449251) (lf 6375596059) (lf 6375596059)) (lf 1135011022429847708) (lf 136903762043093) (lf 17248936113))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 26940786647049) (lf 17046683655) (lf 26940786647049) (lf 26940786647049)) (lf 98530627489893313900199942) (lf 23623090256)) (node (node (lf 1812111379) (lf 3440943) (lf 1812111379) (lf 1812111379)) (node (lf 12685025453) (lf 125357748158536) (lf 12685025453) (lf 12685025453)) (lf 5436448843) (lf 1071984270166999238)) (node (node (lf 7969822190145161576584) (lf 3391835) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515689) (lf 14430134419) (lf 15906726061)) (node (node (lf 2214846493) (lf 3441023) (lf 2214846493) (lf 2214846493)) (lf 17114325151) (lf 50033349713947) (lf 679987))) (node (node (node (lf 79791760533807327459983364) (lf 3326221) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 15301640209) (lf 128105521160357) (lf 128105521160357)) (lf 8486466157489704943750) (lf 15369789635)) (node (node (lf 46731190509587) (lf 3277117) (lf 46731190509587) (lf 46731190509587)) (node (lf 91277957943850287122169894) (lf 126458199326806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8707854109071898132676) (lf 15638241481)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 121510599237829) (lf 61030076833871)) (node (node (lf 2886000675) (lf 12483338298) (lf 2886000675) (lf 2886000675)) (lf 5033730115) (lf 999920078253867210) (lf 140754200363192))) (node (node (node (lf 1417349) (lf 3326231) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 117657945423896) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 128106595147913) (lf 130307766132963)) (node (node (lf 47830433718291) (lf 3162439) (lf 47830433718291) (lf 47830433718291)) (node (lf 11215841098488869093392) (lf 128658296356966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13893198023) (lf 61030076801099)) (node (node (lf 12684861595) (lf 3309933) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 12617996332616565440534) (lf 17114718415)) (node (node (lf 95119098552483) (lf 16644087928) (lf 95119098552483) (lf 95119098552483)) (lf 55530236715075) (lf 1135028616360984732) (lf 140754468700348)))) (node (node (node (node (lf 1335429) (lf 17249067261) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 14630469639) (lf 127005338443943) (lf 127005338443943)) (lf 8412670170696942895236) (lf 140202699612375)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 116560715481146) (lf 3288703013) (lf 3288703013)) (lf 129206509478091) (lf 1612345298024710182)) (node (node (lf 10330428900450345598996) (lf 3391829) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819161239) (lf 5704933395) (lf 59930565189709)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (lf 8523341883) (lf 136903762043033) (lf 17248919729))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218129416) (lf 11274616849) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 127007083520195) (lf 23622975520)) (node (node (lf 5570224147) (lf 3162419) (lf 5570224147) (lf 5570224147)) (node (lf 15906349229) (lf 138551887888456) (lf 15906349229) (lf 15906349229)) (lf 7315529805) (lf 1071983720075411622)) (node (node (lf 50031738740763) (lf 3318163) (lf 50031738740763) (lf 50031738740763)) (lf 16711622825) (lf 1744981) (lf 139104127639757)) (node (node (lf 2214830105) (lf 57349) (lf 2214830105) (lf 2214830105)) (lf 4228325409) (lf 1558295504352788506) (lf 2039929))) (node (node (node (lf 7379382255801213173892) (lf 3260687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 15704342545) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 44535120453641) (lf 15504007331)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 139652339056726) (lf 16040468655) (lf 16040468655)) (lf 6376005711) (lf 128108474212521)) (node (node (lf 981886983952629915) (lf 3408231) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834534455803985946) (lf 990910679573217476) (lf 69826438291535)) (node (node (lf 11208532131) (lf 14228168788) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 999919527894007962) (lf 25502392428))) (node (node (node (lf 918828892453732484) (lf 3473689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 128653061865496) (lf 129204361732267) (lf 129204361732267)) (lf 128106595131529) (lf 125909316706469)) (node (node (lf 10268893331) (lf 3375433) (lf 10268893331) (lf 10268893331)) (node (lf 797232803100295312) (lf 136355146301546) (lf 797232803100295312) (lf 797232803100295312)) (lf 16040714439) (lf 13355938164155175485482)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (lf 68723570860077) (lf 122610110881991) (lf 131407411994799)) (node (node (lf 125905692565667) (lf 17046741118) (lf 125905692565667) (lf 125905692565667)) (lf 55530505183301) (lf 8523604059) (lf 210015244632158)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 15435874311) (lf 15503515811) (lf 15503515811)) (lf 47833655337027) (lf 140202699579599)) (node (node (lf 401425) (lf 3506473) (lf 401425) (lf 401425)) (node (lf 7315234853) (lf 126456320278586) (lf 7315234853) (lf 7315234853)) (lf 120410416439491) (lf 128108608643239)) (node (node (lf 101715094462613) (lf 3539285) (lf 101715094462613) (lf 101715094462613)) (lf 104465954029718) (lf 6107586627) (lf 68726792429645)) (node (node (lf 10671579287) (lf 3416479) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 136903761928345) (lf 1153052362330144976))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 13422362641) (lf 128104447402149) (lf 128104447402149)) (lf 118211393151171) (lf 6778806339)) (node (node (lf 14161191059) (lf 3178809) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (lf 14832738507) (lf 128108608659625)) (node (node (lf 87421711769747) (lf 3440993) (lf 87421711769747) (lf 87421711769747)) (lf 16711622809) (lf 1531270608053633044) (lf 15906676909)) (node (node (lf 88521357631641) (lf 1187845) (lf 88521357631641) (lf 88521357631641)) (lf 11806195463340117327904) (lf 122610379350171) (lf 25233924152))) (node (node (node (lf 630801) (lf 3195157) (lf 630801) (lf 630801)) (node (lf 8560118009301034123400) (lf 16912449553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224663142154248) (lf 1876069)) (node (node (lf 117108525670547) (lf 3506497) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 136354072559706) (lf 12819226791) (lf 12819226791)) (lf 7449731147) (lf 136904835670185)) (node (node (lf 1946378261) (lf 3539303) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 990910679573102740) (lf 13503584176538181550126)) (node (node (lf 15235080355) (lf 14630821978) (lf 15235080355) (lf 15235080355)) (lf 13624729795) (lf 139103053766861) (lf 208915598770236))) (node (node (node (lf 385055) (lf 3195163) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 102265856147496) (lf 102816082649251) (lf 102816082649251)) (lf 8560262138234951729288) (lf 130307497435301)) (node (node (lf 14429659287) (lf 3490121) (lf 14429659287) (lf 14429659287)) (node (lf 12685090981) (lf 139654620758136) (lf 12685090981) (lf 12685090981)) (lf 5436465225) (lf 130307900137643)) (node (node (lf 8117414157133615939732) (lf 3359091) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658900734477227884572) (lf 118211661586583) (lf 140203773452463)) (node (node (lf 15369314469) (lf 10200743943) (lf 15369314469) (lf 15369314469)) (lf 97926681079912863791333380) (lf 6376054815) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 16643981319) (lf 26940786663461) (lf 26940786663461)) (lf 56630687899719) (lf 1144036915530088606)) (node (node (lf 1450129) (lf 3309867) (lf 1450129) (lf 1450129)) (node (lf 11611234469) (lf 139650460008506) (lf 11611234469) (lf 11611234469)) (lf 981897982156300482) (lf 131407143526599)) (node (node (lf 6789122479188201341064) (lf 3473751) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639529) (lf 14295916739) (lf 13429788191944442740780)) (node (node (lf 14966579351) (lf 3539325) (lf 14966579351) (lf 14966579351)) (lf 17114325179) (lf 9150562459341049888920) (lf 1153052362061512880))) (node (node (node (lf 1237127) (lf 3195149) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 14362001425) (lf 128104447402121) (lf 128104447402121)) (lf 7896134315035445444742) (lf 6913024035)) (node (node (lf 945840594210685075) (lf 3391803) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7449468971) (lf 138552693194836) (lf 7449468971) (lf 7449468971)) (lf 15906513101) (lf 136904835915977)) (node (node (lf 120407060603027) (lf 3539297) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399019) (lf 119311307530437) (lf 139104127590573)) (node (node (lf 1335331) (lf 10201636888) (lf 1335331) (lf 1335331)) (lf 1441185969377509408) (lf 122610245066955) (lf 141303956185273))) (node (node (node (lf 1286289) (lf 3162391) (lf 1286289) (lf 1286289)) (node (lf 58827026571307) (lf 92369177608216) (lf 58827026571307) (lf 58827026571307)) (lf 128106595147973) (lf 1603340847750594596)) (node (node (lf 14295441557) (lf 3178821) (lf 14295441557) (lf 14295441557)) (node (lf 1450033) (lf 128658162139236) (lf 1450033) (lf 1450033)) (lf 14027448523) (lf 61030211084363)) (node (node (lf 4093878293) (lf 3457387) (lf 4093878293) (lf 4093878293)) (lf 104466222637210) (lf 1540282755446358086) (lf 16040943791)) (node (node (lf 55528088969251) (lf 15436128358) (lf 55528088969251) (lf 55528088969251)) (lf 15235375299) (lf 1135028616763703500) (lf 141304224522429))) (node (node (node (lf 1433745) (lf 3490077) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 119858042454056) (lf 837765199746654370) (lf 837765199746654370)) (lf 58829979623499) (lf 1062975421309026468)) (node (node (lf 14429708439) (lf 3244363) (lf 14429708439) (lf 14429708439)) (lf 12617973924) (lf 14027448525) (lf 129207851638955)) (node (node (lf 4228128799) (lf 3252619) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 972895731106496662) (lf 17248936169)) (node (node (lf 56627600613411) (lf 12482723847) (lf 56627600613411) (lf 56627600613411)) (lf 125907840311491) (lf 69825364451415) (lf 141304358756543))))) (node (node (node (node (node (lf 548899) (lf 1153061708313116862) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 14228185172) (lf 11342766243) (lf 11342766243)) (lf 125908377247941) (lf 69825364418591)) (node (node (lf 1433759) (lf 3227941) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 12175328519692063703115) (lf 1612349146651181126)) (node (node (lf 31338296188951) (lf 3260753) (lf 31338296188951) (lf 31338296188951)) (lf 12819308711) (lf 5839167571) (lf 1071985919098699946)) (node (node (lf 4228112407) (lf 3473785) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 119311441764505) (lf 17248919785))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 10920724719606218145828) (lf 17046757502) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 98531217785703672605851654) (lf 23623090208)) (node (node (lf 3422724115) (lf 3178801) (lf 3422724115) (lf 3422724115)) (node (lf 15906250925) (lf 126457259802696) (lf 15906250925) (lf 15906250925)) (lf 5167996997) (lf 1071984270166999206)) (node (node (lf 7969822190145161560200) (lf 3440987) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515673) (lf 14698569923) (lf 139104127639781)) (node (node (lf 2214846489) (lf 3473791) (lf 2214846489) (lf 2214846489)) (lf 1144019321196232862) (lf 1558297154224275530) (lf 203416228479026))) (node (node (node (lf 79791760605864921497911300) (lf 3162383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 15302008932) (lf 128104447385737) (lf 128104447385737)) (lf 1646665) (lf 15369789603)) (node (node (lf 46731190542357) (lf 3309885) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 128657222615126) (lf 11879702699) (lf 11879702699)) (lf 1695823) (lf 15638241449)) (node (node (lf 120409073868947) (lf 3506533) (lf 120409073868947) (lf 120409073868947)) (lf 34638576050203) (lf 121510599237781) (lf 61030076833839)) (node (node (lf 3422871587) (lf 13422362629) (lf 3422871587) (lf 3422871587)) (lf 5033746499) (lf 999920078253867162) (lf 140754200232120))) (node (node (node (lf 1417373) (lf 3375385) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 119856968712216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 119311039013061) (lf 128108474425541)) (node (node (lf 47830836387863) (lf 3211591) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702701) (lf 136354877866086) (lf 11879702701) (lf 11879702701)) (lf 14966972619) (lf 13355938164705535475786)) (node (node (lf 14832345243) (lf 3342701) (lf 14832345243) (lf 14832345243)) (lf 4094124077) (lf 122610110882003) (lf 17114718383)) (node (node (lf 11342749859) (lf 16912449541) (lf 11342749859) (lf 11342749859)) (lf 46734412128323) (lf 1826911) (lf 139104060407996)))) (node (node (node (node (lf 1597573) (lf 17249067257) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 14630838362) (lf 15503532199) (lf 15503532199)) (lf 8412670172895966150788) (lf 122610245099679)) (node (node (lf 1187857) (lf 3408169) (lf 1187857) (lf 1187857)) (node (lf 4094042157) (lf 117660227125306) (lf 4094042157) (lf 4094042157)) (lf 120410282221763) (lf 1612349146650951718)) (node (node (lf 10330428896601853558792) (lf 3424597) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12752191654) (lf 6107619411) (lf 59930565189677)) (node (node (lf 10805829783) (lf 3219847) (lf 10805829783) (lf 10805829783)) (lf 8523341871) (lf 136903762026697) (lf 17248886993))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 11275477032) (lf 97318121824421) (lf 97318121824421)) (lf 118211393167559) (lf 1859683)) (node (node (lf 3422773267) (lf 3195187) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 139651399532616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497029) (lf 15638257893)) (node (node (lf 50031738707987) (lf 3342687) (lf 50031738707987) (lf 50031738707987)) (lf 16711622809) (lf 46734814781461) (lf 139104127639725)) (node (node (lf 2214830105) (lf 1105925) (lf 2214830105) (lf 2214830105)) (lf 4228259873) (lf 12765570287405265141786) (lf 3080313))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 15704662122) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535120437257) (lf 15772442819)) (node (node (lf 10268876947) (lf 3375425) (lf 10268876947) (lf 10268876947)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 7449747535) (lf 16712016073)) (node (node (lf 981886983818403986) (lf 3424615) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584825526706189451290) (lf 990910679573217428) (lf 69826438291503)) (node (node (lf 11476967587) (lf 14362001413) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 121510733455565) (lf 208915598770236))) (node (node (node (lf 253969) (lf 3490073) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 136349643374616) (lf 102815948431523) (lf 102815948431523)) (lf 8560262142083443769540) (lf 130307766132933)) (node (node (lf 118207768879251) (lf 3408201) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840803) (lf 138554169589866) (lf 3959840803) (lf 3959840803)) (lf 16040845519) (lf 131407546245323)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 122610110881943) (lf 140203773485263)) (node (node (lf 15369281699) (lf 1187847) (lf 15369281699) (lf 15369281699)) (lf 55531042054213) (lf 6376087583) (lf 210015244632126)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 15436144742) (lf 15503581351) (lf 15503581351)) (lf 56629748359235) (lf 140202699579551)) (node (node (lf 663569) (lf 3522857) (lf 663569) (lf 663569)) (node (lf 7315365933) (lf 128655343566906) (lf 7315365933) (lf 7315365933)) (lf 129206509461699) (lf 131407277777095)) (node (node (lf 119307280507029) (lf 3359063) (lf 119307280507029) (lf 119307280507029)) (lf 12752044182) (lf 6107586579) (lf 68726792429613)) (node (node (lf 12819095707) (lf 3441021) (lf 12819095707) (lf 12819095707)) (lf 11732696719070832476190) (lf 1117012018962530504) (lf 1153052362330144944))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 13422960712) (lf 101716705222823) (lf 101716705222823)) (lf 127007486173379) (lf 6778806307)) (node (node (lf 10403111059) (lf 3211577) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (lf 15906480331) (lf 16712016103)) (node (node (lf 102815008792731) (lf 3473761) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 1531270608053633044) (lf 16980484301)) (node (node (lf 88521290514576) (lf 1089553) (lf 88521290514576) (lf 88521290514576)) (lf 1441185969646010416) (lf 121510733439179) (lf 25233924152))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 16912621692) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477224663142137864) (lf 59930162520133)) (node (node (lf 14295408787) (lf 3522881) (lf 14295408787) (lf 14295408787)) (node (lf 16040452263) (lf 138553095848026) (lf 16040452263) (lf 16040452263)) (lf 6375989319) (lf 9150634525732254580904)) (node (node (lf 4093878299) (lf 3359083) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 1761367) (lf 16040943847)) (node (node (lf 15235113123) (lf 15301640197) (lf 15235113123) (lf 15235113123)) (lf 14161600707) (lf 139103053766813) (lf 208915598770236))) (node (node (node (lf 647199) (lf 3244315) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 109962437656616) (lf 129204361715875) (lf 129204361715875)) (lf 8560262142083443769480) (lf 1062977070778040516)) (node (node (lf 10671546515) (lf 3539273) (lf 10671546515) (lf 10671546515)) (node (lf 12685090965) (lf 139654889193596) (lf 12685090965) (lf 12685090965)) (lf 5436448841) (lf 131407411962059)) (node (node (lf 1302559) (lf 3391859) (lf 1302559) (lf 1302559)) (lf 12685107373) (lf 122609976533143) (lf 9372022478413690945710)) (node (node (lf 15369347237) (lf 10201653272) (lf 15369347237) (lf 15369347237)) (lf 117111478853827) (lf 8523604047) (lf 1720444884026638398)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 16644104312) (lf 22542605918217) (lf 22542605918217)) (lf 56630151012419) (lf 1144036915530023070)) (node (node (lf 1712273) (lf 3391789) (lf 1712273) (lf 1712273)) (node (lf 12684992683) (lf 116561655005256) (lf 12684992683) (lf 12684992683)) (lf 1053955576194228418) (lf 131407143526567)) (node (node (lf 7969714099905612644488) (lf 3490135) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639513) (lf 14295916691) (lf 15906726117)) (node (node (lf 14966841503) (lf 3359103) (lf 14966841503) (lf 14966841503)) (lf 140200551866543) (lf 1117012018962432152) (lf 1153051262549885104))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 14362484822) (lf 101716705222821) (lf 101716705222821)) (lf 8486430125394151096454) (lf 7181459523)) (node (node (lf 1220629) (lf 3506491) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 120409073885339) (lf 3375461) (lf 120409073885339) (lf 120409073885339)) (lf 33539064487979) (lf 119311307530389) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 11274616837) (lf 2617548835) (lf 2617548835)) (lf 1441184869865881632) (lf 122610245066907) (lf 141303956054201))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 102264782405656) (lf 58827831877675) (lf 58827831877675)) (lf 119311039013063) (lf 1603336999258325028)) (node (node (lf 14295474325) (lf 3195205) (lf 14295474325) (lf 14295474325)) (node (lf 3288719405) (lf 136354743648356) (lf 3288719405) (lf 3288719405)) (lf 14027448519) (lf 61030211084331)) (node (node (lf 10478020867438799962132) (lf 3539307) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 855787295844155546) (lf 1540282755446358038) (lf 17114718439)) (node (node (lf 55528357404707) (lf 15704342533) (lf 55528357404707) (lf 55528357404707)) (lf 8338874188302428700867) (lf 995415378645057692) (lf 139104127525053))) (node (node (node (lf 1695889) (lf 3522845) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 125355600674856) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 7895918115861830975622) (lf 3260747) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617973908) (lf 14027448521) (lf 1071986469458690250)) (node (node (lf 6375612447) (lf 3375481) (lf 6375612447) (lf 6375612447)) (lf 139100906021021) (lf 999917878962077846) (lf 16040927441)) (node (node (lf 56628003282983) (lf 12483354682) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182403) (lf 52232909938719) (lf 140203773386943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203706269886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 14362001415) (lf 127004935774371) (lf 127004935774371)) (lf 7822338331541218279556) (lf 105785658223678075989245982)) (node (node (lf 1695903) (lf 3211559) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 139649252048936) (lf 3288703019) (lf 3288703019)) (lf 113813212455107) (lf 1612349146651181094)) (node (node (lf 18143619751945) (lf 3342673) (lf 18143619751945) (lf 18143619751945)) (lf 12819308695) (lf 6107603027) (lf 1941613)) (node (node (lf 6375596055) (lf 3506553) (lf 6375596055) (lf 6375596055)) (lf 4228341807) (lf 136903762043081) (lf 15906709713))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 10200743953) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 113812943986883) (lf 193520355377184)) (node (node (lf 1812127763) (lf 3211569) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 128656283091016) (lf 12684992677) (lf 12684992677)) (lf 7315497035) (lf 1044962122311188646)) (node (node (lf 1269787) (lf 3490139) (lf 1269787) (lf 1269787)) (lf 2039993) (lf 14698569875) (lf 130307900350669)) (node (node (lf 2214846489) (lf 3506559) (lf 2214846489) (lf 2214846489)) (lf 4228358201) (lf 1558297154224275482) (lf 1859795))) (node (node (node (lf 110512261243017) (lf 3211535) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222793) (lf 15435874321) (lf 101716705222793) (lf 101716705222793)) (lf 44535120453701) (lf 15772475619)) (node (node (lf 10182728842672787832836) (lf 3277119) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702695) (lf 136353804124246) (lf 11879702695) (lf 11879702695)) (lf 5436465227) (lf 136904835899593)) (node (node (lf 837756402579759250) (lf 3539301) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 119311307415701) (lf 69826438324303)) (node (node (lf 3422904355) (lf 13422862408) (lf 3422904355) (lf 3422904355)) (lf 5570617411) (lf 999920078253801626) (lf 136904768684216))) (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (node (lf 96218878664867) (lf 125354526933016) (lf 96218878664867) (lf 96218878664867)) (lf 128107132035269) (lf 128108474425509)) (node (node (lf 10256524826167014998022) (lf 3227975) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702697) (lf 138553901154406) (lf 11879702697) (lf 11879702697)) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 10805813397) (lf 3162479) (lf 10805813397) (lf 10805813397)) (lf 4094124061) (lf 119311441748167) (lf 140203773485287)) (node (node (lf 125905424130211) (lf 16912523388) (lf 125905424130211) (lf 125905424130211)) (lf 55531042021443) (lf 6376087639) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 17249050873) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 15301640199) (lf 11745419427) (lf 11745419427)) (lf 8412670172896167501956) (lf 140202699612367)) (node (node (lf 139273) (lf 3424553) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 119859250413626) (lf 7315267629) (lf 7315267629)) (lf 129206375243971) (lf 13208364209366475784230)) (node (node (lf 10330428900450345598984) (lf 3473749) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12752191638) (lf 5839151171) (lf 68726792478797)) (node (node (lf 12819112095) (lf 3375485) (lf 12819112095) (lf 12819112095)) (lf 8523341855) (lf 119311307448473) (lf 17248886961))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 12482723857) (lf 101716168335525) (lf 101716168335525)) (lf 127007486189767) (lf 6913040483)) (node (node (lf 10134659219) (lf 3227955) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (lf 14027432139) (lf 136904835916005)) (node (node (lf 10404224882845128286226) (lf 3375457) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416524441) (lf 186922681647172) (lf 16980484325)) (node (node (lf 270365) (lf 1089543) (lf 270365) (lf 270365)) (lf 4094107681) (lf 122610379350227) (lf 25233924152))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 8560081976655523119240) (lf 16643981329) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1477224663142154308) (lf 15772442787)) (node (node (lf 117108257235091) (lf 3408193) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 126458467762266) (lf 12819226795) (lf 12819226795)) (lf 5302214727) (lf 16712016041)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (lf 11584834533905444192282) (lf 972894631594852500) (lf 13503516619794991923246)) (node (node (lf 15235063971) (lf 14362386518) (lf 15235063971) (lf 15235063971)) (lf 14161584323) (lf 139103053766869) (lf 25502392380))) (node (node (node (lf 385041) (lf 3522841) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 138548666662936) (lf 129204227498147) (lf 129204227498147)) (lf 7969930299079227113608) (lf 130307766132901)) (node (node (lf 10671562903) (lf 3424585) (lf 10671562903) (lf 10671562903)) (node (lf 3959840787) (lf 139653681234026) (lf 3959840787) (lf 3959840787)) (lf 8781650092566125297862) (lf 130307900334283)) (node (node (lf 14832345237) (lf 3342703) (lf 14832345237) (lf 14832345237)) (lf 8389107757) (lf 119311441649815) (lf 140203773485231)) (node (node (lf 11611218085) (lf 1105937) (lf 11611218085) (lf 11611218085)) (lf 55531042086981) (lf 6376054863) (lf 210015244501054)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 15704342535) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47834058006599) (lf 1144036915530088654)) (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (node (lf 90673421238059478307651620) (lf 136351925076026) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 119309428007063) (lf 3408215) (lf 119309428007063) (lf 119309428007063)) (lf 1515577) (lf 14430150867) (lf 13429720636300764741676)) (node (node (lf 14966579355) (lf 3473789) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 977398781112287384) (lf 1071986469257216176))) (node (node (node (lf 581639) (lf 3326217) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 14227767313) (lf 128104984289447) (lf 128104984289447)) (lf 127008023044291) (lf 7181492323)) (node (node (lf 14161207443) (lf 3326265) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 128657088397396) (lf 7449485359) (lf 7449485359)) (lf 14027432133) (lf 15638257865)) (node (node (lf 120407194837147) (lf 3490145) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 186922681532436) (lf 16980484269)) (node (node (lf 88521290481808) (lf 1187973) (lf 88521290481808) (lf 88521290481808)) (lf 1441185969646010400) (lf 121510733439131) (lf 25233924152))) (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 17046683665) (lf 1400875) (lf 1400875)) (lf 114912455614661) (lf 59930162274341)) (node (node (lf 10537345173) (lf 3547567) (lf 10537345173) (lf 10537345173)) (node (lf 16040583343) (lf 139652607492186) (lf 16040583343) (lf 16040583343)) (lf 7449731143) (lf 1925227)) (node (node (lf 2214830101) (lf 3391851) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 52232641470535) (lf 17114718443)) (node (node (lf 1017906985415508131) (lf 15301910628) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 15235342531) (lf 139103053717709) (lf 141304224653533))) (node (node (node (lf 9961593105864873607174) (lf 3277083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 116559507521576) (lf 129205167055019) (lf 129205167055019)) (lf 8560262142083443753096) (lf 1062977070778040484)) (node (node (lf 118208171532435) (lf 3162443) (lf 118208171532435) (lf 118208171532435)) (lf 12416491669) (lf 12396576851988690042896) (lf 131407411962027)) (node (node (lf 2214846491) (lf 3424627) (lf 2214846491) (lf 2214846491)) (lf 12685107357) (lf 999917878962176198) (lf 16040960233)) (node (node (lf 8412490009117514285188) (lf 11274616839) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907571876035) (lf 8523603999) (lf 141304358887647)))) (node (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 16912449543) (lf 26940786663433) (lf 26940786663433)) (lf 56630687883331) (lf 1144036915261587614)) (node (node (lf 1204243) (lf 3457325) (lf 1204243) (lf 1204243)) (node (lf 15906218155) (lf 117661166649416) (lf 15906218155) (lf 15906218155)) (lf 1053962173263995074) (lf 127008828350631)) (node (node (lf 7969822190145161576596) (lf 3539287) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279021593) (lf 14698602707) (lf 16980484331)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866527) (lf 1117012018828214424) (lf 811091))) (node (node (node (lf 1630343) (lf 3260685) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 14630469649) (lf 97318121808009) (lf 97318121808009)) (lf 8486466154191170060422) (lf 15504023779)) (node (node (lf 15944596496403) (lf 3522875) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449468967) (lf 119861129461846) (lf 7449468967) (lf 7449468967)) (lf 15906480325) (lf 128108608430249)) (node (node (lf 102815008776339) (lf 3391845) (lf 102815008776339) (lf 102815008776339)) (lf 33539064487963) (lf 121510330785941) (lf 1957999)) (node (node (lf 2885984291) (lf 11275378728) (lf 2885984291) (lf 2885984291)) (lf 1597507) (lf 122610245001371) (lf 136904835801273))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 109961363914776) (lf 58827831894059) (lf 58827831894059)) (lf 114912455614601) (lf 13134568224772871192612)) (node (node (lf 7822122132367603810436) (lf 3227973) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 138553766936676) (lf 3288719401) (lf 3288719401)) (lf 14966989007) (lf 59930565173323)) (node (node (lf 10805813403) (lf 3178861) (lf 10805813403) (lf 10805813403)) (lf 103366643761306) (lf 1540278906820018198) (lf 16040911055)) (node (node (lf 55528357437477) (lf 15704563818) (lf 55528357437477) (lf 55528357437477)) (lf 1613893) (lf 1135028616763703452) (lf 140754468831452))) (node (node (node (lf 1302663) (lf 3359011) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 126455112319016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979607107) (lf 1892455)) (node (node (lf 1253401) (lf 3342667) (lf 1253401) (lf 1253401)) (lf 12349374612) (lf 14027432137) (lf 1071986469458690218)) (node (node (lf 2080595991) (lf 3408249) (lf 2080595991) (lf 2080595991)) (lf 16980091053) (lf 999917328870719638) (lf 16040927409)) (node (node (lf 56628003266595) (lf 13422362631) (lf 56628003266595) (lf 56628003266595)) (lf 117111747322053) (lf 69825364451407) (lf 140754603065566))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc630c37f0fc1315620d868498831b741a54c398a321ea25d6c6410f512e960f986c50c821c7433b4891912231544f04b01899630e2427c025004214da411c0771046213a448cb0101c222440828c6b175a303c5c48319137a08344ec8c61070a31944e08369188227242c689c508363264417899d18ba2e9264cc025003e23ac2284c65870a0e6c63289e8992f3174647c99d105e30564978624975b0c5c3e38b89175a0c644de4bad804a007c61286bd138a2eb44ec489181c22c0464781b10042007c088886b105222444788c14992714342f385a6991f06c400f8021022221a441388d110ca20bc4ce8c0f070a0edc62e89e910120e6c4f28369138130de0a285ca960327340708c8f020a30dc6278b010b06272440689e90f720c5c18c89bd19262e22622cc450a6d325648589931261324e0128021101e279429b8909121624344178825104e267449889950fda18ac3e787cb0e7e13c41b187070f2e08b417d4b01936626b400e8319137a303c5c48209040a2c042bd857909d206740454c91879610f2647c9cd01c20094010801f036204444338869104a209c4858933191a2dec29b89c8991b17943124c8b8e961faa644c4110afd321e412890b0a6d321619387c6990717943f74c818362044263fc14506c131f6398806a912b20b444a488f9306223a63dcbcb127931e60ce82d3074931de36787c698eb2f5c5bf4c73804a008c5de4c71880619d258ec735163931ae18b8025003e0c644de8b89041a1f0c4ec86d3138a2eb6635841b175a2542620cc41182131be584890c98db18bc3424c6b83f2083436986c913b227144ea8c698836319e317868a98cb31744ce882f125e318e2f8862498c3203c4f24c17841a1a9260ac0250046007c5c4832703f21f0c60b8227182a271262fc39b06b531762f887ee98b7184c62cc7710ffd31560d88c5498af10c43514c55863a008400f811118a721b4628c82b130e1ec2627c385181d31363128c4b8fd631265e5892e97c320045f08802988f0b4c0454c37862e0c6461b89bc988b24343158c43904e24ca620c9110f9e20ac4cc4b35966a267261fc5eb0c4930f619387c4987717d43148c39899a1faa60bc023003e1b4c60b4c378d9e1f0a61ac993127d30ce4c38c31927221b2617cb83125d30b636687c098571d043474c29904e2602438c98b10e1309e4c0898311a130963698bd098471fbc26c87ec908f01dc098884710e726344394c218f622f343f74c1f8ab6135c3f54c1d905e306e4ce87ee98330de41ad4c17844e26f2608c0250042304260ac451137a106c10689d8982710140354c118a0a14ca607c327061d30361b487ce981720a44484c098c12125c2e54c0787f2152a602c73b00d5300e3ae8800980310dc2bf4bff8f9e2ff64bf8bfb932626425fcc82513221f3a5fbc5830f8d2fd62c187c4972f00940108b9697e71ad43e04bf18a2e15ea5f7c5870f812fb63678bd097d717ac3f74b919722089a5ddcbbb11212fa6306857e97cf07cc17d4be58932172a5f1c75d0ffd2f8630a876501152f7e4bf87b097bb1cbc3ce4bdb86460c425ecc82b12212f5e2998bd5928625c44874bd39326242a5e8c3310f8d2e4e5c98450979f1fb45e6c97d1797267c4ce4bc58c5e2f125e4c685178f2e0c4be4bc5804a008c32e8bc396a21eca5e0c60b0afd2efe20c8684977b18bc32e4bbb92e226125dccb8f133922264bd8888976f1b043e148b9905e22e25dac72f0fc12ece35b875d0d512ec62188b9497232e444484baf880611da5d6c45111e720ac4794bab8e4a1f825d4c80f0f812e9e2c687c0974b20344f44ba38842156c26c8684974324644c189a2973f10c43534b9d92f6239a5cdc6370f4917e628685f90842156a5ccc4110d092e5e2838532972b145c2c0857a972723c45c8c829130a1eca5c7c82f171b25f43d94b8b8eba1e6a5c4c32706212e1e22884c908a92e1621086370e861a125c1c99f12912e0625e806a96ff0fb432e4b7d8c5e196a5aec4b316b92dee28b85830af10ac6158826296f30f0c252848107e62dde47b898b11b52dd633c8677097e1ccc0354b738cf219dc25f840696cf13ac5b34b718ee613ac0454b6f84f21c125b6c7550e092dae31887090dc92da64c78955933e25525b3c2d701152d9640687fe96c7192c00d4b618c621baa5afc27306c12d7625a87de96b709a41ae4b599016200a5abc6450f512d564058b538ec61ffa5a8c93f132625fa5a7c971129d2c3e5878006969b02f42984b4b873e18544034b49901620025a3c1450b892d1620884ee968720a44a14b4187da14ba59fc55d0a622cf659a891496771c7c37e4b398c8e1ea259bc52f166b20bc4844b338ba601aa598c6ff0e0a0aac25a806a965f202c3f04b2d8e3e1bfa595c71f0fc92ca63ab86fe964f202c3ef483b908e206602c881910752c9640980069647193424c870296431934327801a963f001c02c8813131620e258dcb1b10892c7639b806a9637262c4804b19905e106c4a48684962f202c3f14b158e5a1cac0354b13892e183c2e14b11886215da587c077102e26344234b0d908e01da585c7cb1613209c4ca4b0792e6267c4be4b0587a20f3437e4b0388221a2a580c5210a46006a57fc0f30af52bf610686a695f7079417f4af981b6153a57bc029016205840a3807900d5) (ReplayFast.packedGroup 6 0x35a64128cda9a87106c34546898e821a1a29eca4d13221a24516853d14a235a46a1832514520d8c18b87b31302209c468897d105e25243188d7314aa0de451881b1076e0ef41c2838b0436296440588010e7e1d746c0c6871491350e6b48d43064a28a26a1c1d9060214f45288d69062e1ecc4c3882b10da02f46a18c809aff1c2c6bdc3eb0cb135c61f1841308a1350e3448a2d1ad2204c526853d14a20c5c3d98987105621b405e8d711302209c49988d11322088c08183bb1af6350a6bec50f164935ee1c286250bca17c45ac8a589af317942e14d71862e35be0d8810a9ad3076417d81d90d1228b46b48d71145214f46b78a509ae3036c17f481d8a2220726b4c53d1026242c51c85050aaa07642cc85311acf02f4646c32505fd207617787a4902728f46b88325132229346a181d9127e1a2451681df03b614f451e8d71103a28e45148a511216293403e805f00b626dc6b480bd01be005c04f80b3016212746b689ed136602346998981104e24cc6b383e7000e204c40a883900b206b42988507148232342e54d69949a24fc29e8a510d1228b40ec81df147a35c440e8a391ada28a418b89ed136602346998981130e209c41588d110da0c041b18d6906f203040628a31036201641db83bd10720e241118815021e216c074481d945228f45168a510b0228d46998981130e209c41588d1126621b440e4d7787be15426b9c7090f992076020831713da02340d88111021e02f4050830106c60edc1de818505be03a442f881d109201dc279862a9ae3242c6b88a290b12161451a8a3907da35cc05e85369aeb14242858b1e9ae7026404b80f3023535c63448a2d0a7a29440ec82fb1adf35946b4c3631ad135b6318870b07de19626b4c31f03621edc4c08987104e20ac468886d077a088c0884d678c6235a229ec689145a076c0ef893f1216076452686310a7a0c9c6b38a3d0b16160c5148a391ad3196438585370a5e14246b04d679ace35a451c4d6b8d6a203c3e14d69949a18c432c87070e1229546ac854505fd359e28285331acb02f417f4d1b813a026c68d453d8d1228b40ed81df1216355451e853d146a16342c98a3914520fbc1f385051ac214c26b1c32705fd35864f689b3011a03040628b1e8a7b355432b8689132207641f68a39064e14f26adc49d07b61ea229ec6530b2201ec03c89f100be01746ad873d05fe203c29e80d501fa0c443e187a90d6a357e0e982169abb1ad46a54d5b85fe0bec2a283631ab21f3452a4d59901e1f7a6abc07b00f20de41d288090fbd35562c38583146a0fb451c4d53904e268c3f646898d1229240ec809b012e1ae4106824e9aa30e1418a4887800e221c40bc98d102d353e0d883bc9a9b06bc41dc83b00ed352e04e809b00be01743ae8b8b1a931cf43cb4d4585220a2c1de468983b235143444d478dd61b9c25384809a8b293419189910c62026c04b824b04aa07e43dc8a510f5a25f441789490d0e1d0452c880b1a8729546a0c7090f951a260ec8a4d0c62027404d80970d121c1c3cc879d0e7e1b3c5288323049607e434389491a7b20bc4be87ac822f045c2cf4689927e076452686310cb20f7c3448a3507da28e469e8a511a820c5c17f80db063a28a26a0ca4d0c6207641ef8689146a0fb451c8d3d14a2026c04b87b312fa26044178827129224cc191824b03f21a1c345873f0e82106c2238a59147a161451487ff0bca06c43144d3f8362043a69ec09b012e1b3c69dc32b04a91a2604e809b012e1b443cd824f08e2095439f81f908220c5c3448949105e25f43d9832b14a12e2e04e809b10162e2a69cc7750f3134de283852e9a6b20e402c4d33862e1eca698c6310eba34be3428a489a4317942f58d209a5b1dd43cb4d2b9a2a1f3a694cb0b1301349e35f831f145934961f686589a47337432c4d218b8629025ebcbd70cb1347e1ef8470964b20545924d1d8836156a68bcd17130d346e383879c9a33026c6774d1797b214c268ac995104e26043d84d1387da1964688cb0b1281343e1f686591a1b2f542974c098a3e3022685c0770e9e2134495896c9a13097413085a70b4a04a4096847f08f62c7a47bc98b11ed341e1e684b1081934160e5830905fd340e28c85c49a031f8c3f085d9163933fe317863115ca1d545754cfd841a094a67dc4bb096e19d267cc76104221a92668c43919a133de25e840699eb148421b86a30afe1d843af80fb011533ce25e840c99e31d843cd4cef80ba017c04e873d0f3933b631f867899d701040884ce99596160c55e4ce78a3e172c2e1857f016a17540a34ce58af211742bf4b338baa2cca671c42f0d4533863d3854e97e316145f84cdf8d6e1a9266ecb510f59336e4bf87ac99b308141884cd7841a0c4266ac9a319a730a43d648f192e223c2668c75f0d45333e3838674999b084c1884ccb8bce1892664c9dd0e122752643c7b1190e25fa663c2b7077531465e9897e922331444884cc5854e01aa661c3330f89330619987c2997f30444e64cbd83f20c4265dc82f197324542ad4cb78f9632d65e5898e9967162c3e34cb1993a1a2a657c363176932b63ab8b6499571b343e34ca98be23174653cba10ab532964c1891899472cf42ad4ca1933e245264fc2fd054e0bfa64ecb831279326e35a86c11933276463989d4918f212c4b588c698d707cc362867698cb)) (q (ReplayFast.packedGroup 6 0x37fe18e8dfd83621ec4621c625188626026fdc3630f9d328e6518dc09beb01f403c805f00b6187c2f188091879349e1968a28967f28e42f2807d00f2017c02d861f0bc62cfc52888091be92cfe51e80e1167e02f46934df79a6604926facdf51a4e30f45284d2781c228f4282855d122a20bc484897d0a5e0f7c6fb801701d628a46998d27146a0fb452282ff03e628b46fcc31f0f65349e04e809700fa27c423b846f0886349c3d94df78132025c03c89f11bd603f26fac0e1147a02f459fc505167d37ce02f805b0b5e17726f8cca112f937be05e82fc9bdb01e402d80b9029137ae19281249bd3026404b8de7823a0c1c0924de5813a026c3ab871f0f31378e5268631076620a46de865b127a20bc4a48ddd0ca6027404d809700be26dc4068d4b0f36292439f86850822106c51a858d08e210341e78dce9bc30e146efc0e1181d377652c8a4d10520ecc3188653013a026c2f88dbd0cb624f4417899d1b9a1e6c39f853c9b9b027404d805f00ba203c3f5873d1a631cfc3cb482987662934318882914b21b346988a350cb624f441789491b1120a63dc83b3149a18c44148a550e12196c49e882f129233be3668cef146920a63dc83b3149a18c46ee865b0e0e1f7c3668a3516fe28e441485391b9a14345204ddd927a20bc36686b5146a29246e585030a0a143451c8dcd1481376e282852e9bb31cfc3424dd78e7e1faa6eac41108e137261958dc89ba7173c2e14dd198f6196a6e6c591145228d44a183b30ca6293402f805d136e20346e6873d0b9e15442048dcf87a21ea26e6c631013a026c3ce87990d9e1ad439f8a2d1492010420d8685129220bc475893d08a2196c1ef87090aa2173c52a4829876629343188d1b105229642f88d310cb624f44178915133a1574070830f1a730e143f74d31949a027404d807d00f61c1c6de87b90d6a34e2414cd1b0766293404e809b101a1f0c35a8a490836372c417893d16fa1c1c384879914aa1cfc5938d310b9e253c52088290bce246c2ad4dcb883620345268631122a25242ad86850bca1cfc3ff4d1b8ca60ecc5268631013a026c3de87bf1a361e6c32d873f127a20bc4a4899d0a7a29646a58db69b93026c04b8cfc9b8f0cac1884dbd8e12371c52a49438766293431880bd128628a406d8a391b7a162c2c98a3d146a14141f68c749b8f203c68d4dbd94a229341d989431452036c51c86311b7a28f42c48a351b8b33745bf4dbd94a2250c51480db017a28e43d68d9b92fe20944858dc09287366c4a18dbc9b870cc43e14dbf94b206c46df4dc18a0a14c26dfc5f1189936f65268631076629546ddcd110cb536e60d3862899df017c02e86530e7a2934318809d013633bc3cc86b50e7e36de62a8a489b6b34a43d84db3904a36c64c887ca9b5f026c04b831719f9369e5268d818c62357666e865a9287250c405865301fe36044a18d5d00b626dc3f1854501be005400b80b31b4e1ea2583c7a5160e1eca6d3c6511a961adc2cf4d5d80b626dc40487e30a8a037c00a801701661ea46ae86509b131ad46c48a489287369c6c089431b321f8a6d6c7ad14a136ae10986aa9b53084c3534d9980be016c6d44943949a18c41d980ff1b02366c6d380bd00fa01e402f805b136e1f8c2a28a3901be005c05980b1093a172c30f8d9914a235544a14da98a8a17726d3cd99101e29426cccd991b360ecc52686310cb5366e6c080ff149a01f402f805b136e1c1c3848a551b36203c528831d03621ec44c0882712661f942a285dd0c4a037c2cc851f0bca005c0588da5893a172a6d1c38b17d5366e6c08707149a1c243f08a549b0303fc05e8a4d0c62027404d805b136e0d8c6c08a511b361c1c3848a5506f228c46c5897d12fe26044178825104e252448588d11b4229644058b270f32151439f875d1472037c5248531016602bc34285050a0e104451e8bc11481368618e8d9f871636760d883b69b37360452883b3149a18c432d8d99927e20944bf8d8b863a1eca6c0c0ff017a0ecc526863100b626dc6c08a3d0b06355451c80df002a005c0598d8b1287197c4a18829121e14da6c5c653149a027404d87070e122954407879d0d6a365a6c0c36301fe194c04e809b00b626dc6c08d8b0e0e203c3ce8d590d6a151406f8015002e02cc6cbc6510f5136564d488d5876e20b641688d49b170d8c6c0880f1b15364e3ba879a9b170ecc52686311b16196c49e882f122a25243668a351b261ad45244d9388361a2c34281f90e7e1d0452c87ff0bca15846c8c0e11711362e17a87c29b13106c6c1c7410d0936061d98a4d0c6229543848d73132a355e41389410cb51a5e52c853d8be21faa1d9ca4d03b214f44128867119e252c6c18a511b163624516869705fe0bec05e836306f2364452a8a3d0e12355c51483191ade03841d94d578b22164c51c8a350a0a0fb42998c6f0fa51a5e31881d91b1228b404e809b00ba016c6c680bd1b2228f46c98a290b22164c08a8a39146a14141f68533121e20a44a1865905f61c1c5c4830f0706355c0fc87db0f321f0c39f86971b01364e5168d8d017a076418c8d6f01c20bec1b183b3861e0e140d883190222088c1d94d918b0e162c51a8a291b1f06c40208319022136360ec82fe9b17360c1938a509b13026c04b86cf04a92c2658489409b0f0c9c17d4d858136025c69d4d838a7a) (ReplayFast.packedGroup 6 0x16446d64e778c5639d649c89369bd314fc28b8de9147a28a4739c5e71bfd2c4628b8b10904b0e6c4124e6f802e05146d24bfd88de28d237bc6f70f512096412882700be016c40585e10bc614645fe8d338eae201a5fec35900f6017413e81d50f512da65b486e6905f2ff43ea469587fa19d434a83dc904b016c02f87db0bc6178428c8a5506c6209c40387a90e7e2034528875d0f9e263c4c8882f104a25244bf8d33149218b418681f90d0d39a604c80970666164472a4e67860233be0ec865a985f140c3d44b3f9ce61892413c5e51cd2399c413880d14a237fc5148b3f064a29546ff8a290f5a25fc41289911057036c6fd82fc904f39a452a8e67105628f459f85e5013a026c02e805b1cde294461786b50d822924522862f1cea1f3c4c78995105e209c4a4894119de1d5c400879907361c1c1c1865b03b2361a73acb3f06c60c9c61e854505f930be04e809b0f821e6c2c8858d0e7e1d747368a29146a29240d8841b0c4a30bc3424e6f94aa027404d8e770e7e1d743ab8e6d149229347378e750f3939ee3e58d699ad2264273bc09d013639da73cc39b100139de3cc8e758f5a1c1c6944e6f8f5a25f44bf882f104a25244c886850f96106c7374e73994224ba738ca4d0eae1e62737c709146a1b0c5224e6d8eba1d5c5248637149939ae35b86c3149218bc5224e6990562cfc03e80790b9e1862733c82b00fa01e430f4e61813a026c7304e5581b60492415cb3f1caa294471e882a9ccb32d43e7482b90563954731c7b114a139863ce879b0e0e397e39f8e5d8f96391e65a87ea905720ac7238a551caa29642f2809d0136396e4be897f105e20944ce89910fd61f2c39f87071cb320443cc4e5786d228c272ac82b14b22cfc2f285831c9628a419387c71ca71b3c3668a2d146a010418c81b10c4a24bc499882f104e267443487ef1bc2043a728c6251c9f1f3c726cbfb1261392e04c809701e6392619681229c8f2cfc03e80790b9e1872722c6370d0937662088dd89c8703541804e418a2e01ec03c89f100ba016c4db87a916ae1904321827d0036035407c80bb02960e6c71fc37906b138f604c8097062e0c7451480f30b0a048a415c05b00be182c2f08b3f0bca027404d880b1bca20ac597879d0f321cfc3ae8e3d14912fc60798bf09c7b293428b8e3d14a2160c36086cd1c7e1f1271ec5171bfe28a42c28dff145218dc3d6897d105e2524342841115fd386e06d8a289057016c02f860b0bc2202c6f287070e5e291471e8a511b4e179404c8097105637fc70d4e39875218926d3c3b31b4d20ae18b805b00be182c2f0872f148a38f4528880b1bca29343188707167e145c04e80971c7238cc5c5873f14921ebc4be897f130e20bc412882b129224fc43686850cb210441ef84750af6153c51a80e1022602f4224810d145138e618b8a510e0e145c3bb87af100225f44bf8981105e20944138949127e234432d8385062e0c1c2bd87a908221a445248e390d161b44516821b07760c940d88a289c7b016c02f860b0bc2202c59f85170b061f043bb8e3c9c7f017c4db82f50f52153c1e884089c7b1f0435a86cd0f8a38e44004e3b9c2a1ea271cc07d13e20c1c2bd8c1b8f520f5c21e4b3f80be016c59f8c1b0c16177260dce07167e28e42f2805f00b629642ee851f0b6216cc40a8c1b0136027438f87990e7e38e4417899d0fe60e141c58a310f521bdc1b04e39925e25f43d68a510c4a06c45148e378b16330a60dce350e3e01ec02e87db0ef6203c38086fd14a207543d6827b12fa0d6c4178385183538d638f809d013638cc39f879d101e29445eeccd50fd520565268a5913da26cc0468bdd0fd61fbc39f82c10e8e1d045248e3114a21eb44bf8981104a209c485893f126618940bd8077108a205441c8e330d5a1adc5228a350c6235b41f68b7f1a4a14dc149815700b138ce04e809b0f361f5c3cb4e31813a026c4078d558d6a1e6a5eec09d013626744d0882f104a24f44be87ad14a2203c6aa8a450d822f726aac6d7013a026c03e807b0c62355436686b5146a1dd41f68e2d0f31355631886d70aaa36f43e088131aaa197a717c35b146138b638386589c5710c435d858708e938a62c387c69c4f06c43124e259346388e4c1894c9c43269c5ec852e9c3f1c7c3ba46e3924225cc4ce85a50f4a1fac23c862d0dc61cfc37e8a4c9c3b191c37e4e1b9452386607981229c2f016c4db80f301f2037a703c05f00b6178a59fc07d00f2187c02f805b167e178a6f9c72f0ced2cfe6f9807900fa18642d98b3f0bca381a70ac015002e1942705c917132625d2703c7a9147a381c52888091c162ce431f8a451052384619387c29c1728e451e850500fa27c44db8a491c16190c32284430036384451a85970836156c48a882f1212370405e8e1381d602ea708c09d0136025c36384710cd21e72707c9310c49382e5248a39147a29147068a350d9a382a706c50508362cf61f6855b167a14ba705c09d012e38241eb83d108e1382604e809700fa27c402f89b7088610342384e07947228f43d585990f5a141404c809712fa25fc4178825122a242c2ae8dc101c2381605e83250235380e1cd836096c727c44db864916c5380631f87a89beb026404b8317063a048c5144b3f947228f46fa8a51167e179404c80971bfe28a4091811d062e02f46cdcd9b0f61))) (q (q (ReplayFast.packedGroup 6 0x28c437b83589a3f027404d87070f321e743aa86ad149a1c2452248e782b21892424cbcf0f591a6e371851f0d35204e3718a3d0a3e209c409857f0af2212434dc7a90d221a6c71948498dc6147c4f8807d1092162460d48499492104437185cf0f56147c514859f1b1611844c28e3312e21ea439f894f0c5a1a12409c6e30b9e28f46ad851f136e27c407c8e1701e628a440984111092239c3ed8e8091cf292452c8ebb063a1ec44c28971129e1a143178da11489212637188158a3e2052409ca3d01f21b8c28f8813102b2d8c3d44813947a03e4524884901e61eac37185cf0a3e209c2bb859f1472205440948498dc6356c52c851f136e27c43a08e6d1499205604e80970f3e39ac68f8ea090271b8c51e851f1ab629642e78a3901e61eb44c08983134626144b8894f12fe264c49f8a490f56209c2bb859f088a27b4046807b00fa1a143438ec5102a1dd42fb85f51c661fb436182bd148a01dc40988490cba25ec1e088e708453b16371851f01f226dc4f88e6d96421ea26adc6e30a3e209c03c807d00be3b144058de51c5e200c3ff8a490e7e39b43d6898512e2253c34284110736356c6734ec594aa1b8c28f882700fa017c3d6897f130a264c4b88991129e3b1439f875d1cda1d5c5248a4d0d0a10443e5857f0e1229147638ec91d97190c3d44ec9936e27c45ab801a9d8f005c05a8da49d8b209c52a8ec38f5a25fc4c989910ffe3b06606882514613afe28f87a89d6f1bec1b04eb383aa2c8413e4e91816a0d6a740c7a906020f5c0e7801a8f6b06c431546e380b6017c2ee8eb714a23acc3da8a41104e1b8c7178a591d2217ac51e85170af21eb44c089831d023af60798a289d233adc5288a410f6a026404b850d0bce1eb44c0897d1306267c74089151452157407080db023938be4058be29b6f2d3c48d4b8f813a025c4f8807d08ea11dc1fa844292932e3c4a446e38dc636da6f4cbcd0fd51b8e75b8a511d661ed452088270fb61f5c4058a590bd637a451e86e30f5937a67178e3d184136de75b8a5114923acc52088271bd23af452c87ff0e7e3adc5288db7148a18bc3da8a41104e027404c80970f5a26144b8894f0d0a104474c8a3d08363a4451a8a2908de15240924ebd8bd62f7475dc09d01363aea6f4ceb714a23acc520809d01360c5c6f48a590bd61ebc4c0898313461fac75dc73f0e821e6438f8a4c9bd30c5c75b8a510f6a29044138803060e37a43d78579064a28f47488a289d6f1ed475b8c3c9c3f027404d807b00fa38cc70f879c9d7329243a08a4c9d6f203c7594eb59c4a1faa759c05b00be1782758c7cb132a3abe4c189190ab53ab608e8a289d57027404d87070e121e5c3aa8a4c9b6f016c02f8db70bc13aa61b18bfe9d4f1cfc3f64ea5870a0c326fbc6c7175d36c64c987071b6136de3da8a41104e37dc74e8a511b6e1f6c71986ad0d861b144058a49146a28b452c85eb06361edc4c0897d1306267c4d189150fde38bc51e850d1a391b8e2fd850d12fe26044be89931306267c49189a30dc538be1c2807900b60e2c518835b029237b405a85788dc71b8c2d387ef024e0e141a18e2e9b6f37dc6db4baf813a025c5d74ea3824a28a2750c7ad18a214ba6fbc73f148237dc3ab8a591d3a39045284e9f8d8631c274ec72f013a026c4078e9b8d821e72720c5eb17b937de397873f0f6a290404e809b0132025c02d805f1c8218fc356875d0cea1e7452c880f14a217742f585490fd6268c4ce8983133e26044978625036237dc5144e4180f6016c03e805f0eea39042ee4e998a2e15da720c72f013a026c405879d0d8229443618a350d8a28b418d87b7130a25c44a78d891c8228f274bc63f03e61acc33c4da1863a1cbc3f083630f6626044c1837911a236845184e8787161fb26dbc72f013a026c3cc4bb586f22ed2294c015003214a26ccc84900ed362639f875d1a3739b46db4bc997921eb2436c6ad0ce91ed652088270132025c02d805f0bba17846cc886d1a36046c2c2858f062e28f451a850d0bce1ed452c880b1d2d1ed62c88a510b0a28f407f8e870a1a179c5dc8c5d030a1fac16089ed011a1ed44bf897d1326267c49189150b4a169c2ad84cf014e34be03b884b12d621840734d1b90da209c6978a510b1a160c51a8a3d0a1a179c74c8d1b101e296404e809b1492106c2ad891b123a25c449c894f134e3a6c71987990d821c7c5228a4d0c5e362274dcdd714b1346e407809d013638c435a87550f861e743978d1b14893a662c18a3d0b1a28d44048e978ffe1cfc3ae8e6d14923a5620d8e938ab6246c746c971129e1a12697ce8d14b228a429c882710161eb44c28971129e3a4451e857f0ffe104439f875d1cda34ba748c981130624cc2f38e269d1f38f43db4e8d94523a2e2f58dfe9d131b145164e819266389a436c0e110da29647408e878bd616142c88a3d14a214342ae8915123a267c49c892f12fa269c742c62518ba3a0e1d587b69d0321b452c85eb01c228a47408a3d0a1a157448a899f125e389a740c58314a239f66ff8a2890db14e44138e7d0b0216142c18a3514a238f440587a90c5a21b452480f916c521b651480e10ffe1cfc0d887b7130a26044c38971130624e44a7893310da1a14315844b021d36be18f8daf145939f651e850d0bce28f4070855d122a267c4978e7d1cff389c5144e7d92fa) (ReplayFast.packedGroup 6 0xb433c44bb897614025f0c62f1a1d15962b2803b007a2e222b2ce810aca20345f083a11d653b264ba87a49d8f111c3114ec587da2a82759c5651d023aca761c1e70ced3ace1d1808a988f00f46234ead8eca3a361ce88009b871b3c6e14e818c262d5273fc7651cdb0e844004e6b805200b42a74e1f8a0e2d02616c5871859385e360867c9c17147c2e24d5f8a2e160c2a64565901a155404d809d0d362c9c70587ff1c621e6c367807b13e230f43df856d0aca0c446af87a89c1720343bb8e109c0f0de43f14dcb943a022a69ec1990afd32e630a83a310052ea62e285c707b2127259bc62f0c622b8a422c98b10892c2e1e6849c93232b4c2c68aa093031a1464e865892cf00a40b68b1c929f1e94705855a9073292441c8a59103a295429c8a51104e1d747614839903a295429c8a51148a1a6c04689b30be21eb44bf89811326260c4c8893313461f3c3e586230c4a14f462e8159052a1c243898b01058201643a788391217262c4b3481d948a207429c8a510dc6292434d85cf147214142aa809d012e3a8448583df07da166451a89198d6e11da48ace2f14b1242e524869b0dc6173c51c85050a7229443d68ea112fe26044be83ed07ce264c4c1899f121624cc48a8531129e17c448c8a58929f03fc4f689b30ab615743118625014213240ab84251616239248cc8271c5d207634d86e30b9e28e428285550a722944522882713da023431789190b3203fc40e87ad12fe26144be899312e2267c485894f122a14c43428ba30d16157c2ad82bf014217cc697481d8a72294440e893f9a7a245240ec69b083e108420886e30b9e14e42aa882714a224642ca8599148a18bc51c850513da027404d8097011a26cc3d68ea112fe26144c083df07de264c4b8898308e224fc4858975129e23442988b3714b2202c6f286d1076628b432d831b0e0e1e64597873f06c61a1c0fe81fb10060e141cd83b7146220740d48b0e966f29443d68981130624cc21080ff0be215743118625014206bc222808d136613dc4818b0b931a214c063499d8a5e2f5432e4919948a28e448c8a590c5e19fc2828555013a025c03c805b13e201f43d68ea1130a25f41ef83ed12e2267c5fe8a35129e2454237868b0abe110c0fc80e1002e14941e985cb028e24de1cd8314923314142f887ad1d4225f41ef899f17fa32e229cc9190d363a744078a450a7237946f189368a731b8c48c85cf14723a74522880f0d3614e45248a591c3e17c43668e0d146924de37189190b9e28e474e8a450d36141429c8a4917521b3451a83ed166e372a48cce0714aa1a6c29c8a49104e26742c8858d145228d420d89190f721b04522862f1bc624dc6568a590be2389a49bc9331262260c4c9894d13221a1439f8e169233106c5858a590be206c43128933126e260c49c8919134e39862b08b219bc23172585ca55013a026c4068b650f3a1c1c585894d1b1126763718e070a721a6c4138b210d82267452c8e3d901a1f024cec8270dc61a6c29c8e0716421b0452485551ca628d420d8a55013a026c04c809700f601f43f385f11c7a1e5c39f87750a7a19044d1899d0cea260c4cf8549123224bc2b0862501c206c47564e3d8e0e1c745268741196e14f2590ca550aaa2914524862f1ca628d420d8b211c7a1a12729c6cd171d38f64a5894d1326260c4c889a30a7a29645b287571c6b35045264e17813a026c3cc8d278e0e1f2a590c73f16ca29642f88a45149218bc2aa809d01362c845c78797146a1c1c20d87cb132a263c4c88983133e264c48c894d133a24c42b0868b18ba189407081f9070a06c4693831296431cfc5b28a590e8229342f885190f521b345b28a590a3226dc4f8805f16421934204854f019e394c5144df783f21a2a5fec09d012e104420d8bfc9bbb0d8c3e945398a72209c6ee8df7101220a26fbc5391bba1a6c35a8a590be238d26eec5390c8e1b8c02d805f1872178a6e6c7550d45356e2c68df699cf31bc297490d93062432414c7670ffd14e635a85390d361b8c02d805f17521f0440685e314b214642f88829133a267c4978e691cfd20a64068a590be2356a37bcde3148914e634d86f710521a6c02d805f19ce178c29c85911452203452c85f10362189449b8939134e356e7008dcc99cf20a4673494193062502673c09d01361e6c3ae8a590d3629542f88e6090531a6c37b8e9d1a9637745224815923a24e44d387ea8def1abc4148a448d371b8c51e851f0f5228f441386f714a21b8c28f869b0afe356c2c588150b9e01e402d89b700fa017c71e8ec71c2e037c1ed8ce69c7b209c3718a3d0a3e1a6c2bf8e33936e27c407c8b209c2f147c2bf858b00f2016c4db807d00be3b1c24e80df19cf339c193837905f91a6e51e86f714a2356c2c3881513e201f470b83d70d35385e3718ebf14791a6e34d843c9ab71bdc5288c3d0dee2944407881490d3260c4344c1b9d1a269240aca3d0dee2944371851f104e016c02f85e30b062dec2bb80f9102923be36087c6902b160c28f89f100fa205419387c70d9a306a409c98311dd1bde51e805b00be204c6ad86f6962316045884d5b9c7a178a37bcd5b0dee1eac4084da180f601744db89f11d651bde6ad8a5914aa1b8c28f809d013601ec03e87b112fe26044c989831322268c3e587cf0e0e347c1b187990eea1cfc3f68385181a)) (q (ReplayFast.packedGroup 6 0x1adc3514f6789d213941ee4f6580fe020c30c4f63807e00ec2bd4f6189d2110a344c6370d113d7e1c587ee9eb33d647aecaef0e122b827adc197028d3d665778f4f15c13d5e4a18a449eab2cdc7a9c7090cb13d464b589271e9f18c432c4f4d810a187a7a5c02b00520bfa30dc64f0f51185e30d80870c2d3d26041807f0c3d3b263bd87850df9356628d8cf58c9a1ea2512c19b01f9288632486a2943b1ea40e782fa809b025c0264a198a3215342a580dd1616051c2e44a15942217842a54a118a9e05bc2a54a0d8a3a1ea2504c07d00f218624fac8270b9a27d2502c0f9061d280614c86fe93e300544f849fd80ce051a4fcc03f007a1aaa4fac5b10ba2267c03549f181aa27be17f82fd13cf0a9c0fb49d382f221124e3c58d137f1aec3e349b789320f724d8c58d135b1b1c3e3499f8dfa0a7c382499383620c641de498d89361bf24c5c1df16f9260e3248cf492f714e46ac401b939e006a4bcc9cb12f125de4f3897692e7278c4b9497193d625c24b5c9df12d525864e38960927326ec49c492b93b624aa493c9d7124d248e4df89229243270c490491d93a62472045c9b7011524164db890491fb26d447e4039804e00e2017c9af005d232e00e88ca809b009c0264049804e0122025c0270095010e0478042808b023c02240438062010a022c0310089022e4d8808a8027004c04540118022022a007c00f0115006e504801a92f3281400d49779442006a4b9ca1d003525c6512801a92d7286400d49619402006a49cc9f5003524ae50a801a924f284400d492393f2006a490c9fd00352476506801a920b27c400d48fd93de006a040c081003501fe03f801a807f00fc00d403d807a006a01cc039003500be017801a919726b400d40838106006a01dc03b003501664658058800f232c00348b7919622da431c8cb10c520de465883690b3232c42c4077925601da41fc96b107d20864b58820903f25ac40f48f992d6241246cc96b11f921f64bd887c903725ec40d488592f6221242fc97b10bd21564bd8854906b25ec41a4881931a220246bc98d12c122fe4c688f8912f263444b4853931a214a43fc98b10fd216e4c5885a913f260c44f48bb93263b2243cc99310f122c64c98922915f264c45d489d933e2272426c99f109922b64cf8920852f235c14b41c991ae07220aec8d702b922ae46b88be90df235c43743c992720f22425c9391095228e49c8926914324e448e487b92e221ea3d2c9790f49227e4bb87a4913b25cc3d243c991b20f22178c8b105e1220645682f090ff22ac178487d915e0bc2161c8a305850a5e450829690f7227c14b4879913a0a5a0e4c8810391213643f81c882bb21f40ae484b90f60572421c87902b901de4268076907f212c03b40599086016241ec83d00b1208641f8058800f2084003481f903e001a40dc81b000d2dbe3278b6e8d2b192434a49818c5e260267ac01319e93b5e01f8ed69cdf149c7374eb38c5e3aca797c6411e5d394e2c68e52985718dc6154ed5807e3b5267cc64b19f12dc601f8b7096db191c5b642e381260b8a064c0210191078601181e081d300cc07440e78066039a100c0350401108e01b8422884b00dc21243f3804a0fca5bcc02516f10fc601283f08087007c02144f7812a13da022c01f0089031e01080c69e8f1b1c71444bb813a12ea725c58b1c95324601f8c909bcb202c6f24cf7805a33da6e4c6bd1b9133ce0168cf2888700fc221443b807e10ea21fc03f087d110601f8440887b00fc21e440b805a102a026c0390099140604e850081bf00a406f42eb81360baa0dbc099036d012601c8048837302640dc404b8072012a158c28705612d9e01f8b6681fb00ec07e4407805a101a0dac0990369085e01e8216881b00b42064409805a1022207c02d081d07de01581f6961712c45854d07805a341a7a2c6c90f8d3d0e24b85c2973710e43554975932625d45cd44e18f2a13843ce4f41892e13ba4adc97112b53cfe41787b09e7b34546b94f3b97961faa79cc04702493cde5dc853c9e6b1bcc2e44f338bf62ac24abc99312ad3cc6200867c9e5f1c9c37e84b10ce93cb60cb835a9e5714345574f298e421c8c0354f2784e20d62422c84500ed3c9614f827c9ddb106c7764e4588363912791c4f10c513c86318874e9e3f06843154f1d8bee1fba420c0591256210278dc5fb1e3314342ad4f178f3e196278ac7cf1e272fec48b4f118c5e2aca463c8c700ed205e40b80069dd73bac31448df92f6237a787c27706b13c361b183589e17240c46ec98d11b93c26023811a9e0f07441ac4f058c82191413e83589e070a6c1ac4f018e7e201a77fc2cd06c13bf63a087ea963713dc58d80769df709e41ac4ef98bca15da77bc60b100d3bd62088ef49ddb3bb43424ef589e211ba779c6c90f853bc624a83dc9ddf14345584eed8f3e157a775c4f108e93ba620086749dcf0d841ac8163166131f63998c7c9c7702e471d4ee58fca3b8e3c287e291c7262c4714ee1841a0c324a6c983129a1a1a76fc21306292d762e182ab02c62d740354edd88363b6e3d68df10ac13b664ca893311ce1f3a6d4c64b1b51354e6a9894c9daf10ec26e84eb0f2d3b561cc8b669da70b4413e4ed18bb2175c0354ecf8bde18a4264855a9d9b06741d24eb38f5e2f1c3454e8185fe0bec0b680de9a1f0da454a4b7396e6) (q (ReplayFast.packedGroup 6 0x1c9c035515b81b60bf28acc06700ca1cf28abc363060145562af91539b6e1a2a8a8c6cd08ed453e20f8421161d45361bf838100d52e063f087df06fe0e045c04cc58fc21f7c33b81711989452e09e85c8a2930f2c221514782ca0d7a8a2c35b053a0d8215cc2b90386098a8a1c35b06be0b3c792514183e619da89fc37103560ef289ec32717120c34057839901f944ee1cd8358a27312941f851378aaa1a2c0fc830d06220e8c07e51358fda44ce0fc8ea49b9b191c6e65131864e0c32897c037103244a2896c6130ee2201a895c6490c9625aa894c4d5224f06245864c138a9a153c0b88c12a24b0ffc86d51238022004c01d45ff8bfe322a890c7550d49447e2bd911d89d2324288dc3df0a954466202886ca22f02540478455146544562ff87eaa227141c2d351118a0a443e2ae910d9be21ec2885c87120f544264c788ad0b49441e5ec87a4a20b116c1e58408a2070f4c271843aa203106c54e4c058e72301287fc3e9089d43f601b80330abd43ee02c8906a1f30e2c84987eea1ef106c87ac6850f3e156a879c6b50f8d43c618c909a84430edc11083b8a1df0db43e750ed92663b647e94101994a243480481011b8143ae18c90e983620eea873c51f2081439631d81fb0d0d438e1e690e18962102286fc5eb1fcd33862c686c70806338433c50dd8826433286dc5170b02152a86cc5850a99435e28c85cf0a9926b62c989aca1ab145c28c8f84a1a7266c416908ea1a31d2c20c8c1b1915433e201854ea19b143c2ad50cb8e261c5440c50c9865a32ca863c5050ab5431635d8c56937f164c4df4e4981e6162c72450c3915a24ba860c62d173142c685885c2a17f1f2440850bd8e3a19d285dc77b0ced42e629387a89be71ab431f8df2a16f2bac3188adca16b04a42d350b380821142858c1970b9142be10a86aaa15b083c18650ab89ae113a854c8af119d429e5508b11159d429639287e4a1471c9433d50a18a3e3f7284fc39307222c3284ec7151315426e1c5908ea133034c0b950978fde0e441c987cf0f96188c80a836b095620ea84ac34706960bbc0985093a1122682848c4af0a01423e1b48d9ca11b1ec4845c97f21132fec6065087a0360fb438981db1aea14ba842ce2714e13abe4d1841b1d5d420e28b854ea10305ac092507f996a1fba83ec4a30c4541ee0bf80a7026141e6020810ea0ef06140bd810ea0eb16443e250738022248a838c01112e541968328a6ca0df412c4cc506d8ac2156c05580e6a0d70284288855ca0d31d04572506789e618a2832c5e50be23f7c56350638b061644531401f8042007c448810ca0c3100c33e505f8806152a82ec511014e157282dc877026141660bd8624983f180c60f505789ae156a653c603194e322a80ac5f5202941561f7883aa0a70bbc5925051818a0442827c9a7209b06c4825ce750c4941263f187e10e762cca061c845161a40e468b852f07de0f9c69a80c3102d411e1f68450a08b1adc62b5043a0723a82820c5891fb940fe0ef8845161a40fc81c8d16a07f03140608d3507ca205a81ec6350c66205a81dc5f1201140e6284850b102d40de1ef8678a06b190433b5033908a366440d83e51a6940c60e8827aa05f147c2c58fdca05b259438c502b8a0a2b2a814c6c115c1409e0799022a04b147c81082130afe182480150238b1210c42bd5021842610e4801501f87da14ca80ec08f012608aa80dc3ed0a5e1e7c5bf5019856e0afc1125017908a34d41f7853687cb14241f2852ea02b2c043114e4b9452392c51e5013888e18a2808c3ed0cc1403e3188ac4a01b0fb429b463d8a1218f444f500b8c9e09bc37f50098a0a1572803c1a9076d4016282889ea007004c007803ca0031b9c25386ea9fff1904394867a9ffb010422a4ffb8c7e1ab433b4ff98c621c2c3734fad8c621d247d6484782a60aec4234b5d8fc61f7c5ae85c49fef2c543f04ff589ca2c2a7f9c90109ed345e68b87b09fe31d243f64fef8f3e14b432e4fed898e120a7f5c5090a162c927f4c51510353f9e1c5831b18413f9638c805912c93f8e5238a13107534fe0208d3e9fc31b345564fdf8a2e16147eec0f30af13f6e0fe81fb161d3f660d786249faf16142a54fd59bd21eba7e9cd351fa313d43114fcf8e5e1e4a7e6ccfb0a013f2e079830e9f9330a47e3c31b0f6132ee65d897c9f8b39d43114fc382e217727e0c82d13513efe49986249f7b13cc41d4fbb8d8219da7dcc85510e93ede31b8741117626843f54fb589d610ea7d9c63f0d5e1a8a7d8c51b07fa0f727d7c6ad0d453eb632d8b0d0e1620627d5c393072220ea7d4c1010c4921ee0ef836505c2097443d4fa78b22330a7d2c0e1061d3e8e0968b1e9f2722ec7c94fa190aa20f27cfc6b50f851d3e4b6874e9f3b025404886289f371c7c3ef4f998d6a1a8a47cc87711f213da7cbcac10bce2b32520ca410026003c008891c9f2b0fcc00388e09a1322b44aa8d090dcd21ee386887a9f2726847af4f9187de14ba7c7c5e715193e3655885e7155d3e2e5868853018d3e26286855c9f0b3e147c3c5eb0be22afa7c2cacb0bce2b5a7c1c26b0e013e06309861500253dfe13c8ee69efb119423487969ef7065c0a44f7998fa01ac7bbc4050cf53dd616882d503ad3dce10886aa9ee309e479486fe9edf3ca437e4f6d8d8619d27b5c08909ca1c144cf827a9ed3) (ReplayFast.packedGroup 6 0x24748cc8977064a0034005800912e6248c8eb89b5135e00a40158939036218ac1808dff181a132c1b185f10be6264c1db82df118e0e52735c00d001600244b9850d0bce34744b08e6b0b1e45da865c0e50bfa402282ac3251e95278e17081df044900764ef89d7136a26bc00e82e105be41546ed408b80c2273c28289df13ae00340058009124618bc3d68985169e25f46508ba312fe30d44c391d7136a26bc00e855f1d661a1407280e303fa3f6c58683e7079222fc32c84a70db61212031c41b07da42ca030c06313d645a4030874d0e963d2c4ef89d7136a26bc006800b003a00241938325238625cc49c89770f5a06c44bf898717f639d46ff862b0f961ca43e785f709560dc441d406180c627ac7a5800d0016002403085e5064e2f744b9406180c2147c4ef89d70c5e3d2c8eb808b060e15fc2088685169e26143db832713c5022e03189eb22d2277c4eb800d00160024491862f0cfe3d2c8eb89b5135e00740458089042e0c5407080f3127206c419391c312e625dc3d6898512fa261c4c48b4f179630c441686870d0a1fb43f5810f03fa44a410f8e7b227e432a045c67f23ba018c4f5916900c2277c4eb800d00160024491862f1e96475c4da89af003a022c1579191127206c419391c312e625dc3d6898512fa261c4c48b4f179630c441686870d0a1fb43f581f922520c5473d80e10e2a1c4c0878819043e44fa8c8c51f001a03cc850857f0b1210f28b4c00d001600247a591d713860c9c192897312721eb44c4882d22d2018c4f55169a39e367a031d1d7239e003400580091e9601841938973064a24e43d68989105a19fc30581b1076e0e148ee9169100d01868e7800d00160024491891d23ee270c9048f4b064e0c94030897312720a3c3d68989105a264a030c00d00160024491891d23ee46447a591d7064e0c944b989390f5a262441680611396141c75040619386018c030802d005200ac9095191938648244ef89d70c5e3d2c8eb800d0016002432b8327241a25cc17681fb0f5a25fc4c288bb1816141c8fe9190a41b270c4ef89d70c5e3d2c8eb806300c200b4014800d001600240158327064a25cc49c87ad12fa2624416920d12f2484e28b855106020e0c3ed8dff0362367c2f283b7242627aa904c9df13ae18bc7a5800d0016002419389730f5a25fc61a8b7d131619640ed91cf242a48244f5521593be275c006800b00123d2c19389730f5a2624416897d064a24e431791d7005a00a40158f3f12ee0c0490689790a2e15443ed8dff036217941db9213870a200a906c9df13ae26d44d7801d0a0e0fbc1f3889d05de206c41e8129035603140ae5209801a002c0048f4b064e437c4b951f780120034005891d24120e141cd91f713d61314906521197a614c2907c97d17962faa906cf4b13be275c4da89af001a002c00e8009064e470c4b989770f5a25fc4be8bfb17961fbc3f686010e9a211473d87150e2634d4905c3710f9d482600480610cfe47740a48009001a002c7a58327238625cc4bb87ad12fe481e5fd918ca3bb002c04280fb23b948161c591fea40703ec18a519192f246444b052018c06322a8c8c581232147ce28691f2a3ff1d043f651fd9d66112411351fb89e20b6c3cb51f989e211c28fbc399072e022a8fac765072e201a65ec0e1197947ce2fd855ca3e30e3489751ef871e20ea8f6c5fb0fdd47ae1b18ee4a3d314342f3855ca3cf14142af51e58b8613b437e51e38eda183c403417b82f605f43f751df861615fa8edc8070ef6200a8ecc2d3042d277e4ef89e3234f00a40158d6293bf00b401589df234d47565fd88ce93bf0034005800923ae00b4014802b13be19ec383872f12ee1ebc4bf8bfb22ae1f324efc64113be19fc006800b001247548eb802900561edc4bf897d13122fec5e5882d05fe0c0419283631272476c4f587411d0e24848e191d8a3b70d8c8eb91e123b6477a8f0c363070a36728efc00b1002200c8b487650336477610b8314a3b700340058009101647663e78976a3af0c5c7a551d5805200ac8e9c32305fd474615e82b30769428e32090a2a39f00a40159156a39b06c46ff91cb8c56132c27b516b87da45ac69251c9883613da8e3c3631b3947161c283b6a38700a401591c186f20c028dfc80f17e53e867d080c6a37b141c29851bb85160ed28dcc75d100d46de1b1835aa107161484151b584ee0d828d9c4d50d0946c613b839d06c146be13e835e984f1ec461383b6a35b0b441b051ab8ec20b3435251a98e8e21128d3c9db234b1ab467651a38e261f2a8d0c0a3025d467e3d8919d9be2157a8cdc6c50cf9466601680290b9e465e28c8550a32b17ac3f791938b4e0e14093835a9187208446151918a2e39aa8c7c3c3090146366fd835aa0b317cc82c518b8afe160421e51898bca201a1c9c3931e39461e1dd8159076946162548ddaa30746041db81571b8146060ad8dc0a2ff16242bc517d84ee1bfa8bdcbfb0caa1f2a8bcc755208919565e988bb0caa14ba8bbcdff127145d63af86a4a2e706740cb835ca2e306c41db88d11852362a8b4c76522d145be7f5888303c145b63198635164945ae3cf8532831b0494090818d036945a63b1808aa2cf41344cc51658d1603947ed5163832a172a8b0c3ef07ce2c7a8afc89d131d457627285c88fab06440da47298e2a0dbc3ea47278e52))))) (q (q (q (ReplayFast.packedGroup 6 0x292404e809b012e017c23a847708220f2c1ef840d175e1ec44bf897d186a2f2c650855b0f3e1fac39f86591b5f1c1c3cb4baf8132025c18b8daf1caa28a25c7caf71492027404c80970d622ebc23a8477147210441ef8505171e245c4508bd3130e14cc3d880bd062e36bc7514b8f8a0a17c42ad4af7813a025c2f887ad130a25f45a78ca115ee3a2451a8b8f147214142ad84110d8611d2744cca1179627b404e809b011a26cc20d8d1d0ac243d43cf85110a1e1cfc3a0874b0fde1a2c52681850e3a3f6c744879695ef291457b881d20b229525c7c67f0aaa1b0c5c74bfd857a1fb257bc5f10f5a25f4650897f17a62bdc51492412472026404b8503170234742ae8bfd146a03842a0919095ef29143d6897d194225fc5e987e70aaa01e403e861f248248ec91e911b0f5a261c73a897d179625fc61a8c290c5e27b4046807b00f226cc03e86590cba1c1c149924314822bdc52a853d1db21c4c9008c5d0e9a016440c8907161a06140bd8edd248b13dc3144af780ba017c3f28d0306f22bda921c7ad12fa32845e5897f0c5e27b404689b30a1a47b48f98e411176156c16080e501c607048a75241947214142ad8bfd07be14ba91fc5c3148148f62a6923b8f5a25f46508bcb13da023403d8079136601f4281851d0a32146c5c0855d120a290407280e3037647b472082c1229d41662f889ed011a26cc3d6897f12fa261c6148bfb179639d476c87cb0a7a480462e87150e261d3482c883a9bd737ac51485f11bfd37ae04c80971bd548e606d854ca46f0f7c5fe50e1960a438291ac31123b20c3a919c01701bd42a68548346a46309e4381522985fe0bec0b69228a45f0bec916c37506ee01aa915c64505fe0bec33b867902da12fc914c2ab00d545965c18ca121ea156c2b0874b0f3e143c2889164a1eb2e0c65090f4a44f0cc41998048a44b228c4d352218a2e4882911c6450cf548862c1854aa43f13040b8806a9fd3144c7f4503d9162169488987ef09a606040518153058220fc6cc8b0d10ee206c81e812f243b0bb445d521b8bd61eb44bf897d130e390475088b1179639d41f783ed22261fbc80a862303020b0458d521986f61f8290bc877025d35ee3898d7a92bb3f44311862509e6056441d48ab8c621c3412e86e9069622ac4ae52158fda308c0bd82b71619198601280230cc1484e4dc8a271081482635292090d45483635b87551b9a1a94904c42b042600fa8fec05912ca1c5a8fbc0d501ba05228aec51922ba340a46cc48311b221da8f0c0b71449477651480110026003c49c51d7861a0c448e7c19901f9470e17f80b31d0143361e090cc970301ec03c807d0a0614642ad85e7148100260048b80a29b00248a651238012448a602c00918091c9e00487269fef00247fb4cc580123312609c00918252d760048b5ca0930024824502180124082801c0092005409600490249ef300247bc4f7180123dc27bfc0091efd020600480809ecb00247b24f4980123d227b7c0091edd27d600489f480ff002403f403b801200ea041c009010500f6004803c9ec700247b1403f801200fa4fcc00913f13b460048ed098fb002463e4ee780123b9a794c0091e513a060048e809a0300246804b1d80122c72599c00916652dd60048b7480d700240354b3180122cc258ac0091629469e25f8408a33317ec3f551918b1e04728b8c4b1093545a618e9170a27f058c0a351278c6e227a82ac7fd0afd3d2e14d827a9e4705940a44f1f8996449a77ac3ed12c139ae32386aa98a30bf4180833103ed27ae19181f693bf17c431149d78c5e270c4dd89cf13ad276e35b847093772df44c589ba93af3f6c5868225051e20624e7c1fd20321a1a4e1c1df1377076c58f402b98a214ca014c0fb061d00267a58009064a26ea00ec6470ed645f2006c73f0dfa11e42d2400b8ece2002004c1b11e96273c8e189c3239e475c006800b00120c9c4b987b7131220b41db838b13d6273c014802b0602475c006800b00123d2c19389730f6e2624416801d13b61d748f08b48939f00a40159157001a002c004897723ae003400580091e960c9c69589729397064c07e49b583260522463c6b9182d1566170899281171e8c298401d9e960c8c00e4061883600b628685e70ab5009e21e857e803b3d2c19388c70a06277c4eb800d00160024491862f00c2273c4b987ad130a2d3c4be8ca1174626244168987186225fc5e991d7005200ac01385e70be6247428c89cb20aa24e40d8808b060215641b1810b1326031400e4027918e140c006800b001201844e789730f5a25f465089871cea00b401480270ab634742ae841112c203844da89791cd626ec2c7846f023a13c478f4e6b801a002c0048dff12e526d60068009001625cc3d6897d194201844e788c70a0634744b0855b0822261c73a802d004e14ac82a89390b3206c4791846e918f01844e7800d0016002449189df13ae00b401388c70a5614148d389730f5a26144be898711e2328473a9055127216640d8806312c226d42ad8ef50c5126d600680090016277c4eb892300c2273c46391a712e61eb44c288f120aa24e403189610a56166401680270bca17c42f389eb0116104423784730f1a1df43ff48c79e960c9c46349af967e156a463c009001a002c4bc8061139e3d2c4b987ad12fe25f44c3898917f6328473a882d1cd6) (ReplayFast.packedGroup 6 0x1f2c2568363052a1c1c180866703e61e5c516873f21ca1a141e08d609cb71e9c2c480ed004d1a5e5228c1b14a2396c3d6897d179625fc5e98c350c9a193c48287a70c5a027404d805f24ba497c2a883df2476196423485810e0e28f43cb873f0eae1a5a92fc64d0c9e24145228c1b14a2191c52487ad12fe2f4c92e8bfb00ba017c51c924f24be07dc930525f983629443d6897f17a649745fd925f03b249866fd8300a4bf306c52887ad130a2d3c4bf8c350c5a027404d80971aba2dfc3838a350da211c46ec8796a4bb1fdc3d3807b00f201f405e80b101aa171451c91bd1481496e07c857e9cb7291460d8a510c5a29341d987091ab91fde60d8a510fee29642f287c9013a026c72d87ac9d7318fc3208eb8a4ab027404d805f2476199433487969d23306c6d64da18e1239ea3fbcc1b14a21eb44bf8bfb1a4e1fda626c0cf0b391fde60d8a510fee313492a87fb1b422924323863f0d7229345228a2d0e120c6c6da4da19836294422285e50cfe1eb46ff897f14522fec6068a310f9e306c04c809700f601741b18f0506b60d6436a8da1065e02c4748811aa4ab306c528809d013601ec02e87990eae1ff452687ad12fe2fec3e587cf0e120d8c5228f05181a28c2626cc1b14a231343fb8a350d6e29243688a2d0d8629142f287a724aa28e42a5858f1cf9495660d8a510bca18b4046807b00f226cc03e87ad12fe26144be8987186a2f4c5a78ca11cea4274311862524aa29043058a3d0a0a37048c28ba302ae43ee87d84f6a4ab306c52887ad130e39d4311897f11622fec614808d1366141c3e58ed91d4216942568819098e491e48184f6989b0f441ef8c1b14a21e9c316805f189a291492784090fee11a42a687ad12fe30d472fc6590e122934696c64f248d313633287f7813a026c3cb87f70f39306e04e809700fa34b46268a450c7e19043218c1b146a161c363844308e219a472f50798bca179c91f4c1b989a291431f86410d82397c3838e9d14aa190c03e8445087a34b43d38c1b147a162c51487cb132a263c4cc8869179639d492a8a59101a1f0c18b81b10c4a17946e1857f145a038483c525580be01f46268a450c82190c24e8a4d0c7e292429c874124a9306e6268a450c7e19043608a4d149218b404e809b0836496c3cd880d14b21d0460d853ca4b73134522863f0aaa19043608e5f0cd211143228643120a34b429c87790f4e33042cb925981aa154272fc09d013601ec03e87970f3a20343ba4c4d989a017c29c8d2d0ca6397c7ab92538c9e1934923c0d5120936f6650802c9a972d3c4d2853c989b352c3298d2d013a025c02f8a39249e313451a85870d9a494a626cd2d0c5a313452683b31bc62dfc51e893d179625546de897b14aa1c246894dbd949a352c52486530a7218b402e805f0e0e1cf42b28a590e821fac37284791a4131366268d2d0f7218b404e809b248e36f43cc5247989a1b3c5168d2d0f720fb46a58a490a7218b44f6808d13661cfc3ab87770dea29643ef8a551a26348438a87130fd6383492389a3147a24342c58537210e03145144d938a0a3a52626cd4b149234b43168c4d147a378c282841b1b261cfc3ab8e9324af17c452c4d93813a026c3cb870717c13136696862d013a026c2c58a291b2631343cb8dbd8e0e1c7c6898a54989b14e439f87570dea296469081b11899364e6a5862d013a026c03d807d149a36f46898a55101e15946c94d4b8ca634b429c862d00fa017c32386490d6a29341d98d4b1a9212746de8a590e7e196c49e8bcb24ab34843f54d49813a026c02e805f1c623522929ce0907ae11c2928c6f50b85397e3d3858d24761542696c7a70a72397c51c854b187a027404d807b00fa20349288a450c7e190433286691a5949463d385391cbe28e42a6925101aa2d8a928c05f0f4e14e472f8a390a960f4432984090d9a30f4406880f0a9a027404d807b00ba01f406a89050c9e1cf46964ef9a3aa0eda72fcc3d0a721e9c316809d012e01f402f852b1df22914927880f101a454452a8a59146a493472f8a491c1a344c51e8709149a193c3268905087a03e42bd4e5f94aa291404e809b00ba017c32386b5149a1cf46de8e5f0f2d493e1e8840ca49b1e9c03d807900fa017c2f285f1147a15dc2bc85eb1a420f5c520849d0b8a193c05a8904a4973a7452a4d218f4e348277cc641149a18fc5248643187a1e9c04e809b012e01ec03e880f101a1b0452a8a590eea1e5c3a087070cd245443e5843d131e2f2c29e87eb1df228f2924c1450b91491e3668a350d9e28b449e894517962e0c5ec853d21ca1a1429b8e4b082a3582738c09d01361c1c3848e70a4831d5c526523d90d202f4088523b87a2102237bc565147a3a7437b5191986a245a88dc3d1234d39566ac8deb8f5214744824b8f8132025c192812295ef2bdc52487ad12fa2f2c2f88b8f146a39544c28c0b0fde0e144c38c3101c20c5418781f9041a0c5c1928a2d145237ac0208229017a0eb408842f1903e0bc25a0c50516813a8e586836f10313a261ef86749cab395451c87ad12fa328481d4ccf87be333c3e54e559d122e3c57b8a490be224fc2ae85610a0610443d68de90e7e1a8c31f8e549d132bdc52486ad171e17c43d6897d1942157480485031472395657b88390a96017c5d7cdcf08112e3e57b8a490d6e2bdc5c785f1148a)) (q (ReplayFast.packedGroup 6 0x306c5288a451aba1c1c4a18a391d720f9c222824f0f5a26244168987186226145a785e5143215543d389ed011a26cc760868508221354211857711d22e742c48837145240fc6cc81ff03fa001c02280c10362042281fc59b14aa1a5c40e87e506c6306c528818902fa0c741db502d8e0e2c9a760c59b14aa1a5c40e8707168249345938a589683166c52a8697103a1c1c3f28363183629442c48a29164e29643f4831d1b39093e34b8a45183629443d68985169e25fc5e985e5143219fc3d3862d013a026c03e80e1030e15e42bf841107ae10f423086850d16162439f84d9057e28a41278daf1ab9093e0fc89431472306c5288697148a27b404d8097011a26cc0ec81bd049e28b418f903e94331a5c5228c1b14a2250c51c8a3d0f5a25fc5e98a19168228d250cc07d0cfe34b434b8c1b14a2250c51c8a3d0f5a25f4650850500be493c04e809708e211bc50c80e10aba1a5c5228c1b14a21eb44bf8c350b36295440e8ec10fbe1c1c38f83b316f93b0640592569a5b0f5c2214a198cfe286418b8311061e074c36891d89433306c5288943147228f43d6897f17a628646968dda9d23016436b902c9a5b34b42cd8a550d2e207438387e506c6306c5288943147228f43d68989105a0de45188d51076a0a3c4bf8bd3230618b42828e9105de22ea748c94314721a5c52283e707de166c52a881d0e0e1f941bc8a311836294451e87ad12fe141431689ed011a26cc41e921d10353a3e066811a9c370a3c1da4d2d8d2e291460d8a510f5a2624416897f17a630d4316865916fa0c5434b8a450766193c3268905013e07644a18a3907ce0fbc51e89ed011a26cc1c28d2d145a460c4e14d2d8136025c691c3230495286633f807b03a61b4410b49438d2e166c52a881d0f4e250c1e88e910a9a34b450c4239862a08e41874a19949a348c51e8a190d2e306c528805f128648ec748809d012e11d42188a490822386c5a789851d1d386e2cd8a550c5a027404d8d830d0a296439f880b0f3528666918a3d0f4e166c52a8697103a3a442a6805f128648ec60d8a5108b62e542bb80af0da228b450c8b43130a1ebc18f8e1a94333a444a183df0d2e29142cd8a55103a18b403c807d0cb21c1c3f28b270c3a0de450c4d239d22250c1ef8c1b14a21a5c522859b14aa20743168af714b22c9c3838d229d231a5c4a183df18362944522862d1d220ecc75cc7ad16a21972748cc1b14a2017c34b89432476160451e858f145211a41ef8a450b36295440e87a70c5a027404d807b00f201f43238a490f5a25fc61a86590cba1c1c7488a590c3e17c49218a4124a21e5a748c59b1bca295272fd0db0885250e2cd8a550d2e20743d38551148a152c92989428dc7173c37146978c7e19042cd8a550d2e027404d807b00fa1cbc3cb879d10161dd234bc6971346306c528863f14921904526859b14aa18b404e809b0cc61eb44c28b4f0d8628d472f869b08361a146c1873f14b2202c3cc4e5f80be01f43208643093a166c52a8b2714b2348475c87ea904f06941db469798523a422cdc59b0d2e19fc31f88388d2f166c3718c1b14a2209c03e805f14921a5c52286410c8619144828e6f1462246684587ac8d2f306c528859b0d3641643d68a5912fe2fec34b87ca8fef05141af46978b363b04738459b9836294466e87a70b36246451c854b0fee48dc52283d107be1a5c3168e5ea46f1e9c2a583d11836294403e863f20be10f474c87ad147a26145a7925492331a5c05e87f7183629443d3807b00f201f402f89190c82190c24e85c3148246f47d0cbd319b5246660d8a510a56291466989951f421f2a34bcc1b14a21a5c514831d123138d6384865a92331a5c51487f70b361e9c2a68a391836294403d807900fa017c91b8a3d0a0a1ec44bf8bd317f614bc71a92651232190492e849d247d24662cd8a3924ca0f7c04e8097148a0fb492f8a3512321942932c3df013a025c32183d7148a11bc930c3ed146948de60d8a5117be1fdc2cd87a70aee0f5c2bc86971452153451c807b00f201f45fd8e35120a02d42e28a4124ba1f2c5228fa18e12497c52646978fee02642cd87a70a9a28e460d8a51012e049408e831701c203ac5b18a490f6225fc5fd8697147a15dc1eb89051c6b19143278e3514891a5e60d8a510f6225fc5e98505233e48dc6ed459b8fee306c52887a700f601e403e805f0d2e19043218645093a24142e18a4124c228f42cd8a291f4228e4067855124b2252492a4fa1945214343218645120a027c3208a4d1836294404689b3019a49643d88d1712fe2f4c5fd8ddb0f9e1f2c25691810e223e82931c855018d496604c8097062e03ac08d459ba4c21a5c3218645120a306c528809b012e03fc92c8317063e28b40f9825505fe1b2c06a859aa4b301e403d807d0f4e1fdc02f86970c82190c24e85c31482498451e8c1b14a2191448287b124ba261451c8b4f24b2495631f8a490c5a100c51a841b0d0a1cfc92a526180f201ec03e87a70fee017c34b86410c8612742e18a411836294431f8645120a396c51492610f6249744bf8a3917f6160421e857f0f9e02bc1b185510cd60c02930c6430c8a241431f8c1b14a21e9c04d809700fa0c5c18f8a2d01f207cc2bf82550d9610f292ec5071836294431f8a490c5a027404d87b11a2e25fc4c280bd17a62fec5a7852f0f9e) (ReplayFast.packedGroup 6 0x40443cf87a10ca949d66d38a3d14a23eb451a9275145203cc2c28e059c0a28e293ec38524f70c941874e0587da1eb44bf8bd30a6e026404b8e04a4f3206c2fb8d98a4ef0c9417d527594a2369c51e87ad130e39d4833c1b124e9404e2fa90669f5b364439f80452089369e5288af70aaa364439f87e71b4e1adc51a85950b3a03fc2f88d910e7e1eb44be8bcb008a3d7c62e8a311f5a495c3d44fad871a0e3c57b85f10f5a261c73a897d194225fc61a8d9113da02344d98a4d076618c43a38eb90cb63664386885f1f5a41b40d790129b4f294404e809b0f2e49a43838da69bbf02f443381109b23364452887ad12fa2f2c6ef8b40a4bb18bc3434ddf80f601e403e925d1ba317c45ee4d919b220e2c5188385008a374451c87a924ee268c4d38ca51cea3aac6ef903aa4ef01143d4807b00f201f429e925d947a147c93b4eab947a392c0d88eaa9ba349746e85277948237b62f587ea9ba301143d480790a32147428d8ded120a0d840e8830d062a0cb407e4d919ba22924317884914a249dc51e85f10fe6268c6528e2321ee1a1c0fc8a35147a36447298a389b23364481d5277909229442aa8e4b03621fb44d38e7524eb2d04755c07b00f201f428f8c3f148137463f689a3134230a45fd87ad14a2374452a87cb0d6a3aaa939c7090c6235cc32d836303b20bea938c1cb03ed37463f689a318521eb46e88a50a37f268c65290089ba3027404d8e310d6a203c8df87550f3a0ecc52687070c6237443f64ebb901e3aea937c5270a4a2412936c07900b649b400a8279028d49b603d805d120a051413d526b87a610f2934c09d01361e6c3cb871f1021499e29d87a8a4cb33ac171525f9472497628b8b40a4b714342fd8d1ca4b30514681525780fa017c28c851d0a36126c5b78904a4ab1fbc929c1850ab949460c2883aa49b141475043e987d214ba921c32d0f8d3a461c28e90a47f0e6c18752378b4a1f2c90ec4790e0e1bf282cc3ed1d41355604e809b0eba355282bd17b07e540fe0318ee3883645944754ec183a20d8275ec5250f513a461da839b1cad39f607286050ab937d626c9056983f32845e58c1e968f149c5a34dd583da0c02690c38d18371d343f64b63934626844868bfb199e14ba34bc4990d2d2d0602287a895fb076411349db86d21f324a1c36f0769245624c85c291cb1acc57e4697837624122cdcdf5063a3af2022c94314721a5c52289db146a0fb448a8c1b14a201145248647149a166c52a881d0c5a27b404689b311ca1edc4bf897d130e30d45e58e751ada1964383870d164e29647ec8a198fde1fac69a838d071e46a2472c8e5008a29245b18c1b14a237d418e80eb1451276e47280451492017c34b8943249e027404b84770d2211ba48ac8e5008a29242cd8a550d2e20742f2924d1229239602f807d008a29243238649093a166c52a8697103a23942f28d21122923964728a290d2e011452486471eae276c50c8a450766250c51c8c1b14a21e9c31687b112fe30d45a0902316fe28d25a0cc1b14a21a5c0228a490c8e3d5c4728a2913b61ec44be8ca100be250c9278a39013a025c51e85950a0a1adc6ea855a943301145248b63128628e460d8a5101c203b48888a3c93b70114524925916c523960228a4900be1a5c4a1924f1836027404b80ff0b32167c21889da808b306c52888e50f5a01144c38e7514323f645a08a350b1239f25a0c697148a306c5288943147223943d689871cea25fc61a80450b3618b404689b316fe34947e883b305263a42472ca190cfe1e9c03e8b41106e15ec07988e49cb70bfc0578e809683306c52889430d2e1eb44c4882d130a2d3c5a08a1900be493c2cd8a55103a18b404e809708de10442ba868b03f2396c3f28ec1062228a41b18317036235441db4ec18132025c09182f50239396e3168697183629444a187ad130a2d3c02f924f013a025c23784110d161a145a08a190aea0f5c23b80991cb628a4091811d0b36295434b881d05ea3b8a72dc697148a306c528894314721eb44bf8c350e0e2df40de862d0cb20f9c1f78bd3143201ec03c807d1cb6193c52687410da22964516860b03be29046b091bc9cb71a5c33f859b14aa1c7c3284b4196822392719c1a70c492d0650c87a71fb9239651480451836093e6ff8a50808b179450c8697148a306c528867f128628e43d3862d00fa1eb44bf8c35008a28d45bf8837049e15da41bc3d70879093e50c867f12861a5c5228c1b00fa0ecc2cf864f0c9a396c48240458d2e291460d8a51128628e43d68985169e25fc61a85e514321e9c3168445008a093c32c83e7106e2d041d988e50c9e19340de89050d16104492d4b418e7e1a5c2f2859b14aa20749268a5910161ffa472c985169e111441b84d9131220b42f28a190aaa1a5c522859b14aa20743d3862d13da023403d8079136601f42c483b31452193c3268905013e205c40d88e508461a2c15f8d990bda40fc52086ef0b8520de2f28a190aaa1a5c52287a70c5a27b44d986850d0e104426a8423037a15dc47283b3102e193c326809f1209093e0228697148a306c52887ad130a2d3c2f28a190f4e18b41278685082215fc2bb8e330765093e60d8a510f5a26244168ec11431011634b8a45183629443d68989105a26145a785e514321e9c3168d5d008a1a2c3438411168215da022c6970c5a))) (q (q (ReplayFast.packedGroup 6 0x194c40e859b14b23794729880b0fbe1c1c524862f013a025c03e8b7d0cb20ecc37bc3df1cbe11ba10ec6531bd6207451c859b14b237ac41c8a490c5e1bdc528831d0f66261c6188985169e37945268d6d013a025c4bd8a351bee2df432c83b307be0f9c23b846f0da21044516868b1316076c10e8d61190137de2cd902d14b125ee51c859b14b237ac41c8a490c5e40b469246f78b3629646f2897b0dee1c1c6fb8e3c9bd728e441c8a490c5e166c52c8a551bd620347388d191bef1b3493086589a33166c52c8653013a026c3cd87571a3137ae51c883901fe166c52c8045011a26cc03e8a510f5a25fc4c38bd317f639d46a08a4d0eae39ec38387150e261bf46ff85e52416206448191cd088a0fb4935859f0a5e376c28185771479372600a8dc8962f28f4282841100f601e403e8a3d0886156c1ea83d320f120e658b8a350d6e20e26e4c1cb1d01352629185211209315e78b852e9073372441c8b17146a166c52c80ff0ca61d74022809d012e017c3518c5708561664206847690732c5c51a86530cfe20e46fb8d490426194c0228deb1ca7146c1fa8bc29c6322c42d24df79ab2166c52c8767162e28d4022807d00be2ce428c851d0936241438281d119bd37262cd8d5514b12f0e2a58f570aa12e4e9368d02962f166c52c80450eba2c5c4638a2c962f2e4c2cd8a591aaa294418e87b7130e30c44c28c0b12fe2fec5e98c350362202c52a875d162e01044f18111178628e46068d411462293492b8b38978727b404689b3018a421c3e54b938b3629646aa8a510eba011404e809b0f361ae4516831f17261aac5e18dc89b77166c52c807900fa36ec28b85190c321ffa6e4c09b013a166c52c875d0f321c1c1098dc90cb6196469283df147236ec28b85190a3a146c7b287fe9b93026c04e859b14b21d743cc87071aaa294431887b3149a25fc6f2800b17f629541cd8e570f992e4e020831f08222e4c20883ed1b9228e26ddc6530cfe20e46dd854a9b9301143d9897d19422e043d44dbb96720eca6aac80d1aa92e0628b8b811479364631a81bd0cb536163ef8a54962f166c52c875d162e29440fc80450d6a1a9258bcd85146a3644020859b14b20c740fc86530cfe20e40d887b7130e2624618882d021e038418a838507360edc518836306d22c5c52a4887910e08026c8ca2d03f2026c04b83230d72094a6c2c0450b3629640fc8cde9a9301142cd8a5919bf1d7466f4cb18e9a1fb415e925c935f3aa43d649359c4637da32ace650fd9166e04e809b1b221cfc2cd86551b9229243178ebb14aa1b3c3cb8d850e0e07646dd46558caa28f40228a2d126a263628b87a8926b195451e859b0ca6027404b805f147224d451a85870d9a454423a83cb081924d62cd8d91126a292475d8a550e8229343178655147a1cfc022807d00be344c3838b410a3e14844c649358b3619547258a3d1b221cfc02290c5146a01041f6893508a210447cc49358b36195447889351d562d0232acd910b361cfc022809d0136195451489af146a32c45168d491472394c52486b51c621a8c3cb8a5508221c1c3414e538be227b404689b3207d32c64d78a350b36364439f809d0136025c6e4832b149218bc20d86cf1b0a1e5c12981d90e0e07e4658865a9a93166c4d78a350caa28a40d885f11b2214e439f865313da02344d98a2d063201046a48a490e823aec20d8a4d14aa4594466886511d6426c0888451146202f41ef92570aa1352602286b51a921a941098e54935f15542cd89af1ca60c9c4e349af8caa28a40d885f11b22166c8a48327135d452639f809d013637243698a491d7629543cb870720cf1894704ce4d0f9526be51c8655145206c42aa8d910b361cfc32989af00f21b347048017003203f491a49af8a0a17c402286bb0d4610444d746559b22166c39f832d0caa2924022809d01361ad471887970d46295438384110d0628e4758c59121e51a0e2f885051d6119562cd85f10aaa027404b807d0cfe39a451c8e0d146a164c3669151229211d22cdca510b3629243d689871cea25f46508bcb130a302c3f38d910e7e1d0452692690e9a1d2c4f6808d0caa28f42f88af720ce1a0c31491c901fe167422284f71202497e8558844a393195451e85f114a2166c52487ad130e39d46c8874b0e9a1f9c39f8741149a49a44c28c0b12fa328457b90670d0618a45e590a121570e3c62e50a193da02346cc882310be241c8e4906c8d0727b404689b3035e06c40d48d99108a217c69a906d0d06106c51a86d1145a0c6c4f150678f5a261c73a897d194227b40468625036206a45148d9910be41b420d8a350b1e28e42828e0587de3a8232aca510f5a261c73a865520ce28a26d3c28f052a0ef25c7c4ab0c5519560798b8f01e629442c485851c0a28d22cdca511b221eb44c4882d1b4e28f493a859b0caa0e3415b83bb036228a47d6c0f3171d19566d38a3d14a249d42cd87ad131220b44c38c3112fa2f2c4f6808d00f601e403e86550fde308c2f285f70bd601dc52088a90a3e42842bc85771452038421881b1021e28d41dd83b700823c8614682e28cab369c51e8a5124be0e3c6c887e90e7e1eb44c38e75130a23c44bf8c350cfe27b404689b31fb219547d68a3507da3f448558823108a25bc69a82931e423492855c4f3215519560228655208a28d232acc3516fe) (ReplayFast.packedGroup 6 0x28b43568a49063623c44d983df0836113c0468451008213cc02d84ab057e087c74891891dba42840d48185077501e610e8a450136017404e87970d5a29244d98445008a01ec03c807d00be1e7c31b8d1d149a17942f38b050dfe29045c98406811b13cc34d8a5500b612ac20d821d13da023477690f70d0a1a340c386210c6e07f46d3871711ae2c32371c69b14aa016c02e809d01361eb44bf898517f62d3c6068a31104a1e6468f873f1a351a6e02e89b307be08745228e9d14a22bdc52c8b270d361b8c9268a3895ef08745228e9d14a201744d98445008a01ec03c807d00be1eb44be8bcb15ee1f941bc8a3107163d7c7438c5d0bca17ac39f8a3d148239c42e185c516160f3493686fe95ef294434d86e30aaa2bda738c3cf0a2e101a57bc59515ed35360d48d4c9cc70874522809d01363a6a730c04500ba19da72fc7cf0c4a0a5472bc17b12b939565e98dda9ca7010418c822a936726cc10e8a45008a37de02e86749367087452289b30d8229426f2c07b00f201f42f38de5148126ce10e8a450d5a26ca6f1c3d9093536fe1cd830c936726cc51e8a49043a2914362805d1b7e011403d807900fa19ec0f68de51482179c6f18b8c9bcb011493787a89bc732840228c2f1a3936fe18d8a2c9b5b15846aacba118b935260798325062126ce10e8a45008a017433d81ed1a91017610e8a450e0e1cbc02e45399d02396c00a923480bb295402dcd550f9626546148e630f96266c41689991cea263c4568995121a355429c8a390f920874522804500f601e402e805b00fa26cc0f683271a9228f42828531017a0bf41c183370f5249bc52085e71fb2189488981b10352028c0638fb9025d35260228d490f5126ce60a8a2d147201144f6808d136636b41b187a90a0636fc17f8333145206c44c985310a5e18ac31283b705be0b8406284a910323c7a6dfc503169a28e26d6c04500b60bec180833301be02cc3d44d558a7228e43e487cb132a30a46d68995194a243418b821d148a026404b807b00ba016c60a8a2d063228a47258dc1017a046c17f82fd01c207b41c1903b14b20e6c1868d55042d346636488928a7314e468c8a51182b087452286c90136025c60a4dbb8bea322a6c2c0db1a770cbc17f4d19843a291429c81f30f5a25fc5fd87cd1a270d8c640c32305f5315e1b18f3e982b07cc69d4a0986d23cfa449c591066b0cd43e345398a7237da37bc6ad0d4914e651686f70b0628f45048a490a72104410e8a450d5e0114351873f1cd228a46aa8dbe8a7328b437b8a09149208745228583147a356c51a8e69145201046aa8a59182a11441ef8045043a291435786751cd228a429c87791c2114e618c81b1008a087452286af0cf207646ad8a35008214e403e8fb30d4a10ec0fc851b044e154444980bd1862044260ac5f111d62f2c6508e609413160c51e821d148a1b046ad8a351cd228a45048a59178720347084a098362106c4f6808d136617c48b28c148def0874522832711dd166e35787c6849f16443609242843b166c52c824f101a087234bc62f1a2508762cd8a59049e3554524862f0dee34643668a3514aa1a5c10e8d1314710876127821d1f4e28a237bc24f0b3629642b28a3d1bca1bda34bc24f0a721c1c34b8a091b091a5e127859b101a2962127c59b14b2093c4058696978307340fb497b86f21f92461c8c306e51a5e5288697063628b45e08cda8d2f294452a87b712fe2f041278df70e2a1c4c3848a4d008a25ec7648a510f6e25fc34b8bfb0ef61e1437f865300ba1f3c6068363146209e40fb83008d2f2fec5e9821d145227b4046807b00f226cc03e80bd01b6033451c920b0a6246f469a8feb0d2e29025e0cbfb17a630d410e8a2914aa25ec35c86d1065e292451a862f0f9e0d8c8ad8a3916fe0fb40ec8537017a0c0a5c5c0db0aa12e0613c86fe92f737dc2cd8a59013a026c383870924821e5a127ca51049e25ec52a4b178a3e2f024bdca091cf520be41787ac849f093c528483997a630d462b481d840a0c321d9cdf123d1093e1278a490b3629645c586b7146a026c04e875d0f321c1c35c8a2d1bca29343188fc712fe30d432c8d250cb60f7c6dd8a38849f19fc2cd8a591bca29343188653103a0874514809d012e1eb44bf897d186a32841278a3512f628e43ef87070cb2196c1ef83b308de3eb458b424f8b3629646f287ad12fa32844bf8c35149a18c4329881d0fbe1c1c32c8d2507be28e45e18b810a2e106c51e421d849e20e452a8a091a220872504c59b1ce2296241cc21d1686261441c8d8b14a120e62cd8a590aca28f46f2824f0def378c61e424f843a2d0c4c2859b14b21eb44068a50843b08742cd8a591902295437b8839149218bc504880d14a23574384824f1499282652a859b14b239c432d46f78b36296410e86f7049f2d0403d807900fa145c28c8a3d141229042f38cad049d37ae1db83bd056a0b8a37bcc8114aa29341d986f70e1214e46fb46f7990229545268709043a20e4524862f0ca6027404b807d1bd628d472986f70cb137de73d8a509bd7320452a8a4d0e12194c10e8839149218bc32c83df1786145c51e841b1702245c6b0cbfb1a81320610e8839149218bc2cd8a590ca601ec03c807d103a379440587df0e0e25ec51a865907be2f0c28185170a3228f452086190bce1ffc39f8e9492f7)) (q (ReplayFast.packedGroup 6 0x342e3f68c231a15386e14a8e1aa3770a448dd52c5829201ac0ca837b04da0d62961c3572435487e3ac875b001d0116022921ea44f01149135229808a48a2917c045245d48ae022922a80130114004514d808a4532891c045224530160228c048e4f01143934ff7808a3fda662c0451989304e0228c1296bb01145ae5049808a4122810c0452041409602290249ef301147bc4f71808a3dc27bfc0451efd3dbe0228f6e80230114008400f808a003a009c04500253e060228f809da301147684c7d808a31f276ac0451da93b9e0228ee69e5301147944967808a259a4c1c045130534060228d00963b011458e4b33808a2cca5b8c04516e12dd60228b7480930114024404b808a012a5b3c04516cd01ae022806a966301145984b15808a2c52791c35f06b2065479152c18a0a2c1a95fc6b70ebe4af621786a8a5772b548f68af4a573011404b800f0026004401f86a8a56f1d7466f86a3085e026295ac62f0cb138661948e18a5671c7c38052b1808a17442e6806aa55f146c28e82ff03ca00ea956c16922b54a5619280db252938d63188e34a557058c0a452a986523f2a953c64b0c9225ca952c6430c8a25ca951c045229a1f84950c2a9060141c6022801320e1372e022860f0c22372a94fc7090d2d4a764008d1f06294a6e3d384bf0982154294cc04503e6450433c84bf24514a5e5dc91eca45b01149165295a2b60bfc949c2a7252305c41c1528f85560aa4181528da13647544ed528b8c463f6487d5289808a2c5437f5073808a004c8395287808a45343978ee89ab7011418886a71ab61a92942c4e72507147c2e58b170b864a060b28e70a4ff0e741ac82d1100d3cb60ce8f2ca4eb10642798452a4df1fcc936ce2524b949ae2e685c8a4d32b745668ae11d16299a930c7030dfa0b4413d5257808a00440078013124148c637e92310e01492e07380c710a62172920c0450eae3dbc38088012463193c90dc2cf04f5483602285d30baa45347fb51cd82de0bf28e4c0450806417c33a867914221304154806a9b6f36dc2b0515f89c60f4c24d51518032125413e4b9f8d7e2e7a8a7c0f9062945260f38f74a2730214044912b887644a600b80fca2371dcc40351198a0e486a738c1931ce143163178d24a10f067484350a1903217dc5865087832a171283cc13d06bd40fe2168576a0630ba4129502d85b6094a801c5ab0b4a060c8d04fe3978e49727edc631160d3ee623486d481ef03dc03f4fb1932a24346ed4fad833202ea7ccc5f11c1a14144d189a1134e24346528bfb1cea376c6e0855b0f961f3c4ef83ef02b6108438a90fa9c131e6c3ca84f10e0e38243114f7389b642427b6c29905d53dae056812e9ecb095c3734f579d0e32d44ed498187da26027aac2150d493d2e45d89a10fe9391e7238d409e3f106c3a089809e2f276c65a8f5e9ddb2f2c45687ef0fd6169416084d31a153aee3188f529d57126421d4ea98966127274ec5e70c453a6e2828e91a2be1f2a747c5cb0b8605940a34e8980ca178a738c0b5028d39ae022800f224539a62f98af69cc7341c2e585c302ca12f42f14e6184120c32725c1b5036e059c02381209bfb0cac1b081d1042d37be1d08dee9bef184c3b687fe9bdf1dbc4004de59682156a6c4c0450022004c00789769b0711cc23a84b70819356e0cc8b669a3f0b5404b4d1b81f615e204bc045012d338e38487571589311e02286151f020044007803d00760c5260ac31b1bf92e4e36b8f548bbf01140b0806a8bb7176c03385de9387008c4e14b41806e453a57bc0351fb529664ec8fe294ab1cc488c4a5189da3daa526c6371b051a5628d86949493191c9064a45812a3c7a51ec037225128e63258f72946b193c9184a318ece39aa516c3c3227128a63218fb093f30b3481849ed89c649aa334c6692235272e0e68f4a9367191c8954905808a0044007801312552096671809c8dc710bc7b4421d816a272a04ec045001e004c00889f881372a0c1068ae48133011462340978022400a02fcabb15ea40ec564405d90de244a02dc32d1359011602f8a35043a291402281ed0d860272022c05b00be28d410e8a45120a0fdc022405b80b6294402e809b145a0c7c51483170132025c0758e8e8137017418b805f146a0874522809b012e07cc36582548d370e143f6407b86c637ba02ec07b043a291402f8a350806011602e821d148a017c51a80451ed901ee10e8a4500be28d4361805b14a228e410e8a45008a01ec3d8897f17a614bc1ef8df680f70114617405b843a291402f8a351ab61b1c1938a391e8e26b451e8a290362023403d8933121a492c10e8a45008a016c3838e891bb5027610e8e611489023600a81ed1d0101ee6f2862480bf08745228045013a026c02e805f14a21b0473186770f2e20340ec873f14b230541938a2d00f606c418c804100fa24cc4d1853d1d561ea203ec869111e043c65e822680f70874522805f14a21b0434d8a5500ba398c4068a59013602743cb873f008a28a47258e690a7a28e42828b6280f30c9c17e405f80f228f402f8445136639c45a040798d361eac02e809d013601e452c88110f321cfc6e8407980ba0874522809d01361eb44c2897d169e32846c487970d5a292420d807b0dc601e4345407b8d3629543d68985169e25f46508989105a0874522809b00ba02746c487970d8a) (q (ReplayFast.packedGroup 6 0x20da0d3c1a70c4a061c08753b783fa4ed63a28686a6cb00449b253b3a5ca1f8a9d8c51922ba2c2c2e453af8eb21d6c73553ad8f321e4c16282990d8a0baa9d5cddb0a5e141c55f53a98d8a4a629d3c2ef11394e963b38806a747079c5b953a1936a4e7e2c29238a73b161484180db0a9a12f4768914d03de0c0a464c5a5115a25f21cac8c90729420e06d9082a73718fc35986a49f4704a47d1532d88624cb29ccc16302954e5630a9394a72f202c97f53958c26025a673c3ed19cd4b8e31f92e2a6f7065c1b08f2d053a09f29bac215062a4dd42ba8a38a6f3003c10a914ea6a70e8494e4be3a6f24d4c5f15379802a4d849bc83a107464d529bcd361100e1a848a75353a6a6201c88d93791dbe4dec7c09393807a0c529a9c3a107461fe49a993552726020c324938106161aaa9c9d12326954e460a18904a71f34d49c6c871025d4e2e1b082cd06292d263b28b48a07f160481f538984120c529c3c3a10746004a9c2c551022a152a9bfc32926fd4e0e35f9054a6ef4d8430a9376a703004c2198f80a57b0e8c07a8314a0ab1dc495e4b9f8d7e08342188b9f1b521aa43d3937526f241529bfc3a301de0c4a9bec4990df94dee21b803ea6f303ec9925377a6c2184c0075375a4060c548a7932526724dcc01d52038746480a9b3d36326cd239631f88e4a6e710dc355537197624dbe07c9338a6db0b243cc536b8bca4da66ff8a70a6cf067427682d726cb003c0098970a6c713b40ce82d7002141460d59050a6c303e4291857ea6bf0c1c17e42a58f361e4c15282eaa6bb221441e535b8c2a03ec1d180851dbe1a847c0857f0a4601fa9acc49924c13d967b28358a6af0c8c7705355886e10e4007803ea6a7084c32580110ee22e6a9a8c36305f94d3e009800f0022006a9a6c32319ad4d2e95c809d0d221e9c2bf5349842a40842bf5347814203a29a2c7631a3d4d0e1b4908f17f2233a9a0c7650ec6448a99fc3231cc14cf6202854aa6772a8c5558d73154d4ce6325864900754cde74080df266b01940fb4c33863e01043db8c3302194cce18f804117214cc6352932f842a2092996c6bf0d514cae1758ed6a65307b417f5327842a0e8418653258ee21dcc735532382e215427c0cf810a4215fa990c04d0b2a048298fcae9150e3a5c570531d8736201a98dc75b05ce1e5a98ccc4b0c4d4c5e38086fd03aa09ea8d4c749235143fe8c290fe9d2b1d0431b8e94a33b14148ce87ac9d0b3ab440087631cd51f763ee8e84a62b0de44bd8e8585fa035c58e4c978be23a143e78c970f6225f44c38bcb1cea38e671c8c5c992f17c41d383af192d3a162f88995131e26646148bcb1cea3a12989c78f0f0a0ab2988c5071a2d4c3698685c4a61f1464681930d8b8604f4248806aa6171494293892aa613160c74c4f2786f63c9a983c6d30b1a2f42982c32324514c0e18e8a6aa603081401e52ff9a024b9497d52fd8b1a1b3471e52fb8fc21f7c2eb914c84ff0a7413f52f9869e0d2c17682ef06da0dac58f52f78e823ad434452f583ca0bea979c7e30fbe4b9639a914c9f6b1a947da86a6a59307b433d49b5a59225fc5fd851725ca2b244da92f1981a2a32977c19b033a3b7a974c27500214b9628b8519136a2a3428e851b00364b9439a8b1d0bb2453497587e303ca202c7c28a791fce2b2a972c5170a3a146c00d92e50a7f3b4429f81e906fe0c02972c5170a322afc4da8a8d164e2b2c96cc38b259733545f54f7b8ee62002671cce306fe0e049654ce386024bac29f8c050fc926d6964897f116225f45e58517136a3dec1b18bfb25d24b244bf88b112fa2f2c28b8ce3158226d47bd836317f6147428d801b25de4b6497252ef8f4e07341368f78a5db0d7c0ca81489ef7145c7bd8acaa5cf0e5c0084f7b8a2e146455f8503232926d628b8ce315824b244bf88b10a3a146c00d8519157e140c4da8f7b25ce01ac1cd835906b609cc093813500221d8c40385e50b4d4bae06e83009ef70e6c1b1851719c62b044da92c9130a2d3c4bf8bfb0a3a146c28c87a71ef64ba61be92e58f9e2b227bdc01b18fa01ac97281eb053a2b147fd81d706c22b0c0fc8f7b0c6e3c0434349b58a2e147428d801b0a321e9c03380691ef2072c0e6839b062a26d41b052e780ca09b41ac835f073e0522972c2790dfe28d43b6849aa5c71ac441252e18fca4b7e1be837b00d54b763f187df06fa301296dc47b10754b2e3d3806b1eef30147bb4ce38a2e338c56592cb259225f45e5897f17f64b6456487cf06c60d641c290d50fdd4b6628b8acb0a322afc28e851b00361e9c7c28beb0fd60e1439f835906c23dfc1be8ac502921d040c98edf1585338e28b8ce315923c3640592d51a020dec7684ce3a5964b244bf8bfb0a2e147428d801b25b21d8c3b28ce300221f341cf8f0ca5b31e9c6a08ac51a4e1bfa965d2c912fe2fec28b851d0a36006c13c8ac525964b5e6a08ac8a597145c9658acb0a3a146c00d826d1da24b564058e06a59f0e6c6df8807062a0ca451252cb8a2e147428d801b04f22b140e8826d259225f45e5897f17f61e9c965873f0e822b0c35292cf15923b44969ce0725a31e144bd52cf8a2e147428d801b04f2350456252cda3ee0c02965c7e721aa1faa5b4c6311ae61c245b452c98f620c5c28b851d0a36006c964831123ae036c95792c6a5930814963c31b14f1) (ReplayFast.packedGroup 6 0x435c73884690f72438c2e185e50ff60e9404482d30c3e1614188831728a61fbc4d189a9185220b43db8d9d14d9514e9b58af29e3f2b745758af115522b1c57287091e3d51463048013001e3d8aa27c0f9086600fa7a8cd0d28563d441d282d70592513c044941f0c3e1e644088d5f28864ec2a18d4311ebd513e686851901122c2c2e1544d879610eaa23caed0e822b9a9e6d41f0f321ee44084f519a1a14649d8819528864f3430787fd0ff6507c9b68013001e051c0338f50a88b0cbc17e541f88ce12dc28053cd9a1a4ec40ca94430a32170c25883cd1ea3503c2044d0d9a1a341c7a893cd0fbe1fec87494450a4a507aa22cd07081611a4a22851f0a4e3d22a22c5c9028a50e67b18f48a7e700ec91a4f51a1d234349f98f510d9a102c6e7c5251b9d507617587989ea33d441c283df288e341c1ef8b470b861494205897712e625ac49386b7282b1eb45a88b929ea3341ca0b83df2896004c0078d89081625ac49387091ea22d0c4c287ad0d9a41c29f9c3971a193d66a0e8f590fde268c61487af27e53436683941721d250e468683a51a0e505ca2589fd288a171a686cd07282e50541d28d0728960f7c4fe8d0ca897183c2e194498a4a149c0414d0da7f217242e38013001e02646c487a70a061ff44bc896b124e1aac6868b9293fb004c00789fd0819511e2f29441a7e21fbc4d189a118522fec3d68add15d635045785439810a341c874943f0b9251042e19445287211a404494150c3e15ec73881630fc951163fd87dea883341c874943f0b9251042e1544381624f22a20c08528720b2416b94370f321b343fd8810a87f14942938080a87b15ec30f543b95c22af45568af515d23d7434b4f599eb22bd2a1cc40b081e005c4fe543788ce12dc207541b80ce01a41c1541588b60f2c20550e9a83643a4a0a942b25cd3ee68ad9239065e3ee2a0dd0e9282a50ac008941b0ce2026400882cf0c8a075aa1ac56b087550ce2808798a85706740ca8d02a837506ca1554319f8243c2a17c07d134550b64cb89daa8570214a0a8519002a50ac234854d27924ec2a15c085282a006400a840900ce051c9d8542985920b5c72c5427928238d2a0dc64f284150568748019282a506c3228671284e00440a1819d0b8e2c2c24893fca84f0b4ca12c27303ad508e1ce839f0021506ea0a90e900320f7c683840b08b6506c0ce92e6a83f1f941a985c8a83728d41c293cd0b8e170c0a183570f4e004404c82d7073a075c51c81d90d9a507aa0ad0e9282a1b0ca0d542185ae0b3c37f541ba1d250542338019081a341ca0b8067002a051c2e3941b0b92147c30f541f966e31ec75c941e98f731ec579541fa7da2b82a0ec93d16862f2c4c287ef0f5e2bcaa0dc015028e171c008941985920b5c3fd8798a82b006420584070c8a19c42589415282f06740ca85c6a82b004404c82cf03ad504e1d183a100215046043808907494f260b08146a1d3021c874808927920e929ffcbcb23fd350e5658ae91a862ab29e4d3c90a3243a404380150c1e170c8ae8489028e05849ff940f88d215329ffc51900322d5c20453c980324f249ff848927f900ae01587aca81b18dc343540b956e18dc55a54098a3e15daa03cab725ee2ad2a02ca8d0a0a2a2aa01c46908b615da9ffc08721d202249ff83a4a8031eb457553ffa79243a40438019002a4fe40a3806727fb1b0c20353c9a1d200649e453f98c1e171a9e4cd070112021c9f783a4a1d34f2428c8b572792146400c90e90d9a102403484b1096e4fe49fdc1cf0f514fe628c85c309da45741a986cf01120bac3cc87bb05f54fde56d8ac115b22a8c20d8a4ca1d34f248ae83530fca43a42728a3507be0e6c9f885e5070a1fbc4d1894118521f941ef8a350f5a4fce5758add1d762bc2874d3c922ba0d4c1cd813d0a3200642e18489092e139c26d840908d21adc035801908120f7c81f87e5070a1534408879905b60a849f88c7b01b648bc18b90e90f6d31ee5758add15ca2bc48ff8c7b172543a64be8989179620b487491ff27be1fba874d0e914d54fc65798af50f5a2d447ac53ed966e4fcc9e58eb920d341a457553cb95b61d0456c53c980324f2436686c108154f2600c93c90d861b142038069096e4f2c9f693f0a7eb2bcc7508abca7e34f2400c86c3080e12c40338671002a171c1a993e6a7af1eb457253cb8d86183c3b193d727954f2600c840d1a0e102c03484b70da24fbc9e493ed89da02244bd93e8a793006468393ef07be1034033840b0d6e28d459b83850b8e4f241a9873f27e207649f693f38fda268c4a08c290cba1eb456e53f1802a4f9a9f7c60f0ec64f229f6caf327d73ae457053e985d639629f3c2fb06020c9406f53e586620bea9f1caf50be22b229f0c5f115814f7e2f88ac2a7bb192c3d453db8d1a2a9c20d8ac4966f2cdc56d863715b14f665658ddb15794f5e3228ebea7ab17c456353d399aa1fba9e8c2fb06020cbc06f53cf8c623ae24a3c82d128d4f362e383530fc94f2e33886450032101c25884b70b8e13bc1ab843f0d32075a9e4c5c30a32103420584b708b613ba1bec37d00d54f1e23293c5896e101a82fc9b520bd4f0e26086fca78301ac2488f6ea77f1bfc3908f2920f348b483c53bd8332064c1b053bb929249727f1c1f904262ba47f187ac922b149448a53b98f4e18fc2bd857909d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x525e28c9309292e15eaa41c6c1290552a616782c9055946be1cb91aea94f0e743078012a94b09c4381440f9b9e103aa51c6c50da21022a4ec5f11589525e3048e6aa82f0674a0b500fa01e2b02207c5bb292e12f42078549293a19c47dc54a1a3fe4f7aa4ec5bb097a102435b94970a92103c1ef949ca90f193ca43549f9cd64ebc24b8700a93b4ac49168fb903b20a6c0f4835f028a249c4b9892b0c5e3ae2a4dc60b29322d9c3ff4f418c1e1db47a054998c165022a4bc5bb292b493c679549386ae172aa48c1991cd5523e599837b209143a629e8a8ca1c316c43fe86fc8b5f149400b849921c1103e2dd840f21d216bca2c548d957614145645485956e521455e53678592092a874d3670a4a0f3487485baa91726544c78c2917961eb43f68af2a90b47fc55a544182de05c41805429887a021c26e9428a6cf103c3328c39081e16ec927c6c319ed343654594051d4124464888dda881f16ec686840f033a16c4a39924f160a13b4009524f9a1a16ec20785b128e6067492785cf097a10240ce86cd0da20e943079440a49f12f4679924f00322944009440f9a1a16ec207846726ce15241fa94850b9e146436694290c3652260cc8195290f02ec03f54858b7634342078467097a44143ab8b05081a173c7a0875716ca1b44a205481981a2a42a20c3a307423624007925720e241cc6f3c369063634aa207c4bd2902103a686c5bb097a34346f386cd247630e26f3d4850bca379c2dd8d0d0b9e5102a14d42907494db616b936ca90b521c3669484a90f3434a4284671bce16ec1ef85cf256215249f88385102233faa42c5bb097a3434a40c51921c643a42044cff99fe507e3cc8f5385420a8c1804cff8e7e1fb44d1894118521eb456e8aeb15e233fc7a94de78b7634342e784bd07be379c0ce87fb0ffa183ca0f948126da004ca41c6cd0811520630787fd0ff606749b6947d9b12372ca2ac0130022003c4b589270e1237e666e8f4e9bcf343428c85bb1bce005c1e690e09bcf343428c94170b764ac42e785430a92174425e83df081211ac6fc94550d9a379aa3cce3b028d379e1c281b50f52379c35b87630ca21ffc0ea81cf0f1e0ab41b1947715ba2a5c5758af10e1250b45a18b92a8ef1eb44bf8bfb0f9e45a45375455a82e2c2c00790e0a82f021c0ca8b0b0b9537e62dd8d0d0ba2146404480851616172c0a386b71c7534362dd84bd1a0e50dc679924f002e149468685cb1bf206741d2819d01123afc30f53fd810e0e929b3ccf30a4a341c874c01721c334342e54f4395762b249268af09bf306743fd87fd0c1e4db40094d0d82ca06540a345bb9a1a37e42dd8519175916ee6fc86c321c206747a18d0d1bf21994a1085bb21d20e14a30947f09da004ca4145bb9bf23d0c68690e10ffa51fc2dd8baca1c33d0c6868df927fa43827dcd22d060137e6a3b941728563d0c6fc8fb928d23434874838526ce0fd43669470a6cf50aca3485e50a320e14871947f0b921cfc276936706ae004c3818961290218b432389050fea268c7118c5528aa4d3aa3bd41728563d0c6fc8fb928d2146468690e90ff61ff43078b0528fe507c871846928fa0e14a3b4fb9872e3d0a6fcd417285614647a18d0d21d20e141ef8915168e4c3c68185c30102249c041827106a6438c2348467290a521c37f862d0c8e1b343689071124651dca3c8b43130a3ee46fc8938a90f25c40408083070a1cfc366884920e152161cd8f42a8f319740ec9312a82f3d0c68690e9070a341ca0b924921c251e4a3f87fd09da004c2f2840b0d9a51b2a3fc6fd0e021e9c1ab85c8a8f30b5c5828080a1c3170c2e387a706ae1c0a7a1d0e128f20ff4874942b1a1a1994a108f4314a20e14a3f94838d8252060079470a8ff51e4a158d0d21c21994a1090e91e8629443fd87fd0dfe507c13d82990f313d0ea108d031e86051c032921b0dfe1d5c1d254799a1a4384332942121d251fc0ce8a51002651e2a28c51f28a151fe68690e10cca43a448a94798d8650627a1c5271e86003aa3ac19500fe149c2e25419a8c251d420350e1a83243a4686947928560e948748d0d28f250aca0c85191626004c007838528f61ff43fd941f21c211a4a3b947d8d9a25caa3bc013001e1eb44c4882d0f321b4416d8923247243ac49c50e1a1c251dc204547b8a32170c2e290e32886503aa0cd0e91a1a51e4a15851901120b5ca398b0521c20204234845b08ce1534a2180af1a062e54a0c861ea8f3341ca0b947313fa51242e18a5109da493ca3bc069246127f668389fd0026172420687a728eb01a4930547385ae3e0c918547192e217949e98972a8df38948ff546d92e64f4c4b8546b968e435c2e15469801e1394924c5272491519e4b88979003625ac4b094631255519605e8300a8bf2a9c5408ae3158a517c53554638a0a3a52a30c4b1079a101aa27c579289e50229fec4b1079a4ff2a2fc41b2165517672d8310a8b72bcc5758aa9158e2b948ff841b1c4a293200fc01f137134366868665187234343608d0d21d20f7ca2b94598cca1ea2a2bc5030a4a149c4bc8ea112e5514ea2181471ea3058c1804d0d9a1a14647a890e92762051486b85c306a61f941cd851928a61ea41e88f4928ab160c7b154538bca51061c283df2881435e58583cd01053d46686942b0a320e147a887e527621f7c1b1944302c6) (ReplayFast.packedGroup 6 0xe2c544550f8b8e543c0a35517aa2e4f5c3d68aeb15522ae4a318ac6aa2f25fc4be8bd317961faca8a87411586376c55a5515958a376c55b55139a562bb2a88c7ef2a17542ca5f550f8a4e170aa86c0971cd60c4aa85c741299551961b19464aa1302f408554f58a4e53d2a83c0b50075541654b838b28b5540e5798aef15d21eb431b8985169e350a5f4c51f17d1540681593f4a833066ca0c54ffa7aa2bcaa0cc1930b8d40ae8158abc93fb116c3328c3913f943a674390e893fb116c36186710cca101ca0c801513f9479624b91e4a9fb4ba40eb54fb871653e62f88a8ca9732c9ca5c54f7869a0d1c0c08130a9eb0c5404b94eb007953ce308840f23b553c6007813b28f601aaa77c41b21ea25f2a5cc45b297253a628c9458a973116ca7494b8a9db41c40088ea112f153a629394e8a9d7083c18a54e98ce21b0c4fe8406a9cf2ad45578d1d153953965738ac91dba2aaaa60c0650276020413d54b9a8b2116a9aed35d03c152ce3d482390c9e52ae057803aa9471bf41688702a90f1dbc7c1547b8ede09ac37f543d900e2f5c2e153cd83de0bea6f3d4b92762535c2a64bd789ce2c2a233c29d0601116e2078bd708ce53046f3845b29461b4403384b129921724a6f8f5b016a3d8a6f3c7a70a323e6c6838ec888b72f5ca6e845b08d2119ca608b271f361f943bd8de71fc70ffc8a64de7a9821034683806700d2170c2e490b1262e3d6c05a80892879119e5eb84670f4e1464293840d1a0e01a43819261039a27f6033941b27cd1bd632792e90dfd119e4fe8bd71fc612f4679854925621024a5184671bce4f34a3d86f50f5151eea0f807f0282172c0cd80baa83f193c1378702a79b379c408940720161e6403f82990dfe03d4a434de79022507c3ad921f0eb200444bb89231242379c4b94fe393fa2f5c7f194a30da2019c03484b1081653242e494df21623d6c00a921f0e0209ec2a6808905ce4f32a03c1370282501c0354fe393fa2f5ca6e86b708b611a420794b307fe1534a6f94e328f652ac39f86f90dea539406a8f4901ba3f8c03554e587fe17142ef80b100fe3f8e0f481d703f23f8c54b8add15ca2bcc92e8e251d0d3f8e0fc87ad130a25f45a78bcb1fc62a4492e8a929fc73a1c7f18ae0a95752ac2f294e4a8f72f5ca6e846908b627f4a71840f29661534a6f84970c3e51eaa72c0dd01aa01ac8058971124624847f38972a9c715eca70c7a901f2193c01d54df8b86535c2e454dda1c61b54a6dc7551c3952ce2068d0700ce01a42e185c9032e3d6c738921f0e0244164fc831493fb2f5c4fe84bd220a10242338f41081e33cc958875723b618442d88f83296552ae2e2947b0bbe02c4a03d00b00fd4e4ea21830093fb103c5eb91db0c221d5ca55846908b6526458987a90c9e536c4fe854d24720354512939293fb341c4fe87010b920b34a0354db80ce103406e854ca957103c5eb875721c6102438085c900ce01a44fc94079ce20c5267fcac915ce34745554bd7881e0f7ca558cff0a06146428f852719e6103420594371a0e019c35b86d117ae1f941b194070b8e4fd4a6d81f929870c54a61830ca80f051c738817500fe06ec18a830f03f20c5c192940729b7536c5758ae5158e17c497b54db8f5a26144be8b4f1796534434494d394fe2a4c9ef8fe6a9a32b14a5f8c5ca80f295c4f48ae115e62ba455e8acb14e24eec759802b22d203041608b4097af01a403394d117ae4fc27acc30f061a00ec1078e6a97af179459b8f491eb20c3c18681f91a0a501c05e94d315ba2bac578870917ad53462e38147298b021c042877527d133fe67f94c1299e531435b94c129a153667e08d9ea9af065ca2154d18fca45341c084b10b9238ec7ad54c599fe5304a67840f21c610242e480671eb639c40588f639ec61b5419191d304660c4a7b1c7a90d260c5278fc215062933fe67f94ab081e3c7c234845b08ce1adc36885e507be535ca6c8f591ec64a5491c4f599eb253127b1cf6313e23d24512831303960bfc2a480dd1eb64ec27b1c6090c1a15ec5028e6b215a3d8a7acc3171eb21ebc4bf897d186a2f2ca6854d987be4fc2a6bccf3081a341c2e4806700d239c40cb857b29ab187c04484ed27d13c7e2f283df21c6102420593f100ce12849358f5b1ce2065c05894d50d723c7c30493892979535600a806903ee506c18054d38f5a00ac4bf8505186a2b045648b93158953463f594bf299a1d045c98ae69e3f3c7c59b87ad12fe26144be8c29186a23c45e591170fde1fac9e58eb90cb2008c14994471726285c54a8ac515c6480476c8faaa99f170ca5c8d06a99b0e2c54854cb87162a4a67fd4c90d6e398c23394ab10220f7c9f894c519fe52e2a64d0e3081212f42e14cff8a924ac43d68cff12fe2fec2dd94c787162a62a62ca97071631eaa5fc38b152952ae20783df2956146428f91db19e62c9ca5f943f215a083c18a94c3864a4782a60c5cf19e552fe307861128f952f60078146a97700540fb54b98b8651ec0438b0aa96f25046148b93280152ae20794ab23b6184430794b5a95e1ea2a59c097296339ac18a54af8ca2075400881d30eca20043c782d8a95b2b74559924d158152ae35b875d21c610242058801100e019c034926b0f1e18443078147002a003c14082d90d261ea22ddd4810f9e3504687440f9b9e103c2dd84bd2905)) (q (ReplayFast.packedGroup 6 0x546e3e783691535545614e87029b6f391420d8db688b7116c3125483859a520a5adc37b16b5544e3d6897f17f616eca88cdff14dd2ffe5ff87aca9db16cc8a292b0a9d3164491c54978b06525aa6ec7091e2d53565e58ca129322ab45658ae920563472a2fc2e728bd531654b90f915e152d666a9499aa221faaa4ac889040150dea1b8aa6a9070b1c156545f84120b62a2cd3cb17b950e6553893f286f2adc5718ac51b9f141468e42379b9e08daa12c4df09da1e628f2c52521624794a518012a83320347564eb78b7e3adaa0ad52b2782375c9b253ef8c2205148d89468a59f080c16c4f7994fe1d045404f638a0a3eda781c205061a090c0eb4ee395d62bc4a798adc9af3170c2e284b1027a01aa3dfc64b284a0844008445b836229a2207c27906c108de22d840f1af208dc25e8549256211a69168f031f7108de6bc8519046e516477184690a8e1efc20482ff0f5201a40e786cf03ed3b8e6bc85190a9a035411b9459081e1b3487194c91dc61824a0c4ee3846e35e428c94592472103c2a686cd21c60354a418c0e9273292c50b8aa715c627745358a811dc6517a11bc45b1af2146420783df046e11a42a3893921c61024a64926b24923de4967803b1ec54b3e28c93dca54f079469d4f798bca1b547bc8b37254e07640f289731d72249a953d1d30da93de651a8973007e00ec493892b0c5e3ae40ec830105fe34ec1aa83170b3a1c0458b873f1faa25c249cc6710ccb10147dc423788b625ec6bc8519081e0f7c2a680dd01aa08dc356893921c642c435c94dd0f52192c95380810cc924e61ef83ff245a01ac1ac835b04da09c4134814312e619964bb808328a908de6bc85190a9a035406e80bd2472116c4bd840f07be199449c84b107fe170c36a823712e6249c4bb87ad12fe30d45c9896b2872274e01e94990eae4b3a11bc45b1af214641ef840f12f648e42a680dd01aa02f433289390962170c1ff804b0daa42c425b81e527e24fbc30484ed290608dc17d82491cb108de36a82f51cb208dc1894939a45a01ac1ac826d04e225cca0a89268ccb14643328671080610143628f79245e48b4142831706b209b4138897312c200bc46588fd12ee51ac49c892b124625ac2f287b70c6e01046198985130e30a44788b4f186243b493a93b713a604429f8c1e5002209cc10182e706b20bd41254d79a92a35e27bacaf115ea2b9c5648aed15561eb431b951a9af335e420586cd1af2102c35b8d79081a128422d897b286e102c20794e924920f7c36894ed146a52d47ba851f0b8642c42f28609002209cc1ac836327e252dca6294d529e72e4c5848d72a9ab2bc45428ae70e82550aa62caeb15020c6ca8954b795ba29f49e595429eeb25ec1ef9249081a1284a76806900ce545451a897b298a3dd43d394d50b853dd64bd8a35298a20441ef94ad24923dd4a5b93e69eeb0044a128f75058e1e62a5bc363146a4fc404493e90e7e13b42e3835503ae07e4a5b8af1150a2b9c18d93baa96f52dca9f89a30a7a2b12a5acd79081e116ca7483df12f6492420684a108161b44a768a3527de53cca9994b4aa7f52dc4ca8d72a9db25cc4bc892312560204493802f11fa25dc041807f0c5e1eb4a76897f1d7214242858bd317f6270c29b815b0f9d545e7ac8315064a520aa8ac1f724e207341ac82f3061950564b5941512ed35e63608d78a833303c19394191eb135e63388ffb1af15096a1280109af319c4332845b081e53a4924897b07be1b0c362840700ce01a425084b72a8235e4a8a851f0b861824a8b87751eea0202a8bc811275a4fa43cc953f0101545619b85a12a02545c2f294ff27be170c3d6850328ae25fc4c2897d03762f4c4ab88f1169e2f2ca8a91170d1229348ff87410c6e07e401a84d503120e3444e81d7161a095c45f88810dd6000c2404d79a4924f0451a873f12e6248c4b8831b1faa515c6bc554386363f52aa0d4f30cca116c924840f07be54cc3d4553f858e075aa99c50328ae476c30785bd16be53b2a95c757278153a62588d07245a19c41ac835b1f7205142ef827104da435a7add03b1585116e22d86b51eb5520ea0c80fc9eb7116ca95851929d254cc366948321c6019c03484bd2a7a160c2e185c921623d6c30f80151c7602243ac953e9e9b02247a6553f84f61c02a9ec51929be1532a9dc215061954e6a559234aa6f1464a6f93b1161654d60439442aa67103c22d952b29d214643669483101a476c871806724d62004308860f0eca52f2a98c32705fe1ea40e789eeaa57116ca7486cd081553a6360845aa49f0c0417d833301bd3abe5548af3158e53fc7578c5c996b30344feccb51d0d116e4fe845b29d2493aa93ce4515d95266a4c8ef709d610f2a5cc0ef1cd527f622d86ad2972549c22d86c313fa2bcc3328ebf2a0927f6a5c952708b627f43f2952b080a4532a95c6c30cca0f7ca958ebf2a5b1eb44be8bcb19425344a98952d280954c6a968a8915262a34a97c5f11a3954b61c594a11ebd54ae75f9529957a4934565552788b627f43ef87e50cca3b24a92c4b12299548e57b868aaa431d045ee49fd88b627f428f9458aa3f2a545768a8121e229aaa69c185161927f6a5c845b0d5a1b1436189fd29a6541457954d3aa3a1eb44be8bcb29a243a43a094d2aa3b2a6c48c8af482270c340898314aa371d045e38c54aa33) (ReplayFast.packedGroup 6 0x559c5728aeb15522a5c3a095692b0d0cee1b5836d067640047d5556995ca2bac3a08a83149e278428f95230f520c5c19292a514da027c74383690716268c4d48e23105a555c34483b7083210540d28af6aacf1eb4361908b29c9548e28f87a90c861914333953905fd54061f09522a9cb25f45e58985169e2a245498a950e82293472287eb08222a342f2946d8a3e516ea8187a88cdb19b411b4e5f92fa2f2c74346f3977247fa337c35f0de649242e4852506be0d6c13c838528d9198ea0a866f0cc61c7436286c30e6231f409e94e50bca48b47dc835b01ba0e1475f945b1cbe5404a1c550da5624572a80d5711559539609e8707245a51041ad85c5070a147ca2d8e7b1ee9519e9588d029e27476c361860b0c22183c2f286670c8a190c3d394e52aee5404a3383632a1a3c4c1b055179dba402455a550d828a16fc01e9516a8cf1914a339560aa0301948a28375028a4f9aa72d1db0c161794ac685b30b620d8c916837506c249ac789c27d059a0c5407094e515e22ae456387cf1e264022a72c7ad12fe2fec3e794e48b8350541cd85c0a8d351a45a345c1846e19ec0f681f52ad2540491682f32a1a1e3426185c12b120d822e0c5c10f515436a0a950d06c209f4ab3943f095e1722a86c1450286512c756950caa0356241ac544baa02512aac7c60f16a556361ad85b323b555a6a0a82370cf607d40f695892ad1562e555841b1591562613e956fa87e1ea2ab4c39b06c216dc3d45415846e5054ab486412b11523ea4787dea5cf0e649735569a82a1b14361958b0c861914333956915e62a1c4b8831b12f647042e780bd2956033455e8d170b3e4ee48155569ab16199c3228643282a1b0cab492a5028a25ec8e08c190b9e52ac06683850b3e4ee4a2d5569ab16199ca0a86c312f60de417d83170f6e25f45e595690bca16cc69c8c18aad3191432187a72ad2020c0a28c190b960e144f69361183955a641b87a70ba6173c73795692add562ea0a82372b13560c33d5587a7aa3ad45634c1d979630749ef91ff293956161b082d902860042ac1c97b03ea2ccaac0d421033a54ba65bccb70fd955fe9588550aac70514ab18b46aaf710a41ee54ef8b8a170c09e848d00d551c60a28b47228a0d6c2e592b102e2518e25985e2a82b08dca3194150c8255748be957b26c95056a31864122fa5574362823729de5054a978143033a066c207821706b651c433d5415a9de518c320917d0d8a08dc33d81f503da085ca0a819d03363cb4a38c2f3062550562f2864122fa5574009800f28e20e143d6897d1796505409e837706b555f6a468cfea9df518c320917d2aba08dca77952f2af719ec0f6957aaa5f003c83854efa8c6190436182370cf607b4a77952f2af72eb4292852700fd54be320917d2aba2414009800f269e25843d6897d19422eb4281952ea2fb1d6c8be5579a8423c3aab9c9ed0afd009e0098e6b004d557624b87590df953be28f955ca8c753bc3618aad0d8a2bbca31957195d22a1c31b8af30f5a26145a793b7130e39d44bf8bfb15ea288c4f48a570bca1f3c3e586250e2206a44ae54efa8c6179436194ef2ae2179472f557195ca2aa45758ac70e823ad675a8e44aacb1c443e554ef846e1b0ca3185e50c12183472f8ae515d61d0497b87eb03f2269c73a86232abe2044278914f26da003a72fc7ad12fe25f44c38c2917f62f2c73a87eb0fde397c16087470e822b9c5528ed90f963f4431287110352296272bc7ef0fd60b0495887cf0c4a0a1472b4e5f8fde1fac1608f9d142e27745768aa71cbe1f2aa31c6c3046e518c28c94ef2aca55ccabb92b103ea19ec321864512e153bea3185190d8608dcab895732aee4ac40fa867b0c861914495896b0e8253bc95255778a96154406d859ca9df173495881f50cf648bc3218645062e258400d87af0be253baabac74d108955ce28c8015028a2d1c06a95630b9a07d47dc55718d86518cab2c5192abb3afc32186452aba540e9b095689d271d0474955018926020aa42c4930025519e0a294669d1301a474454678c8619140408f04a8c71b0c36283372aca518c4f48a2315d22af45778af3150e540c5568acb2a0218dc18d81fb08364b041f0919d01520bc2a31d5650d86519c5728ab915522bac56394ff28c5519e3619565046e52145a3956f0f5219ec29281ed28cd55be321864528cf519cab6c5f10035521636286c32aca1eb44bf8bfb1eea08dc3e78363290a55ac33381f503da1ea42db9560aad751049f35485802a149c0a285cb2ac212cca4255679da64eb2ab2c6c30a3e55942e189ed2acd55a6aac857eaacf15fc2bb80f30b3d559628f87a90c86191433394410bc601a4ab181452ab200fc2bf55638b9612cc9169561a35e0d6aaafd2a50f5219ec29281ed12e5521691681f5245e0c0433d8317017a190c32294ab29060c541c2945b0f5e25fc4be8bd3179652146e08acb158647fc562555d93da30dc01f555b8a3e172c0a2826d04d200fc2199554aab3190c322803aaaaf2b945268aeaaaab149400981430b9534366869546aaa72ad49268ac2aaa30dec597554f8be22abaa41d483042d553614e87e0aa9745349f355498f5a1d045e7554795722a5c5638fb19f623032aa2caf3196a2a5a686c9191a19550e738857eaa8318bc62a4b058eae2c12a9fc6370d1554ce01f803b0af9))) (q (q (ReplayFast.packedGroup 6 0x2f02acec7ad12fa2f2c55b8aed0fde1fac3a68c8b13ba285c525897f186a2fec84e92792b0b482c8f74ff980ae2a04571866315b6277450b8a4b166e1b5422287ad130a25f44c3898918162d3c5e58ff916862f6441685f1158a5614a4e8ab6ab0b173c97f90db0f0a08daa4ec31b0bee17d42f891230fda1d346cc8b9d2b26030ca01ce1b1315448e18d85f70bea1fa41c690e5118a36644c581df051e0a5441a822b1326010a7fcc7ad12fe25f45e58aed0bca2a047fc85f1158a448c18f8fdf14d5448e2f285f1158a26145a7949d0fda1cfc28c8989105a16047ef954b280640fc2bc84110852152c07c80fb1d6600ec958912303f20b94a8f826d072e5612a4ec7e92b2a52727fcc985169e32c461a909d17f62f4c2f289dd142e292c55b92791ff20c5c18f8a6b2b3e308cace90e71589567e4ee8a1714960e143f48fcb0d0a2b1426a959d8c0a2c3440c90a1a3021f3a7fccc35156e49e44c28b4f196242747fc90a0ab2700140fd84230d1549e61f787130cb142866118bfb2416277450b8a4b21413fe655b89dd142e292c3f4959280af198c36a805714fe2b647fc8cdb1ac22b9c909c88127a53fe656c8a13148e2cdc22287ad12fe25f44c38c351ac22f2c73a8ae711021fb4611874924f22ad46b693df0bee3fe48d481db1202196c27b870d14b206bc3154ff9966e2b643d6897f12fa2f2c4408ab50fda1d2418d8bd3186a179428f8ebf1ff2385432d921303b2142c45d82ef15260de49f3956b027a171293cc5cf25fe1e1411b90db27bd484e61189d91426291c7a783e724f13fe63f68749184627645098a470e1a23162fb80c291030e14a6583791c7e30640a2813d163a25ec59985cf053655aa02bc663166e1b5422287411102015c5ee8a2b13ee231418e8a5b0f5a26145a7868903f235242f88a78918b1d043d793bb12fe26144be8b4f179629348ff84d5071a062403b8d9911162e7410083c7038a22ea2abcd6112fd015e59b84450636015a19ccc3517f649ca02bc7410b421ebc9dd8fd512fe26144be89871312302c5a78bcb186220b452683390f92015c028804f0122014c0478093203a0ef474381d906c60dcc51791c105f6231405e83250222484a02bd1ff031213544ab81fb03fa00d43a08a3d1b32225c5ce8e87078e015c45d43398f5e25f45e591ff130a2d3c526897f0e824eec0fd81fd1faa168419c8d6114a50ce60c484d512ae2fec01a8a3d1b32225c5ce83c711760ce402bd4b700ae098c7fc43c789aa155c1e3842286730cdc19c8d73298d52de45f88972b3922063a08663166e16845218a7d110252dc18d87af12fe26144be8957169e2f2c52693b723fe13541c28a3d299a22fc71f82570dd640041e284809103198c53e8741166e1b54440831b0f5e3f544c28b4f2b2a4f82440c44506362acc56f8a0f148627543a08b370f5e3f544bf898512fa2f4c5a78bcb149a4edc87291ff09aa28f40c490391b3222ec5ce959f11020ce4695559f9566000c0528dc108455676440800309021b94375870d0571566e15c86eaab3323841f855959faa565434255978e82252c4d08a4d0fd6565620885e52a95564e3d7897d179626145a7897f17a63f5434290e50fda13540c480c2aa971604a04553981c2043aa41c0e1062144d689a940ca82b03e4214803ea60b4c14a0d8c80a4a30c6c18e8a5aa1832a4c3a08a949cbf03548cb46639cbe2bcc331866d0e5e50548609250a14b564c852525195d21b14543831b0d862ab43db897d131220b44c38c31130a2d3c478872f13d2295c3368aef0c6e4edca4187df0fca1e348a684c30942123492895232a722b2c6a181ed05f239144b891970e86027c55e952929aa0f84734525186c6288c4f48a57064a0bd45389197008206c44c98abd24ea41441db810f05c24942a41c72f0d8a174c59985d50b9e45340fa8c652a964c4c1808015002e0a0ca559483059e0c52852c1f516664292ac9c2a70e4a19040f6914d09224982ac8c1f516661f92a72c95b1349397e331866d0e5e505472f90c18c8219ec0fa81ed1666498485284912299397e72f86630e5e50543618ae5152e2baca82838b0e8247fc4d189a71c4639d434481f9218235242f2946d9c4e29b272fc6630e5e505436186c529ca1eb44be8bcb29321794a3693df29a21d0472f546d8a3e548c75f946d16ae0c944f688370b86513c2e7859ea9cb53943d655898b1e2be2ac3c0eb007554e633d82ff0c861914a9c50c18a3e3afc8609502aadf18e43424af98a322be2ab3c57f179f11842bc46f382ca172a331c6630cda1b0c37986410e3a2f3c5748af3155a19ec0fa81ed24c2124424c806b12e255c4293813b01a22af405d80e11d7e2b2c20d919c979f1bcc38e86410cc619b433d81f503da498424c8bcf217225ca5e7c66d0de61c74320867b03ea198c0f69261092201acab884990d861b1475f95892b0e2f3c53a8a791246559c53b4bcf8636190438e81ed0f5e0e2c5e7873f0dfe55bc4e5558995122a4c4908a8b151a559e293813b01a2106cab380baab0f4c2c3d455718a320374abf5569964625ca7bac1871ee9559e070919caa3b0c7c02080e50f6625f44c38ca1186215847bac17d021d1bce33186f32a3a2bca379c6630d861b14ab38ae715e22bb437995231ee91bce18b94c70de5559e33186c30d8a) (ReplayFast.packedGroup 6 0x8942f2821b0e464ac4a3385df19ba18bc71691968437086cae55213850a01aa10dccd50f5a26145a782370c5e198c36a8057044a0c6c909821b0fd25654874421b8636262441694032a9614ac36b84452b12086aaa5c09101260eea9e4cd03122a496672f9197280e4f2210dc31b130a2d3cadc862f2b5625fc61a8c7324b229bc1e0821aa4b32fec92c52138636262441680572426024404983bb245a0e145e75213930a2d3cadc862f2b5625fc61a8c7317f6198c36a822511ba1fa434284112426427492cd5ad2b75484e2f2954b27c5237611b86630daa015c11287ed0e7e0eb62f2922d075a496498790db0be256c21d6d2b104e255e4380422580ae198c36a8225075a29fc56c921311b9568644087ee91bb27645098a47088a2b9c46e84a10f5a25fc4be898718523b645fd8bcb1cea1f2c3f587ef202a568246ec8dd15cd568638a82c12b4123763d68fe712fe25f45498bfb17961fbc1c28dfb179d0eb6112866300ae1b5446e871f046e4fa41d687ad12fa2f2cae255c7a5be2caaae2c7ef070a0df4a6643ad888a0eb453b87ad12fe25f44c38c35179639d4ae25073801e41caae2ca2b13ee18bc3f58c8b0e9a4e421d6c71f046e0eb2adbc4c90d0952762648622875b4fa41d6949caaf316e41af549d8f5a3f9c4be8a8b17961fbc1c2837c875b18bc18d87ad1faa25fc4c2897d130e1d3461a8bd318162d3c5e58e7518e656ac7ce83aca7d31c7c24884ff0ba6130a9c8c6250c4605ec422890109ee0fbc2558658875b1fbc645871f088a0e3c1d688311e4f12444dec4ff09850df65e78f2706f920c68a687e4875b2114418831b1666189460a8285075a010c06181db0455237611286630daa111446e89d51486283c56f87ad12fe25f44c38c291db22fec5e58e750f961f3c3f58c8b0c460a543a684ab2b41237611286630daa111446e89bd13ee28ac54287ad12fe26144be898718523b645fd95ad169e2f2c73a87cb1962322c38a95a0a30f43bc7d550e781620c0246ec2250cc6015c36a87ad130e39d47ce88110f5a0c6c7ea88dd0e7e01a4390849109fe40669f48799058a1c0246ec97f186a25f45e587ef11ba4274adb4bcf86b60d6409e95b291bb26145a795b90c5e56ac4bf8c3518e625f45e58c8b0fde56dc462cbfb2b5a5612112c66300ae1b5422285e5179e08944628a7f156a4f7c3d6831b0a3e26144be898918162f2c4168ff9152617dc4ec8a13148e179436b89231d0e237468581df20313fe638f95a704e20dec59187f71256193caae957927220d7a491c3851ff2532a46ec5f71a161fb416f9019057e461c87581db0452010c41888331fd6381440c48c58bca23744de89f7145629dc2f887ad14f225f428f8bcb124629cca4e8e870e9a231418e90e714b523163d68989105a25fc61a862f118a46ec6bace1b0cb523162fb85f5161a214c4c4882d12fa2f2c4bf8bd31aea231402a80010782031c80b49238e3e569c138837b16461fdc491864f2aba55e41af814320e552761c2838b1ff229ca6bac7ed0e9a2c344228819114a0b8c8c348dd86361ebc6ba85f1155e147c51b87c90bca1b5c22291232806237410d5123870a0e2c5458ff99e4e569a46ed5c70783261c73a897f186a06c45c7862b09524ad210dc5f7130a2d3cadc862f2b5617d458688d711ba25fc61a8c73131220b438c8819256a2df40d783f107821a1434587e904360eea6bac9871cea56fc2228d7512fe30d44c5862f130a2d3cad58c73131220b46058bd32246386a6bac4451ff108965e785e50cc61b54222949d148e284c4ec8a7f156a2b9c3d6897f130a25f44c38bd317f6302c5e58e7527be1f2c2fa85f70f9e1c4c38a95c51aea089418f90e714d1089680c87ed056a0af41124d7583b6195c29b8ea102b635d2ae2ca13148e2114ae28a58ab9b49e440c549d979e5274ae5c9bd13ee28ac54287ad2b9325fc4c2897d17f656b45a78bcb0f9632c438a95baa93b1eb45e78663293a1b52ae3c5e514c217c48738aaeab8b24040ac95c389ee18aaae0c0e1021526de32689b6ab7b147ca048579085a10a407c86f52a653fe64c28b4f2b7218bcad5897f186a31cc5e985f10bea17dc4628ff91b3152764c28b4f0c5e56ac4bf8c3518e62624416897d1796302c5e984452b7a294ca4e8abaab7b261c73a95bd2b7f0254048862aab7b25fc61a909d2b5a26145a795b90c5e56ac6398bfb2b7717d42fb8b0d24162062adcc1fd0e9a4972adbc385298e48b41ac8efb06b609c40fb85df0601500e4c4882d12fe30d4a0155b595760fbc7a155b384e201aaad8c27120162c8c00d55af92fe2fec90555ad97f6468aad5c037006a1a2a5e7c5e50cc6015c36a93e10a3e3afc30d864d124e03e45e79360ab531c7cad3827106f62c8c3fb89270c9e3becaae917d06be065400855a796664c32ad2c38d0fd9568e24884c292870b844a153e7895a1f2a7fccb9d2b25015e33186d500ae2b6c5408ff927ce50044be8bcb2b46173c97f87851ebe25ec54a55a392fa2f2c5768ae30fd61d3464589dd142e292c222897f130e30a461a8bfb1cea427476c91a32b43016440c89072b3b2c3427b817b0c5138b61ef8e2d046d4f9e5408ae315b62cdc3d6897d179656747af8a9527ce4f4a803c8191186401c58653e786f20e1471f8c19027a05149f3959f8536)) (q (ReplayFast.packedGroup 6 0x25fc61a8c730bca0994aea84910972172c3cc875927d1575603595d528af04f42e54ef58a4e3bd4a2b55d5892e1be4acec5011cb1565e2f29079092228d438087030eb21d6c9f487a70b954fa60a281431b1223f4ae45079a0f201aa9d7c64f22fa0042301c7a70b6a529220ec2ad0fee07640f18dc512c109961ba82e904c90eb601e8bda84cb09c40f782ac80af0eb43c280570e6e1cd4599914d0fc5015e02b866315ba2b9436a8af104ca5734acb860284cb015c20e8a9715e2198c1d6870715ba2b9436a87231e521c8478b814f1506296c2f28a9715e218bc5278a1b13c2111455c94ff0be217d42fb82250436147c7d58264883b015c578866315ba1b54aea8057075a198c36a87231e52296c33186d515ca2b745418af1083a053c383862f149e286c4f0844515721f2c112821b132a263c4cc88191c462f2c73a89032b72322cace466fa45a19ba20ec13d029e1c1c3178a4f143627842f29467157217d42fb87cb044a086c4ca88191c4656e458643ad80ae2a0c57286630daa08dc1d693af15d61d049f48a972bb21fac4d4882d083a14642e787e50a960d8c2c78a6d2bb70c646cf441d95d62b943a087eb1346388caab894115064bdc0fd81fd152e2b742228ab91ada2ae43a087eb134e39d44d1890d134a293c50d89e110f63f6469a8821107a3fac42b8fb705de206c1f3841d0a6636e406355d9abb2173c86d94feabb32a5c5418add15722b9457587410c5e293c50d89e11d0e268c4d289a91282388c43d882d1ada555c34493b709aa07e4a7f85f71a922c34536881906320d9c6cf53e9875a4fa4aebc5cf12f54fa602b8ae5275e2bac3a083ad1506198c36a93e925ee1fac0fe89a3134e25047118e752aae2ae456e8d6d088a293c50d89e112f62ccc14295699fb2524e31188190992240cae553e98cc6015c9d783ad0daa1794331837912f653fc2e98b330baa147c75f95671c2a03cc06f935f08d14ebe02b86630daa0eb49d7823727d2524c54b8f5f134e453441887e11cea2ccc3bd900b28da0c9417e82fb019a0a6cab454938cc61b5402b83ad046e4fa4a49837d033a0e5ca9784970eb24acca3f82711665524e02b83ad0cc61b5411b93e906fa524c1cb83990f4e5574a9753af8bca53fc28f823711ba4fa48a688310fc22ccc3bd900b12e64ebc07c84610afd0eb602b866315ba1b5457883ad2bab5734aea8602ab2f2baca7f8d4117f6565aaead5cd15d62b946b0959727a957365728aeb296f1d0472346039572198c54186d50cc62b745788aeb0e122b943a08f57152e2b943318add15d62bc410d85e50c5e293c4f085a1066e180c563851f1ac2559c433894b1342038407982252aae4edc8ff8a6d225e06c418c8c7b818a042a301cae515ba2bac3a08af1043618bc5278a1b13c2180c302850518f60e345868897296e098c87281c712ea252aa5bc7090dce2da44ac83711282573263dcae515d61d0456e862f149e286c63d91ff07de268c4d08e23113e255c34493b721ca52dc58655bd82864514a33537d9efe25cc326937ca9270e641cb952f092e1d64a498700a75f559c07d93af2b7954ce28f814528e230241b0860d04ee003a7bfc64f1efd40661c69584875b015c5788663046e2a0c36a90192b1229b41d68a972a6650c26dcc0591032241c6dc55d38e9610843424db9961a13dc6dc55d19f823d7aa99c5190bca53fc2c088dd0a9e035430d9532875b55e4aca8385075a1fbc4d38e75281f5624a3643adaaf256541d687590eb60e64a97501980ae198c56e8ae520321b521b6c4f70c45099631782650e9a354cadc4265961a36645ce88970dae20640a790ef06da178c4ca898f0b8a388c45c81272b2609941a5501995722bc4541940f2032481e87c8a96a0332a0c578821b0c5e111411295d12b2a01a424884ff20321cfc3ac875b0fd654bc4d08143240d40664089018aba3293c50d89e1070a1fbc4d189a1134e388c5fd8e752b72482c02c8819120e572c26295cf87320e5ca9755cb961a13dcae2c1a90c4d503e57882370bca503c24894ff0a3e23742e581272af62a5c1c58369181a32d44c7873f11721c0412b834aaaf728d40a28972a81f1794578821b157208dc3178a4f14362784a7f85f50bee147c46e82252af61a6c54b8c0d133620b4878904114d91a6eaca940f0d3555ee10d89a31342388c5fd95b92b75503e5278a1b13c21cfc3a68b0d1032053c03585e320162d1c4b942258e26344493c421ba13a2c2439440578cc61b5402b8225281e198c36a8057044a55e410d85cf10614c3e958930e91bb193424c957a8437198c10d8057044a08dc36a95890f5a2624416897d179629f4533831f15be55e484d8a912b2a0e1446e87ee8437198c36a8057044a55e410d85cf0e3e20c210dc6630daa015c112821b281f1c8c7948a5ba5621464ab880dd281d086e02b8225046e086c33186d52af2296a7f3d57100d5296e7f38dff2b12296a7f3d5890f5a25f45e587ef070a56547f38dff14b956569168bce8437198c36a8057044a55e428c85e504364f7c2c095950e464ac4a3385df0a99565633186d500ae0894abc821b15ce29fc18d95952b63423454955958cc61b5402b82252af2086c57387ad12fe2fec394897d179627645098a4711ba0e348d195baaaf31c8424884ff07fe1734261421b80ae) (q (ReplayFast.packedGroup 6 0x27f63688a89109f33547af433b8cc6015c368833b15562aec3d689871cea25f45e58adf109e2b9c3178dc50526294c50f86d7048243443f5874d1fa21c644af8845125705ec312433b80ae099412086630da227f419d8aa5156a0fb43d6897d17961fac3f7873f070a3dfcaca80672782193449595332aa527f63d6897d17961fac3f7873f070a3dfcaca8067278219344939533192e2b0219dc2410c5e0cec86887ad12fe26144be8987185230d45fd95ad179639d43f78b4f0fd60b047ce8c732b563b6439491ee918b1c54462433b80ae090436887ad153a28cc4ff862f12fe26144be8987186a2d3c5e58e751962322c9c842418cc6015c368824115ba2aa419d8aeb13fa2ae4572874115e21c2466e8f57152d337628c8ae50e822bc455485e51ac2252c4d08e450fda2b1c1c2947119ba4ac4a3394ef1af2170c8cb814312e6420c2ef804b09124fc24fecae515d62b7494f8af086770cec28c85e500ae1b4433189fd256224542e194c909223f9a4fec24100ae179419d92f9152e2bc43318add15ca18bc3688aa9149e286c4f082850e460ba40f7823729fe17d42fb9083009629b469189951332250473a8d7b27a206b44fe862b0e7e13c472c53d19a6a3eac422874d2915348e8d190ef0bee17d45278a1b13c24f4469a89a3108a388c3a68d2324b94be6132930e8677090419d8a9715722bc402b86d11552198c56e8ae5149e286c4f082190b420fb431782250d2e1c54aba93d1132a263c4a0890d1c4622e497c557587da18bc4d189a11282243471188af25f32dfc297916f0a1206f40df925d0fd2136497c818320b50cee1208ab915e2015c3688aa90cc62b74572833b0e0e1a5a19dc0570da20904554866315ba2ae41f68af115ca18bc11286970e2a0cec4d189a1128224345fd8b7f0a6e1f3c0ec946484cb1c8c13253d18bea17dc87791871a6a55d43f6469b84e21fdc0f189728677179412494ff0bea17dc28f869b092255ec2e542418cc6015c36882190b42090459b833b1486283c56c93cb15464f4456d433b8482198c59b80570da208642d0833b143e294c5738aed1556511c9e8c7ad208725fc4c2897d12ae2d3c5e58689149a47fc15e84d5147a10540c48d99117e22246a381c304010cee19d82410cc6015c82187aca18b0dd49e65043966e25fc61a8e2d0da2410c4bf8bfb186a431471a8d7303b2344a862c97f17f62a54862836b8e2a0dac3e650c592fa2f2c4c28b4f12fe2fec5258a1713ba2b8c54a95ad196217d42fb90ef1075348e0fc8d22a08725fc28c85e51ac233749589467168e170ca77813d028625ac035848900220b9c10181e5232e036c0258d2299bb0dd42abc1ef19010cee1208663166e015c36885a10aae27545218a0f15b24f2c5518adb15be1eb44bf898512fa2fec4ab8b4f17961a2452691ff057a135420a8a3d112e22fc3e587cf0e221c3c19d84812b35213e66e90c48aaf09043318b3700ae1b443d6898512fa155c5a78bcb13ca287c5298ae715da2aac55d8689149a47fc6e283ed2085155e4bf855717f62f4c6a0884f1496285cae48ae28aaf155c55b5043857a06f48218a3ca11707bc9e84f0381061272120c66304821c1c7818e7b15bd3c0e1208f290e461c1c2f2866300ae1b4478185192562519c2e1816121c6465a781c7ad12fe30d45fd87cb2189090678182410cc65672781cf03046e09042f280570da20864af2908b15762aac573862f1b8a1eb44bf8c35218a0a4c4c28b4f115e0fb454c8a53143e27942d085f50bee3a8482dc7a30a1645bc0de81bf24ba1fa43a6834f068e20fc0aa905aabcb146495894670b8612442ef9196a1171eb4120908b2bc95786327955d2bc20042121c16f2882090c17e5359803219349ac55e5938227ec51795c9152557863ad86f49e0709043318f032b3b2b7ca14c7ad12fe2feca404f0380ca08dc12085e500ae1b44ace85192bc22b9c9f1862f0f5a26144be8b4f17963764781897701f215fca1482389e07193c137900b0e7e1fb41c28f02abc703548e94dd98c9a12641ee8dd91edd578602b87ad12fe2fec0f78dfb1901567603282410bca015c3688e892b3a4f8c28f85c50b8639c4ab9559d8f5a25fc5fd8e89122a015c17480690da2578429385c50b86050424b921f2b3957866fd959703c7078c13782acabbf193424c899eabbb303454955d9981a2a2aaeacc0d1511565e60689208483179433180570da209043838723261e1eb44bf8c3517f6349c986cadf218b2b9c55590c515750906331824100ae1eb44bf897d17f62f2c98653e9892228d2986cadf0bca092413293e10f9e147c1b1930d27d209e413b8927028a172c6048ef52adb12440b7806a8483179402b824104ca4c3a120c0570da21eb44bf8c3517a62fec1208aa5156a2b9c1f687cf0a5e14dc1b180bd1fde3eb60ec83009deb51c47d6800e8483015c2f28265049209045a3930d0f4e147c3bf82792ad91dfe83c84910e05092632684992aba45f4aaa424180ae1eb44c28b4f0c5e56ac4bf8c3518e617941328ef50efe090412495972baa019c24893c10f4e0bec1aa85caabab01ac916816f06054fa683c835909220e1475387009deb015c36887ad130a2d3c31795ab12fe30d463982652b2e09e49f485271dea25e29f4c27704f2204402b86d10f5a26145a7862f2b56) (ReplayFast.packedGroup 6 0x3fe63d6897f186a348e6928cdd8e0e25ea639d521154d1a6e120866300ae1b440f1837d166e1a6c491c51925a22d7234dc6d10432168434d87ac88ab410c51b83ed222d0df659b82190b42174c59985cf050a1eb44be8bcb14320df49e5937c86fb261c73a897d179626145a7897f0f9208642d0837d2b560cec7ce8efd0fde322c5538ab7152a115484f437d97a62a9455a83ed1b8a14dc0ec80bd23a50cee4be8bcb130a2d3cad5833b124626145a795ab11e225fc1f68dc5222e3a841be95ab186a31cc4578a950bea17dc82d4a198f5a25f45e58985169e25fc4ab8b37066e28645218ad927962a8c56d87ed281a1a1477e85f5057a105451e8897117e0ae46a34a1992fa2f2c4bf8bd319ba1a6c77e8aa714322ada66ecbd3154a2ad450cc3ed1b8a14dc0ec80bd1f711a6e4c28b4f12fa2f2cad5833b0d36248e55b8a3706f91a6e4bf8bd307da371429b841d83b20f1e05e91c086fb1d04821433b94662a9c54e91ff149a1a242f885f50bee0af441188e908460f1c1f38ea083c7090402b86d10cc60cec0f18add15520df434d8a97083a1df638f8237224620c220ec5cf083a2ae234dc71f046e248c891871f12464b821bec0570da2078c554866315ba2b9419d82410e3e481c55c837d152e10749c889a3194a373c563851f143110761f68a4f13c21b5c3e48b33050a3d7c4d189a1134e243441c8e750a6e3f4431281571fc90df638f82490d362cccad38b470f4e10744b941e38676090402b866303c60df466e871f046e248cae3806700d21244ad19249146a1df4493864d2781248e59985b31fcd0df63688ff912460df48c349238da23fe438f82370c5e248c28c87e5232e05b43d6898512fa2d3c5e58dd90fde0e14a5949238da247bc3d6897d1796248c69151ef9ff20df63d6897d17961c7c11b87ef070a0df4891c49109861e343ef4ff9966616c42d987ad12fe26144be8987186a2d3c5e58e751fce1fac3f7873f133e532c3168c732b564fc27f3c37b0c0709c41af41e38676090402b86d10cc6481c0f18ad915462acc3d6897d179632846e78ac10a3e56a47af8a9083c7481c368860303c61eb44be8bcb1fce1c7c7fc87a7261610763ef82790ef61bfa0f1c6d1240e1eb44be8bcb0c061c7c3f5873f03c61e9c20e86fc83c71eb44be8ca117961fac39f87ef070a078c89189238f5a25f45e587ef0fd61d3464589871cea18bc4c28b4f2b5625fc61a8c731ebe2a246928dc5052647ba0f1c62f122a078c5a38f7f0a06147c00d8d1d12c1180e3d6897d1796180c5528ab507da3a843f785031245180e3d689871cea25f45e58985169e25fc61a862f18e656ac30193f196660a143f587ef19161d34a8c91ef9f3a3f447ec91ee8d370ba438f824906f61a6a19dc2410676015a9bed4cd0fd9481e38f82370a32173c68185c30fca24543ef919709221dec2ef940706f6510a19dc71f240e0cec3d387df083a3b2297cc5f1153d115642988d708a9481e38f8b3306761e9c2da8ec92a9a1c0a301cb330e3e180c0f144558c5e1eb44c2897f186a261c73a88f117a60fb46928ea10a6e1c64285805509ea2e3c22a8107018d0cee2f2871f067628662e1841d892220c219dc5d3166645342ab41e38e3e0924ad3837b05d209c40f1841d0fee25e2120c66304820cec50c8add2b9a2bc28a5d4b7154d286619d824100ae1b4433194590cc6452c59b92f9148e284c4ec8aa515c61eb44bf897d185230d45fd8bcb1db235ec9038a18a5f3198c8a58b3719aa1fac3f78c8b0e821d345258a1713ba2a9c3d6897f18522fec33792078e2a357414887cca297511c5ee43ad88364ac414283ad134626844d38ca51c462fec73a90f70ac21f3c312874d02f225721d6c41b0c5e43443f587ef07261d348a5883f122e24c44308fd10c4a41b40d68faa86770cec1d68241298941c672f92070eb21d6ca159070a40f14648cb8e5f01ba537c7948dd90922125c9e489730c9e56028a5cc3517f635ec72c4e579efe14649be89730e463ca424c92b1229527f61c2831286770904331833b0f5a25f45e587ef075a533219dccd5075a09044fe833b00ae1eb44c38e75130a2d3c4bf8bfb186a1fbc1c294cb0c5e31ccad58e2d1cae14648cb8d592965395e3f794c71f3a395a337d0ed071e21121d6c33b0a32090402b86d10cc6099497c866f25621c8424892072aee28d4924854b1ab215b41d653d1812a023c51d841b08a5481e11b90e322963ca2337c2650cdd27f6120805713fa015c19d82410a321b4413292b10cde1c842488237146a4924abb89610c9a3afa337d2b12b2a41e403583572ae219bc11b433b8482198c02b833b15ca481c56e53919ebe2a5a903caf11572481c57886d115524e4448b89a10fd61fbc39f83852b2a1c849be8dcf2a662b1a9c8c6d1155218bc86883ed186a2f4c5fd8b7f24f219640ec82932722269c73a87cf0c4a14dc1b180bd060606c41978a6ca723293c50d89e10fd61fbc3a69584918b35ec3cf83e88677090419d88c50f5a25f45e594c70fdd231619d82410cc6337446291878f5a25f45e58fe7a9961fba66ec84f1521231619d82410c5e337486887ad12fe26144be8987186a2fecad68b4f179639d46398cb12b561fbc7ce88c5151639661b59186918b1fbc61a862f118a3492691cf5f1515337619d824100ae))))) (q (q (q (ReplayFast.packedGroup 6 0x111402b8a8715ea09242f28ae115d218bc57989230f5a24cc4bf8985186a2d3c716909d210e37fcac48a70a10f179431789e914ae2af493c8fd90c46206448184f7099a56da82dc58f2471414e69a90439fd64e9c5924d678822319a441c72127d11dfe0fb81cf039a1dfa124c2491106359c7fc914d07021cd411b90430a32340c8cb8e7128860bd4843830ea087220c124914d00ae198c5708ae91ace3fe439a82370fbe1e34261838109421df45778a9b15e62af47c18aad13da0fb4a94851f2a8617127c1c7ad130a2b8431786d1150e21ec7c14ff98ba645326b3c24906f2220e12488831dca258e02b8a9b0cc62b84574862f15e6173c5998abd050a1eb44bf8c3512c635b46b38f838f5a262441689871cea26145a78a2313d2295c22286d1150e0c6c9db8e0b1f5a06bc1b3862b1f060eda7d6cd351032211448181a92b85258e579828515361f2457489631acf155c36a4963957a1eb44c4882d130e39d44bf8bd315c218bc51189e914ae11143688a870636258c1f783c127d614dc53881d91acd258e4b18fd9035e0d9c31583b709960e1c7c1c3891635258e61a884112c61c6441c865b07ce07644e1809f2ad5220e124805711064b4c61bc05715de173c2e98b330baa015c55e866315c22bcc3d6897f186a35b44c4882d130e39d44c28b4f17a60a1419b87c915d230dc7c1835b06be0e1414d922f062e0edc0d8832514e13e0e02b8ae90cc62b8419b8abd050a2bcc3d6897f17a626145a789871cea30d46b68c370c5e049c0a28f8321161b527c1c7ad131220b44c38e75130a2d3c1428337144627a452b84450da22a1c18d93b71c163e0c0d7884b076e02f41c284689f0734d440c9007108a240c0c495ca9c171d0c34284d52ad131ce13681e9262530de3178a2313d2295c4618fd92302056c0d785310a6e18ac1f684cb09ee2ab448086d111c63facac98a8691071c7c61b8b3311061dec3f0424980ae248c4ca8c730491348e0fc93ba99bb1f3c57a4c739bf62bd2124c24900ae2bd449189952a35310600082ed037e53da124c66300ae2b84574862f124626541248c370cc6015c3014c37968e24544b882791df60d7c0ca813d1e525782124caf515c22bcc3018c0d04922a6a491c05719a62bca301caf515e63d7473d424984921c1c794816f1f5a3572124c2490c0657844918971092e512461b46038286310430194669883050c1ad835f033209e44b88527017628662e5816f28c5248eaf0936512e209dc3fb488384e2092480587f712e1220616287988d370b3c1ad437d817a37021bdc5cf1a020cee7cd87df163a259c0b193b1232d0906794875b1f05078e00a80de80af198c02b86d10482078c59b833b15ca2aa4575874106f6173c34d85e51dfa4bdc4d18e2318aa2b1c306837d110208dc9d887851c7644fc680488183f214642a5856d17b51a6e120837b0b9e14640f1833b00ae1b443318d030b862d7487189ed0f0a465c0b095d72a8654121bdc1e306762bac57280570da22aa43318add1436278459b824104322ae41f6837b0d36179477e92f7134626844a08e2316fe3d3caab81bd0e0e1c3420a897b11062a5a34dc66300ae1b440f1833b15522b7455c83ed15d62b9450d89e1166e086434d8a971102268c4d089411c462dfc7a795570d1206f43868415110707848b7888320a622ea440d205152d1a6e33180570da209040f1833b06f62aa456e8ab907da2bac572869b1dfa268c4a08cdd1e9d1a6e1bd94ff0a3e171409e85b9963a25ea1bdcab915d62aa456e8ae51436278410c8b33050a16e41c2869b07162a5c1bd85b30c1218345ad952e8d374f547068ac68b730fb48ff93ed13462434711852f0d1206f48b7437b8ba64b7c59983850a3e4aa48a283590b3e16e4aad85768677198c0f1824100ae0cec2f2945906f61794a5a437b8da20dec1bec5cf25a50dee59b821906f61eb42f2897d179656842f2897d17960df44bf8c351dfa348c55b437d954a3bf4553437b8b42174c599828514310cee0f1824100ae1b44331837d06760dec56d8ad90f5a25f45e58455a99a47fa1bdc3370f5a2b6c55193cb15b2290c59b85a112fe26144be8957169e2f2c3448a4d27ee3bf48ff82bd09aa105451e851f112e22fc2e18d4708f20ae414486e48677198c02b86d10482078c1be837b0676115428c8d03299e170c8cb87ad13da05844be8e71179652642bf93de88ab2a4c5718aa5166e2ad43d6897f12fa30d44578bcb1a4a1154a9681271c15115638388810fca1fb41b18c408677078c1bd866300ae1b44120837d166e08642d0869b06761d0422a85191a06533c5ae91970f5a1e140b09443130a25f44c487e51ce2421c5a78bcb105a0d8cad586891dfa07e482183130122024c18b83bc88ab16843d68741130a25f44788b4f179656ac22a8efc86771a6c0f1837b0cc6015c368824106fa0cec28c8d03299e170c8cb87ad13da0584a21897d1ce22f2c5f494d086772cdc10c8ab71b8a1eb44bf897d186a2f2c69282932932168419d469b80ae1b440f18aa706f65464aa4437b8cc6015c368824103c60df459b837b154a248c7fc8ab486f7090433180570da2078c1be8b470d3631cc82d85191a06170c5ae81430f0a1dec3c787e506f64b7c1aa83530f5a53bc244897d17963bf44b592cf0021416ea908b37156e) (ReplayFast.packedGroup 6 0x3e0c84f88010ffe486c2f286112a2e03845e081b702e616fc09d87050c9a47aa5e0c32f17820482709c0d11c2614948f54e1381a2537c24c91ea8487090c7944bc1848a0c0a4dbc6d10eae04f4aca9079236209e41cf8f830ffe563c2f294a7001e24869a7890512f2373c4b0440d80ae1df43ab827b0f0a1c843918f290f0e1b544db8bc1081a2004ac79412881b3e0c3d68e13009216647fc840d124211bc2938b130885384e7098ff98c9a12643828f27a43620025e0c757222e3c9c5e087050b621ffa7c1c60b0ffd384e06b897f17f647ac293813b1c253c9e3be875702de05c418183170f5e25fc5fd83250ffe07842f28dfe936f3fe4794477f8a4a26da13dc77f00ae1df43ab8f831e4e01949ac908b0dfe424436887ad12fe25f45fd8ca121ce09ec00a81e506463a0213dd1eb01a209ea873c06526b21df406b92a704f7019413d94c123d650fc2e280bb0bca182c070909f201215848808ab4a13f4bc4564509180ae1d5c84586ff2aba3e0c793806526b208dc848909f2bc21844a0991daa13f012436a80652436427a848cf2700ca015c3ab908b0dfe2f04848508b9f063c9c03293590efe08dc02b877d0eae1e9c3278b1321ce1b443d6897f17f647ac09d85c50b92184437d800f05ce422c3fd933ea1cf015c36a91ef0f5a0124873897ea3df01940fb909181ae3232793cf830efe08dc02b8f2700d61244ad1878d24813c9e02b877d1e4e1eb44bf8bfb1f061dfc3ab900b23de1e9c3269205162647ac84891db0c224cfc00750918f5a42444bf51ef8eae402c3be91eea40b1b5402480570eae402c3be87ad12fe3e0c3bf82370f4e193458990e7a13e42468488bfb23d60e84007509f80ae476c4008ef71ec21e3484f50918c2251d2793cf830efe015c3be8f270f5a25fc5fd90912a5601ac1c187a70922537ca2250918efa1d5c80581ef2122557437f86fd28f60a748735091865e193417f80cd23d53c9e02b8757046e1dfc36a8f2700d6402c7c1877d0f5a25fc5fd909123df557437f86fd28f60a7414d90e78932439c8f5d59712ed439e29390e7001e18442e2509180ae1df43268921019a0c944f7492192ee24644904f8380ae3e0c7fcc377027a317a7c1c77f00ae274c13883752275274e11b875700d61244ad1947f0f1a20023bfc0570efe1df6405877c8eff015c7fc8abb0efe1b543d6897f17f6303454582431f06167c4e95085873e508c8424f839d121d5ca958f830c9e193475688012b1e25e41cf800ea10b004c00789789f073a243ab952b0bc61e9c327864d092225e43808f83019a0514a3880bb04ee478c3088e6a9ff3015c3bf86d50f5a25fc5e98ff90b3e42141219090a303575455550919d121d5ca9585e30c9e12449188701267e09ea842c9d3048705c412149d39d121d5ca9585e30f4e193c248870104ee274c1cf92c31f06172cac785e51bfe47724e9d52b0c9a193c8f191db0c22003c4e94ff99d120cbc7fc9359210a05bc0b8816b06060794122812502361654076c0ed007542167449359065e1d5ca9585e30706193c24882fb288a1c0484889ca9ff33fe40b7817128893fe61978e890eae54ac2f1864f0c9a12443808ff91a760bec05e80cd06a2370477b801a9ff308cc6df477f9d12015c3ab86d11ff21dfc84291172aba1bfc37e85b123b6504c90d50859d12015c2f19181092249023bfc6d11d12015c3bf9085230205940b88c5ea3031e3436880491d1208dc02b87572a56178c3d3864f0c9a12443808f8323b63bdc7b0909f8b3211ba7fcc6d100ae3fe484f816f02e2448e19282fca22f193c0fb9440a13f3a249ac87572a56178c1c1864f092207dc380830104f6424606680809ff3015c36887ad12fe3a243bf8ff9210b510474487570bc613fc756941c9ff32fec3688e890efe015c3ab94412a56178c3d3864f09221c0413b8f8323c6476cac6861106c61f3c6c44fe79f3a2f1484e8ba325153e0e3fd92c30b953cd6a6f91969b2b36548ff4c37828a020a4b1c2a70546092a491c13d1e6a41e2442c51f1fba35247e586090c1a02623bed20d1f35198e0f7806a8c07267c987433ba51e4ac2124c64f03ad080e0b3816905f9078652e8c0d14dd015e30181e10b9e3b9419d8785046e465c3c785190efa1b44124805712460be472f88312aee036c17a94df0c121834025824b091a4d94101803c8677173c19d41e18cc6015c5708ae90c5e1df43688aad15e62af412486030f5a25fc61a8d250bca261c73a8fd11b8a0a4c4f48a571fb220f44428d3510e222bc10c85a11246078454d896323d631023bec0570cc62bcc12486030daa2a1c2f28ae115d218bc18d87af12fe261c61a8e751c5a1df428c85cf0a96163c842477d8cc6015c5708ae915e62a1c18d86030daa1ebc4bf8c35157a248c54d89630efa2bbc6b68f8292c7180c7fc89629247180c124837925a62ccc2d98fe7186d180e02b8af515e61eb44bf8bfb2a36015c3318ae10492248c57987ad12fe2ba43178c351c5a180a845c79921221c02301cae10bca1b445568af30f5a25fc4c38e7515ea18bc61a8d7b2116146484f957725620994301509f95c217945568af30f5a25fc4c38e7515ea18bc61a8d7b2116420c9b4508b97f62f4c5798af513d2295c55e8fd907da37fc394883d27ea14dc42a90878a16031a491c6630daa)) (q (ReplayFast.packedGroup 6 0x1b547a083a3074254ba69dcaeb0b5e4ac48058973046e146436881ef01aa34ec922c59d0a9d090e5e095a3048541c64a588cf046e015c3ab851900e62a5c5728add0c5e3bdc1c281172bc226dc83890831bb24ac45368973211e035418b82ff03de27ba906ca9721122bc2523c785046e146436895768487496468140c3948e4f44519407380ae030c03982430c1e439e3088e8587363a1494e50078022004c4934fe7a5aa2ccc39b955098f7182c9068c7a8487015c4918072818701cc19b8243166e015c40590e70bca182c90287ad12fe26144be8987131230d45fd8b4f194239d44168f9d018611143688fe7248a279450f8ae715be2aec56495b5150a3f64282900906364edc5d192a71032534c80352a78e1a262a922cd4113aa283c56c8a7d156652b456093b70a0a482c31187cf0f962e8c25482951f593f9e3d689871cea25f46508985169e25fc61a8b3715b62b8c5768ab715022b1493c850506363f9a061c7ad12fa32844bf8bfb2872030c920d2071545481602b87fb0c1618443078785046e1e3428c87a9295e0f6c00994ed2aee130c3c3922d04d20d62873c0570ef64c740394f43a32e27bc17f81e92561030e6a08abb15560fb47a1407380ae01cc06190e72409486e1d08b48a41b147c7c195672b1e476c3b29490a40f2b645598dcf1581481659392e51dc947965498a8d1512501468e50e798ca2cca716c3a31b4b52f40098da498f7147c3058f832b1e476c3b28117004d06f6ac792048187090c0398b3700ae31ec3d6897f130a25f45e98bfb169e32842dd89e5143e294c5738adf15322bb455d8e2d213e06f428286d1113a2e8c54282ed276e21ec18d958f018605d473f8d889c5b147c3058f8323b6563c3b281171b1131ee0398243166e015c28c8c7b21ce2b7c3d6897f186a38b48f2958f2b121ea470a92050c2228949a98d88a40b1ffc8ed91ef8eca0e8c6c451e584862cdc8738adf00ae01cc63d8ac90f5a25fc61a8e2d130a2d3c57385190daa2aac62a873f2aee4ac42e682e90ffe179430795130a020cbc06d928f0f31439e12190e18f5a382e4bf8bfb0b7531ee28c860b1f06563c8ed8765022e526c2c08026822f182c0cc819521c2172a039c243166e015c40580730bca182c08b87ad12fe26144be898717f6328473a85bb213e3e744f28a1f15ce2b7c54c8aed15761414ada8fd9037a22742ad86d105da0bbc20f8a85103621ec41e411780ae01cc3fd86110c1e1794121880b0f0a08dc3d6897f17f6045c6c48c7b2b12544a63dd33f0da9045e12185ba80e7090c02b880b166e01cc3d6897f130a25f44c38989186a2f4c5fd8b4f194239d441685bb13ca287c5298ae715be2a645768abb1ada045c84f8505113a2e8c17691db070a06f422286d1150a0c6c9db887b2306030c40c85f30352240c92241bd9576141456f90591555045e12180571016045c039c07300ae1e1411b89b71a06397c873814680e7090c02b880b166e01cc3d6897f130a25f44c38c3517a62fec5a78ca11cea16ec4f28a1f14a62b9c56f8a9915da2aec6b681bd15923d0c28283ed07ce22745d18aab05da0bbc3689043102e2a14480831b276e21ecae585f3018506f61218057101601cc08bc7ad12fe2fec2dd8aed186a2b7c55d8d6d15ce294c50f89e5130e39d46188985169e22bc5e98b370a3e476c1c28117088a1b44ab38a8501c203cc18d9403276e29bc70581b118f63eb208bcabb15322b7c5738a1f13ca1b548c0930d04320fb45bf870d0a6e14bc0ec80bd0f4645bc0de82610d160d1c20883630afe15dc08b830280e7090c02b880b0f5a25fc5fd85bb15322b7c5738985169e4ac41428785046e2cdc3f385a123b60e1403991ef074647928f7c97f17f616ec5648aed15322b7c5298a1f13ca261c73a8985169e11143689589150a29bca899477276e17bc1b383c11f5947965648ae717f61b548c081ef08361a2c0fc917797b6474c94a9117815e03f2039ca5313ca262441689871cea30c42aa908314de37fc0d883c1063a0edc1dd862b06ce132c41088191252229c481860709ee01cc880cf7500820b8a873c19523b54386ab39572a1230e747bf8080a11714642e294430aa13fe61d08d329e83146411b8f41092e11842e580b10a9d3cd61cd8d329e4f1d5c3ff4e1395ce373c55d4bc18c9a12648f24a5b95be2dfc55d49d380ae248e1cd91da8efb004c490440d9d6e476a121c0570eae090c28c840d0f0a3ca439187210ba226dc52d89230cd2438c204870500323c9a206c243046e10343d6877d136f0194ab8477d846e146402b877d00d212442e689d31e691df603581ef04ca1d5c805897f17f61df42ab829d1646578c8f5440d84861b54abc840d0f0f296c035440d80ae1df412186d5046e1eb44bf8bfb2af21d5c805840d17821e1c40087ff2b1e438430889b697835624abc85190eae154472f93c929be179424c91768f0f1e3402b8757201608dc3be878723c6476c30889f5136f16c432694871243003c8f547878daa146402b87fb23b216bc8f580d50a9e4af41d084611e82003a206c39b2b2909ee00780131241090e02b877d0eae09ec3c28f830f5a25f4650897f17f630d439087231e521e1c383840d0da216544db824323024c343e68363178200640f2864f087e3d0440087ff0c220264a7e4bc19c26) (q (ReplayFast.packedGroup 6 0x2d54496411784f6015c121827b00ae24b413d8ae500e61e144908aeb0c6e1314044828300ae2bc454b8ab9181a26547118ca50d862aa43628a83149e278433691db022e557c5639547013e106c6e789d387c239a4345428380ae0a0c1bdc80b06f50a0e13d8057050624b643191db074654ba431c3a123b50a0e02b8763098a09ec57880730cda1b0c3628a83050614643d486c30cce4a9406a854f191a1672141ca9715521f9c2d085551dee0e147ef8a6d03620c64847804111a2234c4348e750222043c31281a70142181c0748863125909ee03980570506274c2f2860f0c22182c7d687ad12fa328413d8f411d0909ee361871d081a4ebc13d4fad80ae184430786c30cda27d47a08e8500ad3d0602b8a290cda1e143fd8f130b8128a63978a2893a7274c1414d0d8a4e51c2514c80b291d2486320955c850701cc36180570506179430786110c162484397880b164e2cbc59985d3054614043d68799130a25f45a78ca11f59248602b828300e61b0c30586110c1e1794362866d14521eb44be8ca12afa1eb44be8ca1130e39d44c28b4f12fe2fec8c0909f2a2e038468683a1270e504c4904a298c16184430785e513ea28a46c483a11e813eb639f8765269e003c4828011002643dc4b04a298c161eb44bf8bfb0a32183c2209577136e0a5c2d88c7d0cf61f3c514864506c6390cacb49f58a32182c320875713ea55da686d181062a07e404b820f287e1ea43168d0d2bba3b1c3454f4195ce2bb45428aab159218dc20d831b0f6e26144be8b4f19421a2c2b081f901c20c52141c0730d8619b402b82830e5e202c69d8b27165e2d5459985d30baa0a8c15385010cf61e643d386430eca476c6d2849d22c50a0e02b828323b5057e0c5815f29790a5e0fa92b12aed0a0e02b807305060a5a793c16307050a5e3368c7b0d861eb44c28b4f04420e8c1d082969c8b12cc2e54297ab1e1ffc9a7800f120a0044009873f12d639144b042218eae1c741104283870a01cc36186c50cda015c3c2877b05061eb44bf898512fa26245e98bfb11e22d3c650882d2302088479389e5143e294c5738a9915da2aec542863706364edc1d183a11b12131408b909f1c26106c8c185f321fe2c3440c82e104ba386c8dd8365052d3c9e793805700e61e143d6897f17f619b43e7836307463d043d3866727261712793c057074201cc361805705061eb44bf8bfb0ef61e343c286c5022e19b41d18f271e831ea433d85250a4e07b48f54f278c861914333843f0efa5104a3184ee822f015c28f8117004e1ea4a918645064a167ca274283870a01cc36186c50cda3a449588283150a2aac18d87b7130e2624618882d1e4e4a545374f27836201041db811103ea5192141c0730cda3a449588785050607d44d794a8850701cc3368e910f0a1dec1108d6905053a466819197032a510a141c78525621f3c0fa83630cf64c4c322828284431904a1086ff139619ea039c05704423f9c0394dd996661cdc90c407380e6015c1108dd91b96103457582af0c16184430785e515e22b9456e8d611d2248147424e919262245c3848ac70c5e293c4f08ab90a0a350470690090ab618947488995155202a40bc89410da22d0471a81db1505103620687851d59103613b8765073a45f420687009caf372c3b2839d1cae53b49f74dd980ae248c11046f3892e291c3798b128c07125c3014c7386ea31ca110c07300ae08846ec91db1692372a6ecc07300ae088440587869b230b3c95985b11f3534ee4058f26948f3ca4aae42438f0e476a110c073152e2bc41b48ae515ba18bc50d89e100ae090c55c87cf132a263c4cc8941121a32947118e7524f2088463d8ac71bb614146e083ed07ce22745d180a505da205c4818787148d08865788ab90c5e2a5c1b487cf132a250493c89991cea388c652890d131e286c4f0877b04423bdc5638ddb0a0a37041f683e7113a2e8c05282ed102e240c523c4f723b6179431142218ef61e145788ab90c5e2a5c1b487cf132a250493c899b105a266473a8c291c46293c50d89e1070a1fec0df8aa90da22a0c84e83a3074254bc2628a4728024edc71a8fad035e0882523d5e1092e51249188e890b8506fe31787cf132a250493c898f117224341f68b7f0d2e14bc29b87150f4614241a4834702a606fc829424380e6015c121878723b6372c443c76510011e1e1d183a12b1e54ba121c24300e62bc456e8a9706d235cc4ca8941133239d47118ca529e60f7c3848ae500ae1dec3c38ef723b617946e582af110e503c36a4887958e286c4f082190da22aa420d83e31a3a319c2888d91110d1e1e121807315e22b7454b83691ae626544a08e3503b2266c4168e2329e60f7c5728057070a1e1c52386d5150656245368319211d291e5638af11c6a0f7c28c86d11552106c633957703b207e41d191768f0f015c3fd83850f1e14645788a97022e420c536908f062e0c6454183a105fe1b44a2180d50096172c12594852601090e039805715d61d5c1218f27100201cc02b83a11b95090e02b807315d61d5c28c8ae515ba18bc3c28237241a252c12186110c161fec6e595e1148e1b54abc89b70f0e3764a4380810b62397a523cac70f1e1b44554841b18ce07e416c826b2562291a121c05723b601cc5788aeb0f0a015c9069071046e1e343ab8243256216bc80589731a76) (ReplayFast.packedGroup 6 0xbf40b780df002e4d8407c8a05087a2e2416993fc88834d6422092d11909110696887bd0882165c744929105fa0bec0b780df0bc6005400b80af097a12e40fb8b89181e08c41698471074a021c22144418b264c2c2c9930d26261e8c2c98e8925220bf417d80bd022a05bc06685311712178c484890d039612f46508995007a4bc42dd8525088136de84e90971b6d4c369868a8aa6274c349a9930d26fa2b7ca669312a6fb4c349be8ac927c63834555537d87164c4a9acd2d11c21434e5498ae715d2532c53490d32bb94d4e570902b155a18bc1f692d2a62742746db862f07da4b4c1b48505139a28ec50381bea61b2aec55e930d155d452e5498ae722962ba2986c5f121f14c2e54d9089a1122a42980c4c109721e72978d3e319fd4b9607c9234a5c34124802914ca5a7441c29752d180e64af40de52cf956e40ec56252c392822df295ec80f18ca2ccc979529d8afe4d8401d525983ea0bfa903c07f010602046d244418efe27d4220520580762e228b1d4ab13dd43fe1f68aaca00f0e8c68f8e6b1711359660780e121fd330e007900688ab07646b241bd88aa2b9c0de80730d9e1b046618073195a2ba4549914ba7be43e222ac1bd00e61b3c360914b00e606f4656845515ea1b0454d86cd155a1b3c8b189951819458e55e8ae107da24349ec85370a3e455605e953088ab115403986c10d9a2aac0de86cf298e0eb4281851f19522b2222ac1bd00e61b3c3608455229714641d64c7587da0bf417d80bd03b231d287bc1cb007936de9f090f888ab01cc36684551b6e422436081bd0d9e42741d68503212d427697c90f8a12f0da41c58ca9139a28ec50381bf155d32a620d8ca8a1132a345459163151136de03986c1037a1b3c661c51f075924e628f90f70af10eb619383ac88ab01cc36086cf0d9a27545078aa314862a4422a93e1240e245c6528bfb1266268c76c909688ab29f454880732902266c41690f1205e299a1d6c61b2a621ea491a864d295506f603986cf0d821b340de83ad0f721e1411b8455152629fc56c8ae915c62a94573870906d2276ca79899b07da20b455a90f115f229a222ac073075a1ee40de86c1166e1b3422a8a9915ea2bb455594471d0e268c7118a4d18aa1044a048ac888ab0eb43c2823700e61ee40de86c10d9e1b3422a85190a9e02f449c8a87155a2b845778d41132a21a457c8d8f14e124e649c85bb131e2f2c64dd4d10e8243a249cd309082216ec4ca899b1c4620b45268fdf2a3d0eb60de80730d82326c1d68a9315b22ba45718ae70e1224e49ef94dc9273160c3e2831719864a3453443ad993606f403986c1166e1b341d68af515da2aaca23920527c62b2462a8db7169e03844d28c4f0fe90eb664d81bd00e61b0459b86cf0d9a45541d68aef12722a6c5438fa7064e29c419c88cf1296350c18c9259211d24e628c8b7b21124c221d6c0730d9a1b0436781bd1936455428c8b37240a452c94e8a9513ba285c5258ac50be243441d694e9158a17c420d8a811496285c4ee8a6b127245941f5893d131e427472c90ef18ba34d44d18ca51c461584adc80e510894a7603986cd0d8206f464d9155166e48148a587090e823d5c94e514ba5f2452a94eca8d1a97352c62a52859ac24a064a589a10d1247fc92cc1f9241b0e1489852058b0630f28f7cdb3129545565708adb187a160c9f093f71c4a3bf264dc0730d821b3464d8ad915c62ad45528ae70e120fb4688cd4116123d3a64dc0730d8206f459b86cf0d9a50ec8aa845515da2aac56f94c7288e47fc19389a3134225047118bfb16fe550496b81d9205e14e222ac0730d8206f4366943b22aa2cdc2dd8995131e25047118bcb193656ac22a8d11154e54648ff4d119a222a545258d0f297e06fa22ac45515b545de6c98ac89a230fb43848d111725458e2f88e0ca2ab2aec5458ab715662af43bb87091ead43fe8aa81f9061943de2bb908993da3eb2838cacb0e822b12829caa70e822ab2716d3cb15c11dde55b8741157906f6039880d1006563c3ff87650eee08dc0de85191d2217342e88e2c837b01cc40687ff0eca200c1c2958f0d821b340de83a328264e1c4829257001e0da44b08927005e23f446581bf12f12d7628c85cf16b9401639c85d30fbd3f9e5aa952e9f5b170c94085ca9e832ccc2da872d283d3c4e8028ac69cd31cec0f5867a9b63139c24e4b31836229aa514c1f323a527d604380170926051c2e5499f854e058c035492d96661f6c2ab44eb89d6139c1ee80828f0f20dc2bf466789d64a122e0c6f529e20202206c497133d0a0e8f7880284f72cc414e83828247063c0cc8122848712449e1411780ce1304a87407380ae01cc33686c304f62b94554811714522bc412185e50c16372c7d68ac7073a103455c8dcf1e2617046d889168487015c491811784f601cc3618057022e183c6e5876504861cbc4058b27165e2ccc2e982a32865090e039827b15ca015c08b8dcb0eca19b412187871001090e57886c30c162b1c2f28a971552090c55c8dcf2112245a121c7fb0f1e1b0c554860b158e106c6e587650bca2a5c2d0851913ea2bac31b824303f21a2c4a5895112a62d3c71188af114239d468e90dd1fa21e8c2888369149e286c4f0942d1db21c4469a8871164a098462081c884870b643d486450cce4a9414080d508cd045e13d8057022e)))) (q (q (ReplayFast.packedGroup 6 0x4b444868e231e2639d46ed8dc105de0bb41ef80bd22962b7484490bd175142261ef8a4f13c22b1c55c832321122a0c554841b2a0142f632090bca1130c941918a6d0b3201240d8847709e218aa5d4d09d1e4e4964a0d83832522058c84494491751452e60689991cea2654486898f1f220fb41f3904310a2240427b862b036206bc06349ad935a06fc95e947122953556264928a935b3554316862f0c6e46145488a950d820c9c3d489ad27254616a3a8d549f2b18ec31c862f0f3e0da43e78995133224346528e751bb630446e08dcf21fa402431180a1230a3e52a3ac62f0c5a06fc2f294751e9a3b3495e947f0d820c9c8988f272532085aa3fcadf21f22b82a07c61128c935566aa8a9315862ad40df85e5257a36bc5734d55837e35541938a8d1516501495e8a99281e3d3454d8ecd181e038481d930da812245a6aacd55261951ee5d683aca8132f4c5fd88bb1bf642726d7c505181a26544cc890d194a227c73a8c111bb6370487e90cd05de0bb47ec8625164a06c46b2c851018d35560df9475257a3d3476685e5181e03840cd8e6b09be13b46b28ac915ea531c6aa805e9acb303c0709131064e50242828daf0aba245c5fd9181083635926d7c50501c21b343e385930aba396c48b81cb17f6085c4ed822d1b5d51d60df94718c22183ca32d44f28c739ac04b8b88a61b518c95e930ca8c706fc308860f289e50e24d6c9ad1b6d516699f83ac9b2336445a4479b9742373a25dc79b09761e52a28cc6f0f9550e600780132871513e1d08887901a221a4b0c00f002600444b05439802225e2a1ac6410e3a5082a19c80f1b8550ae4068dc2a83b0a8c3cc4cc5901e1b0466287c0a82b1b342c98e3ca81f183c308880d1cfe495aa04d0f91595500e287841f129d4fd601b93f4a07b141c81e528b80424a2a6f3c5191bcd4b1600a92c49b6f147c6db52e5802a4b92a00c60d28a14dd61d09374a6f706749bd52878d864a1a9cec32f27394ff628385aa9f071d9c7c186470016316c3ff8615013a0b3c3829421096a02648af86aaa7eb3e74ab4503d804240f26dccf9d1b7137960488de4a5173e74945495d9f3a25724ddc6611375379e6f3854a852f146414b4ef5828a3bd290ac09324294b16962814c994f1084653516f804645ba9bac77326e94d2e735934aa6f702149bd52a380d24a8a623c613188d1bce30786f2a00f0b5c803446980d211a29f8c5492a6d4fbe0ce9474a7db1494a7a53b78c6e4eda9cec51727394a0e3059282a56f1adc95b5025842a4092442c325110909060328240a1231dbc84848dd8a4a23729f5c7a72a0516be2d78914a7d30674a534dab8c9636aa9eac517207d4e862aa93a0a29319148a4526b8a3249aa810c21520413dc63278f709cd31914734518f89d250d28a8c08922a11296252918e94ab18fc52a51e18ae247828b8c3cd22e101161558044984f0e240d48c26a793024404983bca06b1c9481a4de5835218846f253c78be612160d48624879322841e4855b0bde12129e1c3df1bb54ebe1c6874d0fe54e9e2f88efc92431c7449053918c821c948528676a3f310448fc537d8fb23cc48a650498b0e15e4a0a8576998b203c824872f198a1f7c3218b33054e0a8c70b93c70f394c2e2e985d516662c743f082a3200b1e742708500837f4af40df4cc5a00a1cbc662524390e204c2220c4410f81475660691d5213506fe19381be88831ffc401958f0eca1102915c51f175906fe96881bf0f8e162c28f930aa24f07cc6404d7d8a2235f2793c1ed245532d625e867499371ccc33a41bf837e4df45738ac915ea2aec28294c71952490c55549d383b20c0a0dfc1bf1e4e452a0dfd37d248606fc968939313a62a3454d85f119362e848f249d3a5a206fc921939326fa0c9c3e38597261a274c56590711969274e96889d30f4e190c3229089224e1f3c9c891eaa24f2654893890d213a3704a0d8163017a496403549d38a0a4a645b18c9b13d2295c5568aef150e303420d8637132a263c893890d194a388ca6a82ef1bb62e8c4e953938c821c7433a867728c207d40f69260a7230d8c06682fca6fb490c9688e3d101a33042cb535983da2dca9a9d4a313961c0a989c13b0175490e9689243064e36dc985c99f211342242e252438b26490a893c995131e2f2c64d902b224e2bba7e0cfc118b94bc60b9818f036d475e20884f108d947360ec8b7ea113172c74484b3252247342f141bf837e3c9e40693588883147c2c38027032a0664ab985ca837f0c9c22081bf15ce2ba4a6595dd131e2f2c62e8f27158506fe2208f27037d267e84b82fd05fe506c4cf4f27a5a21f1c2c5851f1e4d06fe2d081bf1532279450f8a5315762b7c57a8ac927c6531c31785051ebe268c4d089a7121a329444f88af1cea3e4402f855b05da0bbc7ec80e1083e10846078b89103e206c1698877107a0e9483d836502ea0d2c12c8d98837f110496887c7037e36dc793c5c5212e0bfc17e953103de3c9a6dbc5270a4a475c87b8e80837f4c342c98db713d2288c52b8a9b15c22b2c8158aad06d218bc20d81bf070a35926dbd08926261e8c6db50978162058406f4441a6b2110496890972295434e2c58334a12f425c3e383170666434a84bce8925221ef42c3858b212d11069688c850882162c2c393590f7a3a249489096a13b1e8c5a682fca12f) (ReplayFast.packedGroup 6 0xb2c1754a19a09e1fba2b7c51f0f52481419392e50a72073c87386432a62567c84b921e804f2ea401385871849037e07d8e6a804f1b3c06f8027143250ec8df8ba881bf203c9854027943250cc5d48cc500960cac73086cf0a3e370c75f91bf0f8e18b470a856f205e15fc07d80271cb607640f781e5294e019c24484fb01be13bc17e873f0f060d8c12981f9193a2ad456c8aa515ce2b8c1f687091a822c2432f4c9d993a2acc55b92851575327664e87cf129b25344ca4c9d95be2aac5768b7f193a1a22817c32b1cc251ba662c32b277e40ba50ccba9198a147c1958ebf1cc2190c32290e7028a03e450280bb07324f94a3486091431527ea4f8b88a9672f6ca4fc099181d3bce1958ef29d53172c75485c4a9370e148ff547faa7215faa37c6090c1a15b404b8dc68adf161c2b7883707ae371c1028082a8b3074c18a540188e60f446c14e61872e39829fad46f149931263148c491df94f9607c83970732025c18853bf81e63362817c58b205e3f2c1cb9400a40b40bc079832d1f9618249739234a37f3afc1958eeb0c9e439c502814501f20e6460480990621439e01d803d062142161fd867498eb18bc63a4b358be21fbc59a8dc099df46fc77e4ba98f56015c677947f19de2b0c55787ab00ae2b2c5d48ac520e218dc95e8ac929362b046a087091c8e265c4c786970bca256c5e58a9f0dce1fb412b83851a1a0d840a18327181e34e407e4e9b83e64f925d4d3f30f56015c4418ba899df1eac02b94b3240a4af46778ab515662adc55d9085157a4e9c1938339134133be3d5805721ce4af4902850519de52cc59b87ab00ae0cdc193949f064e16849df8505166e4fd4a2c8e9b0f9650244ca8917121a43f46088ddb1b820f9c05e80a513de06ec1784cefa9664af4902942b19de2ad45598abd0eee2adc55d94b58be2391a677c50506624af4a599205166e370c4068cef293f2ba45739409122e2684590903a99df16843d58057066e52cc90292bd0662370c40693f5277e2cdca2c87cb132a25044868dc1017a33bc17f54598a0a279457a93e3143e2bb4a238fb7274e268c4d08ca512ae40ec2ad86e70152107c0e382f0a7eb4efc2828b3728b23d7438487130e2a17c44ee8a4b281238347cc891712624ebc9fa855aa8b314144f28af527c6294c5769447194e1fac7db870d0e16268c4d089a7194a255c73a903b0ab63f64054841f107a34d443e88f7038e351a9dfc505166e2b8456f8e2d294614f28e2d1c5100d487e17c835ea40b1eac02b8883240a42444068cad2b1e184449b48838c9e09e4a5a93bf0eb200440a1835f110648b2902d4b3175348143d383ad240a52cc32687a7257a1eac02b8ba9243e0e5ca2c521fa0f6487c198864d001e51a424b949f27ca0bfc02294ab0e020d44607549fa0f6003c0a287a7092e172c26f921f0d9e0cc4326949f0fee0bf437894ab0f2e08b45c4549fa0f6003c0a284970b96137ca34921f0d9e0be402280bb293e1e5c1a8822d226141ee1cc80f5181d2ea683d8971010201fc5d44ca38a0a328aa5ac75b04ee4efa121c24300d5481685c8eeb007a4812a59d49b295f1b045e14ee98e623ba2a4dd3f3293552b603281f516e9529e916806b027a5582a51d4091341526e36087ab00ae0c9c79387c729461e9c321949b0b2e529c0f981f50cd6012491a821d2ab25584ab1922d1ec252a627f8470a94f48bc39884011c2d526e36083271e4e528c32187a7293607cc9d9d3b32469526ea4d87310d820c9c7938c8d1c2e033425e8f4928d5528e193948f0f5242e491a85250075526e199948aa91f1b241989298a91748b491782fd03ea035c03553f38c820c9c85c8eeb0d821c74793914127e5521e32087252b0619ec11b8676a8ff5064406958f25c24d3a49bc0971cd624daa3ad14504f9439e1cd880d2b1e439c401530ba616381aa38c41f2add515e73a89dea76703acaac539380b62ab29c8c6c121793306360880d19814b863089287873e200a842d419101a563c84294390c22200a0d6c1ad0c49496670a90b8a12342440a291b0866b164c3698334a30b1264aaa50918ede09dc848864d09321c12842c39d210937664078dd91c0d41ee24b87591dd62dbc0414dfd861e37f418a50378fde1fac1c2873f1efd37966f286249dd7193475e4eaf865a34e62c98caa999f125ca2b8a469753362400789052872025c735801300224d3c18a8927119623f47cc85f11a7126b624c827900fd24b65e98bfb199e376a02bc9ad152e2b945638ab91752015ca7f892d0c5e18dc7ca8add15d64e44578492d958e2bcc02b94ff15ca2ae4282838b1d5e3d7c4d089a3194a156c208903b01c2269c73a8fd9135220b448685a11b5e2bc481b872f125a41ec3228eeb064a48d2775ca6d0b3201240d88eeaa0f71cbc33b92872b2124b6970892d03e64df43f25037883e22bc55c85051436293c4f08add1f2222ec17782ed164a206c69a887506ca41ec1a5828704b20ee40d48b40975326b454b8ae5158e2ae45d4862d0c5e18dc56e8aeb230a2bc47ca90b90f5230342f28525132a4b444b9890d03da40dc6ed51858e4a42949c8914b8cda19ea5d4c9ad1752422457850ada67e0c3c8569163287e33d2844c80b18ca2ccc9d98b26975326b455c8a97158e14145728a1b13c21f246d78c0d0bca17bc2f989951332)) (q (ReplayFast.packedGroup 6 0x44e0b58647022614643b593a50b5e1bcc21d8a3110c70e8c04c476b82d61d9c323860f0c224fa41408c4d2a8d0a063b386470502126421d8a3101320b3400587850dfd0a06323876b1d920b3c005416b8a32380443182810a323ef40b594c90eba28827dec75d1f7a173c2e6940f10c60a040898519100e54cc14b83a1290a4ae2a99c0872a6d491640383a1041a4ae427186a89f7b0a0408985190b86438c74891b89bcf1924325807e90c70a04089940f0a321d741bd91db0ffe1e1411b8e910ba2173443183a31b4a521414bd29501aa4912140c2810d5a0a5a140c6110c1e1d7414092b9189a10eca774c4d8c923d52140c37b281e183c3088a390bca044c14092b1050a31346e595132aad313615787730f5a278450d8a4f15522b1c5758add15e218c42dd89951332250473a8d7b0c4a188c9e381af1f791dce4bf898717f639d48c085bb1f3a279450f8ac90c4a188c9e381af09ea3ef2140c37b0c1e1844089940f0a320a0400787732aed0a061408c4d234e08da626c60f0c2228e41408081281e044c6268de68ee708dc9d89159028d0a0630786111472044c7bd86490eba184428c878f0ff642bc00b83d30d32172416c814700ca0a02105c77304161a94a9986a8852f18fc14b83fd2a8d313662691968227044c323876721224fa430193a5073e02729f4c60f0c220272089ce8d02261ab4a0785190c1e184451c95532562173c2d893e92aaa372caabc00f198636246d0896aaaab0e74a7653e98eba19249f49513180609a4172878505b208dc34c83dcaaa7184430781130eba503c28c9553013a5414abb5553a81e14647568785046e55da935c5190c921ea2089c5190226380487195530c1e1844a6e944d0eba347c95c8a21247602040a2926aaaa73764a6490e30fee5552089c1131d191fde32487f69d1b376498e839b0ee256f449b4113a81e146430786110eba3a3495c87fb06ba465c2a5859d042a044aaa8c5010f2d53c65758add0e122bc21aed2b10b9a16cc13482e50a0253c41ae4297a81e18fc14b8678aa9b3eb424e8ea900ce39c2aa3c60f0c22540aaa1c20b0d513a3674692b8aa733ee41ba829b06bd54de40381951d52172c1e98a20aa67192421d4f9f901a3e7aa98c75d16c954b60408936aa570e8478f4f7b87423deaa42ce8f290a39bc781540f901a503aa94c99314f9548e10e8314aa2f0e8440355138c1e1844009416b8796532201cc00f002600e20b3c1b502ce05ac2a64af98672252a19dc5910a3248e406d8333067616441998af9046e1f1aa87c77f1cbe0202a07d58f281d519619890c4a81f5194a078802a8cb0e8ca3255058cd208da5d3c6c7174d4bbe35a92eeaa0710ec68f5501841a0cac6ad8ee0a66f4cdc4f7476b8ed61c12a7ec5cb0b8605944fa5379807a4de440692e0a9eb050ca34c39f29c94de601e80270d6a2034a0c958f25df1d7495c4a398032004421d8773147126fe19989bea35f1dcc040842b14413d2610181b49bb30e7488d47f78ee210d4351403d804e1fdc977864b0c8e00f40a1819d29c900f66ec80270d6a4bbc323864b0c921fdc7a48609007a003c1cb9378807b192c3249339007a2e227a4c61f1e9a3d2427484df09da0514a3486a928ea3a2410682eb235e53c60228796a9df085435454e9859a31faa72c08528e9537667c8010a9ab39943f554d3ab3e0d7a977c7f7004e1ad4a5b94d319f24bbc00854d3804e1ad4a6a87a8a96f13a427686a2a8eb51d41b04c3784e21c8c37f47f7804e1ad46ec8c370f4e192c3238e45028a2d1c68685cb1d12022424487f69c8b1e9ca5b94d29a1b05147228b46986f009c35a8c371a1a084c8ba4c37804e1ad4a6a8d0d0ebe527c35185cb086a30da686cd0d004e1ad41cc94c48fef178c13e81710fed39be27384e31b5509b6136835e9c8b391473754d58a4a149ca6754c59a3e02645b386a49d7b1b94a7287ec9a1b009c35a8dd91a1a531428f94b719a24f7475e54c59bb2343401386b529a653143af91750d4610d41098082a9a71924325863f136625c401e801b007e25dc49385f10d521cfc72354c5804e1ad475e8cf90022050c1b081d122613af66ec8d0d004e1ad4a678525298a3af41e995550b961d8409e86a50bc60b1c26084b90f2d533e01e803f0d4d53162e185c50286347ca60c3d3007d3af601386b50d4e3af401e54bd8026004481754b78c92192c81754b386563b8268fc6a71a3e1a8aa4fc4e709c61a8aa37ce6128dd414e8298aa4a8df39aca594e6186563982a1dc4e308d950ce31b86e6a7e7123426153e58c861914040530b8c861914041521f843a0d828c2c2eb05320a8c1ac4c9b8e3a19048be4c7b993619d425a806a975311040a18d0d081e01fa220c085010e4612013cba9004e182c4068c7b08811dde3bb8ab4a40b277450b8a4b107546fe4ea8a0f148620ea817c03f007615fa5e8c2e70412094a52dd5dd15cd06fe71381e0804f4af45d48027037e183430485e5064e2f4481791bf166e481429c81d9293e15b43e386cd14b65264a1d4a5b934626844a08bfb0b76296c8c052058b1622128dfc3270d823c9c3e3856d246940be5d48027037e18243068bd10a3e4fcc1d64bd18d9e2f442b694b29d7f1b3c869469b8d360d7a662c36317f132762c3856f8d9a3212013c0270ade2ea2584c79d0f26) (q (ReplayFast.packedGroup 6 0x18e25aec9150b86171424881371e52501a31cc4b70226503c039802f023234ec3ab896f0ba24ac4794900b0efa00bc3ab81190c72201a4b7c519122a532484546398a3216bc16494c91d2217442e68f292aa112de01781191e69113e0fa8ffe852f18e4a014119a81e00bc3078757022601cc2278dcb15ca395c54b837b15e20a5c30586110a3255dc1ef896f178257844b981190c82283208cd0e308121c0425b811892df1c1c38e942d15ba2d0c95a444f822600bca07860b06f6183c3ab807312de0f7c5ae86110bca14647a88f590f5a25fc4c28e8d17f623c492b8961012e39ac9a789db08361c1c22784f1062a1fec3c94e8da81e182c2f2897f17f630d428c802f0c1e1844089837b12de0f7c7a88f591d1a1d5c039829716ba3b8c4ed92b5175a2a427accaab1592362420d8edd0f5a03844c28bad07422d3c56f831503f2319a7a8c7ad06f6044c573802f281e182c307875700e60a5c5ae8a930c222414746851912fe2fec4ed8ee38e0e578404080d50a9a16741d080eb24f53a366ac802e96bb18443079091126d25be017860f0eae044ca078073052e182c7ac42978ba24ac42e685b11e5214040afc70105321e5a08cc2c50f2d02d656c8aa318aa2b02017c15f281e04645ae8af1155200bc089896f12724b4454b858506d229b405a92b10a86151414b8b1983ea1ccc33e429783622bac5788a4f1436278456e87cf132a26644cd8ee3128221a473a882d07c638d4315862503b213cc22682ff23a60c5c54183bd1eea043c08882df03b6028458740b5822614642e185c513da15fc0c980b528864d0489f935f1ded057e089940f02322d740398aa915ca2b1c20d8af115d618dc017851912de2a5c0af85d125620a5c63e81f50cfa0f7c9f882ff062e3a34468929523a629b4541908f00820e14228880711d61cfc58c4e8d95ca106c409929523a629b48598a82852f2bc454b836915522b94563841b15d618dc56e94f10b7650b44cd8ee3169e20b41ef9295052e550453691370e7e06c418b91c4993f1d8c98e4b5d805e202c5ae41199d1a044c017896f1272161408c854525a24ac414285cf0a324a947a8899518521ec418b8c9ea54b2b9c4f28a53143e2aac5768a9914de18dc18e87b7036237fc4c2898713122d3c6188e75105a18ac26584f5247e1a1439f87451dee0e141db83bb06ce20644539101161948fe208844b28fd24d61cd8934a4573bdc3bc88029d1b044c017896f25a204647468d691ea147d617481ef04a93d462e692b10ba214642dd87cf295a07d4322864306c6390c9034e8d8226046495885cf12de00bc1428ae715563a345764d3189e234c2746c63715922a6450f8a5313ca1eb44bf8985130e2fec5a78e7518aa4f1c39f87450e86211494a880703c20e140d894770c560d9c27a8d3492df0464958839b12dd35e65718d4115b125be0178935a63a45143b2876311fb050c49b48cb92de1d421aecae71592549c5554119805e044c28c85c30b8a27b408c835d0afe02d40c98e6b2682512c98e908b16ae438a3b9c04d02350d761ae815fa81e146401785c302be4fc4871854d0b3a1ea43358c8c86bb044ca0780730a3200bc2e285c3027a057c28c90e328d635e463e81eb8c8a07ac33b415f8a32503cabb41198a3200bc2e18089161602148fa908a81b30b94aa8402f8c1e03642e6850125620deca0781130c161844039802f2a5e2aa45638aeb15e22b943b282e50232106c31b84bb0f2e2a5c1b487fb0e0e0a7c3e882d9126a2652017c113281e01cc30780d90b9a140495882850ba20dec30585e5005e0abc3b282e502321e5c63e87730f5900be308860f0c161794a898905269e003c4b080111b12106c4b588cb005e23f43d6897d130e30a487a8e7521da1d0c3a293c7108904663078765073a0d7206cc11906f61844307860b0226503c28c807302be54bc5788a9706d23a3406c93b107fa1014280922b18fa04ec5ab89729d1b55dc1ef8ee282bf044ca07807302320dec30585191d1a3d649f893b107fa10142a6859d01fe1844307860b0bca3d44482934f001e25840088e6b24ae00e46c4815f1dba106c4b5802f11fa046c1b487ad062e25f46138ca121ea34743a187450a2234ba7a8c60f0a0248ac63e86731ea148ae3b2879705ca01ac09d93e50f513d6628c95769d1b04641bd940f0c16179408985192aee0f7c9f893b1024e15342ce8f591d1a2b645608aa315b62a4420d83690f5a25fc4be8bfb115e328487a89db1a3a1b743d1834c9d1b2cdc7464fbd8f5a2d4495a4f59966e2b7c746ceb903b2323206cc519232e152c2ce80d9019e31f4952867482331844307851902323fd49248e8d07fa2d5ca964e8d8226182c308860f0a321ea40b583d10ca2074c1ce8f59062a0c9451241198c16503c28c91970a9616749c28119247d1dae174825505521e5a301c01104e6508c1ac416b8c22183ca8980110ca1044e089816b2456044c0b586470a321bcc30593a50c0616bc3b394c90ed61744794942107464d2a3b5ce912749180e3b386470c1637643018b4b269505ae089860b0a3205ac31f875d0d5a3bdc6689533298905ae089875d1dee0e8c089860b02d61d7477b876b0b9a146462683a126953136305808908724d84a42476b82d6044c3ae8ef70c1614642e190e31d2105ae089860b1d19) (ReplayFast.packedGroup 6 0x2bac5638af1152e18c46d744b7842a4c9c5d9831708221ec41e4c97f12fa2fec65090c7213d0dee5458abb06d2102c18b932684171d941ce814518fe0d6c162922d09fe1e5c02284b5249100e6844802f0c1e182c2f2820b00720dec56e90e115bd0dee1bd84b70f5a25fc4be8bfb1942427c80480e12a550dee55c8ab715162acc53b8abb06360da479e40398bca08546df832500722b746ff8a66807300bc305839d169208546df83172a560c9410e835b06c6102c3b29139215e00e43078611147212dc3d883c912fe0dec56244b795522bc4a7883ed1a222baa205cab9156e2acc79e8aba87931414a1f85e50f5a25fc4be8bfb1942402486380e108220f240a280bb06b602f41b1802b07da4cea1e4d43f01b2020435583dd059a16fc1b0420b8d72082a1bdcbfb25ad0b966d382e11a8a21e2120ca7d07424d5a0b3c7a927ca53a418a415f8d7e550a08ecb330b662d6a089c5bd16be50fa01cc3d1081500be17292b102261d5c2e88f292016577c08e802f2af2146401c807f280e035405d8199100d00e6120802f02261d5ca078b1905ca4ac42e88f2902be402c0b3837b2a5e362401c9257181a265461487b1062e0c6c8fa907282bf13f424b815e85cb1464089811d0eae2d740b38b13005e416c8ee8011281e54bc1bd831d0f6225fc5fd877d0a32044c08e8167162623f42e242418226047449a930e82cf04747fc8112823b184430785e5281e00bc28c82411b9639ac00880391bfe477406d858f02ce0472120c1130482044c6f786110a3200bc82d81b7281e182c08990910bca2c64abc87570dae0dec2d087fb0c3612dc1ef840307ea020404f80d5141a3cbc2a6862d08ca0b940a789f502760d8c2e486ef26363df485682db062e0f245368a831326413446943c98f6225fc4c28987131230d45fd88af169e39d44168f9d1a9e3b8cad585b1160a0f24a948a66879330c400f8eb905261c4c69a883d10e223dc618801f077a31040d8881b14c6143c1e44b0594de264c54245b1a56a276c56f42e59e5201ac1728f7c896f146430d90910c1600bc2a88e5f2a1e537c8d784b684834ac42d882408793107c1e449f582764262089c113281e00bc58c8519160a174495885cd13ea100c1fa8549126a1ea47468f5316461d745eb87630ca23eb4a099458964700bc28c9517100e1e5ca0b84fd1b4927d658292b10ba2503c0178b1913ea31f413349f598f600bcac48b050b9a4ac42e88113281e2c6428c87a913ea1d743b287631b4a0e8c40187811646346c6964b2388da11c42a2804903de474a4fac5cd0ba200bc28c9517100e0e8c6d289f524b2035482a8f61060a3d0a4fac5d10a3227d427e95890b9a4ac47478147240e2c8c72181e908e215148e9804898f72c14958811312692c16089940f005e2c6428c85c30b8a2c142018b0b010e31ec9f88e911c76435c89f87a9039e0c02748d3f10a321714017905b0b862c2c81f821d09c62f5c2018dab269a4154a1e830513dd31ee28c81130b862c145eb931c960b1464017905b022617142e1940f1632397c4db90db043a3ffc3ae87650ec623f4748908b18f619143218b051e05422e3d4831507b6074c3284fff82263ffc74888069fff044c98e4d1b8b02346a7b0c20d20a93d4659185ca9c9b09f489d4e4389fa50ea0b5c7652a2d044ea07802f1632044c3078611001e05ac3b28ff51c9a0ffc9d892492a7a04ec03582e51c863df2726d2b105ca00bc20187650742496410a86a905b2115c14f879696331adc039416b822600bc0b586c31cbe03549588e8d04cd05ae30786110226003c3b2802f0a32397c06a92b10a9e3a3417292590d6e08540b58bb2841f085466f416b88ba1e5a089c6110c1e0dec017940f02260f7c201947d005e044c1fa87650102083c01783f50102182c28c905b1ec1044e308860f005e503c4db81132a26025c008803f00722ecc039847109fe01ac58c816a84cf07d433e416b8a3205ac3d44113936e00bc08993e518fa3a7a089c02f2b12182c512940f0c1e17941bd851904ce16c408980732aaa1ea41d0830f16ee34b418b804908e213c47a887b115e2188c72685ba84cf465c01795890c16289428c826729be1ea47ac83db0101099e1ce830f062a0bd41668358841f4ac417282670742083c16c4f61944a3d661d094ea9ea33f144c342118652011c5e8411381b2044c66f82110101390e15582a91c853cbe28c8b389a9f353c52e4ee39a9e29a2746c0452541395e56f8c6d15cd31a604384971d1d2dde1d093889647138c1e98ea8960b019c246807f028d28b60f6922292df28b45bb84a48c0748b430145c19062453495044b787a63d82233c4a90c450466576863115bd044e21583dc81b319243258080805f00bc3ab8113023212dc96880d90c821c744908fcd0dfe19dc3cb82c51395036601781190eae12dc08992d11646503c2e0802f02321d5c25b811325a225bc2e892b10b9a3ca423380d92a5d25be0178119096e25ba31ccaab159231a456f45c1823200bc089940f0eae01cc25b8b230c72190438e8921217a52b479786770dfe2c14a3385c113952c8e28c808716ba174495885cd1e52402c280879705320a8c1508b231c8601fa31cc4b7005e1d5c08c896f0ba24ac4794863908cf402c28c8089092e53f4041870101aa272c23346399ad2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x21541b29169018d16f61f38007102e23fc58684a504be1d145b0435da11205ac6c483a306ba362c35d8a6e86bb00e40b59089005e0dec2218ac9016a36241d18803100e1e0439f92d112fe26145e98b4f0d7616649e18aed15ce18dc1ae8b9908d9110e05a90890072110c564909f0fee26543ae8c290f620c5c18d88fd14f1110e05a84430fee05ac3ae8039100e0e8c95c85bd21c124d632589ee91fb201c1d18c1719ae1e9c9228fac8fef1eb44bf8bfb0d5a16ea221c37b211202d40b580390eba201c1d18d89088616f625b821328923802221c44302d600e43ae8807074636243fb88fd070a2bb408c85bd15bd23f618e831b14de2a149a682072b0d16f654c8a1f13ca294c28287b1258225fc4c2897d13120bb45e98bfb105a3e446ed918307da0f9c8c090430c2234d443d8a84888714143d6897f17f61adc356918120b22b7a1bdd089016a00bc2de40b5805e42240b58039263a0e6c39f88030ef61d743b1893729ea050c443801906c23aa41b18377088607340e881d50a061aec5ba8dbf0b322cdc1bd831706461ec4024897f130a360c5e98bfb169e4cec29783ed0169221e0a1839f06b521e614d827c8eff4b847f3460f8842183a3b7cf9117aa35b237bc8e5041a1b749bf8b708dbb08349cd46bb81de49ea357c0370066479c5034611841a4e0a307c5ef218d182e45d8cda8c0700dc019919d140d10761f68dc5083a00aa103c64b040e45d22dfc3ed005516c655483ed15b912de31f86f682d700e40b543c996ea07c4035411386ca206201cc02f0c1e184401c811325de009a107c6af0c7e347a089c6110c1e00e4305934f005e50e42f28113120a42246c48937096e495a08ecbdb20e5044e01c8dcb005e183c30894390022544c007803f012e28c48448d8917661d744b093e90c7e330c1f69454807300e4089811d110d059e0198d2e823b00bc01386470ede1844307860b05a60b3ca628a310e0a1aec7554113805e182c08e81130072424402b8241005e182c08e80392122015c3d6802f0bca182c15780392122047402b81130c1e184403985bf074216c40b3897f130a25f44c383c9186a2f4c5fd8c0b194239d401b8411083e402407093ed01c23d647ce8c110a0a0e841078fd9181a038436b933f175a2a1418a8adf063607e47c889e31fca26ea0b3c7ad1bfe28bc4fd897f12fa261c1e48bd3194239d42108dc120124f1c0b345b194b626546ff890d194a30a45348dc120121ec42d88325267e02f407093208b7f00bc30580392122015c0178039212216f654589191575044e089803885030124a00420f8a0a1eb44be8ca1013e41ac040802b07be1dfa105c725229640d20b3d06b1a5d047630580390ede18443078647041e085414086a482271dbc4058d908073183c01787650072009c443880d0d6a0b4c1648bf30d5212ec22e8cf08073182c2f2802f007201cc089811d00ae059c90d909f1bfe26545318c290f620c6c1088a7882cf00e4305802f023a015c08980730bca168490d816704161eb22d8cd8b063629a41088a7e841725fc4be898707922fec6508e7514b640247ce820b152a2bb425bcf951b5d082e2108bd3182200dc5fd8505055e18dc45d820b1bb61f3c2338fd9278e3a8a105c0a901c20abc54c82ed07422d0418780e5064a29ba0b3c9c9146e280c55b940b156a2a2c55d81670f620c6c18e8a77042229820b3c36912fe25f46148bfb115e328476c89db0e221c3c69a820b1176156c17782ed02cd082e43887a30a2235f413094f6823b044c222860b007201cc01782af0bca047425b8a1b149e2bac5638ae515722bc4282820b15ba35044ca8999121a329473a8f91218e188c9e38421163512de08e8113007201cc30584b7158a2b241058da1158112de017811d0226111401c80730bca082c3d6839d06f6141459b82af12fe26144be8987186a2f4c5fd8c0b194239d460890c7201243f47ce84b71af210842d88adb1fb249e439494928b632fec5e98d612416376c3e793c708ce0dbc8df44b781c20abc5768ae715be3f642108d6d16ee0c3c18a8a85062e0c940fc89e31b7229ba1bdcab715763684559420b8416184430793e51dd252b430194a682cf107c5924113807200bc30590890226015c0b382419ad2427a0b3c5a1005e179430580392112044c02b81670a0a1eb44bf897d17f632848c08d1d14b5059e4e48a37155e2adc55a8a8b153a2aec1b48edd08361eb44bf897d18522fec4578ca121ea3b643e694e70dba1c443d1834d221643b2089d0890072182c15785e50226059c4f08a1b158e2b945548af11b9e245c6528bfb12661f3c9e3836f12b9059e844860b055e17940b389cd140e2a7c56487ad12fe261c5fd8e750f9e18941b781a912b9059e089839d005e4224305803900e6183c2f2850502ce09043d883171e4e0dec63f835906c24f94040922d0b663f3439883fb27e50dee1668dbe848314144bf897d130e2f4c5fd8ca11cea50dc8638cff1bb61f2c3118dc108ce3b1c3888d5482cf1eb44bf897d17f63284a1b8cff1a824902089c39d022600bc844860b0072179455c8aaf156e2ad454e8abb1dba1eb4070897f1ac2059c559411d873a047496a40398eca00e4356863f1ea900e6017860b0bca422401c8b1919f246bc105837b15ba2b7c2dd82411f9226521bdc37b096e) (ReplayFast.packedGroup 6 0x357230fc7ad178e319a30cc619005e187a58bc4c10bb92c4e2988b058a0e141455f4a47885e13e42384a39897e1e5a4aec5e712b927d60f2820504a125ce16f838721d525ae31f86b10ce925764bf897d130e2f4c6508e751bb600b431183df23f124e60ec93530c5a1972338c0a502b62c7a336c0dd0cda16342018ce1142207b449c466d8cda19c249cc51b0a3a25c2338c0dd064e321417f82fd0ce205c42a9466d92ba29c455680dd00ce160c0d88a29064e2a1c17e866d063201048a6922d1f0a2bd454d8625126624ec434882d021e3784847466d936e19b42958ce912ba29c406e82ff0ce625ac4b98ae900ca24e419387a701ba0bfc17e866b264525ce638858d08061e9c508496b8d8218fc4b586750cee0ff40f68a0d12e125ae0d8855501ba1c1c3978af512d619cc4db8f850c4a24c41938bfb1bba0bf24b5c067064e48a24aecd19009a221a49ccaad083619d48a0867707be10141fe8a87009a07b4035897101ba14744438a7103620c64020845111d623d4650886f00c2043c56b80e12625221e06e83330b224ab4092477f85d60b14164835885971fdc33a808905961dfc3c947f78cea13843ce877f88ca3f323bec50715ad1bce05e88d110d2042a333c2fd245e0374154806a8bc734043bc87e48b7b1904393867b03ea07b493084b300d516be55e90ff15c1124e2d88ab888871c8c5008794881b07d433b411d9cd6025c08e409da74a0e8404e42678d664502116c70f0e2220f20b5c39b1005015e009800f002225aa01cc6c30a0100be01c8057005e54c401341418026540a08bd441249d02d61e9843a80af015c01c840d0282099c05a851f005e021c8f1876d092e30245898c6902763a242f18117246102d605a816b2a5e00e44438141816a10345788267152e015c0b580390282199c77b8385045a2c5c941849308864b44606836926ee03cc183830b133625cc536882d0362423c1dc831905b62a0c0f2824c8887050402b8267045a4a0c24480870a3e3132116c05704ce050405a8aeb005e2ae42068af1085a10e45548ae5253e08b456e4141816a2bac13380570a3e05ac01c952f0b5e3bdc39f80fb162e15e42de8ae525a248ac2218add0de610a422c8ea90cfa050487b9202888700bc20680b515722bc41338a97181a266473a899712b60da40ba8a4f1436015c28f8039253e2da45b58aa904be11e43c085c30b9629b47448137036201ac31584a1098e2c6a206c0391a7600e45aa80b500ae05ac01c952f0b5e2d62133c039263a1d8c01c816b016a103422182668e674d6c901440d90161dfa0a3c1431d5102d602b851f007202d42068939028e08b4a2d423f8e661e5a116c0390cce3bdc28f877d12ba4b44043816b005e10b4271843309ba3a3c2e185cb1f5a3a2467b813b18fa1e5c33e82eb047a08b41884147927200e402b80b50cce3bdc206851f0efa2574968802f010e05ac73189f5162e4a0c9bb80f3060e122426d87f708e201240a385c51d124a442f1873d02de08fa0a3c049288644fc0a39159047f1e5c11f830293eb199c77b851f0efa257404384e324b23a3a4aec0870a3e10e46268489250524e605a8039193d23f631f8fae881b02d401c8b54816b015c28f816b0072103405a8887874634ca3fbc02f0b3e24e23c0c0f122fd02d601c816b00ae147c20682670b5e3bdc40185bd25a21de407d8b170af202d4379842908b23aa433e814121ee0c5205ac057007205ac28f840d01f62c5c20885af1dee16f405a873f04ce2cdc18783170f6225fc5e48bfb14b51bce41b8c910ce916f602b851f007205ac20691b90b5f147c0cc81951ea22c5a206c00f2979099e02b851f02d600e468694bd028653d400c8ea8816b00e45ac4057807200bc05a85bd04ce015c3b387ff081a02d42de8039005e099c02b816b0139099e2de80b502d600e413385af23c61df43d386f28efb125c3b6802f18d22c4c2e58e8902763ca491846f3892e1db404387050de6291c4e5852728821df2206c4970c8e2db42068ec913f21a922d7c03902d602d413385bd1a6616bca0983a31b12495c00783691a560c5c873477da8a64fe204ed3a50ece191c1d1809c8b7b02d40b5803904ce110e1cd91e3175224da133c0391a7602d68448039005e02d41338ae500ae4c743b18af115d605ac01c952f29ea050c1cf888706c20d8c1bb8257039a07543e7899725c2201c4ad877b0e7e50cc5ba94f084cf00e40b5802f211202d45638af1157246e41338a97181a26544868dc11bb602f41ef83a32a5e16f42d88443060a4afa2dec63f0d5a1e02221c3a30b62184449a92b684cf00e4120c75d263902d684480b50482099c3d6437b819a28a21aec3a3270e003c873426786f60d7405a803908864b44844897f0b7a00bc5fd85bb17a605ac01c8dc11bb61f3c3e58763017a0f7c1b18707125a201c514826705fa1e9c98583071d1202ec175813b0f2e13ec2f145bd97f616ec0b58039125a1e9c32186451d5247ac0a0877c86bb1eb401c85a121120dec2218ac9016a2a641ae8763100e0e142628aed15ce18dc282897f130a261c4c48bd312ae22ec5a78e75105a0bbc17685bc84cf1e043d3930b0b8a170c09d848918fa099c03547818f5219e40f694488b7b287c4f28a531b82376c9e380bd0b7a2b7c5148a8506364edc8c18d992066)) (q (ReplayFast.packedGroup 6 0x30342838a9b26f22b5a3f8c6b5028243cc7cf8d6b0036094c3c189e717a6243449889950c4a188c3e584ab0fe2427c86481be8fe31ad40a090f31f3e35ac00d82530f0624344ca87cf052a0d8c5e989311f3a24244568bcb26f20bf44b890c90ace06d459885070b4a11f46a086db141e275480c87f08acf1ad46e686470ace1ea24b8c90d132a2f4c4988ac10b364b5c30b80d7019a2b14722897093cf1ad40a090f31f3e35ac00d82530f06279c5608b3526f24eac58983ed017a2a7c17e89bf06c6393c2cd4b35a1f22a324f3c6b5028243cc7cf8d6b0036094c3c190c90b0e2cd429b89e7017a2cf44d04b35966a4de462783ed14ce2d6c5664c4f94be2a845adc1b1237a189405e8931167b331417e4b3594920fb452f91672301292653391672901279e8648537017a1fbc1c28c0f1dc244c45028d05266d1e0e57a8ac92192161c53781b303621894499892f121a2f2c2978f5f0a0e2a649bc8ad484a705046b5801b0d6a3e7c2aa8253137e1e0c55d8af515be52340d98ddb1212243c5e58ca1115a2d0c7af90c7153210449bc8dcd15aa046457687eb0b4a1b6c32c478384a626fc2aa81411ad6006c7cf8783157a16bc34a896b1bb64de4484890d15ae22b44ca85a50f9611e438394db041d1e0e0a090f304a61e0c4c78bcb18ba0e146078ee116b51e0e35a81410036094c4df87830b76373420890f913cd27c672a891693cf15545488a891516501459e47838d6a05046b5801b0f9e0d8c7cf90f304a615549bc82fd0c2e02f406b80cd022a39144b88783182d25c66e687551ee253047b74783989e2cd2129c6b502823e7c6b590f30036094c2aa85970f0618940d88a7114c243e452e89c712e24d5c1068cd71cc20e6495f8e6a938f192c1098d5b061925c662689ef181e02f41c28b348f071554879801b0b2e050435a8f9f126624c44868bfb181a1e0c5708abd153635046e08aef017a191c3aa8a49186e0bfca8094ba8f0724bc5e5893117f61f3c62e8363070a0bec7709131181e072c62642538aaa29bc55d81b10c4a24cc4868ca51b82017c86380bd01c2104417f82fd269a36a44f3401b80363ac44e3804b21e6160c35a87c31ad63e7c0a093572a02083466b83850f4e191c324825301c208743c186a90822463c7a88f8518d227c46d6859b158a24c45fd897093e329c410780d98362419a00dd0f31f3e3ac44e3858300363e144f88a7920c62a7c2cd8319008206c406c49f18d6a05048798f9f1ad63ac44e3858300363e144f88c6f0c4a06c45338a6f14be29942868c7f132a268c3e783a90fdd31fe3128941194a156c2088ec71b9a3aec5984c6f926624bc4348ca517961fbc1c29131181e084c07089ef23e602f463749f1950e29c45568319136706c4020862501b324cc434807d08aa044200dd0f30d6a35ac7cf814101b21cfc935801a92e34b5c560401b93e2160c63f864b136625c44bb801b296a249a63fc51913e231fa06cc51913e249ac06c8c7fa7ba533a06cc64b1bce036404192b898f729bc5428d8f155531be5328a7b063235ba634cac925762e842b04c4d93de02bc99b4c4199ae17142e4856d09ca2cca61fcabd132a26644868e750a5e18ac2d784f11c55305e5598d41156d2fce4078e0706f21f8458e944117af0594a694bd595822abc54f8ce7213d2c162f88c5d1742431a4b5c5af15364f646378c0c8d2b40ac01783fb92d62c14557420f9eba2bd20dacacd15aa1c2456841b395560fb456f414182821ad41938f26828318fc35a820f002e1a5464283272a0206d47d984b7241210dc1e58435042a165c0268675028206cc63e41b587f6083c3bc81b492d72c14777469587f6083c31f86b5295a29541fe851b00d619d450880dd0f7a154402282fc8b37389c53143fb8d6a3842107c6b51c220fec31f86b5299e523ca56880f0f52283405980b7041e31f4035867508023214193859705fa25ac83d8382841f203c35a863f299e28343d4852707f620347c280b70166140ca4780670b3623f4107873f0ef219d4193907b181e101c17e838500b60d8c34a87f1134e26a473a882d0c4a1f445b181b114c11f465378a852bb62a6234acaf517aa2a1a2cdc80f0d6a18fca678a0d0f52149c1fd80b9016e02cca4787d10d2a1a844b5859b1ac525ae19989bf1e921dca2cdc5db0c7e06dc0b982f30b364cbc2cb47d18822203c35a863f299e1ea429383fb101a3e1405b80b30a06194c33f80870876016c642832720f6303c22c82fd070a25ac1b1870717ae1fbc4d189a1194a2fec2ad87d115912f5e57a931f17ab29c454d831926852f1e04482ea8d2b1a948ba8761001d083e47e875f041d0fee35a863f299e148c3d4405d80ba0442101c1b1187d06d63aa863f0d6a19d45eb87610ebe4504a5683f707f6004c026806b190a0c9c1018695036a260c07d819d181d1a560778694836703bc0d9869581ae046a29dc53b0a8e52220dac69507ee165a0c5c169031606d25b8d3cd00d52dae2c18517223e2dea5afc06115ad10660fa806a882b105420c8b0e88c7148487b82fa8467118c0264125808a4bea091c32d01b616446c287c704660914186812302492d7632386bd2a012d6e08a91311a0a27ba091c1231e912d2622a85329667066c30c4a4796262ae251cc4ff148e1d7c51c4b239592332c56a4b1b8c5e) (ReplayFast.packedGroup 6 0x25e2a5854d097e177a01ec3790fc6045c04b802f0b9e00f208bc3790fc21f8c2608bb5002a045c7fb806b228602c4951411780ca05bc628409786f21f843f184c1176a3c8c14f8ed100d6045c0b781cd18a100fe1bc803e80af2ac46e08abe807f4bb471f40139f6a0f543534011a192162c5ad8d4901e608ec119857c801f24749b2802f14820044009800f007e0474482809718de518ca978bb30eba258447e89270f6625fc5e9805712ee202c97f8e1f12f1015ea31952f012e24749b280110026003c01f811d120a31bc3ae88fd124e1ecc4bf8bfb1462350402b4c4f8e1e1f2a08ec097023a0e14a58493788ce14ba08ed4632a5e0474839831b126e4d943db897d1796313a49bd4632a5e31bc3d9893712fd31be08e907328c60c6ca97493798de30d40098011001e24dc4938caf0e0e2df40ec880b25e6510458e4cafa8c654bc3d68989105a19fc008811d1cd648d419291dd012e0c541c294632a5e41cc18d91c7165d24dea31952f023a41cc0088013001e1eb449b897706362624416867f1cd6025c18a9235070a0c948ee81b1076e202c6574c6f9b1224de49b94632a5e31bc4bf8bfb00260044007959699c317945ac4cc58b56129c3e54cc38a1a17ec2d2855b078a120a08ec2190239327e75386a8923b518ca978c6f123a25f45e58c9f0fd2313a64fc97d179639ac04b8d510fdd2476a31952f123a37a46374c9186f2449a48ec0130022003c2f285f10bd6247263fcb150fc931ee8f985fb102931be3d8831b023931a63618472989f004c008800f0fde31745f585e5123b4d3c48e851f205d3116198801a8fa306cc69b8ad4897712ec3e882a4988315d40cd8d1e987f52dc68f819b0af5305e062853097ab40f43f54b5b866639247e5818f1e911af635e934d26de540206fc8e5086e0834359863f22ea1b748a794cf1dbe452406f4b51897a0c04a2085490bb92d0e4da854c967b0cac7a24b3588fa1d0c372499f808a05c4326899e93cf01140b8864d0cf6267e25e83cd2a2a01aa4b5c7b316a238d2489ca3f005e295a38bcbfb17a6141c3e787cb0a5e0a540ad84ad1042016442b88e112ca1c5c0638003014a415a38bcbd30a0e14bc25688b107da1c5c06380a5014622ec36f93fc917b000c05193fd22261346268848291573f144d348478a2e1644443833b210648e425e85e08fe30c9c00d47d18a0201a41754567841e00bc0da445580ca1782145cb310c49094e2f590f88037050435a90f31f3e35ac00d82530ace0a2c7c289712192161c02589e708aa17ac5328b35151d115656b8a711536141c0d88c3f18190a2e35a814121e63e7c6b5801b0ace1fc486485870096279c5ea828b041e2bbc5708af5155a16bc54d89db0c6226544a0890d0cbe1154806428b8fe22f5435a8f9f1ad6006c0a0856721e6094c86485870096279c28f85e50bee17d44238adf14de2aac0d9811915da531c0d8828b117a22ac489896b105a1f42455ca99298e287c529900d0a5e3a1c45587a313422c34457825f068d25ae489882d12d522f64cf8a991556287c5298363117a2c3412f82fd017a14dc484895516c211e42e548bd95320d941b38a6f03622794529881909ea22ac622428b94de06c454c94c71556287c4f28a530bea17dc3a491a9161a22944558c450a6e13d44878913168621bc4168c7b04320a2c1dc811386ce044a145c2e3051e0a2c32f48ab90e629bc0d88a99298e287c4f28a530b4202f406080c5026222ac2978913105a267c17e82ff06c60a9c9488c410fa122ae45f87a30a1240e4130834f117a39d431584f5103212041b288aa908f05046b5801b0d6a159c3f88bd50b76263c5e58995121a3e7c87982532192161c02589e7108e29745448a910362403405e8b3d16b52f5628f8b3896b71fb41c28c0f1dc244c46828c4c967b1fa49a887cf133620b41dc83b705b60c6467e8a72908f35ac2b386b5028243cc7cf801b04a617d42fb87f12192161c02589e70b4230341c58369132a263c4cc890d179622e473a95bf166a27cc5338a5f07da14bc29b8e870f46142c1a48847068d2cd60a08d6b00361ad4606899b105a263c5e58995121a0da41c58f9f0ace43cc86485870096279c0d890f107720b6c67e8a7514fa403474380bd0e7e27bc49a82130d49279e55e8abb15162984606838b06d247540d8899b063220b453b896b8772083481647f19f3e006c12987f12a9e2af23f8cf9f0ace35ac12993e30282006c3f880ff137e25ac9f085f70bea17c497c8a3b140e427c5468bd507da26544c7838b06d21e8c285890d179622e47438349068e14dc0a982bb1f151fc66b58f9f04a64f8c2b389e70be22a6c6068995121a1fc24f3d0f30036165c6b58f9f04a64f8c35a85670bca2b2c5468a6323aa0c6453c8db72a02083466b86470c924afcaa647f19ad6006c12985670bca370405e82ff1b6e267c17e82a7252217122b3c253003635ac7cf90f302824de47c285550b0e159c3f889710f9626544a0890d13ce17ac67485af1a6d279e5588aa1159a2b4480683ed0c6202f46c6865e92e32bd42f58ad48fe3083c3c1c5eb0369094e0a08d6b00361ad487982530f062aec55790c914c206c4312893117f6159c60b47838d6a05048798f9f1ad6006c12987830fe22b2c864858714e216bc0d88625126624c44868bfb0a5e))) (q (q (ReplayFast.packedGroup 6 0x17c45a78e23134a3b644ee8a4b142e17c462e866f128232946bd8561030a48122efc5f1132a263c6528e23179615843458c5d01c2177c0fc89fc9b13160c5f64d2f9dfa29342f28411261131e63b086a897e731140134afb86622bea5a9c437144129461cf800e8e774b74768873b243115963648564944b147c2918d79101e4d8c20792ab1df520a63098b52901f35e49748d888fbf504c21c8daa8acb19149d142cb817a28a2031c5eb1df900f623e92da8017191c00587671052067430c8a5109d236aa008c063257a1f7c36686b50d9e203c00885550aca38dc01e8327187a4b942c18ce91d022a7453b8a8b14c23a9c0ec838b00820c640d8942f0fdd08f6434810e80231f7c367823d17e60044407806325fe2a2a008ca2500c63aec3ef86cd0d6a203c7498ab5155e30f42cb82cb00220e2c6544a7d8836454c68e4a2580c61f7c366880f25fe2a724a3c30f061a289400a821686bb504c1ae406380c614ac4a382cb901e319497983330aca4af43ef86cf1cfe1f7417582cb09721e643b180f5200e1aea4a3c0630aca14ac3ef86cd101e3b1a031d2bd0fbe1b340318aa1155a251c52f8d2f0362189401e892f151229d65e58da2928f1f7c36692bd00c62a8455686b5047a1b3c75d880f1a5e2fcc5528aa30c5e29d44e28a891ebe38dc4d189a7153e3294711889f1cea22acadc82ef05da3792031c52b1d764af43ef86b5101e00f453e8063159e2b5c73589471c6e32a455f4947a57a00f45478ad70fbe1ad456786cf14f60fb42958ebb14ca0c64193853918ea07641b18bbd128e367a031c52b0fbe1ad4367823d101e31e40318327187a14e49729337039e072c5c485690f51018e63c852b14fa00f495e87df0d9a1ad436780631f0a3aaa763c5971879018e2958acb150e2ba453880630c5e0c9c4768539186a473263cc7df0d6a203c71b852b14fa00f495e86cd1f0a31e4755c52b1c3e24245e58ca11b46479253ec03d1d761f7c35a823d101e2b6457094cd14fa38dc6548ac094fb08f401e8a91257a2b343ef86cf14fa1ad4533804114fa299c18c83270a7207647554c95992a389a75dc7df0d6a4af4749823d0d9e0fec281880f1c6e0c9c29c92e527f64cda755cda3036250ba753c5eb15613a8e566850715653a4e40792fe9d23039457b4e8f94ea29e468e8a7e9cd70e2c54740bb817601fa731c801033a1ffa07ac00f0c321d945b2403b81ea00ea3efc80f1c211df63be8abc88cb0cc417e423d901e1b0439784650f861f7c3f08171054601ac25e84b91c2e08f458447f7847a0a82232c72f0d82203c3ce87c10fbe1f849808171200a01ac23282a71c2d0a863fb82a10ced13ae03f800f25c60fdc2754e5f8d863ba272eca810e1229f272ac3fd0cf5393e214858915fd18ee31d88bb038a1a2a725d131239e2e226fbc5fb1ebd082e39286412146082c5a84b178fc62c5c3f048ab91563d7a6f7cdf71bde32e665c800e9c77104471d4e4981ae4202722d2250b4d390e00c864526b138ee39f8fb285971f7c7e187e085430b2c15082ea90db18fc4364e2b85d61e5a70cc763001d379e06b912296a32d443f24bab92ca1c6a2decbb50e4a3e6c5d5800902e216f2068c0d100fd103639d840c99f733ec5844de188ae4f126eec4ed0c31372e2f58c489b6f106417d4dad8be203846d64da58c821c747dd4da183b201f2075c4e90336003a057c20d0d720c8c9a6935700360e146ad8af3267203ac0578a7105fa0d8c8b440c9821e044405080c88eb31d643ad800e98f314ac0138ad7065a2ba45658f8518f22b847068d39155931e619680ff14ae27a49c9841b00c2328c48b86c10f86203c38b8af480232af40138ae900222b2c7c28fe11c1a40a2008c32d1f96352463c80109b2335e47004d8f8f4e1bfc273870297371da45cd4d839b06191c3d485171af2248484b80789b131e9c290851f096b1bfc38284b50935360e19382fb05fa567c6c1835e8f7b1ef42bc4d83a12e35f628b83ac9af3148c290807e9adf0e5c8da4d6b926624c44868bfb00f746f403d87ce91b3131c46c4c9b873e0e740074bef8c2a003a369c6d317dd2f962f58e5c968f174401340d381a601fa48ac915168e01fa4d6cca5121a0fec58994e68cf30c9c91a80850332085c89841159e4e0bfc4d69235022a02bca558e5b2ab20ff433c49ad8c7e33b433b84bf245114962928be4924309e41af45278c82248438e8c9b186e1bf437f800f278226b42938b472b4e05bc77a43918e9a0e443f64d69a2121f2a6b1d54515e1355633b867503ea10140354d3d8c7e1ac469e42a9855207da69ed4b71a3d1ace35980808ddb191c25a915f0dd934ee3e58af49a5f17ac55646618cc2275268cc5270a4a01fa686c57f0af210c42cf4083833a34f2040c63f253101fe03f80830102003a376c6ed0d4534162a985510a2e1672680c5af27b104de09b85c899cf083435c8cae8ec31d846734cfd8bf62b52673c75f001d32be323912098df191c7b74bb3864a3f2a5b3c72f18d529068f68ba123e525e633487a892ef0c8c8628ed112f525861d083a31ec2003a493c8ad131d1b760238fdd01e638640c88e4a81bf1b7406f820d11ca2d9c0cc8310923b1fac16087ee920b17ec74945df86562a0214fc3a3001d08ee25f854a807b203c01e4233992a14c208bc90d1b81) (ReplayFast.packedGroup 6 0x11cc0d884f109ba4bf49c887891536430463886451a5a13ac2f29318967b06f43648b3d06564c1ca158e918b062a3454d85f115262a2420d81bd197a2a5438e864124ce19d26fcc1b1167d32f677e89a3194a388c2b08cbd1855377e94c8a291e4e08f6321807e837b06f4a1581bd1bf220347d381bd005e2a3c0088a991bf24bf45448a731526297418c81b100822cfc54685170b0608f42f28625126621a4087811101c202f45b5854e847b32b45bd85bb01c208f44ca4b3f8bce2cfc03041259bbe04947cd4b99994a388c2ad856118ce02ac74841bd97322a340088a9915262a6c6fc8a910c5e270451789fb037a163454485f10836352c868874d1afa3294711856118ce03840fc8b889afb265439489478be2268c92f90ec837b35f45cc8a8d15362a4c6fc85f1152206f4547850d064e19bc5448ca9226629f20dec2191bf22e64008833b064e32140de8f4d1d9a251a6becbed14e52e666fc858317da37e4548801115322a4c54d8d7d152a4304384862f0f96391c4ca85e51c462e649844d7d9afa37e65458027151e3cbc54d8df914ba17ac0d88625126624340df4df99bf20cb469c8ebf1c9537e67978a9b1526009c5458a8f15222a346fc8eaf15113cbe7978327101a3cf636687c29e5f2a440138a8f1516004454c880d15120fb42838a9317c214bc383870912122a5465088ad195a1d5c2f288010b4a479423c94731e5d3c2e2f38e0c9bf317ec706417782ee2a62616c5910f8d281619d802691f32a2431f8a910c8e2a543848a2f13f6192c324809f14e61fc454b8df9063625ac1f583e31e7e0dc44e14717928a2f646ed43e989b20adc42241779382141c29887cf02b614bc3e584ad145e0a5469a88710b4e028c09781770c4a24cc4988c29037e2a5c3d8831d0e2d06fe29585070a5e0f7c29889c1145e004454c87f1152606fc54483ed07d22a443609391152a23e48f290c914ba06c4312892f17963bf45e18a9a91f3141c48b8ca517f622c44998ed90f9e1f2c2d38625052a028c0bb938e837f141c0088a99088a270451787f1152606fc4848bd3121a22b449889951db2169431187cf0f96129c263829521f506fe00885070a5e1b3422288f9037e263c4cc88ad1cea169431184670786131c470c3f31e1613da0dfca911532141c29783df237a11144e08a2f13f61f3c3e5829502b61c1c25680590cea2384322864307e6016c04f8005037e430c50248f980222a64283852f237a14ac22289c1145e3e441f388f91a82482c3948d3510e223dc45e88b1126226840df928b282a17fc54d48bd8a0e169c2d288bd025e01d424148f99516141c4ca898f133224344568e75237a14bc1f683ef151230b42d385a50146054c2428623025e131c47c4c2d8bd6179c54d8a8d101a30b2797c6130c2a495a671cce303da0352791c0c51a2d3a063d8897f17f64f9c4884c4fa416313c69a901923521fb241dd5ad196220ea495c5f7125538ce2fb8e329c3b056c29b4e1597a61c5c8de4c6f8652162436e4b738c92192ca554b358b02472258fc4470a5d2bf606a87a894fb18bc53e405d80ba14c21f0c507008226544cc890d10d2223c73a91bd0a5e069c05e80c107c20bfc57b8afc940b008458f4671804219c2482c6371209159600c856490c718dc59a4523827e539228ecd1928d505360a68e148a371d5463744eb9af24122126c7671c3905367a08d1881ab146c0a6407f81aa01fa09cc13900fd04ce099807e827f04fc03f40f981f201fa065c0cb00fd033e067807e819b033403f4145828a01fa05cc0b900fd02ce059807e829b147403f40b1816201fa05bc0b700fd027e04f807e802f005c0a64149802e052200ac015029103f600a80fc811b093404686150c260264275408d849a023443184eb861e2814aac87a888c72a149998aaa811b0dec046824d010e0224231842d27d64d842758e8103e6085a231c089010e0dec046846301f2396c03f81f30866085c99288fc88c70dec043808d049a15e49a492352856167a1bdc24d176603cc6a483a307424e049ca934916ae085c1bd807e849b1e9c28b85231af214841268311061e3d6487b839b28264e548e184630afa2dcc5aa941a8afb10b42c4857c96e72dcc203867b0f0a20a2126cd790a2e03cc04641e783ce092c12686cb00953c0e28384a91d413bde04480850c323fe277acad50bce2b22777c1b114dd075e0f681d69dd32aec545934314c128365068d5900fd3b8e85c861b00fd3b1e502881d00fd30464e48fa1182104ee09d807e9977141465d87b09d77141460f403f82de3b442e780d5053600fa755c31103a648d2749c73f2a81392e0268b5a8f3717ec3cd91ec9c2b146c2eb8ed10e5a507c1378d8f0935379606d8c8c963f169c2d2815307862c7a6efc7e30bb23fda6bdd4c522ea52dc185934898ef009c19d802f14e22ab43e387c500222bd4577851918ee06c454386c10f0a0c640208ae1046e0ce46ef854e9a87036c0c64af995f255024fec02f03622a1c18c801115ea2bbc71680270a320c9c19c88670cde414c0209155022119be2c68caa8bbf19fc0178e2d166e009c0088bed0b0616442c690710bbe2bbc57a83310672252c4fe8d428bbf00bc622905308361d343a58741002238b4a238b3717e6086419d85df0e5219bc34589fd83f2392c70a8a0c8cdf)) (q (ReplayFast.packedGroup 6 0x261c4788bcb1862114c61187ef021e12ac7ba815782ae3eca3c1c7f10d4210dc2ba80fb1dbe35e4187831708721f24a7887b312fa2f2c3f785e511f2051c3c148f98f9253c42ba80fb061e0c5c3dece0b0f6515d635084390aea003c1cc87bd0d3226fa3dec6a10f9210e42ba800f0746117c05584450f7a08345e684ba8f7b1a843e484390aea003c1d1820f032a067407d838508be0c4435283170f4e3d440da85eb11f115d6350845f0e0e1f2410a83a1072e0b242ba89bf0d4a13ac3ca87a706221ef440849bf8f921ae44df86b529e126fe3e48ea308be1ecc4bf8bfb1eb915d635087c90742083c10a83850bca15d4188831711f31f24610901e8d43117c05584450f9236ac6bc8b531d4626fc1c28083144215fc2f286a117d21aa435a94f10f5e25f45e58c9f07420e5c1078f5f11f1327e2f287c9001e184c3f7820e97d31a84383845f1b5635e44df8a210afe020c3e482150d2602649ca84df0f262f363f888108d43117c6d58d79137e28842bf8083070a1f245a98ea31af61aac85786b5204a4e54a7881b50d42083a510cdab01f20c2c32486aa937f1f2480f87c908be2d4c7518e5d1b5635e40558a210f5e083c4c38c31137e15fc78f8c4696a71ae410686a8944302ac22f8dab1af21f2472e8ea30f6625f44c38c29179630c473a89bf0afe179476c891d1fa21fbc1c78fc31f6526fe07080f31a7e3e2a350d20f0f65117e3e4875d041e1fc4a78876108be3eb407d873f269a3a8c3d98e4112fa06d45e58be90fda1a846a8445f8fe21f243ae820f0e7e3744a7843058f9253c4103875f0112083c3d8897d17960c1446391750d46084c21a845e860b1f24a7882070f6225f46508bcb0112192c324830508bf26fc70543058c92192c3d3875f0f92083435484e9269a0384a8391f31ea206d2103c75f0f923a8c18e8207118e3e2c3249587269902ae3838f950d6e117c05580890ebe3e0c27e87970fe20c124dfc2eb05460a648c2835f070a05148f681b4860b1f24a788ea30f6225fc5fd8305041e0bac14c82a3227616ea182c7c90fce2042055cf9501561fc43e4842b0d6e28843ae820f29e22d4c7d6873f08be3a8c79b40ab9f2a1adc05583050ec253bc00743098f622f348cc43058d6e36a43e4845f1d461fc4a7883090f6225f45e583050a46382a182c38507460c1464f820e86131f243f894f10d6e36a41848b531f5a117c751830f070a06741d18195041e4a5c0da8d191d51143e3b080990d5102ae7ca841101560c245a98fad0f92117c75189bf0f9253c43d8897d1796328401681b5005e083c93e8c5c815710447ca8b531f5a1f2422f8ea31cba1fc4a7887b112fa261c6148bcb194230c473a802d003e06d4017820f0be232ec76c85610ab63f247ce803301561e7c28787150e26270c02c95991d710c265a98fad0f92117c7518309082237a480fc7f129e1402e9bc85191d5137a607087c90f62467c4be850d194206d42b0802f0be2083a184cb530f92117c75186b71b52402c01d864914421a9c39f875d061203847d687c9041e17c46f48c7b0f6206d4a78866f1fc1402e35b845f0ec23da43548b73061224d25a9c6b7086236a480580fb16a5402e3e486b7086236a46bc90271f1615fc2bd85e50b0e2f466ff94f088bf1c1c191815f841a4afc35b8ee119ae0664007876105922f440af845f0f2d401e3068609001d13863ca84e10ee93ffe56c870915c53fe63e48ea31a553f9e35a880d1ef61d74a988c030f260e8c26f92ee9fc31fc40134fc995b61c3c3888a4313aa1f2476c8059120e188c27b84c9160200b42b34b538ec22d4c07c44eb886e10e42754fc5865203cc66b4fc3a02a3eee66989329f6b17c43d8897d130e30a45e58e751db23f4480a87b112fa2f2c48e90ab1f673ecc56d871524093ece3888709237d3ebe30292549f5b2b143848ac09f4f2adc3848ab29f2b2a9c3848aa29d473e5418b8ea302322b7c542831b29e2006c69c8ae7009a2aac4438abb004e3c2c406820f16b6511c7c391769e172aec71b8ac91dea3832751cf95062e3974785831b29e2006c69c8b3715b201345518887004e2acc7518fa71c6e2b047cb930d1a393e9e56c8b37101a083c7168b5b1f43352c5604f0b9cba3e5418b8709063653c400d8d39009a2a9c7d083851e162adc443c0db0b22221c0c64f0b8e122b8c2958027036a3c2c406820f16b61e6c5624f0b9c6e3c2c5624fa195c62cdc8988bb303f22b1420d868b129630d45e98fa103b249c41538b7f22b62ada7d0c2ff1bca02f40138ab707f6407a7cacf951cba0c647c54f95950a0c645374f8b94d61c245334f838d6e13f43c94f7d932a263c6148bcb0f621fbc2f58ad29ec33d840c980149ec3541c0c981489ebb12dc2dd4d4d8c4618942558d4c9e9b322c3a591b29e931d2c5df4f458c020e3c3f74bfd8e9a2ff49dd4f41882200b206fc32b01bd002e7c1800a9dc7191c7714eb1865a3ac20dec7f103793cbe193830d171206648944e91864e084c1868b891a5b066407e4c718c3601fa5d3c5f72b8913ae07c80fb29b906fe1658530837b13ac0138a8f1516004454c81bd0d8238444068a9b0bd606fc4848bd3121a2f2c49889950fde2cf631283a90f9d13ae0de84eb064e1b046428e11101a3a42275cb3d037a016c2c68ba708061b1c52e804908ee) (q (ReplayFast.packedGroup 6 0x1cee39d8b991da2173c3eb81f516a20c045e6c67b1cd208f25ccc72f12f52bfe2f38fa923d103c6811858901e234f42bb4a51990615fa525c5871955290e0b08f60937f02e46cb49b385ae5242491ce631cda003a47cc7a913de470c0599335246517f612b835e8acf2cdc56c8e2d15463e84570445f86724a02213c76314a2200a0abc591065a1f1c69c86cf009a221a055c7c902ae3e5418294f101563abc7c540ab8f920c14a7880ab1f4e055c7ca820f8b1a15ba055c1571f2a1f2418294f1193a1f24213820f060a53c4055852b004e06d42838b371f5a17ec0d8862512620c9ca0444278f920c14a78880d02ae3e543668e10860b23e418243e18a1a17f4072855c860b159c22f84270f920f844bf8305041e00bc0da8cc91f1638544918fa688bf117c036806f00e23eca491c7c90156109c1f0897f17f60c14107802f036a055c7ca8b371992117c2ba8ff90b763eb44da836312464e84841869b097a05942f049238d324f543c0800e884f055c7ca88f91f16248c21389230f920c14107802f036a23e47c5832f02ae3e5402386d104220e6c1ae85bb09fa265423a8ca5082210b40168fac884f0cbc02386d1042227d435d800f061e13f4ac3842708e9248e3e48305041e00bc0da88f91f16055c7ca80470da2163c2c48fa71f5a25743d648f98f920c14107802f036a37fc2f687c9060a083c01781b50ace055c664845f063a06c46ff87b10bd2261c4c48fb31cea20b4037862b1b4e43ea442c32f1a85159e1b88bfe860b0c143d6897d179634844bf8bfb08be36ec34285668c030dc469543e19d461eba0abc1570f92083c1f094f10f5a25f45e586010d0b0e3c78e4601860a1f240ab820f12fa2f2c69080ab166e26145a78f4912fe2fec22f8567a4163eca0abc7c9005e06d422280ab07c253c459b8cc908be1eb44bf89870aea2fec73a8fad0f9e56fc1b881571f1638547d393a1210626340d2c4bd2475055e3e483e129e202ac3d689871cea30c44c28b4f12fe2f4c0ab8305166e117c18e81b10f6a37fc27985e50bda3ecc15f923f163e145c7d3415781561f241f094f1060a2cdc22f8503034a055c3d6897f130a261c5fd8b4f186239d42b3820f005e06d42838fa70b0a3e2c3da8dff0bd20c740d887cf0bca17b41b8923f1f660afe34582bf0d09159e0558b37060a1f241f094f10f5a26145a795ab12fa2f2c4bf8bfb1992117c7a48d210f9e0a541b88fb300da0e3cadd87ee834b02ac3e483e129e20c1459b8cc91f5a1eb420d850d130a30a40da88f1169e00bc9e895ab18aa1a2c10782bf1c5a3d246be41578a0602ac3e483e129e20c1459b845f034a06d42838fa70ace1ebc695898506c60dc41b48b4f02ae1f147c588850bca15dc208868b0d0a1cfc15f84d9263a3ecc300820e910b1f241f08bd08f8b0c948ad45678f920f84a78844501560c747c58fdd0ace420a0d2c7c907c253c40d28d2b063a22147c541a58f9200bc10783e129e20c14664845f052a0dc44428f8b063a1edc4c2897d169e2f2c0d28709149a47fc77e8a4323e1069618280ab0f920f84a788b37063a1edc4c28b4f1e9256ac4c4882d130e30c44be8bcb12fe332422f8a4b15b6206441d8bfd114e0e3c0d287ef22020eea3decef90f9d0f861f087c48acf447457f43e18f921ef40da85671f5a0c1466485830b163e9c7c581b1064e35ac31295bf0bca17ac2f4820f101a50ac7088e5d1d46248c1f085ba8f8b1f243de81b50ace3eb42228327187a2fb44068e5d1d4601341078b5b0bd626cc7c547bd8ace3eb405587c9005e009c28f820f0b061ef46c492210a9e397475192b1017a239c19387c5110a3e2c0d88041022221a44688933213618940de85e50f5231cc98483d700fd239e2c18c848f7b159c7d680ab004e160c38382371909159e182841b088a02ac59b87c9064e159c0da850d005a2cfc48b81b128123e2c7d38783910e048c02645678f92159c1938305083602ac59b8cc9005e009c19d820f1f1632f450b8a4b15b61c546a590d10e9a177c4a38e5d10262e640208d708acf17c42f385668aeb179c2ba46a18a0e50222bac97f12fa261c5fd8ca11cea1f3c14a85748d33184c5f74575916214342ae88e70c4a56fc45d85a702f202a469a833f271913ae3888efd23fe44bc526430581563ffa103c50d160d055e54a8709152102ae0ab8fad0f92081c10780ab060a3a8c3f88fb529e1117e389870f15b50c1610381571f5a117c05584450e0e1ae44638b530c923b5c21d87f10609081e0ab8fad08be1c1c3e4802f036a13ac1d183a10736003c7f394f10aea1ae45a9820708221ec46de897c8aeb1f2475187bc89d71c1c7f384eb0bca1f2401781b502ae3eb4a788dff1f160c949ab830f1d4603841d987b289d7117c403415788be1f242ba8157041e201c9ba8c4682af1a842ba815701f60c541068e5d0d32104422f80ab0fe203ec18a81f9061e0c5c38387c929e21ecc4c28c0b11e213ac5d98f8a89d7010411491fb08a5055e3c185750d4210e420880ab0f9240840078315061a0abc07084eb01e60c5c35a86b91f1653c472e80410f6630cc4c2897d130e23c45e58c3108a6043c83b84ab1602055a3c1c5750d4210e420880ab0f921e0c810800f062a0c3415780e109d603cc18b86b50d723e2ca788e5d00821ecc619898512fa) (ReplayFast.packedGroup 6 0x14c63a8a590f36293c0478a2b012202542d089130c4e24cc4988b3f121a2fec5199307146e1f3c6098b1299d3023c515879b149e0cac3cd8a4f011e28ac6748e578d9e2fda674cc750f36293c0478a2b146e009c51f95bf126624c4008890d17f6294c8de87cf017a0d8c2324c75811e28ac3cd8c45149d2eee3cd8bba81e335e421880f098a71e9c6bc81cb0ced004e3d3801297fb2e642a88405229a0c0252bc23d0aa128be09c806a9227179c2f88912944f314c08748d386461b2c6ef48878d8a377a3cdcfbb2b7d0e9e6c281e501a9023e0478a4f06361ebc63a89868127190438e90a30416549437e408f97fa01b4037805100e2013c029808f14b20864049809111a60c5c18c8a271a7228cc0268887146e009c51f83a70f9e26544cd8813105a0ee41c28bb327a10e9e18c8a27062e01b4037805100e2013c029808f14b208641b183a706d2361c5178cdd0736295c3cd8a3b1e3e072c6a448d3811e086446993c92a960d8c1b48385145e33766c391310396085c04482cd1af5234e4698c759cea56fa08ac327022a3212206c3f50a95023e3f88a4f063610340474bfd8022294a5ddc011149d023e04787f1149d023e18d8bbb017a023c04887ad130e2624618882d0222289c93b836327912eee18d87b1131220b48ab93c896bf0ffc2a9440d83b210343d747258e3a2ff2206cbbb20390fde81a8b5f081a1c9433a935307ee12c4a308ed110612d7ea4390a488871bfc3ca8443058a0baa5a6caf5288e395a57cd0e503f6319c26b842291db191c8bc477da3961892336c7cf0f960dc438988408bbf19b43678c850cda3114008877d0a5633a42c68aad0b2229c40d88ae915ea2cfc56b85191e3a19b4198804b0d9e3adc4fa85df18423bac3d4807f08ca465ca0d923a8bbf1df42c68aad15c219b4198852b19d22bbc2ef8af88efb1df42c3859314e21fc40138b5e8efb2ab4476877d0b2d23b607f858b11d91df655e866d0d7a2ba40138ad70efa004463a836319ba26544868e1f169a28a45704c758cda0cc463a8e9b15c13dd61ef85529ebb541c2bf4f5181f202ea7a3c62f15812c3e50d89e1161d2ca63208b28997b106c65e4bfd8c8e2ff27a1c02f14153cce6bc90269e3f35248ec8fca9e3b00bc336832b0d9e02bc01392b11a864c1c02591f49df307bc17f8ed79ab201fa75bc32b0282377c0134eaf8f6225fc5fd87cf1a2707cc6894ea99b362b2a748c14506bd39b618e8a70990f453417d8301062e02f4643451d9a3214747fa85c888df16242378477086201ca475c0d50b02420c86d854f1422012403f806b085223aa734c8df07e52e2e6718b991715398e06e8c049cbb17b42424e178846133c26a85a49c1f18d4705c2ed1139267e2a6854f133e10226f4c821107a21dc40d83c3200504de68c817102da04dc24c80ba9ba354eca5c830e82b305640ad8110819f033c2a74d538032193c6be44eb8e1e13aa63bc1f922792daeadc874d071a354a47acf33155d219e4e5808922e110066ed83df0c46475c86343f78c8240d439293530cea45c420083f70112272c6be466d90ce23d43638b6b0b1a100c4d8866d244e31f423b8e1709fe10625b5c86711ea0504013805b064e29c47a38b5f83623e145b58e0e93fb104423948f58fe22b84574862f10ce0c9c47a801115ea19bc6558abd0d2a009c2c994091f0a29c44f1c9311c4d23d61938a4b10cd23ae25c846e90cf23d45388aad10ce2b2c0d888eb02822ba459f8ad7064e009c28c866d175a31dc3608c7d022a35540fa866b047a55fa475c7f110ce278c5438ae111ea29c418c81b1155a01045658ae908362cfc56b83270a3223ac5c19541075a27f2475c86511d6044422880bd07be3d0a4f1cacb155a34044848ca10fe22ba40138b5e91eb223407f8867155a23b63f8801115ea2af45658a5713d22ba40138ad700c2385448b488d809a311a433ce4b11ea2af45568a710aaa2a1c52b89e91446004457a886715c216bc5b5885c90cf2a1c55680410d822dac4338dd901c21fc41938e432469217618c81b10082219c44688cf11da24c48288dd90222069c2288ffd0c4a028407484d509ea21744308819107e278c15e894296d7004457a8abd17a62fec60681bd26f22b5c3e78c13237923d65438aad14e201042c1851711ea15ec98480e10bca06c46ec88691f7d23d65438aad14e201042088dd107be1fc45b580e108a223d44378dd983620c640874dd18fe2145c2c1854f017a2a1c5568a7100820c9c6de8ae100222bd40d883190222219c19c83ad15dd36f636088e691f30c9c74888f89afb1bfc38184e7093535ee1ac8399072e003a6b8c0e501c62c3a6b5c089010a18646ec4d5f96660c526a8c96126ad27c64f890c69a870cb46164d3f80fe0bf269ec64b0c9201fc49a41a58a2e160c6af81a50a9d33268558ba11cf9327e324864b00fd320e49989a30bd60b845f781ad1fa52d2661a8bd316921972623c333110d30867758c2098732f04441838519062452610c5190f52186c48a81451ade17248ae800f27de3ada609c0bd06c601e25fec7550dfd2fbe7a28845235244525f4c2ff03ea304c17e4bd198724de25e0c5192b2a220c24887210b9a17245e08144979b46ac7b6879697333b441bf8b98847b191411e4b999da207d41808ed103ea176460285491799))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc4ce418f971244c41d180fc82ef0de48a38b16823f1b44236410d8e0a139425a4093819a03b408f4073839e033432181f6806f2a3c0bb8a8a806b0c143e5403381ba2c72018c093143600dc4fb831b0596024c50d803713ee0c6c0198093143600d401887af130a302c11381d91bc900de0398a13269a024c50d803708a627ca01bc093143603cc50387ad12fa328411440338126286c0398a13006200cc501818f13ee0d744f9831d0f6226144be898711e2328461886af021a02f41068a29269a283c07d803713fe1d84996435d86ba063c4fb8a0300e6284c4be8ca11f8a1aba01bc031006e411a1aec0930f5a286a165c2cb13e5063e50180931436180c0498a1b0636024c50d87b306ba288c22889fb130e30c44be8bcb07161fbc2f585e500e6284c10c8a0b0a3e15846a480f317660c9481382130afe4d240c7804d086e033408d4561806200cc40144518062261c618897d17960d74511803308a22ecc401445180e6284c1c283970732003c21c87611b5628846bc8a5086bb11444fb8093143618443d7845113ee0d745038073142615844ff898718621adc0398a13086200c40198da91e66200a2b0c45113ee1584308c0930636286a2b0ca0308a227dc0178a0b0a0e024c50d8073142600d401887b312fe2e445e981d90a5e0f7c1f691a5141d11460398a1306ba281c5cf8a03005e282c2838031006e27fc2b0852f121e23c4228456180e6284c1ef83ed1d2e283a1aec5551406024c50d86af1142261c3d88a03062e024c50d807314260c6c18e89f713e615849ab89ff264e18441ae45618aaa1abc48d88f100e6284c01880370ac21bdc8238a0e8ac3024c50d831b13ed08a601980370ac247a42f88f431445024e03987f1142501ce1148093006a00dc039862d0c6e18bc50b8a0f0e3a187c346873f0d8236943ca87c30fee1f02369c8010ffe508434c4073ab56187c507895111e601cc5038229012600c401b86dd0da60cc44ff8bf5208e280a36ec2292b56187c507894b186a024c0398a070cfe0c9c61e86dd17ea161c0ec8a0316fe27fa30fc953112a01cc5038229012619fc01a80311de627dc30f822703b21b7671b832717ea14e230fc09304520c5c5db42298c3e27cc50d8229144601cc50386dd062e0c6c4fb80f317662ddc1cd835d0d3227ec5aa8919143d1b7650d8073140e08a451180930f6226145a795ab0c6e37bc50b461f9436114e18e82cb806200cc0d88a26845308a416589ff012600d401880370f5a26144788b4f08a630ac633868d09e2285c507873f0e3a1b143c942cb80e6281c165861f1af21a3c114c22913ed1a3e19493be8c3f0b2c0398a070b1208a44fb83290db908a618d8228859727cc16589f7063e08a60498035006200dc3d98985181623c45a782291856319c34682db142e283c39f871d0f2a1e6436189ff09e2114a165c9f31b16261c618831d006a00c401980371d6604341658a0e84171cc47984093944a287c405868f143628cc4fb8073140e289450f861f141e28ac01a8031006e288c04989fb06f21ebc4c28b91169e0764615820b142d024e511861f141e01cc5038a25143e00dc19b838b27ea285c3208bad07ee35e43bd81ed012528ce0398a070c3e283c5128a1f03e6320451989f306f227ec1b18a29017a1a3c51580310066043443488d11b3e202c5114a3394520c8c9df8d791d960332515ca1b062e0c7418d89f313ee4efc51480cd0c862d9a30fc68f143600d401b861e944b1a3c50d8035006e187c3e4868f143601cc5038a0f144a0c5c18e89f306f62042512c68f143601cc5038035006e28ac3d789851a562d3c1b495ab0d1a27ec31686370e7e4c745a587a9142e184c5124a2b8d1e42fa489c581219d1a3e4068a231226283c01a80370d1e1d0450b8c670022287c511894b169e2fec4d28a2b181a27ea515c073140e28ac6bc851f206e17ac5054a2b80e6281c33f861b0f5219345158a0b0bd61fbc1c280f9181d28ae0138c39028a01fc4d5c5cd2a724ac2347c011143e18bc33f8035006e1a3c4a58b4f134a3a1c3f687eb037a0e142f58a0b004e35845e08a169227244c4068a22922701cc503867f1226282c013858313561eec47749ab80e6239c50349138d8217ac1938073140e00d47938d7925ee2eb450b48f9811a5172401cdd913e51e6e0f980090cf901ce0398a0b0a1a00d401989ab006e1e6c50f85e70ac6245c48d8bfb11622d3c633868b0c6e055602787cb0f9e16942d38295094e05548fe479b8f36004450d479b8f3601ce0198037005e288c0398a1b0be23b6a039c67f004e00bc51180730be2200c65289331a86389c4f94803805e288c2f88033006e1582039c035006600dc4018a0f18ce25444508073141600bc51185f10ac101ce0398a1b0d9a27fc01b80351006283c633895111420182401c0730d82286a039c67f0f5601cc3cdca0b0a1a24fc87e40cf8c8a190c067448f8d6e33c41648c0281eb0c9c3d388f9189a48d2061cd19027602ea04ac20d26ae0c8c9a68d5b16e60bf2048c8b12225023e13c8271027e04d4247806a80e3021c6bd406f80222b4a036ccfd1591014e47f848280a3200c3ff839f0ec603d2027c79b149e31d40278a3f004e33a451d808f1456244c7ce893310264c1c061404f9776294c6748a3b00da01bc0288071009e) (ReplayFast.packedGroup 6 0x2fbc51186850fda1d343fb40b78d2e1c54317822503620fb47198e27202602dc29b852f01820314284865d10421fdc1c6874d03fe49b43f640b7921224345e58995143e288c60d407d9d0a01f440685de80fb0504360807d04a2432405b42518d82350c03e40b78fce3ff456a825100fa1b0405b8abf18ba268c6528f8507f6016c5dd40b7870a0cb46a18cb315620c3c55f80e12076245c49686450c7e4eca03ec14100fa299436081b104a229ec18c8acf14f61f9c3d589d1064e32145fb8f27246a264455f8f8501c2010420d810f13ee219203ec7e70d82094455887f1159e095403e81ed064e19e4714923522522afc7c280e1016e2eb46778ad080fb094453d8a6506323ff40d88ad50fe22b3c12a81d90d8227445508e4300820c9c642923500fa165c0708569132a268c0878bad24161f2c4358ad1169e0b1e9db84ea84ab1b0408a82519ffa2b543648be71bbe159419881f30d06012c1288255058e1fc46d291f5159e523c5688a291902190c3a0909701a20d8c1c18655070a51d2341c1f31bbe2ac45f38aa10d923ff456a87e713a2434c0a08abf07f62b3c7c2841b1a3a32a46538da50d0632941c68ad10e22251a6efc6c91bbd2f9e19a8a650d923ff456a87e7066238a45f38f8506c637f27ffc0b717593a163608e109bfb06c47284427837a506421387fe89db0e6c40084ed289e3a140cd81971bf93ff63d5806e91971f0c4654ff98112021430c4ff38182270a7f5c16f07020bf27f4d49510053f96a0693da9fa722c448b417f82fe00f2620d0b5218606b2588d04516222ec435b875f1881241620d89049f9306c418c8dd9268e04427e2c25f04ba00f27e1cae714d250c453f4fbf973a200a7ddd21f181d3ed607c923496cb01fc33c9128897720345b284bb09be0a927d9c27915f9223669c888c978f2f1c2414fab91ee19727d4c0dd1f4f2c743f24fa381aa154229fc53f01a93e8630993d49f3b145c86c4e2b81121d8c7154f998fee3fca22ac06908a93e560f9919a9f1722c42d34f4783ca474a7a1c39b2a46317a798c07f0a993bb63238eec9e3b036c700832526520352788c1cb05fd3bb63b487048d3f192c32480f90f4e06540cb83150d3e15fa090c0db065e163c023905b255e0482775c5d70e6a0ffc4de4dd38bca17ac6e98ad2978f22fc40c401381aa145c10980128a032c248028bc70a01342e2028d0a97d3145c06d83250b0a2fa276dc5a115923bd467f802d0eba3a5e20888fc9bbf0c8c6ef429f87420a7a443c323110d39663d392c901a9385617c867a9bd32a1c6d18a729b7333443b08f55001d366636190609ae357042bc4d5587760a344614d4d8b1e154a69ace3f151d14760a2851c9a5b190c32280cc9a133424007420b83e60c8c105922e9a171cc433e49dd93d227643a089dc8557137c3cb41379a1604dc28c84410932193485892b104e2529415591729a1704dc00c8143010a34261cc947499fb3454678c0ab0f9504de0a1813728ce0e648a2414795e62b849dd8ae8826f051c28c819d033653b409b90b0828f14640438147033a53b40a183610a460744796851902864ec42a8819b033a0bd41894ce995e235cc56e413782860d6c8a28491081e04dc0354ca396ae2eb42914c838c8619147484b6786220c3c0fc8b66849309e41244c7583d207bc19295872469313e388870f0cb930e656394ff0bce00bc5694c13835e06a4921865c97df1ca4905865c880339d42004bd5a7222bb2029c05900a52f0640d880297772b3c68e8aa0976f0be417a8254973f3c4455a4b779e8e2b0a5b3c38524dd2d06410865c8cdb1fdc32e404f809e19b2587c04f161d2c9602791fc806300c40278de8961b00c40278d7090bb013c018885c89d7013c2754af78062013c6a64a538062013c5f74a51809e00c4641403d809e00c401e43e9809e00c41f44947809e00c44a3483b809e00c441d4a4f809e3852522c031009e313a089c04f02251056018804f082919c6018804f0ce128fe018804f17a928f6018804f22c128ee027935c845b013c1164167809e059a51bc04f1fc928ce01890429457013c0188e58944f00c48b74a25806236e2511c031009e406250fc04f006256ea50dc04f0062342a50bc031009e3e8a509c03122d9283e018804f2351282e0278f98940f00c40278eec9187013c4614a03809e00c488c49ff8062013c68449fb80623fa24fbc04f006245924f9c0312429270e018804f1385275e027803113ad27c60188a449377013c01889ba933b013c51e490f809e2d02422c031207121060188fea907f013c0189016907b013c0188faa904700c40279032800f00c4003481f8062207a40bc031102d206e018881a904300c459248198062013c58648038062013c6cc47f7809e00c442247c38062013c41147c18062013c41f40778062013c03b46f7809e208236ec04f1081016602780588d5f013c41e468d809e206232ec04f1a69187e0278af68c233894aa046038d82158663e8d54896b013c0188ca70bf61fbc77e891d1e8a208c47f84b51946431c4f8891707ce2f5225ac04f006218bc2fd841f044a120c6b485a50e2a228c4cc901888db106c65142f180620bc2229c9411779114671a8adf157604640d9865c86bb28d42598d52860b1e649b682ea85970c44696830c84532b5456f8abb0a0e)) (q (ReplayFast.packedGroup 6 0x3bbc6318af48677283c32e414196023e62091d3dd00fd016e0918eb115ce12ec196801b15ea0cec06d8de500de27bc0e58d49171244c4564806d01c20e1428692bb134632942b1866f2b15006e00d8ac900b62aac25d8af527c622340a0851911262b9c5d68aed288e3ad2449c14111263bbc25d801b27c62bd431f8bd1037a246e6478f5e8283224c777801b1592016c55584bb27c62bd40378b3f0c4a050457348938d82350c446c7f10976006ca468abb1592016c55593e315ea2b9c0138e131952329c0378917194a0e2c1c7838d08da22c449988190b4e21cc7ec91a08d8f18fca804141926624bc6528bcb1e3638ec8cc40df8142059a00dc1410d82432453786c11dde006c473802680371b0425d897100362a1418c805b155601047138933022a0c9c6d0401b8d8212ec75f8a6f01be0cac5fb8abb004e006c4b885071c4e24cc0dfc90d037d016e02d86c7064e38a202dc14100b62b9c56484bb15ea3bbc446858d004e2aec5918933125e24345e58ddb274e0f7c5ea488d8d8e3212437ca29246912ee25d8bc28edb2ccc18744bb8d9a12ea14ec1cb042d09ee3d3802f1b0e0bfc0b6941b04f60e0c914876d053a378c38147c787363dfa25dd42b10de2aac3e38ac9005e01f42868ef5111a2b9c67f891b169e513c25d873f0eae549a446c75d2a623fe425d486f95561f1c564802f00fa143477a880d0d9e1b0435a8a8515be2b9c67f8a7d123e07e443783271712038442e8a6f20ea3c2a42ec0411bb11f1e40687c70ec61d9434c82828f8f203441489228f77203460145218c8614843d443cd8c860f3433a47b98e6232d2028c23700a220347c2476b82c63d821abc36306d201e40de839b18be290c607423786ae08dc44687f1082b009c28c947a846f0d5c42e802f0bbe08dc0de838b06d217943f892d1004e4f7c6a186370e8247fc4d189a11c462fec6b993e1064e26c479392f9246a19e462a912927ea43949db89cd013e17dc20a435797e60cac3e4802f0d9e177c11b81bd0716179428c8893260e012c1ab861b0f52190432694c923ea26dc03f838318a10d5e446802f0bbe0d5c62293de86af1b3c01785df23fe26846b08eb727c108de01785df00a217949bc81370a32264444687a9046e1dec3b08d4306ae1dac6e3832b28de074c18784e7070a172c60e8145131e190c4f1476b8bca01449bc8991046e1dec6a18357026e1d8428c87a9064e3aaa1abd3790a3204dc10e91290b96139c8054237a6f214643d48051132204dc1ab876b0f721eec3c282370d6a153c7558157222d1dae19393791a8626441ab85190f521f1c3b581d305951dae28c85e50ed6340c2e5946709661514a9c476b843a0514324923486af4de428c87a9111a04dc01785df0bca1b3c1958893260e51bc025876b043a335c187838506a60d5c60e8c83131e278e6a093e08ed714642e5946709b61daa4c8c519026e179498787590c361c8c13895df128f1c040a284971ade003a028c0511c2124b63fb8c4e90bb217453c488d958a21762f885e70bbe00bc03e405180a2177c2f88f850bca1ad436686c115864b440138ac110ba4a1456240518bca00bc03e85e70bda17a402881bd0d6a1b3436786c1195a2b0c54f8a79009a2b046788fad0d2e26544cd8aaf10d220b46238a63110b01044b9845f1f9101462f2805090bb04dc28c930f0c361d6439182712bbe1c047488f73283920162198ef084db175c76885cf25be4b1413640cf88063a7c3d380ce8d07175c76885cf04de354a2c3c3290acb561c18844ed808e0cbc7248884891f1b74454445f90be200a213c5eb0bca3e1c5588fdf14c90cd61b78da71e7d02de35b875d091e0a9203ec7f1159e01f4566801115aa01bc40680b714f6274419a86cd1542109c0de8c3d08be29942768abf0b062ac41f68c0d17f62172276c1b106320da46068e510f7a26542f283851c463a4c402445f884e06f405b83350d9a0134550806f00222b5403e8acd101a311c71b8ab1157e0fb47d844278fe201bc200c80d066e13b42134335978601ba12ac1631add03d617e82fb2b3e0d7c038909702c200540a480cc80df006c55880b700de2994199888c80df177c3d5806f15aa03d40de80b714f60c648ea40f58bbe1eac0378ad500fa006c55880b70fe22b3c12a8ad1064e0eb433780f484ab01f49428acc81eb140c28b90d501aa2afc81b8ba11775006e07a8ffd15aa095453285df016e29ec18c81b123aa06f4193801b064e02dc53d8a65063201f4566852b159e14e422f8ad11b060d8c1ba87bd24e23a9212ac0b7065a32cc3668e4a81eb2afc7c280f5154201f45668e0d0fe22b3a128c90d194a100207acabf0a56177c05b807d159a27443f88acf1ffa2b5450593a70a7a31743668ad10e7e0e147358f7f190a0eb42c980f4844b06ec41040b7816e2ac46c48dc3016e2ac49838aa1066201f45668abf00221b3c4068c4515aa30b42ef8f85159e29940d8841b21f2189472881bd12660d8c711807918ee319a05bcdc3044a203436780b714ca01f456682511542432455f8f851c19094605b833514c902de05b8ffd15a902dea1580b7044b311456740b7816e2a8461285871f0a14ac1fd833100fa2b34317940913c502de03e8acd13a250ac62285df159e18bc34b82250e2a02dc4998931125e388c5fd8bcb1e9a) (q (ReplayFast.packedGroup 6 0xd82517d5b31af9023e13b8271011e003c2459151145d3116389868c980f140c72783fa82b31ec44c38c3102b234aa4e9c0d5180e2f62415c07d15a620ac18d8a7a905720ac56681f300fa2b4c4d78c80905701f4569882b156227443d6897f130e30d45e98bfb1cea1ca473d87130f9e0c5c1b18371075e274c02c83ed120e1df24e9c52f0a6e02f44e98fee905701f456983170f5a25fc5fd831d105629925b1c62f1e9a20ea276c58f09da048254fca9f14512d663b583588ffb4b045584305901639fc5aa8699060a20046ee807d15a61aec6ff8a64860b01f4569880b1cfe2d5434c8abf053e1ff426f939718ca2ac49798b63159a37fc53283250fba1e4c18286d11d8a49325aacb5916aa0a7a612c9d10526197403e8ad30cae1ec44bf8bd3108214ba610c07d0f622b4a60dcae9005e2b3a5f9c7b112fa307c740866c97c718fc3d486b117c52fbe06a8e0097cf0c2c6ad4be3880603540f68cec97b303547984bd599c62ff42a3823d0cf50e5603b839480b722ec177805a925b069c4964bd18e0e1c9c79f80dd22ad2f363178c67057e3fa232cc3e30cb12f0e3cf862d17f622c491b40cf8b1e033a5c5c40517152ed614f8ba1a84a2d521cec39f073a003c3b1871f16aa139438083510fc12dee43986cc905320a4756800f0d324a1a5b1c72f10023f3c362830496bb38bc3ae8c0316a613a414f4177a5e600bc5da8379165e2c5c3ee817728820cbcacf4b478f961f3c9058295095a2c9259fc925132a3312591c63f0e4a1d545e64b2197662aba580c0ed0afd188627a862102260eda0dfc1bf13452a9603b88a8953f035c6968b74922b220c48a4a4388f6169251fcc6f0d1e35e2495c9871cea25f45e5892a9443386c8dd8b1a93c7160482f49c5835e39424dbc94b134234ba2b1c1370a32186c3ac8c211ab22d1c2b192b093632e8478d49ad9e8a17fc3fb4991903623ea4b8c5fb0c5e2e0c65088ad13ee56e4ae98e7d0b4a107c5e340b5a93e02d249ac64b0c92033449a49538dfe3db43cc495187da3d3a4a3c5fb179622b460f81b30b4e21cc097491f804a008429a459390aa200a1d4c061149e245a1abc593065a0d5c7cf83a88b270d5c1d48593123e248e9ba8698923f0ea41ab8be30b2522363ef84391af21ad6510857e8b270d5c1d485930f961c1c7f345938a5601444cc8e750c4613c41ab83a9101a1ad471e942b016e165a1abc3a9101a0c9c44683570a56247c79e859686af0ea42c9802f06ad164e48f8593124627144468a9f154a03fc02883a9005e01f4283852b1982100455181bd0c5e2fe448b90c7083e1f3c4ca898f135a22b4707906b216a28cc6b24923923e164c4468051075214ac491894719823c549204947875210041b481bc92470ea4017807d1c3e24344ca8401181a06f2178ca1705e1247e1d48905901a30f2446c3a9101a223244ac019087922361d4944f105232e21d4c5df111a01f419388950bd612ec3f787eb123a3d1439f89051262189480a83a910061f3c42a8892920b17ac2838bfb116250243e58cf10b4a18b490e4895864e1fc428386c1112a26845b1862d281122562f590f9037a1fbc48e8f45070a22541b187cf1332224c73a8851202a1fda44ace9b19b9224e2838995131e266448688ad1cea14c42d38e271fb2028c063488d8a563f82366c0a302a604ba25dc9a31342269c4868e75172e094631281b1149d04066bc8bac80df2f2c456919480db004400d405b92aa227437286e705da11fc23d825d1681006e3f8805b157612ec013806f0a0e01b4366801b15be2bd44b88251159222340808b2100bd094664e806c8203269c73a89a300da016c55d82510c4a164c0808a6e911b245c6528bd31346376c29883e7147d09464d18251134d1af61f78dda8adf268445889a3121a14c40a985a683673d1448e881880db01b402681b30ade2aac02d8abb00362b7c25d87f115ce2d6c4b88e0d159101b60368b5d15ce06cc2b78aab00b62aec00d8adf097625c47068ebf159108a6102824883671fc41938aab00b62aec25d856f00de141c00d81b315be2bd4573862f1692245c498894b24b62b24114945d1cb6470c0fc8c67082215fc2f284519dde1892114c56f00b62b9c00d8adf0c5e08a2036c01b023215bc02d8abb155612ec57a8451159201b43f88ae7288e364a228c451150a15bc00d811900b61af475f888d04530764114488d8656474c6c3816d2386078c31cd2331b2d114602d821908a20764193863915921fc472585388c732bb402d8abb097615bc037850715562bd448287f115cd114600d8adf155612ec2b78aed00b601bc228894517b2163670f8aba8adf016c7f045639e5209c44a342279e5e458a02dc05b14de158c56485831dde2fb454283190ade2aac2c6804103f218e44a88953186222540888227017a0c9c6c646398b0612ec5f687f115ce006c56f851715ea49741d694468adf160c2b7458d8ac62b242c184bb17da2a1402d8a6f155601042c685e512e24c245bd80e11bb221ac5a784110fe2006c25d84151699163602d84bb1dde2bd4647920d0fdd158e3f88ae70036158c2c684bb15ea17c42aa958b00b629bc0d8888d03f218e48258950911b2e2489883851b59158e25d8af50be215543f88ae700b629bc4f28bed150a158c49789f70ade562a2b1c05b0976) (ReplayFast.packedGroup 6 0x2f431787ad1b8a03344bf8aa1180e4842214c3e71465022e0868ab100fa2b4c3d8897f17a630d40008ad506c603fc56b89d10852022c2508f9107de1e7c2858537018e214442081bb08e62a84692852d8e0e2cba239cab100fa2b4c3d8897f07f6140c61a8c0701da321c81181d9177a2b3a214c9871cea25fc5e9836315620d9c0ad8fd9151e14c429b80570bca140c1f6927f154216243c08577085a003a045c10d156201f456987b112fa25fc000836301fe2b5c4e881b507da0f9c550808b11861abc32e8b9d085214b47078a33085f18bc610442995422ac403e8ad30f6226145a7897f17a627442988dc100ae140c42081bb180e03340769445204629ec57c8ace81170434558807d15a61ec44bf8bd3186a000456a836315ae0d9414a8a8f085202f404587fc88532a3c142865323825114acf927114f607dc69a898b039e508c5678771085e1aaa0dacbd3186a14bc29b879f0a16031c42b86f705220a5432f400181fe01f45698ab113a220ac3d8836f06e225fc5e98bfb0f961c4c3578855000214bc049d0870a6d000607f882b00fa2b4c3d8897f17f61f2c0da8a7b065e0dbc4e883710e26016448386af10aa19744c38e7517a60f7c1f683e715421df402386d1034219c40dd8001018e2c4c2c48093085211ca338cbfb0f961c4c420917b0ce2345a0dac36f13a20dc43898059120e1abc41a807d15a620ac3d889871cea2614605897f17a630d402181db1849010e80d877d00860ec4115410d80fa2b4c329835d19722b54415810d12161ebc4bf8c3517f62f6406d8ced06c606d41808acf03b207dc5de84551aed33b603e8ad319722b544158d2a97b301f45698cb915aa29945ec8bfe998b33d403f4bd999722b5403e8ad31056242c53d87af12fe2fec29589d106e206d456787af131220b40d88335130e39d46188c15078218ac3578059099621544838bd909ed242e65c8ad5105614ac03e8ad313a23314567862f0e4e25fc4c2898717f62d3c6188e751a821f2c3e787290e260d8c1b886af0cba016442a890b120e337453281b11bfe0324315877d0996112c15f875118d9337606d9444998b027456b41b586ba32e456a8653167233c2086c653197204340da8ad5105601f46da8ad286bb0d7406a4cb9a72e2b5a3fec39d0ffa18c45684cad8c863952240c99109011ff603e8ad3101620a455f8f0d0ff90e763ab880b073a2002610c09d159d2f46568863715ae17d456887410fda40043758a4d281a0af41e28481117e267259dc08f16751bee327864d0df613942718f5d06bd10967df842494571c3c6da496b83121fda2a0cd7904f2363a207d13b263a09dc34c435d80fa2b4c1ae8ad510561ec44bf8bfb021a1e9c67887cb0f9e1c1c1b18dd503da150433d435d80fa2b4c4da8503021a2b449cb8ad721aa103c4be835c881f2f2c65093a70fde1574567838501c23b7a136c5d904d90d761ae87b0821b103c086435d80fa2b4c18d831d14f60e9c532410d95aa20ac03e8ad3021a4234547410d86ba0e6c0864727905630821aec07d15a63354086838515ae01f45698c5d136a186a086c10d1a6601f4569835d159a25ac567840f15aa20ac3d7897d179625fc5fd89d115ae56b46dd861b136a435462e903714562a3a207c40f0e4e435430d4727941225f45e58727081e2b5c327871f1bae1bfa504c07d0f5a2b4a393c40f04f207341378a8f1da22b5c295807d15a61c7c3f283630e4e0c5c18e82ff01b62992393c07d15a61ebc4be8989179620b47af8d9f084d103e405812486bb0434327807d15a60d740f68a0915aa20ac5e8836ba3b619da1aec64f06d62a3c13c8efb081e058c393835d18dd0dae56b836b15aa282638e868303da20c420290a286d720ac03e8ad3066e193c3d7897d1796263455f8e6b18b909d61b5883a823b058c00a410d821a1d5c30b85170c3504363278019021a07347bf811d09ca1bf413a880114122c543ec92ea94131c1c547807d15a62b544158a0884eb263430b411d8c9e006408681d104ea25ac567811d03360c524b5c09d12d60e1403e8ad315ae193c65687b112fa2f2c65087a90a0626d486a855b0fe6104439f8daa995b01f4569831704261ea41888503136a4354070893f0ab925ae3278edf04260384186831700fa2b4c3d48503136a43548874767832e51a204eccb9151e0e6c03e8ad3013a248c6568ad510561ec44be8ca1157e17943b38ab1201237fc070927b14c91d9e65c8a8f073625ac56886470ece3dfc506496b99722a3c03e8ad3013a32b456a882b0f6225fc5fd8cc1159a35cc4b5836303b23cb49668c5e998318fc3d48be30d5a004a65cc07d15a632b456a8cb590564232659c80b180532b604e8bdf8bca0c122b2ccad0ac9027603e8ad3013a083453d831b1c5e01f45698bdf04822a3c5fd8c0d15a902761208a8f0eba38bc25b8ad5159a20ac1b48c2112fe2fec6b989db15a21c1c04e8a3109c60932656c649270e10d43554b9b8c8e2ce46bc821304f22e6c6bd4c8f830a06248044c8baaca2912641c0ab13b531de07d857e98df48b4202867b03da0be47d14bd9808203225ddc6311afd187e1bc8094881b03542068bd88a232a8403e8ad321ba27445678bbb1dba106c645879f0a22038434581f90c3e0c4c1918a7a98c70c9460c9097238131466bd876b8ed6)))) (q (q (ReplayFast.packedGroup 6 0x42148a8f18320a343f5873f021a08741c28429151e306469a8379000203d418a83231e0e0b3410b8373212e327c1ae87a886e730648e084692b3e09f431f8b3a821b015c1c28429151e306469a83790116000407a8323021a47040e6959f1af238045d68acf1dfa2b42086c379212e47dc1ae80871e5a03ec3d4810d0afe327c41b428d9796015c1c28429151e306469a8379011600043f385e51f0a03d4191828d18c647041ae80dd23ee04343d48f61010e1a7c3c3428d9f0a095c4aa8b8317960734acf8d791c022eb45e88ace821b425c8fb835d1a3503d617e830f212e064c8fb405781161a140008a6508521fbc3f68c2301ea015c56a40f5836201f4569831d011627443d88d2b1efa261c4c4836f1cea20b41dd82b700e7287c5c787ca80af06c403e8ad3063a1f243d88987131230c473a882d07760edc15b83e9051a2294460890106e601540ad862b24ca13da000c07d15a601cc56a832508522a3c000948b0942194c02b8a7b0636022c4e88c971b6a1ec44958abf12fe25f44c3898917662fec5e58e75105a0e149059015128629145924073864a10a45478001291601a403e8ad300ae29ec18d83790e722e2c08682fd12f62ac40f68073017a1ee468b86ad1e3e0fea000c057064a10a4547800106f21f1407a400180ae01f45698acd0f5a25f45e5897f17f630d419280ff08522a3c0458ad5000214ac06d842724e627bc81b8ad080af0c9407f808b00fa2b4c31081f3159a015c56a882b0f6225fc4c2897d17f62d3c5e58ca10d0a000429584ed084e1fbc1c28bb31dc2144455f400180022b5202bc62103e62b341928429151e0de417e87c5017a2ac4504897f17a614dc02b83ed147e2a82310c32508522a3c310899518521c9c56a866586f23202310c62105f5000600087ce8c4310a4547836306f21f3c56a442981161f9c03e8ad308520c6c18e8a7b14ca28244c2897d169e2f2c7af85e51f0a03cc6a4868f1af215fc9a681f90c422eb42088acf18562b42310cacd0fce26144be8b4f17963d7c2f28f8501e635246bc857f269a07e42088c67159d13d68a68de716e110a603e8ad308522b54045838b066e1f9c4e8862115621ec44bf897d130e26244958bd3115e2f2c73a882d1d0e3d7c39f8f850cca13d453283251a9219ac0d7883900ce01a425089f907620ed41b1836505fa19746968a0f25122b421d8c38b13e60ec4439868d050e425241cc325229a379c6db466b876e0eec315836306ca0d9c1f482fd0cba02f4254853689eb1cfc1c589d10362367c1dd862b06ca0d9c16d83e909e2197427a872f15421b0c3cb466580fa2b4c04586210f6225f45e58f5f1d0e262441689871cea24ac4bf8ab10716274456686650362367c1dd836506ce0fa432e83ef171e20e2332cacd01161f9c03e8ad30f6225f45e58f5f1f0a17941c58e8708522b5453280f31a921994192866b159e20d610989ef1af23004066466b864a1f9c7c28d4901e61cfc33f91ff1e3e3aac56881d1165919966a481f901e601f4569868f269a35e45678c891d6518862148ad500fa2b4c045838b0fce14ac3d8897d130e26244958bcb1cea20b47438f5f18ba308c7c28665159a109c3f3897d17963d7c7c285e51d0e262441689871cea0e2c4e881b11b3e0eec315836506ce0adc1f488190cba18841e090a68ccb01f456989d11732278c9d08aa114ca06c43da83bb0c420adc40c442980fa32d4569408b88522b54393897f17f630340458acd08522b5456b872712fe2fec03e8ad3151e0e6c3328a650cd61f3c6ff83630bca44ec62f931d1a66425c2348dd51da519ae547866514ca2b5c1cd808b159a10a456a872712fe2fec03e8ad306ba1ea411e84690f9e37fc1b185e524fe3c12332cad708522b54393897f17f637ec04e452d847a19ac33245218f4e2e642028a5688e7191431f8d2d2b0e0c94437442f97660a7c07986130af90c162909506821b0de418080d71a5a30145a8867a8117043403e8ad3011629946c589871cea25fc5fd865315ae2b546068e2719e22a3c2f28f34821b01f4569808b14ca362c4c4882d03620c7456b810d06c60edc1c28ce10609043656b852d021a2b5c03e8ad310162cbc9798b170e3e510456881d91b010276192839b1bce317c7b0830e8117022c03e8ad3013a20bc56a842988e62b5a04ecad7085210bc04e44298e0e12843898ad5229a2cba04ecad7021a2ac4045807d15a61eb44bf8989105a10a404e83fb0a161e8c45789d10ffa0edc70d8c1306922a3c1cd8bb28ffb0e145d9409d8852043403e8ad315621eb44c4882d12fa32844c28b4f12fe2f4c045809d15ad1e0651e8ea0813b01f45698f9113a202741928acf0f022afc6a48bb303f20e1414f93bb076e0ed470d84c5035206bc15b866c8f030274567807d15a63e444e88ba30ce21e041c2830f061a03840fc9009277617947804781876a386c8c1865d0fee474415b93ba8ce306a464783b688e72f7c5aa4429821a01f45698ab10f5a261c73a897d130a2d3c4bf8bd301fe2b5c4e8831710560c6c56a8a7b013a2b3c31784731f2214bc29888bb07da42740528379151e10a44288901018e06bc3be44738a060fec6a480f303f208249ca8b030afd10a65a48e0f0851022e03e8ad3021a2ac456b836301160c6c53d809d1902511456781d903ca) (ReplayFast.packedGroup 6 0x177c193803b00a252644d089a31c4626a4416951f048a06f47e18741049e009c7f2833903f2159c5c491311e5e055c08a821d282201e45999293283612742e342458d820ce49fb420f841e0c9c1d641a7807606f43f8827b004e000412284010022006c1ab8331156a29840d38369036250ac72885eb0bbd1006193827b048a0eb6008801b14960cc61ab803b037a30344cc8e7514c206c4028862484f7083c0088331048a1fc401d840128560c9ca5783ad044e063c0e5827a88030cc420a8dc308010cc620a87f117ea0cc41a944158fe20c9c20a8e5706a5105601d81bd003620342ef8051212600ec7af81bc88031fc42ef803b037a091420a80011b46093e00d80010fe2177c01d81bd00a23f0c4d4882d134e39d44d18ca50b3614340308e8f21e2297a122c03b066610042148c47185a164406d824f20ea202421f804d048a2bec18180d52836267a21fc0db0b220ccc6168c47007611ac8ad82ff2526154a214c3331a721004008803b037a00bc00087f100360d5c55a8a9d181a26546528061155e432436781a68803177c3f88a05000217ac008803b037a43e400d43fb8dce3f14372422793de2d9491a418f9712063c11343538022006c1a986c107f60d5c4738ab487f7004400d81a71b7a0d4a0d3c3570aaa00ec0de8a77153a30344ca8999133621a44098e75105a392c5308319008249d40d3888486a7004400d8357009a00ec0de835314ee2a74606899510d22d6c193842914c2038442e43538022006c02687ab0b06211c1a98a7f14d20fec482867287f70c6401d91d503790d4e008804d108e00ec1938bf5101a177c1a988cf134226dca8f84150002177c01d8da303790d4e28b801b075a0cae0558db28477106c460406d80a201b211bc1cd10f1055e06e823d0c0504de260823a80fb152c50a84c109661bf201dc07d0076146409b8d591dc6158a09bc32700fa19bc11b803b00fa14643d4815717ee2fd4a829221256204dc1eb869118e63ed209bc07d007604dca4b9309072e53b20abc07d007614643d4823702ae191431f86431d5623bca55832b0a861472195c03b00fa14643d486450c8605144d5855082af00ec008801b00a201f428c87a9005e177c0ab864b0c920514195838520fe33c2195d53b28e9055e11b803b00fa14643d481371d560cac1c2830d03a619440ab9128865700ec008801b005e177c60e898f19e108de01d807d046e5194958423787f60e1403e9307065600ec3678bf7005e177c09b946f1a86012c2008cd7183a24f428c87a91b8e074c008801b046e131431685a10a5645740a283530c8602ac64081d9087e196c5608ad9197a2b6a21fd05315462a9c75e896f0cbd1006185821d206254321fdce61065600ec03e85190f5204dca59881d061e51d40a283d7292e281410e432da8ea3d8403281631c9900ee200803a851707443b58f06807700ec03641a590e21972077c5171ab2538201dc0ef0bbe1fc4000807d0076055c2f585df015636cc4d089310fd638b414585df1a82263c4cc8bcb1cea3bf422d403b81de01f4193866f00760cb4390922d0ccd00ee03e8d590fe21e9c3278c71075a06942328617087e48b41fd803b28de1d6424584fb09dd0fee60783d986a602ea196c07d15fa1ea47d98d8f25ce314460740ef80fa03bc3208afd03da3692077c07d110e01f436088e70bbe00042f5807d0d82350c3f883271e4e035491a80e116ca087417e8377245a31f42028551097203bc3f587ef0e7e0e143cb8fbb058a51d2077c9a3134e329473a91e90b3501f63f880ef26f20fec2b4890b00fa0c9c33c842922523ffc62640ef8fe20cb49bc83fb0ad2242c03e923501de561c32687a907b20f3c3ac8c3727221bf40fb8721245115a61fd807d064e1fc43bd858b085215a4a3d477b80fa1fc419383fb1956321461e8e4b0d821e143bd842901ea31321fdc3fb08030e6c3dd840087f701f4008937907f6177c00d835700023a9c2ef8357156e32741ab8e4b14c206c4312892f17961fc40318ab487f74de403e801100360d5c2ef88f507f62adc00083270fe22ad43bb80631c8e53544d18ab306c632943608f2700f2539c33c9235295634e4894490b8a52186a460c9b123d91b1e7ad8ab480fb00443f8801b06ae4de403e8ab3139200041958401156a177c75386c723461f3c39483710d1a1b244d189a7194a39d431281b114c23afc69c83fb29cd1b262ff81b28d8f26544c78999194a2f2c73a87ef0c4a0e140d8830f14c203848f98b2080fb1eac779807d101a19ca03ec01b06ae4de475387e700360d5c46086c90656535472886c70e7e06c43bb8a610c8242f438e8d3900f923061b18e9a905706a41c783b68f0f0f7c2614727837a2a5a34fc23d084d19ce2ef8af28cd711fc23d8b408c4311fc2d544e78e061bfc2738d7a855b0ba41564511ab3e44ea214c3111b9248d2213c55117fa1014339883087d33dfc773871d18de1bf4047835a86e71a34923435d8e3a31aa146c5811685043638e86410dfe3a7c37e8f73275903d63278b80811708040e180051a8d01f6a3086fc80af1ea459c864b0c92148c07c93490629000603e8ad30002299418e8b8d000229940d8807d15a60c7404589d11796015c1c680f515aa1ec44bf898713122fec73a882d00e70cd4039862481eb022c5e58057070a)) (q (ReplayFast.packedGroup 6 0x1d5c38e86410dfa0474361802f050509ce361802f04e60a0e25784db04fb0f3424d42738b121e5c162829905d6011c23a8477085a45c208ec6410eae1c7437e811d016b00445548479005e00045638c390a1a02d45728d1d1fa608ba120c16b0e3a1d5c40593ac845f00440178001158e143461c85a4816b23f435680b483ab12542718b0082d71c74594411d80221d5c01780011bde202c578811d100e4c747ef8a9715720da43e78507132a243429783df0442124a08ecdef0ff62eca07ec71d019d036601780010bca1a647c48ac8806b03f41cd802f006a021406c83151eb20b3410a835906c226fc0b1814881b300d404480fd073600bc62882cd05a236fc98e83170bca047407980d919fa544206cc01101fa00d401780890736314408e82d1263a03cc2f28af129e20364536411d806a00bc044839b18a20b441b54035873608bc1ad8363006a00bc08e828303aa1ea412b828b01fa09040b5873f263a1a64a614241805e0e6c01a811d051636fc14181d50f520384000832523c24c743b1800f01f614a44da83b30f5908be017839b006a047414181cd1ec2019c0b08fb883a702ac79f416b80222bc45758b6915b90476a3a827316b100d6196803481732b7c1988ae6806b0e6c18a802f006a02e40e8811d06c2065c98e877902d502e600880fd006a1c1c1cd830f062e0c5401780010fce51d410b8f25024e02e43ae8c0306b21ea498e87850f160d8c2f2937b0d32186419282f5245a012494d8a390d2a102c2d38925114624344cc87cd0fa100d61cd8315006a1ea40e982170d26192434e8523263a4ae426f91850f2d00d6008839b061e0c5c18a81f901fa00bc05c8217166e0744783811d06c20d8c0cb931d0e7e00d45758ae5129a33a201acb370f5e25fc4c28bfb169e1a1c01a8ae681730e6c0178edf28ea02e4120827d06b2058c117424187363b7c0178065045f05243b3824081fb03f41cd8315045e3c1c89d82cd1e4a09f4034806505320e6c18a835304720f243d386431946003c3b182ab263908be1cd80fd062a08bc0e882cd06aa51d2117c39b06c2058c07e8315005e31f41968357045e0d4c34c80191dbe072c08e91db0cfa021c629857f0af2116421e422f802208bc07e836307360c3c18a82d5263a17941928bff1bfa29b21abc39b062a0d5c1a982d506d73fe498e435787360d8418a802f0c8a072c08e819706d50d4e10b875d11fa1ab498e84e926f64ae2196c39b06460c3a07ec39b005e03f43b5835881fb03f41cd802f04e60b4498e8ff901f215c47654273a8ea09f40328f6081fb0e6c017828304e603f2141d3bd023908d662f90971ba903f607e931d046a03ec70c4235845e03f498e802f07360a2c6df83170376038411a87b112fe2fec3e7836318be1d8c0c9800e846b0044017800113c22bac5638c390a1a3e2448b8ca5116236cc2d385a50e221b7c45d8ed9015a19aa07ec02f07360a2c6df819b0d3203f2117c39b005e08bc141931d046a047413981d10d320c546df80fd864a03f211ac39b065a0c5411a8eff28e908d61cd832d062a0a0c98e822f15da00bc0938235059a0d640b18149017202c41cd8315042a2b9c04481f90bca3fe41a98411087a54fc489894b11620ce21a9c01107360c3c18b8af10f6e25fc458833917e2544219cc02f0002444c55d423587360cb4141931d045e003c27484df06720d640b188fd18fa08d219cc283263a08bc00784df09d20e6c1968f2511fa08d2196c39b005e0cb4017839b011231441668dbf05064c7419291e10f52190c07c8ff8866754445784283845e0e6c1418333067246b4a3a4339805e3d8403281631da644ea199c39b268a0c52141c22f073600bc141811d86b204741b04283845e0b4470c422f873600bc0438085045e066c0c98c51263a0a0c684823703aa1de485d422f87360c54117931d26f6065c760422f80220e6c1878317062a07e45788aed0e7e08bc2918edf15ce2524a06422f8eba021c00c876705060e6c1878315010a085c3bc91db065208bc107867d07963e02198c0110e7e2bc41878315062e348a193c6ff011e1bf211ac30f062a085c11c82350f2d0bc606580ba84f748b462f913b081e058413b82fd042e0c947a142438c9a577c121424f9a3206740cc85cb2ada02ea122cd19200e3024667864d0289089e13b839728bd083e0088af114de00bc77a8dfe837b1d745a941a78a5e14c40628a3c831f02b423f847b05e1055e00889e1152e2bac09681290cd5045628b854f06020f440e780f880db0dd4134835e80a3420c25e8cdd1b0a4e7491692928077145c3d4803b0176051409f800f072e0c5410a861d231615e201dc1d325ce0c52013c3790e75006e50b85a8802300ec0de87f100a20ccc0088d39003601b41ab8027156a2a746068001132a32940308aaf1d7e0d4a036c05106661e0a028c06d00a21fc401d81bd002250ac6c4801b0bbe009c1ab8ea721f101b6028820f034e00ec0de81150bbe01b40088bed0036165c44380ab1e2d0456a15805080f300bc0004051834e004400d8079295e02ac3f8820f005e00041a98331064e089c0c781cb1b0e0d8c3e98995128219844c788ad17f224c401d82ff01ba0e0c14281bb00a206f42cd86251492188c2868b3129e612a42d285a70786285a03cc7f1034e083c008801b06a6) (q (ReplayFast.packedGroup 6 0x7461c280e101e60c1c06981d105562ffc54c41d1a4a21ebc4bf8bfb03c2261c618836305fa06c4a8440cb80221d5c34c88070ffe00dc00581d500fa1e3436a80cb0c9e03d437f89cb03a20a7c9ea824d01e60c1c29c40d380222a0c536831901a50aae92887ad211a262477788d4849b201c14f93d5070a15f41888c2f062e3ba40698d170f5a02f44c48301105a0d8c5ff8eef076d032e00886d50d32201c6bc95670106003c277849501f100de0058757006e007406586992639032e008800b0eae00dc07a8647064e093423c81d518be0d8c0658af1045e249c3e740cb8016093423c81d5005e00040658ac91dea1eb428688c8834b069409740cb80161d5c01b80f50c8e0c9c4d78c5e806f002c12684790eae191c37f81d5005e000406589f9059a0744034915f02d208843d6897f17f6283401b80fd1de908860088af1152e08bc4938c0c82d31a646bc91df100d032e008800b049a191c0ea807d005e000466f8a3107a6138c21d80cb15e22b7454b8aa9181a26544868e1f131a2ae2065c0cb0f5a25fc5fd898d181a52045458a89185e4162065c02f00022b7c55587ad12fe2f4c4c6858c801700bc39182210196002c3c286ed195e27e45b640cb84421c1c0ea802f019605a413e82ab059f3bd4a8842c5a19a270a155ce7b04fb00445788a9714da30e413dc3691bf905a6008802f000201f40ea87070442032c79480ff02d227845788add152e2b945638c390f960da4317850d1b6639444ca898f113e383c48b81a905de3c647c4825581ce107c120c81f10c105a673d814f15322b7c5648ef515ce1eb47de850d0c5e25f44c38b1b0c16328473a81d905de47a48668cff08ce03844e1832501ae2a1478481690605032e065824104421c8c3908f290eae03cc6f7802f17660c9406b8d490ff627e4382915f0afe3c446bc42418022032c794814f03aa01f40178001048209544f28af115be2b9c7778a6f063a362c4bf898713122f4c73a882d144226342c68dff0c560f042f4837284ab0044017800100fa1c1c110824101963ca40a787cb132a26644cd890d185239d441687ad13c22b7454b8ae514da0da40d883b9131a2ae4312862b0a0e1a5c72e8f910bd21df41b9890105ba1fda120c0110eae0e1440385e503aa1c1c1998757100e17946d9893112fe1eb4099c01128d903de2a685510b02469a065c0cb1bdd034e0088af1152e4d0c53640cb80221d5c79487a70c9e193407b86ef0f12090430984ef085a03e43348579019602ec0b181650aa2379c2cf40cb8022034c065859e81ef03dc09980d101750906007878b0de2193432787a70e463ca403e8757074203e4a2f82d924e20344180816301750886794875704aa3ca4110864f0c9a1bc409c8e0284430884120870703aa00bc00082ab1cf6075438382410eae4c743e38ef704fa39e43c487850e423ca403e8adf15ce3ef4ac583df04f611c4023820e855739ec141427d873603ac2748315061e003c10b831706523cb462b820e84431c843ab8d6b04fa0aac64d92b9100e065c11042ab8eae09f435184e926390a0e564893f005909f63ab87851cf109063ab8f290482004401780010a1a095456342419e521d5c12a824084e71a643fd8f0e84ab4c7420782550d31090600881d515e21c1c01780010f96263c45687211872169c0938221a45a317a0eac71f10160e743ab8c650fc23e6c8a68801096648c20dbc051274105ae1b98622823b1c4c2ba40b59162169c5fd8bc30f9e0cfc45d408f857e1d4203ec11d0736004408e80b502d61d5c38e80f50c821bf4047807d036e42f433d86c30d8a01341ad82f3245a0ddc17c84b3031a0fa42ca41b7823a1d5c38e86410dfa00bc8b884e5263902d63ab871d023a03d405a80d5175902d63ab86410e3a1bf408e839d02d603d40478277005e176c05a8807073e0d4400781b7175a125424580b302e628ba05ac02f0fce01f434a80b50c821d5c38e86fd08f200042f285a519a6249208ec6410eae1c7437e816b005e0474361867710ce42f208ec7570c821c7437e807d1ee602d423c816b275a202c08e802f00021eb44bf8bfb11621694286909e823b00bc0008ef50f5a25fc5fd80fd981a3e3a03ec0b50c821d5c38e86fd08f205ac01786d3101603f408e81d5011202141679171101e201c2f280370b0a01f201bc02f00021eb44bf8bd317f622c401b85a50a0e303455d41d58eae1c740b586410dfa04740178699100e07548b8822083ab1d5c403871d02d6190437e811d04e6138c5f89461044104765a580f504ee003c6bc869903a903f63ab80fd100e0e6c3ab80fd100e50d438e86410dfa05ac4e586770cf61b0c4c6946081fb1c743ab86410da6202c05a816b0bca1a6413b87ad12fe2fec6ff81e0816b19043ab80b501fa1854309880f0f5103f60088757016a03f438e86410da61bf408e82410f2e1b0c35689ed100e2634a30859f044215dc1cf8541101d0906320816b058a0a641ae82ea823b00bc25784db0f1a09f205ac6410eae1c7437e802f016a12bc26d8f7309361b0c1e640b58022278432087570e3a1bf423c8653005e1b5c1208af1045e02d449288a31d3e24344cc828b157103f600889e10c821d5c38e86fd08f205ac329802f0dae047407e8ab904e60a0c1208af1045e2494451890d13320a2e5a393aa8507) (ReplayFast.packedGroup 6 0xde0088dbb202a2b94498864717f61f2c3e78707006d01f60088ab9001619cc87c872704b2278436b89a31342269c25d8941121a223c5fd8e7500021f2c3e78e270c4a188c383836f14da06841d784f10956220c3468b25036a20cc48186530cae0f7c2498043163223742c4846f15061e7406682471e71014e0088af11572002c33989e10dae2b1c61c850504b243e439380530002029c1b7807d00ce1284248865d0a362b9465380b513462684505890d17f62d1c6ed40b58d0a24743fb40a78a0a1f3c7288995131e06c40d4890d194a2f2c60f85310aba41ac044c91d02cd01f600889e106de56541c287ef160a268c4d3890d1cea376c2338623088e13241b940538a0a002c33986d709761a143f78053140e263c4978b3c80a70044005867321f21c9c25d87ef070a466439f90370a0a278436484b510a62b7444986410e3a1f3c01bc327236d002e00886d70fce00bc000875700fa075400580370112029c34a80b502d627845788add15ca2b1c61c8ab900a6383412c81dd07be03d46ed416b8fce1a54017800103a205ac5648ae7157609cc10787ad0da2011c4ae41d1804a272492689cc82d705ac7c68aaf173e0744559416b82d63e5c2f490590f5a2ffc750897f130e0dc41b783ef149e39d40c1c3730f6905ae6ff8a4f126225fc31286230f620ebc3e78995131e224c48688ad10a24eac2d288f708ce0f0c7f6405380221f9c34a802f000227845788add15ca2b1c61c8ab903ba09647068aa90da203d49d583e702d624cc4988ca517f622c42fc872900a608ba0b5c01113c2188c71384f114da293c02389171e8211c207ac90917a624346508931132a17e4311872906e502d600887e70d2a00bc00086d7030627845788add15ca2b1c61c80b515722a0c0ee862f04b2383410d865d0d5e36bc43888f710aa1c9c07a809f03f624245e98b83194224c45d1816a83f7004455c8c39148e4eac06383e71c4e430c45e4183805e00043f387ad12fe26144be8987186a2f4c4588c0b169e328473a8c9903062b7c5648ef515ce2aec19c8a851cba00b42fc86bd1fb2417418d841f13ad060e3d6897f186a32644c38e7517f62f4c36b81fb03062b0c55a85e704a107ee1458ab283072ffc1b7837106c61eb44bf8c3519322fec60687cb11622f4c34a87130c5e19743058871019611e437e87010c9e1934acf8301017a033458981fa819716942d581831ed5029e6ac80a6816b004432686fd092a11e400c8af1045e08844518327193626648c640a7805e000403e81d5006e0224065800b0eae029c05a826f09da33741b18bff04e7562c141426f805e00043ab81d500fa002c04480370196029c05a852b03f70b3c0fd89cd15822ddc53187ad063a06c46ff8bff130a261c1e085ed0bd20dc41b78b4f186239d4357865d0c5621543fb83730192112c15f41fb8a1a179c6ff89b914ce18bc0e8c7ad03ba25fc2ba8db2816b00445788ac7187202d4536827d036203d4728807f06464d4205ac01109da337455483631e2a0182053c011005e0004065852b014e2bc456e8ac718722a0c008850d0c5e27840e8809f01fa03d448b80b5152d074628681dd0436096432e887103a2107c0168917194a2fec4588933181a169c9e3812e83a31abc46f850d1386206c0fd8a7d07e207445de91910bf109661b889c483bb1c4c6d98d69126241f20e8c9c30d5e0dcc46f862307e2114c49940fd9f121434054905d0f4a228c2d3408f883e023ca3840a78f5a25fc61a8c99130e39d44be8ca1130a2d3c60588b1005e000406580fd15be2b2477a8a850c4a18bc286802d174647a49e38623063606bc2d285a7083e029c25189d681fb00bc0008bff06c61f1407e80f500fe144418040fd8f5a25fc5fd80fd03c1032e0088ae513b22b9c56c8ac30a1a179c6ff8a69019629fc18d87ad1b6a2ffc4bf897d0e2a1c4c1b888b1194219742ba85a720ba284a065c01115ca26bc66e408983a2032c044803703aa01f40ee424d83621df20eec02f0002077411394290646336c5fd8a5b181a18bc3508a8a844f279454c8adf15ce2aec317850720b23a843d6860b15560f9c1f7898705de0bb451f8e7510423bbc480877c83a302243ab931d044e1a62065c011005e0754578807d15ba022401b800101962a5c6068995121a07445548e1f1572077628b861b005e0c8c6ac80f918e202ec18782fd032a4e620e8c01115e2074428b85810c36103422a929106463b5c17e41d18022111454b8c0d133239d44ca890d131e2b9431789e11572141c51f8a6d1cba3e4429791bd0362389c1f380c501821df431585e912020dcc3fb882104b20bb40ee81ff1099032e3ab80cb0bca4c72065c0110eae002c41481d515e24c7401780010d3209cc13b91b106c61c0409387cf08f2249c2d440898022002c0ea807d0eae00bc00080cb0112021437a81d1100e1794126827706b21bfc38083630c9a11e424d91b100d2049c05881f705fe0c5c2d48925114630a44cc87af0f9e2bc2126c01103a21d5c0ea88070bca2ecc0f08af1152e09ec53641e19bfe4944537908d14b907461d080cb8eae1a6440380cb053e004401b800b00fa1d5c21684e309ba1b543808797053238aa065c7570d324c7406586990eae201c0ea829f03c207442bf41e180161d5c3d38d791b1e1bf413784db1c55)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x179c14140d98e0e03640af829f074205a2141c6310a1a1eb44bf897d0c1622c46508e0f05de42d486e866b0035064614f8771124622320b4c59f1016138c63082ea82bf32cc06cc00b01b2300c7bd829f0ee2316c62c84e909be23f43b8870700f20b640558adf0f3206f42238aab05d6057c3d682a312fe1f145e9858c81b3002c01a870700f2036414f87f9032205a417b829905b202ac56f88c708522bb454c89e502322b24555870d0e163a8c14182070f5a14342f3841305de0bb44bf8821116242d432e4299864a0e8c3fc83a1053e01e470082671e3a4b8c294856506160a64059843511f90bde3fc819102d20a7c383815f11fa137413386ad295a38aa0b4c3a1053e10e43ef81690d5506463fc87fb053e1e9c31f80eb02be10e435a415f8156083a075c64b0c920c94ac38cd702bd0366005807926ae05cc075863f05b202ac75187af0eba2b244be8987100e179c6508e751ff20364070830f064a11420b9c923225a201c88d8733001d03ae9ab800b006a1c1c03c85c103f20854109875d100e17940758ffb05b202ac56f8aed15322b244f281190e1a143475187af12fe25f445881730c1642d47078de505de1e0455d41738bca5442075c5e526ae07642e184630d4652dc20880eb001e0c3c0cb8191062e0bdc17987a901aa0f542c885b7087605cc0558e5f0831118e35686b70156118a2e1d357064a374421494b70d5a0b640558ea315be2bb45428aab05064f3c2248b9088c7118c53745c18f52530c8dc45b79592091c65d8aba869710c46d48f32850f0f9c72e8bc08347202c5aa8e7f0d3105f61c4812b06960d241da83b7050e09843d182ef034605f433585ac8b6b18dc8e893b48b6718dc3a18bbe80b725fc02d897c8b3b1a6407d80f90aee10cc007415f8c7e24d2040c6b7138e0c4418692bf0b3a066431f864916e6003c8b182fd072e057c0408735283502061918ce70102057c947806b0e7a0e0404a42d39a920b4c5d945b186463be2065c7a3019513d635684f48b4301a42e0409d99c602722cfc80b16b916761838be688e7190c23945998b4217822cbc5a10c3916562d085dc802f168400b40158b4200520a4c5a1029116462d085da8a531684294449f8b42127a24dc5a10935052e2d0814a8b17168430b40018b9200022c1c5c3000115f62e28000828b0514000413b827600022b8c5cd000115be2e880008ad3175400045678b66000209ec13d0001050e0a180008ac716dc00045438b6a0002293c5cf0001123624680008a4b174c00045238c1a000224bc4970001147e304800089131224000449989320002248c4910001147668c80008a33147c00040318a320002010c0210061144616f8a5089f7001457c427384e6091a141c283048d13d638e8b2289df141c2b744e390162e82231c463048d109e3848d1081db35e407641d183a209da1e4c6c5079102765cc8426805f00bc04e44a989522382260c507148512ee18f8cea84171b0c10544b9864a3c7a25ac8911619124e0128a3c8047008c51d448b80d254e223ac7ad03f511be3d6824688d71eb43394465864a13d222fc55513c5116e326880488ab1afc6a843f78c820fda229c64926e5112e28b8b34888f1d7c7c144418c7e34f221fc32313e910a63af86e2882b1afc4b0440f86464a62108c6d10421103628b89128817175c892414d829a03520ebc64503ad1006608827684cf18fc13343e9a60609421e9cbc504ed0f461e58de0876703847c443af8b8e00021d6c5cb00010e7e3d6841b12fa328487a906d0e961d3422f439d8afe1374672843c865303cc194831086eb192c10a864906ad0dae321864501f10d760d8831d0c5247ec1de435781f20c52178c0dd01ed03b607682f08023004483441478022051a1aac01118710d4e0088dd286730044682433380223432198c011161d0cb600890b6864f00446b143038022124a16ec0110b610b6600894f085ab0044ae742cf80223c4a15dc0112aed0aae00893d685330044990409b8022026a145c01120c909f6008859484f70044541427780222782137c0110b3109460088aea849f0044408424780222bc2122c0111551090e008859c83f7004456341d58022167a0dac011157105ae0088a6c81eb004457240c380222b7203ec0110da9014e3238836806f00440298af1001619cc40880370bca17ac000851f00fa1cfc3ac8d630286172c2e284910df23a2483c407d8022002c4088af11572014c01b86730bd6000428f85f70bea17944f0807d132a263c4cd890d117220b407a8a971ac60e2c1b4816b024e30242e585c50186124474481bb00d6053c0da8819055e1d3415b800f15ca0ed418b80fb199906d643988450262028c298416b80222a5c28f834906961e8c17782ed057614bc5d68b0f07ce2b72061c51f0b9614942e284911d1201ac06880f9018503d628f891511063a240b585cb0922565491680f482d704f4121814481eb302434d8525049e003a03ec011001619cc2f580010bca014c57889e1181a1f3c393836f122a220c2938e8915ba468c50f82af048a003c5d481430882093a01bc0111572002c33990f90e4e01f43f587ef206e1cfc1c28d79006e02d40b584a101ea0d8c5e78bb3175a0004934850703b903d600880f482d700443f7838504b2278432e836f01eb39440d88bb314d9) (ReplayFast.packedGroup 6 0xcca294c68509bb283c3f643bf803609440bb870d0e16137433985f50bee17ac1df82510c6209dc1c5852901ea00448ff89a31342227c31e88af12ae142c299825f0adb09841984533868e351c1b38faa8a5319cc2f5852b09d11376128870b0e1a194c0bb801b077e0cdc31884dd0a5214cc2b5d357269a1ae4106941101f626cca6e845301f114ce339838b066e14cc50c816a8acb148c28f800e8467141c1198e26842b084c6bc821506163b341994533864a2ecc1698d4901e63b3441a45298ce607ec2828f928a2b1adc1a544dd84a205dc339801b002203d43398efd1346269c6528e750a290efe12884dd065319cc00882ed066e0bbc3d182510c6209dc74383291346269c4868ca51c4639d429485e506aa17dc2fa85190f520efc0ce8fdd176615fc2c49411106d0efe0b58c1701ea194c13b865d0926208c41085332b720efc05e827b1e8e1942294c673002203d428ac1330ce60c940ce8b668a2709dc0fd8b051fb2107c5a0419d81c203cc0ce44dd85da0bbc29586730c6209dc19484dd1346269c6528e7509d204cc19280eb0f52146428e81fb0426520c80444e98bca0d54272c519098b1ea49ee8649098913761c58f5f1d0e1a1461185e506aa1d241988519077e1ea49ee84c581d603e419943298f4617ac7af81711341067681d81fa8337065c0a5401b8ca60b640da81770e0e006c01885270fca0ca4091819b0aa20f542c18001032e058ca3c419b8ce61c9c1c5825101ea47fc4d4882d00220d8c0188463088e152c0cd857d0bca13940ce85850ada05ac6cf831716cd06762f286730716094407a91ff135220b40fd8ff905561dd4122858f02d606c46cf83b918920c6416d84f104f61b443cb419b82da510c738819505ea0c3a091c6730e4e0e2c29387e5006210e40b68463088e152c0cd857d288639c40ca84c50afe10dc091419b89ca066c3b08619001e15ac64f90ae833719cc393838b0a46066c0ce84c583f631744d4882d01b60d8c0b58d9f062e0c3a231c58329ae0002223cff5161654d42be44398ce6149c3f28363006215441ea800102c639c401883530e4e0e2c3f789a90f5220b49a680eb0882104e0b583171b3d0f5625888308653149c4bd42ab84a203d40088611274d01d63d480570c960dd4324851f028a342200dc65305b205dc33985eb00360aac03a838d0fe6269c73a8727036a389c0d2816a856755040fd925d03f20ca20d2c3790f8901d6155865305b206d400d81770ce60944386870b0c620acc12885eb0fd62684458847d00ea1c9c13b85a50b520f5428a81af03490f56128847d0bd61fac98c89a109e622c44ab82450b4a16a4375850d024e095c0fd840b25be0d7a159c2ab05650e860d781a90cd90ace0bb86730bd60944386827718962bda155c17704a21c3415586db0ce61d243a385eb04ee16a4458893115ed0aae12881770ce61d243a3865305b2006c393870d024e0aac1c28c18855719cc2f582770fde269c73a8af6803705dc33982ab02ee19cc1c583370bd60944386870b0c6209dc45788b10566006c37083a107a9006e0bb86730bd609dc128870b0e1a0acc4ab88b10c62006a159c8b10bd60aca1eac5a702ae3d2a1d0c7a30b460d3a00dc6eb0b4a0984289801a85671d1c3a486db0b5204ac094866c855726846d141778ca6094416c8177034607ea0abc72705da055a0bbc0790a1a202c386870b0c6215541aa82770e0e4e5c3f081b506f21c9c0b88917126225fc3118fd902ee036415541779c1a17e41b9417191620e8423f85a4823f02ac59b870700f21f9c08f89cd158a2b24560870b0e1a4e5c5aa8b2f0d2a2abc2f283790f5a3a842098a8c823f02ac38380790a1a047c56f939716aa202c5938b2f0bce39fc55981711bfe1f541d18a66823f02ac59b811f056605dc576803507aa2aec03c80ab0bce00d454c8aed0e1a1c2c4f2850d0f5a4934209c97f07ce0e821eac0790f8a379406d82a703b24a4413993cf0b1e3dd20bbc0790a1a4e5c5aa880b0bca05dc1ea89c9156e2a2c38687ad0c1625fc17682ef1162169485a866a87ab1c1c5938b2f16aa05c43ea880b0bca39fc03c850d07470bdc3d643a1916222ec88982ed142d0bde192897f12fa2f4c6508dc10aba02f40708c8d0622046c118829c856701e42868ae713b22b8c9cb880b0e161c342f38ab502ee182c3d6924d15260bb44bf83e7142e3e2a08fc0ab0e0e1eb44be8ca105ee0c5c03c91e9005a0acc070841114d229bc1878061272e202c5979251053e297c1378009229a13e408f42f78f5a261c73a897d194201e41598a6914de29ac03085f9272e1c2c38685e714c24a2c98842b39ce601e214cc0c109250a1e0628372844f0c8c3f28c8105fa3fac0f281ef1af23b4431c41e18fb6427205cc0d90016068c055803505b22b7c57689e515322b9c386870b044e14ac0f0869901723f7c3b193d514de201c555831d070a3bbc3db9169130a261c4c4836702262d3c618882d0dee229c1dd8857019201041718745056649720f0c00b03460b6401a83a103c1089e0d1800b006a089c14f80b903c32ecc3b2933f23120782113c07903462aec2838ae715be002c01a8a9913ca2bb459b84c508de26144be89870c16089c7508b4f1c1e39d41778a85276e0a1a05cc699053e003c40380fb01710a0e216857e82bf)) (q (ReplayFast.packedGroup 6 0xf7c0fd85a90cf51716339838b0e4e0e1463182c28b8736548ff8363134648f418044cf81ea06d433982770e0e19f41ef85b7048e133c71091fe899f19cc1c2838b099e1c9a2dbc7110e1e170a0dfc1570ce61e8c00a80c304a209dc38381bf0e221c3c36285b7036a099c0f980f50cfa0f7c2e1c52f12122f4c4868bcb1262265480a85c1944647fa2dbc015110e030a296c1f318d614b433e41bf802a030c3838247037e07cc6718b9919022f5499e914c8b530dac9dc455b8ad216421dfc145017506fe0da8015048e055c33987a301861c1c13381f30022199439381bf1d0d0b0e013837905fa0bec84b853882af156c03c81570bd217b41df80890f46094416187c9006a034c39382ef05da30341c383430662263c23f88ad0b55156e1df8089002a030c443817f818607cc19188f882af0efc0ab8089002a030c12880d901ea221c03c870704f605fc274c5170b02100c86d8a2d14222e6447580690b3105fe03c816b0f4609dc1228041063206c43128933126224ec4348e23116220b4088885d276e169c2d28da702a605fa0abc079011205ac0d887a3002a030c0da82331c4e02f4498893b116220b451491130b4a09ec09383191b4e055c01a839b18310efe03c808902d61e8c00a80c303f60d541df81b504de08cc71380bd126624346528a2901b2376c2ad804901ea0f7c208841b18d209121dfc16b06aa088416ccce317321a7c3d442218362091c728836905b1022600a80c304a209dc04481b5077e01e45f483550992091c01a87110e4e088417782ed06d2271433543bf802a030c04481b509d20efc28b859f8b0a03cc9dc87a889d302240da801501861c1c06743bf811206d400a80c3077e13265c58838877f07ec07f8089036a19cc14587a304a209dc12387110e1e096432e80b5131e05de6fd87c481e307d42804089802a03c412383bf0ce602240618251099205dc3fe84e912122f2c8ff87ef01ea17ac29ec5191c0113a63d187070a5e0f7c43687a30a5e0f7c29880bd0e0e03d48ff89a9105a386c18b8a2d05fe07cc25c44c98f461e8400a80c304a2128425584a7095a14bc4848bd31796255449886230bd6146470080f5002247fc74386eb070a1c9c12b92df06b105de33980ff0ffa1e8c13b871b03c6257c4b288d7035e14a445b89a3134e26a44868e75105a14c47ec815b0bee17d41db83b910320b7c19040f1877e022400a87070f92093c33980c304a203c407a8325176605dca4d40f184ce18fc3568ffb295a33440f68b0901e23f321dfc089002a060406142d9806a1c9a161c1a3048d0606192837a81131e8c00a80c30e0e07ec1aa8181048e022433982c3121a3294298852f0aba02f41ef80e1145a0c9406c886e858701e407f87a304a209dc46889251266169c2d28e5d015a1b6c370847f08fa0b64393815705da0d0c06c828f1c360cc440b80f5058622d40fe832085b30de4017408983020054123835501861c1c04489a31ebe1fac393801108e620e44bd86ad0f7102261aa81fb01fe1e8c652855d01520b6404489de85b332942ad84c9121a14bc58f90cd095102260fd87a3126624bc6528bcb183e3ebc04440b59796307c05a41e380b22eaa0c0c35503f6094413b8259189e060439387c904a200d4192867302ee14f43a380b483031e846d740898f4607ec1aa80890ab905de3d187a12945045e656807e816738047658fb481631e8c2f58e450fd5006e0a285631d95005638382510e161c3432982d902ee006c1df8181016214ac3d187270ce61c244bd84e9002a4704a2080bd064a48cc0f18531295602cc4848bcb23fe31743f780f503f617941994015862e1c9c1bc852b0ca609443398277010a14e40b2801506460c940fb816b056601a40d883070b2a159c2b181450f5219241eb80f50afe47fc6ca81fb1346230c0ad8116802b059400a81e90b23149403544e9877e1c9c32982d90e0e09440bb801b030202c427486728a730d7c34d823689d30de42958539213a24245e591ff0fde13a407a45398bd61fbc4d1890d21390216042823700e102c63938653070a14e44bd8379064a38fc60c816505f60bf4acf8237039a119404280b10292149229cc3850a561c9c32982b386f238fc60c909705fa0c04191959e8303194c16c83bf0e4e006c29587070302164428281fb05660e145d983791c7e089cacf84cf98c614e2159c01b0b22142428582510c6205dc33983bf030203d400885330e1a09dc8ff89a31342388c4ab82b304f6439492e8c6d1036226447d82b916c2133c6a342b38036164428281fb02ee19cc0c0801101ea167c51f82b30489167e00d85910a0a07ec0c0865305b20efc393870706f2089a2c8c1770ce6060407a83bf003609443868631113e268c8ff867304a203d40088fb70bea17dc31888bb1296227c4ac8533071a206444b83c504c6070c34443c5903222fc3188b611a8e0f1452645338bd6141c7db4181877e006c12881770a66141c31891070a0e19cc2f5870d0e1618c413b8531113e249488981530dee21dc283889f124a268c2d291130db6028c09781810fe914ce00d825102ee19cc386870b0c6209dc29981fb06aa141444f8933134642ac7ec833b86761faa299c65305b20efc393801b0a561c1c036c51912f64f743d485690a4a19240358145091601b40668b730aca) (ReplayFast.packedGroup 6 0x1c1c06941918b4a430c31240eda1060ff428b8585210648e425e8599288205940f680ec81a701e40619397006a221c07a827b048e1c9c606899b105a265440988690aaa2fa4274816b01a60914020838924ea22120bfc251011203d431b80270ce601e402e801502fe091c0d181b50a0e03d40fd8355059e4b4c14b8933129e3a7420d8421095105fe013867300f206d42838251011203d431b805d002a09dc3e4870f02fe07ec1aa92d3052e088412c83a91cd208b20bfc707002a009c33980890186099c128870f0e221f24013867300f206d42838089002a030c13b8707006a1c9c60689951332243473a817f03220ab40b581b11c4e14c431585e9050d0ab61928f27097105fe061840f08e605fa133c6c50d8609140c8c1b504f615543e480790a0e00d43938c0d132a26644cd890d10d239d4416852f1cba0f7c51684b902d622143da84cb1c4d05ce0c881728113009c06c8672804f005406187070112009c0f68ffa804f005402e8251004e06d404480c30c7e1c1c356867507be0b7c6c881fb0a0a376c1338908851307b42db426986f225ec29c87b902ca1652133cbcb113a1b643f541f19b2238046d485731dbd03c62b2857c8113009c0da87e700ba0054061825104ee1c1c07a801101e2099c14481bf03e2091c12787110e1e1b1404482af05ce1e7413484f106c653543e785f513320e8473b4089836a004412880f5037e030c13381f1048e022415683630caa0e149549475212e28a2044c0c30d8a0222156d127018509a636284e10f2a0b5c168835883e3146431b81e30d8a022416a85e50aca3bf417389a112ae0b8c19385690a4a1f6c03581f104d20ab2193c7e500024b7c23c84af0dd61e5c12b82d706c10b8e2b381450fca190c84292de85ab1b1404482d5027a051432183cd0cea0f2425e858285ab1b142be83ad0ad214941e6849d1b6201ac26d82e9047d0a2639380150186017401380f104ce086412880f50c6e00443f381b504ee3a1c1c589a3134226a431e889f115e20b419387c91a26142c1a3834904be0a241308841103622944af887505c61c6c1dc8055035204c2133c25101ea14cc0da40f181ea009c0da825100ba005406180f10e4e06fc29985190f522d5c321836b1f6a0514133857d0a3e159416a938a84cf14645ab87a90c8605141b580bb05ea006e28c87a916ae006c34d8d090aca4fac1d6842d13d9078e96e87e10a4a4b7a0dfc1fb06aa3d8a078c25100ba009c0da8011002a030c74380f1134e033c2558e75064a1ed40b540f184f6030c13b80cf064a05ac743838b135220b42e140cf81ea18dc07889a300c63bf41aa8519019d03c6167889f0a06033e5ab80b2811319147614027802a094402e8089004e03c407a8011037e269c73a89a1115e268c7118ca50c6e05ac12380c30e0e0a2c0f18727019e091413387e525be101419d8c5503f50cee28b8fd684cf0914293826d00c203542cf81fa83c7091c0618b990716091c06182770e0e1f941b18347019e097c1448245115613cc57b40f1802a330406140278112091c00a80c300ba0944383802717321c9c07880f514aa20c2078c0c302ae0e2c0d88d9523fe0d9c4d380f11cea2e3a078c27701e20a540f140f18716030c13b815703c6367c14490a8811300540618707011203c40b541bf85163bf2078c0cf048a1f9c3e4824f04a203c407a80110c6e352c5f481fa81131f9c3e4824f04a21c3c3888015018614ac13b8707036203c407a801102ae02241b18371064e01644838267037e09ec163c6c50a59099e12882450efa100c74f8d99125e28b432185391796018c0a241bf8e221c3c3578855008203244358865169e2f2c16341578632221c13d40898fce1f2412780f101ea06c40448d9481e32f8c13380f0811309dc443827b071e0e343e789991cea172202ec01504a202240b581570ce606fc13d805d03621e8c06182770a520e2c1c6838f0e4e009c25382470e2217142e4893117f61f3c50f8371067517260d885c50c56189480a81410be2287c4018041132a217c4348fc88b8b26844d38bfb1cea287c31245298a560c640d887a3018609dc2e28727004e129c12387110f7a0dc4357865d00b2215429489071346269c4348e750192171e020877c8b8b0c640d880c304ee47541238ce30b8a269c4d48e75105a2e3c2e145c5a3fe380407a45c3863206c46d3908f076e0d9c0f140f19ff6295435680f0899f00c43d444a78e0e128425584a70e1e091c96f87e50a4e17ac31390c30b49017600a80c3011206d40b58707099e07b402e863f0d5a19d41ef87a305be16a22dbc51d1c0116a664a852e85bf36441aa405d811206d40b581bf04f60c640ab867303621e8c00a825104ee03d402e8d9523fe0a544d189a1134e26a44868bfb1cea20b45c783bb05be164460b81e28b23287c713405d82ae19cc00880f5002a030c26781f503da02240da81bf04f605ac0d887a304a209dc383838507161c9c2c88247049e16dc02e83df008209143618b090cea13c427f86431b9648b40a285388b2325ec60c812702ca02c42c8405d871e0e341c5831903621e8c02e80c5014a313c43f87f7038a17d497b44cf802a030c04481b502d606fc13d831902ae19cc0d887a30f42094413b87071ff603d400884cf0d8609140ea80410b86171412385b71a96))) (q (q (ReplayFast.packedGroup 6 0x155c13d816b03624e5c33985eb0246069408a8b10834b19cc2f5825101ea413c031412382d609140208625126625044348111017a399a07dd14d19c61ce420285211c2a154207bc0f71bca036c0d283250f8a13247ce82a7229a07ec082824501861c9c9cb87350ce60aac21c824b01c24d3407d40f782d6005c9cb8673024603dc1b18379229a1c9c205838b1b3e3f040fd40f785b24e5c339816b03621f9439b8b1d0e6a037418082fd064607dcacf801901ee07ec1aa891b0e4e381c2f187891af60d7c71f813d070a127c2c58b45118103de28b80f6824709449cb867302d606c400b823b06c60de48a687270e6a0e2c6cf8d95119a03d45e58da3024508ee16c823b04861f9458e80dd05930ce42a683cf234d08ee16c85170fca1cdc58e80dd05e20c0417e801913d508762488462826f35646388300822b16045d88c9f0229026e28b939e802f4e5c00b40978882019c11d4017843a026c09b80170816012c18b809724a211042eb806706161ea434f830d0e6a4bcc0cf823b9e8e15441fc80f91d8e02eca44814a83731d64959419f85f20b24299807f07b6130c3c68791176d04de04b821d24a2026c0338b1d12ed005e18b8097043a494404d85d7088208ec09b806703720c841c282cb06264e24102807f1dd6019c2468487002e162c0cf800e8597019c0708e710596118c2448b330af90c8618e8a7114c617c49e942cb863a29745318a7104970e2c52041378882175c025824313a604dc10281e5087e092c3c792fa8477114c121854c843b026c2eb83171bca036c3e2821d088207942a883f92b0e02ec0c5811b0462161a10ec09b0bae025c9d081a5272e048418d8a7914e605862f8884e82430c6c543410587fe353204dc097062e45343e282fd05f6037403581ef24a1025e10e831702c2038404d8de50f8a0a9c04b80fba4e20c4204bc09b01b61f146f282a71da23e740fd8381229a069407f821d02c2038418b8219024211040f283210aa222cc1fc885b013e02ec0738175029601e404b409b862e05ac18c827b01f6026c8a6806b01ba0bf204dc31702d60c6413d844101f63b4408282fd08a615341bc8727013601e425f8242820b019c082816b163a0c6413d80fb1da21f92082c16b063209ec07d8ed1043a0584070831712ce04142a38cd913a504160b5831904f603ec768831708820de410e816101c24d3407a810504760c3c1888209040a01fc6ac83d707b6094423184c309e2372c339829f1f0213e415d423b862e05ac18c827b08821ea204dc31904f608740618673071608ec0fd809b061908ee3398245043a0584070831904f64d3407a823b012d0876264816b063209ec51481f3224e08f406e8f772299058610e816104f60c640b58de501b61f142c782a7229a3b445af4161862e08749cb867301f63b44090844108a60374035840b03f60b2c03f8161091a3baa229c2fd1fc6154210ed3970439110628b80d5074e0b2e10282ca843b030c18b821d03f6145c04d87a9061a09ec2208eab063203cc0b5430d8a4e145c18b939d00960c2c1bc914d061a15447a390e307f203e42c1831104121592186c2f908c60b24246807e86170c5c7d482fc8137145c18b84bf01ba036c0b5804b063209ec07d8ed101360de44bb8a1d05f631fc21b9143010a052207dc37f0aad026e33984bf01b605ac18c827b01ba0c5c07d82fb18fe10dc0ec8251002a17ac185809b061a50444d9845301ea526496189a2813707e497b809a86174d3418880f503f24bda07dc4bf01b605ac18c827b0a2e19cc18b914d05f214cc2f582c900fe03ec9a6831101ea07e497b8d5904a103ee13d867301f60c2c186933f03f2026c00792f708b60942185c30b26ce0e92164c20505922072299c54707f2274c763820505930c44125819905920e9225fc517062e0bfc17e82a706f245341c08ed11f3a15342a8816b07f20c6413d8f471d8e03e429d814b017508763398317012e05862aa8c7b14820e141c5872706f206941ad8e3f05fa0bec10e81612b3e00fc9a68c7f0021025e2aa8317097e036c0b5831904f6036c018852704860aec87184630002431404b897a897f00c429385550ce60914061831705fa16842a88379229a438c25f80010b06065c6ee8ff9262e10e4155452d8312494a294c213059513ce2f58fd489d317b440c44dba1ca0cc2257c7a30686169a168c38b0fea0b444d0825d12ae50ca255c4970b05129e00a8251048a030c0da83030e2e254224ecc3f0aed10de97a807e886b193c3268d3e88431244381440f827a0f347b8814487bb06541d743cd8932193437e43498c8e1da41a443b98dfa124403543a98fd634c431143618b123ce21acc5650b050d2624b86fc868f18fc668433b8922160a193c73f262d0b9e09e800085c7140c283858285bf07cc191945c85af05142be419383260c5216ac6ad0c7e1d8446388fd1eaa2094a26843526550b46283838b0fea268445884c102e10ab6192948a852f14643d44287932a268c2e042679c1628ca110c0190c9210dc6bc83dc81a718fc3568db88113028c29a405d87be21b2013c8950afd0056128808901ea18dc013867300f2017400a80c30e0e05fc9cb824701a607ec1aa850d113a1e944c788a1114630343e780610b4e1c9c1b18245024e14e46cc40d3804e19cc00a817f0112) (ReplayFast.packedGroup 6 0x26145a788f112fe22c44578c2900960de41b1818f070a066c5388a9b155a2bbc0be8033229a175c1bc8a9b0a2e155439a92ff0f5206e457485b3110a37a4191819f012d06e69ab823b1bd21544020888507be2e1a0cdc385013a5464a5f838b26ae29746a785111bd1014e28b838106f2186c6ac8c710f5203e402980ba831f25f44c48bcb105a0edc5f5817882a300cc1bc914d06fe00fc0c7801701ee175c07d87b1131220b44c38e7512fa2f2c4c28b4f12fe255c2aa84a106c605441c2819b037229c454d8aad15de306c1c483870b661f0449486071bfd06e61c7838d07165334a5f8a5d1a9e06c461d80771136542ca658689078a070c158419ba29a145c3d487350bae08ec1ba85510aca0f542c1418f8a2e1ea439a85d70922193c6ac858301f2148c2b281b928e644120a8c97f12fa261c4c488af179630c4416801f076a0edc0a88179836229c20a8c17b036206bc1d88a5c807f00cc8a685d709420de41b180f7002e090c4e981bb007e1ec40a886d712fa32845e5897f1162052c092817900e337b41c5807109ae3c6c546415192fa32845e581bb029604940a8817995362ab456583870bce00b48f490dd082e12d20a8c3851bda021c1c587e91dbe0ecc546414b92fa26245e5882d1b3a049201fc5d7006200fc10e854c824b298c52e8df714e101c61c7838d0716206454688bf198500fe01880710a9900ce3e29397002e03dc0a5803f0a7e3b442ab87af130e39d44be8bcb12fe22c409287d70d0617642938033007604440a4850d0bf637b42d2873f08f21c0414d813682972cac01f41239cde3bb201fd3970f8a00cc01f81230a4e3b4429f814b0b02153c1fa830103d203e45ca8579017610b40cb85968297048c7688527006600fc07b80170aae3a347a981490f6225f45e5814b013a1adc4be8987179639d45f58ded0fd20ea2091c03f006603dc09185550519048e019803f02a20b6407b80170fc61f942f18ee50e0e1e2439b830105fa076419182a924e2073c0bc83df0d4a2cdc3d781231aba25f40d293cb1e7505e6024855108e226d486a8411221a3c620a8c033007e0b6407b801700621f8c3f28fa70a9a154438387850ef20f7c1fa8459060207640a6813d0276072c3548b370f5e048c6ae897d15b653349ff8ad8829b00047fa857c807f005c07b8033029a3ea40a887af130e30c44be8bcb0a4e160428b80bd0f5200fc04e8a7126d206c42f28d7082a3327c588414d806603dc00b8fa90a4e3b442a485450aae01240a4814d0f6225f44c38bcb194239d404381110d6e27f478d414d81ee3ea42938ed10aae052400b87b7029725fc4be898711622f2c73a8115022105265388a87034a305208ac50d17d617ec8c94111834a166a043d49929f62faa042c1a50c4501c60188463088e152a019c7c5010a00cc768872d0d0614fc2ec8527022204541808a0d1ab20a6c07c80bb00e2014e0cd814b0afe021c029407180e235ec37d81b8822b3b443968b990a7e175c121854f2476438ca5293530601044604280331da21cb4341853f198903f632687591ede4a2424a826b001d02169cb87c500662e6429f85d7175e005c01980f717323b442ab87b7130e30c400f897d17960a1429f85d90a4e03f42a78301048607a42aa81490f52122c0428111022905264c4882d130e30c44be8bcb1bd205245568a71153637fc2f685e9110905264c38e7512fa2f2c5f585eb202a546448e8fd107421892088c30103d21ea42458469010a1924a838385072e4d542bf85e517d64da207ec0f7002e00cc5cc8ed10f6e25f45e582850a7e149c05e80fd029a327c01f809d022100fe2a2853f0bb2149c136803f00fe0bec1eb8e990af64dec183814906b50536019853f0f5104465568aef022229c207ec01701ee1edc4c38c31003e39d44be8ca112fe22c411d8b37029a06942cd86250a1a47a459881791fb603f42d285a708f6063c0a886f71c1e485a11dcc9f0f5106962f385eb159505365518ac100c22b6208ac1490ca104463db8987186225f45e58ae1036212ec08581111bd2038464080af17b6076457481f9279e1124759409d8bd65262019c7e50066145c4bc811480671f9404e87c50066053204ece630139053612182c882472b847de8ae8822b145c019855081ef005c07b8125022a0d8c1bc87db01f61f640919397229a04943ed810502d6102c0fd83790e4e0d8c339838b29b23172082c0db0209048e9cb87270ce60e2c09181fb06aa31744d189a9194a20b46cf816b1bca036c192814d0a0603542ae81cb2905053662e89a31282030c2a883df21c624e2091c6730a2e026c6ac8c710aa205ac8718d9f06a6574208ad3970f8a05ac0d8811501ee1b5c13b86730e3e0b643f286830186149c76885d9029a17ac2ab8b3904f603d4317803b03f614346648625126624bc6528bcb12e203f46d18055128d00ee2c08d5918e2538c07c842d007602ec0cd8578822b03dc00b82450f8a05ac9cb871f0ce61f940d885271da217ac2ab862504f624cc497804110d22f2c0888da30fde02f4393838508d103de07b8ed106fe1f140b581b10aae09ec5cc832d018609442938015002e4e5c33985eb0246111408a81fb0a1a33243128191126624bc23f847d194a2f2c78d8063123a109208ac017002a03dc2938ed106fe2e64061832d0f8a)) (q (ReplayFast.packedGroup 6 0x2a1c82c8aad0d6e0e8453880eb064a0b421d0c97f17a6261455e8ae113d20db454d82ef05da21ec0d3436d931220b44bf8bd30f920cdc125838523060db21c0c32f03c24c521b6c1b11aaa45a203ac0750f590c2e31180a505b311f427b80c710b2241a0d9c5070fd61fbc7a28f5f0e8e0eac0d9862510e624cc498890d04d722c429886cd222501d603a826b12fa2f2c3f5897f11622f4c00b8f451ebe0c2c5598adb0a0e1d1c16c8530861701d413580170616280c55b430b92fa2f2c48e87eb12fe22c4529874712020c2c26089871cea25fc5e98e1f06d90c2e4be8bcb1dfa3d7c3f78385002e2ad41258a8a80eb1eb403a826b12fa2f2c1858adb1dfa2b621aeca2111860eda185c30b12fa2f2c135807529320a343f7430b92fa2f2c1358075002e2cdc1ae949906162b8c9d789871cea32844bf8bd3158a4b3c282860f1b9e3e441ba437f918619c21bac6851176050405486290362059a185c9871cea25f45e5897f0fde0e140dc8bcb0fd61d1c77e89d90d0a24747ec8ca117a630d456186c70a0a0c2a1aecab72a422ad203ac0750f590b463d489c70a3901d61358075002e25f45e58f5f0fde09b454840758f5a01d44be8bcb05a209ac00b87ef070a0d4e28c84c50f520dd42b242d184d625f433f82d1158a2f2c3f5891d0d0a3aec08d42d192fe2f4c4c38e751fb225f45e58f5f186a005c3f787eb0d0a0e145078631197e4d5c1258a73151a50147c882d10cba077e0ef865a861722ec7c880a905a2059c69281b105730504314407584d60ae466a8519002e3d7c3f78a8b070a01d215cc7ad002e2abc4be8bcb1ebe3174545826d870a092e1bc824a84d717ac1a9830b0a32005c1ae826b05721eb44be8bcb1d0e1fb41368a90857317d42fb8353002e0c2c28c835d04d62cdc424838507160e340dc8bb300ee1f0c5498a9514ba222c44d88ff0f5a0c744bf8985277630d44ab8b4f01160f1495382b8862701dc1d088a9054d09ae2fb85f50bca277471687e90f5209ac571874d0f5a26145a7832107d20c4a190cd4901e607e46b3857e86271eb44c4882d1442261c73a897f17a61f0c4838a6b16620f041db877d06264812135cb370e821d245078321063a0c6c5348f7901e61a3c135857e86bb2adc55a9549070a0e2c0dc8a8a86a70c2c19dc5e50a32005c262430b8bee17d42f88ac51582403c18593df0e821eb45e4897f130a25f461a8957169e2f2ca0691ff1a423a1c19cc99d00ee0f1444b88bf11160ae4953808a8617005c2f88aaf15820ce4a7c830b1d0e268c6148474861717c439f833b063a4b1c1858a62867717dc50785f50e920e2c2f889cd06410ce600b85f115820cec3d8833912fa2f2c3f68385183204f415985b901d6158c3d4433ba58e1ae430f43398bea17dc3a48a0f0fd217c44e68017155e0c863d8897f130e262461a8bd31cea20b44808d6d061a19740af83a109ee0edc189c3ed1c390c3638691bb0cb501b628c93dd00da0de458e813d22850c2e07588c6860f4bcc632855a85e3149419d42d9a2262dec0d942d79f3615a4292914d1fed078e96e81e30ad23012168c5f10e1a0b2e05a865c8593094431b801504ee0b42082c52d072a0b0408242bda3fe2b0a158c6b912a50aae35884311b523642154c6cb145207cc893816d26fa30143cd42a787763c841db421d962a0874034883084030714100429b97723a1a146c01704db0e140dc426b87ae1942125ce3f26ae0accacf927684870de45cd42318a0e3e4210ecb150771073e28e87a883732ecc159419f83ea0f1a0cdc51d05ad02de6598415053e13f405b418fa77a0c520c5c061159505e68818b6e82bf0e84315414b835e332a092c9871cea06c41e081ad06e618a208dc0770e9d041615e814680af1ea432587a900ae19241cb839901f24d542bf40fb8362310a07bc44d1e9d038e2488001012f103c0a18758810f05b40b1803f8aa2438c0004033829a154200bd397006645342eb80f7007e4e8408280db06fe0de41b18017064a1ec44be8989179632844168097010e046c5f583b7155a2b2c0d0806123d22ba40708ce70ee5025e00b80f7006645342eb80fb007e04149d087b112fa32845e58de503b20c942508379012e038c08dc385034a046c5658f5f1519046e7d291e881c725fc4be8989186a2f2c4168beb13d22b8454d8aad15962bbc0af86311ae9025e01f83251bca00cc8a685d701ee4e8408280db07020de401885510e6a0f540a68583031639c47fc8ecd02360c4c118804c810f1cac2eb80310922160c0008ff9032e1d6498b403fa72e00fa038c1c1004500fe04b8033229a00fc20584450bae03ec250837906c603dc00b87b112fe25f44c38989029622c45e58ca11cea20b409280870dae01c454d8acb070e309c28681a503623b3c7cc8628810f2f2c205808715c22a6c5658aef0c62143477581a5113a11e41a185ac810f37b4043873f0fd21adc39a835c812f00cc8a6803f08160ffc2eb837906c603dc00b80310aa202f417a84630922123403f81bb27ba1ec44c2897d130e025c5a78bcb18620e1400f815114e22a6c5658aef18360e1c61381b1021603840718313121e07e4a9f4151871653e4a4c409792fa26245e5882d076e2cc40bc8053a942526201fc033007e0544029801701ee1ec44c38c31003e2624416897d1796) (q (ReplayFast.packedGroup 6 0x7b40e7406d80ea005c0da806d0ce60944061832d02fe024c05641bb836a141c0d882331c4e16a40c880bd12620f7c18184791162088435b8431222636a40938d791ea102b628385eb04a209dc07a801100c63edc5f080b1134626844d384ef015a24344ab8e751f2214bc43194331cba188c1f38373038e096c1984093802e06d428386730bd6030c04989a31342269c277890d113e22c473a8f911c3e14c42d28e27061501b603a801702fe0944061806d01ea19cc00881df036a1e8c0df850303760b4c2b281e0837701d43398251002e05fc196806d002203d40da81df0f4606fc0dd89a112ae1b9423c89a71cea268c711830702d6389c2858509002203d406185e50bea17dc17187db0fae089c13d95b909b507860798fdd0afe162420889810489077e00b80750ce606d40bf8251065a030c03680f50022069c28c83070376268c4d0890d113e255c372847903be05ac19282d303c20d620efc0750ce6094400b817f065a01b400881b5018603d40d381bb1342255c37284791346227ca1981c704ae24347c88519182e077c2c1851f042a1c9c12e8328842b0de46bd41df8ad21494297853100d60a1414c41bb8ce63a1c3f6828d0e4d069e13b81fb06aa06fc67793a7194e02a44d189a1121a32944ab8f91218e50cc372841f038e1202036c075002e06d4036850503f609440bf8519018606d4262835327ba1ea428f85230c9203ac04c876101f205ac5ed827b034e091416e81d512a215ec4a2841111e642ca0d3c6b708621aa2036c075002e05fc128832d034e06ec28c8673018606d413b809300da4f744d189a1134a269c4d487271282243444f89571cea20b47c88fd90f5213141a981a10c92159410a816b01f20abc1888bdb062e09ec6cf887b12a20cf451287470dcd06ee0fd86730186005c0da809313462504652903b218e0384208934d12a2091435b8da90a3a1ea4075826f0501069e03a833b06a9068681389510489024e7af87ef04da1c9a03ac07508d6005c03a8abd15c22bbc318897f130a261c4c48c3517a622c46058b4f1cea20b404985071c3e08c445d852f0a620f9c0528e5d0a0e06847ec8e270b4a0b6431141a1814a2ab457081a50bd206ec57481a102420c7451f8a70834302f455689e90392275c0d38a87034206c4538832f06c106ee0528ae1015e04840dd81c9835e056c3be83bd076e240415a87f683772ab44f481a7036229c40638f33044a21420d3c6310c560dcc082c70d1a8a196a049c1a700ea2b845778631012603ee4be8ca1130a2d3c4bf8017157a2b8418b8121063a29c4057846515d206e434a8acb1692431c1ef85af08221b4402394a8812701d40d38ae115de024c57480fb020906e628c81b881f714644c28b4f01f629c40dcc32103530b4c2b2410592fe005c55e8ae115d2261c73a8fd912fa18c44f48695159622ec88880a9020a2a6c1b68e0f03520e843c0410595d2005c55e8cbb083e4444054897d1942183c4bf8c3515c235b44c38e751fb226244168985169e302c4f487c9066e04145388283150e4a9c1bf89d6820b03940824093834e005c03a8abd130e39d47ec897f17a630d45708aef0c6227a46b681b90a324f7407d8a711e662ab42d78d250e1a1bdc42b80931d4106e64bf8c35157a2bbc57089871cea3f6431889e90d2a2b2c45d9111015206e454d82ed015e2a1c0ef878083732b84318824a834f01d457782d1070214645708ae90bca26145a781a7063a0ea20d3c07515de0b441c0851915c22ba42f28985169e0ea403a8aef05a20e0400b81a703722a6c3d1855512fe30d455e8ae115d235b44c4882d130e39d46188985169e30a431889e903620e840dd8a87276e0ec41b39051018a18ac1de83b71086087c11189f1068a072442243b18a1614244c28b4f12fe30d432e89c311c621045bf84fa8377005c03a8aef15c20b4457481b1074203fc1c081a703722a6c183851912fe30d455e8d6d0bca262441689871cea26145a789e904321ea40dd83670c5616d46f583b7099625ac45241bb8432197436e8841115206ec6f5865106c60f6c11387d705c506e628c8ae115d217944c28b4f002e06e41d4c32114e10a0e1bc832f288a4c5417d80d70a4a198a0dcc51912fe30d455e8ae115d235b42f28989105a261c6188bd313d206c40dc835d07320e5c062800f0a6e042c2d780e105050e864c4882d12fe30d41d041a7860e14644bf8c35157a2bbc5708ae91ada17944c4882d130a2d3c5e9863113d222ec1908a710362305c1ae8a9b05de0bb41d48323034e2a1a1d4c2ed05de255c5e9863103c22d242c1849308f21c3412e86e886bb1f2419b81b9070a0d721d0c70d1a8a2df21c0c97f002e2af45708ae90c6227a434a8acb117617cc1b681059536005c55e897d19422ba4307897f17a61f24183810502420c741c08a7086db18c44be8ca10c1e25fc45d8985169e255c5e98c3505de0bb412f919d057e2f340b381a7a54e069a12fc41f121e206c12f874511f6351a082c97f186a2b845748d6d131220b44be8ca1130a2d3c5e989e9020a28848c188c30cba16d43fb424b957a2b844bf8bd31f2227a4125841d06da0e641cb8aad14e21d8435b80eb1049077e318870d03bd0b462f2807515de005c057812109ca25fc57086310d2a2b2c45d897f186a2af457080af1ada) (ReplayFast.packedGroup 6 0x14c04e8017019e533404e838b15161c7c0568a930c5e1eb44bf898512fa2d3c6508131062e0c6c18e8a7314ba11940dc852509225014a7c91e5169213fc3c34131871602740568a930f5a261c73a897d179626145a7838f071a0e140988fd902cd071ea618000838720c4248806900ce0f3410e93170c9e0d5c7fc41b38f5a261c73a8fd9293a056a0c9c71f10620544248875903260eba0b3c62f013a1c7c7a68fd50e7e0f340ad883102a2019c0348491043a4c5c959864f1ff20b341ab415b8ad21494909819e82630e143f494f9277614640fc861b0f52056c18a410b9442067a067c167019e014c085831b063a04c418b805305ae19fc38f87ad27a625f42f28bcb1d0e1cfc1e681510ad214943ed806b05f607bc63a92508263027438f8a9114e629743d68465130a25f4034849102fe2d3c5e585e503721fcc7fc83268217027438f87b112fe26144be898917a622bc5a78bcb105a042c7af8e870726024c1c88c2318ba179439f881902a20f3443985690a4a01ac142819f13aa2b0428c861b0f5203e404f862d0afe04c4411841105da0d3c0e1868a833f1fdc42887b112fe2f4c1e9883f0cba38141e090868217042c548415b8c9a03e2085c989105a28844e08987186225f45e58985169e1fb43f78c230d0a3174690873f29f21fdc40183cd0a3206e442f861b14ba027c0d883c101d20edc085815b0cb9059e029809d0e3e02b4549816706360c7453f8a6908ca05fc2f293d282ff1244292871f02a20ebc3ac81950d75059e36b87b112fa26245e5882d1ebe3a1c61183930bca4f7c39f811b02a2146415b85250c360eec0d88a6908ca12e20a8c83100ce0bc43d3821c819f014c04e801715662a2c0568ab513921eb44c2897d13124f4c5a78bcb105a17d42f885f71a422abc40c81b914c20c74058cd9f0782044a056c71f0eaa191c37e84911672150c418409d8e3e025c04e85250922038c51a851c813b35bc96f892106b60d7c28e839904e2003c03584970ad20b9a048c56900d5008e0488f910045024e0d78367076d008e0118a37163502463178841144e257c58d8eb907de1c6203ac5f50bee0c4a036c4fb03b63712029c053002e05fc0368075036a141c33985eb04a2024407a80110c6e018c1648fb701622684393812712ae0de42fe86e6812306d4283872f1be61ab431f886d04d20f7c393852f14ea242203ac053002e05fc03680750ce61c9c1c58251036a054404980f5002218dc8ff89a31342269c4d489571cea20b4373826104ba024404e87a3019e0c94099409d8122243404980f5071606d444f82ef067a24dc2898519039a15945ab82d3082602ca048c5e5039a0d5203ac05304a219cc00b817f036a01b4329807501ea00440e7863703f60d549d385051346268474a8ca7121a255c3728b791bb501d629e80ac80a7014c036872f002e01d40488abd15de1eb42838a9b12fe26144c3898917a622c45a78c311cea20b4298852f1cba02f41ef886d15d225d417782ed145a28a454393b7013a37fc2d290b5018e11f42c9409d950e39744f481a50bce17a425c88030f8629c440d8907036222141f2877c812301d4029806d0e5e005c04887ad0a0e25fc4be8bd3179614bc02e809c81234b64545407580da024403a87b11922048203ac09100ea2ba40298017157a01b4283897f17a614c405e89871cea39744c4882d130a2d3c5778975116227a419b8c9106f242748e08a870a720c940938a71276e444c2d58c17007a17a4170839521d5024619b805300da1cbc0b3850700ea0244571818f13462434614852f1f8e0f7c7ca8a80831f17ac5f586c91e8a21cc0c7893112fe3a0c312418f8a0e2f4c135409199aa17ac3f5891d0e8e3d140d988190f624c44439897f0d9a02420b3c053002e01d43bb8e4080eb014c036872f002e37cc356863f04d1014e036805315de01d40b381c729a1059e4d18c290f62054418d8a8080eb01b403a853d039d01d60298aef00da1cbc56285f112f614946ff82ad14d5014e029862d052e059c029863700da01d457493df230d01d631680751be5059e029862d052e067a056c72f031e37ca029c05300da02b429e81cf0a322d5c00b81cd02a212e49b540ad80a602b403680170d2a2b2c0ef8ae9033e2a6c0a889e902422a1c3d892c112fe26144be898713120bbc1768bd312ae2d3c6508e75105a4edc0b393c7121e32ea0b3c5f30bde097c2af8167182e208c1b2855882a30c1c3978c6b224e28a47ca87a70fb605420cfc053015a2b2c036872f192225ec09085690a4a366c0cf806a83bf024c0364053838e014a0e7c51916ae1ea4321836b028a073c0cd8565072e4e2a0e7c1e30fb6006a0e3c06d0a7a146439780170f5211cc1b581c7039a17942b29499134630a43d8831724a2082418841cd8a321ea41b5847316ae1cbc2bf857903aa1b0c1548459016619f417981f50ab61f920e3c379003625ea029c06d0126071c66a805282a3111c231405382a2014a0e3c0ad00da1cbc00b8c9112f615a429282ad00d60b0c92881f50f624704631897f12fa02f41c28bd31796370415e41bf8e7e3a5a0c7c86d0c7e1ab43d4851d042607ac0e68da90d4a0b5476a818e815b005c55e806d01261ddc55a8bdd0bca17c455785190f5211cc9f58a610822362c4c28b4f1499024e1448df280eb))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c34a802d00a625fc5e98531017a28a44c38e751cba00bc4058b551cfe1cbc63285e505d6166c04ec4e3176a1aec007402f930e39d44be8ca10bce47a40a58aff20d6492a016c7ad000e014c00b8079155e179c0178a8b013a2ad4a058ab713921f9c34a897f130a25f44c388bb169e328473a82ef05da539c01682a914ee4edc242890e805f001c00b8379073600bc89d8c5f046a0b0c631823724fe0b347fc830506290276029805b8e5e016a048c3230d65014e003800b00a501be005800680a7001c3f3801716aa202c0d18e7f0bca4bcc34a805315662b046ff8a67064a1f747f587d50746016e003880b1cfe32cc0b4829e80a7008c00b800710164bcc02987e703461a545aa85e51cfe016c56290591bfe2a9c53580b700dd016e0118053000e005c3f381a30d2a2d542f2807901221eb4318897f12fa26245e988b11176383c4168231172e14bc29885a70b4a12bc177817107ce054c095833f08fa205c40f870d00b6206442b82b7018e0c741da4091802e001c3f381a30d2a202c979905916aa179473f8a89151a37fc05b8a5d00df0c943d68feb0faa0bda029c017000e1f9c0d1869516aa179403c89c9156e2a2c55787ad1bfe18c44bf897d130e22c445d8ca11c1e39d42d282ef23d24f1c23f80ce8047001c00b8379073600bc159400780a602442de8641000e005c01181b50a0e19cc2f5806f0e4e0fdc6d18ec9134211e471840918046030c0038017004606d428386730bd6014c36b806f0e4e368c45589a31342269c277890d116239d4298852f1f22444c2d28e2707ce028c2638483018e216447f406f800e005c01181b50a0e19cc2f5837900de242449785311c4e02f4891816a8047001c029801700462af4283809102420c745d28a7115c241643d68aad008e1b4451f895d15950246003801700462af428380530e3e1ec44bf897d17a6328429783df0122190433a886d145a1b0c5748aad00c204045654091800e005c0118abd0a0e1ec44bf8bd30a5e261c73a88b112fa4c444f480530dae2b842d78f9107ce024454d8e0f013a16948898623098e120c0518990813b141c3d8897f17a614bc1f38f9120b2261c73a8e5d131220b44be931113d206942f488ed03922ba4317860b04ce02944288901049a031a048c0170046001c55e85070f6225fc5e98ae11f2226244169311017a27a4029837905fa0c94191814914e2090c0d88c1706ba2ba2034c5eb0a0e25fc4be898712562f4c4588bcb140e39d449b852f0b4a24742ff83c3178d008e011800700a61b5c00b80690bd6213c2f585070122268c4d089a7121a22c473a89370a6214bc2d291131cba188c1e188d90d9902462f585071e8a2fac48e87eb031e0eac08d84d3032101a603487ac8047001c02986d7002e1ec44be8bcb1e8a01a4283802280d325f45e5897f116217ac5f58da3070a2a2c60c81271bfe324c5908a60804717ac5038da3031d001e0298017000e027401140558eaa12da011c6410e3e16f41fb86c31d921244a308831089e0242003c02300a6027439380c30ce61c7c00b80ad01ea18bc034831700aa027c03384a10a4a1244003851905e200042b28e7128e60c3a003c38b0fde269c73a89a301ea06d413b81fb059e14145828ca9194e0bbc176841f000e241c27b8ba70c5206c4073405586aa015428c914d10621ea430d85690c9a01ac2ab8fb480d3008c0618053015a03d43178673013a1c9c1c5871f002e01a43f789a9105a027c29287e506c6367c415816b02fe06a4073c7ef1346329407a81b504ee07ec1678505160a157417782ed04a9033e12080e6813f008c3398053015a0274393838b0fde269c73a89a3194a005c0da871f229a20c42b48e2700d605ac2ab819d064a3aac17d8c7509324d4a034c0ad01ea0274393838b0e3e17941aa85f50be217dc02a8519229a20c43d4861b0ad2193407c806b013e15e42bf839d0822155c25c816b03aa06c423080690fda389463640698e7e1d343e0886101d21e5c16d8f530de60eea02ac5e506aa14641784023819e005c55e805315c21eb44c38e75130a2d3c04e8a9b015a2ba407d8023070a0e241c380551fb201a40d9815b0c46133463640698e3e20c407e849100d21cfc3ad8759028e15940cb81f9038d01a638f8831092201a404e81c3262e0b349594055813a2a6c1c3838915c21eb44c38e75130a2d3c4bf8c3515d218bc36b87c90bca03f42b4852500d60a140988c6d09aa26743fb815b11ae240402a81af0e3234943be413189b2232a07ec71f02a2059c39f81f9028d03ee0678ae100a602b4574862f0f5a048418e80fb14e217940bf846480470b5c55e8ae10f5a262441689871cea26145a7897f17a630d4574809d1536024c510802301fa1f6c7138a71064a06e417e837d159503f657089e90e3e1b5c3e488310942124451b92b507be26f42d7402395c21eb44c4882d15d2288404e8a9b012626145a7897f17a627a438f86d70f921794098814718da07e420884d502ce15a4292806b01fa056c0fe81ff004503f62f281750be603f456585190c364a720b3c71f1062064c0a8849107ba1d62098c5e505ae1eb44c4882d15d21b5c39f83cd02a215a429287db00d604c415b83bb036229c41928c7505f504c626c87ad130a2d3c4f4819f0ea217cc4b48acb0d1a06e41e08a70819f) (ReplayFast.packedGroup 6 0x542029c88700a508ae3d78987186225fc5fd800b00f21b0c085801f02a6014c60687af12fe2fec3e58985169e2a54539920b1bfe28ac38893b70d1a005a097c0b1004e1ebc4bf8bfb01fe01e423983252752089c606812e844f0c946f287c501b607b40f1923501aa15441fe958682a702dc53041518b664edc113412f938202dc54540b182a2009e0978027016202740cd40b1825e009c0cb817b0162221c86f817e825f009c0cb81c302f602c40cb819b025e2e940e6829a825f05fc7e3897d179647fc7af81a904e6073a013c02703a5022617082930455009ead8908d0162009c7578088804f04bc01380b1110e094c01389c1152a08ec53989851a522d3c388870f276e054a097c0b1174a09048468089804e2704545823b0a0e25fc4be8c291a5636d45e98bcb06de0dc42ff8f451a42054c3e08b3f095a21dc044812e848302c401387af12fa261c5e58c310bfe3d14690908d0f82218438e86411d3e2e941208a73151215545f48a5d00823f22141c389104d009e0e981a3016256c401387b112fe25f45fd8bcb0f9643a4383873f0e8253443208ba50dfe1bf422193ad0d863dca013c0b104e61464ad887af12fe25f45fd8bcb0f96526438385e5050611cc5d98d49011a03cc6359411004e4762141c7af12fe2fec3e58987186225f45e58985169e007c8468a951a42482c275409d833a065c04e82818e8213ca139c519175909be65f89c884db2abc3bb8f368217112c11e840c816302c4136817b032e1ebc4be8bcb039e3d7a058c0b104da066c0bd8197030a06743d6897d13122f2c4168391072636ec0e18093021509b63d7897f186a2fec64c95dd2902074c317897f17f61f2c3898715130e39d44be8bcb130a2d3c135ccb11e9a09a63e58a1f15ed074e8468a9a8163074c0d7819b02f6065c0c2862f0f5e26144be8989169e2f2c4168f4d19620e4c40c826904c202c40cf4269832e05ec3d7897d17960e4c4c28b4f12fe255c10c81630115074e0e987af12fe26145a7897d1796261c73a8261211a099e61a8c9917f62a4c54d8a9114ba32c4ad687290b2109860378de483a70864130836903a6058e19185171ab21ea430d8c71086a03e42d880bb02c6063a130ca9313822a6c0ad8a9084bf134445e425b8c7e133a12bc73f1e6d095628b8bac81d3073c0c8819b032603a41cf41e7840a079a0b7c6c30b021034201845f02de11dc27f8220849f09841a685a30dd1089e0208226837f06448cc81bf1e3509363b093308497070c8f6819080530e640144247895a0dbc592424398fa1b141e4864109c109065498a8d151224fc92d423b9f8e29ca053c0a70369015e2b28056846f313c3e542359b762f4c0c881cf03aa017c8638dcf0fd624dc34083748467145c3d48b570c860dac03f83be846315bc0354227925a1f2a112c19b039e3bf40d441318ade15c403540ed8e0e0054476801d8eaa191c00e86fd02623dcc1584007800e03b2110c0070b3100de0038036843f001c139421d800e296a01ac0070069085e0038450841f001c1074215800e16320ffc0071db507f6003958a83eb001c5a641eb800e3a8a0f1c007252507860038eee83bf001c69d41d5800e523208cc007023107460039304839f001c9f141cd800e511a0e3c00708dd070e00394c68367001ca0d405f800e017a0d7c00713c906a60038aec8347001c12741a1800e091a0cfc00714dd06760038aba8337001c5734197800e2bd20c9c007155506460038ac8831f001c1c14185800e2b7a0bfc007150905ee0038a9882eb1c5462241718e2636d2071c5710e42038a0b4c56502cf125c1d6408b800e2b9c7a6880311121f0c47f8aed288e018c045868882b71ebc4be8bcb130a2d3c658897f2b5a18bc61a8bfb02b62624416816702f60e3cad7848f054d059e3008b6282b71c543e682910cb5054e3d7897d179626b4300865c82a334540058cf0826304c43c94149871a3fc20a3c7070156191c3aa86ff0dfa110c35b8f731102254a08dd015023504c67b986fc824f32845e5850d0bf6466460f8faf123a046a080cf45141e569452940fd865625fa07dc5190341029e0038673048e0d5405381fa81d318149e981851db9039e0e880b6812f04f47948096816f02dc3d640719d724ad41498070819f1ec44be8ca117963ebc5f940c786920f3421d8dab0a3a2ce205bca4f12fd02b62c184990335028e2fa87471fa9027e59b8b06813b01a43d6408d8a324102037c2d3053a3522017c5190aca00ba02dc517047500be255857d0286003a016ca911516349454440238a0e3caa004c4b10935001e00381a30011005e2f484e88013008c02d802d002e06d40fd8355000e01bc4058b551cfe1cbc6328009005d016e02d802280df28a41548091017a091423680f48047001c005802d018601bc07a809f04f618bc011872706aa001c03c8017036a141c00a82510ede202c73f808d25e63194175816b064a1f7404e409f805a005c0da80c303f60d5403780f51c1a0914191800700f2005c4058b550da24bcc7f58595163a13fc3c98763053e1db2037c02d000e005c0fd806f094e202c05b408d8a0e16a41f385070466310471380c11386355c499402d800e002c00381a30059014e19181f3011a3524a2e402d805a1eb2017ca2d05d6085c2718bb51abd00b600b800700f2)) (q (ReplayFast.packedGroup 6 0x7e4a088ecd074a35e43d680550106261420883d7169e319c9d48184802f021c06388870f5a25fc4c2897d130e2fec5a78bcb1cea05dc00b4087810e068c0098317014203649d49127145211cc16f81b302da08240c782e9048503663d6897f130a25f44c38c3517f62d3c5e58e75193208743e5951b29021c5438985ff196209a2050c087002606dc18e8a7104a62972043c0870142031e3d6897f12fa2fec5e595dd2a3643a4063874129022e94a6840c78f5a25fc5fd87cb17a609bc4c38e7512fa2f2c4c28b4f0c5e1c54389826a8143004c050831d1232297200bc013063a099c00b8a708143146451f82d3176603cc2b283a50afe06544f683ac810f004c44380a1010e0c745388a5d02c2298a043c013062e110427687c51bca06cc0f181ef010e01aa050c01302c602ac0db83e9063a29a45388a5d0e823d5a04fc7ad12fe25f45e98ca104de02dc55a8aaf24b62a72049ca87063e29c202ac43d1601005e1c98bfb21de29a44dc8a671b7609d2009c09f0126005c0098055032201e428687b312fa32840ff40178026027c049819100aa005c3d8897d194218fc03c875d1e823da2049c01702e6004a02ac09f02f6005c009818500aa064c3d7897d00f225fc61a8989105a05cc0c8850d1c1e32844ab80d90fce06bc33f800b035204647a78d25040e196c1f583e3033a0bbc0ec8817103637944b4819f012646ec357836703560eda049c3410dce0b046fa875280ab1ebc4bf897d130e328473a817300f206442868c3508aa05fc06c8185001606a408c8f4f1176196c17785e70296119c1624013813e065c00b80930d5a031c02a809f002e18fc3d480131c861ecc6bc897d1796092a02ac0170126031c08d80550d5a02e452a803100d603742b7855107fa02841098dd519f209fc0eb40c7802e024c04f81970386061c94b82ab032102c621885190a4631da049c09f02f6065c06381930f5e25f45e58989105a25fc61a81c3002e065c6118f5f030a06bc0e785eb0d0a024c08581a902320c345dd80b0818f027c0cb817b030e057c063819c830f057c04f819702f6005c3d8897d17963d7c2f284e5039d057e04f81970386005c0cb80450277073c9e940c78a0e06142f587b1177201a44bf8beb0c6222c425788ba8163197441e84dc813f1ec44bf8bfb0f96005c04f870710da0f7c00b809f018e18fc3d485030161046e3568e430b6d044e0d18cfb0a01031e04f80170d5a02e452a806b01ba031c68a87cd06c637545f740c7802e027c3838ffb03da2fba02ac6ad01721c944fc8054805b02ac61a8bfb0f9a343c1b48a910c6200b204fc09f19f902561b18094813f002c0e9809f0f5e1b5c00b867f130e39d44be8bcb17d637b416086850235027e04f81130f5e25fc61a8bd317f604ec06387071e521f341b1814f06d22a245458a91005a29cc6f388c522d640443198ff314b9031e00b875502be027c063415f8a322ce400b4099976635241098099019a522209dc017024b00c459c411399ce005a085c5191671035628e81e5238502e631f94ac81631ec44bf8bd317f614bcaec40a182760532040c20d0646020204fc017013e03646da409f8346005c35b809f01421ec44bf897d17a62fec5e587cb0e0e02c42dd863f012221b4a5683df16124f6422b90e90e7e23f2058c6b70c8e1d546738f550f2a280417540a18346005c35b843111da36a46bc87b112fe2fec2dd87cb0c7e239438382a10939027e0d1801717c61ec44bf8bfb0b761adc323875519ce32bc6e68f55042610ac15280d500fe117422b854e808b4dc458840278806036c2c790cf0aa6035472c80451ba9005e0588027001606a40bd819b00f2083c0bf823f033e07840e3897f130a25f44c38989169e32846188e75105a4edc04f8017032616cc0308e5d1109005e0f0819f088a1b0c00b810b0322179c10b401797a606bc0ce8507182e37fc31585e9002e3c0c1b9811304ba0b9204fc17f0336002c0d48985169e4edc4c4882d130e39d4618897f12ae30d431b81af00f2061404f92a70782155405c886302be049442e84bb0cb222140c380a1035a26ea092c3c1131220b44c38e75024a0dcc2f6812906ce0724425423f8162066c0138079047e09040c987b312fa328403081810321090611f86c3047e083c058802700f20c940c082271e4e06440ce92350bce0384888423f841e02c40138079030a1ebc4bf8bd3013e0984217821f842a064a04fc7af130e39d44be8ca1030a05fc0cd800b00f2064408f850d0bce47a40a58fbd1636027c86684670152270a107c0b10336009c03c821f041e08fc0c987b712fa32840308053032108fe362812e841f02c410f81e1033e0864013800b035205ec0cd8079030a083c3d8897f130a26241d08c3512ae2d3c41680b906462df443181d905f60d8c14185b5154a37aa10fc21f047707cc3628a9e843f02c40cd802700f206143d7897f17a608ac0c9821f036e0852115c6d109da011c0ce895d147e0642097c1f311a628a489383231cb606cc0b6830f00d60a7c174876309fa08fa058c027001604bc058802700f21ebc4bf898717f630c410e801f211a1ebc4bf8bfb152a2a343e58a2b0c6e15d2058c12f0162009c00587af12fe2fec10e822b00a642343d789871862007c73a8985169e25fc5fd8a9514ba2a2453987cf06e2) (q (ReplayFast.packedGroup 6 0xc8c09d87a901de193421a830f18e20f6202fc0ab00af00c4009800104ca038c04b922d00d60d6c06e856f25e10156ad7866c809b15c42b784191f7100fe2458131006200fa021c0eb074e1ea2000c0130002005e00580348003000400980170476021c021804d033618fc35680b900ae0152026c09d004e001c0c981910f6e37c403040438026005c11d8043009a017c31f86ad0172044a02fc013002e0004021819701fe017c0744001802e08ec02b800102421ebc4bf8bfb00ce18fc35680b91a4e044a01cc5190346190404b917d0072139c2b286f90759019e0008ae900ae2ab40098017047604843d7897d19420ab4398806717d2062c06c4067864a048455e8bff06c60bf417d80bd00de3aa2000c017000218fc35694ad00ae004c11d805582261cc415640018002015c00b823b01fe0154079809e80ab0c9402a400180ae004c00b823b000218fc35694ad0226013638e8c7d06ee04f406b8dd52285011e56180470a0a3eba023cbcb15862ad45718505183e322a016c0af0a3a2eb2000c0b700ae004c00b823b009a0c9423982ad00ce128439880d9022e09f418d818d017a011c05780971ade1084000851d06a200b2023c7ad12fe2f4c137897d179626145a78c2904da36d464b8d17158a1c443cf8046800302bc04b84910a3a03341ad800105f2279a06cc2ad08e61f142b88c6e816f005c02fc51900bd021638e86410071017e23987a880af005c009804388e6397c1564017802e010c0c280870f5e25fc4c2897d17a62d3c04280b7032608540cb8bcb0d0a06740c98ca101fe004c06c805703aa06440e7805f0b7e307c48e80de80af1464169805681b3065c07f8160816f010c042819d030a005c04387af130e39d44be8ca1179626145a7897f032e004c0bd819b013a06e46908234810b010c00b80db010e1ebc4be8bcb032e0c946f289ef039635240c88ea518b9019655a8f4502c9011e5628ac31e9a0a1a021c0ff0026068c023804301e639ec0738707015602dc55e401d8f9633c4383801c8087005c03287ad12fe30d45e98bfb130a302c4c38e7502be03fc5708a870242010a032c01701b6004c19287c513de0d8c05780ab105d011e00b80ff0026111406c89e915c22a1c235812112fe26144c38171186a2f4c5fd88b1181639d4021804700ca2b2c0d28729010a14340a585a5098e0dca021c17113d22af40ef87291a56482c0ba865d1066240c021865703b6210475040d9802e03640b3416586e22d8a032c0db1f3a420c1ff8cf1245a08847dc806502ca24840fb40d9802603cc06c817b8d6e03ac0bd40d981fe039c06c417b849a05de1cc86ba82cf1eb44bf8bfb02bf33c408fc013025e02bc28e4117992e29e206cc7ad12fe30d464c897d179626145a78bfb14ee2acc06c8ab50d0a2dac10d8171022e2d8a023c0db0062163c82d854f0ade15c41fa806b1f7207a40a2848a802f005c0cb8047065e03fc08f92cb070a3b845d980e8823f005c0af40b7803a047a00bc017008e03fc05b80f301ce047c55e40f3935e1f12073c50701e5005e02384ed088a086407f80b7147e039c00b4047808e06140af87ad130a2d3c0cb80ff016e058607481b90335057e276819d032e02dc51f819b039e1eb49e9897f12fa261c1c68bcb194239d411a40b7865e1ae40b040af812e02da023c0470026031c3d6897f130a2f4c5a7815f15c202bc68081b91835057e0af80fc82c33b8410680eb1ab503f607e87ac82bf004c097851d02770794114412f8026025c6b789af0059047e3d6897f186a32644be8bcb130a2d3c5fd8ab3153a2e7c55a872923463d243428cb11076045e50f8258818f036c1d387c51e8e48b407185710aa205341fc8144816f09e4490864f245a1c84210404789da1b440238445043228fc0408211087e147400b80ff0f5a25fc61a8bd317f6326405b8acb15c21a540ef90a10e2a45ec6e08f910d5e029493140b78f5a25fc5fd89af19e200b6009809706b60e141cc93d3001e17940b3401793922af45598aaf156a1eb42f8815b12fe25f44c393d32b5a2f2c73a83ab071e0e3415c401380260c5c00b802d24a202dc0f98a29224e07440b6818f0546079c08b8a29224e05b491981b303e607443628f95025e101a05bc0b7005a004c18e819e816f005c00590e0813311047d0829f103a4cfc2ce830e805b005c0098099018e0c5c016837b258e01e404380d901fe100405b411b88520a7c6e840c7813200b478e8226813300b40098317018d00b6009802d002e002c0f58e7b010d00b608d801700f2002c08f87ad12fe2f4c0168098823f005c005811b074e37943e281b703b20d8c0d981e3057610241e581bd166e047c4178d5d0309046e00b8079023608ac0e3411b802e10bc22a800b023e39ea079cea1004a02da04cc21f0309005e04c8013062e005c0798087258e325c09040f38d7202041069357269a50446ad81990a1e03ac8954099802e004c18b856b24a23f2c1698d4928223b341098d7901e6300404c410b82fe0c7c0cf40d9863629da063c4732751028618e8a6681070c7453440178026005c0418087863605fa041c013002e04840418c97258d00e637e86ff0886124424b80392759020e0099251062e015603789af05f5005e00b8197038604ec00b8013063a067c0cd8317147e0b4c6a48bb30d1e) (ReplayFast.packedGroup 6 0x4edc4c4882d036228ac19a80550082106c0ac951d0cd9015602d85f300a9016e4c38e7518523b645124057803200343d78989105a25f45e58c2900b6015c57193df01460524515868503623b6419a8a5880af1ebc4be8bcb00b600044c38c31003e26244168e7512fe2fec02b405b800229a453593a714c5015e69081b100e501360f986c5058e342c63e80dd1f71006600687af00322ad455e89c9156e008630080208033003c0098887046600043d789871862007c0248e75130a2d3c4bf8bfb001e05bc00c8ae914e22a1c5778aad0c02054200cc7af12fa2f2c0008e8b003100864be8bcb130a2d3c69084eb1a510066534806314d500363d7897f1162003c00c80210c821c745d28abd155e00340d182570109008600c800f0dae1ebc4be8bcb002600b40108070801b0c2428685fb0019008638e86411d3e00040d1810d0e7e37b45388acb1bf22ab200cc00f00131c74009864104e61ea46bc8541003228b40048a34802f01342a8400f8026005c010819700ae0674000819f1b1625f45e5800f035205240c2897f186a35b408c8989105a261c73a8c31063a06bc0f0805b0d0a028c082806502fe1fdc480865d0b8e4142032c001033e0c740cb81af043201bc3f687ef0e9201d202dc021030a003c0d481190002067c18e8057033a362c4c4882d12fe30d40f08105032e028c4be8bcb0d0a3a2c4c28b4f12ae004c19b819b039a32c49d380770f86022c1e2889b11d201b4131400f80261b5c0108057033a00040cf8d8b131220b44be8bcb063a065c0f080690d0a025c007819b00b60e141ad922d06ee124428d405b8fda331c50d400f8042065c02b819d0002067c6c589871cea25f45e581e118761a1436b8069131220b46508985169e25fc5e98c35063a06140d780130c5e32c411a87f70f8620642aa88e9001e05fc0368845182e3e4432e8da71315015e0098057006a008402d819700420192037c38526ad016e037802100b61eb44c38e7500f200040f081cf0c4901be02b801300de00d40008021033e0c740cb81cd09e501be010819b00ae04640d481850002067c009833700f2065c0e6831d0f5e3f549dd897f130a25f461a8957169e2f2c65881f51e9a47fc0c4833880af015c010800b032e0196000819f063a1ebc4c38e750bd6085a010c06f0041016e0098045007d008e00980230c8e00045068279042614a4091824905e635ea012c1010cb9008602d80ab00020084012403380621ea49ee8c9f0c920514019402180421ae402d80ab012a20ba02dc05b00421eb44bf8bfb0346051c3e5405f8046191c50681791b55016e673802080af004c02b8058809f050c35b92bf18f21efc2158144807f145c267805b27ba19240a2803e8047191c28b93dd141900860378023015600840008025a4a236d2011c6d700420004027805f00ca008c04787ad004a25fc4be89c914c22acc55a8a77155e56b44b8408f8002008455e8a8715c227a45748a7101262b2c4888d9b0f5e18bc1f783e7018a03044bf898512fa270c61a8c0b169e328432d89cf219617e40ba881880cb008400092510f5e25fc61a8c99130e39d44be8ca1130a2d3c6058bfb17a6004c057851d009e017c0978abd150e2b845748a7115964f646cd920b0c5e183c9e383c125820f9c05289d680bf013c36b8021000249443d7897f130a25f461a8b4f1796326402f8db51a560a540128abd00ca2aca02fc5190042000492887af12fe30d464c89871cea2fec2aa804f025e2af45438ae115d229c410d862f182a06c41e0920b076218ac82c84cb06e5013e009804f0042016436b800124a21ebc4be805f00e101ee14782931ca5017e010800124a21ebc4bf8c351932261c73a897d179622c40098db51a5604441b1811515c218bc08e40598062038c04b922d06be567c09b404f8042068c00980290a2e186c0778d5900fe02ec09c813f1e5200ec3ac807d0f260e7426f85968053145c0718097245a1a6c1af802f04e208c2010c021002600d40058020804b141c00983370f5a2ffc750897f06e20dbc0128bd317f622c48de87cb095a016437b88ff10ee400c1e1825e804303f402780290f5a25fc61a8c990dae086402f807b00021eb44bf8c35193226145a788b117f62f4c4be8013066e008c8de87cf00e2054c905836f0a5e1f2c06084ad00422c9402c86f7000a18ec8bd88ff10ee22f426a808e80f70c8c10c804f000200a43d6897f186a326402f89871cea25f46508985169e2fec5e980d5025e1a545708ae914e22b2c73693d91a2e3c8c3948f9120b20a6431a8ba30305017e000805f14c100a6014804f0432000419187ad12fe30d45e98bfb1932054c03d805f957a2acc02f8ab4811f120c06540298026025c007c519064600a46b78169001d021e01883230276155c17e8435015a037421b8f2d00d60fe47b3861880df002c01a8012809f39ec055800b009d017e18e815a809f017c0558001009e01bc05080830e2618bc18e89b914c615d43d6404f80be02ac36b87af12fa021c02780719586049c574404f80be1ebc4c28b4f12fa3284043897f186a32644588bfb01561b5c2958219000202745658ae114e2143438a87130c5e013c2fc83e1113a25b404795af02ea1abc038881911be0fc420d82be813b08640ad8ac10a1a17ec0aa4087815601be00980678a2e)))) (q (q (ReplayFast.packedGroup 6 0x40048025003207ec00780f5003e00a412880150c6e000c12291ef18a9000e361840300060012014c00f005a0096004800100321c9c1b480a7000219cc393801f1d0e26845fd8c0d0011007e0008673001e1cfc008801b8346043200cc00f0a32007c00c801b001e08cc00fc0010e4e007c139800e804300243e58cb7132e0e144ad8f64801f0004010800f01ea000406180010ce60004004800d03f617ec28681dd194e0964012838d0e9a4ebc32a8ca9134e0dbc1b99456804b00242868ca70bf607740128db3122e24c44d08061278e05044ef40258012003438a8af70cba02d4497400f800203d433980c30042003c0098251002a004400081fb036a141431781a68027000401b400f8002004c07a80c30ce6003c13d805916d600aa007c0010026008401880c306aa0c8c862800f01c608c401880e3245a021a010c0010012030c01486730bd6003c01b851700260094010816b0362068c0778d590c3601fc05d813f02721d6401d807d1ca238241b18f530efd00a6000802504f6030c33980f516d6004c014802b800200243398015002200ac1c78cb68057000400486730022005412880f5018618bc678800f132a265c2fa894112b620645c986e5117e1292012c0010026030c33980250bd6003c0338036805300a401b402580020024010816b036203d4061862f0ce60c8c01281b5006e094400a801119e2003c94f8cb71b66265c2fb838d126226844ad862b0dca128c0a040258002002400980f50ce600a41288015002236cc4a589a1226900860008013018619cc01085eb001e00dc06d809b2106008c25e922d04422f5c7dc402180120004061802104c206d401b8251001e109c2f2808d05b9008600080130186008407a402380a2026a010c0010012031c51f81b5006e091400a8696802f341c6798582802700040048727003e19cc1c58369006e005c13d801302d606c418c87bc8027002400087270ce60984009401f80020024339801500223d5a00bc00100121c9c339816300270d5487c400f8002002433982510022391a006c00104ed002600081a0800b00c400b400381ba08f42b040018006004c01a80008007002c000c00300020014006800f0122042c3d9897d179632840cb8013004a06fc35680d3073207c2001c0050336065c007800d033a00040cf8d8b12fa2f2c6908985169e25fc0098337001206a40e686370d1229348ff8f4d071e01dc3e18803111623a400f8507233225d40e2887d0402000c06080a91866108a00fc005032e003c0068001033e362c4be8bcb0012004c00d82248013066c0cb8001033e362c4be8bcb1a42261c73a8ca112fe00240ce8235032d0036002800d004606a4000800f0122042c3db897d1796096c0cb814914a621444c38c3117c6064c0cf817f008214ac3568a55017201ac0a781e1019100360068001000a067c18e819b003e06a40028281032d007e00680050026003c026817f0336065c000819f035e190438e80091d3e06440fe8d8b0bf627dc4be400d8026003c00281970002067c01682331b1625f45e58224800b003c0008005062e00343599250801b003400280011cda020c0078317000249440f98e5b174a0c3c1f483852a910036002800f0002004c0269250800b00bc015802100021ebc4c38c31001e001400f897d179625fc5fd8bd30ca618040068abd1b6a34dc383805c801b00e40068ab6805f00ac01080010f5e261c618800f000a007c4bf8bfb12fa2f8c31f800100261ab40268a55017248b403580dd060207640178a71150e2ab499981f9096e1a9c3b08ed5026a0d6a017c6ad01722954035814f179600bc01cc101046d00be0008e8b14d500ae002800f04b6003c00980258d5a18fc700851d03da084c7218da916ea013c35283771daa0d6a010c00f000a0084048863f0d5a1d5427a90bd07a21a8a010c023000900363e787cb048e34da002c02f001a00143d7897f17a632fc4c4882d130a2d3c5fd800f00422ba45778acb24162e1401c802b004900e69db85b51a262a1a015c00114e203942f9911080431ebc4bf8bd3197e14ac4be8ca117962fec015804700421eba015c7af12fe2fec905800117a632fc2958989105a25f46508bcb130a302c007865314d62b8c5628d21240214147408faf019e1fdc1b7833511b620bc70d838500722a0403d8089020e040c015919d083e0fca01cc00103e60c8c72d830e805f00bc36b800d000a1ebc4bf8bd3197e14ac5fd920b000229c43d78989105a25fc5e9800f0ca64f640d88db5095a0cd4592402f8dae003400287af12fe2f4c65f897d17962fec905811f0f9e1f2c03885ff1e8a34dc14a8d210fee12b432e40258fee313c6da4005801a1ebc4bf8bfb001e0024012800114e2482c5778ae90c6e14ac4f48555130a2d3c4588bd300260cdc00d8507237a36d4a0489750182313c116832310fa238c5438005038218ec0e293331c2d0096295800f0026006c3d7897d179625fc5fd8bd3001e194c28387cf0f96247c14a920b1a6e12b40128b248037146414b8b570c860dac0a280bb01a231f401780b305ea006c34d80f0805f082c7ca8cf70299006638e864122fa2e9404b8039005e15941d684b324590036006801900aa09b455e405580ae004c007804d0032003400089e915d229c45438aef15961ebc4c28b4f170a) (ReplayFast.packedGroup 5 0x39d4007400d800a05cc00140058002002400680050ce6001c0b580c3000606c400881fb06aa0964009850d001e39440ee892f06de0b2a009c031024a133c9ee8033193e19242b8856f028a122c035401180020024003816b000a06c40d1867300060114076803f0f9617ac8374005800200243938673000e05ac001800504f6068c18c81472519001e0048001000e002c00a82510f9626544a080010012030c6f281d91c69001e0008009000e068c06180031bca05dc0bd81d90ec2007402f8995284e0942003c00100121c9c0d180070ce603fc001828b028e3c5a003c0430005001600080090e4e0da473280010ce61c9c1c5800318ba15ac0fd400380020024001800b002a094403c80f5000a194c00381fb06aa14346d9891712620184122800f004e06d43e58d691d3a183c4ca847f121a12a46ed400f80020d54099400780020024001800b002a01e407a8251000e1f2c4cb895b10c6266c41689991cea263c45688b9036a141c0028637006a014c0c0872704f605ac1b4831912e6264c0d88e5d0f7a0b8400740078002000c0028079000e05ac0008009001a06c40028157000601e407a800b04a218dc00a8035110e1c9c13d89db06d2265c4c7899b12b622e4456882d10c6423c4b9899302fa200c170800f0f46093c4fd400f801a0004007801108fe00f4094815d069a02fc2b640118b560d14374400f80020bbc17683430c420cc2002c0010012000c005801501ea030c00281b50d2e09141288637006a1c9c007842f03f60d546d7400f8002002400680030016005407a80c3000a06d434b80790a0e09443e5899712b6218c4cc8e75132a243431b816b0362305c7c88e5d0efa0fec48087450fed0016004800d0002000c005801500f203d412887cb132e256c431898f115a030c31b80350e4e00140fd8355045e143464989ff08fe383c095812d0e8a0cc2002c00100120034001800b006a1c9c1b4801500f203d412887cb132e256c431899b105a263c45688b9132a21a44a080c30aaa001413d82611c6a05ac18c8973132605f4401822310be3f22002c0010012145c001800b006a1c9c1b480150f96266473a899510d22504061825100460c8c0b581b1000a091402587b51ca238d407b85e503b2320417f816d017a063c08491f512c6038410282390afe01fc219829e800b0c8c2c08098800700040048005000619cc01b800e800b002400080030ce60014007c01500222f92002c001001e000c07a800503f6000433985fb0c821c7474f82450036018439f8814800b09540074003800219cc07a8019004a000c0098251002a004431b80010ce6029c1b180208007)) (q (ReplayFast.packedGroup 3 0x4600080030d6e001c0028515086205ac6d481bb1af21794199898301f100360008005006e0052003c009000201e40618005036a000c01b8251002a0cb46788995131e26644a0890d10d22f2c73a800b0a32001c0b581b11c4e18ac2f2833301c200341228303201a03dc32f80bd021e076418b82fe801b00240008003000a01e401b8cf1131e2f2c4cc8e7500161464003816b036218ac2788e270bca1adc218800d0092260c00b8470801b0204001400b800219cc0fd83551c72029a003c0090002001401b81b519e226544a0801504a2030c07d8002800b000c6608001001200140068007001600d43938c831332) (q (ReplayFast.packedGroup 2 0x543e589991cea263c5e5800700061ab4005800d1c863642006c0090002000c00386ad000a00dc00a87cb131e2f2c4cc8e7500160d1c339863f0862347c1a580b1040605aa003c009000200140da8007001a003c18194511a6d003e006801100121f2c4c78999179639d40028003001e002c19280eb0235) (ReplayFast.packedGroup 1 0x48001000e00140da8003006e00543e58995194a002c3ae88fd082200340fd8355218d00360018173001700240008005006e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h32 h44 h46 h48 h52 h58 h59 h61 h64 h90 h91 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3259 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z919 u27 27),Z3956,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1731,Z2398⟩,⟨⟨(R u71 Z309 71),Z3486,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1055 u69 69),Z4043,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1874 u5 5),Z2606⟩,⟨⟨Z528,Z3689,Z528,Z528⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R Z2059 u112 112),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3860,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u90 Z1526 90),Z2251,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3327,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z962,Z3976,Z962,Z962⟩,Z1763,(R u48 Z2444 48)⟩,⟨⟨(R u1 Z370 1),Z3534,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1095 70),Z4104,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1905,Z2639⟩,⟨⟨Z577,Z3733,Z577,Z577⟩,(R (R Z1399 u26 26) u27 27),(R u121 Z2104 121),(R u120 Z2782 120)⟩,⟨⟨Z739,Z3882,Z739,Z739⟩,(R u91 Z1578 91),Z2276,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z161,Z3378,Z161,Z161⟩,⟨Z990,Z3998,Z990,Z990⟩,Z1797,(R u121 Z2519 121)⟩,⟨⟨Z425,Z3598,Z425,Z425⟩,⟨(R u7 Z1130 7),Z4125,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1951 70),(R u120 Z2684 120)⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,Z1439,Z2152,Z2817⟩,⟨⟨(R u1 Z800 1),Z3911,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1644 1),Z2320,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3427,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z4021,Z1022,Z1022⟩,Z1833,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z474,Z3641,Z474,Z474⟩,⟨(R u32 Z1174 32),Z4152,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1994 71),Z2710⟩,⟨⟨(R u70 Z664 70),Z3811,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2195 u44 44) u59 59),(R u120 Z2839 120)⟩,⟨⟨(R Z866 u26 26),Z3933,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1695,(R Z2379 u112 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3291,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z929 91),Z3960,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1742,Z2419⟩,⟨⟨(R u71 Z313 71),Z3501,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z4078,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1880,(R Z2617 u52 52)⟩,⟨⟨(R Z549 u44 44),Z3707,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u91 Z1356 91),(R u57 Z2072 57),Z2758⟩,⟨⟨(R u7 Z706 7),Z3864,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1537 32),Z2258,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u52 52),Z3980,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1774,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3550,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4110,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨Z590,Z3754,Z590,Z590⟩,(R u91 Z1409 91),Z2112,Z2786⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3886,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1590 32),(R (R Z2300 u46 46) u61 61),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨Z995,Z4004,Z995,Z995⟩,Z1803,(R u121 Z2528 121)⟩,⟨⟨(R Z446 u26 26),Z3611,(R Z446 u26 26),(R Z446 u26 26)⟩,⟨(R u71 Z1144 71),Z4130,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1965 7),Z2688⟩,⟨⟨(R Z628 u69 69),Z3784,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),Z2161,Z2821⟩,⟨⟨Z814,Z3917,Z814,Z814⟩,Z1661,(R Z2327 u125 125),Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z4026,Z1032,Z1032⟩,Z1839,Z2573⟩,⟨⟨(R Z500 u27 27),Z3651,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u120 Z1202 120),Z4157,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u71 Z2002 71),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3820,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1485 32),Z2200,Z2844⟩,⟨⟨(R u90 Z876 90),Z3937,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1704,(R u48 Z2384 48),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3313 u96 96) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3966,Z937,Z937⟩,Z1746,Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3512,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1074 6),Z4083,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1886,Z2623⟩,⟨⟨(R Z553 u44 44),Z3713,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u57 Z2080 57),Z2762⟩,⟨⟨(R u71 Z721 71),Z3874,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1549,Z2265,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,Z3988,Z980,Z980⟩,Z1780,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z399 65),Z3559,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1113 7),Z4114,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1938 70),Z2676⟩,⟨⟨(R Z602 u5 5),Z3759,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u90 Z1416 90),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2791 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3898,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1601 32),Z2304,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3412,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1001,Z4010,Z1001,Z1001⟩,(R (R Z1823 u44 44) u52 52),Z2537⟩,⟨⟨(R u90 Z453 90),Z3616,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1973 7),(R u120 Z2692 120)⟩,⟨⟨(R u6 Z635 6),Z3791,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1456,(R Z2168 u122 122),(R Z2830 u56 56)⟩,⟨⟨(R u65 Z830 65),Z3921,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1676 65),Z2362,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3441,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z4031,Z1039,Z1039⟩,Z1848,Z2583⟩,⟨⟨Z507,Z3656,Z507,Z507⟩,⟨(R (R Z1237 u26 26) u27 27),Z4165,(R (R Z1237 u26 26) u27 27),(R (R Z1237 u26 26) u27 27)⟩,Z2011,Z2733⟩,⟨⟨(R u70 Z679 70),Z3830,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1497 32),Z2209,Z2849⟩,⟨⟨Z884,Z3942,Z884,Z884⟩,Z1715,(R u48 Z2388 48),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z3970,Z951,Z951⟩,Z1752,(R Z2430 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3521,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1086 70),Z4088,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1895,Z2630⟩,⟨⟨Z569,Z3719,Z569,Z569⟩,(R u32 Z1392 32),(R u121 Z2096 121),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z729 71),Z3878,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1572 91),(R Z2272 u112 112),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z3994,Z986,Z986⟩,Z1789,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z412 65),Z3589,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1122 7),Z4120,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1946 70),(R u120 Z2680 120)⟩,⟨⟨Z612,Z3763,Z612,Z612⟩,Z1429,Z2144,Z2796⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3903,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R u32 Z1611 32) u64 64),Z2311,Z3095⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3420,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1006,Z4014,Z1006,Z1006⟩,Z1827,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z460,Z3629,Z460,Z460⟩,⟨Z1158,Z4147,Z1158,Z1158⟩,(R u7 Z1978 7),Z2701⟩,⟨⟨(R u6 Z647 6),Z3805,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1476 u89 89) u125 125),Z2188,(R u120 Z2835 120)⟩,⟨⟨Z845,Z3927,Z845,Z845⟩,(R u65 Z1684 65),Z2374,Z3199⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3454,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,Z4038,Z1048,Z1048⟩,Z1852,(R Z2591 u122 122)⟩,⟨⟨(R u91 Z516 91),Z3663,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u90 Z1312 90),Z2038,Z2742⟩,⟨⟨(R u7 Z691 7),Z3840,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u90 Z1514 90),(R Z2219 u123 123),(R u120 Z2887 120)⟩,⟨⟨Z898,Z3946,Z898,Z898⟩,Z1724,Z2393,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3260 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3957,Z925,Z925⟩,Z1733,Z2399⟩,⟨⟨(R u71 Z310 71),Z3488,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4045,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1875 u5 5),Z2613⟩,⟨⟨Z532,Z3690,Z532,Z532⟩,(R (R u90 Z1321 90) u122 122),Z2064,(R Z2751 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3861,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1531 u96 96),Z2252,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z963,Z3977,Z963,Z963⟩,Z1768,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3539,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1097 70),Z4106,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1909 6),(R Z2641 u123 123)⟩,⟨⟨Z578,Z3735,Z578,Z578⟩,(R u91 (R u90 Z1403 90) 91),(R u121 Z2106 121),(R u120 Z2783 120)⟩,⟨⟨(R u32 Z742 32),Z3883,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u91 Z1579 91),Z2294,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z163,Z3380,Z163,Z163⟩,⟨Z992,Z4001,Z992,Z992⟩,Z1798,(R u121 Z2522 121)⟩,⟨⟨Z428,Z3602,Z428,Z428⟩,⟨Z1132,Z4126,Z1132,Z1132⟩,Z1952,(R u120 Z2685 120)⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,Z1440,Z2154,Z2818⟩,⟨⟨(R u1 Z804 1),Z3912,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1647 1),(R Z2323 u125 125),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3430,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z4022,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1835,Z2568⟩,⟨⟨Z478,Z3642,Z478,Z478⟩,⟨(R Z1186 u56 56),Z4153,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u71 Z1997 71),Z2712⟩,⟨⟨(R u70 Z667 70),Z3816,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,(R Z2196 u59 59),(R u120 Z2840 120)⟩,⟨⟨Z872,Z3934,Z872,Z872⟩,Z1696,(R Z2381 u112 112),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3292 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3961,Z931,Z931⟩,Z1743,Z2420⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z4079,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1881,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z550 u44 44),Z3708,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1365 91),(R u57 Z2074 57),Z2759⟩,⟨⟨(R u71 Z714 71),Z3866,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1538 32),Z2259,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u52 52),Z3981,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1775,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3553,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1103 70),Z4111,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1921 6),(R Z2646 u123 123)⟩,⟨⟨Z596,Z3756,Z596,Z596⟩,(R u91 Z1410 91),Z2117,Z2787⟩,⟨⟨(R u32 Z751 32),Z3895,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1593 32),(R (R Z2301 u46 46) u61 61),Z3052⟩⟩,⟨⟨⟨Z189,Z3386,Z189,Z189⟩,⟨Z998,Z4005,Z998,Z998⟩,Z1806,(R u121 Z2529 121)⟩,⟨⟨Z448,Z3613,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4131,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1967 7),Z2689⟩,⟨⟨(R Z630 u69 69),Z3786,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1452 u61 61),(R Z2164 u122 122),Z2823⟩,⟨⟨(R u65 Z821 65),Z3918,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),(R Z2328 u125 125),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3436,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z4027,Z1034,Z1034⟩,Z1841,Z2577⟩,⟨⟨(R u91 Z503 91),Z3652,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R Z1210 u96 96),Z4159,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z2003 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1490,Z2201,Z2845⟩,⟨⟨Z878,Z3938,Z878,Z878⟩,Z1705,(R u48 Z2385 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z939 91),Z3967,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1748,Z2425⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3514,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1076 6),Z4084,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1889,Z2624⟩,⟨⟨Z556,Z3715,Z556,Z556⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2081 57),Z2770⟩,⟨⟨(R u71 Z723 71),Z3875,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1550,Z2269,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z3991,Z981,Z981⟩,Z1783,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z403 65),Z3581,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z4116,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1940 70),Z2677⟩,⟨⟨Z607,Z3760,Z607,Z607⟩,(R u90 Z1417 90),(R (R Z2141 u44 44) u58 58),(R u120 Z2792 120)⟩,⟨⟨Z766,Z3900,Z766,Z766⟩,(R u32 Z1608 32),Z2306,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3413,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1002,Z4011,Z1002,Z1002⟩,(R (R Z1824 u44 44) u52 52),Z2541⟩,⟨⟨Z454,Z3618,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4137,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1974 7),Z2693⟩,⟨⟨(R u6 Z638 6),Z3792,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,(R Z2169 u122 122),(R Z2831 u56 56)⟩,⟨⟨(R u65 Z834 65),Z3922,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1679 65),Z2363,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3443,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1041,Z4034,Z1041,Z1041⟩,Z1849,Z2586⟩,⟨⟨(R u91 Z510 91),Z3658,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u90 Z1306 90),Z4166,(R u90 Z1306 90),(R u90 Z1306 90)⟩,(R u48 Z2016 48),Z2736⟩,⟨⟨Z682,Z3833,Z682,Z682⟩,(R Z1506 u26 26),Z2211,Z2850⟩,⟨⟨(R u90 Z886 90),Z3943,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1716,(R u48 Z2389 48),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z3973,Z952,Z952⟩,Z1754,(R Z2431 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3524,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1089 70),Z4089,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1900 u69 69),Z2632⟩,⟨⟨Z574,Z3721,Z574,Z574⟩,(R u32 Z1393 32),(R u121 Z2098 121),(R Z2779 u56 56)⟩,⟨⟨(R u71 Z730 71),Z3879,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1573 91),Z2273,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3373,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,Z3995,Z987,Z987⟩,Z1794,(R u57 Z2503 57)⟩,⟨⟨(R Z417 u89 89),Z3591,(R Z417 u89 89),(R Z417 u89 89)⟩,⟨(R u7 Z1126 7),Z4121,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1947 70),Z2681⟩,⟨⟨Z613,Z3764,Z613,Z613⟩,Z1430,Z2145,Z2797⟩,⟨⟨Z792,Z3904,Z792,Z792⟩,(R (R u32 Z1612 32) u64 64),Z2313,Z3096⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3422,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1008,Z4015,Z1008,Z1008⟩,Z1828,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u90 Z463 90),Z3632,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨Z1163,Z4148,Z1163,Z1163⟩,(R u71 Z1988 71),Z2703⟩,⟨⟨(R u6 Z650 6),Z3806,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2191 u44 44) u59 59),(R u120 Z2836 120)⟩,⟨⟨Z849,Z3928,Z849,Z849⟩,(R u65 Z1685 65),(R Z2376 u112 112),Z3200⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3456,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z4039,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1860,(R Z2592 u122 122)⟩,⟨⟨(R u91 Z519 91),Z3665,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u120 Z2040 120),Z2745⟩,⟨⟨(R u7 Z694 7),Z3854,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,(R Z2220 u123 123),(R u120 Z2890 120)⟩,⟨⟨Z902,Z3951,Z902,Z902⟩,Z1725,Z2394,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3261 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z926 91),Z3958,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1736,Z2401⟩,⟨⟨(R u71 Z311 71),Z3491,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,(R Z1876 u5 5),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z533,Z3692,Z533,Z533⟩,(R u91 Z1353 91),(R u57 Z2067 57),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3862,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,Z2253,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3331,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z973 u52 52),Z3978,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1769,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3545,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1099 70),Z4107,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1912 6),(R Z2642 u123 123)⟩,⟨⟨Z579,Z3737,Z579,Z579⟩,(R u91 (R u90 Z1404 90) 91),(R u121 Z2107 121),Z2784⟩,⟨⟨(R u32 Z745 32),Z3884,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1584 u96 96),(R (R Z2297 u46 46) u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z164,Z3382,Z164,Z164⟩,⟨Z993,Z4002,Z993,Z993⟩,Z1799,(R u121 Z2523 121)⟩,⟨⟨Z434,Z3603,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4127,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1958,(R u120 Z2686 120)⟩,⟨⟨Z625,Z3782,Z625,Z625⟩,Z1442,Z2156,Z2819⟩,⟨⟨(R u1 Z806 1),Z3915,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1653 1),(R Z2325 u125 125),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3432,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z4023,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1836,Z2570⟩,⟨⟨Z481,Z3644,Z481,Z481⟩,⟨(R u120 Z1193 120),Z4155,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u71 Z1999 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3817,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1483 32),Z2197,(R u120 Z2841 120)⟩,⟨⟨(R u90 Z873 90),Z3935,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1698,Z2382,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3295 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z933 91),Z3962,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1744,Z2421⟩,⟨⟨Z315,Z3509,Z315,Z315⟩,⟨(R u6 Z1071 6),Z4080,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1883,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z551 u44 44),Z3710,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u57 Z2076 57),Z2760⟩,⟨⟨(R u71 Z717 71),Z3868,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1543 32),Z2263,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z3982,Z978,Z978⟩,Z1777,Z2488⟩,⟨⟨(R u1 Z385 1),Z3555,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4112,Z1105,Z1105⟩,(R u6 Z1924 6),(R u120 Z2674 120)⟩,⟨⟨Z599,Z3757,Z599,Z599⟩,(R u91 Z1411 91),Z2126,Z2788⟩,⟨⟨(R u48 Z752 48),Z3896,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1595 32),(R Z2302 u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨Z999,Z4006,Z999,Z999⟩,Z1812,(R u121 Z2531 121)⟩,⟨⟨(R u90 Z450 90),Z3614,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1968 7),(R u120 Z2690 120)⟩,⟨⟨(R Z631 u69 69),Z3787,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1453 u61 61),(R Z2166 u122 122),Z2824⟩,⟨⟨(R u65 Z824 65),Z3919,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1673 65),Z2360,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3437,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z4029,Z1035,Z1035⟩,Z1846,Z2579⟩,⟨⟨Z504,Z3653,Z504,Z504⟩,⟨(R u57 Z1234 57),Z4160,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2004 71),Z2729⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,Z2203,Z2846⟩,⟨⟨(R u90 Z880 90),Z3940,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1707,(R u48 Z2386 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z942 91),Z3968,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1749,Z2427⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3515,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1077 6),Z4085,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1890,Z2626⟩,⟨⟨Z557,Z3716,Z557,Z557⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u57 Z2083 57),Z2771⟩,⟨⟨(R u71 Z726 71),Z3876,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1560 u27 27),(R Z2270 u112 112),(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z3992,Z982,Z982⟩,Z1784,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z405 65),Z3582,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4117,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1941 70),(R u120 Z2678 120)⟩,⟨⟨Z609,Z3761,Z609,Z609⟩,Z1421,(R (R Z2142 u46 46) u58 58),(R u120 Z2793 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3901,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R u32 Z1609 32) u64 64),Z2307,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4012,Z1003,Z1003⟩,(R (R Z1825 u44 44) u52 52),Z2547⟩,⟨⟨(R u90 Z457 90),Z3619,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u71 Z1155 71),Z4138,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1976 7),Z2697⟩,⟨⟨(R u6 Z641 6),Z3801,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,Z2170,(R u120 Z2833 120)⟩,⟨⟨(R u65 Z837 65),Z3925,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1681 65),Z2365,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3445,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,Z4036,Z1043,Z1043⟩,Z1850,(R Z2588 u122 122)⟩,⟨⟨(R u91 Z512 91),Z3660,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u90 Z1307 90),Z4167,(R u90 Z1307 90),(R u90 Z1307 90)⟩,(R u48 Z2022 48),Z2738⟩,⟨⟨Z686,Z3835,Z686,Z686⟩,(R u90 Z1512 90),Z2214,Z2858⟩,⟨⟨(R u90 Z889 90),Z3944,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1721,(R u48 Z2390 48),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3322,Z35,Z35⟩,⟨Z954,Z3974,Z954,Z954⟩,Z1758,(R Z2432 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3528,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1091 70),Z4102,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1901 u69 69),Z2633⟩,⟨⟨Z575,Z3722,Z575,Z575⟩,(R u32 Z1394 32),(R u121 Z2100 121),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z732 71),Z3880,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1575,(R Z2274 u112 112),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,Z3996,Z988,Z988⟩,Z1795,(R u57 Z2505 57)⟩,⟨⟨Z421,Z3595,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4122,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨Z616,Z3775,Z616,Z616⟩,Z1433,Z2147,Z2804⟩,⟨⟨(R u1 Z795 1),Z3905,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1613 32) u64 64),Z2315,Z3097⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z4018,Z1013,Z1013⟩,Z1830,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u90 Z466 90),Z3633,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u32 Z1165 32),Z4150,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u71 Z1991 71),Z2704⟩,⟨⟨(R Z656 u46 46),Z3809,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1478 u125 125),(R (R Z2193 u44 44) u59 59),(R u120 Z2837 120)⟩,⟨⟨Z852,Z3929,Z852,Z852⟩,Z1687,(R Z2377 u112 112),Z3204⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3458,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z4041,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1866,(R Z2593 u122 122)⟩,⟨⟨Z522,Z3666,Z522,Z522⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u120 Z2043 120),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3858,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1517,(R Z2221 u123 123),(R u120 Z2891 120)⟩,⟨⟨Z905,Z3952,Z905,Z905⟩,Z1727,Z2395,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3263 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3959,Z928,Z928⟩,Z1741,Z2408⟩,⟨⟨(R u71 Z312 71),Z3500,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4047,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1879,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z538,Z3696,Z538,Z538⟩,(R u91 Z1354 91),(R u57 Z2070 57),Z2753⟩,⟨⟨(R u7 Z704 7),Z3863,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1536 32),Z2257,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3333,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u52 52),Z3979,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1773,(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3546,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4108,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1915 6),(R Z2644 u123 123)⟩,⟨⟨Z580,Z3739,Z580,Z580⟩,(R u91 (R u90 Z1405 90) 91),(R u121 Z2109 121),Z2785⟩,⟨⟨(R u48 Z746 48),Z3885,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1588 32),(R (R Z2299 u46 46) u61 61),(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z187,Z3384,Z187,Z187⟩,⟨Z994,Z4003,Z994,Z994⟩,Z1800,(R u121 Z2525 121)⟩,⟨⟨(R Z442 u26 26),Z3610,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨(R u71 Z1142 71),Z4129,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1962 7),Z2687⟩,⟨⟨(R Z627 u69 69),Z3783,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),Z2158,Z2820⟩,⟨⟨(R u1 Z809 1),Z3916,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1655 1),(R Z2326 u125 125),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1031,Z4025,Z1031,Z1031⟩,Z1837,Z2571⟩,⟨⟨(R Z495 u27 27),Z3645,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u120 Z1196 120),Z4156,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3818,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1484 32),Z2198,Z2843⟩,⟨⟨Z875,Z3936,Z875,Z875⟩,Z1701,(R u48 Z2383 48),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z3301 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z935 91),Z3965,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1745,Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3510,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z4081,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1884,(R Z2620 u59 59)⟩,⟨⟨(R Z552 u44 44),Z3712,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u57 Z2078 57),Z2761⟩,⟨⟨(R u71 Z720 71),Z3873,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1544 32),Z2264,(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z979,Z3987,Z979,Z979⟩,Z1778,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z396 65),Z3557,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4113,Z1110,Z1110⟩,(R u70 Z1935 70),Z2675⟩,⟨⟨(R Z601 u5 5),Z3758,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u90 Z1415 90),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2790 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3897,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1599 32),Z2303,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1000,Z4009,Z1000,Z1000⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2532 121)⟩,⟨⟨Z451,Z3615,Z451,Z451⟩,⟨(R u71 Z1150 71),Z4134,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1971 7),(R u120 Z2691 120)⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,(R Z1454 u61 61),(R Z2167 u122 122),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z828 65),Z3920,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1675 65),Z2361,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3439,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z4030,Z1037,Z1037⟩,Z1847,Z2580⟩,⟨⟨(R u91 Z506 91),Z3654,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u57 Z1235 57),Z4161,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2005,Z2732⟩,⟨⟨(R u70 Z677 70),Z3825,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1496 32),Z2205,Z2847⟩,⟨⟨(R u90 Z882 90),Z3941,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1710,(R u48 Z2387 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z3969,Z947,Z947⟩,Z1751,(R Z2429 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1079,Z4087,Z1079,Z1079⟩,Z1892,Z2627⟩,⟨⟨Z563,Z3718,Z563,Z563⟩,Z1375,(R u121 Z2093 121),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z727 71),Z3877,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1571 91),(R Z2271 u112 112),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3359,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,Z3993,Z984,Z984⟩,Z1786,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z409 65),Z3587,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z4118,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1944 70),(R u120 Z2679 120)⟩,⟨⟨Z610,Z3762,Z610,Z610⟩,Z1428,(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2794 120)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3902,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R u32 Z1610 32) u64 64),Z2309,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4013,Z1004,Z1004⟩,Z1826,Z2560⟩,⟨⟨(R u90 Z459 90),Z3620,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1156 71),Z4139,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1977 7),Z2700⟩,⟨⟨(R u6 Z644 6),Z3803,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,Z2181,(R u120 Z2834 120)⟩,⟨⟨(R Z840 u89 89),Z3926,(R Z840 u89 89),(R Z840 u89 89)⟩,(R u65 Z1682 65),Z2372,Z3198⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3446,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4037,Z1045,Z1045⟩,Z1851,(R Z2589 u122 122)⟩,⟨⟨Z513,Z3661,Z513,Z513⟩,(R u90 Z1309 90),(R Z2034 u56 56),Z2739⟩,⟨⟨(R u7 Z688 7),Z3837,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1513 90),(R Z2217 u123 123),(R u120 Z2886 120)⟩,⟨⟨Z894,Z3945,Z894,Z894⟩,Z1722,(R u48 Z2392 48),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z957,Z3975,Z957,Z957⟩,Z1760,(R Z2433 u112 112)⟩,⟨⟨Z368,Z3531,Z368,Z368⟩,⟨(R u70 Z1093 70),Z4103,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1903 u69 69),Z2636⟩,⟨⟨Z576,Z3724,Z576,Z576⟩,Z1395,(R u121 Z2102 121),(R u120 Z2781 120)⟩,⟨⟨Z735,Z3881,Z735,Z735⟩,Z1576,(R Z2275 u112 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3376,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z3997,Z989,Z989⟩,Z1796,(R u121 Z2516 121)⟩,⟨⟨Z422,Z3596,Z422,Z422⟩,⟨(R u7 Z1129 7),Z4123,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1950 70),Z2683⟩,⟨⟨Z618,Z3776,Z618,Z618⟩,Z1434,Z2150,Z2806⟩,⟨⟨(R u1 Z798 1),Z3906,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1640,Z2317,Z3098⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z4020,Z1019,Z1019⟩,Z1832,(R Z2566 u58 58)⟩,⟨⟨Z469,Z3635,Z469,Z469⟩,⟨(R u32 Z1168 32),Z4151,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1993 71),Z2706⟩,⟨⟨(R u70 Z661 70),Z3810,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2194 u44 44) u59 59),(R u120 Z2838 120)⟩,⟨⟨Z858,Z3930,Z858,Z858⟩,Z1693,(R Z2378 u112 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3477,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z4042,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1869,Z2594⟩,⟨⟨Z527,Z3670,Z527,Z527⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u120 Z2049 120),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3859,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u90 Z1525 90),(R Z2222 u123 123),(R u120 Z2892 120)⟩,⟨⟨Z911,Z3955,Z911,Z911⟩,Z1730,Z2396,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
