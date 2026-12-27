import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2476684 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138004750246123) (lf 155653) (lf 155653)) (node (lf 10805829785) (lf 3342673) (lf 10805829785) (lf 10805829785)) (node (lf 16711622825) (lf 125359358771296) (lf 16711622825) (lf 16711622825)) (lf 14430134419)) (node (node (lf 647199) (lf 7449976913) (lf 647199) (lf 647199)) (node (lf 127005875364007) (lf 3473789) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705567) (lf 136904298930329)) (node (node (lf 6641530511650192507012) (lf 16980582625) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218149) (lf 14630838362) (lf 15906218149) (lf 15906218149)) (lf 15369609413) (lf 9298167940976811344076)) (node (node (lf 10404224882845128286226) (lf 3195173) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 123156577386536) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448837) (lf 15101206689))) (node (node (node (lf 873787397950718084) (lf 7315742765) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476967587) (lf 3277149) (lf 11476967587) (lf 11476967587)) (node (lf 11584834534455804051482) (lf 138554169589866) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 121510599237781)) (node (node (lf 401425) (lf 16711884985) (lf 401425) (lf 401425)) (node (lf 97318121824393) (lf 1187973) (lf 97318121824393) (lf 97318121824393)) (lf 140200551866551) (lf 138003676373211)) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 11274616849) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 52232909938767)) (node (node (lf 2214830107) (lf 3522861) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680295) (lf 136351522422836) (lf 34638307680295) (lf 34638307680295)) (lf 8707854109071898132676) (lf 59930162520133))) (node (node (node (lf 1368199) (lf 1135037413930598604) (lf 1368199) (lf 1368199)) (node (lf 99517145063587) (lf 3408231) (lf 99517145063587) (lf 99517145063587)) (lf 1548349) (lf 1540282755446259734)) (node (node (lf 10134659219) (lf 208915598770236) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 14630821978) (lf 102816082665643) (lf 102816082665643)) (lf 1515681) (lf 1810525)) (node (node (lf 18143619768341) (lf 3211535) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686313) (lf 15301640209) (lf 11879686313) (lf 11879686313)) (lf 114362498449544) (lf 140202833862815)) (node (node (lf 12684861589) (lf 3178809) (lf 12684861589) (lf 12684861589)) (node (lf 828762948696850582) (lf 119859250413626) (lf 828762948696850582) (lf 828762948696850582)) (lf 13893198023) (lf 13208364209366475784230))) (node (node (node (lf 1286289) (lf 69826438324271) (lf 1286289) (lf 1286289)) (node (lf 56628003282983) (lf 3506547) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021045) (lf 136903762043093)) (node (node (lf 29139004497941) (lf 1720444884026638398) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009387) (lf 1187975) (lf 4094009387) (lf 4094009387)) (lf 14161600707) (lf 105180088500219139439820828)) (node (node (lf 119307817394325) (lf 3277079) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550856883) (lf 116558433779736) (lf 12550856883) (lf 12550856883)) (lf 129206375243971) (lf 53332690051105)) (node (node (lf 12819112095) (lf 3547567) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974313) (lf 139652204838996) (lf 101717107974313) (lf 101717107974313)) (lf 1728595) (lf 8120999977)))) (node (node (node (node (lf 548883) (lf 138004616011947) (lf 548883) (lf 548883)) (node (lf 15100813465) (lf 3490133) (lf 15100813465) (lf 15100813465)) (node (lf 1531963) (lf 138553498501216) (lf 1531963) (lf 1531963)) (lf 1744981)) (node (node (lf 1433745) (lf 663601) (lf 1433745) (lf 1433745)) (node (lf 8486322024707362447494) (lf 3383707) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11732696719070564040734) (lf 52233044189259)) (node (node (lf 7822230220957885309060) (lf 139654890193120) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288719403) (lf 15301927012) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 9298154428528259072156)) (node (node (lf 102815008792731) (lf 3211559) (lf 102815008792731) (lf 102815008792731)) (node (lf 99517816152213) (lf 136350717116456) (lf 99517816152213) (lf 99517816152213)) (lf 7315497029) (lf 6778806339))) (node (node (node (lf 303109) (lf 8389501029) (lf 303109) (lf 303109)) (node (lf 12013887651) (lf 3342687) (lf 12013887651) (lf 12013887651)) (node (lf 103916399648923) (lf 139654889193596) (lf 103916399648923) (lf 103916399648923)) (lf 990910679573217428)) (node (node (lf 1450129) (lf 16980599003) (lf 1450129) (lf 1450129)) (node (lf 792726454291169416) (lf 11275378728) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 118208171548823) (lf 3547567) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 12214255633) (lf 12819226791) (lf 12819226791)) (lf 14027382981) (lf 69825364451359)) (node (node (lf 2214830101) (lf 3244337) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947542) (lf 116560447045686) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6376005711) (lf 13134568224772871192612))) (node (node (node (lf 9740061023700435124228) (lf 1135037413527748780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125906229436579) (lf 3391851) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860077) (lf 122610110881991)) (node (node (lf 10403111059) (lf 16980599021) (lf 10403111059) (lf 10403111059)) (node (lf 129205167038635) (lf 15301910628) (lf 129205167038635) (lf 129205167038635)) (lf 4765294659) (lf 53332555816989)) (node (node (lf 10330428900450345598996) (lf 3326223) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959857203) (lf 15704342545) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 140202699612367)) (node (node (lf 1302559) (lf 3391803) (lf 1302559) (lf 1302559)) (node (lf 31339772813353) (lf 128655343566906) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 130857387475110))) (node (node (node (lf 1679493) (lf 131407411994831) (lf 1679493) (lf 1679493)) (node (lf 88858040197222780681601030) (lf 3408249) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685058205) (lf 123709622509721)) (node (node (lf 83417800140907063963435012) (lf 17114816703) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094009381) (lf 11275395112) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 139103322218715)) (node (node (lf 119309428007049) (lf 3490073) (lf 119309428007049) (lf 119309428007049)) (node (lf 12550824083) (lf 125354526933016) (lf 12550824083) (lf 12550824083)) (lf 129207314800843) (lf 12986944728738600452128)) (node (node (lf 14966579355) (lf 3342661) (lf 14966579355) (lf 14966579355)) (node (lf 12416639129) (lf 126458199326806) (lf 12416639129) (lf 12416639129)) (lf 5704933395) (lf 61030211084387)))) (node (node (node (node (lf 1335429) (lf 1126030764565946538) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 3424599) (lf 2885984291) (lf 2885984291)) (node (lf 33539064487979) (lf 136354743648356) (lf 33539064487979) (lf 33539064487979)) (lf 1531274456545771540)) (node (node (lf 1695879) (lf 679987) (lf 1695879) (lf 1695879)) (node (lf 3825541159) (lf 3506559) (lf 3825541159) (lf 3825541159)) (lf 17114325179) (lf 52232909905947)) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 16643981319) (lf 4228243499) (lf 4228243499)) (lf 12027736546106338197510) (lf 53332690034767)) (node (node (lf 120409073885339) (lf 3408169) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571348) (lf 102266661453876) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738507) (lf 6913024035))) (node (node (node (lf 1351813) (lf 68726792429613) (lf 1351813) (lf 1351813)) (node (lf 29139809902627) (lf 3473761) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 1761367)) (node (node (lf 1812111379) (lf 17114816699) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 12214902838) (lf 1400875) (lf 1400875)) (lf 12819308721) (lf 122610245001371)) (node (node (lf 118209782145171) (lf 3227913) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 14227767313) (lf 1450033) (lf 1450033)) (lf 14027382921) (lf 123710025195735)) (node (node (lf 6241624093) (lf 3473717) (lf 6241624093) (lf 6241624093)) (node (lf 101717107957911) (lf 125356540198966) (lf 101717107957911) (lf 101717107957911)) (lf 7449731147) (lf 15369535652))) (node (node (node (lf 368657) (lf 7449960527) (lf 368657) (lf 368657)) (node (lf 125906229502117) (lf 3375473) (lf 125906229502117) (lf 125906229502117)) (lf 11658617006051033448476) (lf 122609976533143)) (node (node (lf 14161240211) (lf 139104127525053) (lf 14161240211) (lf 14161240211)) (node (lf 129205167022243) (lf 16643981317) (lf 129205167022243) (lf 129205167022243)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 88520954929301) (lf 3522835) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405347) (lf 16912449553) (lf 3691405347) (lf 3691405347)) (lf 58829979639883) (lf 9371954918371161194702)) (node (node (lf 2080595991) (lf 3244349) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136297) (lf 117661971955796) (lf 66524279136297) (lf 66524279136297)) (lf 6510223439) (lf 843877))) (node (node (node (lf 918828892453732484) (lf 140203773452495) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 100616656707747) (lf 3506553) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971885) (lf 15101272277)) (node (node (lf 117108257235091) (lf 140204578824383) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318390292645) (lf 12214919222) (lf 97318390292645) (lf 97318390292645)) (lf 11953940561512599404548) (lf 121510733455517)) (node (node (lf 7969822186296669536392) (lf 3244315) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538661834773) (lf 138548666662936) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 15101321433)) (node (node (lf 8191210140627843104918) (lf 3342663) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297241) (lf 139652339056726) (lf 136901614297241) (lf 136901614297241)) (lf 6107586627) (lf 61030076801099)))) (node (node (node (node (lf 1597575) (lf 1941613) (lf 1597575) (lf 1597575)) (node (lf 3422904355) (lf 3391835) (lf 3422904355) (lf 3422904355)) (node (lf 34638576115739) (lf 136354877866086) (lf 34638576115739) (lf 34638576115739)) (lf 119311307530437)) (node (node (lf 927837191354318982) (lf 1728691) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 89462576903014139050622984) (lf 1089543) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17114325167) (lf 12765570287955624935450)) (node (node (lf 47832447049751) (lf 3285391) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449600047) (lf 17046683655) (lf 7449600047) (lf 7449600047)) (lf 14430101703) (lf 69825498701911)) (node (node (lf 120409073868947) (lf 3244331) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 123157382692916) (lf 1499191) (lf 1499191)) (lf 15906513101) (lf 1876069))) (node (node (node (lf 319495) (lf 139104127639757) (lf 319495) (lf 319495)) (node (lf 55528894308389) (lf 3195235) (lf 55528894308389) (lf 55528894308389)) (lf 9224227824150620029082) (lf 1540282755446358086)) (node (node (lf 5570224147) (lf 9372081034554964132026) (lf 5570224147) (lf 5570224147)) (node (lf 58827831861283) (lf 14228168788) (lf 58827831861283) (lf 58827831861283)) (lf 1548473) (lf 9224371956933029675162)) (node (node (lf 7896026202252887867526) (lf 3260685) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3288703017) (lf 14630469649) (lf 3288703017) (lf 3288703017)) (lf 14564237449) (lf 123710025162959)) (node (node (lf 14832345243) (lf 3408183) (lf 14832345243) (lf 14832345243)) (node (lf 100617327796375) (lf 138550679928886) (lf 100617327796375) (lf 100617327796375)) (lf 14027448523) (lf 7449927779))) (node (node (node (lf 368669) (lf 8523735087) (lf 368669) (lf 368669)) (node (lf 8412526040113757855876) (lf 3482023) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685107357) (lf 999917878962077846)) (node (node (lf 46730922074131) (lf 210015244632158) (lf 46730922074131) (lf 46730922074131)) (node (lf 1053944579064422562) (lf 17046683653) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 68725987057741)) (node (node (lf 119307817394327) (lf 3277077) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282405043) (lf 92369177608216) (lf 12282405043) (lf 12282405043)) (lf 113813212455107) (lf 9371954918370892693662)) (node (node (lf 6375596055) (lf 3211583) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119897) (lf 126458065109076) (lf 66524279119897) (lf 66524279119897)) (lf 123709085573325) (lf 843817))) (node (node (node (lf 253959) (lf 1076488969238724782) (lf 253959) (lf 253959)) (node (lf 127005875314855) (lf 3375485) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148527) (lf 14564368537)) (node (node (lf 99516339658901) (lf 2089213) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218155) (lf 14228185172) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 139103322218709)) (node (node (lf 32437673631771) (lf 3277089) (lf 32437673631771) (lf 32437673631771)) (node (lf 93089501971846011145191444) (lf 102265856147496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5436448843) (lf 15101305041)) (node (node (lf 10625473221738958618640) (lf 3342667) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 101716973658265) (lf 128657491050586) (lf 101716973658265) (lf 101716973658265)) (lf 14295916739) (lf 13355938164705535475754))))) (node (node (node (node (node (lf 286725) (lf 131407546245323) (lf 286725) (lf 286725)) (node (lf 15100813471) (lf 3375445) (lf 15100813471) (lf 15100813471)) (node (lf 16711622809) (lf 126458870415456) (lf 16711622809) (lf 16711622809)) (lf 14698569923)) (node (node (lf 647215) (lf 909393) (lf 647215) (lf 647215)) (node (lf 6715398561535624495238) (lf 3506557) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216672815) (lf 16711884953)) (node (node (lf 7822122132367603810436) (lf 2072825) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906349229) (lf 15033171975) (lf 15906349229) (lf 15906349229)) (lf 15369674949) (lf 8265136760400524181660)) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608667668) (lf 125355600674856) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241787981) (lf 8302034753247350751392))) (node (node (node (lf 1089541) (lf 68726792478821) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 3342685) (lf 12013838499) (lf 12013838499)) (node (lf 11584834534455803985946) (lf 139653681234026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 119311307415701)) (node (node (lf 663569) (lf 16711876792) (lf 663569) (lf 663569)) (node (lf 97318121808009) (lf 10200743941) (lf 97318121808009) (lf 97318121808009)) (lf 140200551866543) (lf 122610379350171)) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 11275477032) (lf 11745452199) (lf 11745452199)) (lf 127008023044291) (lf 69825364451415)) (node (node (lf 1946378261) (lf 3522863) (lf 1946378261) (lf 1946378261)) (node (lf 34638307680279) (lf 138550545711156) (lf 34638307680279) (lf 34638307680279)) (lf 1695823) (lf 59930162520101))) (node (node (node (lf 1630343) (lf 1135037413930598572) (lf 1630343) (lf 1630343)) (node (lf 125905424130211) (lf 3424615) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504365) (lf 12617996332616565440534)) (node (node (lf 10403094675) (lf 208915598639164) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 15033171973) (lf 129204361732267) (lf 129204361732267)) (lf 1450145) (lf 53332555817045)) (node (node (lf 31338296188951) (lf 3244303) (lf 31338296188951) (lf 31338296188951)) (node (lf 797232803100295312) (lf 15302008932) (lf 797232803100295312) (lf 797232803100295312)) (lf 118760544960648) (lf 122610245099727)) (node (node (lf 14832345237) (lf 3211577) (lf 14832345237) (lf 14832345237)) (node (lf 855785096552431766) (lf 123157785346106) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972619) (lf 131407143297191))) (node (node (node (lf 1417361) (lf 69826438291535) (lf 1417361) (lf 1417361)) (node (lf 56628540153895) (lf 3539315) (lf 56628540153895) (lf 56628540153895)) (lf 139100906021037) (lf 119311441764505)) (node (node (lf 46731190542357) (lf 1720444884026638398) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234859) (lf 10200743943) (lf 7315234859) (lf 7315234859)) (lf 14161633475) (lf 105181121531399715726917660)) (node (node (lf 101715094446217) (lf 3375385) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282388643) (lf 117657945423896) (lf 12282388643) (lf 12282388643)) (lf 129207314784459) (lf 1585320401457348688)) (node (node (lf 14966595743) (lf 3178821) (lf 14966595743) (lf 14966595743)) (node (lf 101717107974297) (lf 119861129461846) (lf 101717107974297) (lf 101717107974297)) (lf 5839167571) (lf 991273)))) (node (node (node (node (lf 548899) (lf 130307900137643) (lf 548899) (lf 548899)) (node (lf 8264866511433774596240) (lf 3539285) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638710399027) (lf 139653010145376) (lf 34638710399027) (lf 34638710399027)) (lf 51132995624981)) (node (node (lf 1695889) (lf 1657385143260282928) (lf 1695889) (lf 1695889)) (node (lf 8486322024707295297670) (lf 3408255) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12819325111) (lf 52233044189211)) (node (node (lf 1237015) (lf 3162371) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 15435874311) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 9298167940976408625308)) (node (node (lf 120407194837147) (lf 3227943) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 138549740404776) (lf 101716973625493) (lf 101716973625493)) (lf 7315628109) (lf 6778806307))) (node (node (node (lf 565253) (lf 8389501005) (lf 565253) (lf 565253)) (node (lf 801734203301724323) (lf 3375457) (lf 801734203301724323) (lf 801734203301724323)) (lf 103916399583387) (lf 972894631594852500)) (node (node (lf 1712273) (lf 16980598971) (lf 1712273) (lf 1712273)) (node (lf 828755251310133384) (lf 12080021509) (lf 828755251310133384) (lf 828755251310133384)) (lf 9371806279240076607646) (lf 138003542139035)) (node (node (lf 118209782161559) (lf 3383707) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 12215001142) (lf 16040452263) (lf 16040452263)) (lf 14564253893) (lf 69825364418639)) (node (node (lf 4093911069) (lf 3375413) (lf 4093911069) (lf 4093911069)) (node (lf 11437233557518980268054) (lf 117659958689846) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449747535) (lf 130307497435301))) (node (node (node (lf 11342651529) (lf 1957999) (lf 11342651529) (lf 11342651529)) (node (lf 99517413531813) (lf 3441003) (lf 99517413531813) (lf 99517413531813)) (lf 68723570860061) (lf 119311441649815)) (node (node (lf 12013723795) (lf 16980484317) (lf 12013723795) (lf 12013723795)) (node (lf 102816082649251) (lf 15435874309) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 51133398294605)) (node (node (lf 10330428896601853558792) (lf 3358995) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187619) (lf 15704662122) (lf 3557187619) (lf 3557187619)) (lf 50032947060803) (lf 140202699612319)) (node (node (lf 2214846487) (lf 3440955) (lf 2214846487) (lf 2214846487)) (node (lf 31339772813337) (lf 136351925076026) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 15503769766))) (node (node (node (lf 1417373) (lf 131407411994799) (lf 1417373) (lf 1417373)) (node (lf 88859811084653856798556166) (lf 3424633) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16980091061) (lf 16711885015)) (node (node (lf 83418980732527781374738436) (lf 17114718431) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234853) (lf 12080021511) (lf 7315234853) (lf 7315234853)) (lf 55531042021443) (lf 123709890977949)) (node (node (lf 6789122479188201341064) (lf 3522841) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 6863008549520194945170) (lf 126454038577176) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314768067) (lf 1585320401457250336)) (node (node (lf 12819095703) (lf 3162439) (lf 12819095703) (lf 12819095703)) (node (lf 16711622839) (lf 128657222615126) (lf 16711622839) (lf 16711622839)) (lf 6107619411) (lf 61030211084331)))) (node (node (node (node (lf 1597573) (lf 1071986469458493610) (lf 1597573) (lf 1597573)) (node (lf 6644080675) (lf 3490135) (lf 6644080675) (lf 6644080675)) (node (lf 33539064487963) (lf 138553766936676) (lf 33539064487963) (lf 33539064487963)) (lf 1531270608053633044)) (node (node (lf 1433759) (lf 203416228479026) (lf 1433759) (lf 1433759)) (node (lf 2751782921) (lf 3539327) (lf 2751782921) (lf 2751782921)) (lf 12819292335) (lf 52232909840411)) (node (node (lf 47830836387863) (lf 3227907) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 16644104312) (lf 7449468971) (lf 7449468971)) (lf 13893165251) (lf 69825498701915)) (node (node (lf 102815008776339) (lf 3457321) (lf 102815008776339) (lf 102815008776339)) (node (lf 828761849185206420) (lf 116560312827956) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480331) (lf 7181459523))) (node (node (node (lf 1613957) (lf 139104127639781) (lf 1613957) (lf 1613957)) (node (lf 29140078338083) (lf 3490145) (lf 29140078338083) (lf 29140078338083)) (lf 102816351084699) (lf 52232641470535)) (node (node (lf 5570207763) (lf 16846250203) (lf 5570207763) (lf 5570207763)) (node (lf 32438613270563) (lf 12482723845) (lf 32438613270563) (lf 32438613270563)) (lf 1564857) (lf 120410684874907)) (node (node (lf 118209782210711) (lf 3178765) (lf 118209782210711) (lf 118209782210711)) (node (lf 26941189365801) (lf 14228267092) (lf 26941189365801) (lf 26941189365801)) (lf 14564253833) (lf 123710025195727)) (node (node (lf 10805813403) (lf 3506485) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 126456051843126) (lf 101717107859607) (lf 101717107859607)) (lf 6375989319) (lf 129757741613220))) (node (node (node (lf 630801) (lf 7449960495) (lf 630801) (lf 630801)) (node (lf 6641602578041397330052) (lf 3408241) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11658900734477227884572) (lf 999917878962176198)) (node (node (lf 7748434236364146507923) (lf 1139548160517701820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 837765199746654370) (lf 16644087928) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570617411) (lf 53332555767885)) (node (node (lf 84122774184073) (lf 3178773) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691405331) (lf 16912621692) (lf 3691405331) (lf 3691405331)) (lf 58829979607107) (lf 8265145767599913156766)) (node (node (lf 4228112411) (lf 3277117) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136281) (lf 119860995244116) (lf 66524279136281) (lf 66524279136281)) (lf 6510223437) (lf 8121016421))) (node (node (node (lf 253969) (lf 140203773452463) (lf 253969) (lf 253969)) (node (lf 127004935774371) (lf 3539321) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 136904298930389)) (node (node (lf 99516339626131) (lf 1148555359906676926) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686315) (lf 12482723847) (lf 11879686315) (lf 11879686315)) (lf 13758931139) (lf 139103053766861)) (node (node (lf 7969822190145161576584) (lf 3277083) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286629) (lf 139648178307096) (lf 33538930286629) (lf 33538930286629)) (lf 1053962173263995074) (lf 15101321425)) (node (node (lf 1318945) (lf 3162443) (lf 1318945) (lf 1318945)) (node (lf 12416622761) (lf 123159932829786) (lf 12416622761) (lf 12416622761)) (lf 6107586579) (lf 61030076801067)))) (node (node (node (node (lf 1335443) (lf 7315742821) (lf 1335443) (lf 1335443)) (node (lf 6644129827) (lf 3440987) (lf 6644129827) (lf 6644129827)) (node (lf 34638576050203) (lf 138553901154406) (lf 34638576050203) (lf 34638576050203)) (lf 119311307530389)) (node (node (lf 1187857) (lf 16778936498) (lf 1187857) (lf 1187857)) (node (lf 97318121824421) (lf 139269) (lf 97318121824421) (lf 97318121824421)) (lf 17114325151) (lf 12765561280206010400794)) (node (node (lf 84022336846697872777953286) (lf 3293443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91277957943850287122169894) (lf 17046757502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15503843527) (lf 53332690001951)) (node (node (lf 837756402579759250) (lf 3260715) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772796951) (lf 125356405981236) (lf 31339772796951) (lf 31339772796951)) (lf 14832738501) (lf 7315693667))) (node (node (node (lf 581639) (lf 139104127639725) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 3309923) (lf 55528894341157) (lf 55528894341157)) (lf 9224227824150619963546) (lf 12617996332616565440534)) (node (node (lf 3422773267) (lf 2072701) (lf 3422773267) (lf 3422773267)) (node (lf 10994520702001000833058) (lf 14362001413) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1548465) (lf 9224371956933029609626)) (node (node (lf 7896026205551489900678) (lf 3293453) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11215841098488869093392) (lf 14630920282) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14564335753) (lf 140202833862871)) (node (node (lf 10805813397) (lf 3424567) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 139650191573046) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 6912794663))) (node (node (node (lf 630813) (lf 69826438324327) (lf 630813) (lf 630813)) (node (lf 1368103) (lf 3359091) (lf 1368103) (lf 1368103)) (lf 16980091067) (lf 999917328870719638)) (node (node (lf 29139004465171) (lf 210015244632126) (lf 29139004465171) (lf 29139004465171)) (node (lf 1417261) (lf 17046741118) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 68725987057693)) (node (node (lf 119307280507017) (lf 3162391) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550840499) (lf 98966247473176) (lf 12550840499) (lf 12550840499)) (lf 120410416455883) (lf 9371950412022486253726)) (node (node (lf 6375858207) (lf 3277119) (lf 6375858207) (lf 6375858207)) (node (lf 66524279021593) (lf 128657088397396) (lf 66524279021593) (lf 66524279021593)) (lf 15101206735) (lf 8121016361))) (node (node (node (lf 385031) (lf 1144045712696787118) (lf 385031) (lf 385031)) (node (lf 100617059360931) (lf 3391869) (lf 100617059360931) (lf 100617059360931)) (lf 34638576148511) (lf 136903762026649)) (node (node (lf 117108525703317) (lf 17114800353) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 14362001415) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 123709890928797)) (node (node (lf 50031738724379) (lf 3326241) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782372) (lf 116559507521576) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5167996997) (lf 15101304993)) (node (node (lf 10625756950164884652048) (lf 3178833) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 136901614280873) (lf 136354072559706) (lf 136901614280873) (lf 136901614280873)) (lf 14295916691) (lf 13355938164705535279146))))) (node (node (node (node (node (lf 155655) (lf 131407546245291) (lf 155655) (lf 155655)) (node (lf 10805813401) (lf 3391829) (lf 10805813401) (lf 10805813401)) (node (lf 136901614182553) (lf 128657893703776) (lf 136901614182553) (lf 136901614182553)) (lf 14698569875)) (node (node (lf 9961593105864873607174) (lf 909361) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486285992611741450374) (lf 3539325) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216672799) (lf 9150593986187843240088)) (node (node (lf 7822230218758660702340) (lf 2072801) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8707709976289488486564) (lf 15033491552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377247941) (lf 9298167940976811344028)) (node (node (lf 10404369013426501156891) (lf 3309861) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101716973740181) (lf 126455112319016) (lf 101716973740181) (lf 101716973740181)) (lf 7315529805) (lf 6913040483))) (node (node (node (lf 73733) (lf 68726792478797) (lf 73733) (lf 73733)) (node (lf 11476983971) (lf 3162463) (lf 11476983971) (lf 11476983971)) (node (lf 11584825526706189451290) (lf 138555109113976) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 121510330671253)) (node (node (lf 1187977) (lf 17114833147) (lf 1187977) (lf 1187977)) (node (lf 6789194545579406164104) (lf 10201636888) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866527) (lf 121510733439179)) (node (node (lf 118207768879251) (lf 3482023) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 12080021521) (lf 12819226795) (lf 12819226795)) (lf 127008023109831) (lf 52232909938719)) (node (node (lf 4093878299) (lf 3178801) (lf 4093878299) (lf 4093878299)) (node (lf 34638307581975) (lf 139650057355316) (lf 34638307581975) (lf 34638307581975)) (lf 5436465227) (lf 55531981545509))) (node (node (node (lf 1122313) (lf 1067481769849749676) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 3178857) (lf 99517413499043) (lf 99517413499043)) (lf 33539064504349) (lf 119311441748167)) (node (node (lf 12013707411) (lf 1711436585126035516) (lf 12013707411) (lf 12013707411)) (node (lf 102815948431523) (lf 15033475168) (lf 102815948431523) (lf 102815948431523)) (lf 855787295642878112) (lf 53332555817037)) (node (node (lf 31338296188949) (lf 3260687) (lf 31338296188949) (lf 31338296188949)) (node (lf 1466419) (lf 15435874321) (lf 1466419) (lf 1466419)) (lf 118761216065672) (lf 140202699612375)) (node (node (lf 14832607389) (lf 3227961) (lf 14832607389) (lf 14832607389)) (node (lf 855784546461073558) (lf 125356808634426) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040714443) (lf 15973802182))) (node (node (node (lf 1679505) (lf 69826438291503) (lf 1679505) (lf 1679505)) (node (lf 56628540137507) (lf 3252619) (lf 56628540137507) (lf 56628540137507)) (lf 139100906021021) (lf 15101272279)) (node (node (lf 46732801155093) (lf 17114816751) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703013) (lf 10201653272) (lf 3288703013) (lf 3288703013)) (lf 945866985711370435) (lf 123709890978005)) (node (node (lf 119307280490633) (lf 3408153) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282388627) (lf 119856968712216) (lf 12282388627) (lf 12282388627)) (lf 120410416439491) (lf 12986944728738600452128)) (node (node (lf 10671579287) (lf 3195205) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 123159664394326) (lf 136901614297269) (lf 136901614297269)) (lf 6107603027) (lf 1621361843396968488)))) (node (node (node (node (lf 9518817198302440767492) (lf 131407411765419) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1335331) (lf 3359063) (lf 1335331) (lf 1335331)) (node (lf 34638710399019) (lf 126459138850916) (lf 34638710399019) (lf 34638710399019)) (lf 51132995510293)) (node (node (lf 1302663) (lf 811091) (lf 1302663) (lf 1302663)) (node (lf 1384489) (lf 3441023) (lf 1384489) (lf 1384489)) (lf 12819325103) (lf 51133398278219)) (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 15436144742) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 1826911)) (node (node (lf 102814874558611) (lf 3260711) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 139649252048936) (lf 103915996881045) (lf 103915996881045)) (lf 14027432139) (lf 7181492323))) (node (node (node (lf 1122437) (lf 8389500973) (lf 1122437) (lf 1122437)) (node (lf 1351717) (lf 3408225) (lf 1351717) (lf 1351717)) (lf 105015911276715) (lf 990909030104334484)) (node (node (lf 1204243) (lf 17114816747) (lf 1204243) (lf 1204243)) (node (lf 828759099802173576) (lf 12080685108) (lf 828759099802173576) (lf 828759099802173576)) (lf 12819341497) (lf 122610245066955)) (node (node (lf 100615985488019) (lf 3178761) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 12482723857) (lf 16040583343) (lf 16040583343)) (lf 13356277897) (lf 69825364418591)) (node (node (lf 4093878293) (lf 3391797) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835849238) (lf 119858981978166) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5302214727) (lf 15839568068))) (node (node (node (lf 6198790635083801870468) (lf 7449960551) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125905692598437) (lf 3457387) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810925) (lf 122609976631447)) (node (node (lf 14161207443) (lf 16980484285) (lf 14161207443) (lf 14161207443)) (node (lf 129204361715875) (lf 15436128358) (lf 129204361715875) (lf 129204361715875)) (lf 5570601027) (lf 68725718605909)) (node (node (lf 10330428900450345598984) (lf 3391763) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3557187603) (lf 16643981329) (lf 3557187603) (lf 3557187603)) (lf 58829040083011) (lf 140202699579599)) (node (node (lf 4228128799) (lf 3506491) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136309) (lf 138550948364346) (lf 66524279136309) (lf 66524279136309)) (lf 8781650092566125297862) (lf 130857387475110))) (node (node (node (lf 1679517) (lf 140203773485263) (lf 1679517) (lf 1679517)) (node (lf 88859811120685952352403462) (lf 3449251) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16980091053) (lf 14564384921)) (node (node (lf 86321931657363) (lf 17114718399) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 12080701492) (lf 7315365933) (lf 7315365933)) (lf 55531042086981) (lf 121510733455565)) (node (node (lf 7969714099905612644488) (lf 3162395) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 128653061865496) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 1585320401323032608)) (node (node (lf 14966579351) (lf 3211591) (lf 14966579351) (lf 14966579351)) (node (lf 101717107875993) (lf 136353804124246) (lf 101717107875993) (lf 101717107875993)) (lf 5839151171) (lf 59930565173323)))) (node (node (node (node (lf 1204359) (lf 1126029664986939562) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 3539287) (lf 2886000675) (lf 2886000675)) (node (lf 33539064422427) (lf 139653278580836) (lf 33539064422427) (lf 33539064422427)) (lf 12544200348022960848916)) (node (node (lf 1695903) (lf 2056403) (lf 1695903) (lf 1695903)) (node (lf 3825541157) (lf 57349) (lf 3825541157) (lf 3825541157)) (lf 12819292319) (lf 12765570287955625001034)) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 16912449543) (lf 4228243495) (lf 4228243495)) (lf 14430036163) (lf 53332690034719)) (node (node (lf 120407194820755) (lf 3162411) (lf 120407194820755) (lf 120407194820755)) (node (lf 846776247694688404) (lf 117659824472116) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027432133) (lf 7181459491))) (node (node (node (lf 73735) (lf 130307900350669) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 3514795) (lf 55528894275619) (lf 55528894275619)) (lf 7010609527555859234970) (lf 52232641470487)) (node (node (lf 1812127763) (lf 16846250171) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 12483338298) (lf 58827831877675) (lf 58827831877675)) (lf 1564849) (lf 9224371956933029675210)) (node (node (lf 6715326495144419672198) (lf 3195149) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288719405) (lf 14362001425) (lf 3288719405) (lf 3288719405)) (lf 14564335813) (lf 140202833862875)) (node (node (lf 10537361557) (lf 3522869) (lf 10537361557) (lf 10537361557)) (node (lf 105015642841255) (lf 128655075131446) (lf 105015642841255) (lf 105015642841255)) (lf 7449731143) (lf 129757741613220))) (node (node (node (lf 237573) (lf 8523735143) (lf 237573) (lf 237573)) (node (lf 8412490009117514285188) (lf 3441009) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12685107381) (lf 999917878962176150)) (node (node (lf 1220629) (lf 2089087) (lf 1220629) (lf 1220629)) (node (lf 1053937981860438178) (lf 16912449541) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644359235) (lf 68725987057749)) (node (node (lf 101715094462613) (lf 3195157) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 17046683665) (lf 3959840803) (lf 3959840803)) (lf 12175256455500821782594) (lf 9371954918371161194654)) (node (node (lf 6375596059) (lf 3309885) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 123159530176596) (lf 31339638497305) (lf 31339638497305)) (lf 12396644407632502292496) (lf 6913040425))) (node (node (node (lf 385041) (lf 1144045712696983758) (lf 385041) (lf 385041)) (node (lf 100617059377319) (lf 3187075) (lf 100617059377319) (lf 100617059377319)) (lf 9298010295745849426076) (lf 123709622493337)) (node (node (lf 117108525670547) (lf 17114833145) (lf 117108525670547) (lf 117108525670547)) (node (lf 11611234469) (lf 12483354682) (lf 11611234469) (lf 11611234469)) (lf 14295802051) (lf 139103053766813)) (node (node (lf 7969822190145161560200) (lf 3178785) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538930286613) (lf 98967321215016) (lf 33538930286613) (lf 33538930286613)) (lf 1053962173398212802) (lf 15101321377)) (node (node (lf 53328528793625) (lf 3195211) (lf 53328528793625) (lf 53328528793625)) (node (lf 12416622745) (lf 125358956118106) (lf 12416622745) (lf 12416622745)) (lf 14430150867) (lf 58830516477995)))) (node (node (node (node (lf 1597587) (lf 8389501035) (lf 1597587) (lf 1597587)) (node (lf 87650737709102135901454371) (lf 3490139) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 32439015923739) (lf 139653412798566) (lf 32439015923739) (lf 32439015923739)) (lf 121510330785941)) (node (node (lf 139273) (lf 2039929) (lf 139273) (lf 139273)) (node (lf 101716168335525) (lf 1187845) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309487) (lf 12765570287405265141786)) (node (node (lf 84023517438318590189256710) (lf 3326211) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702699) (lf 10200743953) (lf 11879702699) (lf 11879702699)) (lf 15503909063) (lf 69825498701903)) (node (node (lf 981871590655615122) (lf 3309867) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638441930775) (lf 126455917625396) (lf 34638441930775) (lf 34638441930775)) (lf 15906480325) (lf 6778806341))) (node (node (node (lf 1122439) (lf 139104127590605) (lf 1122439) (lf 1122439)) (node (lf 88255274378863047984037892) (lf 3391845) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9224218816401005428890) (lf 1540282755446358038)) (node (node (lf 5570256915) (lf 68726792364093) (lf 5570256915) (lf 5570256915)) (node (lf 10994736874783114616866) (lf 14362386518) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1548449) (lf 9224362949183415074970)) (node (node (lf 7896026205551422750854) (lf 3326221) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702701) (lf 15033171985) (lf 11879702701) (lf 11879702701)) (lf 118761216065732) (lf 123710025162911)) (node (node (lf 12684894365) (lf 3506487) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552530086) (lf 116560715481146) (lf 855785096552530086) (lf 855785096552530086)) (lf 14966989007) (lf 61029808365639))) (node (node (node (lf 630829) (lf 61030076833871) (lf 630829) (lf 630829)) (node (lf 30239321546787) (lf 3391859) (lf 30239321546787) (lf 30239321546787)) (lf 103916399665325) (lf 123709622509781)) (node (node (lf 46731190509587) (lf 210015244501054) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703019) (lf 139271) (lf 3288703019) (lf 3288703019)) (lf 14161584323) (lf 68725718556749)) (node (node (lf 119309428007063) (lf 3211543) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170915) (lf 100065759117336) (lf 12148170915) (lf 12148170915)) (lf 129206509478091) (lf 1843297)) (node (node (lf 10805829787) (lf 3309887) (lf 10805829787) (lf 10805829787)) (node (lf 11511308765289750265880) (lf 136353669906516) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 15101206733) (lf 991333))) (node (node (node (lf 647175) (lf 1144045712428351662) (lf 647175) (lf 647175)) (node (lf 127005338427555) (lf 3416479) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705591) (lf 16711950553)) (node (node (lf 117110136316053) (lf 2089209) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 14362402902) (lf 15906250925) (lf 15906250925)) (lf 125908377182403) (lf 139103053717709)) (node (node (lf 50031738740763) (lf 3391779) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782356) (lf 117659019165736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755211) (lf 15101272273)) (node (node (lf 10805829789) (lf 3211601) (lf 10805829789) (lf 10805829789)) (node (lf 136901614280857) (lf 138553095848026) (lf 136901614280857) (lf 136901614280857)) (lf 14698602707) (lf 13355929156955920744490))))) (node (node (node (node (node (lf 286739) (lf 138004616011979) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 3424597) (lf 15100813469) (lf 15100813469)) (node (lf 9150418326558640242840) (lf 136354475212896) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8043744303020015894674)) (node (node (lf 1302673) (lf 893009) (lf 1302673) (lf 1302673)) (node (lf 8486322021408760414342) (lf 3359103) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11732412989545260630046) (lf 1794139)) (node (node (lf 7822230220957683957892) (lf 2040033) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1433647) (lf 15301640199) (lf 1433647) (lf 1433647)) (lf 8412670172895966150788) (lf 9298167940976811278492)) (node (node (lf 87421711769747) (lf 3162407) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996995733) (lf 128654135607336) (lf 103915996995733) (lf 103915996995733)) (lf 6241755205) (lf 7181475939))) (node (node (node (lf 172037) (lf 68726792478765) (lf 172037) (lf 172037)) (node (lf 12013854883) (lf 3318163) (lf 12013854883) (lf 12013854883)) (node (lf 11584834533905444192282) (lf 139654620758136) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 990910679573217476)) (node (node (lf 1319057) (lf 16980599019) (lf 1319057) (lf 1319057)) (node (lf 828759099802173604) (lf 11274616837) (lf 828759099802173604) (lf 828759099802173604)) (lf 140200551833775) (lf 121510733439131)) (node (node (lf 100615985504407) (lf 3514795) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 12080783412) (lf 16040452267) (lf 16040452267)) (lf 8486466157489704943750) (lf 69825364451407)) (node (node (lf 6241361947) (lf 3211569) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947558) (lf 102266795671606) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436465223) (lf 7315693605))) (node (node (node (lf 9739988966106397196292) (lf 1135037413930401964) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565667) (lf 3359083) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860085) (lf 119311441748119)) (node (node (lf 14161191059) (lf 1711436585126035516) (lf 14161191059) (lf 14161191059)) (node (lf 129204227498147) (lf 15301640197) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 68725987057755)) (node (node (lf 84626873552489231146975240) (lf 3293455) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691421747) (lf 15436226662) (lf 3691421747) (lf 3691421747)) (lf 118761216049288) (lf 122610245099679)) (node (node (lf 8117414157133615939732) (lf 3359035) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 15973802150))) (node (node (node (lf 1286277) (lf 140203773485287) (lf 1286277) (lf 1286277)) (node (lf 56628540203047) (lf 3375481) (lf 56628540203047) (lf 56628540203047)) (lf 12685058221) (lf 136904298930391)) (node (node (lf 46732801187861) (lf 17114816735) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094042157) (lf 11274616839) (lf 4094042157) (lf 4094042157)) (lf 1613893) (lf 123709890977997)) (node (node (lf 119309428007061) (lf 3424537) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824099) (lf 123155503644696) (lf 12550824099) (lf 12550824099)) (lf 129206509461699) (lf 1585320401457348640)) (node (node (lf 12819095707) (lf 3227973) (lf 12819095707) (lf 12819095707)) (node (lf 12416639145) (lf 125358687682646) (lf 12416639145) (lf 12416639145)) (lf 5704933443) (lf 1925227)))) (node (node (node (node (lf 1204357) (lf 1126030764565946570) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 3408215) (lf 2617548835) (lf 2617548835)) (node (lf 34638710399003) (lf 128658162139236) (lf 34638710399003) (lf 34638710399003)) (lf 1531274456545771588)) (node (node (lf 1433735) (lf 811059) (lf 1433735) (lf 1433735)) (node (lf 22542605918217) (lf 3473791) (lf 22542605918217) (lf 22542605918217)) (lf 12819325087) (lf 51133398278171)) (node (node (lf 47830433718291) (lf 3195139) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 15704342535) (lf 3154468903) (lf 3154468903)) (lf 12027664488512300269574) (lf 53332690034775)) (node (node (lf 120407060603027) (lf 3309863) (lf 120407060603027) (lf 120407060603027)) (node (lf 846777897163571364) (lf 100067638165556) (lf 846777897163571364) (lf 846777897163571364)) (lf 13758980293) (lf 6913024067))) (node (node (node (lf 1220741) (lf 68726792429645) (lf 1220741) (lf 1220741)) (node (lf 24741763391523) (lf 3440993) (lf 24741763391523) (lf 24741763391523)) (lf 105015911276699) (lf 990910679573102740)) (node (node (lf 1543675923) (lf 17114816731) (lf 1543675923) (lf 1543675923)) (node (lf 828759099802157192) (lf 12214255621) (lf 828759099802157192) (lf 828759099802157192)) (lf 1564861) (lf 122610245066907)) (node (node (lf 118208171532435) (lf 3211529) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 12483436602) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564335815) (lf 105784551419033653416149022)) (node (node (lf 6241361941) (lf 3424565) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579116744491030) (lf 123157516910646) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989323) (lf 15839568036))) (node (node (node (lf 237585) (lf 8523735147) (lf 237585) (lf 237585)) (node (lf 125906229469349) (lf 3285391) (lf 125906229469349) (lf 125906229469349)) (lf 68723570810909) (lf 118211661586583)) (node (node (lf 12013756563) (lf 16980353213) (lf 12013756563) (lf 12013756563)) (node (lf 129205167055019) (lf 15704342533) (lf 129205167055019) (lf 129205167055019)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 10330428900450345582600) (lf 3490067) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959873587) (lf 16644186232) (lf 3959873587) (lf 3959873587)) (lf 58829979623499) (lf 140202699579551)) (node (node (lf 6375612447) (lf 3522875) (lf 6375612447) (lf 6375612447)) (node (lf 31339772715033) (lf 139650460008506) (lf 31339772715033) (lf 31339772715033)) (lf 1712209) (lf 130857387475110))) (node (node (node (lf 1679533) (lf 140203773485231) (lf 1679533) (lf 1679533)) (node (lf 96218610196643) (lf 3473785) (lf 96218610196643) (lf 96218610196643)) (lf 16980091037) (lf 136903762043033)) (node (node (lf 99516071190675) (lf 17114587327) (lf 99516071190675) (lf 99516071190675)) (node (lf 90673421238059478307651620) (lf 12214255623) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 11953868503918561476612) (lf 139103053766869)) (node (node (lf 7969822190145161576596) (lf 3195163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638579221) (lf 136349643374616) (lf 31339638579221) (lf 31339638579221)) (lf 1053955576194228418) (lf 15101321437)) (node (node (lf 14966841503) (lf 3227975) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297257) (lf 138552827412566) (lf 136901614297257) (lf 136901614297257)) (lf 5839151123) (lf 59930565173291)))) (node (node (node (node (lf 1335431) (lf 1126030764498567338) (lf 1335431) (lf 1335431)) (node (lf 6644097059) (lf 3359067) (lf 6644097059) (lf 6644097059)) (node (lf 34638576115755) (lf 128658296356966) (lf 34638576115755) (lf 34638576115755)) (lf 1531274456545656852)) (node (node (lf 1695919) (lf 2056371) (lf 1695919) (lf 1695919)) (node (lf 3825606697) (lf 1105925) (lf 3825606697) (lf 3825606697)) (lf 17114325175) (lf 12765570287955625000986)) (node (node (lf 47832446984211) (lf 3260675) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 16912539772) (lf 7449468967) (lf 7449468967)) (lf 15503777987) (lf 53332690001999)) (node (node (lf 120409073901723) (lf 3195179) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163456660) (lf 119858847760436) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832771277) (lf 106993846205060452603936802))) (node (node (node (lf 188423) (lf 130307900350637) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 3162467) (lf 29140078370853) (lf 29140078370853)) (lf 9224227824150620029098) (lf 47834326425623)) (node (node (lf 3422740499) (lf 16846119099) (lf 3422740499) (lf 3422740499)) (node (lf 58827831894059) (lf 14227767301) (lf 58827831894059) (lf 58827831894059)) (lf 1564833) (lf 8191345281055680184474)) (node (node (lf 7895918115861830975622) (lf 3244301) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3288719401) (lf 14362484822) (lf 3288719401) (lf 3288719401)) (lf 14027366537) (lf 123710025195679)) (node (node (lf 12684861595) (lf 3359031) (lf 12684861595) (lf 12684861595)) (node (lf 105015642841239) (lf 136351656640566) (lf 105015642841239) (lf 105015642841239)) (lf 7449862223) (lf 1892455))) (node (node (node (lf 368645) (lf 8523735119) (lf 368645) (lf 368645)) (node (lf 8412526040113556504708) (lf 3457393) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12685107373) (lf 972895731106496662)) (node (node (lf 29138736029715) (lf 69826438225983) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944578930204834) (lf 16912523388) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644392003) (lf 53332555767837)) (node (node (lf 119307280507029) (lf 3227925) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840787) (lf 17046839422) (lf 3959840787) (lf 3959840787)) (lf 12175328513094859710530) (lf 9371954918371161129118)) (node (node (lf 4228112407) (lf 3162431) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 125358553464916) (lf 66524279119913) (lf 66524279119913)) (lf 14027448525) (lf 991335))) (node (node (node (lf 647185) (lf 1144045712696983726) (lf 647185) (lf 647185)) (node (lf 127005338443943) (lf 3219847) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 16711885013)) (node (node (lf 117110136283283) (lf 17114833121) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992683) (lf 14227767303) (lf 12684992683) (lf 12684992683)) (lf 15369543875) (lf 123709890928845)) (node (node (lf 1269787) (lf 3211553) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 100066832859176) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 15101305049)) (node (node (lf 53328528777241) (lf 3244363) (lf 53328528777241) (lf 53328528777241)) (node (lf 16711622837) (lf 126458467762266) (lf 16711622837) (lf 16711622837)) (lf 14698586323) (lf 13355938164705535475786)))) (node (node (node (node (lf 1597603) (lf 7315742797) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 3539291) (lf 11208532131) (lf 11208532131)) (node (lf 11584834534455804051498) (lf 136355146301546) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 121510599237829)) (node (node (lf 270353) (lf 25233924152) (lf 270353) (lf 270353)) (node (lf 92919941079177) (lf 1089553) (lf 92919941079177) (lf 92919941079177)) (lf 105015911309471) (lf 122610379350219)) (node (node (lf 84023517546408279781031942) (lf 3350935) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702695) (lf 10201735192) (lf 11879702695) (lf 11879702695)) (lf 118211393151171) (lf 69825498701855)) (node (node (lf 1286173) (lf 3457325) (lf 1286173) (lf 1286173)) (node (lf 31339772698647) (lf 128654940913716) (lf 31339772698647) (lf 31339772698647)) (lf 15906611405) (lf 6778806309))) (node (node (node (lf 1237127) (lf 139104127590573) (lf 1237127) (lf 1237127)) (node (lf 95119098552483) (lf 3424613) (lf 95119098552483) (lf 95119098552483)) (lf 9224227823600260169882) (lf 1540278906820018198)) (node (node (lf 82814444134824463330082835) (lf 208915598770268) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994736881380318609451) (lf 14630469637) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1515697) (lf 9224371956382669815962)) (node (node (lf 1253401) (lf 3162383) (lf 1253401) (lf 1253401)) (node (lf 11879702697) (lf 15033573472) (lf 11879702697) (lf 11879702697)) (lf 972891882010476680) (lf 140202833862863)) (node (node (lf 14832378013) (lf 3522871) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552530070) (lf 117660227125306) (lf 855785096552530070) (lf 855785096552530070)) (lf 16040730831) (lf 56631493189671))) (node (node (node (lf 9887797121271134814212) (lf 69826438324303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 30239724216359) (lf 3424627) (lf 30239724216359) (lf 30239724216359)) (lf 103916399665309) (lf 14564384981)) (node (node (lf 46732801122323) (lf 1720444884026638398) (lf 46732801122323) (lf 46732801122323)) (node (lf 3020251173) (lf 1187847) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 68725718556701)) (node (node (lf 88520954912905) (lf 3227927) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170899) (lf 102264782405656) (lf 12148170899) (lf 12148170899)) (lf 120410282221763) (lf 53332690051153)) (node (node (lf 10805829783) (lf 3350935) (lf 10805829783) (lf 10805829783)) (node (lf 12416639157) (lf 138552693194836) (lf 12416639157) (lf 12416639157)) (lf 1008921229322190992) (lf 827433))) (node (node (node (lf 385055) (lf 909421) (lf 385055) (lf 385055)) (node (lf 127005875298467) (lf 3441021) (lf 127005875298467) (lf 127005875298467)) (lf 69823216705583) (lf 15101272217)) (node (node (lf 117110136348821) (lf 2089185) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992677) (lf 14630469639) (lf 12684992677) (lf 12684992677)) (lf 14295867589) (lf 139103053717661)) (node (node (lf 50031738707987) (lf 3178789) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363446580124630417428) (lf 119858042454056) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497035) (lf 15101272225)) (node (node (lf 123705863954589) (lf 3244369) (lf 123705863954589) (lf 123705863954589)) (node (lf 12416524441) (lf 139652607492186) (lf 12416524441) (lf 12416524441)) (lf 14430134467) (lf 13355938164155175485482))))))
set_option maxRecDepth 524288 in
private def p2476684 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xdfc4d5892b150e21544714d4d87d62a5c1ac8cd11a660ca4142821f1a9712bc1c74d458052009c3338d451a930f944514d2587de34945658d4784f20f0467a8523187d349602a8a9b0052009c54a88fd15b207ec3898d4715560d241bf89ab12562a1c47188631a49351e54e8a971536008c54a8cd11a6609d41388495188e02642d1808510ca238c543892b1406335455b8cc30cc2171c32b4cd58056009c66a4d45955635141a4837e9a8b26ac4958a8710aa236a69ecd3d1556350e1fb8d209a8317d432b4d3f90fe22fa69ec029004e0d1c1bf83a71a7731a44d54d39916212446304d2991521ae268dcabb0006050c0e8810b00aa000454a8d1b155e047c4ae891112de06043eb8d29159534de38988dc9a6b1c3432a4d299a5234aa699c35907be0efa694c2791a122aac1a48029004e09e46944d2f8fb62a9a68dcd1b1a571f8c5534d278e8e196a68fca9b152a227c533892b150e237446d85b71a49346e015802719da0d144488347069e2aac5598d1b15960fcc22a8d1f152e008c1c78391048203dc010852319a5346e1f984550fa62b1c127838e99db0e9c1bccd2f136d09b642587c68007050c0e8810b04da33b408a800306f133662fb8d2680072abc553825b00aa000c0008a9508ee0c541348989122225bc0c08419081e0f0c1f78ad100523424555898b9a2a0dea1bcc10b03a2050c1368ced022a2abc553825b0052009c66c8ad107de33441e183c115560d141b08ab306f20e0c4c589ab159624ac3e38a87109623b446d8ad899b3042c0e8814304da33b408a8aaf154e34ac1a2825b00aa2a6c0008a951a120f1455583491566060466c84a112de168c56c89111282227c0428a67062e346a695c14304da33b408a8d2a9a63343446d4d2f925634b6533889e9a572abc553825b021600a40138d299a12346266dc56b0d7d262e02a8a9b0052009c0018001152a0e0c4d5892b138e283420f830f04d226244c58911122a25bc4a1818319b60212693c6e50d7134964328084925324a44da4ced957609b45538ced15a2348e2008d218cd6228a68fcab70c2634766898a0499db096c3eb8cec9a3724ac54388da9a332aac68bc37f1a2b26b4689c9211a2329a444f4d0f88da01c2686ccfb113d342e5348a7d135a0dfa684c35907c20f02683c927141134161bf8d03941228d44d94d0194fa281267fc3fb114533f61f9824f054d33ee5338cf995122a1a67bca970046093c1c7835f06ba1ec4679c4f7004133ae3a2865a99c71b1c461426d8286042c1368ce3022a2abc3f18ad104b633ac559836107d60f02675cceb135624ac4e38cd115560d241f583c308ee33ca67aca97004633c61b28363004133be532898a99c709b412d814303a2042c02a8a9b00022a5455d8cef15a233c4557811f19a225744af8aab122224544b7894303020d2466689ab1256271c6718085062a33ce1bc841e99c72abc12d8cef19c62b42678c25b04c633b2677c7db19db333c5654ceb99a233345554ce9883e339e49589c699b30d8466c83c499c7168c54e8a9707d60f0c24a84930131336654e8a97093e127404c4ccd86922636014802706fd107628e8cd2882b140c2a34379888e240c56a426d8fb207441878ccd082a107412d81430216015454d8029004e000c0008a951596338c557826d1312262c4c68911122a24644b7894312c2060c042811f0e4217ac3f18ad119a22aac1bc89ab1256283466c4ce5942229b45464ce39596096c08a8ccf157533864a189ef94ca27ba66fc78d1125337628187b299b717ac390850d0c71336631c8cd78a121f2a66ac5e50c25334e2fa865f0cad328e65189ac99a30d641f283c0999f14743e54ccd80ae0154001800103020aec4b9899b949e266a665c349088e0dea664c78f0bda224a663c82b105a017a662c46700e1330e2fa86610ca90c2618482ba9983132c2bd855509e232fe4f98a7513c532c62e48cb0997b21cc2e4809899770b4440b4cb98f0e206c3fc4cb78f0e208c3fb4cb594f2291e5448a4699671714658c32d013132be0c88199032e32bc01082c5059601c42ad8098995f06440cb855f0aca01c41608098995b0b2c21f4cab8b261af2654c3c5077a0fc409b4ca7913210a435c4ca589ce183a651ca7d14d1328608c811718ad327e5b380e51731327606a861099370dec11687b2993312943a788f2992f10e40f786b8992b066435c4c93822a0ea2648c263074d323e6428a0c991b172c35a4c8b8e961d2404c4c89924226b41be4c879222037c487800c990b24ac5014c838c0a180c0104c818de601c263fc46518c931f61b38369004131ee40888170606164c0384c7990de21b404c4c77928231d602f8c73922224d2638c90b001931be2b5881498db003402f890b14ea24ca635ca6718d32a244db4c6793e629d44fd4c65907620e40384c638ad21d2435a4c6186b6115421c4c5f88fa236a62ec51d0ca5316e2898c598aca139262bc26504ce31560068085121e29dc4a04c53922231464a08084989f22fc626c92314fd312e26d880e98930fb40b94c478bfe18040104c4584e61f2a621c12b0cad310628e8c3f84f21f2a61ec241072530ee07e862a9873140c61bc24f0f6130d63eb8b9c98671f5c5ec4c2f985e30c660887d1183130be3ee8c2d8fae3032615c02f018606d40cd808700e1) (ReplayFast.packedGroup 6 0xdfa67accc319a61c3428e8acb10aa237454689231376290c6c38cf5155d36660cc843e9b2f1f646cb4d8787d6228a67accd30a1236646c3439f8e1a1c9c1cf865492233134461439f8bfa2afa001c00302160e7c08a8aaf19ea24445684d6f8a061eb2692c4971a6525be257827912de2b2a67ac39f022a2abc0bb810b1a4a11dc6ac8aab07d6358c1df8ab3068a225c44c8cf50052009c483890315862b542238d6f0701313662689ae9a4b349447e8ad89aff1b546bf8d609aef31345034d2580060e7c69283c7120e240c5618ad50e322374543892b14561d9c36a8d769a4b009c012814f12c624ac5438d249ac7122c6b14d9384f21f1a6bec361094235f2692c90711fa2b0c56c88df8e3223721cfc8df073e000c08589109a1314743e24911922231e61e383db07b22a9c5558d0904f234cc56584af12df1f4c63c4911804e00946c948df80aa07440008a95073e0e6408f895d122225bc0c181811576000c0858ad111be11dc2078d59155625941ea8aa71a4a2b2c483890311fa2b0c56a8ad90e261b1c42a87671b4f23646d2ccf9145525960148027004a053c1c189159b36259246fcad100aa07440008a95073e0e6408f895d122225bc0c1895f122a250c00188de9b470ca404c4da1924628ba46fca9b152a241c48188fd15862b5456c87130d8e1d9c515892b150e237c6cfc85710b202126bfca091186249c5414c85990a2a1a1cfcabb00060744557839f073a35fa6cec71d0ed616ae2d588d89aff009c0128d7f1b262b426cdca7d135935fe02a8a9b004e00940008a95120e23f45618ad9090611f40c0896f12222504042871d1a9e2a1c4958963029d28f63988654881729f451e439f8006074401380251afe0e7c0a7896312d224ac4938a8714e2366c5618d9d15b223f42054d9d80aa2a6c0008a9511ba236c38e8713062e35ea6cdc90708153666669851d1596098c6cbcaa71b2b10044514d7f8006042c01380251afe2b6447e8ad107a6364e44f8d91829e363e5388d8d946a25a26bfc02b004e35fc1e783cb07a62a9c5558ad1120e240c5618ad51b1a2adc36a861714062814503892b1242248c5438a2d14fe236c3b68881117d36363308cfe9aff00ac0138025029e258c4b289691256248449389b7150e28145388d7e9b17140c3d84d8990b61f026c3c3a7111e1f026c2c4ff0c4d360e4918a6a92db29d44b64d8191ba16dc46d4d7f91ba0e9c44f870d11222b443098cc3156d35f645884389af702140c189411ad729dc4b7440b913e2b42001c1d10216050c00181150815354e1b0845b0871102e5578d531586102c23b849715b21c646b58ad111ba35e6543892b14060fac6b08d77956e35d633b88a29ad71c646b5440b95862abc0bb8029004e102c56883eb1ab20efc5558345112e22641b08cf51566240c56a844706fe35be4d7892314fe230446186c10d8e207455f8acf0ad61af2205caaf1586102c44f8a6712562a1c0bb8055000235bc559818112de24444ec8d7315b21c6446e88d90632121a6b9c36111620efc6b8c4b9087135be56a889f14d224844d68029199634cc555440b80aa2a6c014802700022a5447c889f15b2299c53487191256248454389ad11ba236418c8857010a25046998911155625bc1bf8383081606026a9c055153600043ae81fb12ea243449f896d0302354c0c14d6b913e33ec46e4d539aa6241c5684d539aa635aa6b6c6390b6a23626a9ca9b152a23fc44f8ad914ce1c8c23f892b1aa602126b5c8ff113e2b6453387231ad324ac54388dc9acf0a645534d6588c210e26b1c361077d358601580271ab5357e12787ae9abb14140384d5b8bc6184a6acc35907ca0efa6abc925132535563a185690d7d106627c862685e320fc0384003800611dc55d814303a2042c02a8029004e000454a841905e22abc08f83eb1a6625741df8aab12220d141bf896f1366060c4938a0919aa351455b42f188ee050c0f981d102ee015454d8029004e000454a83a311fa2b6423e848315660604178896d12de2aac486891106fe25d44a089ab03f60214495871d1aa72a1c6a74d518daa185a6a7c85711b134664958a8711b10bc61fb835b08aa31842628435071e22d4178831d19ef088416a4c7999ee2b1a4c8c96f14ee257220cc00308ee2aec0a181d102160154014802700022a545688991155e047c699895d155624444b781810832345a4c8c10b03a20e8c5688029004e3464568847702ee26443ae8c7915b211f45598c611156242263cc47703e605dc63c8abf1a7a103c55988b118c131e654e8a970bfa1d1445786b90d7e196c0f888f309be16442e08c790add35365348d4794fa29ea69ec8f9113e2b545348d1b8d8e248453d88c29323015454d8001158607ec4ba890d12da060423e88ff15b1000e55d8d1b15a2000c0a181d1021601540008a951a7a2abc08f895b12ba257c4868911122a25d44b78943030226440c14d458cc2228a692c3ef1a8d264602a8a9b0052009c0128d25154e351456581fb11fa2b643898d4d15560d241bf89ab135a24ac4908a871322238c44282989a9b23f456c8a9d152e2a6c014802500462a546688d33050209fc24a8c470132168c29280850cae198455b8cd5140628144958921150e2644471830d0531351601480270f6e23f456c8d4515861c4c6a68aab0692)) (q (ReplayFast.packedGroup 6 0x395c03280610e161cc43844e5f80c62a8411182529cbb284c51a89bc9cb7283c53e8a5c9cb318e4647860e9caf022c043806500c21dbc3ac88f90e15395644f87671b4336845354993932638fa729c96f14cd394608a863c9c9f021c57080cd026d393650181151256283431e4e499c920df2725c5e30c1d34ee69d83a89bbb02a405283ef1bb939264b789aa9c8f213c46c4e458c0a066a721c5090a81390623b88dc9c7f178c3084df7815202941e383d31bed38f613f87ce9c7709fc3e54e3992062d3a71bc56f0d7d38d668a83829c6733445954e31909e38b2717cb571c5b1c6446c4e2b8bc61b543088e299aee2312713c7df1645389608a8b1e9c4702a405282ae9c4302a405283ef055d387e2f6890c9c3b1b5445f4e1b9032234a70cc5e70bd231b270bc35d06be008270ac06115420e3c1cb835f0205384e4db8a8912c538461a788929c1f22ac21b4e0d91b2382e42587c4921f29dc4874c7798ee0212704c1150c7d381e1a383a89c0b1ffc3fc857f0aa9380e1fd82ae9c0303841be4d5b81ca356a6ffc93300bd37f647c8b569bf702a405383c7079a13142458b2a9a9b353444f4df9989e29aa6fbc2ad04f22caa6fac66b0d062cdc58f8df38bc637c6072861098a7314c49a4c7187b2227a486c90d18e137be3bb870a9bdb29c468386109bd703941be4d55916617f46aa4de9856a0ae434b869502f605fc2a9854f18d9319e633855493e729d44f94de789b6163c28343b3843e0ecc1c94de58bee1ae26f1c8c314f224ac5438c5e9bc3032c09a4ddf87ce377613c82ac9a1f11bc6874ddb8b3216543d64dd984fa1f2a6ebc5fd0bea1c226eac27d0f8d374e1f383bc9ba314746174dcf8fb2147460c4dcd8cd619f45f24dcb8b36141a6e4c7b11591371e45288a9184e1c4c5fd4dc58bfa1afc35a865b01921bd40cd4c818dea32026e1c3ff041205ca6e0c46b072136fe28d87c49a83198c6a04dbd89ee1ec26ddc26f055536e613883c09b6f22641df4db58e7236ce28c86589b6320643d64d9f84b61f3a6b3c27f078134f638787669a5f11f446f4d2b9a0229a268fc25b0f8d345e4958a0d0c71344e45f8c7999f229e254bc819111528165688a050002256c5514a058002100c55149c799ca18e24d6ca6d1421264e647863892df2a24506495b8d06228a02acc8511b1000e33788a28003042c0018ad1000204545578c7900a9249e0428487128a293c4ed49258dfa234a02ac001022a2abc0018ad10226042c02a8ad9113e125c6998aab0052009c5348921135a0dfc1a283bf07ce34aa02ac029004e0094011889f14d229c44908927135a28144b48d61029e2adc02a8aab06fe33341a28ab31ac6122c1f383c5154e1f6c3f08acb158e09fc28187b10f5a0c041294055913e29bc492899314ce24ac5438055153600a40128a9506b234cc1ef84770782237446d88df04b61cac0fd8975121a24fc54b808515960c3413c8d668003042c0018ad1157600044ad8aaf07b2344c0158029004e26b45028ccd06fe2acc4488d630c260f9c55b8d1f154d256e0018ad107b20e7e0148027068e345a000c00315a20e7c557810b155634cc1ac83df078200041ed896f154d00060018ad1073e2abc0858aab157634cc24b8ad908ee015454d8027004a000454a889f14ce29a4538892b1242249c5438a0512d223740a781d9138e047c0fd895b14ea25d268fc7db1a7916ae2d485aa952f0d6468f8477077e0f846974a2594ea28921cfc00315a22aac55d810b073e2b5447c890508d62b6456183d3152e227a69ec41d15952a5e54b8027004a008c5338a6914e224ac4908927150e28144b4814f138e237446c847708fa213c5598acf11560d6c21b82d1188e226a1cfc00315a20f4c555810b153a2a5c0138025113e29a45388921124e28144b4814f03e60e7c56c88ff158628a455b85f50cbe334c28c86550a3a23bc3a2874f15962afc04c87db1a7a2a9c22083f31aa30cfc2624a298056009c6a84a0986b611541c7439f804a009c0018ad107a6227c538892712d2053c533892b150e0444085805515362a545048ac303f625d4486893f1452236c46c8483010a19941cf4a2995362a546cf4a0991aa000c45d875d1211271e01580270e1a1d843898617157e2adc2fe865f0ca92526514891f810a247c4a4400394120454557810b0006050c4e34d7f888e10824e3c3c71b5a36c455589071206358c5618ad51566111c6bf89c69b6336b46ac8477120e240c47e8ac315aa2b6438c88df150e24ac51587670daa271e33b8ab68007282408a80030216271a6bcc5eb0e1e1a5a4e3c9c7120e2b0a4e3caaf1b62228448188fd1ac62b5456c8ab30e32271c5558d3308ee35e446f4db19b0e2aba4e3c0290692111c66589ab135e24ac49189c7150e29fc210842511b2230423b82b11096213c40c83bf159e225c4084a3d8bfa28f2504cabb141219ac6d64daf940a29f45164dad878e228a6cbc8910c2533d64d784211246272a504cabb0cd633d455d810b0056009c483890315862b546cb8ab70daa185c50489271366228c014802707d60fdc5578aab07460dfa6d5c8b71135365e2fa86570a3a365c565486390c6236267acabb0216241c48188fd15862b5456c866b005600a40138cf5156e1b5430b8a09124e26cc45183eb07ee2abc5558da9868e) (ReplayFast.packedGroup 6 0x2cfc5a9881d16ae1c646898e469e072d2c7698f0700ca01843048f029e13087c6414f0787623afc05580a50dd21bbc59f8b330bc623d45ab884f0e3223645468a6d142218e42848544947f29b451f4ed380ca3b4c030867d0cee1c2a769c3b11d7e1bbc59985e30dd22cfc5a58089011623d45ab887b0e32213c76987c49cd7320c44d496794da259a1d8c3b1169e240c7354f0580c20194781c9070e1539ae1d88b4f120e39aa780c8910c2139ae59b83b1169e0184032870b0cc239aa75ac65f1d693aa623b8ea89dff06ac3b34efd93c226fa764c89b101e20442b582291d910ec61d88b369df31f4c5a1865f08290ec61d8865f1ce13b9e44e89089bdf11dc59580a9014e11f4597845b098a057477343b19d7e37bc45485fd1df2226c48c8ebf0bfa196c1d88e71010e2b843368de09df7093c1524ef98a3a3a3a77bc08700c23bd6067819a87630ec47474ef381ca185a678caa115c233c21d8cebf1bde22a42fe89190152029c28e865b119e226c1db83b1098937be738806100ca37ba778c01d0a4604d432d4eef905222fa776c36111353bae5508ae11c2e226a774c3ff09893b9e0438ae11dbb04d46f080c908713afe75f8b431dba3b963ee8b4e9dc708e41bf4ee181560294570808b0a8a151c27a85269dbf33ec46c4edd9206018403287071d9e3afc73e4edb917e3b467688a7e9db309cc3e34ed7916a226a76ac8ff16ad3b3e4838b4e9d7f3afc767806500c210543844ed391b214244e34ed194da284431c4ecf920a3b3a738c0ab014a1f5c73885449d9f3afc0308065082a1c0a766c24f164d105605580a508293b2e52c8a569d9331f41694ec782ea2c7a762ce990c713b0e1af889a9d8317d43294ebf8eee3afa303c01b003e181a650c3a919420e9a4a1c94301093afe59d806100ca1c0c3838dfd0c3e1b0432f8b3f0e262cdc2f58ebf14da28bc5468ebc9d7f02ac0528e439422390c31c4ebd8e261d8c44188d89d7702144a28a4f12f207e275ccda50ecd3ade517876c9bef0f6c6fb8b22946728d45194eb58bea3172759c81d117d3ac600e81991c6d3abe65a87f89d5b1b046fc4eab8d4e226a754c10b07513a9e44c856b18de10cc35f4ea389fa1eb2742c7ad16853a06284810b0c81395e2f58e50922324441bd4e2594f2230a48cce81123224ae47e8b4e92470f1c2018e250751248640c87ae92333a145a98e810d82248472b8b1f1d3e29ac4918a7f12323a8c595491992322cdc7428b531cae2c7c74f8a6712562834535892314fe3a0438686c11ca217ac45f8b3b10322074457869f1d4d3a8e05480a7092e0f7c7514e9f8152029444f83d307b63a7a74ece9d1645395e4908e57014e029407e83f51d4319e40ba49218ede3a043608e8516a62c9c7508a69124229ec48c808b010e1d4c457869f117e206440e8ea7969623ac4074ea5888e230a751ce9b09893a8605480a5113e0f341eb8e9f96562c8c3eb8e9d9bbe2d1a74dc44111853a664b78a2a9d0b246472b808b010e1bbc37c87529d03246472b808b010e1d64372875a93b72a14494837a923324647408e851cae1c34360808b010e1dbc3ab869f0d461a844ed8b4f0cc23a62528ca871512294274ccb5716a6228c20083f7096612e45938e99150e24ac53c88c3117e111c40c8829165e2d0c21c8e5f0f5d3a66595808915c2236446e8e471096215423e8b4b168e2cbc3e38cbb05053a5e43e880e9cd739ac4514e9586b610e2735c40116461f647378b4693b73a0404580870ede1d5c35086a30d3e24645958e8516a62d5c72b870d0d82276c73584b30972227c044806314ce29a44958921150e29ec46c88dd117e212c23e8819165e10e421d8367101e0b52735ce5712322cac4ed8e811d0a2d4c5ab870d0d82227c05480a714ce29a44958921150e29ec46e88c308ee110426249db814e02941e383cd07a62c9c58f866301fa05d248cce8116ae3a145a98e570bea1c3436080a9014e022c0438e6b078e1dbc59f87570d4224644618441098a122c59784471d262c9a48cc39915be02a4053809b00c6018453c8a7b125624845438a2d11b223743b18767063211dc2d581cd098a02144a2891913b6121c20484751d270d6444d4e8d98f2230a735ce6b1d1a227c5a74e9198f22362735ce811d0a2d4c5ab870d0d8202a4053808b010e299c534892b12422a1c53d88dd118611dc220876f0eae131435186a107be2c9c2238e6b165d3a3e3eb8b469d1b395c3308d869d171d9c4618e899a8e28b2743c0a7014a04ac1f881729d0b395c04580870dde1be43ab4e8386c6226a740c73b00c201943a288f90e0d39d60bb86969cc30d8421b4e5780ca018472b8e610e761d143814e73849e0aba735c3610871398603280610ede1c0c350869f1cae17f4730808b011239ac5958e75169e3a04739887b0fae34245a34e819cae39847358b2b1cea39fe5a78e7d8fba2d0a73dc84b11b139e642a88d89ceb19ac7378e75168d39de54688d89ceb228c1f787d9164539ce04480631066205444d836106c60b4a735cb570e1a39aa738c51d168d338667080849cd739ac5a38903169e14747388e0d94ce24ac5438e0c9ce302ac052889f07a615143368b1e9cdf02ac0528e6d8a3a19ac2a24e6b8fae38e2734c0e506fd399e5468e6594da26ea521ca6d1485398e09581729cc3))) (q (q (ReplayFast.packedGroup 6 0x1e647c88bd09f0b39ac5d488fd17ba3d5c506c89f1f0a29a24dbc84b1cd62ea47f08be110aa213c5ec8bdb1fca3f144838bd117ba28341e383ff07e62d844db8b92941b212c7f08be110aa2f644278bdb1fca241c5ee87dd17ae3f145e88e6b175213147b5820917262d841e689b798e204545338a89136e28347d14fe5916a3f8457c8b3315723f945ee89090fba2f5c41988d31022203c3d68591059213dc0388c7d037210e27f2caf916662ae420084c50f8e1f1413b8fe38a36145c04c8c7d03ba10e27f0caf916662ae445888fd17ba30cc47987c70f8a09dc28d8517013231f47efc1e908713f762f58bd09fb7035c0a44cc7859210da629c85710b2331c7e68c531fa13f660d788c29e2f3c5c0424cc79f9a3f546634fd785f20b527eac6db1fa7113c4614fd1918222fc227844d0db2017a7e7c319062e0e9a7e6c4851f971c7c46e4cc798a6331a070c0e1089e0df27e4c1af06f93f1e728889107553efe04c8c7d1f7d3f1657c8b331572212c42a8bd90f8a1f1c292852304ee09cc04c80210e7a080c0c9812f03e13efe7df84389277017c513893a9f871c8c7e0c5eb0c713df60e187829dbb13143ba877f040e08241018edd0caa3df444c84389f7f064c0104fbd903a23027ddc6c717a53ee67b58b929f6f0d1c08a83cb075639743204fb59a8e283a7a8cc7d00423d4421c43a5874a05227d9c8b7116a2f4c5ed87130d8e3ec67238faf98f23aca7d6c10b07553eae38c872b010a251449f8a4f14ea25e449680490296053407081fa921f243c0064fa991b21c3432d4fa78d8e3aca639c33b00be31cc4d349e794ca279a7d2c84b10aa34245ec4f81845a3e024f2ca7713c93e8e42587c70f8a096c28483ab112218fa7d0ca6d142218f27cfc5090c813e7606181b5020d3e6e11082569f33012c0b54f97844e089421b4f958a121f127aac04b0d0605ca4dfc6c7117d258e1a3828d16622adc57b88fd120e228c5f08bd50d062d8408a83cb12c60eac12d82ad008a14cc0a68969146a2a44716884b10aa1f345ec4963822a1c644db89bf15122784515896315261dac0a68e2d1e7e174402488591ea93e4e08a8b609f2339ac5d4834717ae256c5b08829022a0f2c4608a7f14da26bc4dd837b075608b412d82a69f1f33947284f8d8096151a7c5cc7911813e2663e8f878a2e1f127c2ca7d14f62302623cc45188d3e0e5998ab90882116c22c845706f62f7c038822d0a0223047c0c8190f693dfe2ee87829efb28f432a860103393dee2c988469ef308b41574f778e263dd642d88d89ee70b4421b4f7188723d742624f6f8a2a195a7b6c4f70f593dae1278a089dbb077c25e8edc9ed314543294f678e8a23ca7b2c5fd11353d8e6198bdc9ebb07740d9820a9e9b1b047594cf3848633ca735cf6317a20f9c1b083bd1eba2f7447e8be104e20f9c6b1810b06c22be455c89071e9a2f54546871914da284431e8e6b1ebd3d8e1f38f5d1a422f727b0c56709c93d7e2f58bd29ebb0f9c1b083bd04f230ca7adc18d08713d6628087ac98f710fc21b81b718f53d5e1e383cd172611542624f55810a3c5c4964f5390662042421c81910212106420806f10853d46068889a93d729d44f54f4f916620427a6c90711fa2f545f08e2d11be215423b8bd91e9709e41de4f49869e11f42104f4784fe0f127a2c06d00d621127a1c51b0f953d0644f8e530c813bfe53f8a2f0db63bfc4614f3f890a3cf639688dc9cd722dc7354f3b893e32c279cc439086a22d479bc32705a93cd637f86fd00e13cce38b876b0b4e18e2798c4b9095e0ef2797c393071e07040814f2d892a049c1df4f2b915e22dc5e74f2997fe22c45e04f2780661ec252eca5d11253c9612187ae9b4701046d14f23805e00cc3154915922a0df2790c349068e2e9a78fc5f50cc218a278ecb1301313c6e0f5865a9917322c78cc6b90d76138c2b74e5b8f0a1e1c60b4e119c22396c7284f1794ea24fa78ac4db0add3c4e33b8bfa9e23224c72d86389e1f00bc019862c9e1312444794e7f8d4a39fa764c5091d913c16042811b128a293c4b04ed386920dea764c10b0c7d390e25083c48d4b240c3524df5868e324a654cd131c59320e41188be91a3206445f46a5876218c43528f0511a23b82491c38b0f61234633b8f048d4b248c47a8ed31d7e22cc4918df511322a845708c830d4a1a9c4688b2f1d921bbc03286030a0e18144838b3f07622ccc2f18631010e2d5c38c8e431a5e2374595847704fe32a2721c0ab014a2a345368e4291a30b4440a88d1087937d675f89230dde3b2476988b307622464360889b1bea15ac35f8ef711963a9a6facb33154201942838cf11656385c59385e3015602942a385410d0637d42848b1f140604545448a0d0c7d385e5508ae11c2d248e7648907167e3b4c75f88b3076224640308aa115c2019438585f711360d147848c7d19e22cbc5958677114623f45ab8d2f08fa2a3473289229e1322cc03180650ad61afc77b88491d4d3b267698907167e3afc1d8808900c62a8457086c11e1e2d4c377883316661eb43d785e309ce183c5018a89150e3b2442588671c5d3b2645987c71e123b22787c90700c2019445d8f0b0e153c3647e8b569e1719dc20a4a0794da281a783c60f189f313c5034f0394fe22fa769cb4b1da63c1c1d88ebf0d823c0c59986e511fa) (ReplayFast.packedGroup 6 0x21a4407493f9ca22d823e6c57509162ea457c8b33091a123c04c849117c21e044838bd50f9a12cc4518f6b1726146c7058cd68f9b241c5ea857509222f84259890317be122c5d48fb30f022be4599848d091e02645eb882908ee34845e8871911be2a345458a6d14fa26ec5088a7b117e1b043638bd31146146c23b8af916661a0c5b081151ca2178444883af04b61f346598c8c8f031e047b147bb809615123c0cbd90aea12cc2458ba909222f8423b885511b62a3453689bb0fa22f5c7b588a317260d1c690868317a22d841e58c928eff36943b5477b94b229323bac29f0a8115d62ba84bb1ee239ac5d48bdd097a3d5c3ba8bd708aa2e4c1a38a7313c226d46a68f828eeb1f745ee45759ee22f743dd8575127e39ac5d48af916662ae43ee8bd712c61dec44a8897116a239445589090efe1dd419f834110f6176c28d8f4304e60a8479c85410a021e023bfcbe107fe0fcc5c9877f10f6146c2e589690cca194a3bfc3f317260ffc1958ccf12d11dd67b88bdd0ef622ac2ba88e512122f8444a8e6b17521f745eb89630f7624fc7b584c517261dd43bf820918ba25a65b0896917511dee3dd8f7117ba1f745eb857515f22ccc55c8c4711fe241463e8edd067e0d044db89db0ef6322a63ecbdd0fba2f5c3dd857515f22ccc55c8c7d13b61dec43d8f4304e60a746de8f508ef720dc402883510d21dec21d4c7d86560c9c3e584370a2e31f276ec8ff17c23dc45ee8e6b1752258c49f8af91ed613145c9820916c23b744b4cbdd051a2cc455b8af717a2045444f8a6b14e23b7c5368a350e5a2a344b48fab1993120c46d4c8b93b633243d849b784860a6c4db87ca988f2f547358ba91ee22f743ee8bd712c61eec57c8b331572227c5358a6d151a322c5f0890913b620cc41e883f11962f6c0388e470e1a1c4c38c8bd317a2064428e8c470d71322e7358ba91ee22f743ee8bd712c6227c5348a7d14f61eec2ba8af916662ae447c887110ce23ac4398bdf17b6026475986c10d8e2f4c0cb89db1916164c35d4f7191fa240c4838bdf17c224fc5ea8e6b17521eec2008d2117a238b45468a6d14221c647d988a30d062d8472885e111360d6c66b8b9299e7012c0ba4cd7868e19ac3418bd116c21c64716811507962a3453689bb14220eac320825b19ad1eee3dd8f6294e729cc44f49db8f5a1ebc4ed8501049a01c23ddce6b17522f6449f840111fa241c5f08bd50fa22f5c6908f6b17a22e4c38c8e2d151a29b44dd8a110f76228a52bc8050f5d1eee1a3868316c20f2c08a86410f760eaa499cd0d1c591dee04c818900e115d6499857506821dec5ee87dd17ae295c45a88ab0f8e0a6c66fc7b10f5e3326280884694af15d44998ab915f212ec6794a498a021ec23bdcab915f224cc2ba84bb1fc22f845998903120e2f7c5ea8fb30ef524ce7358ba90aea12ec7f08be1097e0d04198893f16622adc5ec8c330fa22f745eb8903120e34847b58bdf17aa2f445c98fb31c5a0d1c5468a8b151e29b453e8a5914be29ec5248a5719923dc45ed881d0f1a337c7598fd111161fdc2f586d9126617444f985549ee32be45998ab91f4a01c44ed8819117e1b043638bd3032210e421d88991eb7202c35e49db8f5a1ebc27b824318fa3d6c0104963878e0f347dc45759cd62ea44b18bdd16662ae42ba844108aa116c22c84bd08ae2e4c5ef8f5700e20d1c7b887dd116a2f5c5ed8501103a1ec4460822d13b526be53689ae9ee32f745ef84410fba2f5c7d28bdb103a28322bacfe71f0a2f847358ba90aea0ffc1f98b6117263efc7f38ab915f233ce599877a8f0301c4423818d0f5a33cc3d7477b8f8e09dc7d145759fce258c7c28af9166613142ba88ab0f8e1f1448482770a36080c04c457592c62f747358ba90fba2f5c7b58b93079a13147f38ab915f23e247c28be1127e2ccc21c843703663dc4482877f0ef61e047f2857505f2211c280853d1fc6147428b82cb17a2008444f81991dbe32be3918bd28aeb3e2421b84391fd201c428085a10a7a170465785170ae93fa612687ae9fcb3e2421b82cf1f453dc655c8af91f1210dc5998fe51ee21f1c025827704e60abc12682d49fcf258c7b14f9194fa29227c2c96317ba39ac5d48b33157223e45ef8fe10fba110422a8459097a115c5eb8b9300e23d5c7c283470a0220643da822d1315258e47e8be112062f7c200890717aa3ecc57c8b331572258c5eb87d117b23e244ad8f71088211545c98f911a422f424b1c8fd17c2240c5ef8401120e2f5449f8b33157234845e88e2d151629f453d89630882116422b88c100e220647ac496388023dac5c98d2117a239ac5d484c503e6258a7dfc8b70f8e1f145e9825b0a1214745e887231f6d25065368a6b113d24d67ea885f010a250453b89351fa2209c412805e927f212c49f833f09763f845f08855109e2f645ed88b51f7d3f1627b84e49f7f2be45998ab91f471f1c3e28f97136f146c28b8fbe927f21fc7358ba916662ae44db844108aa116c22c84bd08ae2e4c5ef8071068e3e145f0884f17b6230453f8a6d135e24fc3ee8f5706f62f5c1168a87906a14043da493f936e116c5ef887f08aa2e4c22084bd1f0a2f844608a7915122a1c42b88591cd62ea425c8b3115ee2f744838bd51f9a021449f8a75148a3e8a7d2c835101e163c3d64fa390aa2f7414687e51f4a)) (q (ReplayFast.packedGroup 6 0x6840d486970c22281c50d50119ad63142807c5eb0c7936763b38d9d0da631da806d00d07a20f5c5c7500d96ea0f345bb5009a012402c5f9872317c9402e389871917c540266058bf10e1e2ffa6e3cdc7180d401e1a783a6a00b301c3638bfaa0071d343a780188b7b16f42e38544a0030b4463d4fff95a2301c5888b4d16de1d9c3b181f703ea3ff62e985d118ed3fee5f58be9109a1fe27fcc0ff08d20e427fbcf8917e13fd608a86409fe73fcc5bb83db16b93fce1e983d116b13fc660586c717fd3fbe28287b29fdb0c9c195822a9fd709f43e74fe7976e2f2c7c48c269fcb025c2e18fe3902e2a841694fe18b8e170c2724fd1808600fc32b4fbf83da04ea7dccb5f1f122d727d9c5c70a4d3eae60286c717f13e8e611882318293e767c48e4717693e6e42687f69e4f00c47934f8988fa23727c2c5cb10fa3e0e04987588eab00c401783928ea31d5404a87509ee3024404687589ed717e444d4f5d83da04da7abc4f50a7d3d560f6813c9ea31f7c3f18c109e8f0d7444d4f3b87220e5c1ae82549e7320744148c0e9e5b2b4c5a78070985717dc27e856b0c5a203c55086bd106a30aa778cb8917962e845828c109d6330043638bf49b972d9408a8bac962f2f8c3638be494ef29dc58b88be9acb354c38386269aa718ac0e1862695d30d7c2fd889a923324643768ae8963704c41df4b179182111c5cc86c7172d2c4e1a182fd05e62042586ca190d8e296a584c4db09f22bd2572c01b06be2b92582c44710522bb4580cc4d11812bf61b5803f00820f0a57cc04300821f3a31bc63707552bd64078aa110912bc65db8a59044a0ef253eca7d10221ecc544c22115112bb611c8cca95d31a7c3788aa100e12b9607b8ae187260e4417f825494ef29dc45f4ac18ad61392550c80f05f2205a544c2f504a529f662585050ada203a53bcbc30d8e2f0253ac5ff1de129b645b8eb080432af40104a619572298252fcab114bd297656b8a5c94b72b1452d4a5995a62962527cadb149d28ee5568a3a94732a9451c4a37959a28da51acac91469289e5548a26943b2ad450e4a1995822862532c8ab1ac9298e2458d5293bf2a844ef403d805a00f204cc0311b950136016804c808f02740234049813a0122023c035008d012601a80488033006404c4017802e026200ac0150131008657e802094c32be40104a5f95e2008252ecb170041296e582802094b32c4c0104a4f9636008251dcaed004128e65728020946f2c340104a3596120082513cae90041287657a802094332c0401049df95c20082047c08f0041023604680208087010c01040418082008201ec03d004102460488020807f00fc010405f93be017a006c9df001925ee4ef897a810b289c042491b944e246a49cca4f12712476527891c922f293c48b491394ca244a4e2ca651389260e532898292bf29944af495794ca255a498ca6512611e5e53b879693eb29dc4fa499794ee265a4c0ca771301255653b8954929f29d44a749d794ea275a4caca751329261e53a898692fb29b44be4a1794fa297210eca7d043902fe53e80be942729f450c49c994fa27224a8ca8912a124f6544893c93c32a2450b431b93c20c6a177c9e105dd251e4f08946939f27844e7496b93c225aa4a2ca351289268e51a8a1c934328d4509494b94b2252a449ca631125267e530889292fb297c449495194b6224a3cbca390f2d253e51b8796929b28ec3cb431b93460c6a177c9a105dd252e4cf82ee843b25f410e40bf929a02fa4a3c951017d25164a780be927b252c05f4085928e021249cc9450109017e49e805e926f24dc02f491d9272017a006c91d0019246e48d800c922f245c00649139226003265dc8b5197531ee45a8c7a9b8b22a46e24c578072315a794c89f180d3bc600c8ef09d6318147584f15916a2042485c02912153a9e4598ea687670d8c1d94d73894235ca6c4c78d1b113b760218f3a9d0f0d8c7a34e6b880a3d526f3c3e91e5935961ad8d649b9f1f8c6e7439f879a0e7a6a9c8ab1aa532f60218cbc823b00dc08e41f9813e07e20fdc09f03f503ae01380ea8677028419d423d805208f208fc037023d046e01b811a84d700e41354269807209a2287c03b0a1d144601d851089e300ac2784cc180563302277c02b09dd175605185d498c722cc6314047804a011a024c025009103a601380e8994f225c6534de1915a226a6e5c2f51f3533b61fb8a0899af0fcc7b54cb38cde3a1a658c0331b95326601f8de08a4f010c2934c8d916232622efc0ab0bbd04060178100820b00bc0824103805e040a083c02f020d0d0e0548342809b00f4026430985ba0c22105c0a70415322e0218cb0826b00fc09a4137807e04da09dc03f027504e601f813885130104144428380820a0a09ec03f02790426017810884b300c412c428780820a1a145c04105150a16020828498df22cc63745078066141a12bc03104ad0956018825484a700c41294c7d814e3d72623c02f1f3929ee2c78f1494e73cac7944a6b8066379a485c7850f1e1e44006823d121629d44bf4a4d86c23d2a508c04b02e526de2b486b492c729ac5368a8d11bd1f3629287ce8f0315a440745758aea12cc3e68bdd0f0212445f0848b175211dc4db8f6b12c62e4c1a38d3110961f1c12d8cec93b70e9c4ddce6711b526de3e68bdd136b1f745eb49698ad2) (q (ReplayFast.packedGroup 6 0x16ac62850999a2a42622d5c5ab03f21daa891c1cd0ecd44860fc8f3295db0d242238313083e272c4e789af150a3b4c57688c1045a2484600511f869229fc53c89af12fa339c210841f04361fcc15e8059046e060c06f8380a23b0d24223911b1b022a3454589af1a8e272485d90691d4a108436e911512da37fa88dc349088e24e478b897322363a9446086dd0dbe37fc674d06905c633a44d5511b869229fc53c89af19ce4454210511981ce0e0288bc5fd0cde41fa88ac34921760df4889c0df03054446073910f8702184411890eaa21b17a406f86109adb1cac6b6510b8b6a18e24e3c72b138e218a884cb7707d62b9c590889d21923c5c4e083dd01ca38fc6908b7ca20f1c3438c910116f94416386871922072fb4880c5fd21ff04ac87ec66d0ca9432638e90c889d33c5c2748c50a1f73ff43b150f990aa2e7287bc84f173d43d678b8c51213643d48758deca1eb038c06c84e99bfe13a448750f38f161e2448750f18e3242fa877c84f180943b684d8df121d7179c2f4890ea1d307540fb8761030617a4847411f816a047a873c4e70f61439611282d2a05b12048164d3593722a2c1d488dd021634d286ac89f14d2366c83490bb14e228cc5338cf904620ddc86a848108fe235c18650e38bc62fc2865c12b1aad36762fe831704fe196c3a190b89aaf19b428e8656862f09fc29290b8861b432c0fc8d9c808f0d2444f8a691b360dfc07280df20d242ec4c68a711466299c67c8a6f1aae272446d88dd0e3e1c740238f1718a225d46ff909b053307e42e9876c808f0c3418983170532109c0c189711262011a870c2b30849437e309879d12a143761d48bb6a1a705dc35c4917942e184c267894c90cb227c5348d0121a50dde44f8a6719f2237438e871f11b629a46cd90bb1392340411880290692245c4e48d01046e08c411c802906921b4c84d8e191276314450b886110ca0c4c4a684cf083e0ddc3094917a1a2245c2f3860f21b7133c50b4917922e244c4b9894303060c4c21350cd846a227c5348d9b217627241a490d121b60ddc86650db913e29a46808ded21b3185c84584ed1bfd435e78b8c511bfe426c2768616a1ab227c5348d9b2176299c67c8d0111b2236c38f871d08fe434e78b894318a237fc84d84e9122643462f480df1bd913a62f384e90c1d433e1a48b11169a433c4d58c6919ce0ea481580b50841433e1a490bb06fa037c5888b4d2056433c4dc502b87523f3c815811ca19f2724866c4212156107a865c97512ee3c5c84d90c98b561d8a659cb2b163e32cc59b50c7909e303a862c40307d62d72861c5e70f2625f2860c2c71e9d42fe2f1863ca17b178c4be50bb86921114073837ca173006400a8040a16f0df40d18420a16b1fe42bf87fea16735ac4cb82bd084a42c60588182a15f20dc3d950ad83f21da2855c3131af542a62e18a7aa147428c2104ded9bda227a853c78f0f223152852c84f18bd428e4e78a92a1432154601509f89ce184a80dc2392035427636185e5069234146f88231046e280c68089e112a228b434b86950ec605ec0bf84d70af231b284dc6d70da631d284cc3d720d30d24834509790aa317a70cc231046e386284acd030c2d424e32b86550a46147c3ab80930509424636185e506920f540728df11406282c4f089290d2e103e207837ca11f0f54682c0e51a0a37c2846c2210f650cce26b8a8b14262a4c6f487950a9e15443f6890f121a37fc6288443046e0ccc177400d89ae1e1c3c5890f001a25dc4fc81f90ed215e42d28556a117179c2f4890ca1132a345488a071b0628cc308889f18e21d9c06a83c7201a2d640f9866d210f04ac0b750858be6244a841cb45161631da840c5f50cc641fe0958654a0fb1e4c83dc5f1142d41e611687aea0ef3ad420e8d090b9607b43ab507587ae227a839c4e720e31ec43d6906f8602094a836c89707d241ae09583bea0d3110c11b837aa0cf27ac4f1503f8bc62a345488a07135a40fc4be503d8bd62a345488a07135a360c4be8a330c7200ec833889f07ae2dec553903ca0cf00ec5ee8ad12079345e68b8a66a0cb28cc3b1503d8d8640f2831c61306fe4186273822d0f61417e67288d8a0bb1b0c308505b9f1211f41e482631cce401a82cc47d0751415e3c6885b20ab285c829ca8b11b1414607d862ea09f17e427e84e4a09b120423f8c76a0870d242f58a17151623744cf89a3134225444d58a2b1e22410c31e504b8f0e285a824c34f2049411e08583bea08b05fc636504383ae410401d847f11b216d449c8f1712b225e482286970ece05ec821504586921b243628dff08860e0476980af07aa03aa821c40f03f20f547694ce1807611fc46c85b519c21442820c0a3013e1daa59dcb3b0032005400b8a18a07f28cc31c903da05e1d8a81dc4f1207300344f4502f89aa169c308860f01be160481750378692285a81ac9e1148e37a43fc5011a0220602819c1cb016a06840c050318f0a1e2c80f502f89e2278c4f5890d0f221442816c47f1e0940ae4af8942a0530d8c14250279f12409650b8a8aa0471e2c3c48785007638fc06f901ca04307e448e8978a03f00ec2d6901d8a2200344f8501b869234046cd8a1706fe3b4c3c4878b01ce037c221890d1bfe1b4c80cc4ed0c1d405e5cb870f172940564ba81f8a027179436187630ece16ac49c897903f2) (ReplayFast.packedGroup 6 0x20cc6084377932e35ac1a4823904620af487590ed084e280c0c1895100121e5a03dc0e507aa1c7438f834918e23684534807b1b360ddc1bf50f58146027c04e876d029e259c5174dc588fe1c7438f8da1184a1c3438f871d08fe368438c8bed08123712870c8a906920b6c22182371902423c35c90eb02ee43826e2c5fd231a04cc6e78dc5169e2b4c3ec8c190f8a38ec3e5832b0b8a42e26d0c0e507aa0d24638909914d229c46808d9b1b1a33341bf823121ea00dc01a814a80af0e64204805717162c845918aa915ce2dec5ac8da111ba236423b848108fe212c1f48e4710ae21545c38f17170a25d46ce919d16fa281c4d685e3221a40b431e4da1a20e2d6202bc0571b42467e3f18bdc9b43467c5a68da12081467e46c884b11ba11fc2408477073210248cb8c2515a62d3c5888b6f07d2391c42b8855183e3c5c60c8975233a281c4d6910d205a367485f8bec9b3b17f409583bf07863a1c1b2828115fa36742918d26a33b0d244e58a2f0ece07e40cf8445034231948cdc42523330ac47a7519791ba12041eb9099232241d45348a711b3628cc66687670ec643560fc89770ba631d202bc70d0e32015c5b0910117a1015e02b90d5220b028c04f8b4d1d6f1db46d0cda120e9015e02b91050146027c75b519596de464e2fe907ea31b373c32d50d58d0e43545b78aa315c6011a86ac7190d0e46345f68abb15f6011e1eb90d5008d015e882919300ad44166c19075220a2dba8c9c71923222dbc8c68beca3230f5c44f8ca3217546362fe870d21fd015e5178719231a015c02e919117da2bec1eb85aaa32317f4386909921fe2dba84cc3d7213146368c6802b004e2b4430b83d71a0633328c6d18d231f1f8c588518d88fe1c7438f918b9e2e25d48c4c1f91ffa1db28c3c44911820b8c20f5185890211fc6285183869e41628c0c8dd08fe120446188bf0ec64324224858518ed45fe33c912ca2fb17f4865517b964e005400c8017147545e68038b8ea2ef05043b351758a961a528b9cd471d49424e2fa812b07860efc1b1836521262bf27ddc6d51f7545c65348a67139233e4210868b11b945be82090c90ece405678b81a9202945b638990c90ec6314463a890f0af217c434a516b8d8e1c4c7528c7911b945a60e880b50305459e6a68ea4a2cb074c8924d159a9a3a943608d15088e2f843f08c1506920df406a8d7b8a0618b2059c0b10166109450b83110fdd2bb659e8ac316060d242238ce914fe29e44d78ce719f20df421088db11ba36040d180b115da07546bd4ce98692111c75288c10b1633a48b081a7035e10848b1c37d135e272a8b0c6e1123a28828afcd1506f91e9e00380b107021e9c11e5149a01a0f648a48b58a25319ec7ed9041154624dc48e895712e644a28adc381016203aa8a8c7470e86124c78e4d3b802e2962644d0b70692111c75288c10db233a400288dd151a2a2c54889af139228cc4c68ed30842107c1189041122b24ec8af40059d4a1b0444e8349088e1c6448a8d3b000a2ca459a86611e3e34d406a8c889a7728144c68d3b155d001638f8447118233a475286d9216e0d248a8891d000a00dc57789730752060c4dc89c90841245675287610e321c343608349088e456c8b0809d166a420478f8cc3163a035408589150299458675287610e321c7c3868447118233a436c90b70692454448e8005006e00d457d89732102060c5718421029a259c4e550b78692111c85b515fa24a26748af439f873e2aba8afc07f22bb207415e515b92ca2aec8408aa2a2b3227c5885129a25203ac0c1838103a208c4320863d09a6244a85bcfd514fe29e44d78ce7216d455e5988ab70d0e0d24223915711ba2a3454589af1cca351c4e483a91d4a10840e886d92249455e57b8b31156e1a1c1a4871922a2454c5e88d4716c217f43378d34a2ab3f5462680e0a2a71c7438f8349088e454453f8a79135e339c67c837d0842107c46d80d72155454638e871f0692111c75288c10db233a463a8c5110b2236c5468a8b135e2724892842099d30d24674514f950628cc3b3514392ba25dc62881f9228535063318d40a29b44cc5c1514b8c8218e405c811aa2931c3438c908116f9451e06a8380a28b02bc2f7863ca2871dac79985a70bde046c320514190b6306289fc237070144f606a9137852a0e026a0c12b077e35041e1836306ca189c26c8040985722cc5ee85f7169e2b4c6089137185603ec07886271e9e296428282c700e144ee577882587d635d22a6c47f09020d24223871d11ae250c628891318ea42cc2a688250f261fda7edc6610cf62d8a3f7c7ef0579000601380250002052a08fc47f08fa12041a4871d0e321d8449c8c5112ca25cc4b08c7505c610940c1811f1fb544e65d48b61222e2f42897ca7f1d4a1b64360844711823f5454689cb08fe12041a4898d1da641a41be912f224a08c46ff80d515ee10944ca8f1f057a2bec3f58e2ca26f2f742fb8628a26b26cc6c6814aa2673d3c898ca890f5d44be54689cb1d4a1b647ea847f09020d242238ed320d244941188c7512761094628899d0e3a0af449a88d88b5711fc24085aa9e8300ec01b8f41162144b62818626a2573b4c834823118d944a62f780b50c7916ae44f8a691b3641a463a8c510e3a16aa893c4fd0c4d44961a4906906fa24740588973030516ae5468a2f12ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1f646e847f0902236414c83d500fa2adc5988af717ba2f4c638909914d229c46cd8a3310ae38048c28c751ffa1b143b1407d91ba42448478bfb0dae1b4c03e4299a33e237414c86c30dae1b4c55f8aff16722fec1eb90751b0616aa14cc8dd08fe120446c834905322fec5888b4d1c8e215c8c289f5122f17948098a2f145a281c4be8a130c1e1a54267857b0aad0a6683a919700f729c45199040808f1c4c38f871d157e2bfc59c8b7f17a62fec03d909920ea46440238a7108fe461451989392136047e4bc918880af1a1c02b811f11ba2364240847f05322c845538ae717122dec36b885718a235ac84d8ec507b231c465189169d8b236442a8b851f122ddc59088dd08fe12045738857127225e45548b23109611dc2048b5903f20fa46ce8b7d0bc6220c3e2876b0a123b1248bc4430692227c769911514d20b7c4e4842485330a6448b919e9b4320cc469491787aa237423f848111b20d2436b86d301ca01f46128ad116222d347238857183e314484d8443046e0ce483489b1135626cc683891710fe252a48bcb1115a2212c15882b31e9e43ac41990df182101f607283d511ba11fc24088d9069231c484c8a6914e234046cd8a33199a0dfc82082390462368449d807d10c6217c70c891685330a648cf4fc9888a3f221bbc1f91ffa1daa14cc8d91096237423f84811f121a1c1a486d7053230945688b11169a2edc5b78e4710ae215460f8c51183235ac84d8377088608dc5f685e31e820e0406f8183205a18f450789c9142e109487982b123193d0646c885511ba12044d5896f12a20c3631c84d519c10a6646e847f090211dc46c8f8908120f5c84c907514d229c46cd8a33199a41041868a9915be2bbc7a08ae315f60fa46ce88551615047e36083490e1a1c7c38e8719023e2e2c5908aa715ce2e245bd8b7d115217f435c817705322d641ec8c7101ca29a46cd89c906fa110c84d918519ea236a14cc71916fa2b9c5538b210e3a1c7c386829911b633d44e58d83113e44048064cf5884e108417083132136314214cc47d220e2dda08fc299233e0f543b080e5023e02745a6814f1b1e41d208fc3d50e321c7438f870d0d821a1c1a4807b184a2b445888bed115217f435c8177023e236c42c8c512136110c67a9068823f01ec5888ad10da61b5c1ea875f0e3a235c8c2909b088641a44d889ab13660ce47658ce71b1a047c44542998e321c7438f870d0d820d2414c8bdf16622bdc5ee8b6117a222a41eb909920ea17f45348a670d722724634817722022ea423e8c5f200e3f3c213884f04ba31446e2c99705790a6634382991b8a43363f18b4c9b8b1c6438e871f1b8a2b445888bb708fa0f2462f90cf0886426c42c8c509b8b1c741a483d7213241d45348a671b3631a4666909b1b8a11f4577918485331c6438690cd05322c748808b34a19b440c5b74377969e2b4c204847707d2367214cc7190e3a1c34360868707ae426483a8a691b36333484d8299008e2b8c8808afa853311dc8c28a99162a2b8c57d83e9115217f409586b5077e196c1b1836509be010a02bc6870812015c14c8f891fce2ddc5d48b29219a465a14cc3490e3e1c7438c829916422a9c5738b8916f62ddc806889f08fa317c8688a6914ce34046cd8c692056401c7e780e51be231441bf820f21d50a6638e871f0d0e0d2414c83d506ee2cc457b8bdd175231c484c847d18be29a45338d9b139231a470083a9200e3f3c086825d18a235ac4cb884f03060af4213437787aa1c7438f86870692039487a807b184a2b445888bb708fa0ddc62f407b8e3a1c7c6d0847f00f50a6638c871d0e3e0d2414c8b3115ee2f745d483d708fa317c44f8a6914ce43ee6cd8c6920560ea48038fcf000e002405780b904c631441bf8a17109e08e43cb4299a20a1c6438e871f0d0e0d2414c8ad116222edc23e83c918be433c222844310b23c5c7fe897503f21db45178a071cca443481542998692464483a8a6718d20a646e2c047006e00e41d78aee808f0f5c83a8a691b363334023429987ae41d45348d9b199a29c45198d830e3a1c7c23e847f15de3c5c2d589750531015e343834900ae371446e848108fe43345908aa715ce2e245bd83d918e203945348a711b3628cc85d837d0ec6110c7fe50cd91ba11fc24083d5211e2adc5988af717ba31c484c8a6914e2366c5198e0121f5423e1ea88dd08fe120446c834901ca43d48668ad11622215c8c28d6b2332110c11b9069211e26ac2f490eb19ce0acc2128059030546665888ad107aa039487a813f1ffe28bc50389af21da4386118837ea19b0f5407290f518e236845388a332191371634383490e3e1c746e28b8b16422a9c5738b8916f60f6463880e514d229bc6808d9b1d96185c85d837d06fe139c221822d21c2236c42790cd170e2e0c874c8330f65438638e871f08fe235c8c28f171ffa31d44d285890676222a6e2cdc5233d38061a484451c0137161ea871d0e3e1a1c1a480e521ea371446d807b184a2b44588837790b20ddc50389af221a41a485d837f046213a21bbc70d0d0e0f5407290f500f62b445698b4f1622272c38c8bed0bfa1c7c38e8c5121c2212c1a48855109e307c1bb819f088a31948cc841e86ef307c58883d501ca43d46288d6b145e272c568868706923ff43b6837706fe43a44d984271a0e0ac486b918d9e9e) (ReplayFast.packedGroup 6 0x36e5468d8315522a346c18c71135a0d2483a8b7b16b2227c80687d70fba2e145c180db008e2dfc81e85e50d8642245be40db915245f45be87190bc618e42848e3b20e213dc51380cf8c0a0d9444d40b9819e386c02b8a8d1b062aa402b8a8d1b0631c406787190e261c344d78349081202e48a48b5916fe2df433180da819f015c0678a1f184a3ccc5b78fff17113d066ab90cb1e810176364805ca0a3307c3c38c10a0872a445198a8d135a0204890501d8ece1d8c0e590d49fff3d4428187b10cf21eb418088cb107a41447964f3397123f9c7998b889e83042c82c8bb69e671edc1ea8bfb16222b443048a9114662a344d689af15160d247a8850320ee1eb43d88bed106608b42f58c1f20860dfc31e863920fa1e5406b81411e66407250fc057151a360c50f8aa9a0ea2e2a50fc057151a360c6388a1f01722aa2771c7d717092aa65548b230fba2e0c33c85030f621eb418088cb107a414403840b98172015a50fd07516b1033e02b8a8d1b06033c5c590751849033e2fb8057151a26bc1a486ef019e2e247a08b6f143e2edc1e48ee2943f015c0678a1e9dc719e4314912d01aa3b8c6084f4180ae033c5c48a8d1cca0d241ea8f41143e2edc23e905b07523064085841c9fcf1f6460c4f4180ae033c5c483d5151a39941a48bed143e2edc23e8c92943f17dc4548b891ea2140c44d830d8f621eb41b1906e819f1bbc2fb8a8d1b0602e46388b590fba45fc5c140b9951a360c83a405780ae245a02ec17b0d2d015e02b8609081202e446e88d908ee212c0678b89184a2b445698b4f16222d347f38e4710aa307c60c830d16de0fa47ff8bfb21262fb42f58a1f00b91b161a48d9b14260e04075800902fe155c34e405d91ba236442b85eb230a27d44aa8e471f120d243628f4100ba110c11b838101d600240bf91450aae283c509869c943f229c1a4819f0d9211140bd8c650d2e204450f82b1139e1092362c5eb090211fc49c8979230a0ddc63a8a2f145a1b144d68a130d2e18f40bf902c9fff229c2fb86ef1b3a437c44d836506c6441457c430d88123f9c46c88551832391c60f88a715a62e244258609219e437c5fd830d0bea226c1b2836322062be2186c3d511b221545a68ad111ba12041a48bed0bd6441c7ff823720d2410c4d5896f0619441e1a48f411c013ffe5f685eb027e23745888b4d11b2215c8c2885515a211fc2408c750d8a3ffc51789ad061a25f286fc8a70bee1bbc44d86b506ca0d8c2b58af8a19f229c86787510bea437a867c8a70bee226c1b28363219e2be2067c0cf1211437e44d836506c643ec57c4a7d8fb6306a067c0b911b2212c46e84771f12015c20487e316ee391c42a8b87170a229c86f8b5907d2441c06787dd0f8a2e0c28d883314f9441e554910721261d42883c8a715522c8c2fb86ef1b3a226c1b28363144e44167f2856b0eb244060f486bca1bf391c5c388d910aa2e147c48b77114e2c844258349081231c45348a6712de437c0678b7f220a17842fa8a1716fa4244880510591b221545c28f8916ee2c84425889b06ca0d8c51384c722022df4881c5230cb60ee43e7510194ce25bc46e88d910aa12042f58ce10c71033e45385f70dde1ad46f2889b0ad6033c1b18a26a1bf229c86f87510bea226c1b28363144e43ee29187c4a1bf229c2fb889b06ca0d8c51390cf8ad6205c55082d3215b0a043e350ab9ffa42b2849c6632125426614087cea123135431c508f8d321524407501384f60ef27e4c1b50186040203dc07b113d02e602b80b91c37386c5c44ec5836a18b270dc70d0e322fb46e7cdcf0cbe3b0205cc7190e1a015c05c8bef1c363ade75a8c1a9c371f6c5c540b981720f6444f8a691b361c64389870d00ae0d2420487e316fe2df432f80db8bee22a43778f0f0c4e18a46f286b501aa06d4061819b09b6163c1be8095010e11042b78c6511a502e602b890901b61b0438c871d0e3e1c4c38683491c36402457f8b3916fe2d942fa90810cc60f5c83a8bad0c5229a4533847d18be03546cd8c6920560ea41d3837f1f9e001c00480b904c608e46288a17109e1e5a70dc6c10fc61c344548de502ee17dc35a8f0f0e321024591914916fa2d6444f90810cc629a45bb86270c5227247a484db0b1e03ec07884410336234c04a8c650add047e1a48fc881b71c6438e871f0e261c341a4811f01b6402457f8b7f16ca42041eb9075175a29a4533847d21f6317a06dc7190e1a0d242fb80db17162dc45f783d720ea42043318a67177231a423e83a91b6f042c32a40db8bee047c38686ef1152379435a817701b5047e051809f1d6e2c8206dc7190e3a1c7c386834901b62a9c573914916fa2d6444f908114d2299c5388b77139231a45198c5f1f9e3d2449c84450886047a06dc7190e1a0d241eb907514ce31a406d803700722b8c57d83ab21022bba06dc3d720ea29a46cd8ccd14e228cc7c889c921321c7438f834901b6236c2108427088a0c4c8c540db8e3a1c7c23f88d7230a24e44bc89970a923c3c1a49189088a3b4c1be84250462035406d82bd0c5a243c3f3858f14f61e4c04587f71a1e386a02bc057122f2e043f18c068b5704ac6db907e80fb0d241be8421083e037c0ea90aa80af0d2402b804711ba2364240847f00fa2c845738b7f17122dec2f286c31c8e215c8c289f5122e0f6414cc0e51bd9)) (q (ReplayFast.packedGroup 6 0x1b3c8b6499b86920f548aa847f088e3a9446086d90daa1b1c55b8b3115ee2074416904d1276215c4ce88d9151a2a2c4d789c91323332c8b2910692cb17d42fb9008922f140c315454d8bda18e2002c00d0172287c00290090cc2153458b88a28a9b1c4c59c8aff157e0d241ea915522a611f46c38bac800b1c6438f8713088e0d242fb854d122e25941e48005216e29fc53c89af1cca339c1be83a9084202c408e899122d1259686287192209245e38c8fdb08fa43144514761804e00a41c0454d8bee1c7c389844706920f548aa854d000a29fc53c89af19ce0df466590690842107c06b8231030625cc4cd8cf911b6216442782bc8a9b0f541a49155088e11f448b87611d4a29fc5408a79135e1dec673898d06fa332c83480d7046244ec38c87131a8a15323b0c8d708fa0d241ea9155027e1c6438e870d088e1b0436c87610ebe259484889b115de2aa457d49b1a30a413480d8339105a26c4765888aa1232ca45548b34922f11f41a483d522aa04fc2fb87190e261c3422388a107d63c8c5778aaf16522cac5d58ec1122e1b0437686f11d4a01c453f8a8114f20b6c4d7877b19ce0df46658c8981ae08c42a6491799863c7c0608916943f003405c8c89143e2c5c6ba4eb78146027c3b44ce191ba12047c48ce1205a190a58bd0c5080611f48b58b64943f111c1a483d522aa287c5468a8b135e26b46a3837d131a3a9406a80d70d821b643638f1f15fe2ce458b912b0bda42444be4a1f8c1223747c488d91c8e215c89d847f09020d241ea9155143e259c4d7800120d23ff475b86c722073a9474487629d6f2ce475b4a1f94fe287c832c6c71d49322600680b9088e17dc8329103151a2a2c54889af135a351c4e48a331d4a2304360882919122b8c583867b2259322622388c1105a3a9436c86c11faa17dc3438609069244846448421225244f43145121888e230441685f71d4a1b0436c8fd5069244bc7ed9120a25f11fc23e84810bee111c1a4912f22413ff60518ffca25f19ec8209143154631d2890c62901aa44dc1be51039f124314881910115c5440e7c490c52206441288ac059069206a40d08381220f109411882bca20b3f6c45151039f12431446e88d910ae215488189ad109611fc24088a30cf62c745b5893912c21f14284914aa207236442b88dd08fe12042238a2f14fe3f54460888120823aec3b551018cf6228a832c5f70d0e003405c844706920f548aa9065151a2a2c54889af1a8e27245198ccb131a41a47528c89118208c436c848108fe41048928dff084a26548ae5065801a02e434390649a8b351459a506591b23e2446e8609104a2abc5948aef1c8e215c75b89af143d3ade1ea8ccb046241a4223834906fa11fc2409155230a3ff480d90b30db241944e64a1f88fe12041a483d522aa111c5178a7f20823a944608f17225e1b6441689b31bfe363400040b9801a02e44818b8a8173003475b890317be02e450f90df96e24356201895aa19f042c85f4e018a122b5e2f18638943f2a344d78a0715aa2d4458a834907aa0394700837f045a08e450f90e7182502e656b871917de02e446d884b10aa342460d40b98e322fbc23e80b91a4142763e88c1a95af23747c488d908ee2ee405c884b10aa306c5a98ad70f8a1f1c28b851b04fe0a0452e90b906ca424e09683bea11343ac50b506f89aa144282dc3f112b541663358c5ca07b2784515501b87aa38048348c749e8316ec2ef4eb7801a3d0480d8eb7151a399481e8b71208719ec20188a2a07b0d241ea882517720ea41d3810b022a098c5f7841d18353ade46f8bef11ba1c3446d88551d6d406e481800c9fff0d24221913e9e83003423e80b91ae93cce33d83f11145386e33b912c955319846618ec10262245e33085f71e3e189c7e4810109b2379435b806d11660cce2e0856e81b7440435a40b987d6015e4818bb8801b003445d8908808f1b548b3400d922e015c20480b901b62e246128aa9078e0f241ea8bb716de003438c804717da3ccc7a0400d9e822f745a68b1115a22e245488a331516284c1a48e1b17f617943618a1700ba1a5434b854902fe05f4199800d183e304445388332262205270dc7b716de10243438f3317da2f745468a071c363f9e36b80e71c7d3cce5a78ad31fce45446ce4e1b97ba2d345888ad117122a445198a8b13922a344d689af06922fb42f18639217e285c26a8e1b1ad645a47998443046e10941c082b3190d3cce84d901c955302e402b80db17ba2d345888ad1184a2e245488a331516284c54689af140e0d2485d8aa9008e2fec2f286c3213a285c34a86970a9205fc0be8333001a307c60888a7106620545448ca50f652aa602b80b901b60d245c48bdd151a26bc85d8f3315522dbc38c8bed0e1a2d345888ad108123ffc5db8f411fcf04ac1f485fd169e2b4c7f38d9d0cb6379c1e08493062d3ffe38e871f135e42ec8348e65140e0d2423e83a704ba097c628909b221a13a27f3c12b06ca0d8c32d852314b13cce7998f419fce2e22799cb8917ba2a344d790bb06922aa45ee8b8916de1edc54689af217641a45a68b1115a2399454583491e822fb42f1901b1e653d062fe8f409e672a344d68a8b0bc618e481f8a172136135470dc97713da410c2884aa9969a2c445688a8d135e281c072837f045a08e460890e7143f185c30986d31c31) (ReplayFast.packedGroup 6 0x256a6f5c3c707aa44045b94d9d971a36745828c149b3b2e3468a8c271b3a24a45428deb1d493f6e12387ae9bd73fc460586d517c217dc3608e1a9b3b302c7ed8be10daa3a945418a3314fe0d242238b8d056642ec665822d16aa2c6456c8d9d1bd6281c855d0e70c1d36765c686d51d4a29fc50390bb20d2111c1a48a83146626b473282b316aa2b646ce901d217e2fc2848d14f1d49406e51987689fb7332c75bc22d1b1534561eb916718160f5c0238be11fe217dc68a4d35801a30a44818d349c3324c449b4deb8462386484585d312ea37aa700c7e3171937ae3b681cf03f137162738da18bca183a6cecb7316aa2c6456c901d0ece1d8c0f985d30cda24744bc81f9039a0ea45dd83e9025605bc06a837f1c3218426a2c793122534d60068c53971a1f8c6134aed8a061b162fa865f0c4d02e64538da0801b001400689031812111c5c08b3d15862c0c1a480b90d8a2f5457688dd1b02236c42c8c5316ce100c69a8a7919ce10840ea87610d0e000c8044d35909e301442584471d4a2304366881910522fcc8998c0098a7111c1a483d5056626ac4948ce7150a108475281d50d9a446a576cbd5088e2cf45618349151a2a2c4d78d4713923a944608421083e461c36686dd0dbe2064414891d12763004554c973133a1ebc116838101be182c0c1897d00fe1fbe10d87ee8d8b1b141e383d522022d9a362c6c512ca1824223834915da1a1c804866115523a946a38d351b0e2eba554c3490d821a2c78f842101aa458a362c609088e2cf4561834911ba2a3454589af1a8e272475288c1230e108420f88191056207441481a722c224dc49d805f18021a3c4ab899d13f225f410d82bd01061ebc1168ccb07aa1b1205cc00d000a240c6048b8108fa2ebc1f580b917aa2aa46298a1e8673120423f8f1713f61b7436f904d105a0ce4644c5d51115314e2238b3d15862c0c1a482b312522a1475288c10dba1b7c416904d0e5634845f24aa9800a00344818aa918112c5e1a48447056611f436e86df209a3ffc06f902d217d2aa61a4844717022f545818ac3167a26c41598a1f92b62d9a4c8c93b133a111c1a489909363111c4d5892919f22a1446c8ea51182215c36e86df105a413205cc00d000a11f44128bae80b331444278dc4800b00341a480b91176111c0028b2115ce01645bd86d51d4a29fc53c8a83140e26bc4d68ce719f228cc4d8916b0842107c46e88df1b02236c0ea83130e1a2df46288d6b16fe17f40bb8b7b109e2e1c45986b90d7e1644385819f221a060a4d8c349090211f423f8b7706ee1c34389871916fe2df488b8b5901ca44241be437791b2212c42a8b851a122df470087c480b3001405c800d00b245ac5bf85f715ce2a9c590834906ee237446f8d8111b61c3438f8b7d10b2213c42a86611d82330c4a18b87170a148c0858cef1166226c0658a27041a0d8c1358b77075e314c3afcd4713710dde5bf85f7154e2c842238349151a2a2c4d78d4713923a947ea88c10842107c8c386c10db2206440e882902ee0ac449b891d12762e1c4c18973133a22cc4088de50d7a17141bb8183000e02c411e838086ef072403f8759057a3c7c108914680b30014006847d104a2dda002c0b9001a001402c916b088e0d241bb875f0e1a1c7c38e871913621b547528a7f14f2351c7328cf911b6287c3b08b39163a2cd458b85fd0cde0f2469a4a1f806e00e457f8ae315f60ebc88b8aee8ec30d2453c8ce7083e0c4c2108a7f135e1d84042893918a226744b9911f0bd243ac0c18231223126c61bb875f0e321c348b58bd3143e0f2485b91568ebf111c1a488dd151a2a2c54889af1a8e272451987611d4a3f544608421230e2aa436c86d5103224dc4ab882917ae1ebc116915a86ef45ac223834906ee23743af86d5056624566268ea48ebf0f543af834922aa45ac55b8af722a50dde1ea875f069245542238a8d151626bc6a389c90ec2332c8348ea51182108420f82310db22452159c3d51bd5016623e80590e1a1c4c38c83771362287c58b82b315fe2b8c577911715f52c5e59c8b1d1652445c59a42b38e260d242238ea514fe26bc3b08a7919ce281c38e847f090246144a18d6b162e037c0738183084a322415990eb122625f4267860e99130d2475284470902039c38e847f127225e453f89af0ec22a0c5199188962f1d848874a1fa2722f4a4d8c6d522723eea1bbc44706920f543af837715ee1b540728ea5133731341be475f96621b5407290f486ef0d241ea91550e26111c1bb8ea514fe2a0453c89af0ef6339c3b08ccb06fa41a4644437786920f548aa88d70e3a1b6436a875f156e26c202cc47d1336431458b8377150628cc5548a7919f2236453f89ad135e11fc2408a1f00b23ffc8b7847d08ee102436a8fbb16662ae45d48b6110ae21548c28bd912aa3674075914517a1287e1bb8a8314662aa453c8cf911b20d242238a7f135e1d846738a1f11b20d243b0847f0902391c42b91851272265c4bc90ab222a220c3b44a1f8db6287a58bc95b15c52aa659886d51d6d287e36c885720990dde23f8481088e3a947ea88c10db21b5455b8b3115ee20b4826891d10ae25e446c8a9114660dda4cdc47f0902111c1a483d522aa266c53f8a79150626bc67389e119f228cc3b08ccb06fa41a446c823101ca035c5988af71c8e215c8c2904d2166))) (q (q (ReplayFast.packedGroup 6 0x2c445688bfb22ba2f7415990bb01be2dbc104908717da1cac2f1918512a242cc3c9890e8f2f41a423e8bb7169a2c44568870d088e0d2475288c1023e20ac48e904d14421c9c39586e117f62fb415991948a97107c3f588da8167431422383491d1202cc3f18ad116222d342a588dd151a2a2c4d789ad1a8e272475288c1223e107c21088191056069c63a8dff12ba25b44a783d507922dbc334867517da2f743cb9169217d152e3f1854b13230f544b0c67f16dd152e3f189cd0ce2111c1a48bdd0a960acc5f6866916dd255654689ad217d13565b78209210d02ce862844706923a2405984d511ba2a3454589af1a8e3a9446088191052253c1eb83d507922fb46088b6f176e08240959087147a03545fd83810d9a08b466e8bdc929f102466587e3045a1ebc77844d588ee11f426a83c707ae0f545698bed176e2dbc09583bf078622641b183650cae145402044d588fe111c1a489cd131a0df483480d509aa2a2c6a389c90fc63a944608b4d17da1b0408f882b103a2644366914517b9135646c885510961f8c5f68d09183102ce74490c5088e0d243ae895507ae0f541e48ad116222d345b78209016623745468a8b135a351c4e48ea51182447c20f8421103220ac414881d0562069c63a8dff183e25744b689950f2e2fec8b0916911663d3c2f18643102a17144be84d50436253c15e87b7060e21f23cbc9ad0bd605f40bf897d0236086c32184d5121902ce4aa83d707aa2dbc5a68b1115a2111c20480b3135624a44d88cf9150a23647238ea51182447c4258857183e1b0440c882922ee30ac5fd40b3890225541eb83d5169a2c4456883c9088e0d240598bdd0f2e2a3454589ad1a8e3a9488f86df0dba24744b0913719c3178c06f902a8f2f178c1a488d91c8e215442b879701be40b47ff8a7f135a25f432184d519c13ffe752911f16091e5e8c2844706923ffc1c0823104722c147528a7f140e25f430a84cf0f2d2c1636f86dd209902ce4aa83d707aa2dbc5a68b1115a20f1c2238349081218245828bfb22f22a2c6a389c91d4a230488f86cf0da237fc48e899512b20a541c080eb000e02ca8bcc5eb11b2391c42a885722f203540b7810b0c7a283c6a38ea5223e45da8bcd185088e0d247ff8381046208e48bb8ea514fe29e44be89e10f2e135c34a51778d9e1b448264b058c120f5c1ea8b6f22ba17dc37280d501f6189c1c0822d047230442828f2d160a2a2c6a3892111812c1660888d91c8e212c60f8837185525562238349139a26341be906912aa152c46e8a8d151626b46a389c90fc63a942108b4d17ba1b7c36e860b0d9a37fc31e896d22d1152e8c78b050bd643342a58a8b1a8e1f8c75286cd17b9152e46c8857199608c48348349088e0df44c691850fc62f7485d80df0d9a41344878ea50a962c5e53c89e10d292c1623f9069069226342238b051516351c4e487e31d4a23045a68bdd0dbe1b7440e8990960b463c86688d910ae391c23f8481199608c48348349088e0df44c69185160a283c3f18bdd21762c5c8598ea522db273c5424b058692111c1be8d4713923a9408f90b2939b111c1a489ab1252339c67c8a8511ba23647238ea51182447c3f1884b10ae307c40c882b15a22c445a6904d0da2069c8cd8bfa92ab111c1a48409131a0df406a915d12aa23745468a8b1a8e27243f18ea51182107c2108b11169a3bc45fd86c1023e1b3c40c881d056205fc34786290c5e307c895897d112a17e4282878f102a204460c88690ad925561a4844706fa035420489551516351c3f18ea51de21b04281862e92ab11fc665823120d20d24223837d0c122c1446c8e4710aa215c8b691670bd62554866918f230925564aa8997057a45d421289cb139a25f44d1879709ae1a728bac17f02f603aa8b6c8d910ae11fc2408ccb046241a41a4844706fa263407080d722ce17ac8b68a7913c21f8c5888b4d1286413448986cf22e945b6223887f1181459e3f18bfaa10f0fa484351659a0e267a8b1c78712f9456e8ad8c50a2bb17dc372862892932524397515ba1e62542862d0c522af241c744515591b2391c42a8c16a18b43145c589051d11454e273915181aa184a8a7c47f2297216446d42f1907a0bc28a4c1cb03f5451e017803315721be431751458bea18a28a1c5e50692037c0bf8944a27f00ec01b863ea27b1e3450b51198692111488c513b8a061ec4838821f0f8d43168628e88a27319c487ac6e50bee44b262ec66518b9431648287e318493a268628d15174a2e645ba8e890e1a1c4c38c8b97172a17f487a5133a23e44a46ff912f8db220ac45f51298db6448622588c2a1eb19ac329851d0fb22e72809c36320253a2687a8d15218a2e945cc8e8916e9447e2249117905a230288ac9ad140e42fc0a08e3e9d13445446e8a8d1cca1f645ce8e89078e100c1f5911716b62e3c12d834f07521f2c08a851d1729445e1e383eb22f1445623e8b8f07d63a266ba895b1a422e4c5ad8b950daa3a24887c8d922132a345489107940e26b45198e3f22ee42fa744c88310fe1d8c74488bea20b0bac4605101904e230287acd151746240c862502b823618f267ac34f075240ac2f480af016a33d46f650e784c6401a862cd151a6a2e8285bc8a7106644c44084d358fc62dd268ac00d1a2a34d26cec7df182934565c68d15184e36741ea8b73078e) (ReplayFast.packedGroup 6 0xa5c5738b21088e0d242d587a714fe29e44d78ce719f2107c210914f11b636040ea884f18a235ac4c0899706ee135480683d9070244645ac80d501be082484381830e462df23d3c70d15ce2a9c590844706923a94460911f0d161b7436f8b7f123a24ec63a8973130a26c44d78d83113e40341ec8b5923262df4396872b18a2453c54589c908421e9c0c149b193962a34210914f1b020754628499181ca31c4651837c8b570a5c5538b21088e0d2446e8a8d151626bc4d68d4713923a9488f841f08421b3436e86df16fe247449d8973130a45a41bb900d07b22d6485f8c2a852f0a5c4838b8889ab084416f82bc852f2dec5738aa71642111c1a4875d043623748a788db1b021c344278b87052e29fc53c89af19ce107c210817703aa250c4c18377201a0f645ac908116fa1c8c26a8b7e86ef1f741bd821105bb0b7c11e429795ce2a9c590844711821a2c4148b7f21ea2e0a10dc44706922a3454589af1a8e272475288c1223e107c210882b1052069c48e893b22c225644c2868f12fa086c11e837b07020f648ba405b920e2e2402d8297132219c45bd8ae7154e2c842238349113e29a46a38d9b1ffe0df439580e516fa19a45ac429791ae1c3423e8b7708fe120423b8ae7154e2c841a4875d052e0f1c1ec8b590b562df43958723123e2dfc4f8837716f6178c7ff8a7f140e26b44be87d705ba4434725902d099e144431f42dd9ffe29e46738a811d9629fc4d7847f0902247c50091851ad6111c1a486dd0dbe2c142ea882d11160b9416e87eb8702444c2124377a1ea273214bc75d052e3534386847d16ee12045738aa716423a9488f8fff0d9a1b7436f872b16fe31d45be89770bfa464c32a81fb16b2042c0728c711b1e052214bc44706922dec3f58b7b15ce2a9c59084470eba3a94460911f105620a414b8b830da243d45bf405b97120ddc02d899187b21e5e33f8b5880b7111c44f8a6914ce351c67c805b11810dde5c4879707b226444d88a7f14f226b467c837693632b9c5908aa713622d6423e8b770902111c1a48ea51182447c7ff86cd0dba1b7c414885716fe31d449d88d912ba26145468a2118572df43989192944326b42f18ce112fa0e04502c213047926465c48b7b132229e467c88d9109621545c2913b139b1f745c1499196f6111c4608819105235bc5c1479788fa2ddc5738aa71642111c1a4879716f626c41be80d501ca2d641f48209210e05bc5be810b12c3178c31e894f9ca6227a3cbc44706921e5c3f5ca7f135e0dec3ee822d1b162e0a3cbc4470692230440c8829170621fc46c8a8d135e41e41bd40599d12241c02c4761888e0d246a389c91d4a230488f868b084220ac0d391608a9708b4490433981ca052a14bd1610e4e413214ac9cb151a152a059c027004a28144c691351545016e43f88d880b3431474480b30fc6016414a899100b50a563f18295169a2c44568844706921c8c3458bed14fe19a432e89af16de0acc5ee405b8fc60a545a68b1115a20ce453c829700b50ce63f18295169a2c44568844706921d747528ce90dbe1b7414b89ab05660ce45b7872d0cd22fb214ac44706920a5453f89af0ce22f741598960852b2d345888ad100b63ffc395866517d9016e3388bdc80b31f8c5a7870d00b601641e383d507922dbc5db82950e462fb42d5907f0256125424986010bfe196452c8519002d0a563f183c9176e0f545b78b4d16221c34223834917f6464c5f6872d0e560a5453c8ce719f2108446d8177109e1d8460f8bdd09ab22cc66c429597f62d345888ad1088e0d2475288c1223e20ac4148c110f2e1b7c48e8c7512e631448a78295151a2a2c4d789c90702444c210405980b61f8c5a68b1115a2111c1a484d50e4e1ca43458a7f14f226bc6738cf9199641a420f914f11b608c402c468b8e521c9c22383491d4a447c34586cf0da2108463a89cf18a22a4c8a744d58fc62d345888ad1088e0d245fd84d514fe29e44d7829706fa2f7406a915c89ab1f8c5a68b1115a2111c1a4875d1d4a2304674882b0dbe0a5c4d5837d056603545b782090672075439681d908422fb44e590871cca437219cc4470692447489290a3229d0a5e223834919ce33e4210914f1b02075488d405b8fc61c3423b847d176e13541e383d516de1fac53f85ab135e2fb439187e307aa2dbc3f58a7919ce2a047658a7f041211f45db88d7169a2c44568870d088e0d245fd919317da1cac19c894f0bc6254402d8297105620b482682952231016e2f18b11169a46145fd8a0708fe120456883490b9e1e0c37586e71e5a0b6c4e6858100b618548618795190d27368c283492222413202dcd6b0692016c2c0861501be42cc0c1821b08490a5e14b888a86732d345888ad10eba0ce44a7c7971ea11fae5a68b1115a2111c75288c1223e20a44a78c1108fa2edc5a68b1115a21c343cb8b050e56464c5f644d58fc62d345888ad1088e0d242048ef109aa26ac4948ce7150a3a94460911f105620743f5894f97f61c9c8bb47eb983e1b0423e8bb708fe2d345888ad315a21c3445987970dbe2c146ff872b132a2fb42fe8a3d0ca61ad435c813109be05dc01f8425041a0af23cbd0f517b913563f1847d176e1c3422383490eba332c1be823101aa1e5c53c87eb0e462fb46e78bdd056613523f5cce706920df406a906908fa2edc23f8481169a)) (q (ReplayFast.packedGroup 6 0x4400789ab135e31a453f83ab117e042c08a86d50d9a00845628a190cce28f2556c84f1971217e42f8f1683b312141d481d911b926f6058818092c7113488b4111890a04441d44797913e394c31f47558f6a20646fc43798bee18b203ec71311ba1a5c23b8177087100165589193156a01f43aa8797154a2b6c0098011001e296452e91a714760f340028379120a2b121bcc47d153e2a64011889f14d2299c4e48cf918d2237c7e588db1b0233d2002c011001e004c8d38a3b079a2b6c23e834f005e00b453089bd158a00141ff83790752042c0b88663113e258c55e49bd801e004c0088a610cea451a3cbc0130022003c52c8a5d15b611f41a783d3155a29843cb8ac5228e1be432e8f0f157a17842fb811514320ea439189bd13423942556c00f0022004c52e91a7002600440078a5914762b6c01980311b9203941e9847d069e2a7c54c802318e229a45338d9b19f231a41bf8f8911b636041d483a7041e07647e7810d18a243cc844479795b61d74019802f0026004400791a7147631c45338cf91f121c4c4b2917c8eab003c008801300fa44ea14ac4030f2d01f655a919315622c3403e8aad052a469456942959562464c03e8aad15b61d5423e834f153e2a6444f8a6914ce360c6a389c919f231a446d8f891b020ea41d38fcf03b202144ce829495731b7445f4295869e11f48c38ab9005e004c008800f00620e4c1ca83f30882289c460841f04ba0a5415e407d8eba2b6c0098011001e34544838a59088e11f41a78a9f1532008c506889f14d2299c6a38d9b139233e4752918711b63e246c09171023e162c03e91608f2f00bc01687969a2b00bc01683c707960f345528ad30d021e5a586d19315b62ad4558847d069e2a7c54c80130022003c56291b7147645ac2238d15143246247528de314fe29e44d78e6519f2339c7e688df1b02108420f8021062631446b58b0d15a610048dc83cb00062a928dcc37d0752068c8b44b0d8eaa2c328c4c0130022003c36a91890bee29828dbd19315b62ad4558847d069e2ae454f8a99005e004c0088023001e00c48d28393072a29641e38441113e29a45338d47139233e463488c32252461c20f8fcd1b020e9c36c8dff061e3c5a256c393095a0e528dac3cd008d46ce2658554a2fb45f450c51ad8bca46b2586c75d1a9a2c328c9c011001e004c47e9192a2471c6c89151b1823218f2586cac50026004400780471d4a29843608b0d0bee3c3a228c91d13a611428d7c4b9072946b60728ce8a34b2ae40178031234946ae4a88a66a353110450651a7957200bc018846b07291d5655c83c7079a1d5455651a587ee0e4a8d1c455086d46861908342a33f1c344794fcb89023f2a2c1c5810b06392a8cec1b1035a38fa8cdc8570e3a23628a4c14b2292053a8ccc33f065d465e2238a0ca32b09d424983c29bf337e444f4ab9802600440078ab9232729648c8c7dd22f146362418fcf11b5462e1678810a313004c008800f0d821b547878a60a2fb1bbc31647a19a8e1e8445f460d8c1a0dfa3d0cd01142e1e8430751799e4e2b228bac70b0d6945be0f781e9087545363c4878b12192ae67938ac9157200cc01680130022003c33585431146147451b80130022003c20087d5144d2c06580837ca26b44d41bf51458fa228da55cc907157139262f180e51c92394255cc00f0026004455c913b92062972791c033005a01a4566c5431e82151a55ccab900ce01a445d88990e1619dc7914ab9806600c455c8acd1b9144de47e8e88959b0d8455a8011001e004c1ac8a3b005a00c447e8adb00b61f446158acc95732ac444c8f0f1572003c00880131206297456286d5157a2a64019803111fa2b6c89b88bf103220a43d98ac8a26f1c6436a85e314fe29e45418a07135a33e45198e3f1ca23cfc716885922dd44964a88a78a23b178c88dce51191e37c2889c869136144462e186bca1eb19748a250dd93da1442862c837106a01c2859c0fd0721428e27085bb0a4d421e285850d18a94206238847300e141e626c8526a0d31c5c7fa502d88720bdc21f502b911e0dea7ffc8b1094210da7f1c57b09dd3cb61278837106a0e3c1c981c100e13bc659f8017002a296a6e7c78b069625f26d6c44d106320c44604d8f8f160d2c50b4d5d87ca0ef2643c03b18ea321a681cc6912a20ea41d3878f021a044462b4ce9888e1b341be8d030c2133861fa8a08998b1d3443888f29947079409a4c878b66076c628431587520c541d54c2b84f20fbc1554b0581ae0d341be4aa98c5218ac0e28d5c954f3fe46624a218096150a4d8c8971fc5260627f86c48f4f005c00c803e8f2f08240ba454b8a96332a3b0c02f006618ba345c5050f5916ae39388d886ef1c8c5f342978bca1a5a10dc0c10201016e74490c500b22c845538ae700b60a5c10d85ab06ee19f45c445ab888e0d245348a671b06351c67c8ea5223e237436e86df18ea26c21bbcc710f2d086e5738aa716421d745bd86750ce62d645c48c71043629a43b088dc852f2b9c590844706920a5c1bb8b890b5623748a788db1b02212c4278b870d1629fc53c89af19ce107c21081d5010a267426a8dad19951a2e5738aa71642111c460868b103220a48a68b7e8b572a9c590844706922a3454589af1a8e272475288c1223e107c21086cd0dba1b7c40c8829123a24ec5548b8286ef) (q (ReplayFast.packedGroup 6 0x22fc273881910523a12738ce711d9d49365468a8b140e351c763860ea497139c6d852499aee2a62923c6cd1b413bde35c889b06b63bda738cb370cca39c270acb1f078e0f641ed8b271646093c70a52458ad61ad2921c049029d490605580a70f061cc46788b36a47f04ac0b5523d872603047974d9787b226440728d96a477179482e523983ea1d9a91bc0ab014a140c2a05235833210f2919ce73164548c641788be9fb31b3c45f43839b36351c2278fd9070548be36a8f07903a3c1a916c6cd117d48ae36a8eb2a453066435e52278bd6409486c52259f2e0a0a911c0cd0196226a910c6c11bd9487e7208d32a1c30d2c870433789062164470431b8906216419b825f0635449e2fc9126a43b139c3d6521984b61f2a90bc17502e6030409e4ec789ce39fe6d888be99e3485c7638e7f24362d0c5a386310156029403285450a8e142426c85072432227c5348a671b3633e44b786390c82224408588dd08ee487458f8ff5165633c41e282790fc22c8a90ec0a7014a0224043808b02da05cc06a80fd22f60dfc11c83ff1645486e05580a70e1a1c643c18b3ea43302a405380a50112021c04583c71bee2c7c0b98175018204f407e89df04fe45ec15683d716453b1e90b8b470156029c05284150a8a151c599850909ce178c90c8a0f134234045388613113e03541e38df71d8d48662f19217168e02ac05380a50c7218fc386871902162cfc3c186c10c1e3404534889f078e05cc6fb8b1ea42f18c43db80ab014a022c909521581fa18a2909c54520f2151a908c83509f6203c2e484e499ef122c1ef806b241e06d40dd8c61086a131445a831d19ee0e3a907c3df0721483614d84c4a41711bc632520990361fda31bc8910c6d481e1e08ac5077d481600e8102a40722d41688814a3f70e4c1c781c123f548061ad838f23ff117422f8070a3fb0d741c9838f0f5e1ec40e0859d23f70c0c03851f9968e1ebc3d88f2d06ba47de1af84f7237916d638c88d90c7216d4288514b86ce0da452f430b8616452a8fac8bf118620ac2258dfea3e70fec1fe804ca3e3268c54851ed8bea47b28f7c6050e8e065435c51ed8cc2189a842c59f038a01c22f8c5f1210947ae0d9819ca3d31ad435b88b703ba06cc0cd51e794261a5414b88dd0b62074c05881a3063224e44a18c5112e6244c879818106aa285a808c69d0d2a074c0d39010a3cb09dc3e351e3888e113424389d71bfd478628b87caa3bf2cac00b80150032297a8eec7e3186e2dda8edc4df0f8947663e387c50a2e09fc02151d788fa317c1d3884b1b3d44462fb91111bc947560668f5c94732c7c00b8019002a28e28e9c5d30da6464a8e8c899077a0f040f58136a147151c8518542a39f031c08251cd83820402873cbe921ce2efa553c393018e3cba2a6c4c90a9900160028aa6a103001484047a7800a1e9a178c00505e1431600290c49e5b00147964aa9800a2aa26a0c0051a810c5e0028316a173001485c5001800a4002047c005011d3dc60028f709233001448c408d800a023201fc005007d2bf60028afc812300140484041800a01027e8c0051fa1010e002804295f3001457c4f35800a3cd263dc00518f53cbe0028f2e9a1f00146874c81800a3202038c00500e131960028c6498ff001463f51cb838a06e421d51c98e4623628e3c679020147162c7856ca38706dc0cd51c185ea0b4a8dfc90314b246f6002804100861f5c3e58a36a377225c1c8420b837e082a77dc3f31df546de41991b6a3730e441ca83fb04a946de8d3890314b1469e3ee8a34a34b085413551938e321d8a8c5c63f0b6618f2793c3e709162932564c23506960dfa513c497122b0f9c1e1402d922a332a009c8b510d6462a008c1e5026d003e3918e46800b3c9c564802d000a004c008800f144d46462f5870f0c71462609983c4944f0fac52c83e70fc2289a4d9c72b10c500b601689b2a2fb29fc8a2c9ad21e126ce0098011001e289c79387df159100c64d98284805b3c9c5648005005a004c008800f00620aac13c914493670cac4d951478bd6451a8bcc85b11b545c62e78540a28f1c8c31e513b90963d3a88bc8911be1436639188dca11317ac387863c9e471b547254f0f8cfa150a726c5e30c7d384e3c787911225372635a8d158b96203a67ac86d0e9223ca586c1fb039f07340e788dc95b70fa40958d62947b04ac3348a3c95a7024c09b4ac586520a1255ec3e90412131255ac6c1117d080e101878295630d4c2f48a16954b045485f4a9f8d9a230a54cc5e50d9a18424a3c0df128d28ee36a8ea49433260c11e49b3864620423b0c2cf094610fa1d2c11907510a5645588d280d3213c46d406791ba36044a440338e1e3942002c0130022003c8c88ad3000a44ea017c5e51be61c8c72640058022003c009919115a6001453088bb120e19dc0338033005e01a431587610bee1c1a011c14b1c260eaa002d17923222b4c0028aa50d060a547914005956200440078013006200148c88ad319da28ec8c98adb156a289c41483470796039411c837f135631a408889af14fe26cc6c68cf9153e2a640118a191b5a2c0445f825f089e1b5436e891d18ea25e462881fb074a360255ac0e507960d1c54f8a99005a008c01884010556096c4148b01089e113450c837f046a2ad445f8a7f140e43643084ab58daa241c5624a198026) (ReplayFast.packedGroup 6 0x11d605480a51bbd05b60b681d71666396459f83b78daa313a0b6c1d71666396459f86d51e0605b45a7808b0112021c8bd81d71666396459f86d5135a0edc59b8df31c7e2c7c06a8b371666396459f80a7014a100c0b5810b21e23c321dbc3b7165e022c044808722f601840eb8b331cb22cfc36a847501ca37c454c85e11b562cea23ac16d169e075c58f866f0806496a1dbc16d169e022c044808722f601840eb8b331cb22cfc36a80a7014a111c1a488c514fe281c4d7837d01aa039458f83b70bc2178c2f28b37167619bc44d8175115e10140068b56876f332c1168e59167e1b5456f90ab168505b60eb8b331cb22cfc36a8df880c3075c5998e59167e1b540448087011605b45a78e5f22f60184597836116560f346fc406181160224043816d169e397c8bd8b27163e075c45d806300c2102423a919701160224043917b0152029c0528061078e0f345958365098a041c1db816a9cbf075c5998e59167e1b5456f8b43015202941ac8b2b117e29fc6c1889f078e0f449194b2783ae2ccc72c8b3f0daa397c593835916560f4c6fc4e5f83ae2ccc72c8b3f0daa0f646fc42b3888e2c020b6c34503ae2ccc72c8b3f0daa0224043808b056603141b480cb06be0d94597917b1656111c4628a7f135e05b458f8e2381ca0f2c1be416d814e0294341816c8567396459f81d716661b54159835b165e22fc53c8cf906b22cac711808906ba0a0c47e8b5718be212c42a87c7168d0ace7118e59167e075c59986d515be2d0c0448087011645ec72f8ea1163e03943d884e7212a388c72f8adf16862c8c7508b1f03ae2ccc0458089010e45ec3d883450566111c597836709ee277a750c1d71176018408380a9014e0294031840302d6380c1db836108ea1312701c061020e029c05280871c05388e0eb8b331cb22cfc36a80610152029c0528089010e022c55a917b020e100415782ad045a22fc53f89af1d9a2c7c7508e229d9b0d140728e6907020f2c2238b2b06c22cba750c3b902d5388e0308ab5020e029c0528087080a380e92d928d02d5075e56f8b4303ae3c2c5a74df788020ab255acadf168602a40528e0283af396459f8089010e01840458ecd22f6075c58f8c71156a29a45338d4719f226fc59d8e2302023f2406288c1252a110459788b71bee10e43868477092223745ab4e239cb2075c56f8b43011602240438ecd22f62c7c55a8b3f18e229a46a389bf167617dc6bd48638e3a218a0ebd28f07fe2b7c5a181d7251e388c12189df01e2029c0528ea09c474a3c1ff8e23251d3b8607e83f907253b3656f8b43082a075c70b8adf16864a3c1278ecd0c460e4c1ca83c723513b3656f8b43186e4a3a0ebc1d7168e3be456f8b4309fa4a3c61b8adf168613f42fc8ecd0c5a189c00e8061238d3b3656f8b4309fa075c94787b11dc219e458f8ecd156b2ad494bd29714fd4a66062889aa52f360c6384e03849e380a94ac44711814a4e127926d87e60e3a91bc67b080a228a6fbc8b724d9075e9478adf1686396459f809b0112021c54e808b1e16105428192370a3a2d3c33c87b1186e142428b8b37163e08b4121917b1bee277c63885fb14d2299c6a38d9b070633e44b78ccb165e0da49488b570e3222fc71688df141a19047fa86d90632075c8f152919162226a947cb23251e1f8c5a7528f95be3c2c5a14ee586c23b5a31bc6371ca109b612d826c95bf2b7c5ab88fd1dc94a36337813ca517088412a446188c2234a944c6790c514a1e168881099d717f4675528584e20ef2941c01b020d467e8cf8766a503006c10f8f2ea2470d1c1d55015942e283a737c0a9014e0f9c24584c4906311244184adf95be3b92713c01d02012b7e56f8b331aea10047134adf9cb22cfc56f809b0fa22d1c4818b5310521b5445f8a7f14f22a0c5038cf9146639bc59b871911be38b471f87672192448c18c9115202949fe4818b52a4fb3a3446d527b9c3a2cca76dc7190bc61b5476d52799f6a22fa6aec3591ab949de4558eeca4eb17f47765241843e0952767c6050c06277a75fc2af055a087c12b4e7d8e32324c72e8ff49cb33b3c72c8b330ce23afc05380ab0f0623fc045808716ae49043ad85f5225a39f2939c70d24e3343446c526f868e0df2936c1991bc949ae36886cf18e92c2627e8b08a4c7006c0cd4ebf9cb22ccc3728ebe9cb3498c72c80ab014e0224043808b0bc6179459b83b1167619a43988782a4d32374933c1d70c7949964b18c76a4c7396433f88ff16ae39644828b530156029c0528089010e022c4838b4f19e20ec43c192410e1a2cec366925f0c2203540ba83ff24c31f8c591525f9406281c67c8a7f1a7e236292ec6df1185496e05380a500c205d40b980c1020d496645a8e94a0530efc81483c2a4af1a5445f85491032203a92ac10b1ab1396672c8ecea4a7180c44d4e59963e39641e98e719d3a2caa72cc90516a6396436f8e710bc62c7c44f8a6714e233e44b78d8d1d3a2cac08a918b0eba2b7c04d88ff16ae493c9288943127224c44bc81fb029a1f8c024525190b23322927c1130e5a18f290dc3e71e953a7605480a50fae1f8c74e510b8b6e442a6b6c96f19f235b276ac605033222dc35c4e8584920e5272cced51d0a39c42f18b1f0156029474f8b4f0d4a19f490d85470a8a139c2848e589d0b39c42f1890516a629a46808d470c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25bc53f8ea51bba2cba031c061078e01944ad8b4e80c3022c0448087015645ec56f8b4300ca2d3c7858b331cb22cfc03183eb08062cac58f834701ca026c5a980610daa20643d787ad045a139c84a8e688137019471c4063813601945a780a524fe022c0448087015645ec595834715be2d0c6908b371e162ccc0318061247e206450587af125208b41298e690036380c58f40a580ca2d3c6908b230116022404380ab22f623f44818b5700b2256c5a98b2f1e1a0d846b18b4b1c9e3b5a04dcadf168601945a78f0b1666396459f84011a422cdc2f1809b16ae029423a8903168e2d4c054c855014f1b5465940a595be2d0c0328b4f1e162ccc2008d21166e178c05480a5055e08b40458089010e02ac8bd8e59167e2cac1a3890312b62d4c58f86d51a09026e495806595be2d0c72c8b3f00c6019404d8b33082a0ec433c86a5166e2c7c4638b4b108e3a7c5338cf91c6237f204dc08b0112021c055917b01360f34738409b9cb22cfc56f8b430fc62c8c6788b530116022404380ab22f602a4052809b153a2ad436086c30da61b5c59d88a91d3a227c5348a671a02366c67c80a7045a0abc3d787b107fe231c2738a7b163e365c07282e90c2624ec2f088f913aa1ad45ab84530e1a3e72053c08b0112021c055917b16560d1c56f8b430c12029c1bf837b1cd203542208b1f01720ffc92d88f916963e645ab884f1bde236a55ace7115be2d0c0458089010e02ac8bd80a9014a227c5348a671a0231a455a822d055e1ec41ff84e71de62c7a55acd9b0116022404380ab22f60d1c05480a7156a0dfc1bd8b1f01aa11041ff8f991d521312678ce59167e022c0448087015645ec05480a7014a018436a881919e229a45338d011a8e366c6348d1d1a562cac1a38dfb163e0ffc15782ad045a096c1bf80d51f5a3e626fdc08b0112021c055917b15be2d0c0728e691a87185c11684e70f6934ae0458089010e02ac8bd8ea5165e3a6c7374d1d9cb22cfc36a808b0112021c055917b19e229a46a38ea5165e3a6c6fd4cf18116022404380ab22f602a4052889f078e0f341568b2b04f23a3a55acd9b1a02022c0448087015645ec88b8e688d4b2b7c6b78b428c8b21f440840ab815619145a78adf1dd62d0a055c645169e02ac3528b2307a22cac1ac83c715be2d0c0318065071e1ebc23588c7108d1a9605583c715be2d0c05480a51ce5191605583c715be2d0c3528d21166e240c5a98061247e206450187af12de09247678adf16863c2c59980ab078e348459b85e31cb22cfc4ad8b1f1ca22cac48188fd16a642fc5ab86d50216493490f40ab95be2d0c72c8b3f0c8a3c2c48183f716662d4c6908b37247e178c5018cf912de33c431c80ab0a121f1442588fd1c5d02ae56f8b430c8a0fdc6908b3712062d4c91f8a0312de3c2c5998cf1217e042c03088190f5e09243d685e3156a02ac0528089011641e414285450d062c7c7288e3299e32b7c5a1864512062d4c03088190f5e09241fb8d21166e1a947674b27869e0eaa4efc3df092e0ef2322cb4f15be2d0c72c8645166e34745ab8cf11a86140c27b8b33164e1a1470b85e313be0fd444f82491a56454a68ecb4f0c8a2cdc47c8b531a3a48fa593cb4f16662cdc72c8b3f014e0294678889f0d0a299c1fa80ef12de2c9c0b5464595be2d0c930864509ee385c44d92610c8a139c1d88b331cb22cfc0448087011617842fe8b3b0d864a3668e860e8c8b02ac0528644876318c41d88adf15da2d0a93dc47d200d498693d8e9d24c149ee0318065118e2324423526195be2d0c0448d5f0f5e2c8c12487db0506333c5a34d4395be350c5a14eeb849e4982322c5470a82191428a8eeaa47f018440c8adf16861eb491f85031665454e56f8b430f62454c1c9523f95be2d0c72c8b3f00c21b5440c921d1c9548ce00d82491e5d3b3e72c8b3f0e323b3c5ab51078daa178c92650ab86ce226a786c81d00c13c0e2fa889a9df334047254ef7843e1f2a767ce59167e0224043808b0e1a1c3c59d88af1d9e3bda463cadf1686206441988c69d9b0d8425083bc9d931c643208ea199ca237a72fc35902560f8c1e04e218036040270ac3591e5e48f400d9206918f01845a941d78cda151a0b6c21f0f6101860eb8b331cb22cfc36a816d00c22cdc4638b4f1e062b7c5a18a071c96139c6a1c7e3186e2c8a659d24d1c59231e0308b3702da0fdc0eb8b331cb22cfc36a895b163e23f45ab88bf0e32231653f9107150501860308b4f1a8605b2030c16d00c2075c5998e59167e1b5456f8b43015602944628a7f140e360c44f88c701aa185c27385470f6219b41c68e14918f0f1c56f8b43014e02941c9824f16460f6c1e88b1f247e2caa462ce59167e075c93d416d82da075c5998e59167e1b5445f88c5078e022c044808722f6075c59988c716560f2c58f868324b5231e53f89ad078e022c044808722f6396459f839911fa2d5c4638b231d120f545978cb31bbb358c593c10b21e1231e47e8b57073229e467c8a7f135e281c72c8b3f0daa02a40538ddd1c422d1c116885511b638b423b8cb3098a03946f8844111220e02462c3c701160224043917b03ae2ccc72c8b3f0daa02ac05380a5169e0f6458f925b118a29fc50389ad0cda2cdc2f18e3f1c960354273816b1d921502462ce59167e075c59986d51d4a231c59784411bf5) (ReplayFast.packedGroup 6 0x196c300808ca64315ac8a94ea99d5210da98fc35907c23d2a98ec5230a4a0054021531b84fe005c43887cca63311041c853178032005400b8020a5d30d641f092e8a62b0a0418b865aa6271f8c5c24f67915e3d9a988c1c302054c3e3d384a702622d5c13d88f3007e22547b4530d915a21b4479530b86b20f84695530980e2141431353079e5e040c982c06b04a94c0e53488232603351c4df52ff8f8e0a0405252fd85f60d0a97dc675233218a297cc24907254bde14084a707794bd643888730f4d400e80185ff0cb54bce5c68ba5186e3052978c4a1116223ca843c737210d369e6d38768a5df0d7c1ae8a4e863f0c7c1a1485f90c2217a976c3e91ac54bae07c8390a5d309e41e04db58cfe0d6472f812b20d6379c6da8088a5cf1b3434d52e588d2119c03852e38bca1b0c6f651ed9e3e47b40e0859d00e14b8607d8070a5bb4b7435c52df8bee379496ec6b50322158c0384ca19cca25f43c78ca0a5b7225440b92d995421a92663c8b508c6331a96bc67725ab0fbc45152d3a3a209c402052d19156226a967c279144e049c61f8cbd1b254b362538281205e225c1de4423884e108c1aa83570896112463652cb84861ec2964c241071d49ae4818beea2ef09243d94411951a2a2c7c8897d08221fe22d5ca6914ce351c67c914f24d645dc42b85aaa2ef120488f91771e2e47d2935ca6719f2453c5348d47223e23746c087291e2e314493591f4a58f17d42fd85f900421f743f18be71b162df2962c2cd002d3fbe3eb8be88c3b187423884731fdd187644c8895072a4b1430e82f111a54b1644c80ff07294b0e22c845700e14b06232846300e13d4e44a8f52a57f153c63b4fef80e20bc47f74d8b8486362a95ec48b07794aee2189116a57303c494452b7a56e2e0c3ed8c0ca56f1f4c3f08b84a56b304c3f08b8aa417301c3618bfa80c30184905508580c242128f9c06123e547ee03091faa403018490051fd80c247f2840c06121010bc603082f0a18b01848624f2d80c23cb2554c06115510c5e0308316a0030184800401780c2005a00ac061002900660308018a00701848014f3580c23cd276ec0611db931ee0308c7a9a1f01846874c8180c2320265ec06119790136030804c99170184645407180c201c2632c06118c931fe0308c7ea5670bb422851ab8bc646ac44f4c578bce17a462b52b18a361f22957cbfd21b230a2731c3ed1cc54ab603086f10dda01c2955c5f50cc618aa0bcc93702f2250a954c2ff04ad4a9e0368102a54b10fc951c1b7033934ee03080191a754a86459880e9e3b01843a4874b1e394a7e0308f35108d4a762ce859f0c594a6e030824f1abe1ec42ce91faa51f180409a51ff80c247fa002c061000a42ca93fc30306020e5a930c8a71f49496e03085410a7a1a0c026523f80c23194408521f8ca6196c336813499e301841e087cb19e21f1a908c5c5241317f435f8ceb0d6a478e0dc8e02a3af2ecc3eb8bb6a383030409a4fdf83de3f7a8d6c7cb0f8a0cac1414507803a006c283806f04ad466603086f70df601c28cac6ed0d79454e40a880f064e0b4a50ec061002e005400c8a1ca22f0c9416950e580c2140c89687ad0f62354c2cf830100e142e62e084df0ad9425600f856705a9421e030856300e21bac0c586b8a10704c41e2507984863fb2818c01d026d40be43988f29c070794701501f832210f280ec47711bd3ffe1e98b8e937b1a6c34a81d513793f96097808c9fc707ac0694fbb878e401a7d6c40519e53c365458c5e9e1711f41a783ae9de704840464eeb9d2222fa767c2751ba53aee88a87669d530ac43fc4e9f84e60aaa74ec47d11c7285c54588e299073a446414e9b920e2e62747c21f23320962739c34f1c9139c65c8834f171d39be2c8856e9cb31c3c3b14e4f8bc6392689288be9c732f143e88bc69c671afc35a81b9033538be035870a9c2f20a45e24e038192066a3d3c061002a1e9a6fecfbb17aa1b345f94dfb824a041c0ba4df58a5a14c42d04def9b7e1afc35a81b91bbb165c3854dbf8b7216342ef4da394d61afc35a8d978372166c3854d4182521952695c2750779347603080170032005452e4cf58a8615142ca850699e307ac6454ce989ce150a651c04b055d2d5e195808696a704cc32a408780c2021a5a7cfbb117d2d2e1a791d6968f22348174059851a0162599c5e5166526461ec899080b7235402d400d86da0032591c34716452c6e1e58df490ef0d9458d487580c206d4038470590ea025c43b47018e0201b43824b43a082407259fc44f23c5016646a8058966f00ec8434b33869233a202dc36d00b5003646a800c965f15649084b2b869246b2591c3cb1c912c7e04f8eba95bf2b2c8414ab58f0e482254ec5f51a8128de268901e9417135c81849198b963f92350c6a1123127564598cf48ec322d43b04969916625a24b5c8670f9d24ae1f391949253132c7f148c786c23ffa3f7c2e30fdd1a9619190e488eb08848e044158192328a1d8c5430b76151a055c061002e005400c8a36814b36fc04d40118192004204dc061002a006400b8af881172e2413c8c18811301846d14087802e42e2032cbdf185243c45f7406392d6282a030c065169e49fc0328b4f0116022404380ab22f601840318b1f07962cac47e8b5715be2d0c1e38d21166e3c2c5998e59167e1b5491f8a03140e)) (q (ReplayFast.packedGroup 6 0x356c5b354a9884a108418882bca94f2efca4e8ea4a94b20748cb54a3869e3c42a4dd49b1779528644c8fed27b5527e8208b3ca93b2f9436a8bd0a937111c5c95499869e2edaa4bc09b1fd62be29fdd3fb174d5256060803ea9271b54601549187e60e4aa47c80f064e2052a46c3cd07b22d72a45cbc518be2ec2a44c855290f2f1c7c48bb2a90b08fc1525389802a02ac00b9388a90709bc1155481a8c6023aa3fcbef17be2e8c6ad8b70a8fb08fc115547b812621f2a3cc195011951de1a08229047e089c18284b905494d761b2935ca8eb20a494a547390e651c613b87cea8df23cca3386b4a8db092c1c7546b8fa22ec2a34d2951731519e2e28a7aa8cb111c2125463a58a3d3a860c18b032a430403854618d6a516435e50c1a1820232790d3c9072939c67908e70a8bf22641e283bd07c64752a2ec3bf077a00fc13d87a6a8b711f45d4545983d24f22a2bcbcd08fa2ee2a2ac6b70f0607749f75453802a066aa28c855109e305aa27c70d0d7d51361fb8390a8972ec41e68b9aa8930b2440a541d83de5072a23c89b06d20d9c7e8544597de2e8c5dc8b1b16e150661ad9418a887205421886bea88307ac3d3543f903a2ed2a1ecaa317e150ee34f92a10b9621f2a1ccbcb1d4a2e82a1bc89b1e8e0d7c04654358dd601c29ffd42f27fe22faa19cbdf0bc62fbaa18c35d06be3f42a17cea5285b3acc5cf542b90961f3aa0fc095283d4fce1f093f2a8530d7457c5427977e04545af537ba5ca4dea9dcc359277150965de8be100b62e4aa11c3e327e512b61af84aca7db0d649f65421a5ca0e42a0fc0970955507604a81e714f61afaa0dc34f235550668ff8394936f22cc30289b70029505e5d883d316d1505645b8c9527ea1ad2914c8b70c0a48a293ac8b724e94d4e5e58c1f184a4d4c5d05413895e0c12a08c8c30daa3ef45ed535f86924d7aa07c65b0ca619bc20a5405979e50146144d4b87d60d646a5540d90f6026a87bd0f71749502e5e58c1f17420d2440e935ea8132f2ca03cc2700b62e82a02cc2326a62e92873cbab21ce2df2a01d2e5072950065e68c2900b62e8a551cbbf00b62e52000c00115454ffe40e8bc8a7fb207461153fba76a2efc7288b5ea7f31e348129178a7ef3a245e74ccd999a2aca9faca7b09b602429f9c35907254fbe2fb93ef0d6d4fc65dd83cd17494fbe9e48628a7db0f7c57053d7812a4f5a9f5cbc527d31f745e553e786b237029f2c7490d6a4f8e301860501214f863ee8c26a793030c9e453df939e224a9d1cbdd184a2fb42f193a2a7bb032420a93c902e94f6e3018605011d4f6679c88c0848b091418253d783de079c6f286b7116629ea9e8cf3927a2304a9eac2cb04554f4e25184a5002d4f4640d8c20a79f237446d885527511ade35b88950d754f3625484a7002d38e67448e38a7970d8c9dc80ff048a01c29e4c1b503354f1e7448bcc9aff0d246bf53c58f9e089c44d53c382e205cc0dd8106a7832eac8da8b94a77f2f6c3c68bd894fb29f45c553bd91524eee68788d2a7734b949dbc3df071d4ed65df85e317794e569ca8bd6a7670fd48595141a282307a9d8cc0f10b630329d7c3fb25914eb61fd838ea75730a45f7871918114e5e9cb8be6a753300c38c8be8a74f30543e88c1c9cb7396c607878d18194e965f88c0b1e462f829d1cc1f17ba48bc60353a197da1c64603539f86820c129cec45b11a54e6e61293998fba304a9cbc71918014e5636a8c00a7270e3c1ca83f902054e465f687dd17cd4e3e5f28bd1245e2faa9c6cba127171f745cd446588ca01c2853d2c72259340e68189510906429a9c4c7d114694e1e2cf92a0a70b47fc80f538383d6079421f538183ca032409e537f98361b345fb52459166180c9224c958c0a32529bec47908f631429bdc24f07e60e5a9bcc73d0e724cc600b93308c6f283c4dc8636a6ef17dc8888a7b0d79457e31680d522bd4dd6725860f0bca2f8a9b9c4f30a82163427252eb80e24b94975537184823a7a9b7c59b25c94db633890e4a6d70d5c4a851dda3ba2e3a9b1c86726c54da644d835d06be010a097c601025e196a9b3c8671a114d961258396891302144ee8488a6c722b4479536181fa4aaa822c17b208929ae5358540a67b1d3c99e533f9d6a10743a7874d0f4d4cf63a68086a65b1f8c5c05003a0064c6e3a7874d11de23ac04d874f0e9a4c6c140932d06c64d043e7532d85020f1499e86511fd54c6e1b280150502420a801d00300364cb498d84a709524c7298dd32d06ca23cc3e19082a0074c6c479902f267e3a1c9a0865b2006226402083c4a637129c25488ed26364c7404d8091268e0eec3e7535f888e4a548b68420a6bb0d8c046535b92da06029acc1771af94d5e3618df0a6ab04ac1f483c2a6a7111c7de5351894e12a400c41018c56354c080534f84ea0f0a9a5c77126954d3628b8c3ea6971dbc3135349914a226a9a3c0190a3e400a958c87125614d162549343824e0f0a9a0c52300854cfe09992f4a67b46241e2908325ea4ce401f51898952462299dcb570f954ca6292849509264ca299cc5230f9d4cde2458438a66b09e41f3933399e2486a998c0150032293a997c5cb03de0cb400b532d8262180432d532b892a02241ac83df09261e9c1e05329802e4c72993c86b10d21e9a992c983126d4c8e3a781330952024c74387c32006) (ReplayFast.packedGroup 6 0x538c77753878ac64e1ab00c3e726ba0ef2affc49909363472afec341098957ee70b88beabf301b42cf86baabef2f7c5f78df3174557d645784a5011a5676302959cabe7164435f5535977a54d48038ba8a1cf439c5be83d1175557c68bd8447143957be6f2837903ce4f22af1d5e31bc957b6132890cabd7005c00c8a34abd30d1c8af55e7a9fa308271bd453003238daaf2c4a32002023aaf1d3c906f154562b59514a27701ac89d4ac18c062b0295dc125007d23be45788ef25761afaaf0cb43217d575e16495d718de293aaefd46106f157762f190528ee71dcc29f55db9b7e177c2df880eabb32e441ec8b5eabaf0b2491a55d5864608941455053a06e414aae9c6790c4d57462fb9288ab9f319446953858bfa4b4a7adc46b071e0e5c1ae88a908d6234c41c8c6510763d6c07994610ad646fa7adc1911eb64e12ae6c5df0a7d50c67288bbaa76719b49b093b309ea50c29d9d361242a4dbc9d946e380be288c37152d38c06181496942a581320a92703c3cd1c0d572e168822a9ed33da4a1852158cf248529b5cdff21164dac48655c986ce10f2ae3c325087139161a489508d771ad472286baab8b035471f55c38bc62ea2778c0191de1570600d8102ab7f0fcc12582a4ab7b0f9ca5ed28510ee52f2addcbc306922e62adcc0a3013e1db2942c363250956de9619594ab6b17dc313445d88ba092c1ad838eab672e7c2238bc8ab6302442b755af917e4a54a6353219166007c99055ad8bc21ae2ad5c23f058e0c12ad4c56324054b7e45992de9fc7298436a8a5a992b0da464a8fe300294e161ad938500e1569e1258304ab4b065c816955cab4322ccad055a38bfa22cc0cc8369192a355421f8747059e0052800c367200156869018f732b3f158c961559d86d23252acdc49f093a34ea96fd2ad25bd09161638244ab330d6c8ff959488cb56546638464ab2f4204469559591665652890c6df2241565621c84370322563aac9c3df06b2146428a932b10ee5172ac8d2e506b2122c67b84372b1f0b24038558d9166320496e558b8b1222fa92ec44f24b948c636c9230aa8717dc3389542a5170bd494555898dbe467446155878b5e46ca319c5b30c66134c287554b86f219e47e4441195161044aa555858a2a010aac1d32b077d56062b193bcaaff03dc1bc557daafa094464080b8aafb0bfc41982492102158c8a9557b87a62d6aabcc77b151d55de36f86dd1bfd55d635f81b9218930ee33c8c3aaae7048c01f557181f20e5a61dc5f7187555be5e387db16f155b66cd8d47252a3e0466548d18d822342ab5cb93079a2ea2ab4c5fd1d25553e3028ec2a27717dc07f954e9397272c546841f11b60ac489d5567888e0d2420f556587ae0f6c5ad5563888e378aab0d2c3266d557ea2888da85f3115c17c8436a66f0d8499b555da55a3792aadc42f0aca1afaaacc49f093a005aaabc197002d48d61b49234aaab11841288c80a543180c2b584e525421724a7a5553a4060b4411585691e9e0cac43e55519a26236aaa7d2ad0c59553630186b90d6a06442af8070992b066464a902d08721afc9569435038a16443854c5b98b60242aa5cd471f794bae1fa92ea9a77005469d55498c0618140465547913210faaa2d1cb0e15452e1b0914aa86b1b9ca1a55438dca189a880c44d2201550622688c2aa7f159400c4e2f80de38baa9ed275026954ee1fb8ae0aa734e5c60a55378c0600640cb86bea9bf47fc1ad94deaa6b2dec1318ba8aa67092c1c95519a8320d6c17a9518a8fb09bca3e5531808600fc32c552fa58610ea6d7cdaf1c9554b619383230f9d53be1f894eea387066c9e491c300d646e2a95c5cb10f554a639987370031549e1ad889aaa4b2ebc36a8ba8a9fb53f4602552391665452a90c8b3291d547e5ee85e317d954762238ba084732e4c11c8b7aaa3704548915519a3fe10daa8bca2f0ecd545630180db1b92523c00c4f7386ce3dca215c42b102954061b39500aa27178c82b4a5f807e01041e383cd0786297aa88c197087d543e2e385cb0f9d4f561b393d504fa005aa86c3672a09542e1a387df16ed5426a288e90aa0f1f645c64eaf903a3abc7de5505811e0244046940c9a8b35144a1538fa71e2fbaa81c2c500e15406168843ea9ff0d6c22a93b2a9fb1b545ed54fb8d5e10faa7ccbd9182e524c78353d5a7aa005aa7bc8b724060244a7ad2a129e7523c43e54f1a1e22fa2a77d4c5026d3e0e04b8f829cfb0d3c73e54ed82a21312a6ec89729b94e260478091011a4e22a75c7d1178953a614083bca9cf17dca30937714f6539604a93c89cfb0f3c73e4e979166523c6e48e96a9c7524c5ec54e1a93a2fbaa49d4931835537e1ca838f07fa040aa6ec8990d7a036c77a54db86be2962a6cc1270f4d535e2fe87310d69535608a9182a9a70ef40aa83c4a9a330845f58c051e462f6aa67cf9d1c8e2f22a66d1971749532e5e4805b173d0326064803ea9934ea4a434d278bfa349aa63cbcd17861b545de54c583da53129d0d3a1184d53160f286b6a1c7438c5f054c3a91223626e4c8b31b91530607d86289b9315a46e454bf85860cf418254bd807e010448a4d15916615a468a54bb97861c645df54b986b20f841c754b7869e1092a5ac8b30ad21ccc35a54b3884a52c620f81d3030552be5f48e5116d552b65f58e5116d952ae5ea8be51732))) (q (q (ReplayFast.packedGroup 6 0x516c6978719069e2a345458e65135a351c899895b25a54bbe3ec8b7aa5a72bdc55b8b611fea0454728850b075e17bcaf6510f846a01541fb88fd183a2f3c60590e317c22eec887895b16e5443e1a78b5516322b6408a910f13723f8c5c682632c75443e36a8d011a8e285c71f91330f1e1e4406c890c9fc7093c94d87b109ee4bba4dbc59b0f59015611a8799136e0fac47e890700aa2f3460d8ad5162a2f7c6048bef17464f1c61493ab2cb60d242f1905711b2308481f905b11661b0406792d3113649141b18a5c80ab26dc47e890700aa2fa4a708bbf166a2bec5f28b95294e2fc41a4844710aa29fc53c8a83140e26bc5218cf914664f3c7e588d9229e43248c2894313de416c57d8abb17a22d8c0728df10702223431990eb041e1f0202ac9b720b601521dac3490bc63a949268a7f279e38b44d98a0712fa2b0c5818b3d230a44343c78791121d015647e890700aa2e4c5cc8ba516b643e436a8719221d015647e8907076a2f1c5de8bc3298e4ed45e78b5f0e3237c442a8054876b08d44db88fd120e0fac744834925a63f8c7d693c31166585444d80cf06c62bf41da803d2c8b12d415653c3a786590ea7195ad16d54f0e2f1844706924f0cad694fd0f1a44947de55ad9d4a35de6bb8df2a7872d9cb438b6c9f5b30747d6968c9fc7111c5ec8bd517c21c6442a88d91516351ca088ea51166585444d80cf06c63f8a4dbc907136d26ee5ec8be117262ea4a2d8b6110aa26ec58d49b79ce208d43cc95ad179a306c56a8b1516a22f7c6048bef17462ee42f188fd18524eacb2d93c72bba34bc82b945708021e44546903f184239944d686c11636019431c8b710216046408b8b370d06012c7358307278608044db55ad846a23f4ad68bbd17862efca448bceab5b23f4ad68be929c22eac5ca8bf110aa558aad6c23511fa56b45ec8c0329123072ad6c2350f3223f4b2188b30d0e3eb4ad685e329122b0c59e8baf1732580e42a847d11b62a2c4e48d47151a111c6f186df0dba5a12a44c5e30daa1c6492694891c5956b63438ab716622f545c98ba928b6111c69788552cde2a3454586c10db6351c4e4929522663d244b6899502ee56b4b014fad9d12302c5f08ba50daa3a9453f8a07274a37cc71f84e716e603543d690c5040a1a0c7d656439ce2590cb448bc6ac87590cb228be8ac87590c5658b0b17b2538cb458c02ac875a4c5ea8be117262f6cb218e2d088e5a5663c8fbcad27178cb4694512d222a2c6a3913d2bce50bab48ce2d2d1f317c5d7568d98164ff4611878d1c9d5a2e5ce8c1d17661c6481f8d2ead132f0c5df93b5179e2f24b43c71920ad5916a708bab172a2fc4b229562ad0b258c94a8dff12da2654b015683a91e5a0623a8814acff0ff44ad567da71e3c8ca55567b9c8a29e2b3bc1bf03e15986202895a846b241c11a56039cca0d3c7a4897d083e45a43f782671e1543b628485cf0a7908d647e90ed046a532660087d1180543b61fb84011c7108d6b3b8c1b17b23034a7188292c0629fc50389ad14f233e45418a3329922e745e383492046111c4d78c1d168a2c2c5658fcb229e000c5b580e521920e04628823b046a43b2811cc1d15962fa49d485e31c9e18e48649022a993348460e9661299157766148bef27565772b3bcd212cee59e63e88c12acef592c8e8895b2ceb1f44b39c6d52cb22f9c5b49397221d47463e88bd69e5f0d64302860323a2591c7975671818606d40814c9d868a224464e8390acdf2f7c5de8be11bc62ea2b36c01d0c0a58ac35f566b9d122f1ab34d1650c1d599e180927f071e0314081566584823cbab31cc1b17b2580c53f8a79135a33e4b30cc03183a2fa49e790f124ab11dc92a565f87920f545ae565da3c60f0ab2dc8551851596642a8c14a8f70254a3d55f7abee2dc2b2bc59f109159560468091011e38daa99d57f06be03dca9992acab9b010c04895ccaca7522c60a5651a8a22134611564f98f23872919c35d24655936a4a8ae0ac3b22cc036806f0ac61b9cb0e86baabd70054af5564b8fa23052b24c8fd179d4e266078c01272a2f9c7d7cfaf1c61385670a87d1158e2f5c6009395272e2f9c5d888550bc63e247758de3151a2a44416844b135a28cc72895e09c2b0fdc4598e930c0a180c9c496491c2a087c8e85649827e1f445638bd718024e549cb8be710aa38b45468a8b152226b46a38a3321e2447c8948b42ac8f087c020545ba8b62ef2b22cbf110b62faab21cbdb10b62f82b20c09500da1b9c2ad86baac7f0f245d051e38d6a478c35f563d822a58ee1e783aaac73093418256379cca324ab1ac499093634eab19c8ff180d393e36a8e4ea17b42f45f65631907e58be12387b2ac5b320446582510f6558ae2e2856ea7e7093c9f956298fba2f12b13c095003a15940cd86beab6b06dc038554baa9656d2b12cba9171e37c45ae562397361e145ce56218b9217142728090ac3f02540498878ac37431440186eb2c3531b64158c6c8f0322bc4368780ac3b50d484386b4ac37062c35b5211915e172490856198f1e13c2b0bc80d045558569228e2f2ae9584e17a8c6eac23529c5ca55758ad64914aba93209f371e347cd560f8de24ab486290af05ea3d3ab06c5691541582e24b88f2ac1307840f58172946b005400b88291469581e1f98241072d50861f99420ac0b119ca365603981a) (ReplayFast.packedGroup 6 0x2c2c6018bd915962fa45e385e3069223f460e903712fa267c5168a8b14fe341cb5b89032926410460d526b85c61c341b688fd28622fc442a88d91516351cb08926aa86323f4b5c9431120632ce5e18bcf10aa178c5e694c7196653aaa18d6b911fa1c3448185e32d7a50c4b598c0aad7b596caee56b991fa1c341b68bbd17aa2f8442a88d91516351c481961d284a26ee3ac89cf137558765ef8447252a504440c8d1493772f84386885511b22a2c6a381ef03da240c5ea8bbd06da2f7ca1284471376230c94a83ef28220efc360881923024d72a18c5e32d5943066f98b729e2331e47c44ca5a8622dca4e2c015003227124e7c683009616f43ac81ed03c639aa4e2c01714c1224e2cc85de8fd717b42858f1085c7015460c96b905c62f2c343878518221e344828c25088e307c3c8878f06922fb45ee85e316222d34568836d11fe309ca04885500b2580c5db87eb027e224c40c929514fe29e44d78cf91366453c46d8481230a250c48789c501be0f741be4893888e224c34385e3169a2b44b018bb7248a08241f3867f00961e0c6798dc30bb6049ca4a87a728c60d8c83c48938bc61b043759435118643141268a7f0f6a281c65247eb86da50241f388b317962fb45b793852b5a58743609245296a1ae4008892b10fa34ec860818b21890b8eb5c890500aa5ae45e5834917da2f742f18c19184a111c4a8889312fa29e44d589cf0fd623fc61388c110320b8a4e5c341049a328a3f5c36d26a50b8e5468bcb088e0d245888b4d15a20db434388c1287249744d989cb0dba41348c2848105d60b8c6b587ea8f73140403845b78f72222a2d4c5b70b52222ab5cc05517ba2f2c60c8bed06da5ae43c2878d1822307cb5d88f910665aa474487ad0a02093464093bcad77301c5888ad1184a1b5422387910f1e1e142f188c314fe2a0c5038a331e465adc88689e3921a25d44f196ab0b0213c2b5cc0552d6b2f74b5a8bcaad6f039c36b8610ad6b301c5f685e318325ab461288f9184e4e84b59c85520a5479e2f291e6926b218449a4411903a104271cc8d51c7147d688f91f4992b22dc64a530f82664c3a747ce8f04ad3cbe2fe8f2eaa1b0da4a86554d916e5532a91c8b72b394b9e43990aca413179497351ed915e48224a3c34d128d46062b59522a10742148f64cf786ca420a22fc45f19ed41068209180a3cf009c8f34c95833232525a3c03b168d573601e95cca9eb22cca7a539d91564e72747c0991d1d3c264588f08a3f3093c8fc49c78a1a271aaa5c6ef2a954f760f293dca8ab1b94a2a405986da016251ac0191469586e39b961aac031254b00557d916655f262dd3e318b554de45b9536aa3301bca8c54e78c4a539a96ec8b525b936d61f18db4a10f22cc84356b1803e46b272cc6c31cb148263a2920885670d2415949478bd2251a7b4c8991ed14ece2fa93b2ac1b22ccb0655e590de5792adfc3412b7d59463db9650a89322d4a245591916a56429f2c8af27c951961a49464a75f0d749d751ed860647b295cc5fb25715abe2f29356a53f167c94f51958bee465291fc8a7247d43861eb90e099ef0d6467b431785020c5aac3c57b2b0d48d645b92349ee722d47b95501916a54029f3c3df27cd4de639d9378a5f30d7497c5095812e4252230c8ab08c146ce2bd91b2a3d707748f551d58c9a47528e2c4db238942161819084ad5b0d2436a91251d49328e1ff8ca2ad57178c6f887630eda1c6c0fc56a990661ebab53c7191ee95a9605894a880ab240c02a56a38a1245c2b50cb9916b62e3c08a90f0a95f52bc5d9569f8b262112b4ec2510f5d5a6e2e08544ad331f445b44f939f262f4202ac90700aa0fdc20088fd2d2f59ac74496938fb22de2b48ce672305015669080549ef71eb47bd84e4ad1712ec1575689a3fa093cb0ac2af05560cfc145510f8572381202ac90700a908d62c987ac80ab08d402a83f723fa23f48878c1b18122fbc61493ab2cb6236454689ad00ca042cb448bb906b258546ac568997be178c728968792b62dc2b42c7d91715443e11a805507ee23f4969910f17d253845df8bf12c762eac82d8bf117d221545f28afb166a2aec3cc86871e5e57b45f5881d0f1a3acc5408a7915061dec67c8a330fee1fe49e790c919820ae48c290eb1e0d58ee42a8bbf18be2a2c6a388bf1032357c3ec8b7ca21f08d402a910f2c76029e82d83f725a6178c79795ed28a2029c6028bc318061e3440e835907ee10449e784771a6648f4127966f8fb22e02053c5e3014d58ee11a805507ee4b4c887895b0f7d443e02a92d307ee23f45e7910f26d7416c60586d516aa2c6456c8c1d0bc63cbc5b995ed2d1a308c9fe9651111e0d547598f0714fe2a0453c8a070ef638fc3fb87f901c615ec26582b526d54b4e1fb88fd25a62f82b0ad207297312bc9dfc24f297124fe49f8bd0a5a72f6442a8bd117aa1c6446c8a8b1f22351c57b8b31156e2ef4969913320b63cbcaf68bdb277e20743fc82b90822387e2f78e1eabdb22cc74951fd849247f29e3d11f0daa1c6451491292bc11efe2f187bf178e2f0c5d38b5f0e3221547c788d88f7f178c3df8c0317664ea4a578ce51a5d1efe42a9691151a2a4451987bf069e2d745d7952527871c6475d47bf951a26b473285e312fa4934a44952516ce11f408a863f0f7e0eba969cbbd17b22adc5988bd51752)) (q (ReplayFast.packedGroup 6 0x22fc92e8963221a1e3c3c88c6c9cd7227402a848d091e11dc05485e32c8619149e78b9915862c0c59e8baf17023bc454683470792168c6504a1fab523a5a322d0df113a015450f84770c8a5684aa995008c8b437c50f84770152227402a88b71d2e4b0caca834506d239ac40c8f850f5e02440478a890c8939ae38c86d51c9e3b6c3de8eea943f1b542f1924d279d02a686f85e3113a0154b2188b729ea22641b383690152302c52789bb0ad63e1450790c503221af435f81bf0e1a3d547358ca48153227402a94f506d20d9c44c90df116e02a450f8a5b0e1a15ac7c286bf2aa7064486254f5a1be227402a9643120622dc80f8e9725865654247848d0516554c5d28c0b17765914998870d29e9554e44e8055203e437c0549662a03f22dc16882432b52407caa956639206227402a88b7143e1c3474b92c32b2a123c2468ef129eb15a49f196629d2f20d42b18e9727c653d250fc855113a0154b218baf0802178c46c8a8d135a394450f40a98bc602a2b35c8551c5956a641a95a8a03f4314961901eacc71ad435f81910e15591620086d5223a2dcc0259644a1bf178c481889d00aa590c61493ab2cb62ee446c8a8d135a394486f4f858ad622dc7538f85101d590e45b848b06c20fac92980cf1ac60ef401f8f972b4258ee22c90c4ac471f645f4561d86a6244a4c9c5e3132545163b0801727a645128e8d1d117b1584684e8c12abeb4e1c0384cab9092595c65555e580da5792a6fc7af0f621674a6f95e580d6211aac0c35b0492572aaaad229149d53de3ec8b58a8770ff4a6d4e97916e20d42b1948f29ea3a5ca1d8b2f0d7e0664a7b54eb87f64a6aa6dc35b23fe48041c8825101f201c2a5cc8b7106655543d754a78d5210eaa44c76113aa4514055514b869640ea721c08700321e9c8ef914b1c8523be40b93e311dd50c681682d4a78f0d841de5385a0b62ee2935cdf31ab6043c935536ba0b62eea9a7cddb0bbd4b4e40c881d180a1d843c090271de149ae369903aa4ab1b5c0fbc1f70ecd409e25291448ec3409c1b481990ec145160cb950101261d2cafa90498ad654da813c8b710de0b3caf28fad8ad6205a7d1ccc11f353e8671796569f07237446c847710964002763cbe11816438c6148bbb1f461b541a38e489c2b19f44514cb380965a22589c34f204d015602a82e3174230bc60c80a70fb22e224ddc6d51a02351c7638f22814f0fcc05347bf9712029e12787b123fa4a6c27b94da80ab0b8c02a870d1376223444789031966029c6018bd917d2524c60d88fd183a1efc6808d470f423c8c70e924b18191efe5078a8b21e2521c92a88dc814f0b8c65983f71376240c44680550e1a1e143c688fd1f06029c5f78c091852304c61088b31f0a596c46c8a8d23fa3e944d6891925ca01943ac810b03de078c6ac84c517722c4c72889cf16e1029e17189bb196623f43c287bf1f5a2efc5e780a717891efe47e878d0f0a1efc5df8bbd17863e845e247bf91fa01547c289031f061e343868e150f7e2fc4a708beb10aa3bac4598819102211d43d747bfa5a63e84605967f0f7d3e8602a8f851f060fdc8fe948918463f8c4598b1312323e943ac92e503de078c2624e158f0a015472d94c92c962f5c70a89cf2ce532ce4dd8903111a2e545c98b992c462e8c36a924d11fa2e9487c8e2c9377015438689bb17b22fa45ce85e31206306c47e8c1d1966029cb314cb3978e2ecc8249486937726ec48188fd1f422efc6598bbc9f43240c47e80550e1a3e847d68c091852596c46c8a8d135a01940858d590fa2304c3ec94b917153eb61ac80551f0a240c7c183f70e1a4b4c7d68bf117ca538442a88d91516351c70e88c31d6620642208beb24d60e3a7d6d2d307ee3eb4053936a9f5b4b4c48180550e1a5324b258fad139e38548aa93d12c9d3eb696994c92cea592a7d0c90311fa01543868fa117de2f7c614965b1772178c46c8a8d135a39445b889cf2d093e8647e89031f422fc4a708bab0fa258ec5f34fa191fa01543868fa125a6178c7d6885511b22a34a44897d20730d3c5d74fad8bc6302c5dd86d5069e392492596689f435324b2587d123a22ec42f1834f204a34ba683ca070c2126ee02a870d17222e545cc88fd174a215446c8a8d15162a446a38a33120626b45038b9317464f1c36a8eba876b451454642e38d0e0b8c38683b517ba2fb45688b4d18322f2c2f189bb0e6e1ccc39a8d3b184e241461288552c06016c46c8bb712562a340858fa093770ed45e58c1917da2f7417189bb0f0a1e346088c1f1a0e3e0cb5d88331a2a53d4a1d95809a0f301c2f18bcb15a21c341b688f9184a1b54a1c91031a0e29fa4ddc3b52d69267e1f6934e876b241c171899f12060ed45f48bd9178e0db460d88fd2cd6273cb2143b5911e1c343c288fd12060ed45798bbf15662ef45e18bcf298e40fc73c43b591fa1c341da8bf117de215474894a6876b23f43c2878d06da3a244dd8f851f061e443c7888f0e1a273c1b68e89080250c41da8c0b181230143df88b3019e4e1444d8363136215ac52d43b586da50c41da8ad5162a30a4b2d8b7111b22a3481f8a07135a1b4ca3f90f109e2043c81c43b586da3eb436a8855076926ee3868bd117aa2f8442a88d91516351cb0e89baa863304c9ca95ad16d149ae23a8f4e9a0f281c4d68b470c71267e171870d24d6) (q (ReplayFast.packedGroup 6 0x25c04a86032a7e1ad2b64cb9b068e2ec2a77c27f1c7a3a1c1de85c529dd5b1e76a8869248a400404856c5aa46412400980192d87005c99dc04326755b063e587c5065621eab5fc2770f95525e800886b002d4cee99d9496aa23145cb5850ef909e2f6a653d0ef18152b4e45b87c704fa0894a88809a87e3476413f8e87077a21ec1f88ad281531bcc9608c810dea22dc63282c9015111964518533055910ae45b8ca71132119441c856311a610ac35b4ca7916e226cac68ca71076234ab5ec3ef14995aee5eb8be7182a4e5c56b56b98f962d5c3e254dfa9be0924a824ac18a2e13dc5604f198b8a17043e242358d6e3c642c78234ad6b1afc217889aad67241caa94d99916e36626bbcd77117d5a663c687f8ad1b098c4ed5235916e437c91a8367011d5a164259550acf3236c40c8d1298b7316c27b80909b330da46cc567590aa276ab39cf8b11b9598e1678c7aac970f14008843eaa9b0c0412b5547916e5534aa386b8aa9b3b5416582c12a9a023ab22c8b325ca119c2b1883522a5590e16490c51029588ead187ad0b2601c2ae1d5c31755388e1a38e22ab8f5a645b555a9a10a1ebaad1c7b106021eb2acad46b1765412682481972a465404046504981260254824555391fa008209ac5fd115e3bb2010c021026a34841fb84012d2d54265ce87d117353d964598f64a7f303941c0502380da01ac424413580424fe43a38743204604d2a7ad509117d04d633588b70bfa348485590d5026a0da40cc80150972437a9fcc0210cd64fe481188b721aa36e263bcacf161e2d2463b54a7958e2c1c5a08c76a89f167c4235443808600fc32d53f98042240ca2193f90e8e19ac81188b70bfa42ac86a8134a88719ac45b85fd0ca6195428c8515215617f4a9894952b46123464a53f98e8e1d0cad1848d00294e9e5d18bb9068e2e8c5dc8b71270b0f2c734536b85160ab2977c8b7012a024c0cb808d2a6e0b542c8952ea4d709d4156526589ee41c286fd5c70879408e93a8020a03f04cc3d341359fa204d47b7482391862304af3882327293fee072814e9f0b27a42784db98bfa194c32a8db90a323e127d7c5450a8616542ef4f85882a39be35f8e6f0d7134ae1b0849d1a55101620280029b4b1dac6d28f74804703940114f5589b241c2735c6f519020bc47f44db98bfa194c32a84df082a1afa68ac12b1b7131b601f8041078102a6a539448804323f40548021167f2f9c3e88be8943f13ec3d640218152227402a802119ae296a010c0a912062f44a70889d00aa00845ca499b9336230a4eed1651be100865f28bf112062fbc5f48afb166a2aec204802117d61e3440e8eb314fe2a0453c8a430ef633e47fd8e47279e0c4438f871d128602144f789dd090e0d1c4a88c570c663622010c90317de008450f8a5bac462df2010cbf117d2215445b889906ce0da4010856b1f0a20648628eeb0322513a50fca1f17ca2fc445b95b7203e11dc247848d279e4c5c545856927c6351c70e88191a2a510a054c8fd14b60fdc44e805506b611541c880d50152240c59f83b7a3a253246068c1b29c620a41db8e3e967f02a452d91d129920fdc44e805506b611541c880d5167e1b5471f8a0319f21f4460a96591c592cfe48180a92cf1296e47e80a9167e240c9e88a5b2992474463686d5117e29e467c8e6b2c952cfe47e80a9120653248e88c6d113a015459f93a70daa178c7aa8b9d181a2ecc1a388290f4238745078a2d151629fc50390229eab51ac38c86d510aa1f447168ac7160e2e6c1a3903e967f5324204839909160d841f58d632b6e042c2bb93a70daa1c648788a0f135a34046a38a2f151a3bfc6b08e1d1186527c3b38e2d11be4acc0e78319167d31b6b0880a991fa02a444e805519ae31b474bd2ef17b131b6481889d00aa02a466b8ced049209441fb835b08aa0e446368ca101aa296cb3786d51c7e280c5038cf914fe22fc9fe8e6b8e324552650d685183531b606a845506b622dc50f959500e221d423b848f091a070c3228d1d26623bc44e289558daa1c6446e8c851c7d19162b493e30d7902a647e80a91206227402a8a5b12aa191252dcc03183a305c60d94e31f5d255648180a9113a01546368b9915862c0c59e8c0b180a302452d8baf06c2255252dc81d0f1a178c1a393f920ae25f4724848509061cac53f86dd0dbe49924aac903180a227402a88b709160fac6b183bd02162554386959d1dda180c52d82712cdd25564aa8f7498db31b45d28c2927fa5a3436a8347117e4dac53f8b73140e37ca636c5e30f32514438c88d9151a2a2c50389ad1a8e358489f90f10c72142c63686d5282250b471f8371207d31b66b087190bc61e645d18c2120ae0d2c1a3926b270a2dc2054c8fd113a01540548bd90c8b15d497740a9913a0154481964301522e7460e8bb329c64ea488e90d516d502a644e8055143e4b0c3cc88b721be02a4aca8f7311320d141b48645174a302c56c8b19149e1b54263856b1f0a20648628e4f117e06443c88a7f15061afc5038a330e1a3c8c88687630b0240ea322c89d00aa287c96180a92b2a0da444c8f7321be22dc3228a5b10aa15ac7c28819218a064435e86bf0d821c3477540a98152437c2f1889d00aa590c23b848f091a39ac5d28c0b15b22c645aa8bbb171a4cc436a83470792098c2d183a7194226e453f8d01142e) (ReplayFast.packedGroup 6 0xfe494d54a5879a5292b7cc7d7182d5bde5ce844718355bd647e8c2eade7403450692b4ade3065473756ef915e219c9b192ad2c1a5b94b76c49b01355bae78c8a7b0f5a5794b1156e99e3229eaaf9c0952be55b9e45f9398adcb126481756e398422ad460956e190e647927b8c74b0e923dc2a34d46917855b7e3a4874b0135316662c8018adbb0d9c8df56d988ae0cf426256d789fa42acb6b889aab4b22bc658839925e212841b088712b4a390ab6bc3692da93ba61008ee8ada74b0c21b56cd844e1f1ab65c87101495b1e2fb893f2d8b5b1427a803d00863ebab62c5f70c4e1bb4ae685df2d6b145c29e56a1a3c615bc737806d1c0559f6062836aabe722bc47981e71cde476c35f5579894e23ca849d0930119556e3a4874b0031552670f8dfeaa8f005400c803caa8b20dc3d7463794fe351c4d686371fe954f633b90e4aa1b19dc67f51cda39a10eaa7dc86b23c94cce13c83ef266553be78c84df2d714c1e9838ae0a92f20643d693d0a81b21ac40b538f91fa0422912cbeb2bce264a569c367002e4f4c4398ad29ee323ac04d4df790e63e1c0474cb1894640ba655c871139f14843e24649aaf21ffa123c093011a0da4a184109848e19240cb81ef1bee5404aa482470c9207bc0cb8df72a021d1c39b96b302123b5c1b48ac11ee1042612386490e8e22dc0f781971bee54044818c610e6e07b43869225011a0da40698fdf2b6e40b406a81c10882158c655810901b6203c4e786c11962165c425925b0a124e3c7468be113262fc29c7cbdf13262fba746ce8d11b1489645b8df70ad6091c32487372d6607bc48180db1c5e595c407884b0d82065c630874701261c3428b87cb09ca139c2cd92c32ac2489486a8575271e2fc45d28bbb223a2dca9c7c8d9151a2a2c5038d471c9657dc7778be69bef091c32481ef2d6637dc049809510f60d9c5694df7848e192445b96b3012607bc0cb94312a1a02546fb4649848e5acca0686490c0618142fe89071ee24b743ac4649a81a091cb59938f116e431cb5c87590a461924a23538fad661ccca5096b9292e1ccca77938e8d631ac42af952ea81b091c45b96b3218e5034a50922f2a7a2264a7d553d916e42acb598247218e5284a06922f1b32241ca9e553f9756570c31c553d8eb24d04b5c5431a86210faa77c8b710d60b3c40b8d990ad6010a9c7c7372a520054b6a522f86460c9c3e350c78b8e172c3e24247920e091a860cb9b17ce2ec458d8b689d8f2fc45d28bbb16362dca6d5cbe121822fc2536d0c7182924fe45b819914da3b5212ccba5184630543c38ec6848f53bc123847704b2240c2458dab2d664b742fe85e1012e02547a18273043e33b428d80a5109616fc92d84e721aa48bc9c788db151a281c4d6947f2db252acb3e8719127d4b762b492dc9b5709641b38daaaa5b1e1c42783f0a5bb21a465d52d18b8a170471e4259a9de5acc78c824729de4f8cb59825925a222dc35a86bf1c5e06440cc807101224b7427d95238a421392968c8b70ad25ad212cd3e3116e0964968955b012129b6af98a6ca9df091cb59848f2941537e30186052da95286b5c808919161f1a64ad0df1929503e196887a9d57213c40d878707e31fdcabc88da84b318141b492d0848f5acc4819523048e17f412c80950a4a194c32d866f2a79096645b82470bfa42acb598903048e22dca91825907e217f46d1952d2d990fc62fe9523116e5accb698fa10d6a49144019001288509662fe89032a4622dc855940f26821ae412c96c0848f22dcb5989032a46091c1f88eab2d964b747a1801f19623e5c13992c30b2e4cee28d925aa5bb5acc9f195051b4631662908c589d57025c7178f431d56513c3d787ad043e166c16a95449d5721a480087c50a422be21f8c24707e24b741b396b3116e2b4c43d83271d5610fa96ec3f12d66240ca9195051bef145cb604df5880209dc19f82a687e3091cb59890304b23e84b624259920622dcb628835218a56dc0c891cb1132202c35f4247916e5acc76a8903048e025404b96c72a7e5414a86825910823c6435a85e10a3602947a183f129de311442596471f2e139c6768441245e4f445918ca92712208c3c38a7f12fa542c3ef8b749953304c3ef8b8a964730145f58c212bce32a21f8cf431f2e4b0c2d085bf0b761f1212cc8b72a7e3b54b598f432c8e3e5c3d885012585091e4818ed5116e5acc96e88990c064ceca82824710825b0456987c310f60c84a5083272a8e10dc35984552586115c6fa8df704b1091eb5992dd0c063b5499d9505120622642f088b729be08d4b608ad321aa0fc40c88509109621eca508327048e10dc03884410a021eb440c8b2317c22fc46058ba518522dcc0728e2a96475b5c5918bd117aa2f7cb4a8e2c96472c8c7de8a7f14f2281c4d789ad19f2391cb6c96a129c22d8cb6dcdf117295a8638c96a11c462d9ab6cd5252c492c8e9d58bef17722dc45918ba2adaf5b645ed533ba5ba240c76a96b32092525c301933b2d654b7645b96b30d6a4b74b6b950d11355b666028beb1db63082b6bc4df2d814b7676a96b3248a4b7422b8f732dab010402187caaa5b38bca82934109ca164438591cb2a5a0b52b69d5230bfa412400996d18032005ca2156cfa6825b02b66c6b9281f226c77683672682503a917cbe11816308c9178c28ad9725a40548fa0aa7f))))) (q (q (q (ReplayFast.packedGroup 6 0x128c47c935314fe28fc6178eb517da22bcb7287df17121ea411d822d14f2339c5408ecb108230945e58349180e13fc2fb8bb712fa17bc2f689a902ee1ae435f955d0eea187c6df9467278a15143e488f305b20a84a09441b86d6140c47e8c2f08361bc41b584ff09ea128c00285f7115e5b946cc960b10e238dc73796a1283a065474396549b33001445788f92dca0dac20d92ad0de21b042818841094613fc27a85f724de36644388e371cde0654b2a889b04e651dc29687ca9b3323f41b5850308361b0447c84a3000a49bc457861f29ce23cc25984b719e64faa20dc36b0a0623f461788af0bee001435a96e906d70014457836b1b321ac21b5c8fd185e23f41b58c11183e473437784a326a61f7c5c48a810ef61e1c9e880050bee22bc3db96e50836582c045884b10e21fdc69d85490952478c48a441b91fa0dac0028eb517da30445d08c1f239a1bbc251935314fe1f7c53c8ce715021dec7658e650f0e2f2c6128c0727a24ab416d85f7115e2edc72285ef0bda26a40bb86bf0eea15246df853d0ffa19e420d8b1b16dd26a65e58ba1183e2d345888ad12816519423b847908f60ae44798913109626a44a1833b0ba2222a1b5c8fd06d630ba3bac5c109be39ba1b5c005115e17dc95a86bf1b7e473437796e50946210437692ad0d824f1416c836b003a59b42b7960b11e6170493784b5095e4ac43ba8304a78b007c2b7962b0b824f121b5c005115e17dc95a86bf1b7e128c8e686ed0de256c4b13851711360dac9a696c50cf25c2aaa5d3d11a8e3e4445f96e2a56b22bc8e686ef000a5b949e886c10bee4ad40ca8015018621c4315960b0cf23a3cb738a68a56b4734354800509461bbc42092ad0d8217dc4578e3311363d749ae836b0446089c937834128ee1f2c6518533020149be9e892b4a39b001445786b09eaf587c0f388f29d1f227ca46938a94230ffc5084d7380da157c046819a8d6317dcae9970689475bcc00284a3115e140c6cc8e8e8947001447e86b1183e30442518d73185d3a3e2fb86b91daa06447474d7391fa30942fb88af19623c2442588711a76065c35c86bf0d8215247598cb5196d128e47e85f7115e1bbc694954b09461ad2358c6b1000a23f46b9861f185e17dc4578cb11e12519c43886bf2aae5b1a6b9c8fd1ae630bc35886ef27a21b0400295a51eae4e2ca468df89eaf1ac437793989ae71ac400285f70cf218acb7a86790dda4ab42fb88af1e1221c42ef8d73094a065c35f8e6f09be3d5ca9792c30402058c17984c49ae732c465e80172a8e14fa358c5f7115e001435c81910d6a3b5447e8e8f0947505453d94670b825c32002c0050a06128c3588d731b33568c9564d738a0644ec2fb88af239a0de2358c4a3000a35cc28187490bee22bc1bc94610d6200742b785931add32fe40e8a810ef63e6a358c8f924dd128e2fb88af2a4e00146b98cbf000a17dc25183692521128e45785f7225a19e428183791f921af447e8f1d09461ac41658a5909be23e46cc55cd8cf24392a14c74b0e92556c00b95cc997f32fc0028d73a55a140cad14cbf800a140c2fb88af06f232fc89d8d73239b588ca304d738bee32fc4579526997f0014281837901aa17dc89686790e8a22bc7e486bd1b7e23e4b758fb3197e35cc93780c12399457e1ec915ea39b4734495970aa39b47343eb930badee2f1a937c5031d1e57946b74d73800a22bc2fb850306f244b433c8fc90d7a32fc3a288f92dd63ecc06a84a31b320da406090df088235cc8e6d1cd173e2ed4a4695e8a39b473453487d7113e48a661a83cd176547366a38d9b24523ef4a46926f1771366628186b105960b042fb8f7b011d32fe3a587492ab60054b7f856e8d63366435841f583ea3ff2002c8fd000a304478e87df171230bc43988fd23ca3c72002c8eb000924a64948cbf23651ac62fb862706f219e47e491cc800b1d2c3a495eb2e221ac437786a30dda1b043a285f72852006c1af80f701a64c2c7df8005078e34449e896e6a617129c98593eca85323f4b899428adcf351cb7354298d625c4447e869f0bee22bc6178f5d2852226ab88c74b0e9257ac35886ef11fa5c42b89c4f5011e375461757118d824f4461791e50f8e0a0495ad00d113e29a46a388bf25691ac63a587492bd617dc45786b11d8623f43588c2f0bee22bc44d835d1bed3ece26f8fb2ae1f161c2c08762a5732f347228ba2a53330843c38c129ebb145c27246b18d6223f42fb88af1eba4ae494c94e70c5214ac47c8c2f21324faa94cc5f7115e4a641bc53eba7324e2ca468d111a8e4f6422393ea9ebb1ac447e85f7115e3d7427a94e7011e18a4295970da78a30ba7aec7492dfe177c35887450bee22bc31383790cf251847ae856f09be007cb85889b12560daab85c04d0a815bfe03684ff1d1d1ac63a587490d6257ae3ee95ea8d631ac4b79c5f727ab0d6c94846b18d625bd2914cb9f1f7a2e8a8e3c4b9097a485a747c5f70c4e471c1bc46b191f2128c3a58749115e1ac4747856f258648a2747d3d100de3a3c9ea808f06d206646cc90df06460c7422084b91e620a9cb7946b18bee13d428b87cf09ca0c8c3585229a4525bfc0475709a04e34eab83c5f70d723f241bc47eb8f1e1faaa59c2b129655c161f183beae070d8479888c6ae0303f41cb56ff86ce005c16593d3086d5bf61e68d4cadf7) (ReplayFast.packedGroup 6 0x1264437870d115e1a842f183070d5a1b5439a889f23ae30bc1e383cd07a630d48fe89bb1f4a59145078a2d15ae42fc89f87630ece04642d381f3163e13140cf833d00e11cd636a85e314d2299c5388d831a0225bc5198eff1c7e2b5c85f913f0ec61d9c2d387748d5b1f5c60d46a1895a1d843a28005015e015413ec7d71805050625687610e8a00140578c3300a902be00284ad11f212643a2886f0ec20c1c38686a116222d346038bed17ba309436a827d07320a0484c85090d5a29fc5418a07135a28cc71f87350ec61d9c05781cb0282174478246ada8720d64a2f8de084fb00145ee86d50e8a2fb42f18b11060e1c345db827d141e28b485f8e510ec61d9c08c85d1163e3bfc0d48d0684fb1d84437874b0e9222bc6a3827d28711a8645784ad11f21d1443787610e961d2435086ad17ca2efc5f787c704fa0a049e046ad895a21bc85684ad115e21bc3a5874915a6227cb5c94fb245e403440b86ad0ad64da2569cc3b0d4312b400287e329f62dea256c8fd0e8a1c340028687095a1a8460c88f90a1b307c6128bdd17da301c9d1881d245629fc54089ad0ef62b5c7cd87d10a1a3302350c7450d4212b47f746a1895a1c3435088f92df21f5c3f18c031836524c5c2922b14fe2a0c50389ad1b0628cc71f90bf113e1d9c06a814102160f1c0f98f9916d51a860028c32895b1d1443984ad17da1f8c3e3827716f912b647c874b0e921c3425686a1183e301c612881d0daa22fc53f89ad15f11a8625688731876227c35087c7050209dc80644ad91f212b4002887317ba2f6c5de8bdf15a6227c35090ad2ad52b4e40e800510e61d2c3a488af14d2351c94a827d172512b647c88af09321d2c3a4870d095a2b9462c8c1f180e309440e86d5117e29fc50389ad1c7e03545698df706d2066486780d298b322bc24c84ad18b2227c43996e10f8e0a049ea900c98b32b9461dc74b0e921c34533896f15f32b5c28496b895cb00145ee8a358aea28763f18b7a8eeb072c0a08b1e8e6b178c31d46afa9c23acc5f746a190e61d2c3a488af04fb1f1c13e96b927b6145c9b4469f98021f7c5c044ad91321abc65693da89472f5471f8be485b309e495842c38eea1afa13dc2d5118d066e253827b06c60f12002c8af05861cd466c8671000a030c8ae4005800a22bc161873519b244e447b85f70dca318c922819b11fa0b6425193d726c60b0c47e9139185d128e0438017008625ac61742d9aa860b0a0cdc8af012621bc251819a858723f41618503095a001416c82c30a0623f461787490e96005443785f71bc21a8406286290a561f1216cc8fd0586140c16c84ad985e00142fb96ef26c6318c9eb94a085b323f41618503000a13d461788672dbe375457c42c385b24ab4ad182d9000a0b0c47e96ef185d0e1e5f78b7117462ee41ec951a86f302542b48e3286d7126447942d9858600142fb88af248a1ad42b182d92afe0dac77a95e286d7001424895988337024c3b0819a85b322bc35882c3800a1d243a582d906d64ab4376869f0bbe12b41c38c3b06f2556c00b801500860b0a1bcc379000912b695686f1115e583c86290af10de5a021c3c36b070e23f447c836b05b200141bc874b0e923c7468e8a1d22f628e451a83d9232d0e1e37680050bee19e431580f128520de643786a086d70b643a280050bee22bc1b58387242a44ecabf837928c215ac2b18dbf1f6601c4161c74b0e920014b8582c3010e005caa395be8587023c161835d28f9128e036806b15ea21242b59480870f0b6447c874b0e9223f42fb86270cf20e1c78e8d1d143a45ec51c95f10692457a1c3c005115e0b642fb837928c215ac1c3889b018a023c11187b08837306c5ce9197178d0e1e1b596f4870b52347ff8b5a86d7001443396df05b2001443385f7115e0de46f09461018a15acb66808e85b323e43a58749000a23f43b091451e3a556c0438015008625ac002876105431f5c05541959baa026a002c8ff11fa001425182a105b2140c0ca42d991fa0b6400282a1083630ba16cc2a10bee22bc74982a111fa001416c913b0946307c2fb88af11f2309420d93d12dca30443c3836b0d821bb47598ae51502212c438877b1a761fdc2a48c5886d723f461d85f7115e1ad435c957f2bde0de463e889b06ba0e1c1c28a591ae60daa16cc8fd05b2140c00284a30542065661788af0bee3a4c45784ff2dca539c27a85f71c6e1bc430f81951b7e1aa4a338a7b278a1dd447992b127ea15142568e45853e0a0a0cac5f7115e1afc72281951deb3d1c0464e45915e17dc35f8e3328a63bd400d92b128420a0a71bc8af2dd21ad26ccc35f07210b6615080050bee22bc20d8e9305b1106e89d85f7115e588cad192ad0d690b6647e8c2f11f2210425182a1227630ec00285f7115e5b9475a841b0d824ab43768ae5109621c471b8467093631642a486a9278a552cb3682d914d204e444f81f11fe6130cad34c598d7e06547ae889b06ba5952572c8af2dca44ec2fb88f3093612cc62c8f472caa54cc572441b89460a8489d8c3b000a17dc45786b50d7255fcaf7837918fa226c1ae8385070e35ccb2a836b898a21d428b83412d610a86251800511fa17dc457836b0a0613d420d8c110fa21f7c61796e50542582c04588711a765a84a0e935d07890a8647e841b000a0dac2818c111742139c60f881b0f0e)) (q (ReplayFast.packedGroup 6 0x2f9c3578a7f1b065bac44f83c707a247f45be94df1abe1ad4717944e874b23e405789c5081e08d44f18a35074a26a41e3847b15f22ed223dc3c7015e001445783d107a62be45c38b6d186e11ecb7d4af98bc61b54457922b1e0e29fc2738a071c7e0354b7595a325f21eb4423944f29be036cafc49a9913e26ec53443a58bc61b543ee88af015e0a840028bc527a22ec46078b07158e2d0445f83a51e0e29fc1e383d107a6139c5038b8316d238fc02580d513524dc443894df067a37bc10085411f32145c7794a35815e00144578ac316062cf45f28bc3175e30143ee8c01074a0f1c1e88b81186e4a6c23dcd5f2dd62264af2859d22e90e9640e834f0bc6227c8d58a0d14d2299c3c98795089611246a38c6912de3acc36e8af908f60e924f1c9e30daa4ffc53f8a07135a360c44f8d1d201a0a840578a35135221c419e4d1d97560f345ca4a35a01a0f1c36a80050bc63c8c71f84e701aa28d4b12948d2af528d645780050402012c7cc810b0c7e1424622854129be37ba4d4c9a90149278e5e18baf180a52945cc4235881e271405788f905423c24438823508aa0d6c6b9833c846b08d45f28bab17d62e54b7e922a846b22bc05784912b3a0a8400289e31a3a3dc45da8b9f067a0f340cb889f046a29a4717944f1a024bbc51a8f229ee31b542f18f0709ce3ab40cb833d80320cf2756c2350f5a568ca274d1d854202bc4578baf1de22e640cb83cd25a608d4756889e93c74f444f18d1d1c9b1f746074d1d8daa22fc53f8a071b0638fc44f944b27161e1c1b78e4e93c72ebc6028c0117321e1c24cc3cd0931103e4e288af015e001447c82a10d0e2fbc604840f092e582c4388d1d039229745e689e3174631661ef8c591e5e3a4a4f1cc21162a2b545a893990f32278c1ec83d716e24b3c5c549e38692178c44f91ab14d21e4c3ca8d011b3627244f18fe70da63bec06f861306fa110c02f8f8494bb125c4578361032e35cca18827f1e61103e4e288f917de22bc0578c2118120a845dc840f1c9a2f349cc8fa30d821b4c36b8f71109621c468e95ff14ba0f1c1e88b8b186e4a6c44c946e94bb07241a785e3162a2b545a88005115e227c8d58a6914ce1e4c3ca89c91f2231a44b78af9056a20843fd854901b61adc44c86030c0a05dc52e8425049211041c7839507ea59c27b8c8af015e0a847b84fa3800a23e445780af138a2fbc2078bb927320a847b888712bfe3e8c1e383d1171630dc94d8d5f113257942ce870b28dd3e8e44f8a691a02392c2738c370fc62e2a57cc9371bfe244c57c811706293dc64798f1d89360292726c0af05423c2422a835b10e235cc68e440f9772178c6108c09162a2b545a8868717460f341a3889f14d2299c6808d9b139231a44b78fe70d4239345e692b90f0e1e4c3ca89e30da63bec08b80df017e103c7034efb921a244c6ff8971056a110c77ac1830849278e44f8a691a023f9c5388a3321a2278c7254e4d977200145d183cd113e29a468088af015e0a842488f092b3a21c468e8197273208d43608e2f289e392c9778a3589ce0d9c846843e938b001447c8bdf17b6271424b8a3517264c7c50e4a35800a207451a8bbd232e0f641eb8b61259e2dea4e2c00517be2f6c1508ba91c9a271404a96ca938b00145ef8bdb115e02bc15089c50fba2f5c77a86c12dd608d406d889929be47f412483f52ce246ba77ac81d117e29fc6c1889f078e0f448fe8b7b186e47dc94d4e4d903a2e4cab59197146a2ef271bc81d1f4538ce07793f298db12a49a8801518d937de1ac83e12535375612787b49ae722bc0cb84a50871341e1b1836518b5336617a82d49983093c1fc838e995b06441784c5986b2049cb824c3b807600dc7268afa95f33c5c4868117231526a6af987619db2537a3a4c2731e8512661a391aa86d73d444e68b88854300141b582a12d650dae0498097015e0014457874906d6301c5f68bdd0bfa23e46128499205e23cc60c886f16ae0c9c60f922b103a2a043bd8f9b0a921d84b818cf71c651d8645785fd093223cc4378c1f103a40bc60c800517ba48ac540877b1f36152435f817710965a6453c8ce71d9629fc190809701262d5c5db87d917121d845e591ed1c66478c1a782b5015a1954861853313523bec6174761812617f43b08097127e023c1b39079185d1d8600e876095cb1b043084ad3879a30d23b0c515243d1d2618380050d0e18c447c82a106d6306402a87610a1b309460f8bdd180e2d3458886310a1a4e8c915881d0e2e1c6c540891f0ef627e48d98f9a86d722bc00280af11f20a843a48c330fae2b4c437836a95a7024c04b874514fe360c44f87e3078e2e141b58b5706420a9c156824f00962e74535cc7116d51d2e1a787a08e930a8461747459806306c9158c168d431c6c8d844ad9b7e29aa150c0af115e5b92057c0050e921d2c057955b002a005c02182a12d725aca150c74b0e9202bc78e82a1015e3dc219ec0152d8502be47e80ae828300dc78240af895a1d843a28005015e01547f784ad067a05043b08745000a02bc02a8499060e1c342f1827d0d421b5439a889f185e0f1c3cc901327b657b461a87751d4a5ab48818a7f140e26b46b08b4715ad1dd63eb8bc68d4312b4002874511f202bc3b086ad00a90cf625687610e8a001405780551fde050425687610e8a0014057805511f2) (ReplayFast.packedGroup 6 0x30420adc135013602bc1508d3b081e3d9c3c088788153001409a8bdd180e026c15080af0d0e056c978884b11f2309428686d5183e02a42d188710b923064675922b103a1e340958a7f15022dbc503877b0ff20ac446384551742039411a8616815302bc150815b11f21434054433da64646220adc135054202bc47c815b08565c220adc8f9013617f405788af1e1202a404a85c50b921afc0cc921e815302bc78482a1015104d604d80af115e056c09a92112c1602bc0ad809b026a484447c85fd000a22bc19e8d5518c60de40c783a4867b0cf405788af0136056c09a92111ece12bc259800511f202542fe841b19d6194c4ea866d082a470464c86b90d8238bca278c3307220dbc5348d011a8e366c9ff8a5c93ab026c057841b026a056c49fd2110f89106e04d851902b50cf6617815b013604d405792110f8a056c19e809a826b026c09a841b013617f40ad8095015e22bc47c84912b3a487a20dc15b015e1724784433d8a4a30ba0adc09b0bfa0a84057833d02b6106c49f84a9026633ac32a8c2f0a2a14ac9ae83bf078a0f9c260828503e2087c0c590c50f6924fe057809b02b60a842fe833d11f2409c20d88af127e04bc8f68d270ad6079401f86b91e8e1b041b78a691a8e275252ecb71274e2e8c11680e50f6a28d6273861693ab28d43ba493f813602bc15085fd067a056c47c9027083624fc24d8f67115e14549b4836f14d2351c3ba89d50d8228d63eb8c1b1d4a2e724eac5150bfa47bc35c80db008607940c5856310061954038852b2c5d27162fe88ee935338bcb2b9320927f106c61748ef825243f220dc0af0542026c0ad85fd067a126c9b1415b815e0a8404d85fd067a103c7b38879013622bc801809b0bfa02bc00288af05420cf420788f91bde3d9c0ad841b0f0247b4693946703ca5a8435c801f1c5e513c3e585411c8a1ed23c0c51d0135106e0ad80af01360a842fe833d081e23e400288af1ece212c28e91ed1a4e15240ef812903ca5a8435c855f0d821c2caa581c5038629a444f8e8f078e3fcc1cb84c50536333a207c5fd115e07ac0f382c319d50cf600a96d082b7026c2fe82a1015e24fc0ad8f6711f202a643c809b015e0a842fe893f02b63d9c00288af0152065c73786b9003e38bc977415b894a4f4c00c944281531e9c65e8cea81370014457815b0152026c02a8867081e15a419e440f82b602a405780050136015415088ee8137056c04d89d5092e026c0ad82a10152275400288f9135212cc25a841b17a22f945f78bbf17d22eac3ed91b50fba2df45ca840f17cd106e0ad80a911f2026c457886d0542275425a84b3135211dc2b480050d5a2714b068781102e206423a86a5222e0a9c8fe900d113e106c3d88a6914ce139c6808d4718d251a47919534938b30bc4d4c15b0152026c2b4886d115e0cf204dc00511f202a40ad82a1015e26a44e2809b1fde30cc3eb85e31806306ca718bc7015626ec534889f078e1f8c5c291f926162e7446195ad14fe2dac503812704021844513c0d51f3127160ad82a1015e23bc7f7815b015223e44e289a893c7447cabb91f4938b02bc15088ef000a30cc3eb8c0318362f1c5d991b5173a26ec534889f078e0f448fc8b84935330bc0ad82a1015e23be9b188672dd91d161128282867b58340b4c8170d4a1f1a04dd36310ce12a404d40a982b60a840578005115e05a4054970910da15a465d93e327ca1afc71781912be902a619e8d3b094a02a2286c399094227548248e42885721b47844169892205a21d2d3870e1505a647c80af02b60a840b487d729110cf6436833c815302a4215433d8ad232ec9f193e52b1a232c164881282d322bc9b18867094a026c2b492dd2c1a23ba0adc005054202bc45788f902b6301c5ee8bed184a1b540b4805517961edc9d184e7067a582c4388d3b144e2e84ad68b6f1bce0fa41b19345011609e43ef907118210cf661286d517da307c9158a7f150628cc53c8ce7135a20742f18b1115a21a1c5db834f0d42393c3c38c11067a2e843d696eb0f62568ca27824929be1ad219eca070bc65adc4f1416982b623e4002868702d230646128c1f17da2f7460393a30a1a48ac0418a810ef608d63e88e3682d322bc47c80af0922056c6128c1f17da00145ee8c07054223cc9d18871103a139c69d83a5032e2edc6308ba1068e393c3c38ead1821056e00288f9054202bc4578235067a125c47988790b9216fc3eb8fef1866178c60d94f9185e139c29e85411a0e1a140b4815b077d0cf611a88f9000a0cf223dcca3043e0a2a207ccfd23fa0a2a19ecc330d5a09f4617833d2df248ac53f8d83113e1f5c8eb83c707a20f4c5c28cb316d50cf619e836f913e2b4c8eb433d94d2351c3eb8744846b0a8411a80af115e582c43883a5081e271423d86d5067a289c9ff836f14fe2e546c1907513522df2513c8af092e001462c436f8bc6072436a868727fe29fc53c8a83140e26b46c18ce7146628a471f8c3b113e1f8c4d48b7916ea0dbcb568fe7170e278e503910d2b72430c3ca8efb121a174c4ba96aa9353125c457921b04f230fc44c935d144e137c8f1447b854222bc1d28497000a30147788c5908f51abe3ee8c0088f720745e195bb1732111c8cb899107ae2d9c9678b80874b0e6452e8e42846b001447c89c5081e08d44f188af015e1f741d28bab17d6))) (q (q (ReplayFast.packedGroup 6 0x3e6425e83ff008203bc6cc4041997e347c03883b707fe012c9b880410d06058461b81510a2e29620b0c50109e629620a8ccbf1a3e01c41db83ff00964dc47d980410d06048461b8a5919ea318c020816101aa32fc68f807100960edc2a085990b9e19e433f8c37095a14d41ff8fb30d0633d462c8f5d1ae6180c3e287cb109605441c6829b098a126c484415180821a0c33c85350cfe054468f83b707fe012c9b8866d194628241c7833122a611049e8888b14aa294c5038d470c9e39145ef4535997e347c03883b707fe012c9b88fb3008214d46aa80ef237e145c27985409ae722642724d5588d604841ff804b1b823e64b03835f040233d48df453588d619fc29a852f1b7e165c2cc88d3112a46ec27280ef237d33f65ef8bef17fa1b0c69e4a59a34e296267ac4f30032144c7b34cbf82420ffc07c82051f310ede1ff804b076e5a2423dc35925350ede71b8040824b0ffc025847b05590106090804b1b8633f47d781211422012c1ff817101de370c65f80fd024a010467e820119ea3554021851709c2137c6b991eb003224ac19f850903e603549099615055a5a242e7824b071a0e240448b57064601c421a8599102630bc72d88fd20122cfca64959523a2178c1db92251b4a528c5e74d73a3d237749094d558cb21454a984cfd808204846d98cfd197e012c28d85450bae355267ec0970242284410083ff009633f496a91c709864ebc9b54cfd80960ffc617968906b25bea020c04b0b7a0484508820100960ffc0b880ef1b861d4c67a958500960ffc0908a11040233d46e1875319fa010267ac2411b76005a020c04b07fe04840b880ef01fa01046678e5f2d1233d267ec7530bfe195a3acc5150a261d4e3a980050eb1049667e812100960ffc0b880ef01fa32fc09291bf0a2e240c6b9804b07fe04840b880ef01fa32fc09291bf142208042898019067e328a67ec04b07fe04840b880ef01fa32fc09291bf19fa35560388d1f84960d046514cfd89e6150a65fc3ff01f232d61028cf28c9f055c6aa861082af17942f18be282a31abc603412584820d742359392824304940ab83ff00960484093968919fe30ba092c12102ae0ffc025815119e633f409287a70a32144c65f801b02460a2c26182ac824b055c67e812107fe012c19f8ca3055a090413a8cb5024a1454327865128850546090815707fe012c07e80ef01f205446f794951a3e150c28985150f4e04f419f926a9bdf007c12091fd1b76005c65f851919e9347ea4a84f325ca01c41a08d1e8243055c1ff804b1f6604843d3851b19fa151407785bf1b26342409e412187fe012c9b88157024207ac100808d19e6145c07c85450a8616549728159abfa01c20abc3ff00961a0c33f81570cf219b46f793711cde390c04a8159088211ac74792e49c87012c1ff8def1f66390c0ab866d0cfe1a0c3d3851b1e124b947568f8d072d3ab66ef8ead02793c266f7804b1e123dc27d9c2771f470cfc1564e8f82160484046851726e6180c747415982ae37bc1ff804b26e205641cb8d070f4e04840f5808d098a145c7c6c29b0f953dc628d8f678bae1502784c1571bde390c1ff804b26e219fc34184f3007e3ab61af8dc1121139be756937a9c87055c1ff8e6f1c860e5a756c501186d39be341866d0cf219fc1278e6f088211ac002810b1d1f4e6c7228a7f135a3a3c3ee8bfb17da42246034e8f97ea30048448be69cdf37bc967815707fe012c9b881590cda341c747829b098a126c7374e8fa5621e9c09091e10119293e361870f149d39be6cc813c9c8b37f44614e438976328a6f7c04b07fe055c6f78e378d0630ba6f7d3f32d1135ce1278c2e9aab37f43618bfc9a3f341c15684c507760a2a683c09701260cfc1568089098933f61ff804b19e615142a182050b2a33ae972936500e132d61458097012632d265fc03f027a090413882aa996b149c00e813c99670484631c2011f31316644a8af98a2e4dca55cc89714bb3d2c13c8cf0949f29a45338a711a0225bc5198e4b23221d8c27396a293ab17e42fd8a4e938b0fdc7fc493f8bca2ffa475c3fb1fc522be113889711323d0c3e3886b1006036c00b40338bd600ca43ccbcb05662e823c0c8eb11da07c2350d613264114360a9865888571f7460a441ba1c61a845f841cd839a072c1d4440f87a6227a1d2c7d718390de63c98a1686df176c7c642a190de55e211accb52d31056e1589698800b23fc002413596be388c5c8412f90562ae2057c2490f5d02a668f83a6800b23f4002409b869e1e1c7244005854202bc00288af013617f409a8c0717ba02a45e588f9184a1b540ad83791a760dbc67591ed025e04cc094856b14b22edc5b7834f1e8e08d21bcc5fd000a22bc04a886d0ad235546318379031e1c2cafc880e86df04d4603800517ba23e461286d501522f2c04d82a1015e34ec1b78133095234945d08447069227145b780e50a2a266c9ae83c7077d0dbe09a8bb7026a02a45e5834f054234ec603800517ba23e461286d5013617f405788af138a2dbc28a9369046b2e8422383cb01ca266a0adc135180e00145ee88f9184a02a404d8c1f046a47b42a4815b183232fc915415b815e026c0ad80a9127e08d604d851902b7026c05782a1026a34ec2078f67109600145ee88f90152056c8f688790a92307c6038c2524562a043bd8cb72dd6) (ReplayFast.packedGroup 6 0x232c2ef80f301aa20cc48288f91206023c1f9889906ba0d6c1ac8389236e4d047ad87c51096200c27284e719d22a34b298e7b27c2236c71b847d27d139ee3ee8e7b184d33a65038ce91aaa185c5ee4ce9940e26d430b87dd19d139de0f78f1a8bbf53ec632846b07e60e5c1c8960706b60d7c8db934122261f2c0fe829b267d095e465890511f2240c235808f07e64dac632883329f6177c1cb83912c0e4f9c1ad835f236e444c0fe81c703ce062c26290091f1e0a6c9c987cb0f8e142442582571ced177e047890326d620cca7d8c6511f2232c48283f3036a03cc0dd85df11320d741ad8359071246dc09c8f5b0ea240247c79393222607c423b88dd151a360c9cdc7dd237f505c44f5113810e53bc88945dfa6d6319407991bf120a023c4818685119211ac1f9838f113609048db84dd09c21f143e58869053e177c2a3536ba37e23e4235808f07e64dac94d8c3709ee02429c9cb7317762fc45f083d3022a25829b5cf452cce21128dfc08f120620e42cc859d00da241434288f911920fcc29e85170122370408180c7113502461ae835f2a09023e1f980911bba16742c9859f26d6023c235838f048246fa9b9c7dd17e9023e0488ddd0b3a167c9b58c37011e09cc120822b108220143e3536b81ee17ec31651bfa37e02329b2c3f32d154a76995931e811f4a74046c08d011d4a760488ddd0b3a164c8dfc5f91eb937761f98ff925ca3772048d1bf06be0d74b6a889907e613d461b929d108a0c044228341054e09dc28b8f5d0f8a3c6443d80050ae1023e048808f010d3e3e6138b6f17f62edc5e58bed0e4617ac7c78f88a6bb22fc3918f10a55f29a45338d4719f222fc9578beea37f46fc1ae889901ee5b5427a85171eba4d4640187c4a53b22642c98f5ca37f4d448df929d24fd4d4644c85fb0bf2524412096d4a4ff0fcc93f937b109146fe1f9927f00c23cd46e0960711320d7c8df934589ea18b299fc1c703ce1312990c8b303161af298bc6cd17c14c1e104867f1421323e7848bf11b56323c65252ef97c21b345ff52e797ba1b345fd52dd8e462ff2969c51d28e64cfa960cc251d1a309a95cd2e7092e34cc8ec812d01494ad65fa87df16fd4ac63a6874f0a3a51c4043434385e60d0a937cd0d1f1149ae5df834f1755489644a8d40a43f0f8c83552158ce244b2909c21f050548462f28e48a41743646729146a3ef4ab490a42d9894e12a416c8086a3eb1a9440b51f393c229e2645cd9319ee09e461f8c8b03d60f04291935ca3df22b400291ef1022203c88b806f217147be4568005106a20dc85c9117102d47b695695dea3d300dc01c912315dd479e46c831911b9478e5dd91c91755248e6ba850323e6151c3bc89230c5d47862548086a3bf167431351bd87ca0e428bdc6270c52167443a505f8b7a3eba7e8ccf913c201f2778c829137d34ee2598a089a0b5c3c3074a61a08a52a251cd0c90f4f2c7c3b340ab8d8617946824087803246f469d4043a856236201ed1470e46417a00cc015120e3bc200ac8fd002e005400c93312daa02ac42a8fd10eba4cc400a801700325b5498b8719008600f446c8a8d1f5e281c4d68683010e1e9c51c8e5123bd1e9e7e89317002e006400a8043007a178c53086771f5d021e3d3808719a245ec3ae801700320054021803d20b63ebc51c867714c25accb578b3a9fa319ac47e8019002a005c7e885fd00861e9c32c89070ead46f600c8017002a46f237cc6710df244b21bcc5ed06f110ee332851d0cb110d621d88970869475e37b8f7ea39b2f8436a8c28a38f19440f696b8a36b0d641fb8d5d1a6609fc7f151b3a3ce23628d8d2fd098937be1ac835d19324d046f751af87f634828d3c51d1cda34242df96c0a313093c3d5804d0a8d41e644883d906f933de61f852304f23d0c6c98cf72daa0d8c7439079203d45d61f9929aa2bf18445f05145a58e18a242ec55110ba1fda89fc5f909fa18b484287b288bb0fcc22e513baa2a5552881cb39000a2d5287ec0090162482414b85af0aad438e38c870f177600145d650cf915a203a857c06b0e0d42362208e8ca04f0adc20f501398521c4c5fe4ef99df2283a7f8cff118513ffe5f28bef0d8e2f8a7f1cae101824c1a7c6c5c30f713d9ea928bb89ebf2f942f18bd49e13438c0028ead9d5a055c5e843ada00e509c1d64f059b962f8a756c1571ebd3a3e614965b11b1391645f88c30afe06949594e43916e379271bcbaf0e262eb26f7c1ed0ca5377e3308d949b3322ac9608d9908713776a3680709b771f7c5c64db38fb230726d2c25100e136661b496dc8d93240c61441f78d9207da6aad20b17b9347e6018e79181533a65eb8bf50d86300265fcdfd17fa30243618bde99671e5450b4c638a1233a252cca6d2ca51f0e78c856e8f7307b43a94535923e27c42f190bf0c723c1400485108a0f272c3dc4257935a1f74b5d41519b2630fc24a8c8a8243012c1ff8fb3008212d425b8ddf055a328c043960903d6123c24d86830cfe19e4336816b08ea24240a88257071a0484b2384f38a2e13dc2a0438d80e20bc47ac415181aa39c4116806b049a041c0638507018a150428487c3247e226c454900909e634041c6938b02a113ce5078a8b2d76533c9f0438d9a02366c1bf815102c31f74a25415197ba482c0ab861082430ffc0768cb2808304841ff804101de)) (q (ReplayFast.packedGroup 6 0x2f3c1a48ba4807f04b401f51eb990a37c249fc93f17c10dde1bb8bf4a0b319ac28e90590b96471a480c9011785316e0998131050209fca52808d010e029427b962095fb13f43d949cf8b3e4214a374123939e0f1c8068b7507b22d6457e80052b1a3a245bc83610fae2e14a748de725da0ef4043812304fe1f7462d8b8295fb2dd4ac691eb025641ac43b92ed11320d8c57e85150cda310a8f5cb752b1a47ac1b0836506c62bf43ee9265170547ae5c08b7f16fa1c3c5ba958d28ba28bcad28b8b11f23a245bc845b16fe1c3c531959d03e647ac3b380d101861b04361928916f5569653f8a2f0d8e1d9c4618ea503e61104ace8b78a8bb26b48239088939f2dd41e3900d07b224145c588ff171a016c5bc958d16b20d848358b7d0412567422095a508ae4b0c22c8de725da0ef409189cf033a569c1b0925328b9569ea1a85d90e66297e33f8782939f10fc1128323050a50c452f8087264e273aad2c8b7116a2dfc5c39695001d56761b084c52b3201ac1798435086e22dc6f392ed02460672accc361063e0ef2ac6c49709162e3402d8b78aae3229cae74f5b86ba3d6a1fcc3f92ae156161e7968c83eb1d9c0fa8762aaff15ac0465017972a405c38c8005174955ee08a83cf1ca239748c143b5876a38c2abcc4e7292d4a3e82f8faf0ca6196404a928e9cdb19ac736851d1a1216fc7d753698a464da2abbd1f10d2d556e27d8070aaaf5294776555586ba0d7c046554b81f20f8c1c855479f2618faa9fc0f301191d0641f969c8e7f1cfc3a055338c0e42aaa98d6710721539e23b91b528b54d0e2e58752a46b36941c74f5b912e0d6c1af915309b60232271c01f09c6454a3a0c741010d08a645b923521be08a41b4c36901193d4e2e381ed010d37ae13c83e11eb527561f693428c3354f44ea8deb04861ec430c8d949bd72f3c2fb889506920db45c68f531852111ca7388192a621ec4116953314fe26bc6f5837aaa67230461455318c32228c4839530a9cf1eb43d79683151247142e288109ea7225441996a90f5a5a0c54491c50b8a3d4aa49c36d2a6617dc4ea94e7106a0b4444c8b8d116a0fac96194931ee64dac30c848d010e1ec49098f431b65539e16887ad29ce47149015533916a42ac76b907106d213f4046553186da10045c693f70fb222d4a498c1d13aa5b5c83851d9803e006cb2387aea10f421c06d4c8f991e2e922e4c01b1c7647642e4887aaa37529444d4b17962e22faa87c7850f1609aaa82c35b087953e638081c6a9cf2254a71c8110b8a20523e6c8690f9952a640888170b2615b2a52c6010bfe02326e5c6390c7e1c3c6e554a39132225425983f70972100c7e48438a927228c25984b91ee552461f38d62a913280c3084e419c8210e2a40c84b1a1151f642a91c8a2372e645f2911b16cd51de3a78086a8e71c4c775546f88720be40dc8070a8cf03d40465385a58610e2707c45b1c1d3dee1a393849dab491476a808c9d1f3a3c60d45738b26225c4648f7b0ae215cc04b801f050a0ef4474848b11713dee46480052d662422325c7ad07ca47f4127945f06b2481c1288d49026e0234323864b1d26139446488071ef54926924922ca8bf0d641f29207012607ac1428d5ca8a713f43d854438f621ebc2ce91faa85723f46054cdb8c06336aa14c8b505a25722a09c6c7162e26fa9f5cbaf1f122f0a83dc78f20f54fa62fd85f91b1602329f2c1df038d4f5e28b84f50a79080e39e8202a7a7148c9d7c6530e72471e32b91c70ca54c268cc9308a6a3077c3c152a78f5e1eb4128850500e11bee07f86fb0c5133a644d8ae919d149fe5b9884f16d946be04382832a1d444e993880f002615740434301860209526f7d0c72d7133a66f78ce8954f22645534ec3a68214940438455091e064c74a4ea18082095c04783f31d424ebc8898f2d1d8622d4a93835b19ae28241c88301018e4a9c4244f2d8b2642e49a84ec380823a849d79113120e23f412b808f1e5a1674761889906be3d740464ec3906a01bc0368cbf275e20648dc933301aa040c0638ec310021f1428491af17a62f7c5de8be117aa2ea445f8f118e263c428d7ccbf235e17943088a03140e33e453f93c5117e2f346048bb90e263e228d7cbfd17e62ffc8d78edb17c53cb60208ea1275e095c04783f324fe4f4c1c78f2d060221229e9c35f011a040c035884909ee30da9e2c8bf1851444e47e94fb04ae023c08488b329be3b0c44d808d222615ac06d859f262249fa750c04104ae023c1f9881908d24b9484284550b263a8445994dd11361814b3294de9d4312bc98f845508820fcc451890711fa19ac7504ff78e262f52750ccbf1d5a40247fb8b7118522fbc6048bb928ae3a847284ff79d5a230453f8a79135a33e49fd8ff70a121f1442593c51d1a32927fbc6391fee54fa9e2cbf11d1a2fba714ca990d9a38a29e0c80111354e4e43487c4a6d7123c21b511790d221ac0434325a22e0c9499fc48f010d095e0208256a36f4d043e296212d813d6e678931e9e37309c5f6803d17f539ee3e38f4310f533a644c835d2682195a2efc6050c06023212bc8c911f2023c12b85df19d23d1c73d835906be02449a096c1012a431c53a4e7b9192226a71bc51d0cb533a61f988990c024a6c6e08f450205177e46488cb08d60fcc63285df01e633a41c7889b048217fc8db4ce998ca) (q (ReplayFast.packedGroup 6 0x50d411488b3218a20cc40c85fd0e621ae40d98169032914c61219482832b17f439886b9000a3d1c0ca84150cd2194c3c1853127ba0f1c1ff940128121814a668bce8c0b18147b2c7e316f1181602d82cd96ea1f6c5ce41958cca19520b4c3631ec9005e30280170ad2200c0b4819483ff577c5ad4169802e200c3028837286a43140ff87370f8e087c3d887c50a5214ac3c140178c0a20dc11488b3059a05a430288692c36005a166c2cd28192cbe59780168c0b44e43024ed58bee22cc2b584fd23d9181641b94350c0a02349229529116615ac76a51b7a3b63092302c837286a1814a5a88b3218a063c48386bd100608a40c794350c0a1ae439b87310e1a46da8edcba1184e2f2c8ed8bb6a3872ef45c98be128ba470a946cb9517e22eac5df91db88fa470e2239672a36f021c0028605019e226cb5c91e506be1424a049425287a403468bc5e31a2e227a76ad22f28192cbe962940c845308a476a938e84532cbc8dc87370e6643140c88837286a021c8db856b106a4b0c11451b7916646dc9ed86bca37300144198908a36f54049978cba9dab43140c888b3106e17dc95686bd0ad632561b48ed6965f43140c88b2f2c7650a2597c8b3218a064466d8369106e20cc76a8b2f011a42140e1860519292cbe76a88b727c615a435f81b9033201c4597808ca1c7178c6b650698bc64a321b4c36706d1416627b96b494bf082452f4e2b810e21a405248e189063f3c47045a795ae392c3b387630a9a07e42d3897513d6144239aca670e6a33e48f34df585da40826d1c2571abd06ae0d581b10ecd29d61ad8ed693bb03f4a1149298d8e51ca3d3c719140634045038cf91ada28b477f8f3f23ce1e9a3a4c34712211aae00f852323590eee99484950f9637bc1dd93148c0711a4262453b83de528229cc51d1c76529406044658bee4ab4313862926ee13fc43a425994f616e4025969a81230244084c6771b29040e5d790e3175504062fb84650d7e4fd408040c1a0b23422048d0d50121026e1f78d208123100448380c101225acc00281091206040c690809a82070d94999409b84b2026c0819299179a2dc46fa8bb88207040cad944658c0a007404a96f081835acc06080050a72241c2324539803e4d0487d96bf0f9609e453a44659206001406096b30122042428b8464820739c4081809a88cb4f443e587c504f2212c738825901362c8c081929917be2f34aee8ba282074f449c487872936040c2238b991c9e2e52081cb5f1722531c9da89dc81835acc002808d0e9209cc62287c710f60c84200846481235acc0028cff07f6030404890c72d8214cc28b937101190246060810312060014b59890707f6042429d86b72622024400f86030d7e225c55c91bb284211042cd91b70135040eb59800523b614e40368103012114ee06096b3000a59c40488539000a5acc06096710122180c48389030a761aac6d18f5c8123024461e808c8a7759c406089072d660fec00281091206007c30186b5112e2ae48dd91c308820254b67809a8a7300142af91da8183241c1af801b2bda5acc48193d107f60014084853b23720304974853917c2308c6058bcf182a2eec6148787069e34847278bf08a735accaf6801b06be14ec8dc80c125d20fec0028109120624a429c8bc917862f145e694c7109e320c38c8d21177d24a61fd890317723d9c5da8baf1762213c6908bab21c6320a29cd6b32bda006c1af853b2372030497480d50a7208b4056890327a20fec3db800502121a1c6908e11147e281c4d68e2b12524a645b88df5a75637d2494ca8b1f22351c23e93d1271222fca7094fd0f0e213c556952d08221ea415c8f5f0bc600ac51b8b6120d224a2715c47d18be01a487795e71c7e2faa708ca7f151a533c62f93ab21de3874653453b92060014b5983fb02121104257931f1a42026e9e8853b1846302c5e78c151e122eec61491cd013514ee9e8853b299e2a3454589ad1a8e4fec9ec929916e22ee46fad4331c222fba29dd3ab118229e467c853b0e32329cb478bc28a772eac5f58bbf29c2213c6f14539abda5acc67f890310824f441fd800502124eb491e839308824ba406a9671038201c448393651bea12bc25e85330a76348429c8e2b2bde1c349d581f11182021c53f855b140e16842e686c11096128caa88719175611f45df55ef908257bca678549151a2a2c54885a1140e351c51986c109464f643b38bdf16e244545f74e2b97c2302c5f88e2b185157bea678a8b1a8e3e449ec96e3109e3082af6c3fb00de092caf6835f25ca4eb2af6c06b00de040c67555a786ba569a61ec3fb1879476eaf691db0f8557b62e2887b2c56024ca774e998ed63a6472855eb887a437c16a432986520a2232cc08702521962001c403000557a623e916aa3e747cc34b52a3887e4a8c21b55e391324ccaaefc05b16bd56feadf8c04aba721b44378086ab9f0d1c05555bfab7e2f6aae4c2151c094fce06a93f2a2cb5abc2f29164ab7f2db45fc96af173d4d5e5b58bf718064d5c5ce55b184e6333a53ad5b110f6025453a55b1a67a54aaad3c35906be4d048d65447916a511a95fc551257d4f364b3814ca053021c0938495205131b69e68c6c9fef3fdc5e955a597ee17945ec558d975617ac5d6546f97e217ac5ff545da8b62f82944ca0f0065034e069808c826b2e9c09a8bbc825b) (ReplayFast.packedGroup 6 0x2b5433e8cbf2012323c9c2816982d20b8a56ac8a3098212e448394f8958319dc281953d21aa17d44e2c04d214522be1a383c92d1918de00f85268273488c09c45cd849208aa079c8fd01e50d7e5748f6b01190c9606a899281e70d7c1ad8835287647fc45a8833004220dc8628819138a0fdcac89233072203cc43a8907011a10f421c880b100a11dc1928cbf24660d6ca75952709c252943a890090b9a173c4578c1d17764f145c68b7317e2098c1e78636915f402465f80f5279e306c5ef8c0917de2dc4546965b222a369a1afc35f0c970fdc6ba435f8c960d741af808d098e0d641a2883300421e644578ad518522c545e68c1b17be2ff45dc88550bca241c62f8cbf18122a345458a912026281c4be8a1314661a5c34a87630c22183c3c880b10af240ea457c8350c960d64419802110320fdc4838cbf117e29fc4578ac09a272e043898b7e9583281c49f8c1d17c2184406a937b2a0d192e4198021106e431441a881929d60fdc8fd87ab25ca4bac4838391197e0354079864b05c622fc53f8a07115e24fc8af48af9a4205a2171cc29179a306c5c58b7128ae2ee41a7965b2b09089e6148bcd17722fbc5c5957b16e105a665f90091d5a03d4a61924d28b903d69e78cbf1a25008641b8005045205a400a80f5044e0b8c010422781ea0054459954f07ee47f4560808c81eb05a48dc4055a39a302a00ac837002a4ab42fb8055116603d4457889a81eb20dc11480151daa4ab42fb90c5011a03d46bd40cf9166033c797401580aa20cc0b482291032089c7738015184a2f2c6038ba117ba2dbc22383490daa0394ad68b0117da0f541e58b89176e30ae0a88cf6802b00144198229002a500440c8833000a08a40b48ee700aa30ac00a81ff116641cca638bbd17222d7c45f80e514fe281c6f886170bc24182839c00502d2005474450619d0641ca7b1c6d51be107fea0082b303fe3a245d342b3979e2f845b98b8d174a0f5407282b283ff3a24a1281ff298e2e4470e80e514fe3aee50389af0c2e41847bd4015906600140b480551b2a20dc1148f6310323b9c61594fb002a2b04843866b23b63aec1d6c25b07593aee61493ab28ae23747339444875b0eb45e791cd17c22dcc5d295ad17e10eb61d686d529c21c648e143ad917e29fc7328ebb202e1c640818bbf16c611f41e583ac9d7722fc5418a3314f233e453f91c3251a3aec7dc51db800a20cc02a883704523d8c0b488191dce30aca7d80151582421c862818b11661f1c3e5884b100614ac96594df01b61afc360870d191e23645468a8b140e351c45f95f6a10f09e4b004c2b97862e6460495bb16ce2f5494a844701ca29fc15989af078e0f541e593f911462e045d7822d187e14cc6154ee7844e08a477390d5000a50227b1c8b30ad221a48fa8f429dcf089c02a88331dce3d8cb308c249ec700147b19661184d3d8e40c8833045205a4ad78a7919f20a343db966117962b047b18f89176e022ca7d96011c553d8e002870d274217f44778f3da9f638aa773d6611741089e002816910663b9a02ac005106605a47738005106605a411488b3106e431479e8f632d6601545ee8c25184e2f2c60c8c0728122e842fe88550daa111c746927d1bc60ffc3868477176e21dc835957526aa089c0464f63a55a03ecae84f3d9e7a00144198169045222cc41b88192d6601545ee8c25184e2f2c60c8c0728122e845b785fd10aa1b5407284471d1a49f46f188790e1a11dc5db83c72aea52f279ec837255a17dc002883302d2386c4844f2f9d0602320b4d13902d126cea1a88b3210d0b8e76a85f711662ba47a3808c84c3042c508416984c20f1c0b48907002e08a44d98c1905c62e843dfc7d90f7d26ce13083c702d2005c4198229218a20643eb8bc717b2306c5f485e30fc62e148fc8c35252a0f641038a7f16d6281c4d6867f142233cc08580d50c7e184c28484e7144109860b48907002e3d8c1308fef17d9098640c8833218a067c0028229120e005c0b489b3007220dca1a875d106a178c7978c25184e2b445a68bcb18320b8c42a8ba125ca098479e88d915162a3c6a38ecb025e447c63a89a713fa476c4e385d4a3b7222c3ec833a9e7b2d345688005184e1c34396872b248a3c5c4f18a7919f2317c5db835907be4cba130c26104ce2e245db824f27713cbe1d2889f14d234046b08a6719f2351c2f180391ada1f5c5e38c1b168a453c097911f15be413479e4169906e50d445990c50bfa535c39881690d7215ac0c7c18f011926ce00b8907136630646a680171066306c114890718322064460930b0fc62e141f991f89367005c4838f63120e08a48f68005120e4a6440c8833000a08a448392e9218a476c41b9435116620d442a89b311b62a2c6a387d711824a542208ba106b20f7c97591fd07223cbc079957f28c126ce4838005002e2064419868704521d749748855218a476c41b9435116620d423b848108fe1f5c5888b4d262229e467c88d90e1a49144d989490c620b8c5d0835907be4b94997d1fd2a7e0e424d9c837286a215448388d90e1a49144d987d917da2e240b483e710ee0232988cb4d15a22c440cf812f223e4a548268ba12ad22fb42f189c6a5d31f5c61251dba3da476c94cc7d7184d476e3eb8bb7069e11f48ed51ed8fae2f2a8edc7d72cea309a0cac7e3024505a64838017106e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22546088c2f06d620a45568bb7236e4d746ee86c1200a13fc33886268743235410c8409112e22543f387bf17da0e8438693a10e4619c45fd90e522ba550c3728c2f06d613fc27a87c328aa4fbc35b8ddd0a6e53146e18fc88f7f225432f90e5185e374475a90c72d810e863f388d5112a391c5468a8b135a0e845db8cb721ca140c6b786792b461ec494f862d1daa093c12480ff0716013404680710f7e316460c4ed59a8e1f9c10c840917424d4c1a488a917f617ac31c8509281244f461f8c18996f30bc1b58aad87ce2ae21d0ce4715163e446a38a8d1cca213c3f3821908122b445888b4d069e0e845fd88a9184a4d4c40e8ed518223bac88f88c10f0e2ab465b844b12fa0ae42be95489dab225487285030cf21ec45b7824f022a53545c482911e150e861cc8e47151a18c446a8409112a1a1c1d08c1121ca19e47c743a18bd60d3c8b1421995a22c445a68895179622ac45888b5116e30946138c1f17f6213c40e83a11daa2fb42f5800f0e462a345458d471f223d5c5db8ee721ca304477588c10f0e2ab465b86d10d9e0b844be8553126e0d4c10c89129eaf2f2c1d08ed51eae22548728c311e4e0daa7abcbcb116a307c45b8bfb1162309c5f6800f151622ac6128ee79a8e20745fd8671137e301a76ac3a11796197c44a90e51da914c67cd8689117d0e865e588b717f622d460f88b1184e22ac6128bdd25ce3acc2f28a7f150229e4521877b19f2003c5f68ee71c8e01a43868713180e14c45db88b5183e22c4613889518ba199460c86530f1a14244a883a11b1114c64558c25116a307c40e88b1184e213c44b889518ba199460c86550ca65a643ec81330a3214541588b89010e14c40984f2f8cd241fa773cbcb116a307c45b8bfb1162309c4558c2525ce3acc53c8cf9001e2fb476ac8b1115630c428e8c25116a307c40e8c27109e22dc5fd88952d82431c62e8929180d3a9e082889a8c9f18243274e9b800a44ea747c0052bad38ce00292a09a3f03dc44d47bf8fae1efa68ac1e91ead3246aaa964c90bb1e3442e4c8f90ce0292636c3631a29091e0c982469893177ca0a45cd86ba173261ec35d18792cce1ac954a91cf17fc9e948778bee47da2fdcea706d115ce1ac921e8953219c8674365a69a03da082c5f906c903de1b18104811b03dc046418d831a02320c3c1870119064e0c9808c826304c404640ed81da0232078c0f1011903be077808c8333066404640c5818a0232068c0d10119032e065808c818f031c04643658bf60232061c0c3011904161b2808c819b033404640ad815a023200ec01d0209041e00e8106833b00740ce401b8036067209bc01b026d04f600d813c8113180404488e71d250226599808906b20efc099860110ee3a4c4568087259a191c919808d1892145498784f70cca13942b987ac811312a40444c4986b2093c13a923d18da0efa599c0970c8e48cc1ac8d25026248f4046824f19560a12323c3590c02487c0958e5f0952129c9a3933d262a47f41428e330119180644c8601092e0efa300d4a50c02226444a80050266191c2508ecd044a4a947cb46478c8e52942fa812b2466178459995d916be2e445de80e51bda17d45de800517821b343618bcd11ee2f0a599c133025647542fa8895092e23cc97a8c3515e20d243eb8bd9132223e49854af18fae2daa323c647294a17d40959233114604cc2ff8601113222545b78bdd17422bc45e580e5000a2fec47c8497184a4a1459983d517112bc6002839909422bc49514ac18bb6146429e42a1915a025c0498753054118664198c1b01e620cc97442e380963122079c0211066206407980f50c322b0448382e2915f2e545f188af16c5313e5fe8c090e1e2fba171c40111fa0b8a4bdc1f912f627a2171ccbf05c65a1c45f895b14f22dac5b28b6316e633e4a3e42e3a01232fc756813f189e22fc53c8cf905c62f8473c8bd8989f57dc6428e8e85c7402453f82e3140e4454b6d4ae9a0263a3a560cd2301e91d7e9d38bde8c3303d49f4953c837b2e5c02d8bc0836706f40d9942881eb2b0407a883311fa03cc41b90c5106a1864a0088b507d6122cab092c303665664262461982d2008407988190c322e5c87c8b93245a29e467c88d90e263a6a30cc16901ea23f407980211032416c30c875f2b4a2fdc9168a7f140e241c9ab475f804220cc02d875f0bc217947728bc08ebf21541f5875e915f0394924475f9a4238548048cbf249a236230cc0f520b623f40798835284a22d41f595611ac6348400841ff81aa2a620b4c0f511fa03cc5d2802117fe20cc40c81691aea524c30c416998522f84366905b07d634846278daa81eb20cc01088fd01e620640b488af15821d7c40c802101e620cc47e8169115e241c07a8e890cd6348486a84b303fe12e47b994a5191d1d7e60e8ba517fe2e345dd8be10d9a0d1c1e488bf0ebe3242457cc291746306c5dc8b8b2cb622ba171ca79150633e451987671a3d05a686a80f308ee0b8c5748ac111fa008441988191daa19f4335816895d320d445a92c31ee62ba444d4ed585c62b0423b88fd01e6323a0b4c16927ed323e4198819114612e44838e8903fe3dcc76b8ae9a4ca0da2171cac108ee23f40798021218a20d4419881921aa0b8c4838d21294a3a2425c8f7303ff07fc5e142e3a1aa473c44c88950c0e41c427b808d01a2) (ReplayFast.packedGroup 6 0x4b9c45f8a7913c2339c53f89ad140e2f741c58bfb17da17ac10c8ad116222d341d0822b05222edc3c987950f361c8439287f5174230dc27393748feb1e543c98ce7088e1fd40bf8b2a8f3717ac5688b11169a225c55286970d2a2dbc0be817f0aa25beca8e8b2a874302a461388a5184a22b460f881d0a5a001497388bf14f227846738a7f135e2f745fd8bed0bd608645688b11169a225c5c483a1174256b42238b6f0f3637a434b86952ace05fc0bd85530a9e11dc89583c707922edc6f383bf29d2316697a80a48f3700145fd870f2c650e860548c27114a30944568c1f0a5a00149738bdd07162fec5f685eb07423c1c273879b0f590e861c580a9184e229445696eb130e14b410c83f523fa0e824c3c89509ee3d721d0c7b7114a30944568c1f103a001497388bf150628cc53c89e115021dec5ee8bfb17da17ac5688b11169a02b447f8c070e1e39641d094131bd2220c51b87950ff11e6e0548c27114a30944568c1f0a5a00149738bdd07162fec5f685eb1e0e139cad187b1108e16648c488ff0d0914b61c580a9184e22944568219081222543cd8c192dd614b49a985031ade568c3d88f5d289e0924046862c8a5b1e6c60c852d176e0e2c0548c27000a2fec5f689872c651fd64f08ce728ca1fd434d4b2b869e244c487894326fa409a4c3ca7f135a225401995cd16dd1e6e1c580a9184e00145fd8bed0bd6229461288ad183e207410c840915a22c445a68895109a1f643c68b8921ca140c33887b1180e4014127870f206a29e49a9452d87162fb40548c27114a22b40028bfb0432102444a96eb155a43942818d6f26da19e4ad187b11eba211ca278c07009a166431685410a120e849a9824901190e8638785eb1da10e2e5f680a9184e229461288ad183e20740028219182230bc1b58787052214b40028bfb0bd6229461288ad183e207410c8409112e22541a78e4912fa1b048028a7f0ce24d4c31384ff1bb90a465fd8bed0bd64b9c1158e73176d08ae5ee8ab9078e0fb41f08b6f16562e82054c21907422f740548c11185e0dac1158bed0a5a178c1a7847d05222fec45988a9183e309442787870822236a148d22721b21e1c3cd8a8b183e351c453922d184908ae44a851d1a123104667880710962edc12d8c07069e11f462f89db151a2a447328a331e16042c6ab865b16de1c346f781431a4e35543b340a987422f7446a821901522e243ec8c1904560a4445388a90e82307c5fd838d109e01b41c58bb708fa317c5468e65130e2fb428e91ad0f9647f412d8fba930f213c62f8a8d135a225c3918aa525d62dba403c8950a3a19949d7438b8e820e341ef93e723fa54fc27b88c90f590a4646a80a917121f6460c83a104562f7410c8897184a0a444598bfb25ce201c5db838b17da0f7c8fe898710961f14856851b0a2e02949959092930f1794404d24d2391201e5ee85e5184a201c425887f1a124d745f64807a49a317a3e1c2510a024baa148cc2511aa02a45c487d918320e841158bdd043210245688b11169a307c45c96eb109e20743e18bb7069e11f462f9551151a2a2c3608e652186351c7de89e30882201cb60851d17da178c2088795121a045c78582912305201e44b8095012e3d0c86392131e421ada3e1c219183e213c40e8409112e0f7c3e183c11a660a0423b932b092a029446d95510b962a2c36086b71a8e4f2498c8fbc8f87225c1ef944304a2307c46a810b0f862fb41da8c07286a5314403851b010e4caca744807a98a1f14b608def0b7e1adc52f80108f87147462d87ca871714743e58d09065638ec44b88951c5620040998e770f5e1eb432d83bf071613dc0f480d28457501c10c40a987422f7410c840915a22c445a688970152306442a87c3114e22cc6128bfb25ce17940538ba104560d242238a7f1506378c746927d12fa2edc39384770f1e1e441f39185077e243c08591428f87029c60c8c1f0f1a215410c840915a22c445a68ba106921f0c6129353103a111c53f8a8114f23abc4be877b19f20ae48758f9b22aa557c2d791848f8722a45fd85e520a624146e340a9851a1e641d08bdd11aa08642048ad11622225c44a87b701521f2c3e28c3f04b609dc4258bb718be0d3c23e8a8d1516276c7328d47078e3c2c94d810b0456307ca9593532186196c4548bed17f6489c08b8795121a14de52287e48457229c4598c2525ce50e2054c3a117ba086420488970152229c45994fb045630945fd92e7155a2edc23e853725362e84a1c84472bd229fc53c8c07135e33e471190d91f122dbc5f6870d0cd2489498e453791aa14dc1ff8b6e8a6f102455688b3027e14747c740a98f6e0a343cc83a117ba08645688b11183e213c28e87e517da29142f180a90a5b2ab45db40a9930e145c28d828d069e11f462f8a8d1cca430c4be8795121a02a405683c72596090c139852d055502a63db88d50152276c43d830704d508ae44b824304e61ebc404822a874322541d08c1f0a6e2fb432f90e5185e107475a8d0903da4c9a29bc3a1183e22cc5fd88a7184a235410c8409112a18c429b90e50a0619e433887b11f1e40143e18c1928fa1f645458b891a8e093ca1c47c39ade20048628807112a43943388503112e3d746c987c7215a3a2413f8e2b01fe1efe01f818701a514de1d08c1f11662fec39188a7184a235410c8409112e)) (q (ReplayFast.packedGroup 6 0x43bc3ae95e725723b9c5f54e7791aa213c0848b87009a39dc3ef8a6c9cef1d7473b9450a597235493f83f711461d744278903184219ac33b8beb21de579c95c8a2f145a281c6a394d12af2387295cc71923261d9c440911514fe3872952c84f17f14a8e06a835b2a754a86b288c1ca537514494d88fd2ca14a6e47e8c1ca51f23f4611528dacb6306a934cbaf1816329c62f526588f2230c220944d285d48f63d68469218948e6a9f80d2992f325c86f86b90d7a170c0434c97832e325a882c84f156940ae22691052055489646c884b1b25488e7eb8434a27f22c4af54aa99b3629a4638439387260944554862b072213f4aaa4393872644fc1cb472581d6001cb5247218e421c944a145bb8a0619dc2a385430b762caa90fd2191e1547fe1b49290a37b0d648de513fa27e5552238cf3508e21bfc79a82f104a247fc1ca8afd2aa947fe79a82510dfe0bc431287b2a3f71b1caa051f9916210fa849c8b7087d355e6ab866d212547de0e08434a3eb542c4be51ed81a2226a8edc32d2881470e44d8ae1154e031c9829204a373597c5ad83cf171d46de5b280e517a5462651b8642a2db11e446a915694a329448e451638d8e17aca0987f11c91457e7e4862aa2bb05dc14b4b538e7a2d4a3a6c3e3216505c6078817083571c3c3638a6914ce29c46a3896f1466230c17681aa88271d34a3b41ab942617ac31e81ab0ece56e450b8697039602dc6ff841326b53f4e3688fd298c322dc0cb8c60a2871d1c3a18086a277399c697512b9d1211e2659c3511965433e62286572127194c0948dee988b3114a5250878e5a49a2839c493092a021a830c3592b0540d69958572a04f11541ad845f07be122c6b183bd202610d4191822519b22822809d01303ca006a809c0c903ca06727ddc65d0a4a194a678ccf107793d5e6a3925c9ce70f341a381d88c1b1e9430644898a12464223cc90711fa2f3c7398903179a11e47ab8e17117e2a0c5198a7f09122e9c82d8b5f177a2f0c6c3866b27862efa7abc9032c922f342448ba720b62d7c7398bbd08f22cb457989071786361c3358bbf276a26ec38c924d141e28b446f91e7249e43244934489a1aa1224a138bbf1ce62ef423c890311fa241c5e68bcf178643c45078d47137657ea244d0d507321224790c66b0a3a241c9478d9500993b9e6908e6d0802013276ac9bb14593b469f490e49ce704242448e73120e43540268e778cee140c2a185470a362caa739c109178a1f7c5bc4d5587ca0d6413f83bd19a2353e0f5813688f3241c23c4d459e8e02323fec67b1c4d11e63fe8d45178611e45de86c7178217dc5bc8479177a1b0470d87df1789351623c81091779349e10f825288f3182423c875d1206531a66fc5fd018132de1b29332929703dc99940638c26018c0a549018e56353a244c94b177a5acc5e08901091132166f98c8528f912264838bc709121004b49448992962ef42448b5f17865acc5e08bc711fa34845e78bbf20124424a3e49018d9a1b0c4808bcc98b708b47bd4b2b912635ba4a5cbc702125a4a244c48908f1217638786cd118a3bc2244cbc720862ef4b5996491782215438988d9151a2a2c5038d471426240c2448bcc8ffb240c5e647f58dde4ef23cdccf91e7d1a4e13c836507891876aaa83948a5b15848a944e9977a385c9164489956617943618611118606b430788bf0b122cb41768dff13e625b434a84cb1d6602062f286970d2a43f40c080810aad11e64838bc2884b1874124810487431cf4094843a81c71b7c0718dec871709fc01f4335913e29a46a386dd2b1641a2021c70d0ca2010a16dc71f039e1d9a115c71f247108661a680df06fd05ee4c7826a81531f745d840a78152309c11580a702f60864969836a85234a548b695668433225406e417b912a30bc06ec65f21c9029e11580a9184e229461288ad183e20740028bfb04322b445888b4d17ba4b9c2f288bf150229e43bd89e1014e37a406e8c19109a5a6206ecc1f17ba17944f086950aa2153c2a9869702fe05f45a68b1115a237a43bd8c25103a0374489904512860b6c224833510a6252c65c822d19be304206ecb4d16222b445ee85e50f2a520481a40a78152309c4528c25115a307c40e800525ce22fc53c89e119ce2a043bd8a7f140e2f741158bfb04322b445888b4d014e0e2c06e83550f2a0ae43fc87fd10a61a4c1d040dd8ef6309c0028bfb114a30944568c1f103a2b445888b4d01ba48240bf817b08460ad415b84e90e220a42211c7fb0ffa214c4288d4481bb309c4528c25115a307c0028bfb15a22c445a685530a9e1a4c06e946508462e842448bb7069e11e41d0c42508920e82244c8e525710e862a9854f0846154495f8489089652da06ec5510aa60ad415b8c51257e243c06e8a988717029c0548c27000a2fec11587150523201c60340a78152309c4528c25115a307c40e800525ce22fc540877b14fe281c5ee8bfb043210245688b11169a3064617884d0fa21f6442e8f9b2d322e2434982b505720adc14881db014e502a148c54f0aa6179462892bf13ca243c06e84f10c2908ae0548c27114a30944568c1f103a00145fd821915a22c445a68bed0bd614b497388bf14fe2a0453c877b04563064426878d10ba3e6cb4c897d206a154c15c82b706ae1c9462a422b8152309c4528c25115a307c40e852d000a) (ReplayFast.packedGroup 6 0x25545bd4e0991b205a2650c16915aa4f4473b9009197e3bac6544c21ad6640249e88cbf29ea584256ac169120603d486a8ad507ee34848fe8e091d5a30844838cbf201245545468a8b135a351c650835928be409c90390310216525431e926517dd32868048cbf1d5a32848aa8a8d151626b46a38eb3295a2ed2610cad507ee34847048ead23fa240c07a81691cee241c4518c21197e40248d688d90a1214ac5468a8b292e26b46a38639117e2fba704cad507ee47f4690890301ea43540b48e772d664e3c48388a308f230848d685090a56525c5918e0917722f7c5b88bef181204541da4e099a26382476d8b7b16c2516c73e8ba89c132ebc5c08b67069e11f470883cf2c6d344e5d5949d08fa5542610d28f07ee510c128914b0f5a0e2c2cc884695ab382448180f521aa01340b48d13234e30844838cbf15a938567d88bda95ab39dc8048ad511b1344e4818ca11206241c65f80f521aa05a473b8ad511b2344c15987130fb22fda56aca8d1516281c6a38eb32b7d03d607a8ad51c134e3c9a04ad595aa03d61fb91fd1c2a03d43d787ad04a2140427b8f5b25ca38240384e1587ee47f494788a322ae46b428b852b1c2a1eb28abd28f07ee510c12889071146452c3d6838b0a5e4e4c449514b87ee47f428084f725ca01c4a9f91bc95ab4d1c86a8ad507d614e4483912b116a358c8a58011106a558256ad0d512063c848ab8479116a452ca9990c520e246b427b852b192a063445194a315a94d1e07a914b116a4d068ab84789e1f31e49164c2197fa2fbc610800f151a281c4d695f728fe3f0c65f84e70a123c3a8a5c7af22961eb299ecbf90d9a2f6a99dc021015e4c72999c5dd0a02151a657ccaf17a1474ea79880ea2972a2428084f70eb543b672584e70ec643b456b4dbb952228cc54689ad140e392c6b091d30a9a44348a5903e8c77229cb5488332d061eb48e2850109ee025c23a875a82d3240c6dd81a902d21ebc11687ad09ee14044838423171a30a402a863b174a2a2486a8b7307aa00b423c938f116a1d6a31dcdbb035205a43d684f70f5e5554124863b263b22cc2ef889a8c77241c6dd842317c205a43d684f70a021ebc1288071049254fcaaa8c2900aa139c49f860f140e29fc4618441289905a64838dbb0352108c605881902d220cc01090d51852015449f804d169e39b453f8a8317e2402450389ad146618ea987c36911354a6e42e8bfe9b7736ec60a528f86b25444aaa525b8b2e14fa8b1d2811fc5352e1fb84951a9640c48b14d4b86b20fdc1e09207043e352a8b1c13719210e4e07e8392a08f36cc23c4e15906a43149728e09aa7e51326d9c4471335367606a91bc92473a945d247f387ca0d646aa91c28fe3079c00d475b902220542e2856c8e375964606449d886e127c24e80868d93025c049875a856759bc60141a99206241c1598ba5035229e461186c9171a1c6c6ef92d708462eec60a8091068e1e1ca3789508e371b245c682b3174a06a453f8a0700aa59846918daa8d930acc5d281a914fe281c3ef8c150846015486a8dab0fb23b9c60e4423a1aa0eb2159c2b3171a3674b3f84230cee248c1d6442385662e346d982b32cfe01340d48a83146629fc4d68a07084624fc8d38bf11206241c6148ff11816402431dd3a5194a139c31d442387ee59fc5b98cdf17e23c243648903056601340d48a7f135a281c70a93a509ce1eb4ad188470b320e2c2a08bbb0a123822159c8eb07f634840488bff182a2fc467f950d1206598433e8be118522dcc42e8c0a8353241c0d48be121aa0acc1d6cd75080201342dd42b3920630a46058c151de22ffc0488dba8353308c4838903035107e690e860e8353302c9158c2882db241c0b6930f1cee23f45f8416d91fa39dc425929b263a22ec0b68d9317764ff456c8c2303f24c3c3db84011aea3c2402a93c517c229fc8b18a0717fe38fc9c7809101aa1f1c73790d5075905b698e81a902da07e647e8ca6835339dc47e93fc82db39dc94d930f263a05b494788bb1096214c42888251e1223f458c8b5500aa4f145f08a7f15063c1c50389ad1466139c71f8423271e18ec38d893912f20e2c2e7876d035207e409f82b31a9214bc3e2438b87d6496c99d851720e603dca7483bd077e0e2c043463b87d61d8c2e7925b2676142428b90730c7603dc8234423a67a220c72c416da63a22ec987929b1cee212c999800518462eec211816d1b7629b2211c00515b22c6434391031e1201549c793c517c211e49fb8a7f15020d3cb3f8a07135a1dec4be8b731c7e106c3ca87f10fe603642115333a63a4a6c73b933d26824ccc947534191fa2eea99ec8fd17fd4cce47e85eb0f6e2b648b1416d82da1f1a995c8b1012e024c3a98cb085b30b6498f46c9800a1b2298ec90326393be677c8ad682db19dc872850302da041298ece7711fa30a28b1c70f137e458ca098a7f06a60d444d68a370c714c663d8821f20e14c56690931187d6100c790530f9096342494d530ba5623ad2982c78d1c914b362f2913ca28f280c4b79146a597493486c4e77a596228c2018e76a5971a0c73bc84f1cee241c6024e7791aa213c4818c2110ae21643ae92cb21ee39dc5168a2b1a8e33e47ea896310fe22fc94a88c11f561b6423c8441116e31dc7e68bb507d649d46b18011266d39dea28884f1206308446a927f1cee))) (q (q (ReplayFast.packedGroup 6 0x4f642fb9181019e2ec423e800d2086377c860913b17cd314e21180ea9297351c94a88191b36111c60087af0f5a410c11684fd16ce3b4c1ea83cb1702252c5d740eb9b36351c223834906da241c0758a9b1476300494a88190f5e08b41c090d5193d03ae4838add11aa351c5ea94751a8e111c46186c1252a20647ea86d9156e5acc3d18d9b06920db42048bd70f5e08b476983812822258c8c09425123a090c4ac8cb7015a03ac1e58ba895bb351c22388bb11862b164838cbe8f47014c027807500ee014403987a3294e2a6e6a394748f47351c94a87a3166228f640c8d6e8f47351c75286d5167a1e8c4c1c90716991e8e3668b390daa2cf46cd84470692264458e87a30bc6182c59a837d147a0f3459447a3958a0d2422386cd1a8e4a5440c86c11b36340450b898301be0e0411687a31682427c3da49838692285c6a39295167201d4039804f1392260c4b8899903061fbca3249838692285c590881915ba2a6c0288d9b088e260c5028ed3079a2ca462989130f2a1e445a48b45230203dc99a4c53898e1e3c07b9335168928163d18a04958b1b3402c9102936f001457f44cd899a436a38bc4f120ce144230fd4a5219510161ac8e5f158a41aa06cc005080a30549f0800502d20424002861f177605a42028c150d822b6458c8be12d664e3c3db8bcf1b2a0d3c86a8b73120630a44148907181622fc53f866b140e26b45f88f09274a38fc65281151c9e13ac06c87170c7e43cc86e492389ea389c31547559ed6023230fc61f000a05a4374ccb72d65187e00292d702d110163608005075a320461486e902d24b543bb81a90042357c3d6861f08091ba600283ad0dd2314ca1a8755116e0d8494c8c1d1b2630fc13c8edd077a0f1467b902d07da00423aac00518a61b945f086e9286a09346408c2718520eb44db86c11246139c3aa4923800a227c5348d011a8e185c9f9892298a732047f146e9800a314a1d6c005075a37e437488eb02d137e67ad962c8dd3001448489b70d820014a1a86e904a230a43d78819004206a46fc8c26875b00147358b7317762e941a39157208e1bbc1d68908a08f00145d28bbb068e39ac5b99157136e1b045f080e5208e32066408f5b2b45411e0028c2912124e3c8235157936e1b0400294350dd21b946149157120e309a8abc00517c203943438c71132237b45348441088e17846a38bcf14e63acc45f90ab18462064747514b8026021a735c0051cd63fc60b48c529cd7001486a8e6b139650d448449b7800a455c01089b70352309a4dbc005136e2e948a58e6b1fe1455e00289b7174a452c36087af049a3204a1a92ad185210147f88c26880b00145f087af045a2e943d6938f09ce11e40968447124629fc50389af274a4fe42028b72a29705a45c683d7184d26de1e3800522c6469c1278169184e452c8ab9085136d469ead48396a2c700148b18c2702d233fc3bb86212aa6357c75081a8a2c7070c8b1825100e2167c4db516383860f1c0029163071e0d643d78bbb00420bc4a2783d107a62e344e58b72a2c742149b787b4a2af0014972914b878e0e441cb8359049e2eec1e88b8c9fe300141ec83d716e62e3444e8fe3139650d27f1c00512113d6e64080050dd239ac3a08169171a2e9461383d7113e29a4680836d000a39ac9fb8c8108c61bbc273800517c2309c360860f1e1220fc45487af1cd649d417a8b8d1eb610f41b487db09b25ac460e4f5b990220fc7ed84f7033131262ef88b7189242a435e4f0186e23c02388c5d10e221d8a73ec8991d0a5292719c56b1eba38ca708c359276d382690182529bcb041432f93610d8a18ac6a9804d011a01c428a925a9abb1234a9085632b6d352e06d87530d69344e3d695a3108d33463c5835512a1326e1a28c9a9943247449b89731226132c4de4c839fe2230c61441c58bbe07140e093210ad6034a610d4e929b20efa591c8b70dca065c39b8de49247248c5e74955803e1d6a411c2ff038201c23f9c243049a01c40c7955c8d3f1a0c876452f9cee4f449c48c8316450dde1bb8b6917622a945f34227920e089a1c5c7d110524dfc45f422795aa240c1fb8d210d3e228c34182272d664744ae38ead07160d646a58d5d22c635621c5d009167e53240b495951ca2283c4d68d01151a193ca618f832545089e1fb88a30d06348434f8ad5120605a4947838b151a2a2c5038e65135a351c297884b10d2208c1139397275640240818829271e22fc23c94e10e322e045b383cf29a9089e54689ad07ee05a43f9938f11664c7423c889b250217843e582270a125aec31c88291a25208e83991b48fe732fc75681690fe60354a26844108aa3a3411347f3997e3ab45458d47151a281c30884a317be2f4c7788bd68a5f4a3c1fb88a30d06348448187c50f8e1424940953b263a03547569009197e18e43088bd087174a3c1fb88a30d06240c69081690fe6212c3e287c70a1214ac2979281071654ec98e91c301aa402465f88b511ba11e4a73847d13262eaa3f9ce0902d240249c788b308f21fcc62f81028d3f05a473b8ad512060fdc61090d5251e0134650938f08f2208c38693ab0d3e2a2c62f81031aaa46d49f68fe320e612bcb388cd10a360e3c92084ad1c5e1ada411c1691cee38245458ca90d3f3e446a393d11cee4e2441188bf0882579ca70944d19720354206869f0fbe) (ReplayFast.packedGroup 6 0x2d443f18b4d051a2c1400280d918de30f42fb80f4987b32545614b05960a204440a886923892c1645688b500aa2b0e02d8b2c953b240c866463bad5218eca5c957c9537240c5a64a6182664c9a4d9c4f50c551fbe7aa96b08ee3236c46c81db034e1a3c6288b3923922cd2347caff23922bea0d3c72b0e4e2f8a0b4c30b067504b65fe8fc317dd03667f887ef00aa309c06c8f250855036606c87ef00aa309c3ee87af1829036606c87ef0bbe05a45e781a7174a01fc5348447025a3fc48c088b31176015461396830ac624245308071031e1a3c4d986b918e22dcc1ff877119e5298602a8c27049a10aa4d9c055184e519c0768be113222dca347c055184e08146388b72834f3fc43f780d9230205a445980551176069c347824b2d06158c97280712a7e063c0e3820712111a3e06c87ef034e177c6e48ff107e6460445988bb00aa242453093312a42158c9728397297e54fc03841a79fe21fbc06c8169117609048c0955500aa24240d38a9b1539069e12091812aaa0fcc39b868f034e119c4d98041154d2a76a318fed26612a6e8c09555116615a439986b72c824f24b41940294c351e439b86b8933b08843d7495986b2483a475d5551bb905a60b487ef80421e8e60a805527c11a3e120926c82d305a41b395a1240635742478569266105a645d8055121222cc3d185df0d1e50d41b4819902d2567c64b47a388ae3a3a392c737091e4122347c56b23025124a1a45f187e628222c5c0211add06be03891991b0906a64c4950e80ab241c02a4169a4063a6a02ac0551b2a05a202ac67700a9069e45985f7248a1ad4aaa85631bb90156481805518521a0c5b9866b1e122f8460581a7182a06a45d28f63140e29fc77741a982d2240c02a8c2916e63c245f88be1181606a441488bf14fe281c4d6860f0c22139c06a8c3d035e32dc75094fb194a38ac80488b30bbe38cca1b41af97e22f84b59929a834f05a44818c29034e23ac5d241a7917619dc335868317c201547848bf116e656b46d58bcf1406281c9c7896f13c229fc5ff90090d2e4f146418ca502ee110499b88b527f9060e33a86692a3d047e33f816e817b00fc043407f8a961e8c4e48d9b1a8e111c1a4929511863ef44b188190b1620a403f8609023e1b440c18ed30702009c48e893b12b2267439283d90179060e08f89c91a8e111c2a589571f7a258c46192950b161e8c36880291276267454d868f130a0d241b68409142e281414687e32811047e03f86091a8e111c4ab88c3252a162c4b187a31b360db40d381af0052060c14683d71d12047c3ae91608307069c0d78d47252a20a422388c312c63ef44e48182834f351c2a59295103220a403f80bd9ade304203fcd470f46152c0d38ad112ae2f744f1899512da497461385f1088e230c94a89c91b360d2402c80bd0702182c06f807f142e1fbc21041a78be2351c4ab92951052258c2238fbd118627240d78a6117c201640c1c0bd034e519454d82111432266205ec0291a8e4a5441484471186162c4b18fbd0f4627241a4891d1276377c4b98985133a285c11e8a9b017a060a530c1af0052351c94a8829088e230c2c589631f7a1e8c4e48d9b069249744f1893b12da26544c28a9b00fe0df41eb823d000e060e10894b080ff351c92e844711864a544e483490c16037c50b818303a601fa0d7cd47088e255c45d88c30d824a542c5881912c63ef43d189c91b360d241b684091da60e041e383d707b2009c0d78123123a24ec49b897312b22674392860b01be285c03f84770fde2c64a028bff27e2460407b8f4b1c2630723f7c47f09021fbc77a407faace35fc03f87ee8be3351c223854b12ae230c94a858b12c63ef43d189c91b360d243438a9f0da24b9c5f08ab715ee247449d893712b2267402c85f11da60e041ec87248be3351c22388c30da24a542c587a313920d242f88a609537111c1a4842128ca0c4426a4a619bbe285a4abc8ff0ccd24865888ad118a917c634785f104225192333c4471a8e230c94a8d9b0cce332c1168005153624847584667888e351c3338ce315862c0c46186d1000a152c80288bb197e1b0494a858b0f4627241a4836d078e0f5c1e683d902462ebc5b392cf092e2a746018fff20f63ef441685eb1276285c4ce879114c1199e0028d47088e230c2a5900506da199c1eb83cd07b2048c5d68b65259e1a063eb8bf68ccf351c0028bf31faa2afc45d8447118632fc54d8eb10c124a542c588190f4627246cd834919960df4175893b126e37fc4ce895712da3ef45fc8725115a2c14ab6850509fa52cc3ad454b8d0223ec333854b1a8e4a544148c0120ca2fd26efc2eb264a2812640cadd0ccf152c07580050ccd1a062a580eb0ccf2a6c60a454b8cce0014075854b22e622ec33b868098a700843d74681920e0152333c44701d6152c47e86668a77431c29d46679a8e340445d8bff190619cc333868117c21b346d5454b9b36351c45183c70a964a52075c90701d5252e1b691b916ee0f2c5ac46db87965a447c440eb9a8e51d4075407f80fe060a075c0eb0db6108c60046db929603ac2118d47088e235446186db19c603ac3d189c9181a2b1cb2c8fbd12c644cc006896d132a4b5c22384091762522c7a4847d151a45a4ab38e651e16099413382bc9297351c22388c30d824a5440c80eb06da252c6718c5317ea)) (q (ReplayFast.packedGroup 6 0x1b5476d8e2d1102464a518c77f15f62c0c58c8719007200ec33b90431b0e2b8c7db8aee936f00dc01d864121121c644db8b1893071f7c5834941a1aa361c790477f9a42152c9888b0a80470d1c011464f87da31b22a5c64f0a961f64573454b8a96348c57d454b8a962c6447e864e8ed347a4575468f99ba093479a454b8076152c57f85eb006e1c8c32189ad151a18c442a868e8a97152c327c7d71621152e3db96b30bee152c33986e50fa244b4583454b800a2c6458187190a9626b45468e788a97001458c8b030e3200dc01d86408747147468487cb0a7a1ec410f85bf294a471a1bbc3512c390bde00b896f217e045c67c90e311ba479c1d1915a81eb0d646f540eba02e2e6206cc7ad185d028e16882c9032606242b080708143443408b9146813f08047798a10813b3bc41bb4077a5ba2fba03acc5f02062362039c4bb055a0abc13992a880a70264aa6881080a320a4600404f8dba4062012c017004a3864024401780a2013c029807300ea01dc00b8b4d013a2b7c04f8b392d66028489c80ea8143027404f910314622cd4039807500a201dc027805315be2cf46e4949f145633e4b35409f814225045a88a31166a005c5a680d91642027c05186870bd6260c59e8dc91d321b1c3b48b29145e28b45038d4725ae2cc446196af0c9e11046ce8b248143005c5a68c3d14622cd400b8b4d013a2c7407a96b3167202845aa8723166225045a880d91642028c72c8a2f140e26b4341804b1e46318c56b40f5802e2d3406c9237164103ae3e894a6813b03d446a80d91642005c5a68a31166a02745928cff07f603ac59e82f71b921dfc515847719f24c7c72388d916522d24425847d165a1f1453a835b08aa400427080c7072103ae00b8b4d01b22c8404e8b250cfa33fa04ec017169a241c00b8b4d01b22c8404e8b2925aa28c459a80f512822d4446a8b3d05ee1dfc516847701d65af4596409d94622cd407a88d501b22c8400b8b4d013a027c200854b246e241c4518b1d05ee04541e593cd145d152e5188b3512822d4407a8017169a2cc454d8b39271e2cb42a58a8b1a5e30f254dca31166a25045a880f5002e2d3404f80a30d9a1c8c4838b3d1cb2369c517884b135a3e547e14983802e260a518c017169a19ac00b8b4d01b236545904941802e2a6a3bfc09f014637243bf88de81eb2d54050c01711fa2d3200bc05100a601cc03a8077009e005c719407ba94a3b0c32d401780ee01d40398053009e014451880d9164202846af8b251996027404f8d6f1662005c58e8c7101ca364200bcc831652036459080a11abe2c941a3801704e6096c6658a55166a01ec6d58b3d14ce31a41d5810b260d028600b825b19062ca466580d916420284051881912822c941a387d7168a227c5378a6714e23b2c6348d8d11160eac425810b1a122cd403d80f5167a4c1c58e4a55a94a294628e8d56928303645908d5d19960364590809d013e227c5388d8d029e035473748f78cbe140c9f48d528e4b4764a52461d88e218b428284fd2102187200bc017167a1f5c5a28ccf00f62cd200bc0a100ee01d40398053009e028c0288e8f1096250404a8093002e31dc43d8dab14de3b2c445881d11ed005e747884b0fba2d044a087d7168a0284051886716aa333c3e58b350a121c9400b88191672294444547259996036459089051ade357c5a88b31164a227c68b8a690e4601fc59c87251659250674787d7168a250488b8b4892833a3c42580a101462504445881d192d2506665894114a93a3e3eb87c7168939b69f4912c9b7b093c1c78dbd2aa923de47b8b509cd7063403840f599062ca4665809d013e03d2719c7dd294d384e36685e5245a492c307407b9b92332c03d4df984120f9c33f9307009633cc4e58127266601c40e081c31a0e021c2ed85bd14bd37263878719220536ae665889e9aff093c54b4ccb99962c941e68c831651332e06c8b2119960d6459483d31abb010458e4ccb81b22c843ee8b41049e0f1ca214c97920a2d42641c0d916421f5c5a28c5586ca4cd2582cee104820412561c34129092a761b092bc952f0d6423593b693bf0d644ef4a318fae2b7a3b2c71322a90366039807500a201dc027805301b21f6456f40d9a19a0a3486a804d01b21f7c5a089071dce16ec3b2480189ea189a3b2cb31166a028404f80a315aa05b446a800511f6440c59e86c30e1e1d945178a31140e3b2c9ba84e7152e1eb217bcb3d16aa527c38c866b166903663f18b4d120e036207ac1150299036654e8b5101b22cf414687df168259fc0268e6d166a108c59886d51daa56e206cc07700ea01cc029804f00a203d406c88010fc62d3456187af160a0bdc86287c708b21a92400c801219a2b0e06c8a9d16a202840518ac30f5e212c40c80211672222c5298d47137e30f64838b3c95870364592828d0f5e00847968817115a22d45618b5490032c1440087c6960b036452b4801a45e036414682250506200445a82c9266e2c14434880516ae1ed40c981892ab52c163e28b05218a06340c48521010d2c1645a87b5101e13642c7819921712006112954505a5036603b807500e6014c027805101b203d63ef94a681b32c941468a8901b22a745a880a101461f8c5a690710f5a4c6411188190f8e3d0c425886b100200644458a531a8e152c4608b2d08824daa06cc7ab153a) (q (ReplayFast.packedGroup 6 0x7bcaae81eb0bee507427e822906d23f6c0694d4f832e07bc72188b72aba1894ad1498ba91a262a68dc8b70bbe066435e4d0395d62372670cc0717da4e84387800517f5332e6778942994340345c4963f176d325e12487b0990f4aec32a4ae9849233823f5ca3321d912264d68a8d15d1028605085eb138e0d1c3f584890f4e28a43c8878515d6244c79f91e7128512262f59227142e25f42428a0f145a2a2c01984889907108c56a4c778fbe303261dca1b14fe2a3434b86951f1230ea5c1c90d15dd248657b8aee86ef2e143e88b828047008c1bb42f780460bda00bc017124131d600b8dde98e7005c8104c638046005c65047218046005c3904c57804636ea033c023002e019a628c01700464afa493c023002e249a3d3c0230f4d07d601181f4987b008c00b91b28a6b008c00b85349877005c7224b55802e008c77d49e3802e278a0a0c01702812d460118e1e969b008c81d4b49802e31ca5a2c0172c051b8e00b86e288a3005c2284949802e008c4a44b41802e008c9be4b3d8046005c8224b398046453242fc023002e217a59bc023002e340a2d5c017004616aa0bcc017004605e259ac01725652cc600b8c56965b008c00b90109653005c8994b27802e2cda592c017190d2c8601190ea963f008c8454b1d802e426a58cc02321e52196011801710c92c5600b802321ad2c46011801723092c3e00b802320992c2e00b9160960f008c58f4b0380463ff257fc0232081246e011891a921f008c48749138046244a486c02312192bee011801718a1250e011801712852bde00b80231e2d247e0118017123d24e601180171271021601180170109247600b891c9277005c49d405f802e017a49bc017126d2bce00b8c7495df005c6ff4aeb804640fa485c023121524d600b802312692b9e01180171bd12b8e22a936a953719fcb854a5d8782353c1de4a39a33243d250ac5eb0e4655ea4e6d499179526dea438c1c9367309c5e58c1918222edc3c28b129307205c2e194a8929f4814a4a487787e636f23bfc45524b10d0eaaa83428e9b404c32b454b812e507c8d8434381de0e4218ec31d0685122601191e71dfe28e21e8c7e316f90bfe20f8427034a45a20b2c7e316ed00de3f1803680f3555444c867900f100de0208037251e3b8a03cc0fd136500e639c873d010d00de02089cd008200dc1fa838f0722092412880ef25d61f5c5c28ddb09e6059482c4037806e4b942808799008211ac5c5845516f211a42208b7707ea0db401c8a7f14f226b467c91fd1eb243145c387d7170a29545be90a525e6001447f8b7f235a12245c0403b9096317a01cc5011b62230201bc0411399008e03c8b110efe253c0118aef07a20f4c573804115c5008e3bf80791622152c585802315c60f6c62a8ae68047253c1ac802300722c5401b803b276619e407e89dd0e9a2bec22082ff25ca21dc27f8aff0c5e17ac37b863f1606346c507494f8efe0f1c03c8b110a962c2c57583d7079a2b9c577888186ca29723bfc94f0efe2204583803910522c523bfc0230a962c2c4a78afb1d6a1c344408b070a3a01e45888039162a260c58189b714ce33e45348d47137e2bfc00291431632236442594710efd253e4c18b03136e253c5334983936e299c4b78023006e00ec3388983110243942f0863e930728544c18ae6942b008c3388079162228543ee8b06942b3b4401149b780f245624a7c96f136d07f6aaa932e830f07f4a338187038d00e601c80231ade2414581803910662c3c47c8b19110226dc6728e30910301e45888023258e037457d403980722c1a3b4c94f2321008e01c8023160d00e603c87dd1621008e4408ae715ee152c585803914ce31a44b78023185630ea01cc079162200e4571888115ce31c444f8aeb078e0f4c58e4039942a2bdc2a58b0b11022b9c533896f145630ea011c03700462c6401c8aef1e162bcc4408ae71536335c3b44a1591022b9c57b80791622152c5858a2b1876227c3ee8a15160e3bf462a8a9b15dd2c7623d8aee953722045738023163201e45888039006e3c2c1e68af319ae2baa54ad1d90f95008e0118ae7110301e48c7477f8fc22b9a01ac51d1a1221c43e593232d71008e3bf8afb15ee01e4588854b161600e401a803711022bac6208a2b15de2b8ca468022946314746228c5c91031dfc57d854b1616147462288811606255e39d8c5c9103152c585888109ce30dc583877f15f631045778079162228ac57183d326ce2c3c0028aff11f22c54981889e91032bdc440800515fe17944ab860e9457147433690ce92af1dfc57d854b16163104577851d188a280c634854b1616147403c8b11007200dc6ab93d515c62bcc1e98b26910300144408afe8eff2bdc03c8b110efe2bbc4ab83d3079a0f445718aeb00822b9a440c6cd1101255e31880791622253c61d477f8c622bdc03c8b1118762684538889f0c622bdc61d8a0f0efe0d841ac8af315d6255c440c8f916291dfe24b83c70a962c2c03c8b1124360efc1de8ae704fe0f6c5718c210b0332acab94079920e2c0c03c896f0efe26dc57d4079920e23f45818b1900f22bac1fb8d7511022bda03ccb031462240c00b8af714061dfc57d85e32d6e2c6438c8a2b14f201e454a803b162a1b547918edb1ec6464c46187670b0237d2440c77f15f61c6401d8ad7135a2a345158903162a) (ReplayFast.packedGroup 6 0x4024aa98055271e11e403f8a8b088e11f462f842110961d8235dc70d11fa40249c7847900aa22cc45d83f719b6555499d939710523bbc220846925ca23042b18a7919ce25a435d86b7012a53140bb90611e92040a4b4c70d11fa402445d8cdb2aaa4cec02a8eef25ca158c2209553263a22cc44d83f7271e11e43608fa1270e25a4b41881510962a9c9628de31bce040a66dd38f116626a466d92450042365c3d64ef5a72e3bd423c88d5201222cc45d870d0bee226c4148efb2aaa0d642b5924502061b04376847d2d0a2bd277dd3971dea04248b64ef591aa4024386938f25be17dc1648ef50fa24ea277ac8b3192a15ac6d5940d2a6d17ee46a900901221f7c2fd4eef91761c3477780050122089a777c005271e0fdc4d49555071e4c741208226935326a49224ee3932e2bea298c81d149629fc2984ee1836e404a2fdcb810bf62df20bdc91b02f5108646a900911661c3486984209c5f3e8471786a50981108646a9009116610846d2c345113523de6028beb0bf71c643878055000a050229fd38f0bee17ec76b452987ea5c02286c1cf160d0b1e2fa86631b4a23e448288a70a524e7422d8f350dfa1bbc16382c90a1a0da407892bb086e12dc259816e8a1b198c2fa84f50a2a3b8495595db11ee143429f4ee18a3e3d8276ec0fb19692b0e75a851d0e8e37ba4aac46b04ae234a492d3a10fba54e2294c9030fea0dac1ff80410cf214a23fac8a710665aa43d6850509fa343c3fa875b01720bd479a4529809624144818c2f1f6601cc294854727ae151427f851b010e027c100827315864b846794529914e2554294851b159a224c49249559b7e3ebc2df8dab25b21f22163c6fd1e6a1bbc45382c712a932d61ff8cb487db0fb4ab983c082e707740f2817284eb012c1f68171010e09d417d807109fe151c2cb862685c7049c171417180960fb476e8071076213d417d82712ae605c217dc2ab05f60ab276ec4ff0bae151a76dc5bd0f721d4c0f181729a3f22d41b08f6b0bea347a33ec85715f505060a0867d25691fae50389ad0fd53b5602a8d63158b089c8b6467d92063b54562867d17a63b56200889d1e26228a33ec67d2cc22d9233ecedb11fa3b545cb8cff0cd62f8c33e8bf302822fd480488c59052231445f4ed59daa3b6e4818bfc9dab3b546f98d2317c53b565038a7f02822a1e7778bf482831e6447e8903120e01545fe8bf31da62f4c65f8141150e100466b8b9721aa34845b28be3201237cc62b88d91a022b7651692b8950f3b4c47e8ad4828305041fb8d211206241c7698cbf17fa23f402a9009044e21dc127844125ca3a34543816c828311e448189071da632fc5e98bf317fa23f402a8b971d4a2b7453f8a79141e2a2c5038ed517c640247568df321e234bc8f38d6d210e44340a04ed59a4623f40de80549da7241c2114ec38a123b22750d5a30f5a151c7508ddb108d3a863d685470a8620d47a04d739ae60da274dc35b23453a6604b80930ea511ce0e1847307213a3e43987c69cdf38843164e679426283a72ac3cf29aa399c85241f780ba40f40fb4e459a1e4e7a628c2b7056a3142721c677112a4392719cb650e1e2d9a55cc70d0d6e40221f7c3ef1571387e4f789429c37017c4f44a5d86c6297270cc0f70262481a6ffc503214643926fac8fd00a90ff633d83fd072537ae6a885569a9b27cc5774aed8a0635d470d90a30c5e4fa46a648f7a2de1d5a347caed11ee0bc43474de980de42ba6efd1d51d0d36ee0468628872703f46dd83929b9303f474983e31b774be40824dab90d2205a6d2c8cb298231926c8c8cb0d1d361e27e83689af718bc3158f352c620412582c899160935464fa8afa9a9b058c0264cdd9b4a4ee2253c4a723c13186842862c9893093c66e4b2381f6071a567c1ed193126762ce87ab277119260cc8c488983212c7a7822982da08a224fc84b1b265142201c09707ce41cc6a842f3a7d235ea080c3610202021a153cad91596216c567423f847e0d0415342c3848217c20efc1b1161507163e991be8203127ca1840db9a9a353a04cc99d003e07145918197012617dc45b8005091e31846c8943101b60d84721955d0d7e0b0c36086ef0dda1524a9782b105e6026420181f30402077c080865b098219dc6c38ca1054e57543e2884b070a33843244d9d983e2e7c1e68bb49b0f361c6a78a7f1506360c519889f180e33843b34d87984a4eac72a8c088807123c63088b7032e036c72186ed2a5e55741798d91012a17dc35f8a7b08ae267400f809328620d840f884c502ce040432f813882cf05740aa862a81b736442478c61133a007c0cb85f7116e078c20180db1892157c31686271b0e4b0ca97806b05e6389c0b384c48807001445b899d03c6123c0cb8c6116461bbc95686f10dda115ca9782f3098a100c45089088807078c26285f71fc6100c4914d91891e26740cb85f7116e15ac06d9195255a0b24a974d4f9e7222fa4cec5f7116e4c3a324cc27183e414432488d88453213c60f41c5832e02542fb88b71a9e08a41b4902d21264ab4aae80db03da07142b782470b2626720e2c8b7032e10e481685632a0207140384229916e36441148c6f2a2a0b249564d9189fa065c45b95a32aba361e00f80930bee22dc95682d501b645bc2af92c29abb42ac64a82469a9f22dc0cb81ef2aba353cad188b7032e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f14425803d115e20a45f343e5814a38ac4258f39007a22ba059c055278e45b2058c02f016203d4304822681631824113802f07ca11ec04d802107f61b5459f96612b8e44241fd8b3f0c125acc7568141004200bc02a86d5279e38b423b8d59021643c461e871a813700bc04d866b1a91026e98a80b114f233e453f8a07013600bc1fd80550c125acc0a085e50e2602cc73c93568163026c0179315016202ce56d912a81630fec02a86d50c12230c220802f2d6605042f2871315aa5424ae38d4f1c725abc45a8a03266e278473a409b813600ba050c0b10346060204ec16d1d22353a017c3fb005e027405040ab8aa6008a050c0550c125acc0a087130daa227456a82272b2a54241a380a1027e0ddc1e48c770fa221541318eeb158e3a3446c89db105a20ac2278a91090612146398b0320350286aca83470e26179436a95c7129603946f880b3015649244cd8a031a020bac2278cf9145a128a04ed3150a5e00bc1fd80550c121b5401080a1044e45b49c788b50a66146c28b809d11b23e0c42587c729520b3c141409d8c120fec02a852f005e089c8b6938f0282008436a8a8b013a351c3418ef10fd62f9a299c8b5235a1f143e58367044a212c4348b57211a4daa297c02f0c122b52017c02f1a460fec02a86090d3e4e3c0a08713118a0db43b08401014222d479e96611146123c04e88d91f06212c3e285170a660da40c98073087102861fd86d50c1222ec297402f9a460fec02a86090d3e4e3c0a087130bca23143b086d52b2a2cfc1a3802f01421e9cae38c0d0d0630f43d08a2d21d91a7e46283fb00aa182423c8c8115161a7c47b87130282337cb5948f78cd601544a094c28d3f0fec4628055147629fc503860919022a2c5168a0f06da1b540108f892b86589434f8baa918b1d84304805507f6598447b96b3271e11e466f80210daa29242f188c516ba3ee45b4834f0f422a2a524cbab17ce3e24414964e918b1b5452488c5176129267c48ce5154923deb30876107f6015430481410e261004690809d11b2237473b8477149223dc5ad8b9510ba2e6a524c0550e2611e47dc8f89176221745d548f78efe11541ad9671289902765468a8b135a351c04e4761acc20fec02a870b080219ac01089ab0ec223da4d5cdbd186e140497248f796b62e545c789bb141e2a923b0c7990daa1d845ae8bab18ae26ec56e8e2c8ec31e6436a876101ca039c5b18c57137638b47e691e7145a215c58387668ec31b543b08b630bc61e9c71f4761868e1b5488e83cb1d762aec4cd8a2f151a3bfc22684a3a3ce07d21fdc60909460fec5cc88fd15aa59845b38c9f11ee2ebc1a383cb0e161d847738dcd00423d7c03b896f154923de251860911fa2b54b3088f687f723f42518609044e093c1fd8dbd14924b9247bcc550ec1128ea648c011052182447b8dfd135637343418b67094635dc5cc44a3980220a430488f71bfa26ac3358dcd0d062b145d7835907ca355445f8a7f140e128c06a91bd15c212bc98f4ac596ce008493c8aa4935723dc0a085e50c1237f4600894100421f7c5c08cff25aa2ebc86a911a91ef4c5400280550c124e3c600882917ca008409693eb175e2a3454589ad1a8e2a94a34967f16cd1d86a158b6718061824b5981410d9a23548508ad50e161d846e68021190a3a345cc844110ed1d863188dcd1b291ba63898eb91f1101de50189ab20c501960328c1300ee19ac4a0909c80ef241c3b08077271e5acc47e8c2917de30240968bb921aa2dc408a88f6825b4e3c3748ac480ef23f46148bef0ec250cc5ef80651826050403b8aed120e302465f87d1183632dc5dc8c3d025a2a942848b711c161a0c3f588d8987b283c4d68d01151a392c30884eb18791fae54687eb15212bb60328ca89403064c21c49a9a3ce2bea4b4c85904be276a3b0c76102122e2a47bcbb911fa30a423c94571a5e3b2454685091cca487a3f9d13b23051d8603287df18251d162ea805f1401019647e80650cd61c2a244c5f521c9019647e8ed309122ee45f78c2915aa59845b88115120e30240328a0f135a340454688df28ae335c9c78cbf2bed122647e84890d770fac62a8d7515a9122647e8c2917de122482d8b7107d6241c6ba928d18124eacb598bdf11b21aec5468a91222a28cc67e4489a1aa2ee45f788fd16e204544838c090e1619dcb59848900c91c2e4838d9519051aee3608cbf0cee2bb2350c00510ce22b43e387c50a36145ca5485ff86461d122fdc21f050914fe25090008843309460f8c190f1a213475743ef8bfe4f521aec4db0f59033e1ae8e84804322ec00a80cf004223f480483ef01d6108456a44c18126484c73d4421aaa65bac9c78d5f29d630dcaf2955509f61c2ca6e43ef819e23f4804938f08f20084aa9801511765bac02a88f70e1a01fc54590a502060fac21083ef04f2578c0a8965c884323f402a80cf20124e3c02d8478804300846fa40cf91fa01542118021802a17ec9cb40158e1a23f48048055116600542fb8ef50042314c29f86a12d06226c23c85632aaa1fcc744401591fa40249c784792aa6015444e86bb01d601fc54580cf002a1ebc56a8c5529f6040c23a84c118bd033e38688fd00aa40249c784790d7603ac03f8a8b2aa6227445d9397135245b4a3a8a7919ce033c0818c5f0842212c71787c6819f578c067442191fa) (ReplayFast.packedGroup 6 0x4a7caf28e6e82c7057c6b793c10f8d057e28195a30f6235bc9f48b3f0bee349c54487c71096057c0b18d7b0c5e466494f859f0e0e219c0f0416382c64fa428195a30f622cfc69387c710961f2c54485f50bee08b46b788190cee19e40f384a7176e2fb45b788f9022a3c6a253c6770ce2140c3d893e9167e568c69387cb02c6328433c85090bee1784963861b175e129c4d041e78cee328433c86710a1217dc44c88951212043c65e81e70882186c6129005174200b49b58bca8c3717dc2f092c7113e299c4b786390c7e045471941e78bee17840f392c7113e28345338c09094f25bc6e541e7984a40143a48ba083c3226444a88190d82466484281b912ca3a2421e8bcf1dd62f320b1c89915f20f1c0af93e90a06568c3d88b3f1a4e1f2c2848f43151217d42fb8105112a08b46b7881902c601340f086770ce241cc1e281372706024c0f3883311f217220f3c1e7184a2fbc5fe87691811079e3c09005174200b45e541e18a06568c6bd862f23323a820b1c15f27d2140cad187b1167e349c3e38d6f1e6619e46bd862f23324a7c433890882bf4fa428195a30f622cfc69387c71e8622646b7815f02c603eca6990c5094e503a0b1c8991ade4fa428195a30f622cfc69387c70c36057c57c87cb0a123d0c54485f5020a22542f0804d1c423f242a381c1087a2cac48295e510ce241c1e3940920e650f41e2810b0f2d057e30d93e90a0635bc0af8683107a01344828acc82bf186c06a93e90a061ec459f8a890bee226444a822d1ade20640af8ea1009a058c4ad80fb03c243140f3415f8c36057c47d870a82bf140cad193e90f622cfc69387c72342186c2fb8105113222546b781e115c2057c41a90c5104603ec0dd84070989057e30d93e90a06568c3d88b3f1a4e1f1c7a185f50bee04146b7887b2bca344c3648e212666057c8eb4ae181aa140c3d88a892b46349c1168d6f10321a8474795e51a2638846ed854702be079c39f91d683cf32840f38781176e2fec6038c1f17423e9c1a38c4d06fd1e0644f8a0d14d211046a3843714ed079e6508bb9184a2e8c5c583471a1641d20f0c61b27d2140cad187b1167e349c3e38f43112a35bca50832d03c2151c02680fb218a126c43d41e183c2079c8ed8a891bb6208c21e878128121f8c5c68ae116f12be667885032b461ec46b7827904fe349c0828e9321ca19e40268c5301fe023457c807098a731848dd4b478a3a5294099813109ee53bc2724b3f8a06325c0824aff87e626aa576c2431d3d2b8602d8b7480771f1c545803a95bb07b49a84ac5820a189c31484ff28ce01c251dc1051b7526865338057176e19e45ae8c71171e227c1e38ff3135602a2087c10f0cf219c4417cbaf000a2d745d68bb500ae2edc47c8bb91f4e1f7453f8bb11b06140c63891dc8b77442c4298afa821f19e447f89a1176620bc5bb865f000a56345d58baf16ba2eb451d8a6712de422408788f9175e2eac533896f232229a46a38103177216ec4df8a3d176128ee02b8bb718e21f4c5c78c391761268647f8baf16ba20bc5bb88ad000a2eb402b8bb710ce4b4c5d587c50f8e142428b8273232226845388c71171e0d7eaaa835e9433361c64d482f80ae1f8c5db45bb94d2284c6a38baf155e2ee436389bf0d2a20bc50581aa80af286451d8057009a2ddc48385bb0fbe2ec202bc057005e04245d44a498a92504a51dd04314332ea4017805693ef1f5c5d94585945e29fc5468eff0ec622fc4618aff0b0a2cd2207cc251772103c5b8494b9a8e284c92b4941a59a2f7247bcb7f000a2e32462c8c50d9e1b3455b8af2918b2afc5e986dd15e522be5e986df0dba351c55f8a1718ea2302306c6df0dba366c680861306fe0df43068213089a286449b489d82822fec5e980e51a020f6430886df0dba3d8c6a38abf12c631c45798a7112ee36343f5802522911fae0a091668ec319943b047a184120f8c22a848b2b391d8628e8e3b11ce529409886568e3729a403f85ab172d1b2e1a383148d3f23fc60e468385e203ec6bd45b19836300c94b89be8a6b153c36586948a67193ca5242db94e228cc5338cf905b514be32f90a6894717d406e43fb916a590a1f2cb9f01ca2db2194c91313ed00be483802e85133c3c86c4107820e4aea143c28705120ca41959000871759c4a1441d395ae443450580b0825b386c27840b394fe3bfc4b195e0805f23f401740b195ae35845a38e58813733e44f088dd11b2479c34a869703a616c4493402f805e0fec04d8021016202cc1f2838b025a0fec017809b004202c405983e507161824b598ead00aa1b548aa88d901e643e425188c31476110423c83611dae3dcc1f58d63019a13743d644a38c125acc53f8a0710aa416c9ab438b8c125acc756814100aa0e6436a9509167e02741c588d923ce128c53f8a79140e26b46b696af210e51f429a44a390961b5445f88c31476206422084791e2a0d8445a8f7307d6358c54e82cf08720a14b30801087171824b59805511761b545458d470716315a1f2c055013602cc30496b3016200841fd88bb0daa11dc9e78a8b1a8e0e2c1f2950918ae2cfa1f2c055013602cc23b93cf025b182404d80b32d663ab41fd86d5249902ce0598055005e02c462a848b22d902ce017860900aa026c0588c5507d602cc13f828115aa43540968ed50282042c1f2803f0a2e)) (q (ReplayFast.packedGroup 6 0x215c42c8bf703be1b743be8bd283bf11046cd814117f6208c5cb875d157e077c577860915ee39cc5d683611e4e10dc5bf831d157a2d948db889d21c22c7a462c14117f62afc46c88db12b62bcc46289fd01060c2c644495b82822fec36e8bd30b5f15bc3be8bf682af05045fd8823172e2afc5fc881d0e1625949528a6914de299c6a38f911d9633e44b18fbd1d6601a4723844f0b5e0c4446286dd17a61b043388156918b076c5778af315ee269c2d487e302d116be3fc87fb0f2615f42d78d4d0aa9055e5fc814117f61de44118b9712ca1f5c5348a6714e22fdc67c8d8d1c8e1c343c181f30412055c3bec7dd01ba2fd20abcb650d022f4c8db889d029217846db81568ef305045fd8823172e173c4828bfd11fe2ffc4b28a6914de299c6a38ecb19f21df43bc896312b62fe4952881d1f7a3acc3ee888b0fc6113c5fa816916fe269c73688c492b7208c5cb890517fa23fc5ff814117f62afc4b2871b1782162c5348d4712c6299c4b78cf912b6230445f844f0fc64dcc5bf8d0901ba3c9c5f188c51d5a2eb448090871343494457d49658d02152a4adc8b5103220a44078bf50b7247143d6493f99f64292171c82305c605045fd88ff17fe24145fe847710462e5c3ae8abf0fae152c5348a670e3633e46348bc111b623746c0848b10b22eb41a381d91c0e0e9c4a1806719de18d450b82170fc609aa490c48d267d23ee5f18bad16ca3c147e3453b831a14ea3e4c48b0f91208e0a08bfb10464dca478ca8d1b06152a476c1cd03f5208e0a08bfb0fc62bfc5bf47eb920a2ff23e4cd3308be409c809877e8833041420c8a3a8f2f453c57b89e28e931f845fa46818d0215ce3f58b7e880b101409590350ae64ca4a528fe10cb51a0617186810e922eb2340c2e306b205045fd93350d011d260a08bfb07a601045b242e38e922e5a13ac6791dba0b8c025827502e217e42fa8faf18aa149a171c20105c51e0633a820900963b748eb82fb00e11d260a08bfb079a2eb41eb8b7f0fae31545fb470b91fe2ffa378c1ad08a11b2677084368c3705045fd87e30c362dfa358c07f1a21186e0a08bfb0fae4dcc5fb80dd259e2f4c4c88b6486e305045fd8a691a8e49746808a67157e2f8c0ab9375066a38fc49b837112a21334306c7911225162e5fb856f82821f5c5fd454b8282227c5fd4511983a00145fb43ad97ea001460a4293913e299c6b6833512410a3e1a3889f14ce31a467c918d14d2366c6a38a17205649741d583a9051e2d8c19a8797164a2582147c89f14e236345348d9b068e03947bd8ded02960a3c306406381ba01546138be1174a0e142a582931e12018a149c3ad17760d1c684851d0bfa1f2c12d832b2286196c085841507561ae469489b91e5601fc614406397762dcc5f88115174a039402a8c27068e0e143db807718d225bc76383ab0d9632948c5863f03b6250c67789ef0a22002c264826b0526018a2a5cba501ba2f845b980e500aa309c5dd8347070a2ffc49f856f00ee25bc2a58bf1194a2414804454b81ba2f8402a8c27068e03942a58d090a3a1f2c12d832b0756042c14c86c318164de421d456f81ba2f845d2893f00aa309c5b9838501ca2f8402a8c2718524bbc6f6454b98d201da258c3692586272c735843c894b0ffc076816a855309cc1218aed09620aa21b3c3672b95086e47686b083cf56c428e94a50cb5057e4338f3d0f8e1f14252827323dd03766b785031032057c06e936d21ca19dc33c8163186e362c10d8833218a152c0f3946705e6162c23b856f10ce47fc8f787c48b1735bc10d883302be439433b936d121235bc10d815f0b16058c6c58de1115a219c79691e5014a1b246ae89b08a97086c0b1815f1ade0d949e08d928a77078421a421b82be439433b821b03ce47fc9b685032b46058c6b7929f05e6362ca33838d1211079e28181630f62145c0f3829f0f95086e0b18d6f0a06568c94f82f31b16057c30d854b0436186c29d815f21ca19e42818163186e35bcad1929f05e63f24b11838d0d6e22e447886b1a3ca3c7230dc1630a0630dc6c58d6f2b464a7c17986b10c351b260b185030f62145c0f3829f0f91086e0b18503186e362c6b795a3253e0bcc358821b0c351ac61b2967c8437058c6b785032b464a7c1798d8b02be086c2a5c06d2bca519c454854b1eb9086e0af90e50cf2140c0b18c371ade568c94f82f301aa0a3433b936d01ba1ec4116881900e20e3410d85770d2639c44848005021e1ac46128ba317de2dc46048bcd17fa313c1c28e350bd6045489a81f708860092358c6b114fe29da358c9ad1b061ac41c28bed17f6301c0198b6e8d63227c43c461b82be226a2b7c6c10de24024957840f117e29fc53c8e6519f22374763454b9e3215c2253c70d201222dc95686b0861b0d6418641e1a45e0b520b1c15f21ca19e402685032b461ec46b781e702c60bc479a862d28ce088c9a481e111923a0a0f0c15f01ba439433b8d6f02c60bc428195a31e6a18b4419883d0cf201340f3936d0f6203fc203946704462a240dd88231f923cd4464843d0a964fdc650856f1a962ae47c78d0d299d058e0af90e50cee4db40b1928f03c2378448441e782be4db42818d6f09e63d742dc889283c3140c3d8824902be568c6b7929f2bca18b4b118f5d0119058e0af90e50cf2140cad187b11ade349c838822302c6) (ReplayFast.packedGroup 6 0x2c845648a2b236d182e0a08bfb0ade2fdc3f08c4116fd0e9e5fc814117f615bc5fb889f14ce31a467c8a6913922ffc23b88db1096218457d89431ad633bc30584770ade05045fd8823172e047c8398921175a39c45e08e07074e003417f828d2349199e08f866711f24022333c56f17ee208c5cb811f11f22ffc38d8667175a2f04385800c8e3715bc5fb814117f61c3444f8a6718d233e45ff81931782317c136c26d24f51c2e13c87cd20e6486c48a80f702664c9c99c4667823e2fcc80588a70e1a116c0c98bad0c37122c1b08f732a35064e22d88a70ade2fdc0a08bfb10462e5c30d86670a4a148c0c946679ee652941e6865b0216227c5338c692432448a0c9cf7306d210e421b8193059e2cea30dc92110d2182e29287c48b1b387c319458b8cf20c821cac45506b60e541c883f304a916061ef8359077915ce23b83c5122a34cc1b081bc8a6705042d78bfa893b06dc00d41638ae62f04250816316ca0fa497685c51d9a09fc2c04163823e23e40b18cbf0ae62f041b084a1093a04fc9488ddf0209058e0a08bfb0ae62f041b084a1243614cc5cb811f093a4c6c47c8bfd0d02227c5348d471a023a645f18eb317f2219c2c58b651be62f4c0b18a868b170d846f380a48ae7047c47c8bfd02822fec340889f14d2199c5cb853386b2125c90d8572893b12742998bc111f2277c5fe8b97088e0d2430d4533916232c41b084a125e221c4043849d1d9a0f140f284b91af912760a08bfb04f2121a1b8c5331e5d0d7633a83e307250c86082880115890b8e08288011475080e1b0849d02af3b8421f411f82ae212c08f870d11fe2ffc34088f111b1069e0a08bfb079a0f5c1ec8bad16fe1c6c5b2412d8bde285a08fc70b02ae212c0a08bfb10462e5c55f835d120a2ff434082e310522074416882b17ea2fe43bc87eb025a047c101856f17ee21a42e28bad068e0c8457981a71a610c860cf844f00e22444a24822d238a1ed20d3c82302ae212c4828bfd05c620a45fa881d17f21de40a08bfb0d021fac1ae812d04064b0c2b78bf710d217145d6848310d6021c0e48f7315f61f8c5bf93071ade29540858bd317c6069c4b04203823e0d744828bfd05c604b41048823172e055c40e8bf9109620a45fa87790fd61cbc415882d157e080c5e9896514d2299c6a38cf924ba230c46d8af308823dcc1b8858d0b22523c2c5884b10d2021c2e28bad09060c821b8c14117f6208c5cb8a691a8e230c5338cf902ae1a043f5884b0cd243441b8877117ee49444348bad0b8b0fa41b08c208b1b24145fe82e306ba04b41048f7e86431dc4a528d40840701bc036867523320c843c1411f86ba24145fe82e3025a08244118157109620a45fa881d17f21de4397882b105a1d7455f86c1023e182433a8b0b0f06449c0cf820300de0c862c6930924060412101d58f0eb5047e1ae890517fa0b8c096820902822fec4118157103a2fe442587790fd61024415882d11aa2afc5e986df15e625945348a6719f2236c46c81db0b8a047c9618f73098a0c8410185bf10fa29543f1877116fe49445268bac823f01b408f45c582822fec4828bfd05c60d7409683ff090f1f8c5bf411f905620b455f8bd30dbe2bbc45e8823172e055c340881d17f2212c3bc87eb14d2299c6cd8cf911b623640ed848706fa182c5e98823172e1a046cd837d01be03541bd820902ae2afc50b88af04622434263878f023e2fdc80993272a023bca243c1571096236c55f882d10562bcc4ec8823103a2fe43bc84090e5e23545cb8345068e2eb42438307040616fc2c68c2123a504b60a08bfb10462e5c0ab881d17f2212c4148bf50ef21fac415882d16ca04b4462844125861a2c5e98c71132229a4448889c825b2d940ab8823172e1b043bb895b025a3dcc8cc81050592512421a85c5238a457a096cb650d0205045fd8abf17a646dc6388ded14d2179c6808d470c2e4974096495b8d8205045fd8823172e110494b88c2918b05045fd8823172e055c40e8bf9109620a45fa87790fd620ac4168abf16ca23145e991b718e229a46808d471b36227492e85e720f2017c45e89e909e2185a462cf73020a48523f5c14117f624843eb886917ed1de60a08bfb172e2f040de807f15161f5c62f8bf718aa2eb2397c14117f62e5c45a8bc1037a01fc54587d718be2fdc5568bac8e3709e44ea435d90321fac171c14117f6208c5cb8abf0d021f8c3eb937316fe2fdc62a8a3101ba2eb45f18ead17a60d1c171889f041219fc025930707fe485c5338a0d02160724634844f089a0c5414942e397a63ab45d6868102822fec55f8f05051d077e19681ef0b96021a0abc7eb05c6208c5cb8abf02ae23fc5ff896514d21c6c6a38d9b178240041ae896303bd0d76340844f1182497440c882917a62fd40828a191dad077e0ab877905c6208c5cb8abf12ca29a45378a670e36351c7658cf918d22f0445a900103be20644148bf5101e204416788c50406230c22080a308720d741b440a3859e0b2405180870aba42547354203957e20ac5778a2513ae2bcc6cd8823172e1d7436088bd16161824101808323ce1c3439785e3113a297c5b2420390462e5c57d85a310ae36040438771090e080c711866916c9231616782c9116a05045fd81c91ce6021c5d6855d212a39acab041df916a351c0a08bfb0eba230445f88c510aa))) (q (q (ReplayFast.packedGroup 6 0x24840d9886901e6408a0d9c8b5215617d424885f700aa077c3f8842f124206e40d985330bc23dac21881771976260c2a485b90c8a402434e8a1315163e0a0efc1df095e50a2216c9292991077e38d849100aa240c032892103be047c45a8f6b0ace10b440b88151b56212c40c80f31252241ca64471b820a3252322c6730f05077e45a85f7215617dc45a89210c8a15a495686bf03be5832340d431202609ee03581b704f5199e4588eec8af322c41128f971dc247e2270c7130bd6472454889a30d2a1a5c5198a8d12ce00f400087670ec60684819857912da2bba04dc90300c900c6412938f0d0222d438d866712060194017860b07d62a7404d803101e6474204dd38f0d0222d438d866707d6358c04d957306c2226c2708de7264e1f1204dc90300ca00bc1f58d63271e1a0445a871b11fa01546578ead023e0e642048011266e11044838cbf01363892340c8fd0d021c6e1f58d208d034e3c481890700ca00bc02a8caf197e3852333c6071d05187660194f117b1182e4818065005e15d22e3c6270ffa18b22d7c75d11f215bc389811f120622ac3868ce108b617f44698cad0d7115ce23c8bca8adf0154613454f8aa6153c5c143219e6a0c822a5c22d21d1121e316861d0a0a1eacacb412d964e0d34096426984d208540058e04880f0f8c1ac9081166648d21d3c65f122d0ca633c89168537146404341cf865215520dec5d315dd058e46581628327234c0b1cf1505923cd20a0c34d1225047e08f8bf302822fec2b78bf703262ff4340889f14d2351c0b18bf9103a1df45a7416390462e5c0c98bfd02822fec340856f17ee058c44f8a6900fe2f040f1819317fa050408f8bfb0d02227c5348d4717e644bc2b78bf7023e06f45f98bff0e3e064c5fe8823172e05045fd8681113e29a46a3896314ce33e48cd8fd500fe2f0455f8af315f649445d68f27090d06f60a0811f17f61a0444f8bf317fe29c45198a6719f223640de81cf11061daa0dec141023e064c5fe8bfb0d02227c5338cf917fe479c4118b9714d2351c4b18bf31faa29c45198abf037a2c0c57986d90ec5078e2489362837b050408f8bfb0d02227c5338cf917e62ffc8cd89a882c705045fd84870ade2fdc0c98bfd0282047c5fd8681113e29a46a3860b17e6058c5fc881d01ba2d3a0d3cfd70f59058e2b78bf70c1606f44118b9703262ff40a08bfb0d02069c5ff874f113e29a403f8a731782299c4b78c6917c6058c0f181ef0e1a219c3e287c70a12096c68b863911f62f4c2f083ff2dae3e943d892c3241906f630581a703de1c3408f819317fa15bc5fb8823172e23543a881bd178201fc0068a8b19ee3e245d641bd823e23543a881a703de07a4386856f17ee06f4a80829b14ce0bde67c829da902236214dc1410ade2fdc4118b9717f631c452a8b64837b064c0d381c90e1a047c5fe868110462e5c5f98abf17f2152c5348a671a8e33e449a88d8834f047c0d387570ade431c5fb41a78ade2fdc0d3841310e634220d3c11f26861d4c2e3856f0f8a2fda0c9c56f17ee064c0de8be311f22ffc1d3814117f6208c5cb860b05ee07bc0d3840719ee2eb49378bc103c607bc04a88f91156116c7ef83690a461f2cb6096a905360a74262440783260bdc0f181ef03d215bc5fb81bd17c623e40a08823023e3a245e088ab08b645bc5318fdf0e5e22641b484070a46355a17bc56f17ee064c47c811f218e1d5a0dec193023e18c447c875083270e9c2b78bf702822fec4118b97023e2fcc47c8bff03262f8c17b81bd07ae2dfc2b9815104f2245461f810b1d8515ce2d78a8d135a15bc5fb82790ae6042c7cf8c3e8b5f15bc9128bf6837b05045fd889f14ce33e417b819317c623e45ff83a71c8e2fe445381bd08b6122c1b08a63086e3dcc05185af101e212c76f45af82822fec2b78bf705ee0e9c47c8bff03262f8c44f8a67037a3c9c5bf8cf91c8e2fe44198748837b33e44b7856f17ee208c08f8bf3037a236446f8279109611dc3e78e8112290bde5d6814117f616bc1d3814117f6208c5cb856f079a227c5338cf911f22ffc7238bf914e228cc0c98be3023e2fcc3cd896f14d234049378bc108b62afc5e98ead154a3f9c17b8bf501721b042d342f7879a227c17b8a66832723e45ff83a702822fec333889f14ce33e438d8bad24de2f040c98e4717f11c6e08f882302822fec47c83a717fe1c6c7448bc10916116c333889f14ce33e47238bf91ee6529493b472f863a131238dc56f17ee0f9c645860b8c162fd21d3c11f0e1a23e480483a70ccf15bc5fb8823172e05045fd83c7079a0f5c1ec8bad16fe2d9413c812b18da4d54a5293290cb5182e0a087dd17f50ea68d282fe874f15bc5fb811f0e1a23e48048eb502822fec2b78bf7023e23e48048bf317fe1c7438f866717f20e9c3058bf507522eb467b848687532f4c0a08bfb10462e5c44f8a6718d233e45348d9b1a02047c5f9871d0e3e2afc1a3918d15f6250c4af83a9111a1e543c996b710ca243c06f821905d20df21d4c9f510462e5c1a38bd31f22366c08f8bf30e3a1c7c38c870d157e2ac450b85e10bce2c8438d813f023a0ea489188d72b911c6e5e9856f17ee208c5cb8b651c6e3dec085820f2245182e5e9814117f6208c5cb889f14ce31a467c8a691b3615bc5fb8abf0f0e1f843058b7f175a0d1c8c68a1715f6) (ReplayFast.packedGroup 6 0x848aa8a8b1a8e02444b180c1151a39944d780c30062015c1a38e5b06ee25f482183c90bde17b4ae3898d022a24dc1d5825d12250276483890300ca005404c801911fa015401091551516351c06084230139030e084860a8123241c48188fd002a059c67681b3049e030c048811e83670fdc0d988a2818300bc00a938f17b603045e941b380ca00bc00c81b30cee47420d9c8fd0cee2b520b6c22119b1059e032802f003254242118b9281373b8c15d40998cd6240c04d801900ca00bc8e88907013623f4061811f2086026445b80150062059c6dc84650e86450c22b82c1124210da0b3c5f500620da464c8f6e818700540b680651e72006421680548137026c30580c30136006474b40c19f4e2f5204dc09b003e13f406083fd246e41c2060c09b09fa17d43308d530c56389c7219526813717d404d8e432155026e2fa809b292a0e9a04dc5f51986140c9a584228033006406e80c1002a3ce404d40c18032037448180c1120e06cc0b38019002a019401086770376001445b85f708ca015486a90ab00de01ac04e804d159a248c3608648837703044838065004206cc00a816d02ce00c408f88fd00aa027446c89291ffe3eac7588a8d173217ac3c391f4818300642fa80c08367192c00c41678212006209ccbeb1ffe3aca00cc019018700bc04d401980620064001c0031e41006601880570aea2f449c78b7b002a2f6c08f87df17ae435456a890716c223d45ea803300ca3ed47d34015920e00644818065005e15d45bd801501861f545eb40c391fa01544818065005e00642ba88d515a900564818065005e00642ba88fd15aa00649c7890300ca00bc47e80551fee2f5408f88b517ae030c00a92871f0620649808a8a802b23f400c890300ca00bc5ec8bd7006215d400a8093050604e45e8938f16f6015c0b38b9307920d1c11c8bd5023e32fc20480551222113486a87c71096138209cc019120601940178bd5271e047c47e94a500aa325499c80c3909620a449440159206019401780190aea4e3c45a8031002a23f4a52889b192a148c09c80c3012e46ba00ac90300ca00bc00c8575271e047c65f88b500623ab400a81b3059e004ca0688190a922c5a0d9c08705063d0a0b3c90300ca00bc00c8575271e22d41ad845519da51349459505086e2b8cb3881b5033a1fc4077413991321d5c061c6530cb619bc64c40199206241c0d98139020a54042fb8f7302ee110429985e101860064032801511fa01540dd8167240506ee40c8f8b1f05059e02a8015109615240ef869c8273325409c81b3116a3dac2198167102a136c0dd91cb1d8906ee09c88b51ed610cc0b3881509b615842a490ab03760d6c0bb89070b8e047c061801910961b0438388f500aa402434c81dfa3e223620b3c1b3027222d47b5843302ce472c63280650d8220640618019109623f44838055002a3baa0b3c8b51ed60d6c09c81670c5a189c0da87fc82cf22d47b5835b09f213f40b3807105fa10a40ef8628885322d47b58139085206cc339867b18fa2284262416780d6240c4244139916a00640d98c951ed60d6c09c8805086a0c0c8428c7f02ce13e427e884882cf18b431381c10ff904e645a8c951ed604e421781670cee18aa0b3c4f902ce01c2217c8b5192a04e47b5835b03bf410c71341bb885e31ba0c9c8cf1e6a0b2421a41558b9616fc3c141398cee06ec64a40c38bea030c64a85f50cc206ea061c5f5192a22d406180711ed613e42b085151ae5030e09c88b50bea42ac33081b3059205543138f1f0186059e1b484db289105560d985f50cc204e40aa8463059201bc45a8167205a0da4a248c6f09be1c1c3b7865282cf06cc2fa8661027205542148ed682ab0b2445a8437086a0da4a248c6f09be1d3209cc8b50bea198400c81b3032620148418a75192a10d409c807118ca0bf40aa81df0c563f244838de90d46330c0b394ec83bf19842fa84d9120e194c3518de882ab19842fa86271e3e13647e4865702aa53b209cc06b239645ea00cc1b3116a400408281df059219141b480190cc204e40c98071037713d46a941938b3e477a09cc80f189615846a9807081e722d40c9401983be1914219836906b606cc800842f059e041445a8031120623f448387510e9219ec09c80190c46389c03681bb03e2021c2b3880f1ae614840798af4803300c432288b50366400408281df059210bc1b489070e9219ec09c88fd0ea210cc167871b0c5a1d4c40785610ace01c4b3b80188ea706cc80081050e3618b40188645116a077c164842f06d2241c3a4867b027223f43a8890308660b3c405859f1ae601c40df81f1010e148407996568e3722d4322871b06d11d264818b090c4e35942cf8591101d1c6e4818b088c8b06cc80088b51d4d10c62f590150c7910be16782c9116a026496f92ad010e170c8888d1b0866494a0efc1b3200222d40ef842f1f5a0da2217c8b51ed6066484941df8366400445a81df085e030e7b580c3087d10be21781df0366400408288b506b60da440b84db0c4e19ec7138fc923ed10be0d988b5239610c478a8c65120e1c1a0efc42f03be10c62cf85911025077e0d988b5085e472c0ef442f8366400408286770c51077e0d99001020a22d464a923f161218b431586730e0d06ce45a81df085e3a9c45a81df085e3dac21890ab0bee1fc4036875b1206)) (q (ReplayFast.packedGroup 6 0x14f2351ca6b03bd0dbe33f836e89271dd42b9402b80562d321b1c4931d9d066e1b1819a8a5f18c429745c5a0e6171234ec6791db91a660148c748d1317d47dd468587be4182340c665158119ee33891d68cef0fcc6754673891a5b62337c8b5250d0e9e2fa83a681470b44051439f873e0aea335c6fd13010f461e8822685d70bac5024661906e5a72054c0a904b9195e4da82208ca309f4165464d9a3a089a325d39904691926aec85728c8b512c0dd4641aad60882315d3f10add188e99682ca8c1730cc11045c7986a080a091c12305f9170627b8a208af31adc08f45718d7e047a2a7c4f701da3e6229cc1df0a671f6417e44db8256267a269cbb92a4a22fa0e2c1c5113e27dc1e98b6a84ab01c4a9f940328420952250c3bd07be0f9c744449d9f1201fc545400380064502207c003081d121e001894088f7000c6ce447980063282232c003124910fe0018ce08843000c21044338006273200bc003002d060e0018182885f000c4d940d980060362216c00320a1029e00180a68853000c9604425800621e2211c0032b35100600190bc87fb000cb1a43f780064e8a1f7c00318610fae00193528793000ca1c43ab800650221c4c00327210dde001938c8117000c045436b80063d42194c0031b8d0c8e0018dd085fb000c5c442cb8006301a15dc00315a10a0e001868484f7000c60f425d80062eda11cc003121108d60018c24844f000c5f6422580063ca2110c00317b9080e0018ba083cb000c5b741df800630620ddc003182106ce0018c2e833704cc6b3416786d210e20aecba30d8e2e620abc5eb1c9104e632f8628822722b46469287059e021ca528413022500160018005023e2fb42f58ce1184a401434a41138ace170495d865a817712841b088b1000a02ec0498113078a066c1918437087e47b40db819c822702ec04b84a11162001410182cb2aae02ec00288b1012e1284101832725e223fc74c40bb86c200142508139116202ec08984a106c200142bc8dd2817750c405d86c8827312841b088b1000a0f14089827904e250c468a91ed04f60672089c00300ca0daa084c00306d501962508361116201941e281091f2e231c6be83231fae05b494887b309ba0342084c3610942019425c83be8187001446a8f090186227c5348d4711863ef499e40c38006307c9738f0717b901962508361116200140328157086d019600288b106c2128403280bb064e4bc447f8e990c9a226a05dd43105aa01ac809406589420d84458800501760b2c03240bba706044a032c2b111fe0d8400284a10af23b341e380651162030c978884b021202ec09587c902723c0c0028dfd113e29a468095bf113e29a46a38eb28273000c60f900518323acc40e82348177019406180bb25e1042645892f503ca35c205dc361000a12842bc8ecd078e083408580bb113e29a45338d471f2225bc09c884b0216001408f900f211230147598689103a1fea05dc003000a047c5688c1f17da40146708c070bd6403c50789ad14264c0434b8695104e1fb450b8eff0176153a061c361000a12842bc8ecd03da104c064406589420d84458800501860424978806502260b2c1128413078a3b34064c3e9026d01962508361116203241e2806528620c8c8fc406586c2128406483c5077e22c40ae832300c905761b084a101920efc458806501860d8400282d500d606740689290819312841b088b1000a1a04001810b02124bc438680c3184a12841b088b1000a025c101832305823b341e38167227e0324809806d037215c40d98bef206225840ae912717bd06ce0018c25000a047c39d83ef0ca204ac6048ba3209e2dc45ef80e525c5059e1b080051162128404b820306463cc2084c0c309420d84458810902ce06cca18832723f106ce002901300d606dc79b88c682cf000c61284a106c20f145ab88710d59042606184a106c222c40028113044a04241e24113886e127421f410981864bd4080cc1b00064ba207ac34d0a9d030e25083611162001404a80930186079408084390af23cc2061c00306c212841e28c251162030c12382711d0e29f2061c36109420efc04988b1003e13dc3d68fd700cb12e421b405786d2280202ac8110146203a017d1910ba9008633c8dfe802b1f4c1948b9a800723f40618055000603d402b8ad5002a11e448390d50802240c6908065005e00845b08f930db626ac5c940f580aa005423c83eb0d76240c69096b315aa019408f802f17a22f64a3e8a8b08f601fc5c940038186044c084800301ea089a001c90300ca00bc4838bd500062f4402a801508f22e4c744807f04f20d94545901d1ba5044e061800300ae240c032802f17ae241c061802f156e2f4402a801508f211f41a7802117aa34bc5468a8b147e39944d68d47139244a48c39231126e2bbc86a89e716c23e4c3208e511e1620a4269888d16a213bc10787a88007044c001810992060422089c9030a720426032802f23a1030e33b88a308020fdc00a8479120e44da018c5eb086225f40898a4b00610306002811e813b55547b48515159e334a04cc9ad0b0902461c4875480631fe462887f680331094238889b090e55541c49452802b026448380c30032296c15989071206019447e80150132006402a802122aa2a2c6a380911faa030404e86d90846240c03280150132006448388fd00aa) (q (ReplayFast.packedGroup 6 0x1bcc2038e4718ae080a230c15904420b2c361861f14c623e40bb856f04521fba0acc4b1147a06ea04cc4b10376056412e83470406026423084710c3d11860ac843304ba0d1c101881908c102660ac825d068e080c219881901321186230861e813307940ac825d096206ec21983470406335c17e83cf08aa0d3c165827b0d8220146d2809911f215bc1148821103613841138e7d294a070cae0481b8dea177c35ed5c1019d02663608221046a1af406085fd013215ba402c8ab0d7a1dba400c7d903bd02661a382cb0576089c21f8099154905660ac861e8ffb152435a4159896206ec40c80a702b215cc1a4820311f215bc1ef846b068a0b2c46982290d8211c4239822119ba327437987f194061c4c68c4159868a0b2c455845b0916298c469843702ee06e463e86c111f215bc11487ef0fe21bcc0ac872e8fe322ac22d8345091610dc1ef83e722611fbe44887132aee23623f6c6f300e1006e0ce801b01dd1faea8290df02d91f866c08afa8fab0b2c38987d38bca415a3e7c8ab2a4d1f2621387ff02ee15242b847bf856e0ae400b47b98e8e1d0c0434787888a2bba1eac3d503c91db615d8b21163e270c577925507ba42ea258c79909611cfe331865b1f92148c6a246ad8d6a516408f45a7a15229eca7286b88aff19e46c243258bea3a4a066c0cd012a025cb6540cd80ba0c9406688a50afe4c7c2d38f391951169e2d388e50199169e02e80cd112a1f142d390ad010d169e40c87ad0f8e145c28087af04fe09442d3461f886208d22d3c0712a7e1ab22bfc8e9019913765f5881d17dd12c613d881b0375033647c80cc867b2d9c8448b62819b125c02e8359019a4c6c66288f3205e0cf404340cd80ba0c942c0827f05023a4c258873f1a4a033465587b88963160413f8e9311e621c45ab949709ba00fc6924431903a09ea192c05d10ce42b440c88ff115a219c254960b1a4a104c7c6425f8e1a05720f0c51d1c76187a0afc51d1dee546a0aec6cd0bca252a02ec20311fe2e640ae857f01821e1c3eb83c7070a11e45ce837700962bb451580dd172a03ac5c986c3048e017479e886704023bcc3e28f990a120c9202ec8ff0afe080c5cc815d0fae2e741bb8787070a11e4025824711aa28ac06e8f09172603ac5ca83c71f66086c57689cb171e0f4c0608b9f03c201745c888b102bd091e655934f09e5057e02584b1048e1404074cf71010d0176361815f0f261e5402e817f022e1a5c733908880bb1b0c555890d121e254c4f6825f1a02284c71f805d01d1097e5078a2d23221c44837415f869e1b0c50b8951086225f45078a2d1406046450d805d0b4d057647c8ba311fe2e645348d47018226fc415815d11860bb45388a331556057c38a825f0f7e31cc443876c8f7f097c5ad815f0e1a23e45d18a691a8e23fc5cc80c102ba230c220942d115a1f248948b9109223dcc47994a511de574a12fc8f9174629a46a388ff1732080c060815d118626fc40c87bf173634042bf8b8f07a6097c0d68a991ade2e4a12fc8ff173203040af871514e228cc47c815d0e222e8c5348d47137e20ac46182ed285a299c634857f171e2aac59a8af316822bec803825b04ce2e7443387c682bf29c451980c111fe23e40ae8b9904061c445d18a691a8e26fc41588c305da2064a1687bf17361f245338c691426360c2bf8b8f15563bfc3b38b3515e62bbc5a087cf15ee31cc18383d30826401c133825f173a2dd40af93628f9f22b406081c902fa574c84747c994e228cc533896f14d2351c6c1857f171e23fc5cc8aab01822e540758033211223e45d1815d137e3bfc46182ed168515fe47f857e8f373bcc043457f8f3615fa3dfc0c114d223e46a38ef1174515fe5cc8aab01822e5407585eb0f7e29a45338a711b0623e46a38a1312de28cc5d1815d0d2a464477f89bf1f4e230c38884d10afe2cd42ab89f316511efe10187870fc6171c1e3888116e91e6e01a85c68f0f227c101477d84f6077ca28878d11c51de613f8cf086e300e41b840b18e1e02c23a9c7230ea5101600f84048e6b1c6439a4777803e1fba3a6c48b0e9901e632f80788e0f22d488940558cde0152271c89509c51a2639c868887f701ac1fd46878d0e1c1a384c68711711c0e34387088e031a1c381401b8d0e006a0cec68703391af634387008c0f1a1c303456d8d0e15b208fc6bd023d1ad635a811e8d731ae408f41998332047a0c7c18f023d15962b2811e8ddb1bb408f46f58dea047a354c6a9023d062e0c5811e8323064408f4197832e047a359c6b3023d1a9e353811e8ddf1bbc08f455f8abe047a379c6f3023d1d1e3a3811e8e6f1cdc08f47338e66047a398c731023d1bae375811e8dcf1b9c08f46e58dca047a2b4c569023d1d0e3a1811e8ab7156c08f456b8ad6047a2b1c563023d177e2ef811e8bfb17f408f45f78bee047a3b8c8a9023d1dbe45b811e8eb722cc08f40b18d8602c23abc02718c5020636680808eab0d245aa47538bd630f2202c3e308091d46241896880e712e4039474d87d2567212ac6cd21f90276aaa825480f301e404e4749958641da0b8c67902e11cee20494c28bf317e4491471b87d240a236dc5f519d10e1e1c382348d9358a42b946bfa1ce089a02ac8b500a906be33881ae8a6b179429a46bb80de391235bc0dd1bfd0fb607b83ec8d5b03dc3df453d9536) (ReplayFast.packedGroup 6 0x29604a85bf014914ee3ae934e83975c3c3b1876b09e21b5c0e5897a8a73042405483cd07a60ddc02087dd16d114ce2f591c923ce421c2da910b1c3d14c606e83c707b62dac263c6790725129e3ec87d705f90f5e37285f7242904060188101009a03741eb86710d6d0f5e179889f14ce33e43eb8c1d27524552179c36d07ae048a080c0dd0a7200c606e850327d2362c25181010df2364417980d51ade30dc3d8881905e208b4a338031094e09ec0ef8203044e10fc3c6884d11f215bc8aa8a8d151626bc4d68f910fee1524827837f0a12224431c44a78062362c0808d9105e635bc1789467098e067c28187b1045a2064ad18c3701aa0374251802127d21be445d88f90b8e38d444f8a6914ce29c46cd8f9119f236341bf8001111e0d241a5834d1226274422982e1094e308c95087f8894f455425394ba8063037425180210a0630dc0188c3509f70f64578403181ba128c01081011b220bcc2818c371f9235bc40c93e90c4e1be413d81df0406079411382cb0f1a21341e5825d11f2298c2b786492d4e2a345458d831f221fdc2a4803109bf1dc408f4101a7d2040487241f78b8e31c457841019872040433882388203030406e805d020207dc26f84fb01ba128c01093e9182e2dac44f881d14d216c46a38f4d242913ee3eb84df81ba128c02e80210202030413d81df03ca089c3c685eb09be02ec12e8347022a44f44be8a0f0a62403a26fc0dd0946089c2f581df04f61e3426f912507d507de06e84a300ba008408080c103ee17ac27d827b03be07943c683cb021e02ec324967b07d513ee02e83d9291a2dac5b680bb0f1a2074324967b252907de11383d916c500c61a486710d461f5c15d827b0132079411382cb087e21342f581f70f1a00c2010c0dd00960082087d3e9021e439226fc3490fae15ca26dc22d08822442258c5730ade21343c6853320a635fc10143bfa9d2407c1df44a58ede066435c44718bf61eca199c6e70dd601c214fc76f032e1cdc129c43911321ae2107c3cb03c9068e26f833282b31c3435c4099813210c44828234815f179434a82970aa613c40d18e1a813302642b7843111f208d204cc4b1037620641298203013202bc26d40998962026413d8471044205641298203053e06ec10784a52b4e10fa252d5a70949136e258809904f611c4110825304060a7c0dd8431046a13ec25280a72a35129640c921d044e178c72584a514050a7e16588190d821b5436182350ee211ac4694253841e0564238822104f6235425881bb10320a7c2b98431046a4e74129811b115617f493b84c991361aac1b4425386da088e45587af0f5a2a242cd88cf0e0201ac0dc8253044610f2252ccf912a21fa446c429f801a083e13d8819096211c40ac8431046a083c0348a8d135e281c0dd87af045a1eb42738fe91e4a357c101822101320a7c04b8093094a356c7bd822704ba528467b44a583ca0ffc0258fb2853f0884116827b00d22a344d788d5037609a412e8f7b03ca399473d825b053e0ebc08584a189ee0e3420fc205094909a613c8e7a841f06ec7f487ad1e4a082e23b8c5509ee0e3412e846f08fa14ec2b941a185960aec113843f1a05056640c84b10376026423885390faa056430f817988b60a5437a86f31fd201c20acc4b10376026423885390faa000c0ef822104f615cc105825d0c3e1e3462f8a8b15622724546897d2186399423e82cb05761f4c410881f04d23d2420f82b705722c7c489815902f21b5c0d0820e84d311f440c844111a61bd43798071049a1aec1588427034a05644b68b1f05fe0994785420f8e3a17446d3420b8ae612c40dd809908e214e43ea827b0006187c11081df1032235440285fd0c620e64146878d05960aec3e98821103e09a42f485e7041e3dd45468a8b152226bc52189c91f2228cc6bf82030eda0ae43ff820b08ee120423f84c90b5a362412d84a11eda03da105c5fd0f92107c3a187470f721104839840309b6082c46944c9923e005c4fc910e841f1e34386871f0e3a083c8bc8a8b13923e443df87c8841f1c7438f878d057611dc23f8b11161e247c00b89f513e20ae47028a4b135e290c2878d8904b6083c2c09119040509a63c6897d142e415c5258a8d14821c7c38e9179229e2c4448f808513ea2c744f8898f04d2362428784c92cd11f5613d81df0faa0882402c227087e544a3e9c3290fa61dc2345c50109ee07f697281fd19b911c6238861e84c7098cb1e409b8622026a238c4b103762064238845b052a03746c8853888e312c440c8471014e06ec469868b1a1d11c62b984b103763cd4238820310323fa402c82fc8fdb03740ef44fb887e0ca4a8d44e18dea1fb2230d6710fd510162fa865f0a061b148bb8d5308e23794037868686af295428e8a9486ab17f444d41d1868e15cc05d825c82b3208440f8aee823710fc11382cb0ade4e7472386c118ad026625881bb01320564230861f086615cc1a4820307d20d541a78357044204fc1a282cb057611ac9f38a97080e330406a82490686131c27d890f080a2574113843f0236177c2af86f30ee21ab208dc8910d8638fc501896f13c242fc34b81d102351186230825d068e080c25881bb01320fd422a881915d20d0c50f94da88c30564110809909620b2c13d881915b610fc230861f018215bc3b78adb044e06ec22d88d30d82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f640c8479012e024c10183cb03ca23fc16580a5112604962ce80fb8096075a052c235018226fc5418a3314fe26b450386c70126080c1e581e5068e1e6423c82270bd6392401080b10c81025e40c80a511f223fc049805d079a08d4165809300ba0f341e581e5068e030404b80950f3211e402581670c825b2c36185e5009626fc5418a3315023b2c53f89ad140e025c0ef81251c920cc405885b7044e173c28c866d0a8902963cc8819012611e41e3862b01f61d740528203068e0f2c0f2804b02ce190409e883305e211ec1148205119605bc113843f1c62178c1da8c57151a2a2c659810b022e1b4c50390c31f3200ac8a8416f8096025c51585190cda077c0928cf30a8a16f41988c470b9e16e44458579090e294a09ec75d0471029609e819f01260f4c1e6838501f618ac2d1881908f21a7432080a510662e8c36a8e1d14f22a0c67c8a3324a23f342e38b071456405c3b340a581f60e1409e84790d3a1904025820501260f3431583c708f61f5c5ce851b14562bb45ca83b5014a042c2a78540827b024c1e6838508f21f5c5ce804b1396141c7b8807081f702540498479078e0dbc1c283cd17320824286861f0cea01ac07d8a3925f605bc09e81048a1b0f1c23c809306de0f345cc83850412143423d90c50b2b012c2ed867f19e616f47be450d8c82024c1b783cd173224145d183850c561f9caf285950c6e0e144e5847886df0b2c286836e8c6f01c4a2785d914bd187e862803086df024c10183cb03ca11e44e584790126080c1e581e500e216741b745fb92c62bba2f4c5e3068e391c7d88a8d15161b7c4d690c31a8e32cc85f8963022e2e0a2a1c7230a85165638687330a871b347d8450d8596024c10183cb03ca082404a881908f20f1c036806b0a1a0cc44828847014e150c025867f242d150e23c82cb120a08d404982030796079410483470c56168c33487390a86077c42a859508ee11f424184850ae64b0c7b982fb294a098432085e5245a1b3453f8e49140e1e443c7910d002d165646d9551151e1b0476587830b9e222a2a1c525219d1436482806d00d6211c04982030796079423c850d0126080c1e581e50cfe024c10183cb03ca082404a8479078e012c90b450d812e1ce40928869076113662b4880e89a701c4244c1910d710ec633490fb0f8e09cca528c8685f70ccc2ef828b8ad209de39986b484c34c2407d8a388437115c22c9308821f158c35a40e98e1a533a049c21b04ba0e14049847904c22ecc51581030c9a03a42208baf021e18ac5c783d90f32272c06e864104de2ee47b3925f1d1a3a2c62b8fe710b2215c286426f88de0e32130c7d704b9059e33c84890d6d03a612e838502ce0814100847900960f1c10d89cb0a0e01c40748276820f4a0c08342478cda2844094804b1a0e049404383410762146403885950a89059e0b3810f04ba0e1404984790436272c1c68238848719e4130421b82c209720b3c0a904ba0e1423c804b078e341c0b389f704ba0e1423c869d0c82024c5d7810f0c56012c1e38a2b15da193405284f301da107c121810b1de60ed4043847b264e15a43ad880e82cf09741c2847900960f1c40c87d717662bb412e838501262ebc23c869d009628ac32681032b86029427980ed083e090c08593810c7a071c50786f51a8e134a087c25d070a043c102820108f2012c1e387dd0c8a272c28380710fae2ecc074cfb301d1043e47c80c104ba024c12184790096059c087816082cf2ebc0608bb90d8e035412e8b8f08f2190462385e50c221f74503864514fe1f5c75288c31d662ecc5d3844108f6086c12388b502cd090e0498baf08f20f1c67986790cda190432681030d8617a2049c25d04de176c23c804b0cfe370c1e38093048604a47d180868487024c23c83c70cfe012c10481751b860a2c3e595950b820aac1219494851711e4025867f078e082490b825d055602a43eb82431766145c04f409388f20f1c12e826f0bb6012c33f8dc30412024c043812905f6136431b828a85f711e4025867f1b86097413785db078e0824049808704ee09cc2a1809f09ee02a213bc9f704b9024e025809284df0e1423c804b0cfe370c10483c705f617ec049c09304ee09bc90b8bb3257651ac28a85c08bf7012c33f8dc3041217ec0f68039242d17ee33f804b041205d42fd8a5f0386136414595951b164a0a26cc67f0412012c51582730a2e027c90b42fb8cfe012c10481751b8613645d98a2b1f660bec2a28547242e24147a98add0f02070c2cd87030665136633f804b041205d4156834128d64ccc2a282ab0a8e01c412184d901d917ee33f87ba8bd3097405285e909ce09741c2864108f20f1c02585410a122b5c4c989ad01aa28bc3b387d703e602a45d98f990a363ecc57684f30f3517a612e83850c8211e47258ef914063404284896f145a42fc3b1810b0b9e012c2a0825d070a11e402583c701521f5c2d68aed176516fe0c8811e814b19043eb87dd0c8a029491444dfa04a391a052c75d1b7e173c23c838500960f1c57684df0b5a029226fc6310eba042c9c085bf079a040c85f89ad145e39643b185df0d82137c7b345bf8c624e04085805d202e2e9485f83b5135a11ec5178e590ec6177c3ad86c1023d16b602584f7083e141a052c04b1f661d743d680a5112514ee0258fb309ce2b5c28485410a76) (ReplayFast.packedGroup 6 0x42c51340bf80a623e40db83c708f2025c02988ff059603040498203068e0aec3228819046a3bc43638a7f14f22a0c50389ad13c228cc0a980bf0cf219b432081f1844e001421f81d31c9d054e11a80c105961b1c7788a83146622b40f98201096e574c8cf40bf8182012c50880bf044e485c2f5849b03da25449b1878503bd02fe51587d103bd014e23c81b7012e0f1c029890502a60fba030c78510aa4152029c4790126025c32281b70c56014c1e380a7036628ac0f88479012e06cc515843f044e0b2c315809304060d1c32283c7017e340450b842d0f3a319403082050d3a190472586130d8203547cc9381038d07c6113804b0bc2178c2f582210dde1a7433c862718ca3b6c12c86b4817f283c5458e4711be09ec1ce8c6521e21a7411040538596012c1018347057620641e3823510820fbc5158227087e029c05f8e4f044219e419b8a8b11b234bc46f884b0ae611dc8008053055e0d04424859903e10cde727840b1a8e285c6d688c124623f542f6805f06e627a427787a8817f10fc11387d105960d1c15d83c7111a1e243c5879d066e34046a393011e4636b445f88c124623f5411089370d820dd433c85f712263b6c35c811702ee02fa19bc88d141e2a2c4808fcd11be0cdc4a1839d060727bc837864283e316742a341b7812e05820a9ca2b0096082433f9307242e58240f68153210a57f4b2b41538f0601cc2ee95fd109102960c89429038e177c076856b023d025e23c8093014a0f3402e8ba502a606dc87c8385218a025c1e381f10553012c33f8fb315da224c04384f31de6107a0f8c479070a08141e381d7809633cc5088aed292a145c2e041b782a6024c05283cd00ba43da0a9c47902a6190401881530c8202941c284790d3a43120a9c093014a0f3423c805d174a0e1404b8819078e18240a98835218a20cc1028ba3009604f45ca81b708ee0e7423e803d17224b0c68382390552021a0dbcb95009601745d2955105121b0436a875b17321f5c33f9307173a485c9c081ed15da177c35c4153812602941e68aab08f201745d28385103211ec0db8153111e22441cd835106a601a41f88a8d135a1f5c5ce8a37145618fc5ca41b7812602941e68479070a06dc3268a2b186906de0528479070a272c0258093079a01745d2839d08f60ed45cc867f26662414423415388f2024c05283cd00ba11ec5d28385012e0f1c0348a8d140e39944d6804b02a622343c68b9d1f662bb4043887b040206dc0858ef3075e145c6cf41b794562e549838f99173203ac06a853b0c25054e04983cd070a25f42f085e30c9a29442e3413d8cda012c092812902ea021c08381c11a0d0296052813d02a608e20c1c5fd0d71054e09e8235014a18ac04982030796079404b881908f20f1c1048153010e0cfc0eb8a8b0306131423b81b683070f1c40c8203027a029411a809307960794104809702a6021c23c833f03ae2a2c31581830ae611f40db4183814a04f43158819046a11044608a8314f229fc84283c70406024c1e581e50412025c0a9808708f20cfc0eb8a8b060e0d1c22c92c3218a16642c9847b00d2391c1ce84850e1a1e0c33a8669030619041138d6d12fa430c2a187950af2005c0bb80df1289075e6a3807f118215cc220848d098906de46d884b10aa47940ef41538126080c1e581e5041204f411a80a50c560d1c04b881908f20a340e481d702a611044608a7f14f2399467c8303106a431496181b70ae611f414888dd229e425c6c0870d128607c4677810b234a0eba181c0a5027a18ac40c823502a611044608a7919f20c0c842809304060f2c0f2847b108e391c2cc870d14bd054e23c8093012e080c1e581e5014a18ac09e823503ae082440c83c72bfa054c862807108f6513c2cc836f1516351c1f5829f245a00c4110436fa14a391c2b9870d053e1e0c0078669044d054e1e3809304060f2c0f2820908f2025c052862b027a08d40eb88192bca029c0f78a8b0252089c0a98c5f239215cc154c6eb053d07be0498203079607941048d4700fe22fc2b986c103120a7c591922d0c81054e0cf81c90576215442c885703be2bec0a98a8b1a8e01fc4b188bf0ae62bcc36086cf053d054e425822702a611f446b85731f063e1c02b415391ba436438686eb03161ae40e381f10bbe054c57641d783920d1c40c8477124207bc2b9807f088e4a549af8291151659cc53f806911b636048a79097135e09ec425893915f6077c8628973132e0ec40cf84d5044e0e0439190b0827b241441980a5012e04f4315809304060f2c0f282f1040a11bc44984770126080c1e581e5068e11e41e3804b0062341c32080870252089c21f85e30efa0aa4090413d814a18ac419847b0126080c1e581e505e20814114846f068e0aec04b879908f20a341e38905098a0b2c465833f010e00c4320813d151a2a2c4d690c30252089c40290f10bc61f9408b8cb3121a2912094c129024904f685288d90b5e15ca092c66d1421029647c80970126080c1e581e5103211e447f82cb112602940928413067e328c3d580fa824b20641e38479012e024c10183cb03ca0ff447f82cb014a224c09e8341067e130c043812903e2049443a8f98827b206423c80970126080c1e581e507fa23fc16580a5027a075c043836f1396211a1b7c8ad10de23ca0ebc2011dd204a418195b503e1)) (q (ReplayFast.packedGroup 6 0x82433f9333081601c4a3e8595027a089a041c347151a2a2c5218d4712c6497409788c315de24dc1ba89eb13ce05cc319888d163e09943e040818fce0054030823511aa024c10183470576014c1078479078e059c3188a2b0cda0fbc0ef87991da2215432088d9151a2a2c5038a431a8e01fc4b1925d025e2bbc49b896d132a27ac4f989e701020b2c36a842906ea0dcc0b9888d0bce2c7c132821d0f820afc041850e82e7281c4be96190c2902062b98a130fce102c2f286cd20f602043084167802a018411a820f08f2012c04983c7044e059c104867f260e485c0f581ed02e61b043c185dd032619141f7882900e657f4038869d03de190454586cd1f121d6c05285728327083c33f801500c208d410182bb00a6024c23c83c701d63b440ef86410bc61b345a2840b0ae505ce10781670cfe11e402583c70412485c00a8061046a23541018053012605cc41481bb01d63b440ef947b0c822154ab188d90ae62a2c053815d081505ce0b38015044e018411a809304060d1c029820f08f20f1c45f8eeb14f2212c42a8cf903be3e2407585730c8a06dc1f84167802a089c0308235041e11e4025809304060d1c02983c70596059c33c80210c8a0fbc4148fb31db605cc45f81b71dd629e44258cf907e23e242b941738d821b1c3ad85f707621ae40b9808682cf0054165822700c208d4101820f027e024c32085e30daa1e9c30896b706ea3a2c4618c79079504862f18175044d018602982471a1e018400a80a711a50186107847900c23cd41a0812105ea328a090c479041e2414030869d02ce19141238015078e048410081930f0a10b491f911703bd064e00a8479041e2414165806111f218ac37787130d82059c0498203068e05d411385eb244e25f41948b1308ee286c2b98e75032505d651581b2824319e402581750c4a2b32030c8f90c5619040b38645048e005423c820f120a024c1018347078e018423c820f02ce0484515801507dd048623c82470dea01c41a0877111aa059c687820f00a624140258015078e089c21f85e3065256ac090842f054a0686a7184d48243012c7d983b12bb6021c0908ee880c31b0416587130bca1c0403082050386077c7cc8a2b0216089c3a9908882cf091c687801508f2083c02989050596012c101813f01260f1c3cc89cb02ce23e403886410c56067c10281a10d821bd40e1871319e63e64336810b044e422462b89ad0796545a0d0c04b02ce1e64165834701724e7446985730ee211f43ea86c314560682123c06f00da0e34107801509b211e41238a2b044e130c482843f11f218ac036804b00e655c4194c093002a080c1a3847b085a137a123c4d900da005423c820f00a624141e38247065212ec21f44c38bc2178c2bf8220897719ac09284bd11a50a96aea82a4824b19b40258dfb0249091e037806d071a091c3b884d900de11e4107805300960f1c75f84bb11a5091e00a81df11f218ac037806d08f2083c025809304060d1c1e3838d0c8a3afc03084bb098617ac123822689b323e4315801500a62414165809304060d1c36086fd0de6165c2cd86410bca1c4c26c81df00c21eb40dd44d9802a0b2c3898641041e11e4025805314561eb42a082270c8a14243a98ad683d30ec42b19153023e1ad40f48b2e89ab0b24a2489210d5254ba229c6d70da6114c48e89d2817f08d41018573088e030467180be852311f414844b7800e060205ac0b50d35107e1a08457059258e2205c20905f6248420584572bf9102e45a820906660ff42b192c3014a01c21fec8b5291e480c04385df0e6e1ad217dc8b50ad20fec90182fa87e3004c3ad866f101e15a42b585631242021c961805687a7216433e43cda4a23f3433e88d8879749447e688d910ae2c1a1d8c86909b105861e5880e802b024c1e6847907a6083c1e38015173203ac1bb401587a6005432080dd02c1005604983cd041e11e41e98a2b172a405c02e8ba5002a2e8c555813f078e178c36a87dd0f4e16143228e4b135a14ea076c04b145619fcb04921681d7082433f81d6802b00542208093079a017402980eb11a6229c87b80ec81d70ec404983cd08f2083c02980eb0c810f4e56980928797158c038439ba42e07b40f5867b00e201ccafe40f183aa2bec033817f0d222c644be4015873611e404983cd00a6083c0b08ea31e4a0414078801501ba2e721d8c6ff07610e6e23c8093079a014c107864107362e8c075c0eb01db083c23c804b01260f3402e8ba500a60f1c2e38377076228ac4e58aed04de08145ca87ad09ee16b4076810b270200f437a81c681d701745d290f721f2229c5158b9506ee220c48289cb04de1eb45cc80eb11a6139c3608daf0ec50ec604983cd041e11e41bb89cb07190e76379939c8737024c1e6839b073a2e621d7ccf921c63cfc57d439d841e082423c8093079a0f1c33f85c703ae0dda083c2090cfe33cc98381070b2a04f21cdc47901260f34320820f078e1d7436a87dd1186191453f8a07135a171c5158b9501d614ec791405380a6083a0abc157044d083e0498385041e080a1b7c7390a4a1f3432982732949096608c8117002d06de39185eb0fce08d445f8eeb1c924d7458b8a791096216442b87890ae6152467c88b515ea3cfc2bb8dea817f23fc1654097928e243a029c053017e025c47c884082a717ac36190bf0c22) (ReplayFast.packedGroup 6 0x1ab42d3862684ef159413b43019a6e43645f242f5883201c215fc70d0cb60ab620a93e519310a962fa8105160a091e1388a5c82530e6400a846b0252234a121c89904e2374a0edc1db24cd087e13f8a5c843b1eb47f485051e6a4eea106c84500e23cd431481c111a507be32f8ed0839f09742b984331d3902de48282cb039e1c4c05b41cf8596077c3f3945103de088404c82bb11b22a2c5098f912d320ac405b84870bca1b0c1a28ae70d2e15cc0bb88ab08b610f205bc0c1059615bc0f7822103be1f9c04c878d057615dc10e8a8d151626b47c88f9b043e17842fe85df142e089c21f820d076a271c31c80b70a16073a10fc6f30ee2087c101846b0486234a10fc7710de6077c3f38099018215bc10e8a8b1f223e6c2a4811f02ee1ad438694512d322a445198a8d135e0b2c0f782210f1a15dc10f8573273a090e41e81b2843f272415d82b5057240dc02c876d163e1e1c7a4421d81820b2c2b786f30ee21f9c0ef96a71c8e557c113870d08ee17f435a85930abe4e74469857308d612e48528e89297a09720f7c6fd03de077c482884d0dfa1f9c04c878d11f2083c5458f912d320ac42bf84ff0cf2087431780fd040508762f08899206e285c2b983471c1e122c12e420f85963ddc2b741ef8bee15fa0f6c77100de01b4ab88c6508b607a2030c1ef0dfa01b40f6827b114e55c463288f9058e12bc25c84bd08b615bc11383ab0ae6083c030825d04861fca107c28d0f6e01bc04592850a5a0fb20f7c6fd00de037423583f501fa3cec8dd895483db1f9c48286fd040615fc33580dd0bc2089c21f81bb085a23e40f5c7e70ade08a47189053151a15cc4be87df068e0bf4793825c836b23e42b741399a6e17dc3b886ef0272343c22d846f11ba236c46f870d0d6a1ae42c785631c06189c31694510e7e062a09cc13911b9069627a8f5c83271bbc3b888d30bee55c441c81910b7e170c2b589211b3104e669b870d0e3204e20c5c06917d504e6377877111a617dc35c86b5032655c441d85690ad6200c0c581b5031e45ec043862d027214ac7f593ce83271524aaf80dd1d6a4e5c7558bea830715a435a40c9803e0da4245827f077a03241e241738a3a46b20b7c1e504ba083cae7820282db15bc28e87cb043e3424195884b059602640b68173046a05bc546818304ba484c62f88d911b609342b9871308ee0e3422d81910869060ea52851d1a12212c5a38fa882df14743e5821f14aa0794a528d09065626bc0b78b472a56196a0bac5e50d8607e20b9c51d0f96087c52a81e5294a342419582cb1c3a29fc50389af02de2d1c32d90c70f721a14b57820282df08b412e92131ef6093c1014167aaaa4b2404641538eb65a0c3568396827b226496481048253023c09482fd11320f3c7a381e5060214a2094c3c7011e42cc17e83cf03c9044e3669210818f01543bf4093a81e21ec1938e9a81071dbc22a83b10026248404381971d29014e3ad856b101d00ee03f8f0c802b024c00a8203068e014c1078479078e012c0308235007615bc06080830c82179436688ff0596031c515812102525ab47248573013222c4ae988110226203a094c1df0f1a09ec45695d31022203c08995d505560ab419f84748243080409440c780c20f1c23c820f002a00ec2b7808311fe0b2c06082350c821b3410182bb027e089c21f80b315320dd44618e8b1a8e07cc50781528167280c6808a0712de28b40594083802a00ec2b7820f08f219e476888ff002a00ec2b780c100c208d4165820f08f2024c101834700a619144148ef114f227840ba80c1046a0b2c3638157000a10b43c285490952077a01dc01500c208d40498203068e0aec1078479078e00ec04c8229010619141f7842d1456089c063822101da0b2c7168337151503b633c869d1456012c104839b260d031e00a820f08f2018404183ef1456089c01d842d013211ec11a804b0126080c1a383c70242150c727897d1c920b2c53f86c1041219fc07683eb242e01cc14f4083802a00ec114809908f6018411a820f08f2012c0498203068e0f1c4e580310c82031c7d88e470daa1b3454582cb1a8e082433f933301060fac90b80712586123c0f740c79396012c10182bb018e089c21f85430bc6082433f933301d60ccc679921700e2077cb0481c1168a0a7c2b940c784060d1c15d8a2b0cda077c06382cb041233cc04081c30249031e3c6922b0daa1c7c38e8a7f2aa239245988a43090616346c4408384120ccc040c16f027900ee00a8061046a083c23c804b00a60f1c040870d01061b0401d8d6f0c821b5436682cb0eb6102c104867f260e064c9ee8183044d00ee04186c101021c3400a8061046a083c23c804b00a6024c1e3864507de20a45158227087e1c8c104867f260e03b43c1875b19e6485c9c080730bba1ae4afe829f09c6031c038857304e607bc01d408381021c3400a8061046a080c15d820f012611e414683c7010619141f78829145622fc113843f14f21c8c395872d041219fc9838cf90eb633cc085938124a2035457d894319de059c11086e50bee1ae20b3cd6b117e29fc73289af140e29e41a385e31c92185458c950f0f4a24f47858381034a0612041c08100c20054029820f012611e41e38d6f0c82020c51580eb087d020e3cc823511aa080c15d83c703be2154ab18573010608e46b789cb0096))) (q (q (ReplayFast.packedGroup 6 0x11f41d4429d8e261c8c5d78bc317ca425c62f948118050706482812d041a01ec0e0939b14ce33e414e896f19f2071403a873b109607b2141c8a703da079c43587b88383195c9cd8a6914ce29c46808cf912de28cc9f5829d0d860a0c0e090ed175501ee10683f308d6241409688ab0aea0d6c50482571b82090406a96710efe437c23b848f238205642f283010e261c343918be500f609f2180c8dd151a06cc5038ae512a9083600a889f14ce33e4106830106731f7452c4301841a04b44828015113e29c45198a6718d233e45348d9b081215d4357846308ca4e2c482812d002a227c5348d9b14ce33e46348a711466083420485750d5e118c3868301115636347c881b30bfa005428e8e37021610542b88549095a01141f2910506722da21f2cb6d07ca052a231c39f002a22ec7238bb516da2e7c1a388e1132239a492a82e908c3114c0fa420d825a241400a889f14ce25bc67c84610d5e08340e2914f00ea3f2c8cd8855128627bc2328015113e299c4b78cf914d234040e08ba9171e2d745d595c31ab615342da420d920a118410688a708c61c340d981e78bfa56c40f38f3d082a3f942b5857088c7118400a889f14ce33e414e420d802a227c5338cf90d5e1c4c106829d853a530a230c12d120a10242ba830102b10c9e0c186b9032e021a180c015113e299c67c8a690d5e1b0c38982db014223646b583d284af11ac455835b141211846e041ed87e611ac453825712aa014c37a955528da05820e2d4bb27f507064b78cf91f124fea0d0c4150ae1061e937870d0b0505660ac813988b604e4ab884630bbd056645386f50de6319403882c9034104e622d88a711a655c42df856b0ad2202c1b489211c1d04b609681c10ee21bbc0ac83270cbe04e45468d83030e25540e24187802a227a09cc905299e18340818139297505660e086ef0ee204b44828489002a227c5338cf902b2061c3ee9396830f1bbc2448015113e299c67c85f7298623640f6884b1a1e55c40ed8ed9030e3cf20edc5f703b505662fb86310cbe1d248a294c31f9205620e0c12d038210742dd83010a723432244c46b07e6229c09e957101fe3d1c9a2835e8603229c20e890506520c0442588d72986095c4aa880f0dfe1bf46df867711d618849eb441d8cd601e46ee41c1825a241400a81c104190e26a6787130c19083644f8a6712de33e4194830111ae4fac30a80a8838324140c9c749036504b6455812d08ba3cd44aa81b2825b22ac00a8193025a1bbc2fb939d1e8a07041b4889f14ce33e42de8e4c838313d4713862c825b241400a889f14ce33e4534840903820ca41808377194e04b41c441c1802a227c5338cf908b622ac32f85f50cd6083403585f906d206cc20e8eb5082a1c34720419388b622ac0e086ef0bee064c24495708383241400a889f14ce33e40e083290602212c23b81b3031b116c80081632ae20414455861f1c1e10e405181a50319187e7c383688383197c2fa81c10dfe17e4a23413988fa04e230ad26f06e518369348bc282475594091460994562da20fbcdf903ed03ae1ff80ea8bdb00545cf8b8f172224fc44f45e7970e42945bb421797a243bc8e48a8d135a360c7e1889f0a121f8c5bd8c3f15fe005202cc059042e49ea2f0c3990e46421c86c91e708ee249c90d805a8bb7391c882870d0ff917062f28fdc8b7b391c034870d08ee1ad417c969e8b7716ec9cd8a6719f216f4a67872317d516f642790a523c516ee5e78bc9174e2efca13884f007902be36185e50c221d7415d843f0b1e02ba2d7c11d039b1c540e68766823b257457d811d0d95169e83d860d142d167636187110c1e1c3c8c8854d0b1e1c5a2cccbd90fb62dea2cbc8671abe20442ff87c68b2b3a242b9458f8da63412050c5e51a020282277c77109dd16367b683688283050450b40a19426184405082968b0b1de42ef458394ce31a48c1857f821638da2a7c8a70de6043a2a3d4a504fe1f1a1e5c3cb0ecd0e7e1cf8aaa8a8b358455d453b9b260422295c86516425ada294d41b179d14960cb87370d71143e5e3805b173914365ec8b9d13222daa285d4511a6113be2fe8eec89c7147471d951a89bf160c3a244a98bba140425444d990a6442c2dd8943121e27bc08b906f0c7d130e2c386e28977086458c44b98bfa1cc4329443b897210ec4358038887712e4530843a8973147471e9099294a00e462e436f8cca06cc084851d06de31148e34217842e09aa21ec221044e178c21e44a98ac61682252c5fd18b9121e0c8807088f71cb408c896082c3229c632816088c70644a14432d8ee2118a134cd9319ee0cb413444798ee20d52231c5df1d25094e45582f1119a0644129443da49e0792217cbdb001e2f421f6c5df09490f161b0938307890fae28186790d0505061a58140811710fc11387b70182022c4b583198a123f02153c6270dfa2b320edc56b034903ce46c884b01e504b618c88d712de33e450985eb1f86076c6b6894313de00242da87b70f7a4ec41538d8f0259002600484d116590e6e0c882f0864343647f741c1838218a48a281050e463e0a0e0cfc9073607042318e2106410e6eab8942900d60c821bad4e30ad90b6608482d903650c9e2fb83270c510dce5af8033177d0cfe2b68816866f4b446d5432b9a1a0ca68e488d90e262f9208fc11f21521ae2193c7710bee) (ReplayFast.packedGroup 6 0x31cb5487ad049a140427b826f071a02e40dc81bf14c6100cb41847506e904d609a83e71066229c05c8d0f08da12bca5e92850a5904d6453845b0c3503a6063807501d20d641ef80191ff223249534103a0e60efa074c18700ea2414074804d0a060ba42fa865f054d03a60c382be819f03947118f7b08821192063c075120a03a47f98211113e299c67c896f026a031c06781630462533c38c810303da55bc3f185e68207533c0e2810308fa062a118c77108d6095c1ad84b3087259c40c8951905e213849ce41ed8ee217f47a3817282c71dc42358c050c1a391c034835b0e1a11dc21c82532ce24e74a8c84e0819f11ac1c482b31156095c1ad84b3087259c4067951a818f04d41088075018e07b431d40c780ea04d441980e91fe6227c5338cf908a61c4c69b88d908ee212c063863a826b241410880e91fe6227c5388a3314ce31a467c8a691b363a2409a8453046e058c38c83d082c7114c482821101d23fcc44f8a691b36299c67c8c6914e228cc7448135046e1c340b180750bfa08c4ab781a30d82232c2cc82cd1fe6227c5348d9b1a0227dc1a280e51a863dea1a2d4f716d508de723846317b508c60b185fd08a61dc409a821101d224147448ff3113e29c46c6800114ce33e45348d9b1a0211e41a284c9299e17b4a128ba716be2de48cd871f1cd2494457d8237046214aa229c90501d2188a0b1c135120a03a43118ff3113e299c67c87130fc6391c5c34135842203a44828e891fe6227c533896f14d2366c03a88a71066114c09a84e10de612240e280e9042224147448075114e20cc2298ff3113e29a46cd813509c21bcc2448d0102c61812244c4d50ad20fea09ac0b90272110409a41639d1211e41a28163026a50945c88b5f088239a40728465817208b43608a3521d1058e09c86f502c5114e03a8833042203a44828e891fe60e6e44f8a6719f20e6c38988d9109642da1cdc90516ce2e645ea8bc301ca1794910939c842301d41088019119235ba108c075030e0844174c0dd0202171a159c329194e213c93f8bb500662faa108c07504221bbc29742118422061c0748ff3120a34343b282b28423037403a41878fea01d2074c07501d2047e235887681d30a3403a8799120a22ec00a80e9073e061c1cd889f14d2299c6808d9b1f2233e4232811f0e261c6438f871d0206405c5f58b6317a2062c24190a5109e03947118f7b15ee247c174897f13f2114c11e86170f2a0844ac387fe84a7232c1294465802a227c5348d9b1a020e7c5d78b67194e2e645f294ab17aa0cac0728e231ef638fc8ce82e909850e6e0c382bf806201d20c3c90501d2005403a8465113e29a45338a1319f21fd44198fe9030e0876270826f0171061e41988a70e260ca42e0884b101e49842a48d0f0d2a1b0405c40e9802a01d40c3848901d2514410e889f14ce33e43b2811f0e1a0ab43eb8bb318be2f1a156c5fd03460ab412684e0855b17f40d188cb0f5d068e22d87710d720e6c14a411f802a227c5388a3314ce31a467c8a691b36047a074c489030e005410e889f14d2299c5388d9b19f231a451980e90e26047ea678f9d08c615d2074c21d002a227c5388a3314ce31a467c8a691b3601d4244818708f217f4074824d09c2047c5c785ed172643dc62f845b273a0da423182f1003a148c15f411f80ea227c5338cf901d208b423c83450bfa1dc45348d9b06f60dfc22080d511a60bc441e82ad1c6e1c343a38def299e068c2df40e98bfa1dc43d787b1107e0bc4270811f082a06440748e36891324145cc8baf068e2d9c0c38c05002a01d410e8bd5113e327c5348a671a02366c67c8e690c1a391c034822d0e1a11dc3d787b109ce185c30986c10bca094a10ec68f00e9061e00a807508ca061c347889f14d2366c10e87d70c165aa45d98b6b01ca08b46d4421d94ce33e45c78b9321f2317c24441879066229c00a87ad1fd20874b548f25045a546ca52889f068a299c5388cf91466061c4c5844101721b042cd80711d7a1bd20c3c015113e2e3c5c9818709130a740ac8b9088cb01d44828baf16ce2e645548833114e0874b548c5b17a90f9638581b280eb042403a81b2875341cc6104091914e2a5c9f3866b279602420cdd4a50a8e066c88b42c78916383a14dcf27021103ce09580f3024224ac14d40f38c9e19b4a528c428147116c2458a6306c23dcc6638e0f059e028c45381970322177c0438c6500e2203c2e5854e80eb315403a80370fba2ec40798bc5120a01d400a8e890fae3034515939724dd03ce03a803701e61f7403a80150212303c482813f113e299c67c8e47272e182461640f382121f745d88075058e005407942c7806e01d2079c90502b2300420480f30aea0a7444f40f3920a3004163832b113e212c5338cf901e5058e63288ab273a0ec437984d500e103ce3898f8308b603cc0b1883b0b150ce62fe87b9064d0a765338cf914d21c4c050407580ea0422050c6c31f9a0f346b580a0841b17943618fd083db116c455835b02721bd437980710592331ca8284b32a6101ee377813880eb01d403d939b0383299c67c8338825b17f43b889552b6238dc37a86f3129e19da03ac1c100f60834482812d2736299c67c896f053a0ea40e2810300ea425c42581ed27510ea6482807b03824e6c5338cf9053a083414181b28603425c93d9183069e)) (q (ReplayFast.packedGroup 6 0x35c4198031019e03ec1d5813904464e7207dc7f501af0424067c0310ade0b2c10180d7019e1c2c0ef885501f603cc01882210ade07940c387f12d5d03ee1f280cf8062035c11088a70ade0b2c101825d023e077c42a81b31066049409c8573212e2a3450389af019e03ec4e584e0819f088406781e4824b1c4c46c8a8d140e1eb479296af09ee079495d85ac823f035c0188203145600c411088a70ade0b2c0f280cb0e265abc17b8a0281af1fd40c9407596322bcc06b823b06fd00c647c80751c02049408f803100ea3802018c03100ea31541d2403180ea00c4700413588b60bc446582050322071a018c075074a005403a8ba5120a00c444f8a6712de29bc7658a6913922f840b183ff02d61dc409a8c2317760d1c0928c0b15b21edc4e5804b14560e3413784e115da3ecc5f88f090836067c10288d30bbe075c40c82a9012a05d45e7852909560de465984d9098a0cc444585cf0ba613cc056875482eb1dc42df85c3034505ae0b1813f00ea04d46118ba5177600540928799120a05ac0188e0082d70d1c6058ad917c2179497186c3113e037c5348a6714e2340483e8cb3142e31a44b78a33121e02c438885ae82c701d40928063074900c609a8031024904d603a8e01026a04944198075174a2eec1a38015120a302c3fa8be1113e29a46cd816313960a741384163913e29a46808174826b049403a8bbb174a2dcc6388a691a02366c06787f517c1049603a842a81f70ffc469846f097a0492065c1e70a3a028e3a38dee80eb01d405180cb01f64f9c54b8407049220f450f80ee81f7028c01b80ca81d30fd4a6d883d0739032e07480cb00ea241409a8a8d1b0606fc07d8e89172241d45bc40fb920a01d405180cb03e603a407d8135151a058c4d681bf152228cc50383e9027e1e644e58c55009630cc3eb84930b8e305c1a490c301e64ea45f4861d0bc62b5c0858509071a08140b580d50c26139c8b881ca82c71dc4419813902f207b4b4b413581d2032c3b880a300ea24140df81351d12058c7238e792996143c419817882c71c340b194ba82f30fa41d887ad20e6308427b80f6826b241403a80e90196028c4e58c5509c204d424f88d90e1a058c3eb93a882c717f487f416194c606441788178826b20cc62a81390ee202e409a8d0f08da11bc257856302c2454c8e9947b2686090c0c140fb81f6241410b80e881f703a40658075120a06e40e240e9802a343448280fb1d12062c06580a301d255bca678225297503a607480fb0316032c3b88075043a138446581631c620f447ed858d2a3508962fe8a50843b03ec0c580cb00ea4e7410e816281d303a407dc18b002a07cc0658771014601d44828225139613841298d0d299e1c3438c82a70bfa19b435c86b5188e36fc65a850701f50a9e5d58beb214a2efa129c0cb014601d44e584e100960ffc0c580150ee2116c9ce82f1113e08140c88a6914ce341c0e38d9b19f2035410e8bb5173e36a411682af055612d47cb9222844b062c00a80cb014601d44828c05139613841128a6719f218349ce821d9c8e01a4386847704a5062e03a80cb0272028c482821d03150a762208d0f06f614042a5413990661dc409c84e10de6122210ec9cb043909c627080b883e7028c03a80cb0bee1bbc8bf41c59732016c5e140cb838a028c03a890501963a240f98f6508b60d843a682c7040a2a24178939d0f66140438041f384e2071448280cb1d1200540f98713113e299c67c8e47176a0a745ed4271819601d410882378fae4c4a108c833114e42dc3d696a910d2140427b8a890ada20520f9c9050c46032e0e280a300ea1e6448280cb0422127c10b871311b22a345488a07135a28cc62a804b0e261f5c5ec85e50d8616743b38be903e619b4731421798aa1942108c0cb038a028c03a80150422085c6868764842f1c4c0258a2b113e085c5338a4f19f2391c5f54211802a032c0518905194e0cac515827c8197028c03a8833019607b64e5804b1e4a1eb425084f72ae5032e03a8833114e028c1ff81c5002a07b44e5804b1e4a1eb4137838d094213dc05c82051de64aec06586c11a0e1704043889f29c6299c7e882d283db005403a8833038a028c4828bd51396012c79287ad04de128427384f701724aec360906917c90716051807501ba0fac28180d881d3241431140c78fea00c2051c0c700ea028c54b8249065a031c07480a327ce59c45318075152e094412480d507be35fc1ac8905026e188c38981c511b21f8c5468b7b140e48ea0e2c84f02c71f8c5c3413788d6229c41980b922a611cc2c88700814724140638075014604dc0918e89113e299c67c8163037e532c72394bb08f203dc27b830c837f298c1b082c70322065c178939d09c21aa435382c1058a021c0cc85131f8906e65318361058e064454482f10f5d058e48280e9026e048c44f8a671d12031c7b288ab08b60d8431187e3041a2dea09bc0a3120a03a40638075093e315409b86510b8e124c1a4860b15e20f6463889910a1629a45338443088a1034240847f1b363e4467c8e69199a466c4328b0f04261f5c85a8c16826f0f9c22d848b14c60d841638c7d080657f416a838d003e09c40c494bd026e2452051c905018e01d40b180a3030e062e7448f64830f5aa4126821c82c701d4419890501d2058c0918e890735058e03a8833114e) (q (ReplayFast.packedGroup 6 0x178cabd81e4810300c411085e505961b0c03e857304f600f417e801904ba0aec2b78713071202045898a8b152605fc0be87930f2a284c34a8ae70aa20c6c00b407d806209ec03d82210596015447c856f00fa05dc04080e9046102063618713052e47c4723407d86b622ac2358a650fd634ea02ac07b0062015401e807785fa1f643f6405591f201ec3cc80310442080c00c825d068e0b2c15d803d0ade01540678227087e01f43618aeb28fa08440ef4055806200f42ca803104f615bc03d82030032097400a8077006200f417e8801003200c412e82cb0406088403d87990ade09ec02a803d08f21ddc1b44055868e1b0c2f287131c8e2a345458a072186284c659910d0c1e14d40154019806201ec02a8a9704920064a5280a71d25006601882cb00aa23e42b7808104f602443898e47151a281c03d93e701aa089c2f5809f0032037445584b103bd027e11385eb05964174110409180aa01ec54b824906590206018805511f215bc03d8a9704a209249f380d507be0d6423582cb114e02e400c86c109c2088409b85e5041a522202ac8f900620b2c01e856f00aa08a404c827b0102089c04887131c8e2a2c7c883ab11560d8427182c702b6077a048c031007a13bc1d54081806215bc02a827b013208a403d82cb007a38c45458a131f220eac5318361037e05dc1638d7905621b0cb4c87ed04410156018820300f600f4067807d075600c42b7843f044e01ec419879905960aec22d848b14c60d84663829500aa05dc3608f3510961fbc1108aeb065101f6018803d02720eaa03dc03d0211018654585e0808b1c6468b889f0a12383201ec031036a00f40228031044e018411085e300f609ec114807d04ba02040ef8da3040600544828077868e00c411382210bc623543cc82bb059610fc71883b5151a2a2c67c8aeb0232045c08a90c3139232cc03b86c30da61b5c0f280d50eaa15cc09a811a8103011401889050f1a097421f81cf20ae335c1a3820280fb00c403d827b00c20884022822700fa077c0a88693120a042c1da82ca80fb00c401e8d7f040601ec13d806104421e6402282270f1a01f4482872311aa0b2c10786c318ad01f6018803d1afe080c03d8229008a089c03082210bc6241421f816120a615ca03dc03100c2088401e8045044e241441982cb087e01ec0ef8c5500f901ee01e8905008a00c421f82cb10660184110822700f601f612e808121e22a9408581e51e4a16b43d6407b807a24140228061006210fc16582210f32089c6bf8203030e1b0c62b947c80c3031c01ec03107de315401881b5006206ec482803d013209ec216807b04ba0b2c0228227045238c45468a8b147e39944d68f91220a1fe403e83ff0096018433c869d159a01c427383411ef21ea203ec045087e0b2c3db82270576079408a8e5100663fd42f787710dde28dc4aa8129042a448c101407b80620974022843f044e06d411085e3059623541da81eb022a080c02081e4807b00c412e8905059623e42b7807d007a010402580610cf21a740398acd18ca01c427a83412b56027c79e403d914e0b2c022822703ca045401e86ef00f604a43f98572807b0114113803d2416212c23b847d031a15ca03ec90511f200c42b788a704ba011421f82cb0f6e06ec11382bb0442178c04090f1154a18e408b81e50a12010402584ad040600541a3807d02b215cc697847d16262a34545878b0f122c6473289c91226262493d897100b20c3c17f407d8a1200c415d86c3012259a44be8b1309ce286c54685731ae6116c03e409194162c6434a91f1079902060228031044210fc1658227141e26b45468d2f0ae602840ac4045808a11ac43b81b301020114620841c810306cc018804507e6020421688f9120a0b2c0dd856f0452088402082570ae6079413d82bb1882097421990a5151a2a2c548897d1f2228cc2f28cb90ee204b415b82b512aa1c34360925503e90206022808101221072040c1b300620884453804511f22414165856f0e16255412e86c100820a0c68495b1199e079438985e51096529412d88d90f9e2a342b98a071cca1ba4308814524f5011648288f9008a00c406782030102035c11080f3006209ec13481df0f1a1c141f38799051a15bc114809905960aec0f280a30ae60d243e99165016e2a345458a8f135e25f47c88ecb2d320ae415b82b5163e25fc4d2823d067644640de888a816f17f47418f7511b61c3423b94bd0a2a13dc44d865b0f621394ad18133077236fc2b282d70a82021c151832e81030114018856f019e08a413d80990406005412e834701ae03ec08f83ff016e19b44e58071040a32d40e18080823f00c40ef878d044209741a38799051a15bc15d81e5023e15cc23e90a513b62a345458265135e25f47c88b1f1ef65a644bf82dc823f00c4165856f03be1e34110825d068e07948b282bb11761024156870d0f72391c1838a8d15162a444d78f9114663dec711969924aa0b7c23040fb8062088412e83470ade08a4ad88ccf04b605b44ed87b10f5e20fc10540d7818e011606b804481470f9c22d848b14c60d8469592851c1e31f4afe82d4808b00c4067827b032610b41018015036600c412e8347044206ec2b782cb145656c428e81e5294a03948b287710146147471b810b082a15c42a484ad220a011452589670295035e62081b2819f) (ReplayFast.packedGroup 6 0x465c53493011785083e12c83031285082e2e08227026e2e545b18bd1040b1b3414c40f5974e1ac45c740999e1e2362001c15b1532280c52385e503be0aec13d809900061e3471489510fee1134227834b01e907d63b7850109ee4b0cab081d50322540c0cc41f3868e098a0f8c5e30f1a34047c8913d1ab637cc3fb834b069a161c265802a83db351c7c888bf0fee1b043fe41eb89120cca033c07f151626e41a4847d007607647e7806683cf113450640318bea00c20ebc347105251d403f82910076127423e8a7f13722a2c189885726be535407840398072122c0db851f2b7907562458e608397472479f83d2823f22d42fb86e501d2035c04382cf0395035e3ad828a8117011c344865d0bea047a039c1d50d29015e06780c1024a0b2c10181bb02b6011c7788a7f14f226b44f080a702120dac0d992d3044e00142f5854901ae219c5508817044e22b443380c105960bf404587c51e7a48bc12e85171db2126c169803300ae0794025807283a3056c223849d2ce6097423b81cf86ca486a0b5c16b1fc1072ea06856b1929071642f8cc915ed06de1b0949106c6407a00cc019036d02fe00c80be8387006438441bf80321a1a0dec01909b9001600c80048177006405d4065803201920dcc019081d06d600c85b083470064210419f80321d7a0c9c0190851063600c9432831700648e6418780323d9a0c1c019070d05f600c96ea82f30064a4b4175803257920b8c01907ed05b600c94c682d7006458441638032375a0b0c0191771056e00c823482b300645d1415180322dc20a5c01917bd051600c8c1a828300646044139803230a209bc01917dd04d600c8840826700645c5412da11234f48198d78824b00240d9409b916a1b9409283270ad6158c167809a8253006460989bf180104962fb86e502371d6c35a40db9e72351c7c88fd31a9e44043fb86cf126e154c346814081370da4b6940398cba0d841b18038802725bc6348ff511ae2c6a004c00901821f740098c010136219c3e28d090a121da45f3409b8032002406087dd1826004c60086c701b5004e47f800988564e2c023811700121f745638c010e92046c5f3889f126629a45338d83109621fc6a38cf91dfe14ec45f896301521b6457983cc8013042408b80092716011c04d87dd02522f1403f81251516004a094c0470dca17dc0748f3c824b045c8cb938a80271b942fb881910fe004c62a948a8137343400c80472716002408b81090fba29b401e8be7181e4f4437285f71c8e01a4480870d0e5a0494204876f0d6a152444f8a691a8e3e443fb87fb0f2a258c04d412598aa296208dc70d1d6a4e5a076c76f01d900263db80470236045c3ee8ac718021d245f3832b10b2215c44f8d0d14d2299c2d58a1312de34dc38985eb0012464201cc0391d81047e45a88e729f60da401c80870caa3f9416893828237011c3ee81090ce2031c5b48c551762046c08cc5f50231046e5f3889f1ca603ea08cc6890a3a471a08bc019273103ee3918e5681db0ec48a540e98ede1492009c76f07e2004c88b8737064d031e02383ff0d3a4c1c02580ed1f66049c0b88086812317ac8254009801214ca023c04707de03a400c8047018e0b2c11081bb046a20a436a88bf14fe281c101809101825abc0f28a83146629e44f089ad057603ec12e8347021228ac0f840fb8032011c06382cb044206ec11a88290daa22fc53f8a070406024406096af03ca4b3c08440918032011c2b781bb046a20a4063822105961b5445f8a83146629e467c8a7f135e281c10182bb0212315412e83471f9a494403e8091145607940728f7b219208ec58a4091803208d411082cb0daa10fc04883ca818f031c074c01501cf315408440c791fe031a06bc42d01022542063c0470ade088410181bb0212035c54580c714fe26bc4dc82bb01ce00f411385e31202315412e834703b249444be8afb0f3e12ea073c019021206ec11a88290d9a315412e8347022610b41b781b7044d031e00c823510520aec92e9475245a031c2b9803d1e4e089c12e8f3f1202268206bc019046a20a415d8d471b3601fc92e8dad025e48b42b98aef007a3c9c113825d0bc60d1c50b8b390f3e0862063cdad025e2bca023c047036502e62f285a6808f195c05c87dd173602dc00c8c13272a300444f804714d21b246a38f5712c604bc6a788b5018e30541d681e310ce097a063c019182629a46a388c30882353c5338cf923360b6ca53925123ce2ec438980c6819f006411c40b98172195a063c76f1dca177c7b982d1066e556205cc8ff036600641bb80b70fba304c60a80b917625b2403e889f0032304c5638a6914ce351c67c8c6912c604bc9288e7315e60ebca5383d317ce2364393803c81730064609889f14d201fc14d8bc4816f005462a82f28147006432540a198820422048c019046a0b2c36a843f223a089a040c0190692074203ec44f0dbe039c4cd407b825624ac1b84077913e299c4b78cf9210e0a4a02ac7310bfa195201ec731094900c63b78eec8033241400c803d00f600c403b401980aa01ec00c807d027218ea03ec05500f6006431d803104420b2c02a807b11f215bc00c85e508d602e43608833114e0d6c7e88a0303f10066018805500f623e42b78221007a0bf400c825d00fa15cc04087d903be1d04947838d08f201b4113843f25d6))))) (q (q (q (ReplayFast.packedGroup 6 0x53c3f180dd16b205245bd414f802601140a0ca310a3a1cf46f740e98026002402282090cd20e84684851d14a20e8c1ab91172d7214040ba816302a9019600980dd00110176009803d008b004c02e81590282011400a816100120d1c3cc80cf018203a409b889f0bd629a45338a71142e34044b78a3301620192074c0cf0182004c0228015001201740ac8141029e05440dc8a691a0203a20a7c0cf024a004a022c05d02820564009804502a20f64638800914d2340406780c101d35abc032c0dd0295011602e8159002602dc009805d02821edc004879903c2037409b889f029606345348a6714e20114680896f146604e42ce80c080bb004c067805d00ca053c00a80090182037444f8a6914ce29c46808d47142601fc634896f146605dc0b680e916ce05245ea416d9a1214749b388730f96104c0b64177937e22fc3668bd482db096c40c943f0e4a15fc891414f819e125c02e8013029e073c179414f829e033c02e80c10026002444f8c5501ba29a45338a711a02351c509807f12de28cc0748622829f033c24b805d0182004c8018897115a22c490d82f3113e29a46a3807f27fe1b1c5e1412d892e41b48014065819e017406088d50026019400a80090f3203740928f09113e0e7c5348a6714e234046a38a1300fe25bc5198fd312c603a45d78be517aa04bc24c86cd0c1e017c2678f84824b2954684851d0cda376443884130cb10196067805d0182004c96782f3001203740f0889f14d2299c5388d011a8e284c03f896f146603a45e1932b00ca171404a8c8e81d33f4c36391fb137e230c7d38711105603a45148ab681d3017c57789f912da05dc0968bd0816b25bc67c80130bd6178204dcbab0e6a2ea201cc665043a194a009c1450fae02d40098015173a0bcc1ec826316d500a6332821d0971004e2e380b50fae1a7c00980390fae2fa43919271046e1f5c01c801317d21c8c4259451024a03a445a802917b2097c05a4029913e05745344013846e02d409287d701362ecc1a3814f0a2200e45f480e9002649c4396872b005205b456f882d03cd053e03e814e82db049419a814f87ae2f62014cd0d24a1004e1a3851117d2514442c885704a62dac6388a6914ce351c6cd8cf918d2004c4b180e11e7e324c2848adf08ee0cd40148bd906d215ac827409b846e02d409280e90fae14441b0848b005200e45f492710e1a1cb4395816d03ee29a46a38963029e49742278bd91f7a17dc04d8c1682db122c1b0876f0aee0cd4961823117b2075412682f90dca0b1457e83ec829f0a342888361091600a4565875d123a2bcc4bc89a713fa07ec6fc80250baa2dac6388a6f14ce29c47658cf91b1a05a40a7888b01ca206412140299096514480096630bbe31ec06b82c90665009e01380291b522aba01cc7d7262602d401c87d70cca04947688bd9020e05245b54039807208da02ac76f08ae13547b983ec807300e43eb8bb3068e030460e8acb024a02d43ae828d00aa095c5b5850d17b203942278c7114d2299c5388d4719f23634134892f12ee2c34921405581d2049405a83ff0cd205b4083403981d2049405a8adb0fae2dac02a814917b200e411b41498bca081202acadb16d623fc60e8acb0eba095c5ec8c7101ca29a45338a711a8e33e46c6925d04d225dc58681490216199402a426992c604bc92e8af281d3171c3eb86b1178d035e07480d7010d095e2fa825684c737e40d942619272250c4bc893111da490a12fc6711da1095e372921484a71dbc1ff8209081620dc862833308b20292083c3ff020d06d6396848111b905b63b785fd0e620824372826101d21e0c35a86730b72021a05ac1450ca2033c060805d016a05b41c281250fae227c5b581b514d2206468096af048735bc5ec416d82da08da11cd2c71bc105b6067805d016a13ec0b6865084230f9c69580bb092e06dc209930c82db033c02e80c1016a1b1c108889f14d2351c03f89bf11862064220816d292200446be416d824a35bc0b64211824a0f9c067805d018202d430087d716d61a8c0da8a69103a01fc60b8ee5178d043e2fe810e82d7122c0db85fd2b7a159410b40b5816a4c4c05a84a6823b125c1f480bb15b60d8476682a11bce0a14ae99000816b051432880b50812033c02e80c102d6005409286c7073e227c5348a711a8e28cc7e989bf23f6230c7d387111056017c48e89f912e605dc2ba811d004105de44f8a69142634042f292e31e02183c4de84cd0aad04763318ed0816b033c02e80c111aa05ac09f823904fa18c4738805d01820054363839f113e08445348a6714e2351c509807f18d228cc7e991fb1f4e2e9c5e381cd0e2220ac83d805f15e627e457d811d0aae0c542f980b482d70ffc06788d50182017424b928501e608e405d88b106c234ac9768de72ae6574c04388f30ace1c34407881902d6011c2ba8f09106a55840bb86190d9a47cc45f416b820a05aa11cc239028b1f5c0a24239836609f4363879900423c24305849300fe3a94b568a0f145a29fc50380b11fdd08d65e28ef1178508c62439560844b55941ea8202832f1dbc21b94312586065c67a8198801b04fc165815b07322b6c2b9800d22d601fc146847f09022a2c1ee886315ee2702111c85b0f1a430c70282b91225087628a851920e656f20b6c16d177a2d7c2f28298842f14547e24211913e) (ReplayFast.packedGroup 6 0xccc1038191038e029400e404980120124113807b0f6e15bc101815b075615cc146834900fe26e454581b5229e24040428939131e25cc62a825d093a460c02c83010c6a4f7a024c01900f6033c3ae80090ade080c0ad863100aa0eac2b98c2b00ce097200cc07b019e00242b782030576056c0848049003209ec114842d01b62a2c8e488d9044e1c3451840198092002415d815b0212033c2b7807b0406315412e875d0376031c0f281d70ae60d1c414836b0116089c00c81150bd61b4436780b523922a344d78e6512fa1b2c8918075035102d639185eb068e1edc15d815b1096216442b88850c3e02d45468e65135a25f46e781110f12083a05ac723105223740e5847715e631ec6d6844d04760ac41778a848093002415d815b0212011c067856f00f6080c62a825d0eba06ec06381e503ae15cc1a380a706d61edc01e85f70dca047c113827b045210b408a80b512023cfc0e285db125a25d4525804912ce26bc73280e111da053205ac347151a2a2c732897d1f220de436591230bde32e410a817a80f700242b782030576056c0ef8855016a088403d82270bc602e42b9810f28fa150c39186cd151609ec04c8193142622d440c882b105a113c34a80b715de152412e89f323a60d1c2d1907b0aad048e37388350ac60bec1fe410f8012080c2b780b5044201ec05c81df07de033c0ad810f086209ec091811b094d048e0ef878d044e178c15d815b068e01f489e84011c92415c5458a7f0dba1cb439581c50bf5046e004827b02b610c411082270bc6077c42a87990eba080c15d825d1bf207940f889c7141e294c545843d11b6249c18583111116068cb4c844f089a292c50384de821f0024101856f016a088403d80b90ae6077c1f780cf00ca129a07ad2c30ede08c416481d4818b1b9c07a40658ede094c032833301ea4b0c03882070322071c00ed429239e007406290df01ad03d641a84a88173089c0ef82bb02b60d2403f8447151606d48a789010f2e29fc4d7840106fa1e3c3c880df002d01ee00481df00f6129a02ac73101ea01bc1fd88370ad615a44908054816f056c366856f11b2064c54584411426457499b407b80f6002405a822103be0fbc067820302b602e40f2811b086209ec3c680e5051a18c42b788550eba0aec0ad8107016e09742fe87310ede0d1c0f6807d021e2c044dc8a4114a62a2c226811111b225242d485b302d22d246c489a50dba099458f8e48823708840f2806501ea02de2f280e5051a15bc42a875d0576056c083825d068e01f405b87270e52043c49c894315f625e4498826903f6012453f8a7912ce2cdc0868146821f099c24189da820f06dc245868109ee56f207ac8b50bfa1cc4199810f09a502e605a8107019d02de0ad86cd0bca01f42b78855057623640c98099151a2a2c226882b135e25f449b8699043202e203dc009016a08842b781df10aa033c101815b075615cc03f803b1516097446c88db00f60f9c386847703ca52f494280e5294a004c21286c10d9a10c42b5811a816b00240ef84a7019e01de004825f07dd019641b841e804b089c0ad856f004a080a031c0e50daa230c4cd8a7f1122281c7b1405d801239fc0ad40458d821b1c2fb917e80071dbc45a80028063002442a82cb02b6347c21889290061009636a8c5680270d246d94009801223fc0224009802600940ac80b7004a0024013c7e3026500260098009004a04e40ac80450f6e0a3462a8161068e053c09b80270296227c8d5847b14d2299c6cd8cf918d2438c9288085131e03ac0cf8183042609aa013c0dd002500960128015032a3154009402580c638040318d35004e018c009800900ba03d401280dd0416170444f8a6914ce29c46a38cf918d235b46c6807706c202d2012c05d00c6009c07a8065113e29a45338a711a8e33e46348d8d004a0f4403bc90100020594739925102a9009644f8a6914e236345338cf900260024022875d07a2351c4b1800103ea01dc3f18b5916f609a419a8977004a2c347fd40779a8e113c1c18f811181009e0318d3500c6009c700405b8cea08241f4874d153a086c13f8104804f0524031805d00b6227c5348a671a8e366c67c89631fa6009c0b2812307a1016e0318149008a082402e801307d2019444f8a6914ce351c67c896300b60d846b1874d1bce11049618a9f118210bc40c870680b7227c5348d471fa6299c67c805b15462acc39191e700ed05260318d3500c605247004077954650949da80768293052403180130012017406e889f14d2299c6a38d9b19f231a401381651ce649441e8890102ab2bec1348a1c8293018c02d8013008a03a47b240f580b63d92074c3e90412358c2e2874d0ede2a74961827f0dce55cc2ef827680c701740a48063174a2e545ad889f14ce33e45388d8d14d2351c680801300120a34022875d18aa2e3c92889011e7e2bdc4ba892d022a03740248b93029a562458640638292004c00480e9113e29a403f8bcf1e4e018a074c14900ba004c022800918aa0a343ae80dd073e227c5348a6714e2351c67c8d8d12c603d42ba8269025e49744bb8025161a3fec5ae80e916c503d635880f5177a509c9da828e8293004c00480eb0089048e8e481cb10fe3f6457940e9a4a20eba02ec01300ba005407481e1024503a6620801280bb01740a78d3480bb017407480130012)) (q (ReplayFast.packedGroup 6 0x11c00685f5000e00540048c412196004e11282fc801b0024165800704060aec0ad800d01821b1c0d987990026089c21f801d0442002c5018d01016625bc516908902861d9a005c221044e17ac165815b001601fcb568a0f145a02c200ec1b3001200340ef82cb02b603043638013044e17ac025843f000e00541e38203003a079411282fd1ade00ec40c85732602424450781432111007615088ad092e008438d811d10da4c3448c85c3003e3a0c07b92db0779004e0d98007002a003424b83c7001218040098221003a0024165815b01821b1c00380150406079411296af05fa281c1088a7f07910076835866d20fe310c07b874f0eb1004e004815b0596003406086c7000e00540d983c70c02199c1e48a7f135e080c2b9844706920e9c281865f01aa1b146a98381037e08b42cf87b2801b00240ef82cb0ade0fbc42a87d1002608840068227087e0094716400d8012004c110856f10aa001c00a8203003a0b2c0ad86d5001a1c4c2f281e523d6236200ec0090596056c00982210daa15bc42a8007002a0f1c10182bb0bfa00742b983ab07920d2403f844701e629fc5408a2d151649f40f28a070ef608ac8a7886308ee2c448868943297a27d410b82230ad609ea00ec007002a002456d822502d60bf2009c0090ade2154165815b0026140c00e8db112510076004815b040615bc1138e2d151601fc2b98d47000e005400e810101ea20d46b7401d8a0600240ad804500b9004e004856f000e005401881ef0755001e00388ff0025006624b921a8027004c00380c10012080c0ad82cb00ae1b1c3cc801d086209ec04089bf14fe29e45418a0713c228cc00c82210bca37c4783910d03ca049421f8005015e14d42a9844d005608cc488401d800e22b40098867018200240ad8019044200740f1870d02ba283c68487c50632089a00ec0070182002400c82210bca004c43380570f32056c16582030ae602fc03f96ad14fe283c5168a070162342411340198026037402b4013800e23fc00c87990012077c00380c104060aec0ad82cb0d8e007411085e500261024025802d044e10fc0058a030166278488e80631af209742209358801710fc11382210bca056c16586c705763c8c04f96b7221a002c9808b17141e28b42bd81d30996393c1a5802a801720ac416805f13d213c4005854d1cce1d5a025c20300aa056a016c00903be129c00980070182002400e82210bca056c16586c700321e640ef8203051a084412e8347005a07940b7916500c637c43c8844d14063404485823d18d228b4086897f039a1c443658af6805b004c00388b1092219b402581212ba6400447994a520be145464a4013800e0304004801d044217940ad82cb0d8e00643cc81df040615cc1e4807f088e00b400996ad14fe29e45078a2d00c6037c5038ce70162079411384a700120aec0ef87910f1e246c4c2890f02b6080c03f8a5305960a3407982eb1216097417282df0b6e559c2e88b40803b001c060800902b60b2c363801903be080c25182270bd6007402ac43104f60204982401d8032002400380c10596077c00e84a3044e140c4588491040600ec17e805503ca016412e86670542041429f82d11ee6574c22c83c5218a11c202cc0331cba07ca02ac009000e0b2c25180c102b61b1c01d84910406047412e8287068e01540828f7309b60d9a02ac6790a0645fc6a981bf218a01bc2c88e090f6500ee11380c102b600849f48d6f03ca199c40c825d26024a2200ec019000e0304004815b05961b1c10185731d6e00b200cc00711fe015a003c0090ade080c15d815b00f61edc00c8799003a00ec2048059044e1c8c04582210a8609ec45a806104ba0d1c003807d00a90186004856f02b6150c13d88b50e4617ac1018361016e212c42b815d141e018202cc0090076007400c807b019e01242b740558fce1b342f287b701322364415882d151a2a2c49d891d12fa284c0ae8973052e1a5488b84d7039212dc4a64007868e01f436685e510ae2164427884b02ba26e454581d907a602146b5826914fe29e44be89e1052e1a540c084d7000e2532024c15b01ba199428e8d09100e08841d193af0f96212c3668501294a47649618f97103211dcaa8403b803a006403d80090ade080c0ad83ab0ae601fc545803b044e1c8c8e4849d1096364c12e403b82b601fc4dc8c2b04ba09b401d401d8012022c110806705fa015411380cf00f600642b7801d04520124204827b0406056c02c872d0e56025c12e83470ea201f403a40978ede0d8424580e9009a025c140922f2c95025e0fa848b06c217240d3819680b3002402a82270116088403380cf00f600642b7801d0452012413d82030576056c7238fb115161b046a38fbd0882025c02c825c812f1dbc24581f503aa0a7c544922f01923f5c3da408b80f6037400c406780120154067807b003215bc00e8229009209ec1018f2704ba037403340758bc60d1c15d815b15f635ac134818514fe2a14861897d0f2a096404b406782b60d1c110807d051a089c3cc87b70eba0aec07581e501ca045402c872d0e56019c54689671cca1b2c1304067838a14da02ccfb10dba17a202ac0cf007a01ea024c0090ade080c0ad83ab0ae600ec62a825c803b006403d80cf0eb6012408f81232586007417d80ed124207ac14f401d82464b0c3ad8837218a) (q (ReplayFast.packedGroup 6 0x2d7c5d380fb177d0026001800b019e19c403288992aaa1bec0d78517034a1f140048467068220341824065800619c41f98ddd1ff21bdc27f85dd083200242d082732c2e3b62029c6710231012e0018061001601743ad804b15fe1eb43d78661251e140427b824900e2177ca8d818f2a7e034c7df86b90dd6033a025c1090006002c02e8065113e299c67c875b00c2032c018804b2aaa014c42587dd2ca5012e00183f300aa002c02596050665012e3ad804b00de07a2025c00307e64b941c7804b0482092c04e40558006177c1208aa68063227c5388d8d0002299c67c86c900aa00c2032c0030eb6002c2fb81db2aaa226a031c5f70eb601bc37681e880c3000c00583df18aa042434587ac80bb000c01b804106b2042402cc0030f5a1f0c3d740579c2e20a42d58c14808b011444f4055913e29a402a8057181630545dd8be103163c243a54057804a026c5d74055913e299c6348cf914d2351c5f88be517ce2eac93588311f9648c4894847d231a2bcc3f0403196e62d9c5ae8d2f16c5004e00183e1048d002e00988ff0015004e0098144805b357c0014013800606cc02b800b018200c444f8a6914ce29c46808d47142625bc6c681770002004c6018bc316ce2f5488f89e3105620742f280e3153e2a644f989370882035412a89592072169a009cd471a021e6406086c719c60bb40099129005a20ac49b89e70fae34045d98bd9069e179430784cd09e100b600180c107be277c6928089021600b2018c6510366227c534800b0062000c00580c10d8e015c6a38a13137e338c40c82ed1892101444f8a6714e231a44b78d8d14660154000912910561c4457980590bd61c3c8c88d7903561a54a5784d10f222cf202ccbab16821afa018c00301820d641ef8d251bee3fe40858cdd0062227c5348a671a8e25bc4df9089047206f202bc0570289004e5598bbd025e004a02bc00307ea016400580c1006e349402b810b113e29a45338d011a8e25bc02e8651005b000c6719089088200b45e8405d898e000a02cc059256d016e4ef8d25000603f41d993ec80b30edc001405780060f8c3234055974e0dcc5e1404594d2351c0bb40439bee000a005c00b028900ee2fe80398eb600a2005c3a50eea002c01c803b113e299c0238cf908fa0c8201dc039019e002c3ba81b30076227c5348d01002a16aa01dc00307be0d641ae8ff919ba01bc28281af04be19c44e24039819e06cc01d80550dce01b401c403b80061dd400580cf0eba01140d983d700860fcc12792e500aa1d6c01d86eb25264dec1fc8aa700ae5552021c89f14d2299c6808d4719f231a40068015008606d4871879680ab1dd4022850b08fa27da01dc003007606ca022c003019e06cc1ef83d7008a081c23486eb166625649df92332a7e227c2ef8a6719f201543ad80578ad61ab202ac00300d60f7caaf84770c060c7c2c0404b800615ac0a94045800606cc00580cf008a337201cc75b0072158c02590c523a5012e04a873324c615e2022c6e707ae03142ee9451008a20642c99273000615e452f967123522562022c5dd0a021b9c2d0855b0abe149c29e8dd5000500562a28ab680171dd40d9800b0946182c36680cf002a227c5348a67008e351c67c8d3f18bd005600183df23fa0112005c6310eea06cc251800b00961d7469687d70029012e3058651113e1b545348a6714e20b6c6808d4719f228cc51490c90f2d002e00580ce808f2abc2d540458006529402283df0cca37dc5a9804d1c32564c27b87730ca501166da800280872f64a2e953480771984038403980de1d6c862856322a500c6001852f0b3e1012016c1ff12b100a67498002804b227c63594d4801b00345d5401d800619c4171400d88fa0d3c67c8c69001a3e2200acbc7176611f41a78cf918d226dc006d18d1b020032009c007153e1bc454c400d83b22522005c0030bfa19945a9959309710026001824b0482466417a400786da000e00588ff0006001c00a8009003a004c004800d044e000c0058007002a31541d5805b01d2018411040138012000c0038015002600761128c5505f9004e0238007002a000c00583c70012082400983ab0e9a171454e8d63258609fcab984f90ab20414a9140138006001c62a8014801b000c0038015001200340f08c2b00250036004856f000e0054001800b078e080c0ad80470cba17d43448b5320e60efc043836101ee0a042b98523078601fc3298a8b0085000e00588ff001200740f282030016001c11282fd004a01dc11080e5044e077c2b78855001a1e6400a8399005215cc08d800300ca1c8c05b402983be089c2f189c710aa0aec0ad834900fe56b45078a8b0dba421c46d8797162229fc4f28a07080258646ad40258012001c00e822505fa077c2b78855001a001c00a80090ade002c1e3820302b6041c12f80290ae608843668447032649f4386847700724a14a52401d801600240ef800d000e00546fc84a6801b00241f7400b800e0054004800d18aa004c0048203003a1e6406780c1001a009409f80dd044210fc11382cb02b61b1c15d80b3001500760068007002a0074084801986ca0062012c007002a00240969003044a225c00c82fc803b00240ad81bb1052001c00a800d040615bc00e843f004a089417e8f2703a215ca012c0090376011c003801504ea00863ef82fc803b) (ReplayFast.packedGroup 6 0x17c400140fb9c22000a07cc661000503de947800281eb1a1400140f3a7aa000a077cd3900050236046800281db555400140eb8df6000a074cddd0005039e22e800281cb560400140e3800e1142070cc910005037ea7f800281b7500c00140d9a832000a06ad2eb0005034e9198002819b397c00140cb88be000a064d2010005031e8fe800281873fe400140bf99ae000a05ece95000502e661b8002816f282400140b59a66000a059c3df000502c607f8002814b03f4001409f86b2000a04ec38f0005026e1c88002811f0d6c001408b88aa000a044c251000501f6124800280f7092c00140798482000a036c3f3000501ae1f08002806f0fd4001401f800600241ad845507ea007ca6d8ae919820e4403680ef006e03044588d390922067474d82010e5d00de001800906b6115400f8cc1019e1e8401b401f8082042200dc00307ea115406088b11a72124474d928b063a0e5c26280f90402006a004c06b11fe023c001800700120f1c035801f00f63fcc04580c100fa01e436389df013e02242e0809b141e34046a3860f137e139c40c80cd01b1026e0018009003e01ec03c806b1fe6349408580c121120cf41ed8b7c80f7000c01b800300d60d646f38d2500120f1c04d92f718b1016e02d800280d7000c00483c7003e023c045806b00f601f47f99233019e027c04d80a507a21f8c01c87230d9a150c92f8e3f1c962e1c06a84e7247a256201cc0030bbe00a401c835902fa261c054809d20e61a14a7480bc815307f400140a5803e00240358ff301361d84067409f96f60f6c5b0406b800600dc001808b00d60d6400f8009078e026c1d480cf013b176428d85010a79026e00f823680d7000c1ac8cdd00d64baa04bc8690eb615a455040958006087c1ac8ff919ba1414082862d011a157c827852120e61a14a7480111ea615e2048c5f50cba4c22047c0030012007c04580dd0fae14c45c2408b8212007e0048085008201d400f40418082000a00fc7dd282d007600188bf11821b04220801d2c0e007c0b3408598aa01d40d940638006023c0ed806311d5020691c800280ff000c1ac810280fb04cc1ed815080f72e341ed8b7280f32e041ed8b6680a345d4001402780060d640284009801201e40018aff004d01e6004811680ef087c082407595fe000a038c0030eb617f4398835526d201c4aaa865b0ad60682038c0030bfa4da433484b880cf000c456859680cb000c32e86da80c3000c28292e509fa555407f808d00e2092412284bf071d017600183f50cea0e4a02bc00307be0d641e08d330cb6125418b40138006023c1ac929d06c63774434806f0aba204c23a82d313ba004a028c00307be1de40cd83bb1a660efc098886921f5013606080ce8097000c0608867115a19847d287c70f8a1a9428d8517067d0116001881902f21ebc28084f704a209240c780708077000c01c85df04fe09243e38a570b990056001875b00760d54ad3800b8eb628ac065400980060114005800901ba2bfc02580370d42030444f8a6914ce34046a3896f002a013445f86cd1439013600180c10b8220640bc81bd287e1ebc2738249018646b445e85090c1e551a00ac00315fe0374060851d02e61f2c8ec88190029012e00380cd002a0302022c0030016002400680370096030402888ff113e299c4b7804d00890146060851d00a2015c79c801480af030447f8867115a25ac02285ff1085014628e80c1188a4d9c79c89570089012e0258108809b01444148b6917ce00cc5d8404b80060024006803711fe002c0188f3925a6030444f8a691a8e20bc4df823502520d3c602809117c900c60018867115a1f1476c851706bd005647f8044801b0b6400140098006002c0048819001a00c406e8015006e013200ac00b0062037400680091032227c0228a690ec234046a38015009622fa018c003001a002440c805d006e00c4026c89f14d229c46a38d8d117e0004025c6cd00c100c600180090096002a006c003001220640058057001a04d40ba8aff009a00dc506844100ca05cc01840658d7a000a026c003026a2bfc947817510320f7c4ce8779004a33740be8987113e29a46a388c1088225641a19495009a3dc4342400d8006015c004800b0eb6003457f8837106a4a3c97583550063380444f8a711b1a00045338cf914d2351c1e88f65036a1f8c480879716f5009600183df0b0a3a4a006c00300ae017401b889f14ce0194018875d2c521e8c3ee800d015200945b44065801600f4067405d81ce002a02bc0030012002c06e804b811e0422004c05d0012012c44f8a6914e234046a38d8d0002015c03085e50d9a07e46a7406197c216ac5de40578006002402e800b00c2015c57f87ad0f5e4a3c28084f704a2092403885df2a7e063c0698173098204ea02bc1c1113d012e004805d0016037402581c300ae01942dd842a80cb000c03c8f0280af000c1ac83df00ae087c7534057864a000a025c003001603742fb80cf0ce21b9437d801d035e042400183f304e608fa023c10900060d6494e8ddd0ab613fc2eb86ed0b41002602e80610096002444f8a711b1a000402b80471c02299c4b785ab00c9011e001800b0a3a011c3d7824902e5011e2158a6718d233e45348d47001613a45a5804680af000c44f8a691a8e2bfcb1480570b564c5c45f400980160374004810880cb)))) (q (q (ReplayFast.packedGroup 6 0x1c50389ad154a079401b95c5013500b600080270022097400e8227002a22d406f81e5022a482c23b80ea804f028c00080090022007400a808b011e004c09b8083012e206441a90c5106e0b2c21f80bd0322035423b848f124250a409d8569010235a4290904f14f2387411040118146007400a808b116a004c0728eed0166032c24593371ac63dcc068819d024e004200ec015011622d404780132a36226c78180ff021e0e2a00ac0a30026012c000801d002a009c2b9856f04ba00b423e80010012088436685e5002600c496582268063028c004800b002603dc684880702be212cb3c87ae805b0004051801300160bf402e81e5142a089c048806500de0224ad18837112e018406d40278146000400a801d04ba15bc2b98071044e0004051801300160bf406e80c501f203dc11080d50bc607941e7957b29aa1cac73280d6802b000400e825d0ade15cc16580150e263e245468a8b140e351c00080a30012004c06e8e130441005600082cb003a09742b7857301460004004801301ba00541108227220e34ba00ec0cf00020024051856f0026037401d843b0442179436682270166031c00e884b1011007605187c525fe146c28b803f01e9004e084800b80ea00040dd80130442028c00080090016219c6848227018223fc02082cb10ba0792009c0a30062002e03a80010ade002c0138221002600240518001005a48b453f89ad14f2007412e88b5011e022c020820d03ca0b2c0a082270e462a92013c129002500760518009000200b40e7827900d6011423b82210f9a0a2411340138002007c004800b037615bc01687e70ae6004c11085e50d9a48b453f8a7919f2339c042825d086611f4013935d24a2317c7c48cd1024a36041e980f1132e3d2421384490579004e00085730ade004c12e847d0039009e0048f111de1007600080a304ba002c0dd856f003a089c0298748803b0004004804103ca01b4016803321b20b2c5458d470039004e05180270025011605180010846073a005c0010ade028c000800918aa002c113825d005a01040f28115008a025c08d82cb044245f470e40458002028c064800918aa097400582270082079408a81bb051a15cc03184330442178c06c8c5f151a2a2c50389ad12fa351c8c5863f20de27ac027804481b3000411382210bc6079408a81bb10b2215c06b8e65135a25f4785843d1996543a06bc009003e29fc5468f3f0f2d00b60048001103220a401681ba81931edc051407380121b342f28073241102fea528028816f23fc00dc00104ba089c0dd80c10596006c019804103c902c604584911ee603ca00dc0090002089c0dd882904ba030416586c70066055c0f2801b086500ce0048ef11f6a00ca051c00103be0fbc03a84a6811b0004004808f04421b5470e9551150211dc3bd8ea8808b0004004801f037644844188aee803f000415d400982b60006004800101461f8c05f81328003007c04680b701ae03247f980e90012102444f8a6914e234046a38d8d0002036400f808d016e02c406b80c91fe6002404580e9011e1dbc1aa83d101ce025c0228111066a041a088c08d0fc623da083c01f011a02dc06b80c91fe62834004840901d2227c5348d471a0256245388d8d0002038c17385e31376299c4b78cf914de3b2c87190870fc62e1c5bb81c5109e03ee4fd8c88808b00243b780b7011e2064022811f0f5d03a606b808d1439039e04683d1003e3fcc05b889f14d2035c31189bb1439035e06b80b78212023604680e701d20024458806d016d03a605880091162023c79e808b1fbe078a073c08d02420022046c009017e023206bc0dd0161023606b8657003e02c4046800900da3c9c9cd8a691a8e353c366876f016d035e004808f01ce044403680c3020a06bc067408d8162007c004812d18aa023432b939b14d2299c6808d4712de002420480e915321b3466a8a9f01ae22fa074c0b1001204c42ef811c811b0024058812d020a023c074811709fe02342b08f5c816f0024045801f011e02dc04d9671023d02c60d98009017e08da03ec08f2522041403e8123106a02c486240f3a94a03ca075c08f01163dcc75340c98012022c00f80b30196041c069894f1ac501460478051011602cc24580cb020e03ec0648d6329d201f497e949505aa131421a81dd0339039645a80290bbe09fc07240bda58622d404780bc81b31b3454f922d1532035e6d082ed035a162407140bd817a10dc0c8958e812317d432e80eb012103260378089019102c605880d8812f042c45a808f026e020c06b89cf0666025c4904119811e044407486f702310486045808f00da04849484137811622d42ef82d128523dcc3598dab124104c645a810b0106234419c412d811e01e413995ca823b00243b7801f0216020c40c88bf0d821b5419380d71ebe1c34a4e81871ca22d9a08dc5f7011e022c036811101d2045c08e855f034901ae035811b1dc904a645a808f02223a9a085c8b5091a0b3c085411781ce045a092c729090a2372091c8b1011e219c3378ea68127023c3b785f71135000e0498002824304f4001411f8fd6000a041c083000504760b3800282370a9400141198832000a08bc3950005001e0038c3a82230b0c001410f95d2000a086ccdd0005042e74d8002820f256400141039b92000a080c343000503fe73e800281fb) (ReplayFast.packedGroup 5 0x8a4007825d000624a4165801304421b342a19551044e11f42b98049000e000400580090022007c2b78003001e08a4009822101321c9c12e86cd2aa2120c3948943245a2a043bd81bb085a2ad405581128027028c06e80070002002400580130ae615bc114800312520b2c33881190211004e000800700160024008842d0376000c007825d0ade08a4852847d082255443468eaa8007001c005801101920004001808f0ede0d5411380130442178c045800f04ba15bc114801514fe2a0453c89ad0ef633e492889011e7e236c48f847713e210dc15887f90f261e5483782590c7d005600380010012007c008800b00260884001808f0ede0d5411384090ade08a47de8eb3245604bc0d880e305c20b9c00a87fb0ff21e4c00e8a8f1d96222c2d28c670ba90076000800f04ba15bc92889011e7e35442aa4015800e0004008800b001e09742b782290ef63e445478a5312023cfc0e280fa8007002400580110002001c0518003001e15bc114825d0ae611f4aa890a51516351c7de8441002601d417e82210daa0b2c01e80f7044e39540f2803700b2027406381750f56177c08096231eb9004e05180dd00070424003800b000200440098573011615bc3b78229085a005404682cb0146001c036808b0ede023c020805501fa01ec03c811f0666066413b851700061f1200ac0010026024c2b94013800e002400f800b00020044051842d0376003c12e856f0452429423e8a8b082255447558d471f2215f49ec88311972112c02f8aef0572288c5a88b1f0dc2089c110875d0e91003e00380a3002a004c028800e802b028c007876f1dda177c13f80b31539004e00080a30376003c7938020801f02cc003800b0012004400080a3002a004c0e1856f003a08849168a7919f2003c11380bf04fe0334069401d814600a408185f500ed005600080a30ae6004c050800700020024008842d0ade08a4113800f0bd61042009c001002215cc00980150442009c00e87930f2a028c00380010166010c3cc809f004a031c0be8987007202a405681710aee00aa013c0a3016617f403f874300ae04ac0698b46802b028c2fb809f0166030c086806f0dda141431680a5012a02440264013800e00042b9842d0026088400a801d800e0004004801f0022002c2b78229044e178c2088901036a01a43cb8a7f150225f43bd84170ff1005605080a28027001c0518135008d0046003800104f5002e0038009000210c2003c0a30026001c00a807d0022019c862808f25220304005810b016203bc0f18607031246ba003c0010ade007c0048001002a023c045801d044e004412e80270e4617ac01682210d9a)) (q (ReplayFast.packedGroup 4 0x4400780090016004c113800d01ba08843668eb3150628cc53c89e114fe281c54285e50f3201d447f82fd059605c421f80051cb235e42c780af15ce154c444817f0056112411782ee80270004007800300220024051800d01ba088436685e5006a342428e88730f963c1c27380b924261ec2006c003000e002400080110192007c005800f002a089c009842d0376003412e801704421b340898d4f069e0d441a98a7f1502281c4d68ecb0ef6007465c8ab509d613b42a88a37004626644ff8309005e222a00bc0070002000c00a842d016e000c00080a3001600240078015044e17ac00c8497016a02cc47f805b043e0384165843f020a13d45248f5c802b0004001800f000e00240518011002606ec28e80a70212311400d92d32b6221c443982210826021c2f286cd0cb6353c7838fe51502139c7ae877b0a922ad2009c0070022000c00580090002003c00f80c9085a06ec425885110a6004c11085e50d9a353c53f8a79140e26b44f080a7001a097400d822702ae0d441a9801d09d609640118015002d00760048001001e491c110401b8146000c0848ed90646311487d92b10cb603b4a4a88f3095e12cc04d40158e42462403940139096001c00080a3000610b408488ff00324c2c00d400f8182000e00380a30002004400580090ade) (q (ReplayFast.packedGroup 1 0x29c002808f01764a44303800b235a145c24880d1286248bc8fc400b80020024051800f01ba08843668dc5017100160008573000e028c0018001003e) (ReplayFast.packedGroup 0 0x880090002003c00380030146003406e82210d9a3acc53f8a070026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476684 : (runProg 6 (evenMask 217) (s2476684,get4 s2476684 0) p2476684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h96 h100 h113 h120 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476684 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2728,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z771 96),Z3696,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u96 Z1419 96),Z4140,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u121 Z2106 121)⟩,⟨⟨(R u7 Z296 7),(R u56 Z2862 56),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z942,Z3877,Z942,Z942⟩,Z1550,Z2268⟩,⟨⟨Z468,(R u128 Z3302 128),Z468,Z468⟩,⟨(R u70 Z1102 70),Z3962,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1731 100),Z2376⟩,⟨⟨(R Z601 u5 5),Z3489,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1294 u58 58),Z4040,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1918 6),(R u128 Z2481 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 Z2757 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z824 65),Z3746,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1451 u61 61),Z4160,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2156⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u128 Z3097 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z983,Z3902,Z983,Z983⟩,Z1573,Z2305⟩,⟨⟨Z501,Z3331,Z501,Z501⟩,⟨(R u71 Z1146 71),Z3981,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,Z2393⟩,⟨⟨(R u6 Z635 6),Z3534,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1333,Z4060,Z1333,Z1333⟩,Z1952,Z2547⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2800 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z873,Z3786,Z873,Z873⟩,Z1481,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z3922,Z1032,Z1032⟩,(R u128 (R u96 Z1632 96) 128),Z2329⟩,⟨⟨Z528,Z3384,Z528,Z528⟩,⟨(R u96 Z1200 96),Z4001,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R (R u100 Z1848 100) u116 116),Z2418⟩,⟨⟨(R u70 Z676 70),Z3581,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1372 u123 123),Z4081,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z1997 71),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2821,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z905,Z3840,Z905,Z905⟩,Z1514,Z2252⟩,⟨⟨Z433,(R (R Z3236 u59 59) u64 64),Z433,Z433⟩,⟨(R u6 Z1065 6),Z3942,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1681 65),Z2351⟩,⟨⟨Z566,Z3427,Z566,Z566⟩,⟨(R u121 Z1255 121),Z4021,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1884,Z2439⟩,⟨⟨(R u71 Z720 71),Z3620,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1403,Z4122,Z1403,Z1403⟩,Z2064,(R u52 Z2662 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z784 96),Z3713,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1428,Z4145,Z1428,Z1428⟩,Z2117⟩,⟨⟨(R u71 Z302 71),(R u56 (R u52 Z2878 52) 56),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z949,Z3881,Z949,Z949⟩,(R Z1559 u32 32),Z2278⟩,⟨⟨Z473,(R u128 (R Z3311 u120 120) 128),Z473,Z473⟩,⟨(R u7 Z1113 7),Z3966,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2380⟩,⟨⟨Z609,Z3500,Z609,Z609⟩,⟨Z1303,Z4045,Z1303,Z1303⟩,(R u6 Z1924 6),(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u56 Z2764 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z835 65),Z3757,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1460,Z4167,Z1460,Z1460⟩,(R Z2166 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z3137 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1000 u116 116),Z3906,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1579,Z2311⟩,⟨⟨Z507,Z3339,Z507,Z507⟩,⟨(R u71 Z1153 71),Z3985,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1826 100),Z2398⟩,⟨⟨(R u6 Z644 6),Z3547,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1345 u59 59),Z4066,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1967 7),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z2805 u120 120),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z880,Z3803,Z880,Z880⟩,Z1490,Z2201⟩,⟨⟨(R u65 Z405 65),(R u128 Z3186 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1039,Z3926,Z1039,Z1039⟩,(R u1 Z1644 1),Z2333⟩,⟨⟨(R Z550 u44 44),Z3390,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1223 57),Z4005,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,Z2422⟩,⟨⟨Z686,Z3591,Z686,Z686⟩,⟨Z1377,Z4085,Z1377,Z1377⟩,(R u71 Z2003 71),(R (R Z2643 u113 113) u116 116)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2844,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z919,Z3859,Z919,Z919⟩,(R u96 Z1519 96),Z2256⟩,⟨⟨Z442,(R u128 Z3241 128),Z442,Z442⟩,⟨(R u6 Z1074 6),Z3946,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,Z2358⟩,⟨⟨Z573,Z3437,Z573,Z573⟩,⟨(R u121 Z1261 121),Z4025,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1892,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z727 71),Z3641,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u96 Z1407 96),Z4126,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u57 Z2074 57),Z2701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2748 u113 113),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z798 1),Z3719,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1433,Z4150,Z1433,Z1433⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2928 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u52 Z960 52),Z3885,(R u52 Z960 52),(R u52 Z960 52)⟩,(R u96 Z1564 96),Z2289⟩,⟨⟨Z480,Z3320,Z480,Z480⟩,⟨(R u7 Z1124 7),Z3973,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1769 u36 36),Z2384⟩,⟨⟨Z616,Z3509,Z616,Z616⟩,⟨(R Z1318 u122 122),Z4049,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1940 70),(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2771,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z847,Z3761,Z847,Z847⟩,Z1468,Z2170⟩,⟨⟨(R u1 Z373 1),(R u121 Z3144 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z3910,Z1004,Z1004⟩,(R u96 Z1618 96),Z2317⟩,⟨⟨Z516,Z3353,Z516,Z516⟩,⟨Z1163,Z3993,Z1163,Z1163⟩,(R u100 Z1832 100),Z2409⟩,⟨⟨(R u6 Z653 6),Z3568,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1351,Z4070,Z1351,Z1351⟩,(R u7 Z1974 7),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u56 Z2809 56),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z889,Z3826,Z889,Z889⟩,(R Z1502 u32 32),Z2214⟩,⟨⟨(R u65 Z412 65),Z3204,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1048,Z3933,Z1048,Z1048⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨Z554,Z3410,Z554,Z554⟩,⟨(R u57 Z1231 57),Z4011,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1866,Z2429⟩,⟨⟨(R u7 Z697 7),Z3601,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1384,Z4113,Z1384,Z1384⟩,(R u56 Z2019 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2849,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z926,Z3863,Z926,Z926⟩,Z1525,(R u100 Z2260 100)⟩,⟨⟨Z451,Z3252,Z451,Z451⟩,⟨Z1084,Z3950,Z1084,Z1084⟩,(R Z1716 u36 36),Z2362⟩,⟨⟨Z577,Z3445,Z577,Z577⟩,⟨Z1275,Z4030,Z1275,Z1275⟩,(R Z1902 u69 69),(R u128 Z2467 128)⟩,⟨⟨Z735,Z3651,Z735,Z735⟩,⟨Z1411,Z4131,Z1411,Z1411⟩,(R u57 Z2081 57),Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z809 1),Z3735,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1440,Z4155,Z1440,Z1440⟩,Z2145⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2944 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z972,Z3897,Z972,Z972⟩,(R u96 Z1569 96),(R Z2300 u61 61)⟩,⟨⟨Z493,Z3324,Z493,Z493⟩,⟨(R u7 Z1130 7),Z3977,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1777 100),Z2388⟩,⟨⟨Z625,Z3521,Z625,Z625⟩,⟨Z1322,Z4055,Z1322,Z1322⟩,(R u70 Z1947 70),Z2541⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z860,Z3767,Z860,Z860⟩,Z1477,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u1 Z383 1),Z3155,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1022,Z3918,Z1022,Z1022⟩,(R u128 (R u96 Z1626 96) 128),Z2325⟩,⟨⟨Z524,Z3376,Z524,Z524⟩,⟨(R u56 Z1176 56),Z3997,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u100 Z1840 100),Z2413⟩,⟨⟨(R u70 Z668 70),Z3574,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1362,Z4075,Z1362,Z1362⟩,(R u71 Z1988 71),(R u52 Z2595 52)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u56 Z2815 56),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z897,Z3830,Z897,Z897⟩,(R u96 Z1510 96),(R Z2221 u123 123)⟩,⟨⟨Z425,(R (R (R Z3232 u59 59) u61 61) u64 64),Z425,Z425⟩,⟨(R Z1056 u69 69),Z3937,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),Z2343⟩,⟨⟨Z560,Z3417,Z560,Z560⟩,⟨(R u121 Z1246 121),Z4015,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1879,Z2433⟩,⟨⟨(R u7 Z704 7),Z3608,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1391,Z4117,Z1391,Z1391⟩,Z2039,(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z2855 u120 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z933,Z3873,Z933,Z933⟩,Z1545,(R u100 Z2264 100)⟩,⟨⟨Z459,(R u128 (R u96 Z3294 96) 128),Z459,Z459⟩,⟨(R u70 Z1093 70),Z3958,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,Z2367⟩,⟨⟨Z583,Z3472,Z583,Z583⟩,⟨Z1290,Z4034,Z1290,Z1290⟩,(R u6 Z1909 6),(R u128 Z2475 128)⟩,⟨⟨(R Z760 u32 32),Z3670,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1415,Z4135,Z1415,Z1415⟩,(R u121 Z2098 121),(R Z2722 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z775 96),Z3707,(R u96 Z775 96),(R u96 Z775 96)⟩,⟨(R u96 Z1420 96),Z4141,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u121 Z2107 121)⟩,⟨⟨(R u7 Z297 7),(R u56 (R u52 Z2865 52) 56),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z945,Z3878,Z945,Z945⟩,Z1552,(R u100 Z2269 100)⟩,⟨⟨Z469,(R u128 (R u96 Z3303 96) 128),Z469,Z469⟩,⟨(R u70 Z1103 70),Z3963,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1733 100),Z2377⟩,⟨⟨(R Z602 u5 5),Z3491,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1295 u58 58),Z4041,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1920 6),Z2483⟩⟩,⟨⟨⟨Z35,Z2758,Z35,Z35⟩,⟨(R u65 Z826 65),Z3749,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R Z1452 u61 61),Z4161,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z989,Z3903,Z989,Z989⟩,Z1575,Z2306⟩,⟨⟨Z503,Z3333,Z503,Z503⟩,⟨(R u71 Z1148 71),Z3982,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1786,Z2394⟩,⟨⟨(R u6 Z638 6),Z3543,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1334,Z4061,Z1334,Z1334⟩,Z1958,Z2548⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2801 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z875,Z3787,Z875,Z875⟩,Z1486,(R Z2196 u59 59)⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,Z3923,Z1034,Z1034⟩,(R u128 (R u96 Z1633 96) 128),Z2330⟩,⟨⟨Z533,Z3385,Z533,Z533⟩,⟨(R Z1212 u120 120),Z4002,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R (R u100 Z1849 100) u116 116),Z2419⟩,⟨⟨(R u70 Z677 70),Z3582,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1373 u123 123),Z4082,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1999 71),Z2639⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2823,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z907,Z3841,Z907,Z907⟩,Z1516,Z2253⟩,⟨⟨Z434,(R (R Z3237 u59 59) u61 61),Z434,Z434⟩,⟨(R u6 Z1067 6),Z3943,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1684 65),Z2353⟩,⟨⟨Z567,Z3432,Z567,Z567⟩,⟨(R u121 Z1257 121),Z4022,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1886,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3632,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1404,Z4123,Z1404,Z1404⟩,(R u57 Z2067 57),(R u56 (R u52 Z2665 52) 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2736,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z787,Z3715,Z787,Z787⟩,⟨Z1429,Z4146,Z1429,Z1429⟩,Z2124⟩,⟨⟨(R u71 Z303 71),(R (R u56 Z2883 56) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z950,Z3882,Z950,Z950⟩,(R u96 Z1561 96),Z2280⟩,⟨⟨Z474,Z3317,Z474,Z474⟩,⟨(R u7 Z1118 7),Z3967,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2381⟩,⟨⟨Z610,Z3501,Z610,Z610⟩,⟨Z1309,Z4046,Z1309,Z1309⟩,(R u6 Z1925 6),(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u56 Z2767 56),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z840 u113 113),Z3758,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1462,(R Z2167 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z3138 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1001 u116 116),Z3907,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1586,Z2312⟩,⟨⟨Z510,Z3341,Z510,Z510⟩,⟨(R u71 Z1155 71),Z3986,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1827 100),Z2399⟩,⟨⟨(R u6 Z647 6),Z3563,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1346 u59 59),Z4067,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1968 7),Z2586⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2806,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z882,Z3805,Z882,Z882⟩,Z1491,Z2205⟩,⟨⟨(R u65 Z408 65),(R u128 Z3198 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1041,Z3927,Z1041,Z1041⟩,(R u1 Z1647 1),Z2334⟩,⟨⟨(R Z551 u44 44),Z3401,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1225 57),Z4006,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1857,Z2424⟩,⟨⟨(R u7 Z691 7),Z3593,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1378,Z4087,Z1378,Z1378⟩,(R u71 Z2004 71),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2845,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z921,Z3860,Z921,Z921⟩,(R u96 Z1520 96),(R u100 Z2257 100)⟩,⟨⟨Z443,(R u128 Z3245 128),Z443,Z443⟩,⟨(R u6 Z1076 6),Z3947,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1701,Z2359⟩,⟨⟨Z574,Z3439,Z574,Z574⟩,⟨Z1263,Z4026,Z1263,Z1263⟩,Z1895,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3642,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u96 Z1408 96),Z4127,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u57 Z2076 57),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2749 u113 113),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z802 1),Z3722,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1434,Z4151,Z1434,Z1434⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u71 Z311 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u52 Z961 52),Z3886,(R u52 Z961 52),(R u52 Z961 52)⟩,(R u96 Z1565 96),Z2291⟩,⟨⟨Z481,Z3321,Z481,Z481⟩,⟨(R u7 Z1126 7),Z3974,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1773 100),Z2385⟩,⟨⟨Z618,Z3512,Z618,Z618⟩,⟨(R Z1319 u122 122),Z4052,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1941 70),(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2784,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z850,Z3762,Z850,Z850⟩,Z1471,Z2181⟩,⟨⟨(R u1 Z377 1),(R u121 Z3148 121),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1009,Z3911,Z1009,Z1009⟩,(R u128 (R u96 Z1620 96) 128),Z2320⟩,⟨⟨Z519,Z3372,Z519,Z519⟩,⟨Z1164,Z3994,Z1164,Z1164⟩,(R u100 Z1834 100),Z2410⟩,⟨⟨(R u70 Z661 70),Z3569,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1356,Z4071,Z1356,Z1356⟩,(R u7 Z1976 7),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u56 Z2810 56),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z892,Z3827,Z892,Z892⟩,(R Z1505 u32 32),(R Z2217 u123 123)⟩,⟨⟨Z417,(R Z3209 u122 122),Z417,Z417⟩,⟨(R Z1051 u69 69),Z3934,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1655 1),Z2340⟩,⟨⟨Z555,Z3412,Z555,Z555⟩,⟨(R u57 Z1232 57),Z4012,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1869,Z2430⟩,⟨⟨(R u7 Z700 7),Z3602,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1385,Z4114,Z1385,Z1385⟩,(R u56 Z2025 56),(R u52 Z2649 52)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2850,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z928,Z3864,Z928,Z928⟩,Z1526,Z2261⟩,⟨⟨Z453,(R Z3263 u123 123),Z453,Z453⟩,⟨(R u70 Z1086 70),Z3951,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1720 100),Z2363⟩,⟨⟨Z578,Z3446,Z578,Z578⟩,⟨Z1280,Z4031,Z1280,Z1280⟩,(R Z1903 u69 69),(R u128 Z2469 128)⟩,⟨⟨Z739,Z3661,Z739,Z739⟩,⟨(R u96 Z1412 96),Z4132,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u57 Z2083 57),Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u56 Z2754 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z811 1),Z3737,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1442,Z4156,Z1442,Z1442⟩,Z2147⟩,⟨⟨Z315,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z315,Z315⟩,⟨Z978,Z3899,Z978,Z978⟩,(R u96 Z1570 96),(R Z2301 u61 61)⟩,⟨⟨Z495,Z3325,Z495,Z495⟩,⟨Z1132,Z3978,Z1132,Z1132⟩,(R u100 Z1778 100),Z2389⟩,⟨⟨(R Z627 u69 69),Z3522,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1325,Z4056,Z1325,Z1325⟩,(R u70 Z1949 70),(R u52 Z2542 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2788,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z863,Z3773,Z863,Z863⟩,Z1478,(R Z2192 u44 44)⟩,⟨⟨(R u1 Z385 1),Z3158,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1025 u5 5),Z3919,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 (R u96 Z1628 96) 128),Z2326⟩,⟨⟨Z525,Z3378,Z525,Z525⟩,⟨(R Z1184 u32 32),Z3998,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u100 Z1843 100),Z2414⟩,⟨⟨(R u70 Z670 70),Z3575,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4076,Z1365,Z1365⟩,(R u71 Z1991 71),(R u52 Z2604 52)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2817,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z898,Z3833,Z898,Z898⟩,(R u96 Z1511 96),(R Z2222 u123 123)⟩,⟨⟨Z427,(R (R (R Z3233 u59 59) u61 61) u64 64),Z427,Z427⟩,⟨Z1057,Z3938,Z1057,Z1057⟩,(R u65 Z1673 65),Z2345⟩,⟨⟨Z562,Z3422,Z562,Z562⟩,⟨(R u121 Z1249 121),Z4016,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1880,Z2434⟩,⟨⟨(R u7 Z706 7),Z3610,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1395,Z4118,Z1395,Z1395⟩,(R u100 Z2042 100),(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z2856 u120 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z935,Z3874,Z935,Z935⟩,Z1546,Z2265⟩,⟨⟨Z460,(R u128 Z3296 128),Z460,Z460⟩,⟨(R u70 Z1095 70),Z3959,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2368⟩,⟨⟨Z590,Z3475,Z590,Z590⟩,⟨(R Z1291 u58 58),Z4037,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1912 6),(R u128 Z2477 128)⟩,⟨⟨(R Z763 u32 32),Z3689,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨Z1416,Z4137,Z1416,Z1416⟩,(R u121 Z2100 121),(R Z2724 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2730,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z777 96),Z3708,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1421,Z4142,Z1421,Z1421⟩,(R u121 Z2109 121)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u56 (R u52 Z2866 52) 56),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z947,Z3879,Z947,Z947⟩,Z1553,Z2272⟩,⟨⟨Z471,(R u128 (R u96 Z3306 96) 128),Z471,Z471⟩,⟨Z1105,Z3964,Z1105,Z1105⟩,Z1736,Z2378⟩,⟨⟨(R Z604 u5 5),Z3495,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1298,Z4042,Z1298,Z1298⟩,(R u6 Z1921 6),(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2761,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z830 65),Z3750,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1453 u61 61),Z4165,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3132 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z998,Z3904,Z998,Z998⟩,Z1576,Z2307⟩,⟨⟨Z504,Z3335,Z504,Z504⟩,⟨(R u71 Z1150 71),Z3983,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1789,Z2395⟩,⟨⟨(R u6 Z641 6),Z3545,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1339,Z4062,Z1339,Z1339⟩,(R u7 Z1962 7),Z2551⟩⟩,⟨⟨⟨Z141,(R Z2802 u120 120),Z141,Z141⟩,⟨Z876,Z3793,Z876,Z876⟩,Z1487,Z2198⟩,⟨⟨(R u65 Z402 65),(R (R Z3183 u58 58) u61 61),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1035,Z3924,Z1035,Z1035⟩,(R u96 Z1634 96),Z2331⟩,⟨⟨Z539,Z3386,Z539,Z539⟩,⟨Z1216,Z4003,Z1216,Z1216⟩,(R (R u100 Z1850 100) u116 116),Z2420⟩,⟨⟨(R u70 Z679 70),Z3583,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1374 u123 123),Z4083,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2000 71),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2824,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z913,Z3854,Z913,Z913⟩,Z1517,(R u100 Z2254 100)⟩,⟨⟨Z437,(R u128 Z3239 128),Z437,Z437⟩,⟨(R u6 Z1069 6),Z3944,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1687 u113 113),Z2356⟩,⟨⟨Z568,Z3433,Z568,Z568⟩,⟨(R u121 Z1258 121),Z4023,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1889,(R Z2457 u44 44)⟩,⟨⟨(R u71 Z723 71),Z3633,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1405,Z4124,Z1405,Z1405⟩,(R u57 Z2070 57),(R u52 (R Z2671 u36 36) 52)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z792,Z3716,Z792,Z792⟩,⟨Z1430,Z4147,Z1430,Z1430⟩,Z2135⟩,⟨⟨(R u71 Z308 71),(R u57 Z2926 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z951,Z3883,Z951,Z951⟩,(R u96 Z1562 96),Z2281⟩,⟨⟨Z477,Z3318,Z477,Z477⟩,⟨(R u7 Z1120 7),Z3968,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2382⟩,⟨⟨Z612,Z3503,Z612,Z612⟩,⟨Z1312,Z4047,Z1312,Z1312⟩,(R u70 Z1935 70),(R u57 Z2499 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u56 Z2768 56),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z845,Z3759,Z845,Z845⟩,Z1465,(R Z2168 u122 122)⟩,⟨⟨Z368,(R u121 Z3142 121),Z368,Z368⟩,⟨(R Z1002 u116 116),Z3908,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u96 Z1614 96),Z2313⟩,⟨⟨Z512,Z3351,Z512,Z512⟩,⟨(R u71 Z1156 71),Z3987,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1829 100),Z2401⟩,⟨⟨(R u6 Z650 6),Z3564,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1347 u59 59),Z4068,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1971 7),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨Z188,(R u56 Z2807 56),Z188,Z188⟩,⟨Z884,Z3806,Z884,Z884⟩,Z1499,Z2209⟩,⟨⟨(R u65 Z409 65),(R u128 Z3199 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1043,Z3928,Z1043,Z1043⟩,(R u1 Z1649 1),Z2335⟩,⟨⟨(R Z552 u44 44),Z3403,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1226 57),Z4009,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1858,Z2425⟩,⟨⟨(R u7 Z694 7),Z3595,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1379,Z4088,Z1379,Z1379⟩,Z2005,(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2846,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z924,Z3861,Z924,Z924⟩,(R u96 Z1522 96),(R u100 Z2258 100)⟩,⟨⟨Z448,(R u128 Z3246 128),Z448,Z448⟩,⟨(R u6 Z1077 6),Z3948,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1710,Z2360⟩,⟨⟨Z575,Z3441,Z575,Z575⟩,⟨Z1269,Z4027,Z1269,Z1269⟩,(R Z1900 u69 69),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3644,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1409,Z4129,Z1409,Z1409⟩,(R u57 Z2078 57),Z2706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2751 u113 113),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z804 1),Z3724,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1436,Z4152,Z1436,Z1436⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z312 71),(R u121 Z2940 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u52 Z966 52),Z3895,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u96 Z1566 96),(R Z2297 u61 61)⟩,⟨⟨Z484,Z3322,Z484,Z484⟩,⟨(R u7 Z1127 7),Z3975,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1774 100),Z2386⟩,⟨⟨Z619,Z3517,Z619,Z619⟩,⟨(R Z1320 u122 122),Z4053,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1944 70),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2785,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z854,Z3763,Z854,Z854⟩,Z1475,Z2183⟩,⟨⟨(R u1 Z379 1),(R u121 Z3149 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1013,Z3912,Z1013,Z1013⟩,(R u128 (R u96 Z1622 96) 128),Z2323⟩,⟨⟨Z521,Z3373,Z521,Z521⟩,⟨(R u56 Z1167 56),Z3995,(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R u100 Z1836 100),Z2411⟩,⟨⟨(R u70 Z664 70),Z3570,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1359,Z4072,Z1359,Z1359⟩,(R u7 Z1977 7),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u56 Z2811 56),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z894,Z3828,Z894,Z894⟩,(R u96 Z1508 96),(R Z2219 u123 123)⟩,⟨⟨Z421,Z3211,Z421,Z421⟩,⟨(R Z1053 u69 69),Z3935,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1656 1),Z2341⟩,⟨⟨Z556,Z3413,Z556,Z556⟩,⟨(R u57 Z1234 57),Z4013,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1874 u5 5),Z2431⟩,⟨⟨(R u7 Z701 7),Z3603,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,Z4115,Z1389,Z1389⟩,(R Z2033 u36 36),(R u52 Z2651 52)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2853 u120 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z929,Z3866,Z929,Z929⟩,Z1532,Z2262⟩,⟨⟨Z454,(R u128 Z3291 128),Z454,Z454⟩,⟨(R u70 Z1089 70),Z3952,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1721 100),Z2365⟩,⟨⟨Z579,Z3469,Z579,Z579⟩,⟨Z1281,Z4032,Z1281,Z1281⟩,(R Z1904 u69 69),(R u128 Z2471 128)⟩,⟨⟨Z746,Z3663,Z746,Z746⟩,⟨(R u96 Z1413 96),Z4133,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u121 Z2093 121),Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u56 Z2755 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z814,Z3739,Z814,Z814⟩,⟨Z1445,Z4157,Z1445,Z1445⟩,Z2150⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3052,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z979,Z3900,Z979,Z979⟩,Z1571,(R Z2302 u61 61)⟩,⟨⟨Z496,Z3327,Z496,Z496⟩,⟨(R u71 Z1139 71),Z3979,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1780 100),Z2390⟩,⟨⟨(R Z628 u69 69),Z3524,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1328,Z4057,Z1328,Z1328⟩,(R u70 Z1950 70),(R u52 Z2544 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2796,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z868,Z3776,Z868,Z868⟩,Z1479,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u1 Z386 1),Z3178,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1027 u5 5),Z3920,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 (R u96 Z1629 96) 128),Z2327⟩,⟨⟨Z526,Z3380,Z526,Z526⟩,⟨(R u96 Z1191 96),Z3999,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R (R u100 Z1846 100) u116 116),Z2415⟩,⟨⟨(R u70 Z673 70),Z3578,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1370 u123 123),Z4079,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1993 71),Z2606⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2818,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z900,Z3835,Z900,Z900⟩,Z1512,Z2250⟩,⟨⟨Z428,(R (R (R Z3234 u59 59) u61 61) u64 64),Z428,Z428⟩,⟨(R u6 Z1060 6),Z3939,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1675 65),Z2346⟩,⟨⟨Z563,Z3424,Z563,Z563⟩,⟨(R u121 Z1251 121),Z4017,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1881,Z2435⟩,⟨⟨(R u71 Z714 71),Z3611,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1400 u32 32),Z4120,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u100 Z2048 100),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z2857 u120 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z937,Z3875,Z937,Z937⟩,Z1547,(R u100 Z2266 100)⟩,⟨⟨Z463,(R u128 (R u96 Z3297 96) 128),Z463,Z463⟩,⟨(R u70 Z1099 70),Z3960,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1727,Z2372⟩,⟨⟨Z596,Z3479,Z596,Z596⟩,⟨(R Z1292 u58 58),Z4038,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1914 6),(R u128 Z2478 128)⟩,⟨⟨(R u96 Z768 96),Z3690,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨Z1417,Z4138,Z1417,Z1417⟩,(R u121 Z2102 121),(R Z2725 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2734,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z781 96),Z3710,(R u96 Z781 96),(R u96 Z781 96)⟩,⟨Z1425,Z4144,Z1425,Z1425⟩,Z2112⟩,⟨⟨(R u71 Z301 71),(R u56 (R u52 Z2871 52) 56),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z948,Z3880,Z948,Z948⟩,(R Z1555 u32 32),Z2276⟩,⟨⟨Z472,(R u128 (R u96 Z3309 96) 128),Z472,Z472⟩,⟨Z1110,Z3965,Z1110,Z1110⟩,Z1744,Z2379⟩,⟨⟨Z607,Z3498,Z607,Z607⟩,⟨Z1301,Z4043,Z1301,Z1301⟩,(R u6 Z1923 6),(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2762,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z832 65),Z3756,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1454 u61 61),Z4166,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2164 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z3136 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z999 u116 116),Z3905,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1578,Z2309⟩,⟨⟨Z506,Z3337,Z506,Z506⟩,⟨(R u71 Z1152 71),Z3984,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1798,Z2396⟩,⟨⟨(R u6 Z642 6),Z3546,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1344 u59 59),Z4063,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1965 7),(R u52 Z2554 52)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z2803 u120 120),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z878,Z3801,Z878,Z878⟩,Z1488,Z2200⟩,⟨⟨(R u65 Z403 65),(R (R Z3184 u58 58) u64 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1037,Z3925,Z1037,Z1037⟩,Z1640,Z2332⟩,⟨⟨Z548,Z3388,Z548,Z548⟩,⟨(R u57 Z1220 57),Z4004,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R u100 Z1851 100) u116 116),Z2421⟩,⟨⟨Z682,Z3589,Z682,Z682⟩,⟨Z1375,Z4084,Z1375,Z1375⟩,(R u71 Z2002 71),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2843,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z916,Z3858,Z916,Z916⟩,(R u96 Z1518 96),Z2255⟩,⟨⟨Z440,(R u128 Z3240 128),Z440,Z440⟩,⟨(R u6 Z1071 6),Z3945,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1693,Z2357⟩,⟨⟨Z569,Z3434,Z569,Z569⟩,⟨(R u121 Z1260 121),Z4024,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1890,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3635,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u96 Z1406 96),Z4125,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u57 Z2072 57),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2747 u113 113),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z795 1),Z3718,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1431,Z4148,Z1431,Z1431⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u71 Z309 71),(R u57 Z2927 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z954,Z3884,Z954,Z954⟩,(R u96 Z1563 96),Z2283⟩,⟨⟨Z478,Z3319,Z478,Z478⟩,⟨(R u7 Z1122 7),Z3969,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1768 u36 36),Z2383⟩,⟨⟨Z613,Z3505,Z613,Z613⟩,⟨(R Z1317 u122 122),Z4048,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1938 70),(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2770,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z846,Z3760,Z846,Z846⟩,Z1466,(R Z2169 u122 122)⟩,⟨⟨(R u1 Z370 1),(R u121 Z3143 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1003 u116 116),Z3909,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u128 (R u96 Z1617 96) 128),Z2315⟩,⟨⟨Z513,Z3352,Z513,Z513⟩,⟨Z1158,Z3988,Z1158,Z1158⟩,(R u100 Z1830 100),Z2404⟩,⟨⟨(R u6 Z651 6),Z3566,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1348 u59 59),Z4069,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1973 7),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u56 Z2808 56),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z886,Z3823,Z886,Z886⟩,Z1500,Z2211⟩,⟨⟨(R u65 Z411 65),(R u128 Z3200 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1045,Z3929,Z1045,Z1045⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨(R Z553 u44 44),Z3408,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1229 57),Z4010,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1860,Z2427⟩,⟨⟨(R u7 Z695 7),Z3596,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1383,Z4089,Z1383,Z1383⟩,Z2011,(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2847,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z925,Z3862,Z925,Z925⟩,(R u96 Z1523 96),Z2259⟩,⟨⟨Z450,(R u128 Z3247 128),Z450,Z450⟩,⟨Z1079,Z3949,Z1079,Z1079⟩,(R Z1715 u36 36),Z2361⟩,⟨⟨Z576,Z3443,Z576,Z576⟩,⟨Z1272,Z4029,Z1272,Z1272⟩,(R Z1901 u69 69),(R u128 Z2464 128)⟩,⟨⟨(R u71 Z732 71),Z3645,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1410,Z4130,Z1410,Z1410⟩,(R u57 Z2080 57),Z2707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2752 u113 113),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z808 1),Z3733,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1439,Z4153,Z1439,Z1439⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u71 Z313 71),(R u121 Z2941 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u52 Z969 52),Z3896,(R u52 Z969 52),(R u52 Z969 52)⟩,(R u96 Z1567 96),(R Z2299 u61 61)⟩,⟨⟨Z490,Z3323,Z490,Z490⟩,⟨(R u7 Z1129 7),Z3976,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1775 100),Z2387⟩,⟨⟨Z622,Z3519,Z622,Z622⟩,⟨(R Z1321 u122 122),Z4054,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1946 70),Z2511⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z856,Z3765,Z856,Z856⟩,Z1476,Z2185⟩,⟨⟨(R u1 Z382 1),(R u121 Z3150 121),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1019,Z3917,Z1019,Z1019⟩,(R u128 (R u96 Z1623 96) 128),Z2324⟩,⟨⟨Z522,Z3375,Z522,Z522⟩,⟨(R u56 Z1170 56),Z3996,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u100 Z1838 100),Z2412⟩,⟨⟨(R u70 Z667 70),Z3572,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1360,Z4074,Z1360,Z1360⟩,(R u7 Z1978 7),Z2594⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u56 Z2814 56),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z896,Z3829,Z896,Z896⟩,(R u96 Z1509 96),(R Z2220 u123 123)⟩,⟨⟨Z424,Z3231,Z424,Z424⟩,⟨(R Z1055 u69 69),Z3936,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1659 1),Z2342⟩,⟨⟨Z557,Z3415,Z557,Z557⟩,⟨(R u57 Z1235 57),Z4014,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1875 u5 5),Z2432⟩,⟨⟨(R u7 Z703 7),Z3606,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,Z4116,Z1390,Z1390⟩,(R u100 Z2038 100),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2854 u120 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z931,Z3868,Z931,Z931⟩,Z1534,(R u100 Z2263 100)⟩,⟨⟨Z457,(R u128 Z3293 128),Z457,Z457⟩,⟨(R u70 Z1091 70),Z3957,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1722 100),Z2366⟩,⟨⟨Z580,Z3470,Z580,Z580⟩,⟨Z1286,Z4033,Z1286,Z1286⟩,Z1905,(R u128 Z2473 128)⟩,⟨⟨Z752,Z3665,Z752,Z752⟩,⟨(R u96 Z1414 96),Z4134,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u121 Z2096 121),(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u56 Z2756 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z821 65),Z3741,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1450 u61 61),Z4159,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2154⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z980,Z3901,Z980,Z980⟩,Z1572,Z2304⟩,⟨⟨Z500,Z3328,Z500,Z500⟩,⟨(R u71 Z1142 71),Z3980,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1783,Z2392⟩,⟨⟨Z633,Z3531,Z633,Z633⟩,⟨Z1330,Z4058,Z1330,Z1330⟩,(R u70 Z1951 70),(R u52 Z2545 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2797,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z872,Z3778,Z872,Z872⟩,Z1480,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z391,(R (R (R Z3179 u58 58) u61 61) u64 64),Z391,Z391⟩,⟨(R Z1028 u5 5),Z3921,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u128 (R u96 Z1631 96) 128),Z2328⟩,⟨⟨Z527,Z3382,Z527,Z527⟩,⟨(R u96 Z1194 96),Z4000,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u100 Z1847 100),Z2416⟩,⟨⟨(R u70 Z674 70),Z3579,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1371 u123 123),Z4080,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1994 71),Z2610⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2820,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z903,Z3837,Z903,Z903⟩,Z1513,(R u100 Z2251 100)⟩,⟨⟨Z431,(R (R Z3235 u61 61) u64 64),Z431,Z431⟩,⟨(R u6 Z1063 6),Z3940,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),Z2348⟩,⟨⟨Z564,Z3425,Z564,Z564⟩,⟨(R u121 Z1252 121),Z4018,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1883,Z2437⟩,⟨⟨(R u71 Z717 71),Z3613,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u96 Z1402 96),Z4121,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R Z2061 u120 120),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u56 (R u52 Z2860 52) 56),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z939,Z3876,Z939,Z939⟩,Z1549,(R u100 Z2267 100)⟩,⟨⟨Z466,(R u128 (R u96 Z3300 96) 128),Z466,Z466⟩,⟨(R u70 Z1100 70),Z3961,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1730 100),Z2374⟩,⟨⟨Z599,Z3488,Z599,Z599⟩,⟨(R Z1293 u58 58),Z4039,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1915 6),(R u128 Z2480 128)⟩,⟨⟨Z769,Z3691,Z769,Z769⟩,⟨(R u96 Z1418 96),Z4139,(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u121 Z2104 121),(R Z2726 u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476684 ok2476684)
