import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1473396 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138551351017536) (lf 286739) (lf 286739)) (lf 7449468967) (lf 13758980293) (lf 1657386792661942320)) (node (lf 1677910035) (lf 3825639465) (lf 14295793812) (lf 3416479)) (node (lf 2080595991) (lf 139100905971869) (lf 123710025195679) (lf 3178821)) (node (lf 1026919682362613922) (lf 117111478853827) (lf 131407546245291) (lf 3416479))) (node (node (node (lf 368669) (lf 138553095848026) (lf 368669) (lf 368669)) (lf 62126769446959) (lf 13893198023) (lf 811059)) (node (lf 119307817394325) (lf 12416524441) (lf 14564270233) (lf 3244303)) (node (lf 53328528793625) (lf 4228341791) (lf 1153045214564909264) (lf 3539285)) (node (lf 101716705222793) (lf 5302198343) (lf 68727060930661) (lf 109961363914776))) (node (node (lf 1812111379) (lf 1080969475564880040) (lf 12396716465226540220488) (lf 208915598770268)) (node (lf 120407194837147) (lf 104466155389082) (lf 53332555817037) (lf 3326241)) (node (lf 2617548835) (lf 106115691421881) (lf 1603340847750594596) (lf 3440993)) (node (lf 102816082649251) (lf 128106595131529) (lf 139104127639725) (lf 1376296))) (node (node (lf 10182981046451145187346) (lf 11363464596172608667668) (lf 5704933395) (lf 17249050849)) (node (lf 6241394717) (lf 95507501207548606221221916) (lf 105181121531399715726917660) (lf 3408183)) (node (lf 55528894308389) (lf 6644342851) (lf 15638241481) (lf 3408241)) (node (lf 12684992683) (lf 120410416439491) (lf 7584211023) (lf 116560715481146)))) (node (node (node (node (lf 1597587) (lf 128656283091016) (lf 1597587) (lf 1597587)) (lf 12819243183) (lf 15906480325) (lf 141303419347153)) (node (lf 87421443301523) (lf 3825541145) (lf 188021991850006) (lf 3547567)) (node (lf 10805829787) (lf 9298023808193998979228) (lf 53332555735073) (lf 3424585)) (node (lf 2751782947) (lf 125908377182403) (lf 130857723322538) (lf 3539325))) (node (node (node (lf 1679533) (lf 131956428636256) (lf 1679533) (lf 1679533)) (lf 106114751783085) (lf 16040714439) (lf 2105561)) (node (lf 6789122479188201341064) (lf 34638710399003) (lf 51133398278171) (lf 3227925)) (node (lf 53330676293657) (lf 105565935583406) (lf 9445746397715736690848) (lf 3490135)) (node (lf 8560118005452542083208) (lf 13423403202) (lf 68727060930605) (lf 125354526933016))) (node (node (lf 10134659219) (lf 3557187619) (lf 123709085556937) (lf 17181941996)) (node (lf 120407194820755) (lf 68723839311931) (lf 68725718605909) (lf 3424553)) (node (lf 6644097059) (lf 106115691323553) (lf 130307766132933) (lf 3391845)) (node (lf 837765199746654370) (lf 8560262138234951729288) (lf 139104396091597) (lf 102266661453876))) (node (node (lf 117108525670547) (lf 103366442524836) (lf 6107586627) (lf 141304224555201)) (node (lf 10805813403) (lf 139101174472891) (lf 6510338139) (lf 3522871)) (node (lf 95119098552483) (lf 13356277955) (lf 132506789159081) (lf 3359091)) (node (lf 15906250925) (lf 1053955576194228418) (lf 13503521126143666798638) (lf 1523770)))) (node (node (node (node (lf 40134926082057) (lf 1736788) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 6376005711) (lf 141303419117745)) (node (lf 1253401) (lf 35737953443865) (lf 15101272277) (lf 3178765)) (node (lf 10671579287) (lf 35738356244511) (lf 1585320401457250336) (lf 3260747)) (node (lf 11275657378) (lf 125908377247941) (lf 1941613) (lf 3441023))) (node (node (node (lf 647215) (lf 131956697071716) (lf 647215) (lf 647215)) (lf 132504104607919) (lf 53331750412361) (lf 1777849)) (node (lf 7969822190145161576584) (lf 11584834533905444192282) (lf 12765570287405265141786) (lf 3490073)) (node (lf 123708011454623) (lf 1581121) (lf 6778806307) (lf 3440987)) (node (lf 58827831877675) (lf 44535120453701) (lf 132507057873125) (lf 138548666662936))) (node (node (lf 1220629) (lf 417811) (lf 1008921229322191048) (lf 7449862207)) (node (lf 981871590655615122) (lf 68723570860077) (lf 53332555767885) (lf 3309867)) (node (lf 11476983971) (lf 7121298999747529801888) (lf 129757943210180) (lf 3539301)) (node (lf 3020251173) (lf 58829979623499) (lf 9298240007368016167116) (lf 119858847760436))) (node (node (lf 117110136316053) (lf 4228325399) (lf 1531274456545771588) (lf 141303419248833)) (node (lf 12684894365) (lf 139100906021037) (lf 6510338127) (lf 3522875)) (node (lf 125905692565667) (lf 1613893) (lf 61030211084331) (lf 3506547)) (node (lf 8707709976289488486564) (lf 6241755211) (lf 131957436268718) (lf 109964048269376)))) (node (node (node (node (lf 110512261243017) (lf 123159932829786) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715651750) (lf 7449862223) (lf 9445818464107209818288)) (node (lf 10330428900450345598984) (lf 12416622761) (lf 14564368537) (lf 3293453)) (node (lf 14966579351) (lf 4362592303) (lf 123710025113761) (lf 3391829)) (node (lf 26940786663461) (lf 1026937276964839618) (lf 68726792478821) (lf 92369177608216))) (node (node (node (lf 1695919) (lf 2064508) (lf 1695919) (lf 1695919)) (lf 132504104607913) (lf 62127843418185) (lf 15638143161)) (node (lf 50031738740763) (lf 104466222637226) (lf 122060489179290) (lf 3244315)) (node (lf 123708011454617) (lf 11806208975238779568160) (lf 59930162520133) (lf 3342685)) (node (lf 102816082665643) (lf 128106595147913) (lf 139104127639781) (lf 116559507521576))) (node (node (lf 29139004497941) (lf 11363464596172608782372) (lf 1080987069898653896) (lf 210014103650366)) (node (lf 4093878299) (lf 68723839311917) (lf 68725987057693) (lf 3473717)) (node (lf 55528088969251) (lf 9445602264933327044768) (lf 1062977070777794724) (lf 3342701)) (node (lf 7315234853) (lf 120410416455883) (lf 9298226494919463764140) (lf 128654940913716))) (node (node (lf 954862087250813074) (lf 1396146674166186006) (lf 1531274456545656852) (lf 3195139)) (node (lf 2214846491) (lf 139101174472885) (lf 6376087583) (lf 3408193)) (node (lf 125906229469349) (lf 55531042054213) (lf 61030076801067) (lf 3187075)) (node (lf 3154468903) (lf 6241755205) (lf 62129856946257) (lf 125357211287616))))) (node (node (node (node (node (lf 548883) (lf 123158724870216) (lf 548883) (lf 548883)) (lf 7449600047) (lf 15906480331) (lf 1657386792527724592)) (node (lf 204823) (lf 3825639449) (lf 118761551593620) (lf 3449251)) (node (lf 4228112411) (lf 7084401006900703232156) (lf 123160269275294) (lf 3342661)) (node (lf 1026919682631049378) (lf 125907571876035) (lf 130307900137643) (lf 3441021))) (node (node (node (lf 147339658756124) (lf 125359358771296) (lf 147339658756124) (lf 147339658756124)) (lf 35737416605737) (lf 14966972619) (lf 679987)) (node (lf 101715094446217) (lf 864792845361676440) (lf 1008925627771322520) (lf 3260687)) (node (lf 53330676293663) (lf 516127) (lf 1013431976446263456) (lf 3359063)) (node (lf 128104984289417) (lf 5302181955) (lf 62129722662989) (lf 116558433779736))) (node (node (lf 3422724115) (lf 1080969475564863656) (lf 123709085573321) (lf 208915598770236)) (node (lf 102814874558611) (lf 1548349) (lf 68725987057755) (lf 3227941)) (node (lf 2885984291) (lf 106115691421857) (lf 1603336999258325028) (lf 3490145)) (node (lf 129204361715875) (lf 128107668971721) (lf 139104396091621) (lf 128654135607336))) (node (node (lf 99516071190675) (lf 103916265447573) (lf 745555) (lf 17249050817)) (node (lf 4093878293) (lf 106115557187765) (lf 105181121517887267174711324) (lf 3424567)) (node (lf 55528894341157) (lf 5033746499) (lf 15638241449) (lf 3441009)) (node (lf 15906218155) (lf 129207314800843) (lf 7584210991) (lf 119859250413626)))) (node (node (node (node (lf 1597603) (lf 119860995244116) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 1062963875027697860) (lf 132507057660081)) (node (lf 86871620378770) (lf 35737953542185) (lf 188022797156374) (lf 3383707)) (node (lf 10805829783) (lf 1564735) (lf 1585320401457348688) (lf 3457353)) (node (lf 3154452519) (lf 117111747322053) (lf 1071986469458493610) (lf 3359103))) (node (node (node (lf 13691617436) (lf 138553498501216) (lf 13691617436) (lf 13691617436)) (lf 132503030849709) (lf 16040845519) (lf 2105529)) (node (lf 7969714099905612644488) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 3277077)) (node (lf 10625612834976808796184) (lf 105565935583390) (lf 1153045214162190496) (lf 3539287)) (node (lf 8560118009301034123400) (lf 13826064583) (lf 68726792429645) (lf 1245208))) (node (node (lf 10403094675) (lf 3557187603) (lf 132505178579145) (lf 140754468831420)) (node (lf 120409073901723) (lf 33539064504365) (lf 51133398294557) (lf 3162411)) (node (lf 6644129827) (lf 141300197744817) (lf 130307766132901) (lf 3424613)) (node (lf 1053937981860438178) (lf 8560262142083443769480) (lf 139104396091565) (lf 105565196386356))) (node (node (lf 117110136283283) (lf 103366442524820) (lf 6107586579) (lf 17248952545)) (node (lf 10537361557) (lf 103916399665325) (lf 6510338127) (lf 3359035)) (node (lf 99517145063587) (lf 13624713411) (lf 15638012073) (lf 3391859)) (node (lf 12684992677) (lf 1679437) (lf 132507192090831) (lf 128655343566906)))) (node (node (node (node (lf 145138219417609) (lf 128657088397396) (lf 145138219417609) (lf 145138219417609)) (lf 12819226791) (lf 7449747535) (lf 9445818464107210014928)) (node (lf 18143619768341) (lf 106115288703145) (lf 123709622493337) (lf 3195149)) (node (lf 12819095707) (lf 4362592315) (lf 123710025179345) (lf 3178833)) (node (lf 11678318759) (lf 954875284611965122) (lf 62129722712165) (lf 3473791))) (node (node (node (lf 148439304618014) (lf 138553766936676) (lf 148439304618014) (lf 148439304618014)) (lf 106114751766697) (lf 62127843434569) (lf 17248887001)) (node (lf 7969822190145161560200) (lf 105016045559963) (lf 122610245001371) (lf 3522841)) (node (lf 106113677893785) (lf 35738356162593) (lf 7181459523) (lf 3490139)) (node (lf 58827831894059) (lf 40136939708425) (lf 139104396091627) (lf 98967321215016))) (node (node (lf 29138736029715) (lf 1482805) (lf 1080978823360118984) (lf 25636487262)) (node (lf 1286173) (lf 35738221977645) (lf 68725987057749) (lf 3375413)) (node (lf 93469629776035) (lf 9445602264933595545776) (lf 129757943210148) (lf 3359083)) (node (lf 7315234859) (lf 58829979639883) (lf 9298240007368016167084) (lf 123157382692916))) (node (node (lf 117110136348821) (lf 4228276247) (lf 1531274456545771540) (lf 1157563658807279808)) (node (lf 12684861589) (lf 139100906021021) (lf 6510338079) (lf 3277117)) (node (lf 125906229436579) (lf 46734143692867) (lf 59930565173323) (lf 3539315)) (node (lf 1433647) (lf 7315497035) (lf 131957436039342) (lf 116561118134336)))) (node (node (node (node (lf 11275534473) (lf 125358956118106) (lf 11275534473) (lf 11275534473)) (lf 1450033) (lf 14027448523) (lf 9445818464106941382832)) (node (lf 10330428900450345582600) (lf 12416622745) (lf 15101272265) (lf 3326221)) (node (lf 14966841503) (lf 4362592287) (lf 141302345490593) (lf 3424597)) (node (lf 89462576903014139050622984) (lf 1026937276964864197) (lf 59930565189677) (lf 98966247473176))) (node (node (node (lf 13825851550) (lf 131957099724906) (lf 13825851550) (lf 13825851550)) (lf 864788446912544936) (lf 62128917192781) (lf 140753059381432)) (node (lf 50031738707987) (lf 104466222637210) (lf 14698496154) (lf 3277083)) (node (lf 864779649745649816) (lf 11806208975238779502624) (lf 59930162520101) (lf 3318163)) (node (lf 102815948431523) (lf 119311039013061) (lf 130307900350669) (lf 119858042454056))) (node (node (lf 46732801155093) (lf 11363464596172608782356) (lf 696403) (lf 210014103650366)) (node (lf 6241361947) (lf 68723839311901) (lf 68725718556749) (lf 3506485)) (node (lf 55528894275619) (lf 9445602263833815416992) (lf 16175145189) (lf 3285391)) (node (lf 7315365933) (lf 120410282221763) (lf 9298240007367613317292) (lf 131953475846196))) (node (node (lf 954862087519248530) (lf 1396149972701069334) (lf 14497259716) (lf 3219847)) (node (lf 2214846487) (lf 139101174472877) (lf 778319) (lf 3440961)) (node (lf 125906229502117) (lf 55531042086981) (lf 13355938164705535475786) (lf 3219847)) (node (lf 4228243499) (lf 7315497029) (lf 1657386792662171728) (lf 1572928))))) (node (node (node (node (node (lf 141841429446674) (lf 125357748158536) (lf 141841429446674) (lf 141841429446674)) (lf 11879702699) (lf 14027432133) (lf 132507192074449)) (node (lf 188435) (lf 4362543145) (lf 188022797254726) (lf 3482023)) (node (lf 6375596059) (lf 9298023808194401632412) (lf 122610177917086) (lf 3162439)) (node (lf 1026919682631073957) (lf 117111747289283) (lf 131407411765419) (lf 3473789))) (node (node (node (lf 1417373) (lf 1835104) (lf 1417373) (lf 1417373)) (lf 62126769446957) (lf 16040714443) (lf 203416228479026)) (node (lf 119309428007061) (lf 1531963) (lf 1794139) (lf 3293455)) (node (lf 35736342732825) (lf 106115691405487) (lf 1153045214564909216) (lf 3408215)) (node (lf 8560118009301034123428) (lf 1468216364308684866) (lf 62129722662957) (lf 119856968712216))) (node (node (lf 1812127763) (lf 434227) (lf 132505178595529) (lf 208915598639164)) (node (lf 120407060603027) (lf 35738222026805) (lf 53332555816989) (lf 3309861)) (node (lf 6644080675) (lf 141300197744829) (lf 13134568224772871192612) (lf 3514795)) (node (lf 129205167055019) (lf 8560262142083443769540) (lf 132507057823949) (lf 131952670539816))) (node (node (lf 117108257235091) (lf 101716973625493) (lf 680003) (lf 141304224686305)) (node (lf 6241361941) (lf 106115557187757) (lf 1826911) (lf 3473719)) (node (lf 10773132750418941878306) (lf 6644359235) (lf 16175145161) (lf 3457393)) (node (lf 11879686309) (lf 129207314768067) (lf 7449960527) (lf 123157785346106)))) (node (node (node (node (lf 13020446866) (lf 123159530176596) (lf 13020446866) (lf 13020446866)) (lf 11745452199) (lf 5436465227) (lf 141303419314385)) (node (lf 10604445847) (lf 35737953542169) (lf 1540282755110715414) (lf 3178761)) (node (lf 12819112095) (lf 4362592315) (lf 1585320401457348640) (lf 3162443)) (node (lf 3154436131) (lf 125907840344261) (lf 129758144315562) (lf 3383707))) (node (node (node (lf 385055) (lf 1867876) (lf 385055) (lf 385055)) (lf 106114751783081) (lf 8781650092566125297862) (lf 1908953)) (node (lf 7969822190145161576596) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 3326229)) (node (lf 106113677910173) (lf 105565935485086) (lf 7181475939) (lf 3359067)) (node (lf 8560118009301034107016) (lf 13826056386) (lf 68726792429613) (lf 128653061865496))) (node (node (lf 10403111059) (lf 483379) (lf 132506252353741) (lf 17181941948)) (node (lf 120409073868947) (lf 33539064504349) (lf 68725718605901) (lf 3195179)) (node (lf 11208532131) (lf 106115557171361) (lf 128108474179749) (lf 3457381)) (node (lf 1053944578930204834) (lf 8560262142083443753096) (lf 139104127590605) (lf 109963242962996))) (node (node (lf 99516339658901) (lf 101167217803412) (lf 1744981) (lf 17248952513)) (node (lf 12684861595) (lf 103916399665309) (lf 794719) (lf 3391803)) (node (lf 125905424130211) (lf 13624729795) (lf 1080992018976014504) (lf 3424627)) (node (lf 15906218149) (lf 5436448843) (lf 132507192090799) (lf 131953878499386)))) (node (node (node (node (lf 145140366901257) (lf 131955623329876) (lf 145140366901257) (lf 145140366901257)) (lf 16040452263) (lf 5302214727) (lf 9445818464107210014896)) (node (lf 10330428900450345598996) (lf 106115288703129) (lf 14564368585) (lf 3244301)) (node (lf 14966579355) (lf 4362592287) (lf 123710025179297) (lf 3211601)) (node (lf 11678310562) (lf 1026932878649893058) (lf 68727060930667) (lf 3506559))) (node (node (node (lf 1433759) (lf 1917034) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 62128917192783) (lf 17248886969)) (node (lf 1269787) (lf 103916399583387) (lf 14899962058) (lf 3162395)) (node (lf 123705863938201) (lf 35738221944865) (lf 7181459491) (lf 3195229)) (node (lf 58827831861283) (lf 1477224663142137864) (lf 132507057873101) (lf 102265856147496))) (node (node (lf 46730922074131) (lf 33538661834789) (lf 1080987069898670284) (lf 25636487230)) (node (lf 2214830107) (lf 35738221977629) (lf 53332555767837) (lf 3391797)) (node (lf 1351717) (lf 9445602264933595545760) (lf 127558718357668) (lf 3391851)) (node (lf 3288703013) (lf 58829979607107) (lf 8855504637150434525356) (lf 125356405981236))) (node (node (lf 810733705035423890) (lf 1396149973103820838) (lf 1531270608053633044) (lf 3162371)) (node (lf 846764701413228692) (lf 106115557138605) (lf 778331) (lf 3350935)) (node (lf 99517413531813) (lf 55531042021443) (lf 59930565173291) (lf 3252619)) (node (lf 3288719403) (lf 5436448837) (lf 131407344681134) (lf 119859653066816)))) (node (node (node (node (lf 13423018121) (lf 1785946) (lf 13423018121) (lf 13423018121)) (lf 35737416622121) (lf 14966989007) (lf 9445818463007429755056)) (node (lf 84122774184073) (lf 12953526441) (lf 123709622395033) (lf 3162383)) (node (lf 1318945) (lf 516155) (lf 123709622460577) (lf 3473749)) (node (lf 10920724719606218145800) (lf 1630279) (lf 68726792478797) (lf 102264782405656))) (node (node (node (lf 1204243) (lf 138554169589866) (lf 1204243) (lf 1204243)) (lf 1080961229026328744) (lf 62128917192777) (lf 2072701)) (node (lf 10404224882845128286226) (lf 855787295844155546) (lf 122060489179290) (lf 3178785)) (node (lf 1008894837821505688) (lf 11806208975238511067168) (lf 55531981545509) (lf 3375457)) (node (lf 129204227498147) (lf 128107132035269) (lf 130307900350637) (lf 123156577386536))) (node (node (lf 46732801187861) (lf 11363446580124630417428) (lf 6107603027) (lf 210014103650366)) (node (lf 2214830101) (lf 68723570810925) (lf 68725718556701) (lf 3522869)) (node (lf 29140078370853) (lf 1597507) (lf 132506789388489) (lf 3309935)) (node (lf 11879686315) (lf 129206375243971) (lf 1957999) (lf 138550545711156))) (node (node (lf 954862087519273109) (lf 1515577) (lf 14497259668) (lf 3227907)) (node (lf 4228128799) (lf 139101174472861) (lf 778271) (lf 3522881)) (node (lf 810742502202319010) (lf 11953940561512800755778) (lf 13355938164705535475754) (lf 3375485)) (node (lf 7449468971) (lf 7315628109) (lf 1657386792662171696) (lf 128655746220096))))) (node (node (node (node (node (lf 1335443) (lf 1638472) (lf 1335443) (lf 1335443)) (lf 11879702695) (lf 15906513101) (lf 132507057856721)) (node (lf 253975) (lf 4362543129) (lf 188022797254678) (lf 3514795)) (node (lf 4228112407) (lf 9298010295745849426076) (lf 1843297) (lf 3342663)) (node (lf 1368103) (lf 125907840311491) (lf 130857723322570) (lf 3506557))) (node (node (node (lf 1679517) (lf 128657893703776) (lf 1679517) (lf 1679517)) (lf 62126769446953) (lf 14966972615) (lf 2105577)) (node (lf 101715631349897) (lf 34638710399019) (lf 52233044189211) (lf 3178773)) (node (lf 53330676293661) (lf 106115691405471) (lf 1153045214564843680) (lf 3424599)) (node (lf 8560081976655523119240) (lf 113812943986883) (lf 68727060930637) (lf 123155503644696))) (node (node (lf 5570256915) (lf 3959857203) (lf 132506252353743) (lf 1711436585126035516)) (node (lf 120409073885339) (lf 35738222026797) (lf 51133398294605) (lf 3375401)) (node (lf 3422871587) (lf 106115691389105) (lf 1603340847750348836) (lf 3375461)) (node (lf 129205167022243) (lf 7969930299079227113608) (lf 132507057823917) (lf 138549740404776))) (node (node (lf 99516339626131) (lf 103915996881045) (lf 679955) (lf 141304224686273)) (node (lf 6241624093) (lf 106115557187741) (lf 6510338139) (lf 3506487)) (node (lf 10773348923201055662114) (lf 6644392003) (lf 16175145129) (lf 3482023)) (node (lf 12685025453) (lf 981897982156300482) (lf 7449960495) (lf 125356808634426)))) (node (node (node (node (lf 1122313) (lf 125358553464916) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 5436465223) (lf 132506789224625)) (node (lf 10604437650) (lf 31339638497305) (lf 123709622493385) (lf 3211529)) (node (lf 14966595743) (lf 35738356244527) (lf 12986944728738600452128) (lf 3195211)) (node (lf 96218610196643) (lf 125908377215173) (lf 130857655943338) (lf 3408255))) (node (node (node (lf 647199) (lf 128658162139236) (lf 647199) (lf 647199)) (lf 132503030849705) (lf 1712209) (lf 1908921)) (node (lf 7969822186296669536392) (lf 11584825526706189451290) (lf 12765561280206010400794) (lf 3424537)) (node (lf 123705863954585) (lf 105015844126878) (lf 6778806339) (lf 3391835)) (node (lf 1400875) (lf 1646665) (lf 110016382146554406048989228) (lf 131951596797976))) (node (node (lf 84672462880915) (lf 417827) (lf 132506252353737) (lf 16980476092)) (node (lf 837756402579759250) (lf 68723570860085) (lf 68725718605853) (lf 3260715)) (node (lf 11476967587) (lf 106115557105825) (lf 130307497435301) (lf 3506533)) (node (lf 1417261) (lf 1663051) (lf 139104127590573) (lf 116560312827956))) (node (node (lf 117108525703317) (lf 103366241058964) (lf 51132995624981) (lf 17248821441)) (node (lf 10805813397) (lf 139100906021045) (lf 6510338079) (lf 3440955)) (node (lf 99517413499043) (lf 111063963566275) (lf 1925227) (lf 3473779)) (node (lf 15906349229) (lf 5167996997) (lf 131957436268750) (lf 138550948364346)))) (node (node (node (node (lf 145140367032329) (lf 138552693194836) (lf 145140367032329) (lf 145140367032329)) (lf 16040583343) (lf 7449731143) (lf 8892402629997261095088)) (node (lf 10330428896601853558792) (lf 12953526453) (lf 119311307448473) (lf 3260685)) (node (lf 12819095703) (lf 532543) (lf 141302345490641) (lf 3375445)) (node (lf 1384489) (lf 1026937276696404162) (lf 62129722712141) (lf 3539327))) (node (node (node (lf 1695903) (lf 1966192) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 53331750395977) (lf 17248755897)) (node (lf 50031738724379) (lf 105015911211163) (lf 14899962010) (lf 3195163)) (node (lf 123708011454621) (lf 11806208975238779568176) (lf 1876069) (lf 3277149)) (node (lf 10994736874783114616866) (lf 128106595147973) (lf 132507057873069) (lf 105564391079976))) (node (node (lf 46732801122323) (lf 33538661834773) (lf 1080987069898670280) (lf 25636356158)) (node (lf 1946378261) (lf 68723839311925) (lf 68725987057741) (lf 3424565)) (node (lf 29139809902627) (lf 9445602264933595480224) (lf 129757741613220) (lf 3309933)) (node (lf 7315267629) (lf 12175328513094859710530) (lf 9298240007368015970476) (lf 1474612))) (node (node (lf 954848893111279762) (lf 1396149973103820822) (lf 12544200348022960848916) (lf 3187075)) (node (lf 1302559) (lf 106115557138589) (lf 6376087631) (lf 3375425)) (node (lf 125905692598437) (lf 46734412161093) (lf 61030076801099) (lf 3449251)) (node (lf 7449485359) (lf 7315529805) (lf 1974385) (lf 123158187999296)))) (node (node (node (node (lf 13423149193) (lf 131956025983066) (lf 13423149193) (lf 13423149193)) (lf 62125695688745) (lf 16040730831) (lf 811091)) (node (lf 101715094462613) (lf 12953526425) (lf 15101272217) (lf 3211535)) (node (lf 35736342749209) (lf 4228341807) (lf 141302345375905) (lf 3490133)) (node (lf 10920724719606218129416) (lf 4899528771) (lf 68726792478765) (lf 105563317338136))) (node (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 1080969475564880044) (lf 12396644407632502292552) (lf 68726792364093)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 53332555817045) (lf 3277089)) (node (lf 1008911880453079196) (lf 11806208974138999439392) (lf 1603340847750594628) (lf 3408225)) (node (lf 129205167038635) (lf 128107668906181) (lf 139104127639757) (lf 125355600674856))) (node (node (lf 10182836931263069331474) (lf 11363464594523139899412) (lf 5704933443) (lf 17249050865)) (node (lf 4093911069) (lf 68723570810909) (lf 105180088500219139439820828) (lf 3359031)) (node (lf 55528357437477) (lf 4765294659) (lf 132506789388457) (lf 3375473)) (node (lf 11611234469) (lf 129207314784459) (lf 7584211051) (lf 105565599039546))) (node (node (lf 1237015) (lf 4362543157) (lf 118761551593620) (lf 3326211)) (node (lf 6375612447) (lf 139100905971885) (lf 123710025195727) (lf 3547567)) (node (lf 1026915284316102818) (lf 112713432342723) (lf 131407546245323) (lf 3391869)) (node (lf 4228243495) (lf 14027432139) (lf 13577312605488510795824) (lf 131954281152576))))))
set_option maxRecDepth 524288 in
private def p1473396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x190416f82dd09ae008a4e6c203040209d24e5c32309e6195a02cc05905be096a34cc0230e761a624e4c4f508c612124e3c5950c852716261880a9387147430e49c18c2a101c30d478b887a1e2c49542e985d219324dfc68f0cf319e400249bd838a0ae24ddc2c3057126e6311894a936f0ba432549b58ad6128431d49b3809603ac03d49b1829e060a0a8c151057126be00c84a1016126b626186409357020c3d149a991de190a085c10b011d269e0e382b8934b0b0c1a949a385c60d524d0c10901d204f24cfc463101526762fe8643115e1d824cdc38d0aa1236616082b901da21a22e9c5c711b117462e880290ba51c163bc87049333093418e82ac932f009c01285d4932b1934195c4b7096a07bc076888500550ca61958035065125ce3c1874109b225cc3224993864613f432b44eb89d6144420784849323009c0148302931f09b413480f300ed2636203845093170c04326476b8ed618924c4c3b10a15261e0b68552930b00ec4c1c113096d251622e89448ab3156c2ac489381da00aa43cc37910f2224a4c0c52d106925fe07684ba8d3b1de434e487990f21dba4bec36b07d125ee07988c691f7189447d848492f3091c12c4977812624da301c2270c051a1e02d86870f0d25d62d083790c822344238471b8eee1c6a3a5c7770e951abe3bb86ae8e131ddc384497381be14324b8c7830dc609da374c6ff0dd125be2d08640914f177432a47678f2618043b2c7670ec91c7e38f88a704b525b6189865492d7164c49948e791ce194a4b4c083050e252c18b876904ed1a8635080328e871d143a149678b2a19023bfc2cf0c891a06340877f121d2596340877f0c811e2e2fd875f8f161e343af496391de19124b0c64112bf23bc329495d915e1cfa4adc24504b125663c8865292af17cc2c34955887a142a4a9c31711d2254613a87910dc71ddc371494f8f2a1d3423847698e521d14373468b8d161da431248fb8e4a1e043b5471991f61c624a6c2c30c891a1e343871f126d1c8e0418129090e1c8c345873d0a19252e041848692931c5c041868b0e46121a49ec93d04b5251e11385fc928b0de4238494388b611c24a0c43d127f139c285493d91ca1b4a49dc5df0ca524d62968593126924e6161864e926f116c23949358bbe24c432948df8252237a499c52d0a8122b61f484bc8dfb0c4c45646898d121bf2498c78b0d1624be3a38540925b177c495c4ed0ca5191e22d84d308e623443234845908a2472494c083049a09da422c8450e95249e21e8602924b020c491c30d04ed24862698640923f1644327491d8b32190a48dc52d10e3164c29f43b389120ecc04b46798ef619e233dc67b06ea21c2431c863006524661228276922f016412d48b780b622da348c6910045245627285269227116c33bc05b08e519d633b867492231664320490f85ae1912423c05b04b51d7629f88470e9517a601985e90d4a1cec3ae41b1836206d425684ab016e02ec1ea83d110b5196618986588e1b1de4386466786d610041cc45c98cce172246ac44d11a90bee17e82fa921b101c202855092132424485c5cd0c9124264588648920f19242e685cf120d172632485cb0b92241e015890585fa1932481c28f0022026a480c215035523fe30e88fd8416184a47dc6810e7e143247cc18f03511c2e3b3870a91ef16442a848f5863a233a479c3170ca923c632088ef91461df2476c5910bfd23ae27688e9862e195a473c89d09091c9e3bb872691cb1e34391441386020bfc47244118822104a472c5c90055238e171826891c30b3c15648df887a144246ec7190f021cfa46dc0cd058123662e2802a85f30be432646c98eee1b2246bc8a30e8d23562e2861c918f172446348d3908a1b5a468c8450e35233e2768656919b228c39e48cb842600ea437c86f0f15232636a86f88827104c32946d58f021b523a4c7810e91231e2e5802a8d631d1435848c5871611ea36fc6df0f1a1bda35ac7790d69106632b84190ca9230e01980bf0d3e1ade3bd86b6918322f436948bf890a105c32948bd8d161e2c32b48bb85de0aea45cc391005522de22d8474916b0b2432248b3870a11ea458c5cf005522be3c0877e915b13a432b48ab84ba1b7634486dc85f70bec015474d8d0e1c7a38ec4750e9a1d9c38e48a98e3e229e3a286da914b1e0438c48a38f1a1e2a450c4c30c89227e15586eb8d161baa44ec7270eee1e4244dc6bb0d9f1d6c3674899848e0b3c12c489786f2150a44ac2f705ea00aa449c45d0c491a0e122878b0f221a2c34186d30dee1b8c12d8339012609da448c5550aa610242e3802a911f15542a98409072522360e3858e8afb14b42c9857c911714b42cc857a8ea71e343a94889842e00ea443c403097522162018648910701442394881857621fe08d84b690fb033425b487b864e0aea43cc53f0d0b1a143a64877810609da43ac86f0e4521ce34086d504b521c633c800490df1a2c38b486d8aae15442b1817c90b300140b1885890d70bcc42b48698b12163c0f78867880600aa432c21302a5218e34f8861804619ec349485f8cee015c33ac675000921761f2858c90b7001442cc0230cea1de434848578b8216fc015485585c60aea429c31d0ca921462d0884f85ae190a426c3a710970f841b748498d3e00ca423c641108b1a0c3c1484386d6161a420c0eb0055) (ReplayFast.packedGroup 6 0x241c3f98313058a0a2c3838656926b058446087f30b92205449a8a48932b0a944bfc64d0c9207bc4ca897f0b72173401580ed01e612ec2408a4f884625f2526ca4d055925fe326864903de26544bf80f30056221425d804b140925fe0f7847d09021254204839500560dac4bf47cd86f21f32526c6f10f2d292e26a84d110c10b2e12382ca949328ac4094a4794821cbc235c46b0cf92916028847c94870b0c3264a418a6611a43974a3f898210de21b850a946715542a881ed02f9243648684508e1b089c19b42cb85961ab60ae825881731c34348403f8ab628d421e8836800b287c05c8537000a00fc40b882110561f7425f8247081f27fc049c45b0f221e5438d872714661a8a01fc537143e28fc20787d90f9e1f4c3e8845b097e27fc3c8878f0f2a1c6c393872d0e8611cc2388485090e12ac256850b0a1a00fc1af83d1016e0ec4049837d00be1ab4381440f903a103c4124a3f8b721922207ca1f081e1ca43ca89fe881f118c29b8485048e204425f840f13fd28f644e8652881f1e443ca871b0d461d0c20740058172001441c4a3b8d121e5a002c7d7000a209251cc55b0aa528de113828b066d28d62b0880691f70a7c31d4005943e001440e47078f221e3c3cb86d70dda1a2406ac25b055a27b419c80d5008203e405f80610d521ae2262c31d04ed001600287c0874b1e3c329400588c6091c236800506260a2c16288cf0f221e3c3cb86d70e4e1a8c376868912f2096c2428487055a27b40ab803f06ca02dc51c4005898a0e943fd80050b9220da002c46308da24ec2ef87910f1e1e4c3ca86d70e4e1cb43b28743090a121c1ce88fb000a201c24a838f0e0d001629a853308c6001247dc5350a66118c2b08807000b10f41d085fb000a15cc05d84b08e0f18ec1e4829f00350e9623182470e5e1e3c1d284c5946e1fea1d2c93b106e17243fd4005800a19d438386a7074a255426284c114760574348410788c6207205cc82d054a041c05c473386420c7c4314107943e041c40e4417849a2882083c8250fae1f04083883902c2233c3c886d70c9a0b0c1408978855328ac3d6410782c2091c231846d146a1a2c352872f11f61cf436987290e661e3c3b78487020e0c7c32984170d2e1a7435586bf147612b428680b7055128ee12384c509821a44165825f12f200fc1478060946b28d441c4a3980c219d43534a37945620d2154c2a902560a3c4bc4a359182260451587fa81731fa450f80b894671d0c242840f881e142a05cc0b910591c061be80050e05103e1b2840f08e20ec41fa87008173204440e88250fae02e43e04a31848e1cba517c67d0d7128b62988a269457192432682fd10ad1c1620a870186fa1c0438283a4945327fc510c72f0f1d1c46442836f0812192205cc45d097e02e4392873f090a121c285850d01f60a04207816108ba1c442978531144a1c5c39086ff0dba12b42558979016e02ec1f68a20944b14c42978471126e0de402b8a248e23058422e82470d461a9431287310e9a1b7425684ab126e1dbc4bc80b707da016c165840d825619fc35f40b9897e117412388a50daa1cb43978471126e1dbc25684ab0a5e14c4296837906f6017402d80570172289c24288e50e7a142c286840d02560f5c38886be944f1054512c3a5000a1c1a511c4d106f611c2510c2cb10b5230618988c10edf0b143b74a1f89da13d440c4a1d883a109c1e54a1b838e236250cc43b086a218a17bc07305ee09aa50bc08309152856087813c9427084410a81529423275c2c34a0f8072108c2c7875b03912836213842306dd282e08c808c9413107422b4a07884e0eb2502c115019d280e4c085990a7d2806296853e93e727cc41d8599106127fe18e865693fb00d42f949fb885617cc4fcc0350a0527de08c808e93eb0a14143879893e716542d0882e93df020c3d24909847a07a40ee85888f1b0dac1c287788eeb001c3ba478191a6190a3bdc027019d1de62c3875b0bb51d160a787448eef058444c477580d61dce136826b03d605fa3b8c3e507be0e5423d476f848e0a2c0b082588edb0c3414283368ed70f941b7475b8b0e078c2c7474583be05f20b2c24502c91cee33489088deb08144f740238dea008a002c6f500091b0637a86c08d5b1bd435640338e7600ca34bc75b0d2d19fe3ad867e8e231d6c388467d8eea19f2361c7750d851aa63ba86a88e6b1dec39a470f8ef61c3a366c77b0d991b2e3bc86ca8d471ddc351472f8f021daa396c7810e5d1bb63c086ec8dff1e3439646f18dfe1bc2359c6ff0d651cce3a287328e531d1439446258ee61892352c7710c491a8e3b686248d371dbc31240338d4a00ca34bc6a30065008e34d80228d2b1a54011467f8d2e008a002c67f000919f633e80048d070a0c34149b5854226d24d7c2a1135d26c60ef89b0936f198c4db49f1852e238a4bec40112f90596310824f02ca15024f7c1dd047d27b6094828d067127ae1f184b493d300740d589e7835a05340ca49e58ebe19524f1c615083e18724f0c28310ed277e451893a939f160c25d475584b21b5e3bb86d68d3f13d440546938f021d522cfc0e906a916764e885e500661a7c3bd8693139e167c2ce802293bb06e410c49db822a0aea4ecc5ed0bd600ea4ebc5b50b6e00aa4eac1bf05711a7634e803293a7078c0e549d189b20b7c32249cf8c86)) (q (ReplayFast.packedGroup 6 0x1a243658ab312730c4c49ac2c5146d1b2e3768247103e1ffc18982c505160ce419b825b12f20ab415582cb024e0874020815700c21a9c3658675148206da48fc91f0626287c32b491f9566001237ec81f0dfa1ffa3f8c3130cad138e002866309c61e5c34489ed0ff50486090886289c70a3c32f8663156a091c32b8655083213a427987f5103e0b144f68aa30bc61bec34b86d70d760b3412d8053017d035641c8aaf094a11b412380050cc6197c49a86550f221e4c3ca80d50dae1b8c3b287430ffe138c3cf849908fa0144140827504ba096c0cc82c3123e17f2271c4a508da091c152828f059a0b2c49c84950fe213b421e895509c617ea49cc28f012211f423d8a9d00a22a9412e825b0976058416184230ff229243274935800a198c252846d048e2adc467879101aa1b5c3cf8499050211f4028806f04b624d449c4ab9940a12ea55bc0050cc61fec252846d01aa2a8c32b80b509ca12da557caaf00092ad61898ab38cc61fea1c7c495071d2abe1898aae95632a9425b4aaf8ff6198c41c4aa9955212d2556c5b10aa12aae3a2858c93db0c4c2cbc2c513d9035614580d489c70ff427144398872165c2fd44b18586247a1f8c4ad07e212c2554c11509752a9e2868a670d7f04ac34b86be954b03ac02580749547091c16289ed055a2a8637686f8953f03140064a9d88f611f425b84b500a203ac02580cf06d6100412d803705860fa454dc8570c9d2a662dc864e922f0ff443046cd8d9a06da166c247059a245a52ec24714b92a5e0d78588952b0b4432181d305551316080899887ef09342624005800a1f5a190c657063e0c8432286410a16299c16883f710c52a4e1ff8450952304a419c49c589a62712545c31d151d00164128a8b000a0c7440e8a8f898613a43bf8a8d91de195a05cc0b907ad04060808045017d2a2e545882481cb091c167877f0c860ff444f873701b60394156825b0dae1bba39bc4df0cfe1cda545c005063a2a1c3e04a89805a06da541c25f00820182529ca83048e0b3c5294a83848e0b3c3bf864309ae227c54186570f221e3c3ca86af0dae1bb43a1897904b60ab415588610d2219fc0ab80410af21c5436586ab005a00bc08080f900c206dc2ca8511013200442204a8785022a1612382cf150a294e4e887830efa1b5c3758a52950b129412382cf09da195c3c8878f0dae1b8c45786ed04ee1dfc156810109ae15e202cc9d111a60162461c4f109e6091c1678a830f061df436b86eb1146096c15682ab0caa014c4614a8389e213cc12382cf0efe190c26b889f10c21a644248757150619543c8878f0dae1bb42bc82ac9507091c16785e703fa178c15585af0dde1b5c3bb489f848e227a21bc4d7086d280e2b78a02881b135c2068510950315d40db438f871e11ea53fc979059629f60ab885a88cf119c022848694f70e2423d4579848e0b2c12d867f00821aec05f4021848e1e0c3be86d70d461bac15682ab029615e40db802102ba02fc02b825e94af091c1678a7908321e443c786d7115e1bb452b82cb0efe0ab426d8a750d6a1a4253cc247059e1a5c34e86bb14f21dfc32184db09ba1a4444fc2cb03a6227c3694a79848e1e0c3be86d70dd629d41564a7780ba097a53ac24714ae096c02b80be94e7118402b8472917f13ec45f4a6789e2299a002c0050fad29c629687d894df14c429786788e0f13b452d4005904a001441c445f949619dc111c45f08c219e2002c7070446001252ec2c514b929b638f8936925f1a2c4974a6986f211d2533c4110a15290e52f81b68447088c14087c08d7b1644482854110ae2602111c7c10d7a088c521864914ce19242c8864d058625e436c8685145626042a04a438f821af4111824714d213943288a430dde19341618a6b855a02d425b4a698f82088c521879114c129961bc8546926b231c42b8a64844705845348223126a298244dc0bf113606da530c65706261fea111c16114d2088c19084f314c129a63248a67920a241c2e488571062177c4174223894a1e5c344878f0dda1e4411187fa94cb1ff42ef87fe94871b5c52146bd926a1f0432987910dae0b2c35e8a430642194c5308161120e20b2530c15702c21e5c3448a590f221b5c1658a57048e1e543a1878f0dda1fe432485b90b8619343fe87ff0586297c12d82ad00ae03e433e869509a210ec28746bd8f82194c3c886d714ae1af45328a430ca60584324864d05fa2982532c31f094a194c3c8878f0dda1e5c34482230dae295c5328a43948625e2532c7930eca05843fc86490b22170c3ff8a190bf51af625287c10ca61e443c786ed0f2e1a2411186d714ae091c32682c304b60ab402b805b017e1aec35a86bd02561e543a1867f09a21432531c40d0a1929863c987650b22231c48388310bfa17ec10f8a1884471b5c52b824706260b1419b897904b60ab4155821d0446055c02b80bf0d9f1ae435d86cf036e19f452fc45f0a661a8a52ec05b13da232412d41bd837a162252dc45b090d296616281230671295e12382cd14ab017412d4a5384b6035c15646b78d6e1b340db82af008202fa528c011076929262dc897c932b05842a34707800a1c1c41c40d58f2e1a243c786ed0f221b5c1238313058a0352271c0230e72138a383c9950f721c1c49ac4e50655230e0fe88c28657193419586488e0f091c2528935101e) (q (ReplayFast.packedGroup 6 0x1bc23e40e5846e186205bc0210f8101660a181d1036d00ce2f083a111cd00c652e87848043016435b80b700660c741408020805f036c39b402181ca0b3c123802f004203940fc86d3006107e63bf84c90d7900c6072877f09ba136c26484fd0d9500be017803109ee295a072c2cf048e141c0fc80e500431e0c3be86d70dd6228c44c82cb05560ab418f865502ae0082072c4cd01c907e627b841911de0392019c0b7063a07e424f84910f5e2054147803283f307e41408033859e091c10f87830efa1b5c37588a31132096c16582ab055a195420c815700ae04140fe86a1006619f43688a42843f0b3c123877f0c86136c26e889f0d3221843ab821f0b5e1ddc36986eb11460aac1568655083204140fe8848843f091c10f86d714be096c02b8a7e843f1bbc3c882a883f30a0440a82cf048e141c0fc87830dae138a0fcc4f501c90676359872a816f0b3c12384cf063a195c3c8878f0f2622bc37687650efe190c51b82ab055a169c2ca82810dae091c167825b1132055c06d86c90a0e19fc34c88610d561b4438a81b7005a00c42f1821f03f215e426480b70c020674008843e899f0b3c1238507063a195c3c8878f115e1bb43bf8643152a0aac156828101b60ff434c87570d2a1b5c16782470eee226412d85af02ae01042ba867d148e297c39b44cd89f213dc16782470efe28dc25384cd099e0ab443086f110921e5c18f46cb859e091c52b8579149a0c7a35ec2cf048e1bac45182ad063e10640828a788ae316842fd42a9855615c432a40d78efa1bfc25540bb8de21e2205bc0bb016e018202cc0590f810206146884680b3091c35b8a410102035c41f880106260b14145805881af13941528661106e0aa424d80d70c9219344c881ef060603b407884b90a4e15f620d84528553198427282a50551138e522825a81af091c27e84fb09ea1fd418982c505161c3437d86f90dee1b5c37688a312f2096c16582ad063e19540ab80d709c50aa629286490c9a03c4153c1ef0605020641c88370e7629dc24d8491093e19bc12384fd09f613d4040828f0f521e8c0b08a2b08b619243d686bd0a5a29d2040c5070552177c04086d90da61b6c342876511461d34358896b063e1ea440788051092016c48984390e6a240c07084e081030a9c3c8874b12d61ea4407808110090a9e2ef831f0caa1b2c0b0896b12f21d1c15387530af91b2e3d4880f100a212436580810ec610e2154ca4914fa1b6c3a682a91456204c404845b00b629a253bc66f09ca29da53eca490c9a0584161897894ef19243268521080e0bea520ca7714810206008845b00b60a3c123871b0d5e1b5c3518475012e097416682cb06ee0d840408a7c9483290441b4a838a4a14ac20e845294831fec1458a4094ef1adc41b8a7710712a0629a867c92d705844b548a9915211d253bc66f0e7620b40b08a2b120a26043c8874b0a82164c41a4905927620d239dc66f120a1cea48dc91b11ae24ea02cc0590e1929d6342869a94bb1d942fd431f863e178c32a48b18b9a22c252cc3791235294e2ef865490bf217c34845a386f6168c4ca4a49945620ba010c10500412906189870d103728ec32b40598df61be437b86d70dda228c1658979055a0164155470d858a1c3226cc76f1035048621e8955086e144426c8120946f0b444f6c5a90c8525de393871b12ee296a4aec95d0c811d9e3b38654923f0a44094833c91a70dac461c40107291b3655284808d6f00143eb44f386262a42278c0b5055d135e1cf88308447052c54040d58dae096a002c0051049016620c865502ae04140fe80219092177c36640058f8203541678247000a1adc18e8a8f00b219b411184d30efe1df437588a3055a195c20c8655020a0082111ca8f0fe6202c1458a8480b32a3c167805909ae13cc27888c309a61dfc3be88a30caa0086123877d0dd60aac0fe82ad0f061b5c019869710921b4435d802108c2088c05f815714ed230e5478a871015135e16782470cae1e443c786d7115e1bb43bf89d10c860ab41558a9509ae134c4e28591035e1a5440a86a90b2a1684409880f10ba16341ef883b02aa2a0a41dc5530aae15841c94059951e016441d865680b30a3c1238059059e1e443c786d7115e1bb4461889905961dfc32182ad055620540ab84d70b2a1a642bc86d11511230e14788469183234c12d46bf8d7e143241dc247051e016427488c29063119424246b789da035435b89ff0f1e22bc3bf86fd89862072367c77f12ba142a35bc0d513fe1e3c45784a508da0c741408a5283630a3452e40d58f82001406a81b11071087622d84848363091c331865f043a06c43fd8313058a0a2c11383370df61be437b86d70dda228c12d897905960ab432b86550832035c0ab810509d2178c271c5df0d6e21220d8c247102a207c3ff86fd09d2117425f8313058a1e3c46086ed0e5a20c415581b1095606bc41d83cf0b72163210ec4a509c61e443c787970dda1a2410e89390ff5087636b8247102a1ffc18982c50516296419b825b12f20ab415582cb043a01040ab86cf14e9138e252824709c6298427987fb06260b1414582270caa0cdc2f185df0df61be436b86ed0596096c4bc82ad0556010406b81571135138e3ff8313119d035606a84e310711b2e14782cd05962182271c46d000a198c32f84e3123e1e443c787970dae) (ReplayFast.packedGroup 6 0x31c066802b10ca00325b5c4ff00752da63e48b6796562d9647787f096c7113c24d852096c3159424d83c4924709fc491487588b621d432047b58fce05843da4b5f8fc2016c3ce49c5938a2034264881896bb106c1ff845496b7199c25a409580b60a3404a487390e621da593c3c9079610141cc4a2d803206aa512c2150075211e42387c0927b116c5124021832e00823bbc5930eed0016129800492670a1c59345f1848a24f22cdc59b126517be2f780390be102de12980b6901309fc404493d850624f2356c28b0d59289e1b18a26941f0d9c51642238856283a0e9c1d304452bbe0a78aee96632cc44a1498f800e05cc4c74b5989d214324adc27f12b52ad63318648919b233455a4b578e8a0ae2245c4ed091622744674b55859e1e025a9c05b0506096a5a8c2c914fd2d3e1678642969b0c5c57d4b4b8cda23ea4bac45b12e911861648b2b08c229fa5a4c14f02fd2d1e177864e937f004c02b89be899b0b442664b4586e214fa4f0c24513c12596276845b09a625942424b438b3214b448e85410586055413449e58bbe27944a34b418c5a11ea59fc4e911d12cf62d9864895971c9c565478d87121e3259dc007019d25964b2872496730b6c59bc4dd0c890dde26d837708e1117e110845e966b0f3c2c88586966714e41be426180b6098245fc8e5114622fa598c3710aa12cbe3c8878f0e3622bc23888f78c820dc447b4b2d91a22b32595c2c90c852ca603b826e964f0c5c43b4b2587ca12d2591c1d7066d2c8606682be963f16642a040a5814a01f23aec5a10eb92c7626486409637033425d4771887a0de42fd87710a7d2c663a18954962f118c5108ad8962b02cc0588049011d2c4e038847c96230f2c4b883cc961f0eb41b6858695430bbc15c48c39086230a3b6c30d049a1db455082aa961b071c2c64b0584da09a40798b04961709a4584c2eb05da00aa583c26d04d2154c2aa80f308122c160f7802a90cb15fc0f6886511b12c0e15f84b30b1911ae14c829b003511a6234846a9317193432482f3118d10de4c58856886312042a7826e83ef1d2c36b87350a85037e21b850b0a1a10c406f886281fb195420c80fd03ee2122580c0230eb216ba57fc53b0e692bf6035807301a129de53b84b691bb017457c88dd126d2bee122827f04e9134621d84d115692be609384d50a192b9e079807495c309dc418c0830f55117e112886281370d7c418401780b604a45738ae10136117c347801695ef10241ca4af589ea194a579c40107cd2bc60f3823e95df077c0e44aed81de0d5a575c45b12d12ba627e831b0cb52ad6276850a8af30dec1ba857890b719a4515415f85fe19320acc15f02b2216a125c45b08ea0584573837504ba0984310824b156a150433e81db0d292b9e0ad824904b91c7602d871c95cb126c55e4ae38ace18ea454c4f512751c761bc871d11512b86169816304c12b7e2318ade915305844548621112d2b7e27a8486812b04a404a4add8bba162256dc31b10c52b6627a865695af118c273848695ab134c4a14ad389360f22528c4b501ff10ac2c340fd81fa03fc32b491580b62b32230c8af0df1051e0a3814104b1094612884610e5d1c2e0418a5a8dcb004437286e70e161ac43948a510132296c217811d12292b46177826e959f13243224acd88ba13242394acb8f2223aa356c2d30d590756169825903aa0cda564c1d110b52b1e269877e8d031a0437c4ac5842e0cb20ccc2d7062e091413f87910f2e1b5c371868904b209d40cc8ac2951b132427a8a8d121d2b0e16b8336862b091413f8315010e09da52ac2d514a913ee27d83a109092b06273894a8767016c22d871f04b61b4c36d88e50d620eca4a4c45d122613d44a44abf8e4a1c9c457872d0f2219141618aba957b19b42b2863a932b16ac4ca83f90c8127b616e89ec957713a432b84ad061602d415d42cb893e0b2a1a0c26d068209ba379c087090d0b8633f86f305c12ade105823c81bb2ad419c80e101ba24da55ac0e701c624da557c221139a17f2019c4fb006515f609c85250a4e12742be4aa38cd2193254ec1c50b112a4618b82748a7322bc32088a50e5e14e42384a8f80fe04740544a898a5e14c433a48a982c20de444b825d0c3e22a2543c52f0a62216a04bc19d012d2a1629386330a451e063c0825a94ff089c3b6493d88b6016c49e894a8e3304a438c891294fb0dec1ba885a90eb1a2c3be4677929621d433b4a79823a143253bc423097529d6087813e9267058c4994a698b7a16ec0154a5d810a19f252bc07104d5293601380250bb129262b283cc85ff0bfc180802a948f25fc521c64d0c920bc41798409005529063c186428e3f116c02d871f08e928de22783ca92e30da41d6496b889e14aa481c5dd0c2921ce43986e091cf0aec16081e10611227e15d81e10581216615d82bf041e274a423c2d7051605843a94809862e09144b8884e8eef14b42ef853f128e1dc63a48760824b0b6c092833e8ea71d2c36b85410e6b188412c470d88fa2a943b884ba8de3043c09d46d981e611f2365ca750a7d1af62de85bb04d209b4359c0f30055170e29882490d4515e60ad8858899f0b74266c5ad0c85119629882490e5d09e614a88e283ff09dc0ff8278873f11941cf8488863f014c125825a859704e405942a98b86192210fc44d0a5507f61e8886283f3)))) (q (q (ReplayFast.packedGroup 6 0x2d6e5e3898597f611f2417c03912fa12d21a2c3450cce261441748d7897621c6066800c905f0c2c4178b5b09ca0dc4601482f80ea0d14417866717fa2f9418583710aca159c1cd803b005212d4215817f09ca189c30c8bed047520be1a286670616085c1928209097612d4159864f17ca0dc44178565180920be27288710ada235c32b82410f22055441748718c4e18621a2c3450cce2ff4197434590e20d141944343868614aa438c667097612d4272830b06e221c46014bfb80962fea438c0350aca1dea419c833107a21c441f49f393e6190a3bdc397073600243bd4be5877a10141cd455d880a1862067c02700520c1203ac075170600ec0678be5180215725f2c54d1815157606780750aba2e0c01d8bc70566193c4be84b509ca031c1928209041e085c185837117fe235e5f18be50ace3034419883d107e195c2c988d6981b27cc32b87910f1e1d2c457853f0c86301e3fc82d70fa92ffe005862711960f042b6838b005605bc0f848cb8aca18642028394819f01d45c1803b041e232c067854d02a5157e4f98bff1065033e60080350aba002c0038bc7019e2fec0138bf90729157603a800b0abe301c2a68c0b0076032c08d84b912fa0f7c0e383930b1215742f94c0b842630260e08152980f157c005830b06e2199c1cb8b0d096a15944c28c0589ca300e5f1882d0cae1e443a5853f13e62ffe41e8593107d261632782b30975157e03a855f0a9a2ffc4be8c010076046c4c28c01842e083c2c44bff896a046c01d88cb041e054a2afc00b0732199c013855f17fb046c08984b88abf001c2af4bfb81d6033a5fcc3bf08f9238612388e097ef02bc05880ef00f52fd63448bf3904a1fa43fd87d70b2e1eaa414c7ed0ffe1f6c41481b10f5d2fc622d881480eb01d45f7c039006e0cba5f3c6b70fd12f6e22d87e097a714fc3208bd3101d157e06784ba868b193c1a2864880eb00e403a8a77056e2f9c2a6855f17b52f9e03a800b06160dc42b28395005210042028b0d096a13945f38beb82aa2fac417cbe30e9620ba5f3c4b508561394586856714ee0acc327830b17ce2fb64f88be497d71e4432b4be98e962f7c4164be78ace00e4185823b0c3218d41348be58cae1e443a58be1905a20e45efcbe30f87150c50187d902c21f0a5d4c8a314eb0edc32b482f8a8620b203ac03914ee0adc03a854d0afb158c5ed407594ee0acc327837100ea13942118b0d0a8f0ea441c43c185322ea21d4cbe313e620dc5ef890484830a641344075875229dc159864f018e0adc01c80370016001c1b884b5079e0f641f1839500560efc1e0856b08fa09040aa816f00ea189c19688390afa0edc41b8be313e624143c8878f0e961a4c2a3882f0bbe15ea4dbc4ed10550ede2768824868f13b44144241807200dc0f88241068e0d244f88b1500e90ea6005800706160edc2b0856307260ea400f8027080213fc5868be1136e2d1c3248a7500f618cc31a80b3106e28ee3fd88250f8220d43d5892d1476247a5f0c4e510720c2c41b86570f2a1d0c4128811146a134c4aa4bd98f221c9c418c831090d0ede00583710732199c1cb8029080a0edc2b58be117b11dde41b882d0ff61f043bb883497c726044164be189ca2c3418584bb056e2f840aa8185168e20e44f986570f221d2c2a3882c97c300e45ed4bdf8f222f763a5853f10592f6e0c9815297b32c342f7842c8753002c1c983a908022c342f748d791ae14fa5ebc4d310492f56276882297a7134c41143a980160e4c2008405075210b25e8c0c701e60afa5e7c02b07be28425e6c5890b6a275c5c0cb091701044608b811105812f2e109832c809b0444026808e979320e4264881c860f009c0148306843f19c410f4bc794ee25f425d4bc594ee12ec4be8480918728444eb88c2978700ac44a8ac297830b3c5a780bb81760ab25dfc6910d6a02f25dec2d706712eee229852a9773082430c48898856046c4444bb78c36184c0f4823a8d871b0c34a4bb5844e26725d9c0f1027508fe0d581a903ca08fa5d8c02b072211ea5d7c1e504792eb6249847c975705ec5828556971314045c44ac380da09aa48bc4c9095d075e25b84b5018e0f7c01540fd85ae1bec3c1879115860ce4427890f03ae03f4070891691930cdc464825893ab0bc44ea46f18a561bc4290491f844e247a5d4c16b04d1104e32684130c910f1e00d83c68387070c01d460d8c1a14925d3c2bf0226034255dc4c315750b9e17382e500552e963278ba385e60bc40154ba18c9a192417988b0964700dc4fe46658cca262a548c1db1645093e142824f03122a425cfc1bb05712e76215803a85c3076c1704b1f8a5a2c7a5cdc1eb03052e66146831e8d5b19e443082490d592e5e18b87fe972b134c4884b9387b612d2045c42509690126024808a93b7046c4ed4b91862e196a5c7c58d0b0e08440e44437886e19225c6c66314552e2e0f6802a95c70a743368ae297130f7c01580c1096d2e1e0b68a128c1314943048522970b16543ec4b838236260a5c0c0c7057d28b60df85888ad315a45164aaf85922b3a0b2c6910d2a1a743618165155d257630d8615085e16444ae850a9527106c5494b7f863a093413d4b7d88a614825bdc6b70f912de63208b7791de23a25bac519026e275c30c4b7392da23bc5954b718e5e1e3c32e4b6f83d60ae25b6c3e507be) (q (ReplayFast.packedGroup 6 0x32266138c7c990f293c46b4c8385e2193a63fc1bb02a5257e613895e947720dc6348a3a98cf0b5c3fd4beb906a1fec41b8b5b85ae271a50ac1c70581232e3168b5b08fa01ac006837113fa2d6c5a38c8317d62c4c03a847d18fe2ffc27288d3161a151c0398a15072a00a45548503007210ac2b386270c5e232c4d1823a97d72d6c248847d00d601cc03a849313fa320c5f588d3072a2ffc554840509fe003401d81c105720b8c6334c838a9a0e443178b0a98ff01ac0398beb87162c240158beb05712d6e4fe807516b62c6c5a3837118fe0e641cb80270aca00345868c83058632165f1855f105a14fc342878513e620e2641c2b9029e318a501c839108b21145014c818196140425c4c7f93fa01d45ad8b1b168e15342ad883b13e2009c63182c3182e309c41a8c5518fb1954634c3170ff531563c788af107230264e388369653302401d427985c609e45944c358b0e310c2f94b5b8802199c584854d05720aec44480cd108206ec5ad49fd98ee315461a8c6913f927e601c89f898d315946344c7b8f0620b463cc91d106927f662a8c3513fa31a64698c68875320e41db83a898d318b462049fd8ad631a44fe8be698eb18bc63a81eb04d527f61df8c5508fa31cc62a838b077e11f4039802b00d631a461a89fd001a27ec0de4c6998aa124423e8c3518d2159463c4c6998aa124423e8c3518d231e6469877498d315ac4178c550716124423e807500e600ac6348297112a19bc1a981e504d131a662a849108fa01cc58983bd18cf189c3784c5598aa30d41cb856b0aca20ba62acc35072e15ac2b2839906e2199c634829718ce0b0c637855f1072309c321877d11463152634c029019e31a40bf814f0b1a1dda61acc3518ef189c3244c758c5e09b2639c775178e25f4636c03717f530d62ad8563186a20ba635c0b70fad30d663583910a9a30d414b889504d130d6635855b186a31bc636498588a600dc20e898498e31d9441b88350b2a1f044a387fa98db2aa46364c6f988629444ab4c358a9a156c2b08c6b072230d44be803718db2f1c5fd862d08f930d61f184530c5a189c317847d162609a40398c35060a1bc425b81e113f61622635c54d1076158460885630ab61534635882f0ac230442a682970eea09b2635c5630ab6033c4178c698eea09ba3b7c82d0f821fec3b787d698cf1dd41354c6590222f5e5eb883898c709bc134829b00ed2d965b288b498c322d4477896c98bf020c1fb449389262c4a62ec83d104e2b544094c5b9896195a62cc7ed016e1f6a5c2cb850fb5315e4518c3e98ab214c3f44c53818a12da628c06f175929461f18a50989f08a40f84c4d94ee00ea07fc3e301fd312e3fd83130fd130d661a8bfa977327ec25a42af87c613fc25a41c3855e070c00642af8b1228945dc41fb92961eb20dbc2af055a07ec0db4c4993d61f5c623c2d70fbd167e076859e95db03cc5764c458076310e2c382110b1931063ba847c987f27fc3f44c37902e1f7445b87b0986b00d42f98c3493fb12d41f1847d117a27f461b40c98192003261ec5a1169d30ee0ba82689863116c3654c29986230a25b5c50116d530e60e18588986b03040648c3500551dd625a8775097530de25b8841009630d60de800c986701a40064c2d904e30b44674c31978e11f43bac11517f5042e18e87ee816702cc3ba810b015d1fae1df83bd0a411ed63f387eb0f6a14b42a14c2f8972148c0848984985b1fac18987fc98570c743f44c29896a22f401b897c984f20dc2ef8834984b0a5c1354c2389fe10b25cec55b0aca0e52421c20f041207c215bc36b0b1a300442182b7097a046c5ce4c21837e163260fc7dd13c21ec260dc871057d306660081bf0b1216341f185f2982f2c340064beb83760032483c663120d2ee60a9800c93d70b3c16487ca9307013c0064343912a09aa072c217177101d603a80e513d60d0c600898307122e0c60b8c1c930703941a18c0113d601d44c1811b182a2fac606c38300192fae4c1811b13d603946008c1118352226584826e868730345c189eb13060d0c60a80e500ea2fac469888918311f163e287ff03321f6a60ec87d001930364f580e500ea199c5fe8b1b096a303460dcb9d1833162c15b84ba981b085c421800c93d7039460080751306046c111803a93070394600898313d600ea5fccb2500192fae1c0800c917b12d425b88d317f62fe21a1cc0101c90ca6337834281cb0ca4072864f05662f1a072c07501ca0ca445e838910e22f1a45ec07501ca15341948c0d17d60c2c1b8803b182613fc27288bd10721c5c4128ad51021303601c820f041225f458d84bb001a0acc06383871819305e0068c158076108c58d4c1390fa2d6c25a434180ca11f2194c32917d603942a6832f007225f42ad856309762fec1a0882e9783091c5e04c1188020dac1c94c0f848a1f5a606c1f1005530163f780b70fb92fae01b897d17f920be3eb8345816e1fa2072c075068a2e0c4178bc7019a0acc063864f16b612d45f5832516d613941b88503001a10ac20e83850056189c072854697d70d144178075178e03345ad84b509ca0acc06382b717060c2c1b8832d041200341c2802b17d607c25adc36b001920be1a28b83065e20bc5ad8b83065e00e42814c0386e2151a3dac7b50f9126164c284b897ff234c25a4b5b89222d6a5f6c06b0019) (ReplayFast.packedGroup 6 0x22d63f488b50ff532c62db81d6995f03c42934b0d87be2c32656cb8107be16325c0cb8100551c561758235037e05d40f844418e2a1102655cb0d134e0f7c1734adb8f0603f418c8ada8a1f1b5c07e444190921104091850e995303bc23e4ca798ba00aa652c2e71935328e5848c9a80cb01940064c9b85760ae40638c9a993316d403a8c9899430ff429f4c9d805604dc1e14c9b837e00aa64cc5b507be102a59bc2df166d123e247847a9693077c5a44adb96722b6a64bc749115e2d0a643c10901d204ea502c161163d222e3498a0511152eae0148baa990b01ac2404c7b953207ac2dc817305fe0f7c5c74c538a0212da5dac2c917691af60158c530019152e2a586bc98ef164456e46cd8d9a12da62ec07309012b763778791055619540d78adc98ab0b3c12382aa8a93152403a4c4f89ca075a614cc290f1d31166138654985322bc321883885cb0b9460ac1e30571302620184b498071e3c4578bdd10712f8642787d697bb1f5c42787fa97a7190441c4bc3982a21f25cfc32500752e5658681c702a60f8c2c482150be52e4e4788654957312dc25a80c707b600aa54ec87d149f12dc063802b17260032502c3cf09692136426800c94070b940a88c7e93bb302441a43c38a4e0f0c2924295852a2f0a4dec0cb096d26962f68a9c92b330044de495587c617ac2c348cb85ba19121f0c3e1007522ae15d82bf041e072a419c1eb06111f0e01d80cb09791ed6457896710691dee5848c628ee7243c3eb46359112077c52743a998d22b8215ec2e70579070e1ab863506a101d60e1836b18ee01d425a424389322c4a0c0c4910c19033e4a387c680eb060406781c306d60bc403a83a9007200d428184e50486300a2fecbe317b9090e1d4836b001600241c183870072114c2b185fd0bde12ec5028025039a090c0c882188bfb12ec3378a050db203a431c852a875313945b5877316d60ea20c0c18103860dac06782f10bfa13943b9c371191a1e443c787950e9622bc3a188390ee6157c5f18bd28ee7209441b8a3510222f5c4aa45fd8302070c1b580cf05e20ea61b883890751153640a85f10f5d151e171829704f106060e1836b155213fc01d82f100ea12ec06380cf09ca0dc40c0854d0ac6151a2a6c36b155213fc01d84bb018e0dc43bb800b070e17bc0c8802b037208641cbc1e7057109ce2fe822d8b2a20d20c0c4e506e219bc2a68181053a08b44d28832830309cc0c04279857208141a941818a9a002c004818105c609e415c81df02fd06062a684e5001606042a683710ada20cc1bf82c3072d15362a6838705ce0e5e465802a84e70e145ce81b90055033e1df81c306d60bc41cb82730aca159c2ad84e50016002403a83710ee61dec1cd80270052033c0bf8c6318b61adc3c8874b0f691dee31681c306d60bc41cb855b18511dce2b2855b0cda1dcc1cd802715711dce620863909761b662cf8a04872f0e5c1dfc65f0c910e5e2ad8565072e0e6c01481c306d62aa413983bf0ace140c01c86270db10efe13985650ab6070c1b582f1072e159c005839b005205fc1b889f110722f8c5f48783105a20443e1874f0e9a31745ca8824872f070c1b584bb018e0e140158aa905e209cc03a8371072e159c2ad84e50a060efc5848627057207742ae43bf905a20e45f48791077e22ac5014397805619b417382370c5e0d4a139c66b0c92070c139836b0a0215942ad83970ef612ea1cbc491188109ce0e1850109fe00ec335836b0976031c1cb80751886156c5f185670aca1394005837113ba14644ac839b005205fc5cf813b17c20a6c3b980511022116c23a871711462394345865704e6296a5f0c30905712e7e3358231027227c430c85dd0ca61e4438d8be9186d25663358371070a00ac11581b90c3217745ce813b092620e45f48958973b0b9c15c49dd86d612ec063850109fe00ec335855b13ba2f94316852a93bb19ac2b3800b09220e14295802b0322183c30289dc8c1b18342914b9798d2195a527cb09057128ee17288ca93fb195c1df893b172d232e0dc8c4e91571f5c63388388db300ec11d855c872f08141cb457d83720ae22aec41d085618621dfc8e90ff90e5e0dc82110aba00aa178caa914a231120e1c9fd06e2070c1cb82c3077e12d425b8c13191610044be82b505e207ac5ce80390afa32121dfcc77072e070c1df86d890672f8c61386530f221e3c3a588af13e620ca36cc4e505861b623a8c5f10f591b6641b890518aa20d21dfc1c311960e5c16183710ab6159c41c8be918f50e5e0e189fd119601d4327839718262e7c6454397949e12ec0638aa916360dc41cb8c87057206ec0e0803b09fe0ea4313802b0ac615841c8823d003e01ec047862d0c5e02bc1a98a3a872f0dc42ad85650ace0e5c316847d00a21f043eb882d17c205843a88245050222aa0e1c9fd192e0efc43e84b5096e075c06581eb07c6070a1dfcc9713fa01d464d83bf05e60bc464c802a877f325c03a89fd1936235c64e807513fa232c20084b30cce234c17383bf0db1327e07988e6993b01d44fe88cb0ac23254608840109660b9c31686d98db2239a64bc9fd00ea269c60e807513fa269c64b88d699372c342598a149933100446b4c9789660aea64ac4bb056a1632649c18f043132460b087c0991f20b42cc8834991b309c3294c8b896a12dc20080c70055))) (q (ReplayFast.packedGroup 6 0x20e40b1896e88c30edc22d8875090a299c49e444b8d4603f221cc0fd0dc6248a219c28d00b60ffe06a80fc87b30de442240a18142037663280dc87871fc4518878e8143209401f866d01421fa441c8811105a31943eb8be7076e091c22d82390a7225743c785dd12550286336803f052e18ec25b84b507b2028444a83df08060ffc1e143d9894601dc135889507be100c22583c387b2184c30e820b0be901de02580eb00ed028613580a117f6044c1aa43bd8c46220c13540dd8fd220e41db8b650ff500fe01f80dd12fe18cc23e84b708f603ac03a885718e50b4654c87b282cb20a440a40dd807e03740b286610c9a192444d88b082cb00fc06e81098ac62f9c31380ed8c9a242c17f40dd807e042406e86610c9a192465781ef02ca264418185d501da03c425c852707c60f0c22941658c9a0bec44284b481bb0424607803f077a065c2b58567106e1fa4408882d0fae2094403831d08b623d416880330f221e4c3cb87fb0e961c6c36b86e30d461d9434482c504fe288c06e81d5062a2bfc0b243bd82122f9a007c71b0e121c9c3a18475001e0ed2168c5f7156a198c515859117c6309c3b841598cc20caa084c03f02120b440ac856b05321fa4408882d104a201c1db831d06f210f422d88cf0f221e5438d87090e4e1d0c23a83b51062003e383851100a2003c547415985a200fc08480710ada0ebc3f48811105a1f04126831d104a0edc53a845b0f221e5438d86c90e4e1a8c3a18a230e0e252c4c0852f0a6202145c686790ff61a3c113828515f200540ac819e85a300fc038883682131984326864918120bfa082c59313c9031633182f880e3197c209403f807e1fa408285490ac6327435b8105007e152464e8825146a01c441c8837018a20d461385950f1503160828071018904160388839007e20dc3f4882d0b42042408287d7169e058e3be88a3076e30fa084c491193a04244698075081226146174105807e3384659803e8167204441c8c6512e900fe408803f0fae01c43f480b3105a158c05b40b390721fa403888370b422d3c3c1874b0e3602dc2b5880706f2299429f816308b625d41bb847509ba015c543403f80e220dc01f883501662b843f48071106e20e401f8835184e1654408882d17c604142b5880711160de43b0878f108a1d7421c85fb01ce0b4421987330ca904163f48071106e20e401f8835184e02cc2ca856d0f822ed43b787fa816720e42ca8811104a24843be88a3125900fe038803f15c2204441680710fd220e401f80b30ad6201c1bc88370b42093422d86cb006614bc29883bd0ff62dcc05d8b671656178c08287830d421c6c33e804108e90ef62b580710cde18b40c082af16f902ce41c8837105a16842b687c1016611843fd403f8fd20c744128c65077a00fc4668a74877b1fa418e8071107225bc5d4877c8213123c1de8a85096e042445e4ce986f21b2a671c66f06a5244e48987b099c315ac5ff8b40996701c42b68cb300ea0e2c2ed81ed0c5e2c12659c0710ada125423d4c9d892211ea63ac895198a0d52570c5610c4e18b425a88ad8a42106c1ff8452818b158c2b0801f0a9218bc3168b251756152c2ab8173171e0f8c1ef88ad005600d40068cc500ce031458a808d009d22b62f98ce08edf126c33782971626327444a802518ea09a40f2835306b62fbc09c813100ee2fec00488ac83030f7c25a403180621902059c49b0cde0a5c5898c9d112a09a40ef81ed03ca16242c6835306b6085c1f18cb280e315942ad8567003e1fa43e080b303020edc35b8071187e0c7412687ab0f220a243718ae0816720e405987e90fae0b3c123855b105a1594403881106f2159c3e086b719c61eac306850f8fae1f043f487fb18961dbc145850e99c70a3c38f40b38ab620b42b2880710220de42b387c10fd2007c059866b063a1b9414d849f096e1494026812f17f602ba45ac94311a222d2372c7e9049a1eac14480830dca2b82059c8391022159440388250ab620b41bc83b715aa315c38b407180e20a6c24c80b28c1b04e424f860c822f04e424f80b1162a045c1aa4bdf86f22f7a0c0c4b709220604671847c99cf0c743f04c3197c61fa441a8839105a2044403859906f20934618487589a621d205dc24d05922cac18680ba9533251c3e54893953212dc0f58892913703b425b41f5866e0ce40fa80f9113532861fc8ca099cb0f8c3bc4869811600ea182c86903c20c1266cc10d022e02c21a1c293068525be41b882d18ca25ba45ec8bd19b1244e40b89130fb9338e0848bfa99b71fec3f482c919b533862c48aef0aad337e4eb8954952f0b2445786ed16560aac2c88a9699bb1dbc3f44cdb849a0ab266cc4b717f6120266bc00d05e30f941784cd58c9a192417782ff0812100c669c775090121ae435864c99a32a945e34ccf837e2c821d2ca3107492e462768b9095bb0c4c162824715b9273e06389cf170133361ec83db0759332e0ba802a999330ec01544e180461ce42704cc78716123a662c0ef01e209aa589c4490a41125e24b8b12998716d45864cc182fe053c6564caf8c0e32bc4634cbf841e0aea5bac2310bda2dd265ec051126d2f163268b3d0c92231c4bd80ed17890f1e28a8139078d32ee173832506ad32662268c988e2b16dc38a4cb985d630ea65bc955007617b461c4cb595ce1202659c1310075) (q (ReplayFast.packedGroup 6 0x2c42233c34302720a7c24f87710ace007c58a414d853a053457143b18cd6159422788fe86431fe404087a8829708bc3b0402f848e1fcc40b82c516ca0c4c5b387f107fa1e3c45786ed005d040600784e5094a0c8430f8621104a20443f483b10fda1fec1628c4b0fe2151c3c8878f0e4e1bb43838485055a0aac1b284670202052c51743b1902220943f4861f09ca094c5eb883917ce1a1c367877f0ede1e0c403871b0e4e2b541d88484900b2bbc2c447ed920e2e345f147e78c36263430a46a585520f0e59e8be28643003c272882510221fa422d8247078628c435186a50e7e1e3c3c1874d00ba1f9c5eb832110711f9e5c685c90fbf20d449688368787204422d87e909ca0f0c3fd4771853e128455e476f894200642b58a1d0a06046408789ae8ec3159c30a44d58f1e25b202ec05d09aa11ca2cec5e70b391b6e12286da8ce3117448b4017851a005a0a6c67102991c7e4e7802a878f14641e3460d8c1a0d0a13cc32504f11c762c18b6c8c6b19b45b14597838e21922a3c4d511b9008612980208873146c5ba440f864a151a1b6c0290c690dae25f893e8657091c5aa4287889e2d820d9c331050d06c61b58af282cb16e42a9415989de048c28640f981f202fa02ac5b112a900fe02081b6801f01540ac805503662e342cb803f02ca0db419588370fd220444128c4b076e201c41681b1087a116c53a837905361e44007879486570cac04888370fd2204441287d718960edc403882d08b6008453a843d06f21e4438d87090e4e170c23a83b509ae26fa1b6c5b90aa210e42a941658366165c02a803f02ca0ac41b687e903630c7453a871d1021059602a81b30b2e00fc0da805503662e342cb81650fd2204441287fb0fae06c43d5432b981e103c18e86de82cb05943f642b18b7231ec2a941b586da16e42a88553071a224a0d9c055065619843318597184e1fa440888250ff620dc62583b7106a214c22d824d0f221e3c3ca87270dda1d0c383848509a22be40438085096e02d415682b1058e06cc0da869510c60e8c33e436d894212d45ae836c8dbf1b7c53a434797e21ebc1a3894a8e3b1e44393845b076e20c237dc7f307661e8a37cc4030ba9108621083ca82cb1ffc189816486570cac02a46df97ea1e5a154c65f055119e630e89e308a1165e02a865f0655103e3f28bdb0fbe1e7427689688143165c36f89e080ab015401f80a1081e0a5c33c866f068618ec24d86eb112a12d460884030aa11bae1358077096d19e633c8838877b25341de4679807e0154408867910491b960b98b068d0f31943d586870efd103e050840f0dca20e2270cc3707f21382372c7e9007e0d0c60788110fae1eac167831d0db7016c14188728cf3116c26984ed0ccf2cbc61f440f981e015429b87e91022319441284ed081d143e3368ae304720eec30e40a1814220e21d4c49f0a1d02863f487fb007e015406e80a1075214fc311831d106e1f041268b510df21bdc54b88a3114d0ea601f866b061e1fa419fc7fb0c4627d419f86e3049a0ea2311c17905322c1a19fc31305921bec3c18791066e2cac32a821b0b22240a187c49f053618ea050c33f01ba015431187e90ff600fc4f58c0f10221f5c1878c4b016e09fc3d580a101fa127c150807f0dae256c12d815500a2154c056813514d1188e3f487fb067e14fe41a8837184e16545b9433f81ba0cfc02a44338b6215442a98c1115550cfe01f80bb181e1fa440887fb0fae27ac186843304fe03f405087ab0dae01fc12d8051067d143e150863a867f19ac24f863b0542007c05581350623174c2a88c1109690c3e189850e850f058c143879a83630b14123845b0252016c14681b1010229b4188830f0da61b6c36a88e50e861be4275833f10920894525451d8b6215442a98c1102f605cc5c74439982206066218aef0b19015602a88388177126c25140a1849a09fc21c4055905a1fa440880a100aa02ec28e880706f200fc1a1818118610d0e337849f11f5060618e88110cde1eac37287c10a7e1f5c0c084b700ee0d0a29fc24d059e0a0c38f451d8cde00fc24d863b052e0a7441740bb905a1fa440880550a3a20dc3fd88070b42116c1bc89751656137426d87830e961c6c532853f08ea1884297853116561df437582c9061a02ec15580411591147602a80a1007e147441b87fb0b422cac3c4868909362d443e082a10c7617ee25a84b70cce013424d8019135e147c1e6451d80aa20dc3fd87ab0b420b2432187830dc60eca287c2c9048e10ca1d9c24d050e24921b6c667078a0db421083ac80ab0284335805504fa20442878b63052e0a7414f8c0f091e1f9c3ea87a9100a020c16783b2891f1f5c3e087ab091e201a287c7e900aa204413e882d0ff60c34126845b0a3a21dc3d5829b0542143a28ec2c90dc21b8c457872f130231dc32144a38cd6113c290405580aa1fa2247c45b051e1c7202ac48f00a9053611c81ab035a05345cd818306b607b44e1448f814200fc335863b093e126c00e81f50f8220444168807063a0de437241f5847206ac0d6814d032a0854109861b0a3a0d6202ac82d094a028401f866b0c76126c24f88110ff61eac40382c9061a0a1c126845b10ee0de437086e3116a229445786ed0e5e1bec26e8475123a336c54a82ab0a6201540fa416384fe0a0c3cf402f952a00bc15640a18142) (ReplayFast.packedGroup 6 0x31ba1afc2ef086e0d7c1d1c62b04d10d7e1af817f03da30644ea435f82ea2d1c2df871e862b17144cd42ed804e0bb2125c24b10490bb601285d68497191c41c414781ba004c12581470ab60d7c18a800b02e6224401382ed018e2e0415d81c1065a00dc1f48bfc862b0d7c18a833486bf00940bd8890866b2c2401580c711550c562e2855108020c520a3c24b01ba004c0a38333907220dc6138825102224ac26987b50f1d092e06e80130496156c04a85b1134a154c0b9833319462c2415b832d13b63072199c3df062b0e1c46b424b802603741108147044a328c18581f7104a092c3f988150f721e8c276881b123d092e22d8bd70ff61eac276872283ef0a6c0fb42258b760f7c63742218ac6188a0fbcb09161609ac0bd806d005506362dd8b80828f051c1778b47116217342e780c7170222ec42c81c110fe0cb20a3c5b9168d048e2ab80750aa5004e00988110fae20943fd80dd028e06340918838831b17741548c270b72161c1ef8ba4828f20940a3883918ca170a0a3c2a9106e13b42a3845b17220c5c122827f0f221e4c3ca87970e361b5c37187270eca1d0c344831515f609dc24284d103aa021434a8147031a088433e819f06be250a0a3c695090a218c50c83a309d6142c33e819f066a051a0dac2490e01067e19b833d05861424476864e824713b42698b77121d02ce44f81ca812b156c5564017818e0b02009c7d7105a1fec4088439016619ec41284ed0a8e004c3e0828b044e005c0cf87410ec6025426889270bc61784091419f86f205843a581f70962299200bc7c109da151c00b819d8f222e5a091c5a50bf2218c0918510812b1e443b1822709da2ba432d8601128e0c642d28a18802f089c0b0828b08b61d2c38d86c90dae1c9c2d1824b033e121402b805b002a1a343478a890d5a0d7c2a14013904a13b42a38197002e10f400987410ec61e442688511024602542f185e110c608942d28926812b196c199860080270de422d874b0e361c2439388b708ea0ed426b805700261a34544867502b6225a00bc82509da201c00b8791125a20d40da87ab0106025200bc8070ad6065c276845b0e4e005c38384850f5601fc1ce801905421284593800917ed025604a819d14b519ee21c8836836b15ac3b781b4802f1c6c35786d7002d02ce3eb8439016620e22e1c90f0a7f23bc495451d87ca1f0a059c8250ce6204441684d3076e1fec41b8719121e168405987ab0f06201c4da88468873037421c85158cbe262a21cc7d710722044416845b0bee20943fd8c65121e1e0c3be871b0b86228c45f8ad514e6233c1bc83190871137632b86530616112e2ee8a1a8883091418b827f089510e627684d308b6243c3c187870e361d0c5118ad50cf611020bcc49b0ac218ea084c00f0a0213fc14b866f0ab605e431d851d0a2a144c084823106b2085c30d41098bea0cbc0844417801e140427f80c5052e19bc2728417007620444168839106e116c2d08c3f0f221e3c39388af1296190c3d582c302720d6c1048354882f003c28084ff052e19bc27288110076116c21c8be3082d10e611885ed08720d6c44a8c9913810cfe24f8b14807b00f43f441798aca136a01ec00f09fe13943eb803d01da1fec41c831316ce195c2c887970d120cfc41b853f05e230d41ef883b02f22d443e0433f81da20e4335855b061e0cfa076c66101d9136e335849b089e18ec2358b10807b1f5c00784e510221fec22d803d1072198421b8be30d4900f6408882d001e116c28084e516ca2d9c26d84dd0b2216842cc85ad0d2220dc41a8cb705e2003401e8a89082d1a961268a28898b134c45288af11ee2b52103c1790dca06a60d681a9040e065206ec02f001e139406e84c50fda1f5c14b881117ae20e430f88a5115e24dc3228051058609aa30fc78f187d131600784e51022116c20bc7e9082e30fa084c55b0cda0a5c30985c518ea174a06ec00f09ca00bc25286a50c3e209440887e90ff61f5c37c883701ba1fc43c8878f0f2a1e5c37187270dda1d0c3448707090a134457c8365010a131441681090f82093c53f867d058e1a52262c531151219f434886b9058e131237cc07101b91a9600784e510221fa43fd845b082e1fc21dec7910e4e1c1a084c299001e27e408481790dca06540d28af104d10ca64a587690765040645288af077a1cba017c00f02020ca43f484ff0a02139401787ed10720b3c35286f9106e02dc3998643138e16442d08835186a20b460885630aa11cce62b877c8df3204427287328d4b19bc24d8761016e188614e856b0c7500be31084ff09ca094c01786610c9a192416181ef13220c0c07886a510221fec53080b70f221b5c04087ab093e26d45dd402f8c4213fc280850709ca1294017803b0ff620e40f98c4b16ca2d9c32b84db09ba1e3c45786ed152a315434c86d103a50e961d8803a8653003c080850109ca20443f4845b048e28c4345878f0e8e298433783a51072241c5c68ab50b922a8c4168835106e07bc17d8a590df210242038329100d0e96408845b0fd20b3c1d2873388ce1b662f887aa874b1fa416782470d161df4518878f106e2d3c1d28645166e27b432b83fd0bc21cca194c4ff093614ac194834d0c7615ac1e384bb075a002436c42a3854618ea414c5fd0f211dfe24d896a8ec3119c2b286cf8936113c57186878036))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c3448539062e066457d827f12b6050419c8a9102ce038436140dd8026155c29f850109ca089406e8c11096614741968c0108c2164416185f998522e5a2f2c811191a16963c8872708b620c22a3c5471919155e3308ba08a7f004c09d85a51022155c29f84b70bce01dc2f285e985c630922f3c66f0272127c29245e588b62f8c2af882d0fae201c1228ce88b4b004c29f866f0b49170e00e81ac8b4b12dc25a80c71822165c31688ac8b2f144443385508af70a7c09c849f0159155e00984b70196155a2bcc24516a50226592887d182e022425c453f802604ec4de853f0aae157c5f18c2718d231143c78693096a0f3c2bd88348aaf21f425a82af03ae2fe401d859712b207ac5ca453f90fa004c09d89bd0af212d42d2853f001605cc570888e8a7f304441c854318d214fc62285910c7e1e442ab85390dae05544ad87d68b4b004c2d2800c8b6b05ec3bd45438a8632222d2cc1315722b8428845798af20cb460085938b7a075a2bcc22510fa326c6518b25001a28540638a69106620ea2a3c78f115e2f722a1c78f115e1fec3b988388a7f309c60186548a731ffc3fe850f138d147650a8ca3113e0b042c1886c8a2315540f685508a1f1df44518c888a13309c47944f389e6032c43e8a15001913ce01a80370a3913ae0658c5282771984326864905d20bcc5d18407110a149c2908c81093e04ea269c95f0c810296066803b009e118407980a489a320e415c82c307b32044416883507b2201a250c0c708c332fc15f44558c3a184c105823a8307060c0d444018f46205c3e782d70d050f961e583c9080a11521dac4f30f35081e2b18299040d0e8e3c987650ff60e8c41a42518ff60e1c12843a3906e1f042c9894684a320b46138be313fa1e3c41a82510f261d943c886d70e9620dc2c982d10a8228041228a550af10e1e13f82850f650d7e13f891880fb03cc03e433392c62e5a18ac1ef06110ade435864882ff0f9406ecc6f011212ea038c9510ca90156460864480270154009829701ba0b8c135805100e217243368811104a20e463283b7126e05fc452830b0e7e29e41aa405580aa004c03885c9056e2f8c40888250fae20b441a88390b32091443a42b780aa004c03885c90bee15bc40888250fae20b441c8c6508b6091429c86e10e4a1cfc3c7870714ce24ac4e588cf04e227342f4407180e2004c14b80dd05c609ac0288055018a051e4088825105a20dc41c8c650b4224dc468892080e3015403881470abe2094408883909a61904125c24b0ef9051e00980dd019f198c174407180aa004c5c68825102220e4269845b0fae20b441b82450b4214e449087250e7e1e3c3c1871b08c1015600980dd019e27c4171817302f6051c2ad866d081e01544558335019a17142a88387001901560bd817300aa02542d88071001a134401d41478026241c06e80cf13e205ec14b82e304d6051c199424b91461f7a0a3c2e3044a326c4208327064a051c01d417f89a613b432b886f126d051e1f184ba819f004c067890701ba051c408882508b614dc41c84d30fae20d41db8245012624ac4c985e50bce167435087830e361a8c52f8a731501051e2ad8055012a16c44d28553028e10cc3a2831507060b9c590803b001a0c9c65541478cda156c11c850f121a1872067c0cf0026241c19940cf9022004c06e822505ce241c29b88250fae31941db8245012629d41858c9a8113031c5344071870e0adc6514013828e004c067807101121fec4168835107231941db859916f1033e0448147002605fc412881106be157c61384ed0ca61e3c3c988af0eca248440080cf107d05fe0a3817f002603741778825011220b40038be3168e16444cb8c6302aa053c550830b1262092a0bfc089028e05fc2af8825102220e426986410efa228c1d1435f902220945f18c6506be0e8e2768b9686bf0a6422d835f0f1d092e276840082ff037400982ef011205fc0668b21115621640ef83a30c9505fe06e801305de02240a3824b076a031c631817f03da2d1a200cc270cb50ed645582bf005200945a4877a84970374177824102ea0cd44558b470812100c06584b508020032044c0dd0026092c04481c709622f342f5803b01960afc6618b0886bf040441c40898026092c0a380dd096213ac25080cd17860d7c0448509076a2202284cb0b07be2c6a275c0dd0026092c25882990e2a12845e184d104822c2c2da83df19291346066808909a2099c4ed81d689a303340278a0b10f902260318089009d128606e8013049612c4250800c896317b40e28bcc89430f94009824b01ba2aa401d832d19be009c65143b5819a2c2413183df009e282c25e435f969205fc0f58b208497051c06e801306be071c1da84a1172a054c12581930426085446c424b902216441208299058609b4028824a89430374009814706be0ed441281c702d605bc6608b810b22100c44685dd13f612e40658ac5134e0b0c41c853f0c850ed60e3800705de2a841e082bf018e215c6318c1919810d7e06e801306be12841da826904de0a6c03b82bf057607145c1832c876b2c2417583df076a00340668439097a03fc61a44a181ba12840bf8b4903da07ac60c82b8894303740ba83b5001a033421c81d701fe140c61a89db07be2c2221cc8870bb50ed61f283b50bb610245928aa90803283428143b587ca) (ReplayFast.packedGroup 6 0x3d2024c6130b8a174c1738137018e03d4293852b06aa314c03c804909fe0292057c66b053a07d4571407b801e004c33280af06da01ec2f68211042e134203dc013001e19ac057814b00f60db40f98665030a0c2c104820f037212c4072844d0c0e2c245c081cf1086055441c8be3105a201c40888970e8e1d3c34288a30e9a1e1432b87fb0832116c27e8b3906ee218a072c00f002619941b6807b015e052c3358185096203942c8821909ca20b4403881106f206762fe819c8433086423085210a4e127c643421996120acc20184b88373270430a8b0917022c840128352830b064416181b90309064615d82b9018e03345a48c62830b0f6441c407b86da052c00780130cca02bc03d85dd0bda20e4403881108661e4463e407b86da052c00780130cca02bc0c884e504320c2c1048213041e20e403d86570f221e3c3a588af030a20442c48433100d061601c83ab0b22190c1618c07164206144038bdf1021061664c839b030901ee00986651072139400f866b0c36185428c85130b220a8c03d8b21058608be4d4865680f727dc05589b300f603cc230422b838a236210cc19109ca0db40a5800f0026199405781b91072201c4088b9708661e420dcc1c5037216220e6ca4d062a0ae20dcc01713ad06461b6814b001e004c33280af0cd608ac0c8830b107206e45f28607039a201c408882d086608bc3fd87910b5a16642d5838708322b6c3ec41cd80720eac01a8c390ed630720dcc40101c90646115836d00720eac0a5800f00261994057887d039a183c5f283971072201c408882d08661e0c0dc8219032205441618c7888671d2c5ef882c84570db40a5800f00261994057866b107208ac1048615080316446588807102208be5f1822f06f22fa43fd878317c1061601a80390ed616dc0068185165108ae00981cd089a199433581b9096e031c015822b0c2a086418a815103210e5e50d876b00190db6009800f16d6073422384eb0075073633581cc86a707b43bd431189d60cb2117c7f90faa116c2204141828220420e6c1cd093e1482114c7fb05ae1f5a10dc9bd0659081e11d81dd072d069e01b84f30be9052e00780130cd6159c1d4801d034e13fc280803b045e052c14c863b0356144c10a861a8297003c00986650cd6159c1d481a709ca13fc280803b003a02bc1038ac50296164410d87f3102e1f3c4d588088437303c10d87fa840f1994335822f0ace08a40a589c10622239c16081c51499069e009800f0cd6159c1d4801d040e08bc0d38299035606b40c781751539069e0078207045e00d4009866b0ace0ea400e80af0cca0d4c5628bcb029627040d381ed03ae17621a9c00f040e004c335856707520074332822f0ace08a40a589c1096e0c46063802b062a15f2114c0350072084451282c10572069c0638832840f004c007866b0ace0ea4103803b088e0732103c4eb0025068e40b87dd0db61ec2057c013001e19ac2ad81a309fe140405782290076081c1888ac50412083c46a86150b8e2e02188c311018e01dc2e9836d0056113447e88d486230aec1608b09040a2352103c5010ab619ac1518513040e2b14139c2090c3508a605780130346140427f800f0ab619ac18784330076081c562820911aa18542e980c7097630441f4800b1465081e3328207018e22444198b56840f0b040e084bb182228ca057c0130346140427f800f0ab619ac1d4801d007608bc46a80af018e081c1618460840f003c009866503461394335855b075200741038c0f04521fcc18b840111d108a610d879f0be21f2a10dcaeb0f5507362938c87096d068e0d1800e837321f40e081b9149d068e2ad84b7018e0c42057c22f0ab6174c015814b02ee28940d3400f802602bc017803d0fae105c009802f007a1f5c14b866f001e140427f84e5120e123c00e898f040e20440d18c2716d620e40e682290436338c18585a50cb908a66138837120a1e4c3b28272839b309c2f7819105860bd40e6822904360864185865d0f1e22bc4ee4229984e20dc116899c8347068c1148353041230041ad813714d10d4e1aa8353026e082c1028a690b1108a619785f312120d4a0d1c89505ea0f7c2dd8b8e822f08a465d40af802614fc27f8501015e19bc272811700762044192840f08b6068c3d5894b0e4a229436a87d7116e091402d82830e5e097429e882c834719bc1a1829f0272127c58a856d03460d6208bc013015e14fc28084e5022e1794247c343053e04e424f8b150ac6007a19fc29f02720cfa08bc0af0a7e0894009850109fe2e7c65240dd8cde0a7c08b40af8a7e139406e848f015e20442af883913fa151c22d87910f1e1c9c4a588350f560a6c64b882c815f14fc272848f01ba004c27f83ab0a021984326864905860bcc1778ba308062c6c4fb807b0a3a127c38884bb05660ad440885ef001a00ec12882a1192618ec0d180ae8a3b20b428e879113f91476408874b0fae1d442a68a590be21e82247c0dd002614fc28084ff09ca038401d8811038a20e45cb848f0f22116c393894b0f560a6c28e8b0917022c2c0f68b028a3b00a41ef8cad0b1e164456289bb0bf1123e5cb878f115e1f5c3fd882d10a220da0a0c48f1059038633082b681bb14fc27280130a6e155c06e8839184e2e5c0708793044231c2070c839172e150c2a387910f2e0ff45c2863f0dae)) (q (ReplayFast.packedGroup 6 0x1ee562827306590126009800f0936005c2b2866b0c76113c04580bb09fe2c44024804f8546029c3bf40498aca068401d85ed0c35005e00b8049009e0c2c03d8089105a309c1d18c448113005c027807b001e004c2ab80af05da022458485d70b6a078c59040898026003c00b8049009e01ec05785910aae20e42b0830b09360fac224838d080613ac1e2832d073a00e41d684b506ba139404440af8ac20392044cc450f221e3c3718727115e08bc32080e7015d01ee00980e100f602240668b090bb600946678352819b0f7c6408ac5065a083c2c7407b844a02242de8b81038a160c640832c809f012400b804f03220b0c1778b0905d620e403d850f13e501ee41c83df163603342c88c6900f6190c272877d1572228c006844b0ca903361ef8b1b161a335a027c049002e004c007849b0ac2155c027883901ca04ec224838d079a033400d413b961230542eb40e58aa615440b9817b071a0cd2066c5610026126c0fb802707d611241c685970aa20f1425a8591073a281c272835d184e194c3c788af0c86190407387910e4e1b8c057c8110ff61f0422d82d9049e123452e8694809f08946514049802e004c007849b0ad60a6431d82210cc22044024830b009e02bc41c87ab188a116c3c8878f0e4e22bc4a589f309ca0b0c37540af81120c4410b82090426083c0d2858f02ea0f7c2ed408998023064196850103ad012600b8013001e0124044856b09360a6431d8661044217446348c450f1e22bc4f982c304820aec1e08175019a003419a837f089202361ed840a8113004c14c80491946022c01483df03ae0abc61a84bb09ca02bc2c8807704d60b0c03dcc69045d012624d856b053218ec3308838802f003c00980170616039403d804f01120124330864d0c922e8c15988868113004c007801700f6013c07280e1107204ec044808d0fae1fec42782d70f061b5c4ad8c91105902362c88c008113139410d407b802e0c2c00780130a0e129403d808904520232072c0170616004c2ab883901ca0c2c1888c010b2216f453480c708c20b0c627822e811320043ee87b10112278416a82d30dc222942708912809f126c00c82a119b20cb401c80ae8093157c61388390caa1e3c3c988af0eca190c3fd82d705a21f6a00bc0490026003c00b807b1022116c0278be3028231a4072cc450f1e22bc072414190021f742848095848a2882027c0170026003c03d8811011a0b0c22d804f038a025427289a716422e5c00687910f1e217439388af0b22252c0a087b0812b005c43e808d05860372046c8110f5631a436d87d6802f013c01a80390092003c0098095102202bc41c8c6908b604ec2728017011904ee41c8c69172e1f1441685a1045208ba00bc87d002e03764d38bf8802f21f4592800d002e284c50d40af893615ac00c83a905422c4428f8b14812b0124009800f0cc204ec15b89b509ca0944408404f8026003c027849b09d600ec27f8443012a0aec6438522812b2ecc291408990020c5c0d1407d88860e9c1f08c22809f01240078013009e204403e8193107231a422d8089011b2f8c2af8c27188a1e443c987c50d461d9412282d08113022c01d84ff10fa02244d381c7002e054a044c4ff17f101f6009856b07522dac2fd407b8936198432682f317461124378404f96d604ea024c013001e126c2b085570092013c00d82a300f600e4588851710fa02ba03dc04f0026155c007856100fa064c275803b09fe21f403d407d8112004a027c0490026155c0078561012a00d404680dd02960334027807d08c1052e01a8039029600340c7816d1651052e28384a50706154428885911572175c27283eb172e20e43c8878f0e4e22bc321864101ce05043f982d90e6d0506084884f0e161e6a084c70b0f3d03965f587d681bb071406e817f11b6003206ecb871435025600780130aae158404484eb007613fc43e809501ca05b417680dd0aaa05441c68c7f005503964c3809481bb0bb418a4095981a2132044c08b007613fc044408b8a0213ca024c0130aae003c2b0804909d6022c01c8095015e00240668461113e0b04184802707d20532057c0af03820ae41608017018e0c542a94095807207141158215012a236c0574095812a269a057cc0d1465025600b8b28811715842ab84eb032600ec27f887d00f602261f1808880f7022c04a80a507060e342a7807b001902965ab8554812b2d5c2a9408b811615542a882ed1065022e1c1838d001a005c2a9807b98fe175a00bc745002e20ca024c5610026126c00c83a90542012401a8b150a3621f40478bf6809308fc0ca816d02a22bc40d6400f8026003c024802f007a1f5c08484168093004c007807b009227c4171829704d6022c04a801d00ee0afc5a48567015d02561a180dd0ace007a045c66b052e022c19382e313e2123c0b9817b00ee22ac25d8c110129022e171885506aa04e403b404980f6003c0098049064e0c9407280130cd6156c01d84ff0116111c27f861b0692149a024c00f00f6052c0248013014a00d42338140829b0ad425d40498462004c335855b009223541088b9c8297004c0a58b6b034e21a20a5c00f002601ec02480e5814a007c0a0860d0a020cfa052c66b0ace05341d4801c8093004c335855b068600740578049089a0b9c0528b571471029622682e70ba6182c09b80c715da) (q (ReplayFast.packedGroup 6 0x1da41fb43bd877a24b21d4c661075110660418386881715840f9824f0602102a20bc11b0a0508ee10581e50475019e033800c83e7173c0f9440b85362b0a200c5b114710ffe1aa835b041208f2127c561049d0fee2a8855303021d141fcc1b1084a16221facb891551035e06b864087d71ebc1f2c08306fd01b601b806c87c31f443e587cf09ea13245bc43dd93de20243fa426185ae09821ecc4850912139c4f743cd89ea2072089c2bf0572044c1964367895602f41b38a2e878f1f4c33b87a6877712445d8847d14f630ca1dcc00f102220744a480cf17910ece4d981a0847f1c6c11f8824875b2cb458e43ab838e0afa1d2c5530aa205ec45c42f7864e0ae2149c29305ee225466443a38ace12644f443978fd21fec1d987aa81bf13a44e5820301bd0dfe56c889d15bd080e32982030cad0bbe14b866f0c750b1e3fa84d90f75085631286dd19b901b601c832c80c70e5c330806300da2acc3d5881106fe20920e5c81d1022209461384bf058d01b65a3839705de01b445885cd00e608545688637029f153c241406d80da2d1c1d1814f072e2d1c32f81cb0baa0836204847a8397215c0d5c07308f9053e1cb865f0cc61bd403182ef0c6e18cc24a8269042a00740a78b490b7e072c10681aa87470e5c559806d168e197c330806305de2a8415f830b02260e8c135821515fa100c20484b508f6139424a8ba90e7a1eac41b882511be201a1d1c2bf0c6e0e6e23d847d08122102036cb47072e0bbc014862b0429018e177864d05de0a6c135806d14ae003c031839b04d2053c0ef8663074600d40e58857001a00ac01b865f07ba255a1d1c0d108c20cb415d439b85de2e9c550439785de19321c3cadf09ea28f21bfc08315961c1a18ac4ed06290dce22e894f167d0d7624d835c86db0c5c13f824504a90d762b28a3685a70d0c3378aa5052e18ea139c9ad166a12aa12bc5bd145904ee24c8019136a0a8409d8037006a2c4430889e70ad10626145822702c20c5c474824512a61e4446481890e961b5c35182d305aa168c12e852f10bd092618589a283b701cc21840e396222874290405f88520f2a021c66f09361882001c8af114a1174567864108e2076c07183fb0d2219fc01186ab0e061d641ae800300be095c12482730e5d000e001804316650d76452845d08e20fec396837906e616bc124805f0086010439785730ce10926452847107f629cc124867485f711ec324864d08120bea1a9c54919390d2608c80b086831d4c5204339892211f2190c7b10642200218ac31511d50c864db88e9062b1e443718727062326e4499430989ea0872176c2bf0572044c56242eb86160ae461542e1862e1fd2168c45b133d0b1e32a87910f2a1c6c3a184790fe6202c3d1812916b10ad61958c470f010ace320864507e6036417042a782c216843a942798772007a139ca890a6616ba124c465049216bc29a872e84ab0b5c1ff42518232140a127c02b1162266a11fc81108b611cc4e284bf104108c6004808e8457271441c42298e922c7c0ad859b115e14b4488891d1942095416f872f0d2a11a439b421b852e0bda105c2250aa200e4105821b0c2508962a889e30c3a086e1dd890c84331984324421584d62c2c0398b8a84230b5c1138681066d083e2318ac083eb03cc45841f382f6154a0e6c79d0af21f220e0c155024506e61648a6a834f13bc37941a588be2184163833683470ca43cc414d8c9a0534324417f82fe1fa20d0cc9f057506561fc83f50a1506462e08c82831f234c1ca858b080a081430b418582e2154a0bfc7d7059e20e20a6c997054d049e0938338827704ec58a414b92e20f920a0c28b0f3104ee654813e821b0d040064109968a11fa050c7ef100220ac3d880a10fb9039e469858e81cb1b5c66e40dd948e11ea066ccd50c9a291c65a40bb911e28cc0be8029072502ce08487f2805f00bc3ea40af910a2c6a052c9630ca5022618b8800809302cc160402f901e00bc190403d837e16dc2c4402f848a1f5200bc66b0ace0ea2007c013001e005c017803d0fae19bc14b8179082d005e009800f002e01243b885650d9e13fc31a40498026005c337800f0936188402489f105c60a5c2078baf02f20d6c1358b49027201dc15f40498026005c337800f09360124193832500f700ec027c4ff08861482024c013002e19bc007849b0c42033c024804f0ba201ec27f85010076022404580750c5e09e4173840b0a5633341e3408b8cde126c31083430d0d0226224851905ce045c250802a80fb081415c407b802e004c337800f0936033c024804f0ba217bc43e8b1305ce12dc15c80cb018e26c40158a031476003403e803a809f005c00987d71022022c02784e509fe00ec0e288db011e0ae416082c3136615ec36c404f8026003c00b849b0cde21f458982e701b9012600980170cde003c24d86210ac20d0c00d804909fe140458884490a320b9c1ab82b9040a00ea024c49b0cde15843108b1305ce12dc05282b9018e0e0c3a2802b05ca20ea00bc013001e126c00b866b0aca113c027804909b613fc251404f80f61404086852880930124009800f0936005c2b2866b0c7619942278089017613fc2808b11009e15940d0803b0c36187410881cc811319ac05d84ff0a020e942e980c70efe03c415d40498026003c00b85650cd6113c02480bb0a02) (ReplayFast.packedGroup 6 0xb5c183426d884606c207ac7d106561f8a054c0f5009a02a211fc9f50f3e0a243db42098fca1fdc19487a6838f05cc0a9414f841209b42dd801314d216e42c881c7029e076e41c87fb10222f241e68b78829f01cc248814f1111071e10485bb04da07dc2dc8b09038e0c8400985bd14d2164411f82bb05722104061858303b62224006822b05a2153c320836f0f0620941ce872707b108fe104830b0b7609b40fb85b916120c840098a690b22076c18641c7838e05cc4d38c0b0225082613682210b762c242dc801314d216c42c8821b052e27c4662826b04120144337822b047e1e0c5e94307879a08ba14acbc9102109b600985bd14d216ec2dc85b10b220c1c2a58b050a9e3174662822105a209b444a8295041219bc50f83350fde1f1c21887b0866b08ac50f82d1061a30fc5978ce684130d6c1048354861b29d411588f0860f16e40098591052e09b641c87e9079a2d9c3fd406987d6207a009ca6900f201a40098c5d00e6153c23e863104d90ad624c81f882ff042c60f40698b7201e403485910fd220e40bf83b7063a08ba0e8c31d178106360e8879a80f316f403c80070776003a03cca69031a01e40078073067106362de85bb10820ce4007407994d212dc272800f18a20ce453480ef00a20abc03485bb0b7216c42c88079071e1244229852b0cde03fc3ee8b690f9503fe61f82451856058c3c882b50dc6307a034c5bd14d2031c07f800f031a314419c83bb00d22b9c1d5418d8b2629a406384bb14ee160c20b82c081ff29a406385bd031a160c25e85bd14d2031c2dd8b0908c2276c07f803a831b063465640ff81fe16ec38f420984122eba17ec29f02720cfc1a485e6855b234c3c68af70b0d0aae17188e3081e2ebc1ad40fd850a091407e42a98932027423e806f153503f60b080fc84cf13b438b88a50e36228c45f873f12e6264c10186be849709140b0892e81fb03f416b8754846711ec23e8bc707162102066c06b0ace003c248866b0c76003c1508299019907fe1b687d68353159c14e8ae30cda08e424a83a300721f9a0bac3150f5501ae007809d0ba201ac2b58075013a3274412808d8abe309c403878b106d01ae007806b05420a6404680cd819a0ce2046c09d00d60a643eb82a10f560a742af8321010620243fd406b801e099c04e806b0fae023424a863b0ce611ec23e838b178e0e04420804b154a0034119801902d305a40d6408d813a20942af883909da1f7c40387910f1e1e543718727115e1d0c4f982dd011a126423d83710bf9023612287ab0506020c0ff8a17106e0e84090406b813a003c133824b078201ac31d8499092a0232035c24b013a003c133806b0ce5023600e85d1035205d41548c8509023174006802b07b602345048457157231b425c42a9904a0dc42af88290fbd01ae1e0862904d60a4c03588b30019099e125800f09220ce464e863b18e62f1c025826718760f0419a83850019099e0078c9d178e027433783390922157c3eb8aa51072099c25a84e5054f31a4633822e84cf234c4be841b00321082125c09d107202742e8800f0496327403a833918e62f1c065804b054e124c14c826719722c24645838b070a13fc00e800d11f200ea153c00f0496124404e85d1193a01d419c855f058601445e382d30fae09143c0829184fe1fea125c2c3013a2094147855f0496190a147c09d107104fe14187a6819b334464e409d813a003a04fca531859027604f847b013a18a44bf40af81e607ac1338302813f02744bf8c730c5211f204ec835013a00bc41b409d815e18a40578661019e018c017847b08fa0dc45e380c701962a9409f80cd013a1ddc4d788d3096a139448d882c813b11f4031847b178e2a9404e809f015e198406580cf018e04fc58a40cd872222c45d240af801e03743268499174602bc06642138426064a10ac28b10a20b5c153878280ab303c5bd86b716be01520fec307069a2eea0a0c1fd0f3e05043cd41fd83fa0a3c14687b683fb1f2c14887b283a302dc3ce41b38f4a1e8443c87a882c706cc0b187ca839b0f4c0fe402f8cbe104c2e48515181e00bc0e685670552197c40e8cdd08c61b4c1e1868a839b197c5e2800e833712fc1b94037806e00d42fa41838fa61f241da87ca805f00bc1df88c70cbe19344bd82fd0826262c2d985910552060c5e2847d092212041b888290349060e6078be3001e0b4410a402f877e231c32f864d01e225ec17e84130b9616cc1548c0f17c6060c00782d10d461e44017877f034900be1df85b30cbe104c60782a90b9619344bd818317c6003c16886a30f22231c17e802f07520692017c3bf0b66197c4c58413181e0aa42e5864d12f6060c5f1800f05a2189437486dd118e0bf416180d3039a1bec168802f033606cc2bc879e830711f424a84810c62126400e8af70016060a017cc2b181e164401781cd061a1a8c312869b0dde1ba434282ab0df60dac0a181d10d461bbc15686250dd2164413b804514fa1b2a186c30d005e14b43fe87ad0102204a1b5c54512f21f320e6c1cd0fc10c3653887d484770ee43d541a58ff6209459f881c83371e6c3e587d10f9213d4194418b844a08ec2a9407d80fa08f20acc139093a14aa00ac285061a089c39e86c70dee0dac0ac8435087606943478849002a062c0cd4433884a06c219dc11d067510c604182891296)))) (q (q (ReplayFast.packedGroup 6 0xf241b881b118421dda02dc05b071e1fec57a8199042a1efa02dcaf50ff60b5c0cc805b09ea029204ac1950c01001e04480e309360c3c051844902be02540538007105d025606e882f01c22e8c5f185d5029a1f5c0f182d105d6025462240dd81ba003a0afc08900aa01343eb85570689038e2c880a30892126c31d827d01120a8c0af8009071e003c0ed40098b2217442ed802503da078c0f7826f05d6038c15c82ed02260afc605875b006a012c38e800881c71fa441c87fb040a2caa053c04d0ba1028e24d8521093618ec053849b0145029e071801a8147287424d8b1081131594335844f036a0224014840908a902260da80a30112126c2b2866b0c76113c3bf8521014e04bc09a8a1d06ba00ec1b483b10ba60e620dac66b089e126c2b2863b01122924071c0a70a55028e044849b0aca19ac31d844f01c611fc0518a4881c719ac2b28089093618ec22780e306ba028c5d640e392e200e42148bb68113113c33585650936006c071404d809a11b404481c3009a0224181846d0ac20d0c007881909da06d2181c837009a11b417fc00f0551070e0078820809b20e41c78837009a204a044c08909d220e40dac561191a13143c7408988da20dc0da8089009b1654026408988da309c252856110560d0c044865503861e3a0dac8370ac2209c41e8343099208b2022c825013a2074274804513be1c5a022c537184e117427484bf0ca61e3c39684ad09560f441ea83bd1286024c02281b4829b19840858c9d148605320e6c661193a193410c840905fd02f634b81cd0d7602f425742fb8e2e239456f411f8636047c5de42e58fea130c40042bd84861eaa07ec7fb18d203f201fc03f08c2313201fc0cb110100060308001007d0ad626188ca842b08543e042a9852a08b66348c27045a2e4a130cb970f221b8c6348276847b00ac290840508f5084616182cf05721fa2102c2c90f061e243718689106e0cdc11389290f3107f600b8836838722bc41c88370c7a20d414a8966835b0a04144879a834b02dc3e541958ebe2bd20c7c7830f22272c2ce418d8cd6124431d415980ea32720a7c00f019a06a209dc61513c617d209bc4c9000501360078839052a309c1e68960800f20e43eb8591106e00c44168137079a0a9c33780070bb610242038c9d10220ee414a87ab12ea05644034007879a00940f781e305ca0afc17b830b009a0024003865700961e442bd86e313c21eaa09bc0311072003c64e83390812014415785db06da07bc0f187fb19360bdc5cf41338aa605ec0b983ba825b12645a5412b89222b8c3b8801f05f9042e330849105f502be24c81f905420274154847b08fa310442b80af060601d40f38165035a006446940fb81e6215a001c8a500062b3207aca69074903c6276861e81d31dc409d40d18bda063a061c28b042102ee146826081532e3404e400d81860032025c04b0019002600480d0800f001c068408f800e023a03ec7a30f4a2b3c3d8405b8f7613243dc4031802629a406985b90b22053c02a803100fa20e42b1805b0686076a04dc4f512c1016e408805b0fad01f603e822b107219043be88a3034901f61158537066220e43208811143e20943c387430f061c9c38d822b05a2250c242848700fa042c04d8195131203ec1be812b0d821c0a03ec22b107219044088a1f0f0625dc085403194d20ad41c7814f002616f453485bb0b7216c42c88031067e12441dd847d0736014407983ab02c620e407a846300f900c641285b9002620e42c8881d135a1df4451838f002616c42c88a75006220da03ec07d09ea0f743e8407d97b22e5a02dc81d0f56016c1d640558b22004c2dc805500fa20e41c7881d15b21e3c4578b1d102101f618685b90026053c2de8a690b7616c42c8807d10720cfc09b866f0fae02dc40e88110fd22c74173878307fe1c6c14f89150f5501f62dc883900aa004c2c8807d0cae1e3c4578825135a207203ec013143d015618685b90026053c2de8a690b7616c41858329031a01540548be705ce269c03e8a33017630441b480e901e218ac1a840e988b208ac2c8811d01d204b415e81c50b0200ec21684e517a6042e3c387430a1a2092054c05501520634194830b061a053c0098a690b7216c43378137021603c62de85bb0b620b9c4d38357146608f455b82051822163a02ac0a9031a0ca4185830d029e004c2de8a690b7616e42d8805505ce01f40e180e905750156185834900aa2f9c09b83ff038618e411e8039177501561a482c301e204cc1ac827d0c7207f41158055107107f60fe852b083a1492099c23d007200d42298be70a0a2a12054c5b1031a007c185830d029e16f453485bb02660a7c054833506920d5407982cb17cd0d263378be6866b0a7c173862707fd02a6186829f14d204cc0c6801f06520c2c2dc8013029e16f42dd85b1068608ac50f82d1066a0b9c0548351136608f410282bc866b339c3338c04831b0ca4185830d029e004c2dc85b10b2215841a4818d06860cd4602418d8ac20ca4185830d029e004c2dc85b10692042e673810b18d606343e487e3099225221a4ca690b760b9c4d382bb1466030c6064329871e16c42dd8a69061a0cfc00985b90b220ca219fc66f092204dc5414329907220dc4128031900e1bf421e864100621e1c3288b18861b16e42c88013029e31a441c87fb0fae) (q (ReplayFast.packedGroup 6 0x19141fe89d1114201640208023099e009c3fa86990cfe1b44355800102aa058406987ba800311b437686d5059e091c4bc825f05060002013c8af169e323c167859100b2010436a8247054a0bc4016825f00a2120423e8075092a0e5446980d117fe009c01480b309762aa42158b3b0392039a016c8af169e0b3c32284cf0ade0ff44e888a10dda091c0ad853b0d3219fc36886bb036e02d425b84e5063a1a9462a804700590166457807d187a20da016c059005a02fa03ec825115e0b3c5a7859100821b5412382a5114220b40028563103a03142408391071201f404d855313f627e4402407d808222bc16788a1103a091c36a8b4f0b22031424086ed133202d45e34041801e207440888af059e2b3a011c041004614dc03e881106261bb4457884f004614dc64780a7048e06e42c88c55035e010436a84e506260cc4167824704a616243f889d90f2e140434480db010211f206dc2a509322fca053c247115e213c2c886ed062631540d78041004614dc64786d5059e16242c685eb03621204040c05104fe096a03ec3310daa22bc167824708da2b1c0408acf001e1b5445782cf0c7a0b1c40c801700f9008e457890f0c7a008c236800f0529008e457884f008217dc12386ed06262a5448783fd11c2036c36a827f0d321d5c2d7889918aa15d4362814302ce065c0118739115e243c376831311c2036c42783fd048e001439785070952137a020c8af121e1bb418988e101b6213c1fe8c55048e2a5436a82cf014e010434c86950d221b1436886a90d6a20dc42880e112f20a340308aaf08de02fc01681d30e5d03860a18167121e036c1898253054a065c62c8b5b126a016437b802d0bc6228c05f84a70cb1029e12d825f0516050c41b869910a2029a069cae30ace0a7411c8499092a170a062c0510382097a061c361095608741f78a0f0e0902f6065887a81770c9462183df1949026e04d812281672aa428184b4814f1b140b340a583d61aca04dc16d02ee1af2026c00f009a287c1158015000e1fec4128839028e0c5419980510f560b0c14d826a80ef194c0528654809b001c0078811009a20dc03b86530f1e22bc053883880ef20442ef883905a22f2440e882d0b42026c04f404d906e001c40880150ff6003c28383af10722f243e0881d105a13e427b85a1013e1e0c3c2877d0e361d9437f89470c06178c34e88490e2610fc1bd83ed0ce20b440264015800e0054337800f05f201dc40887e9079a20dc41c89ff0f1e22bc053c82d013f16845e48640802b001c00780c5102208ac50f80150ade20e441b882d001e1684168881d0c82026e06b877d0dfe019e25685a10c821df445187830e36194c32b82030bc2040c424870f009a0fbc1ba83d6809b1d7423b804114dd0056003800f018a287c2af822b09a620e2003c561000e003400a804d00ce003c04d8a1f04560b4441c8c8d0f221e3c39388af068e259c0fd409b89360bba033c00f000e0054026801b184e00342b080a700ce1f3c3e88b850992026a033c0b7008b08ec3f44015801e003400a8561052e1b9402a85530aa205ec1c68383112a019c015400d801a0114003800d013e309c00787d71072050441b8835103a20443fd84c912ce1e24344877d0dfe228c3c287650f061b5c2ca845d05ae1f043d58227018624e405d8b99023e04942ff831902ba104405e40a7904220fc41e88a90f221c6c3938913186e27241158371073a2b4a00ac56100620052006c00f001a001c41c80a7016613241168836816720e417f881e814f20e41548814814b13d4170400d80aa15842a9855102f605cc053838d00560e0c03680a51612003415d40a5813e001c02a85610aa2029c007801b0fd2029441c87fb0b121774214841f18c20f2c24d89c4814f003c0d88c34814b1fa40d788390ff620dc16487c1044e1db204fc0070ac2013404f8055001e154c2a8838d070607dc02d818115de00e40d8409f800e0134022c56100aa003c00ac5530aa21d141c6838300b5001e2b08015001e001c04f87d7106e0ebc40880451069027e0b285b90e8a15441fc858c80d30f1c40640078ac2198439d8006802b158403180150562027200ac56103e6093c180801500c615541348297185609bc0288371014a102c07681ca802b15840f9824f01a6055406280ed0ac2018c052840b075e309c3f4823f185601a41688a1f013e08243c887930f2a1e5c45186e30e4e1d943a186890df602cc00a84bf033e089c3dd4015943e143409481a3002a1e92052c1650b7206042a881b1071a0e0c01c8aef00b5028e24b800e80a71a5412e80530cf9019e0338c2480f7095c1dd407789360a5c4f8840f05c60aac5a48c25057e0bdc09c807700f62bf202dc5890b1a10941f34007800e086424d80070146110c224863b0112016c0078c9d06720e0402887fb107207fc0d5826304ca2fb40158095037a31cc63f821302a1025650985f280b7022441b80890936001c05184430c76016c2ee8c2710721fec5878587103a31a43e081b115b20f240cc846b0fad016e051842f00b61fd43dd82e1044e1d9a02dc0a3085e016c40087c7044e025202dc49b000e028c22184490c7609f402d87d7053611ac05284f515ea1e44393829b0f561c2c40840a58112126c1c781ab0f5600ac27a8af508c6020c3c882610e4e093424687e9073a) (ReplayFast.packedGroup 6 0x1f5c05a804903a21fa2024c7d705720c2c5d4877d109e1fec0248aa5134211f4314863106b501265d4877d0c860b7c62287910dc6213c6138b930e7a09140e78091093220dc23e8a7b009631fc0c3827b100e0edc412843d010e1032011c03d003a048c0b881e502f605dc009800f004615245e38389009621c423e87e90c520894635403d80260074007803d0092048c0118549178e0e441c4802b10822a7c06380c108fa05b43f486290c6231ac105818b065e167a024c01d002600f4007809d0b2201245e38391073600ac31486310932031c039808d92fa02ca039c7e9063a02d45f7859f06422f043eb40498b220074009803d001e0274240847b00a218a43168631093215543668aa509ca27e425d8a770076100c1f4811b021e0294005804906aa1fa461580a118b6058c624879706561a240c1403d801e00f403984bb178e100c6534073801e0e6c31686310dca01bc62e84810b2e012c0598a0d096901be1c8854f160900f6007812302e6008c2a48bc707122a7c1d2402396821542009c01d001e004c091802305e2294405983df005600f40398173017e2a7c12884b6807b003c00e80130046294405983df05e2048c04d802b02fa2f9c0eb80c7082e2852011c01d0026048c0bb817b03be05c40f5885d18362f9a00ec08d003a00f42f580b3011a007401e89d90b0a008c065887f0581008e00e803d11a602342f58023005211442db800f0fd211ec314862d0c62187411a81e503ce09a435b4023811a007401e89d90bba008c0078aa907be234c2c280f9005631740378bd101321f5a01ec01d011a003c01e80f3016612d42c38cd301de088a079c01d011a03cc5e7800f007a1fa418e80231526234c07c847b18ba01bc314862d0d6e1b3430980fd09ca164405089eb045d03ce2db875b0b122a4c0ee86190c4e185a01ec00f007a2f3c06384bb007e03cc07c401d904a008c41c8c8f09da2f8c046800f105a043400e8b970f221e3c45185fd115e00b41b886430586120423d8499022a312200ec56715c6053c14e8239025a0e8c00e8900821b20b408687e9191e13b4007811f0ff62e5c18b87910f1e08bc3a585fd115e0b0c41a8371007e120423d863109322d0c552411f991e13b45f1811f0cae194c18581210f06190c16182b9169227c43eb818f106904863a5854102aa27c43e081610fad047e6478be3001e1e443c7874b0bfa22bc2a083710c860554240847b058627c424c8115954a00fa086c82d191e13b447a86b716ce1e443c787fb0e9622bc14b8b43106902360118825011a008c412880709da003c08684990f560c5404187fb02261fa447a831d09161e443c787930f2a20dc1d086e3115e1d943a1843d107220b45bf84cd024208042b84113801e044c01483df0976075c63780b313f6109c204888d0902212c0254113994a0c94193803b19ca0f8c5dc410d8046003c23d82ad11a62ee2011c00f005e0274011862908f6234c63784bb0b820e6a023c2f3008d040e0c8802a81fb06a4571829d047217b424a83a281f3120423e849511a503be0058af68137026c0bb816d04a212cc0158c33130503b60f581e505da0ae4192813a80cb016c2c489d900ca06141fa4037806e2762073c55b0ba60e92071cbed18e603860898c0b0571036e00b87710111034e3f480d30f661edc00084d481a71f5c3fd819912d901562158504806f127c00f866b005e177401b812f01b6034c31780550a4903763eb87c101fa20e202ac49f003e0bf409784e50a02046c08c811501560684615865d0f221b5c66e805507f5034e097866b093e02c4069863a81b704bc335849f05360c3c05880d38c0a046429440d1840625cc5534067899211742d080d70c821df445186ff1276019a064c1370f1d031608d85048117003c248866101b9013e335800f06721244227877f009e03bc04586f0817f2a7c4c140a794e6021417d40998fd2214c3c8878f0dc600040bf40818cd20ba203ec6610c9901960648c5280b3004c21c81bf057d011e063803e8083154c0b68177077500b63a3877d0a82190c0aa82c30481009e2b582a103f2006403281690055008e15b897e80031b5416782470082000424884e30002008c3378041004e124437688af059e09f431d802d063a31540d78b4f13e616442c68589193a0564219402d892219bc13e863b071e158c00f82fd0009008e01380410002124401186d5115e094c3ff8b4f0b4216443fc8a7b005a02dc2b1855302c605b4086402d84a622640aa85530ac60692013c0230ff6000402082cf048e1b542488ae30256001412d80510671001612981ad05061e62000c04100461b54167805900021fdc0028823004e25e414087bd0ace04b409f402782aa058406987bc800b016401180010fee010437686d5059e156c1c7812d10061e9c4cc831d01060a0c62a89e111320b3418f81430dce0554358872901a62b7c1cf87bd0cfa004435c80f90131000602c804100461bb445782cf0c7a091c4e88b4f0c8a16441fe80010a6e009c0aa81d90ab2100434c86c5000a065c069816705ca050c2788bc6804f016400088af059e2d3c2c8804100461b54123825f00a20e3c24083910ff6156c336867904720012000c8af059e19145a783fd13a201642fb86ed048e323c2b7800116020c7454a4001915e2d3c647856f059e))) (q (ReplayFast.packedGroup 6 0x16004849108fa0144009800502561fea002c009092211f402880130ff6124423e8aa50012014400d8ae30fae00143d5808300461cac56f4023848a1b74374825b04ee0fdc161830b05761fa200dc0011039004e01781ff10710026248800900261fec18b801b0fae091413f847d00a2095441c401b801200041e68b970f221c9c37187fb04860c443d54019841a00aa009c013092211f433081cd0c92193407d814c80271244009847d0cc219340fa86488027002400080130ac6088402085910062309c60180768027002400080190026002400084910356090c23e8bb1047e00a45d5817b071201bc585826917da1fa461581e1038e093402d8187184e01c200cc00900021244315862f003206ac18780f5184e003a00cc00100271f5c41c8c690ff61f0440e819915b100260008009052e0a7414f8013103a1eac0078c6b0106177461387e906fe01ec1858a1a8027002414e87c10012042c14b87d704fa0a7c3d58083048a000441b8839105a20742d0816108c6092c1a085310a5e0b7c16e80130e4a2b7a009c1610e9222bc36a899500a50026000810b00260f340048c8d0f221e3c3a58019008620e43e0882d106a325c50287d68033004c004810b0abe1244337863b00020f3464688a30f1e2f8c23685070ada20e44168835005a08a43eb40138012309c248866f0c7600041c78563003e0bf4007c81d08321eaa004c009032e1244337863b001e15b46638001021619bc24880130ef22c8c02a87eb08f5004e23d826d0fd5003e0048197000212441c7801f05fa20741e687ab020e020c56f8431070e1c9c3f485dd0f22137403d40098f821244337863b0002042c310856310720f3441b882d00121774591865300aa1e4c3b28521085e15c2004c2ad193900060078001067232742488009178e31cc06580130b220e6c0f781ed03c60ae400c835314f60b4c0258bcb02a5006664e8371019a084c63f8c1316d61394192819c8027003c0008c9d00122f1c1b884910672022c0ac82d300320334009808911a612d42728b9710721e4464785fc803303ac53d8bb1030a012a009c009001e000464e8371019a1dda004c00f00020ce40288c9d0026006400480230fae09140138c6f0036234c3f480430ff609fc56e82c501a9009e00c800100260abc0078491193a022c20485db03de009c2f9857f042e326c62040278002004c0458019001e327420485db03d207bc2c8800900461f5c19c805109220ab43c68043004e2a9425b803f09ca03fa011c00f092232740d58299004610246658b0480470a6400784910356004c1578339011605641788c6f05de2fb41ef816b07822c2c04a8304801300640008013055e003c2488c9d0672022c01181ab092600241788c6f17da0f7c015816f012a06f2004c409005607bc0f6826904fa0a5c00440238032000400982af001e327419c808b0fae02dc3f484eb007607145e8801b081200ac0f7805919361c7410b877880370abc00784eb00760714009833901160bc46378c0112b202ec2c483df0342029404a804a8033000400982af001e327419c807906a60e44020812302661d1405285890be625644174013801e124464e801300f20d4c53d839108020104099874500c9004e00784910026005c2b3818d009e0a643864013801e124464e801303f2036c01b88c28027003c64e82af12e2124400d835d0e1a234c0d58aa913b22842000c01300020064051801d904a05d43fd40198002003c0098495118a007400c8039004630ac05786de8073006400080130072209433987fb136a05d201cc00f0026000400c87d70ad603a419087fb092a0096522836c803300040078013092a231400e838f08fa014400c8023185629d407287908047011c08140198fae20e41b687fa8003003c0098495118a00741c780a90046000435b87e905ce11f4089803f154a159409640018152003c009838f003a03f441284ed092a008c3eb856b08f611f408987750fd230fc1f1831d0f221e3c0a586e30002006460f4023801e004c24a88c50526003c009838f104a028c3d5801d004a1fa401187910dc6317c14487c0804b003c24a8297157a02a41c78112804713b453a8c3f12560c2c4f885dd1692236200ec00f0026125400e80250046004c012800f092a08cc014847b08fa2f1c1c08c7300962c240dd816f01c100960078013003a159424a8233004a03a43b886b70fd200e4046847a807315940078495007211140368193040e227c01e83c5070221c40dd8b6f18fd00f622283a7085221c430b81ed18fd0096009801d0aca003c24a8233004a00a401e82370cda2b8c00d86b70fd20b9c05e813d022e00ec222805f0c3500f60078013071e0a3c6478be3092a00f43c1877d0e96228c5cb84e517aa2ac4084403d8c860b0c624811508f9008e14b8abc803b0a3c04e800f00260e3c41284ed191a1e3c45787910dae1d2c2e8855f00d61254119802917c600743eb8be7054e190c12282e708f611f401f837100ea0e040288aa500960a7c0dd863b04220d2c0f8815504ba151414087be803b003c24a82330052028c3d583150ff60a5c44a826b04d205bc23d838117d9004e007801d0026027401e80230b22171c0f781e303da07a441c804904d209bc31782970a220e240714049984e1f5c02482bf0fd2214c000878e8093) (q (ReplayFast.packedGroup 6 0x2e0028007000600043c788af0456191416187e905a21cb450f84ad095602d41f982bb08c20cb407b8bbf0f221c9c042870710210026002801d0007001c41c80030036118c0008005143e20942618a8b0fd2002455f894a80130014412801b09860024236800308c60cc40008007143e1eac24c800b100e0e3c3b8882d106e16844b080d709a617741e78587041a1de2005c4c300161c9439388af0e821e4432282b501bd002e12284c30016118c26b84fb15ae069c006878f0f2a22bc3a189d1056a28fc531400d810a09144678203001a09c435086d70d5219f40a2873504ba0b7c03040098006006c2318245066200040038005143e08ac00488251022201c0058949014e099c02e894512860ddc0498361119e264c101800d0dae1c9c27d8ad70d42218c138867d05ba051412c400d8e820342004c0050002001c11580030036118c1298a1f00121dc40348a8b0089002e2318b170e5e1a8c19187250e7e1e3c10780d080130ebc0028001000e08ac001801b08c6091450f8837001214dc2d08811104a051c06b887512ca015c5074009800a001c000822b0006006c23182450662287c4128811105a024c4a48561191a099c0188b308007000440e8007000a118c3eb883900060024412820f057900260028001143e1c94393872d0f2230fc41282e31575000e0038839000a118c1988001143e08ac001800b1295000e00280070fae000c000822b1072118c1988a1f106e209400c881104ce1c9c239830900a2002461282e301e1002639688af0456259c3208645095a12ac2d485a701b20d8c20a80b880070014412866d052e118c0008007000a287c41c84c30006002439f878f0a1a233c61f811d049100262ee80071072130c14b8001000a287c457872d001212ac41a85771222040441688110436039a001c5f7001e194c04882430f1e000c4084009898600040028a1f115e1cb41394007800e09343f48063181d001e0008005143e001c5cb879100120b44351802f000a000441b82d1143e2e5c3ca87430f1e1cb43c88727104a207440887fb0e0e12fc0cd80851282030a004c0070002001450f8b970f221b8c004806304860e5a004c00718d200040028a1f172e1e4408387970d121e3c41287d70d461c9c37186d7000a000450f8009103a1fec5a6835f0292021433a83651391002614889e108da1cb413a82770292021c04287fb0d4e0754004869100c2096c162881d09820d9c1f8400985aa049a003c001020e0024331802f000e28ac61340098cc60c7417487e8800f00040028a1f0fda2dc2002c001000a0b440038009005e216c39d8c2717c6003400883cd16e100460048007063a02043f4400d801200bc0028007001a010c00a8c0e801b001c004873b10b62f8c0178c270cde000400282d11546086406782f9058616443f48c0f063a18945b886dd09ca1a7c3eb85e70af206ca005c727002500260048001000e19bc002881d102220e414a8c0f0fae25243d5849f0686002c3e08621002e158c403883712ea20b2005c281032e2074408829512921eac09c829f093e0f3416880a700161c5c39088e50dfe1b7456f89c9095601fc2bd80b100a2007c12e83af02ae289a005c19706860a7c14a883910220f3440e866f05a22b34238805106e20b2c13c801f050e05e441b8067105900260038001000a0b44004800d0022007c005802110621c94452881d10721f043d58acd086201442f487e8804300041e64019903a20e414a80128017002c00340138e621e0c3c884ad095627fc1594011801a0014003800900020b4411083cd100e20e414a882d06f2250c38b871b11ca1e0c418809f03f9003600288108017127c17e4009852e010c572804c800f002400080050ff631a400887ab01b620dc0038661136a00343e0882d001604143eb84371069001e000881d102220dc56c878f115e20e404f8a8d105a1f5c1108006802300041f2881c80130004004881d18d20f943d540098012005c41b82a100020014168881d100e20443fd8c6900660dfc56c807f010e1e443cb871b0d120044416856304420ea43eb8a8d10710046408881d093e0de44a18475052a131c265805100fa117c05682c30675002624f8091000a0004004829b002217dc0178839103a204463480c915b1004641b801f103a0f343fd8c690f820a14113837f172e01fc3cb80b10d12047419e4009800a000400488370fae004440e88110ff631a43e08a8d004220e42ab87e8802320b4005c2d1079a20443fd81890f810026017800901ba20b2004c02f003e0014000855b0012223c44884010aa616440058c2b002220e2005c135005e127c0028001001602ac1d9860900da0312005c00b046200d44e98110802331241834009893e19ac2ad863b04fa000401780050e8a00242c885c50022029402889b3057e303c41c8c490f020f82004c55b0cd600142a8800903ca11540be844d00160e4a008c49f0cd6007c2e985c7026a05f4055808f02321492004c66b0ab623543a2802f000a154430a83930bba00dc005817d01da034c41c400580020014249881d0f56020c0048c6906fd0026004800500261f0424987ab0512020c000881d09220bbc00c8565184a201c0288011012e2b7a00cc491035600243358001112a0bd410f823d003204c41a7855d0a09004e2b382990319) (ReplayFast.packedGroup 2 0xe20e4002882500061fec475878f115e002c006800109861dca000c00d0012126400080250fa100361218008801723ac3c788af0f221c6c0048005000e000450f822b16ca2de4322890f05860b6416d800b0fa2202c14d8cbd04d5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1473396 : (runProg 6 (evenMask 217) (s1473396,get4 s1473396 0) p1473396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h51 h52 h58 h59 h61 h64 h105 h110 h115 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u124 := (R (R (R Z4155 u51 51) u60 60) u115 115)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z4071 u51 51) u91 91) u115 115)
  have u43 := (R (R (R Z4126 u51 51) u107 107) u115 115)
  have u63 := (R (R (R Z4157 u51 51) u115 115) u127 127)
  have good : Claims4 f s1473396 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4100,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R (R Z2884 u52 52) u64 64)⟩,⟨(R u43 Z478 43),(R u27 Z1377 27),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3331⟩,⟨(R u7 Z697 7),Z1526,Z2412,Z3632⟩,⟨(R Z895 u66 66),Z1721,Z2730,Z3875⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4138,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1172,(R u71 Z1997 71),(R u57 Z2927 57)⟩,⟨Z566,(R u124 Z1421 124),(R u124 Z2269 124),Z3385⟩,⟨Z746,(R u63 Z1550 63),(R Z2482 u110 110),Z3715⟩,⟨Z994,(R u43 Z1751 43),Z2764,Z4020⟩⟩,⟨⟨(R u1 Z373 1),(R Z1214 u72 72),(R Z2034 u8 8),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z610,(R (R Z1480 u89 89) u125 125),Z2331,Z3475⟩,⟨(R u1 Z795 1),Z1614,(R (R Z2563 u52 52) u58 58),Z3760⟩,⟨Z1041,Z1841,Z2788,(R (R Z4042 u51 51) u115 115)⟩⟩,⟨⟨(R Z443 u2 2),(R Z1295 u58 58),(R u57 Z2074 57),(R u124 Z3302 124)⟩,⟨(R u6 Z648 6),Z1502,Z2353,Z3574⟩,⟨Z860,(R u1 Z1650 1),(R u124 Z2687 124),Z3827⟩,⟨(R u70 Z1091 70),Z1889,(R u63 Z2814 63),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1144 71),(R u70 Z1950 70),Z2899⟩,⟨Z501,(R u27 Z1383 27),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3339⟩,⟨(R u71 Z714 71),Z1533,Z2450,Z3654⟩,⟨(R u27 Z900 27),Z1727,(R (R Z2748 u113 113) u125 125),Z3879⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4143,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1191,(R u71 Z2003 71),(R u124 (R u123 Z3084 123) 124)⟩,⟨Z574,Z1431,Z2283,Z3415⟩,⟨Z758,(R (R Z1582 u91 91) u127 127),Z2486,Z3722⟩,⟨Z1001,(R (R (R Z1796 u67 67) u107 107) u115 115),Z2768,Z4025⟩⟩,⟨⟨(R u65 Z396 65),(R u57 Z1225 57),Z2048,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z619,Z1485,Z2335,Z3510⟩,⟨(R u1 Z808 1),Z1621,Z2579,Z3776⟩,⟨(R Z1051 u69 69),Z1849,Z2793,Z4049⟩⟩,⟨⟨Z454,(R (R Z1317 u89 89) u122 122),(R u57 Z2081 57),Z3306⟩,⟨(R u70 Z661 70),Z1511,(R u63 Z2385 63),Z3579⟩,⟨Z872,(R u65 Z1670 65),Z2692,Z3833⟩,⟨(R u70 Z1099 70),(R Z1901 u69 69),(R Z2829 u51 51),(R (R Z4084 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4117 u51 51) u115 115),Z161,Z161⟩,(R u71 Z1152 71),(R u7 Z1967 7),Z2905⟩,⟨Z527,Z1392,(R u124 Z2261 124),Z3372⟩,⟨(R u71 Z723 71),Z1537,(R (R Z2460 u44 44) u64 64),Z3666⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1736,Z2753,Z3883⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4149,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1198,Z2016,(R u124 (R u123 Z3088 123) 124)⟩,⟨Z578,(R Z1454 u61 61),(R Z2302 u61 61),Z3437⟩,⟨Z775,Z1587,(R u57 Z2497 57),Z3737⟩,⟨Z1013,Z1800,Z2780,Z4030⟩⟩,⟨⟨Z421,(R u57 (R u27 Z1232 27) 57),(R Z2059 u72 72),(R u63 Z3231 63)⟩,⟨(R Z628 u69 69),Z1490,Z2340,Z3524⟩,⟨(R u65 Z830 65),Z1634,(R (R Z2588 u113 113) u122 122),Z3783⟩,⟨(R u6 Z1063 6),Z1860,Z2800,Z4054⟩⟩,⟨⟨Z463,(R u27 Z1328 27),(R (R Z2138 u44 44) u58 58),Z3310⟩,⟨(R u70 Z673 70),Z1516,(R u63 Z2390 63),Z3596⟩,⟨Z878,Z1693,Z2704,Z3840⟩,⟨Z1105,(R u6 Z1914 6),(R (R Z2854 u115 115) u127 127),Z4090⟩⟩⟩,⟨⟨⟨⟨Z187,Z4132,Z187,Z187⟩,Z1158,(R u7 Z1978 7),Z2909⟩,⟨(R Z552 u44 44),(R u124 Z1416 124),(R u124 Z2265 124),Z3378⟩,⟨(R u71 Z730 71),(R u63 Z1543 63),Z2470,Z3708⟩,⟨Z952,(R Z1744 u66 66),Z2758,Z4015⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4156 u51 51) u115 115),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1207,Z2023,(R u124 Z3098 124)⟩,⟨Z596,(R (R Z1476 u89 89) u125 125),(R (R Z2326 u110 110) u125 125),Z3445⟩,⟨Z784,(R Z1610 u64 64),Z2547,Z3749⟩,⟨Z1032,Z1835,Z2784,Z4037⟩⟩,⟨⟨Z433,(R Z1291 u58 58),(R Z2063 u72 72),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R u6 Z641 6),Z1496,Z2345,Z3568⟩,⟨Z849,Z1638,(R Z2593 u122 122),Z3817⟩,⟨(R u6 Z1076 6),Z1880,Z2804,Z4058⟩⟩,⟨⟨(R Z471 u66 66),(R (R u27 Z1346 27) u59 59),(R (R Z2143 u44 44) u58 58),Z3319⟩,⟨(R u7 Z688 7),Z1520,(R u63 Z2398 63),Z3615⟩,⟨Z886,Z1707,Z2713,Z3866⟩,⟨(R u7 Z1122 7),(R u6 Z1923 6),Z2862,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4105,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1130 7),(R u70 Z1941 70),(R (R Z2885 u52 52) u64 64)⟩,⟨(R u43 (R u27 Z484 27) 43),(R u27 Z1378 27),(R (R Z2169 u110 110) u122 122),Z3333⟩,⟨(R u7 Z700 7),Z1528,(R (R Z2433 u107 107) u127 127),Z3641⟩,⟨(R Z896 u66 66),Z1722,Z2736,Z3876⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4140,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1174,(R u71 Z1999 71),(R u57 Z2928 57)⟩,⟨Z567,(R Z1422 u91 91),(R Z2271 u107 107),Z3386⟩,⟨Z749,(R u63 (R u27 Z1553 27) 63),(R Z2483 u110 110),Z3716⟩,⟨Z996,(R u43 Z1757 43),Z2765,Z4021⟩⟩,⟨⟨(R u1 Z376 1),(R Z1215 u72 72),Z2042,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z612,Z1481,Z2332,Z3491⟩,⟨(R u1 Z798 1),Z1616,(R (R Z2565 u52 52) u58 58),Z3762⟩,⟨Z1043,Z1842,Z2790,Z4043⟩⟩,⟨⟨Z450,Z1307,(R u57 (R u43 Z2076 43) 57),(R u124 Z3303 124)⟩,⟨(R u6 Z650 6),Z1508,Z2354,Z3575⟩,⟨Z863,(R u1 Z1653 1),(R u124 Z2688 124),Z3828⟩,⟨(R u70 Z1093 70),Z1892,(R u63 Z2815 63),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1146 71),(R Z1952 u110 110),Z2901⟩,⟨(R (R Z521 u67 67) u91 91),Z1386,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3341⟩,⟨(R u71 Z717 71),Z1534,(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨(R u27 Z903 27),Z1730,(R Z2750 u125 125),Z3880⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4145,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1193,(R u71 Z2004 71),(R u124 (R u123 Z3085 123) 124)⟩,⟨Z575,(R Z1450 u61 61),(R Z2297 u61 61),Z3417⟩,⟨(R Z760 u8 8),(R (R Z1583 u91 91) u127 127),(R Z2487 u110 110),Z3724⟩,⟨Z1002,(R (R (R Z1797 u67 67) u107 107) u115 115),Z2770,(R (R Z4026 u51 51) u115 115)⟩⟩,⟨⟨(R u65 Z399 65),(R u57 Z1226 57),Z2049,(R (R Z3206 u122 122) u125 125)⟩,⟨Z622,Z1486,Z2336,Z3517⟩,⟨(R u1 Z811 1),Z1622,Z2580,Z3778⟩,⟨(R Z1053 u69 69),Z1850,Z2794,Z4050⟩⟩,⟨⟨Z457,(R (R Z1318 u89 89) u122 122),(R u57 Z2083 57),(R u124 Z3307 124)⟩,⟨(R u70 Z664 70),Z1512,(R u43 Z2387 43),Z3589⟩,⟨Z873,(R u65 Z1673 65),(R u124 Z2693 124),Z3835⟩,⟨(R u70 Z1100 70),Z1905,Z2835,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4118,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2906⟩,⟨Z528,Z1412,Z2262,Z3373⟩,⟨(R u71 Z726 71),(R u63 Z1538 63),Z2466,Z3689⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R Z1741 u66 66),Z2754,Z3884⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4151,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1200,Z2017,(R u124 Z3095 124)⟩,⟨Z579,Z1457,Z2317,Z3439⟩,⟨Z777,Z1595,(R u57 Z2505 57),Z3739⟩,⟨Z1019,Z1803,Z2781,Z4032⟩⟩,⟨⟨Z424,Z1269,(R Z2060 u72 72),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z633,Z1492,Z2341,Z3563⟩,⟨(R (R Z840 u89 89) u113 113),Z1635,(R (R Z2589 u113 113) u122 122),Z3801⟩,⟨(R u6 Z1067 6),Z1866,Z2801,Z4055⟩⟩,⟨⟨Z466,(R u27 Z1334 27),(R (R Z2140 u44 44) u58 58),(R Z3314 u127 127)⟩,⟨(R u70 Z676 70),Z1517,(R u63 Z2392 63),Z3602⟩,⟨Z880,Z1695,Z2706,Z3841⟩,⟨Z1110,(R u6 Z1915 6),(R (R Z2857 u115 115) u127 127),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4133,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1163,(R u71 Z1988 71),Z2910⟩,⟨(R Z553 u44 44),(R u124 Z1417 124),(R u124 Z2266 124),Z3380⟩,⟨(R u71 Z732 71),(R u63 Z1544 63),Z2471,Z3710⟩,⟨Z972,(R Z1745 u66 66),Z2760,Z4016⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4158,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1210 u72 72),Z2025,(R u124 (R Z3104 u122 122) 124)⟩,⟨Z599,(R (R Z1477 u89 89) u125 125),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3446⟩,⟨(R Z786 u72 72),(R Z1611 u64 64),Z2548,Z3756⟩,⟨Z1035,Z1836,Z2785,Z4039⟩⟩,⟨⟨Z437,(R Z1292 u58 58),(R u57 (R u43 Z2067 43) 57),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u6 Z642 6),Z1497,Z2346,Z3569⟩,⟨Z854,Z1639,(R u124 Z2684 124),Z3823⟩,⟨(R u6 Z1077 6),Z1883,Z2805,Z4059⟩⟩,⟨⟨(R Z472 u66 66),(R (R u27 Z1348 27) u59 59),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3320⟩,⟨(R u7 Z691 7),Z1522,(R u63 (R u43 Z2399 43) 63),Z3616⟩,⟨Z889,Z1710,(R Z2721 u61 61),Z3868⟩,⟨(R u7 Z1124 7),(R u6 Z1924 6),(R (R Z2880 u52 52) u64 64),(R (R Z4096 u51 51) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4106,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1139 71),(R u70 Z1944 70),Z2891⟩,⟨(R u43 (R u27 Z490 27) 43),(R u27 Z1380 27),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3335⟩,⟨(R u7 Z701 7),Z1531,(R (R Z2434 u107 107) u127 127),Z3642⟩,⟨(R Z897 u66 66),Z1724,Z2742,Z3877⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4141 u51 51) u115 115),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1178,(R u71 Z2000 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z569,Z1428,Z2276,Z3388⟩,⟨Z751,Z1562,(R Z2484 u110 110),Z3718⟩,⟨Z999,(R (R Z1769 u3 3) u51 51),Z2766,Z4023⟩⟩,⟨⟨(R u1 Z379 1),(R u57 (R u27 Z1220 27) 57),Z2043,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z613,Z1482,Z2333,Z3495⟩,⟨(R u1 Z802 1),Z1617,(R Z2566 u58 58),Z3763⟩,⟨Z1045,Z1846,Z2791,Z4044⟩⟩,⟨⟨Z451,Z1309,(R u57 (R u43 Z2078 43) 57),Z3304⟩,⟨(R u6 Z651 6),Z1509,Z2382,Z3577⟩,⟨(R Z866 u2 2),(R u1 Z1656 1),(R u124 Z2690 124),Z3829⟩,⟨(R u70 Z1095 70),Z1895,(R u63 Z2820 63),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4115,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1148 71),(R u7 Z1962 7),Z2902⟩,⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z1387,(R (R u43 Z2196 43) u59 59),Z3351⟩,⟨(R u71 Z720 71),(R u27 Z1535 27),(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨(R u27 Z909 27),Z1731,(R (R Z2751 u113 113) u125 125),Z3881⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4147 u51 51) u115 115),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1194,Z2005,(R u124 (R u123 Z3086 123) 124)⟩,⟨Z576,(R Z1451 u61 61),(R Z2299 u61 61),Z3420⟩,⟨Z768,(R (R Z1585 u91 91) u127 127),(R u57 Z2493 57),Z3733⟩,⟨Z1003,(R (R (R Z1798 u67 67) u107 107) u115 115),Z2771,Z4027⟩⟩,⟨⟨(R u65 Z405 65),(R u57 (R u27 Z1229 27) 57),Z2051,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z625,Z1487,Z2337,Z3519⟩,⟨(R u65 Z821 65),Z1625,Z2583,Z3780⟩,⟨(R Z1055 u69 69),Z1851,Z2796,Z4051⟩⟩,⟨⟨Z459,(R (R Z1319 u89 89) u122 122),Z2117,(R u124 Z3308 124)⟩,⟨(R u70 Z667 70),Z1513,(R u63 (R u43 Z2388 43) 63),Z3591⟩,⟨Z875,(R u65 Z1679 65),(R Z2696 u115 115),Z3837⟩,⟨(R u70 Z1102 70),(R u6 Z1909 6),Z2836,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4119,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2907⟩,⟨(R Z550 u44 44),Z1413,(R u124 Z2263 124),Z3375⟩,⟨(R u71 Z727 71),(R u27 Z1540 27),Z2468,Z3690⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),(R Z1742 u66 66),Z2755,Z3885⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4153 u51 51) u115 115),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,Z2019,(R u124 Z3096 124)⟩,⟨Z580,Z1462,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3441⟩,⟨Z778,Z1601,(R u57 Z2506 57),Z3743⟩,⟨Z1022,(R (R Z1825 u44 44) u52 52),Z2782,Z4034⟩⟩,⟨⟨Z425,Z1274,(R Z2061 u72 72),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u6 Z635 6),Z1493,Z2342,Z3564⟩,⟨Z845,Z1636,(R (R Z2591 u113 113) u122 122),Z3803⟩,⟨(R u6 Z1069 6),Z1869,Z2802,Z4056⟩⟩,⟨⟨(R Z468 u66 66),(R (R u27 Z1344 27) u59 59),(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨(R Z682 u110 110),Z1518,(R u63 (R u43 Z2394 43) 63),Z3613⟩,⟨Z882,Z1701,Z2707,Z3854⟩,⟨(R u7 Z1113 7),(R u6 Z1918 6),(R (R Z2858 u115 115) u127 127),Z4093⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4134 u51 51) u115 115),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1168,(R u71 Z1993 71),Z2911⟩,⟨Z555,(R u124 Z1419 124),Z2267,Z3382⟩,⟨Z739,(R u63 (R u27 Z1547 27) 63),Z2479,Z3712⟩,⟨(R Z976 u52 52),Z1746,Z2761,Z4018⟩⟩,⟨⟨⟨Z368,Z4160,Z368,Z368⟩,(R Z1212 u72 72),Z2028,Z3158⟩,⟨(R Z601 u5 5),(R Z1478 u125 125),(R (R Z2328 u105 105) u125 125),Z3469⟩,⟨(R Z787 u72 72),(R Z1612 u64 64),Z2551,Z3758⟩,⟨Z1037,Z1837,Z2786,Z4040⟩⟩,⟨⟨Z440,(R Z1293 u58 58),(R u57 Z2070 57),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u6 Z644 6),Z1499,Z2348,Z3570⟩,⟨Z856,Z1640,Z2685,Z3824⟩,⟨(R u70 Z1086 70),Z1884,Z2806,Z4061⟩⟩,⟨⟨(R Z473 u66 66),Z1375,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3321⟩,⟨(R u7 Z694 7),Z1523,(R u63 (R u43 Z2401 43) 63),Z3619⟩,⟨(R Z892 u66 66),(R Z1716 u2 2),(R Z2722 u61 61),Z3873⟩,⟨(R u7 Z1126 7),(R u6 Z1925 6),(R (R Z2881 u52 52) u64 64),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4107 u51 51) u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1142 71),(R u70 Z1947 70),Z2897⟩,⟨(R u43 (R u27 Z493 27) 43),(R u27 Z1381 27),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3337⟩,⟨(R u7 Z703 7),Z1532,Z2435,Z3651⟩,⟨Z898,Z1725,(R (R Z2747 u113 113) u125 125),Z3878⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4142,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1181,(R u71 Z2002 71),(R u124 (R u123 Z3083 123) 124)⟩,⟨Z570,Z1430,Z2280,Z3412⟩,⟨Z755,Z1563,(R Z2485 u110 110),Z3719⟩,⟨Z1000,Z1773,Z2767,Z4024⟩⟩,⟨⟨(R u1 Z386 1),(R u57 Z1223 57),Z2045,(R (R Z3183 u58 58) u61 61)⟩,⟨Z616,Z1483,Z2334,Z3508⟩,⟨(R u1 Z806 1),Z1618,(R (R Z2567 u52 52) u58 58),Z3775⟩,⟨Z1048,Z1847,Z2792,Z4046⟩⟩,⟨⟨Z453,Z1312,(R u57 (R u43 Z2080 43) 57),Z3305⟩,⟨(R u6 Z653 6),Z1510,(R u43 Z2383 43),Z3578⟩,⟨(R Z868 u2 2),(R u1 Z1659 1),(R u124 Z2691 124),Z3830⟩,⟨(R u70 Z1097 70),(R Z1900 u69 69),(R u63 Z2821 63),Z4083⟩⟩⟩,⟨⟨⟨⟨Z141,Z4116,Z141,Z141⟩,(R u71 Z1150 71),(R u7 Z1965 7),Z2904⟩,⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z1389,Z2260,Z3352⟩,⟨(R u71 Z721 71),Z1536,(R Z2459 u64 64),Z3663⟩,⟨Z925,Z1733,(R (R Z2752 u113 113) u125 125),Z3882⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4148,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1196,Z2011,(R u124 (R u123 Z3087 123) 124)⟩,⟨Z577,(R Z1453 u61 61),(R Z2301 u61 61),Z3434⟩,⟨Z772,(R (R Z1586 u91 91) u127 127),(R u57 Z2496 57),Z3735⟩,⟨Z1004,Z1799,Z2776,Z4028⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u57 (R u27 Z1231 27) 57),Z2054,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R Z627 u69 69),Z1488,Z2339,Z3522⟩,⟨(R u65 Z824 65),Z1627,Z2586,Z3782⟩,⟨Z1057,Z1852,Z2797,Z4052⟩⟩,⟨⟨Z460,(R (R Z1320 u89 89) u122 122),Z2124,(R u124 Z3309 124)⟩,⟨(R u70 Z670 70),Z1514,(R u43 Z2389 43),Z3593⟩,⟨Z876,(R (R Z1687 u105 105) u113 113),Z2700,Z3839⟩,⟨(R u70 Z1103 70),(R u6 Z1912 6),(R (R Z2853 u115 115) u127 127),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4121,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1156 71),(R u7 Z1977 7),Z2908⟩,⟨(R Z551 u44 44),(R u124 Z1414 124),Z2264,Z3376⟩,⟨(R u71 Z729 71),(R u63 (R u27 Z1541 27) 63),Z2469,Z3707⟩,⟨Z951,(R Z1743 u66 66),Z2756,Z3886⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4154 u51 51) u115 115),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1204,Z2022,(R u124 Z3097 124)⟩,⟨Z590,Z1468,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3443⟩,⟨Z781,(R Z1609 u64 64),Z2541,Z3746⟩,⟨(R Z1027 u5 5),Z1828,Z2783,Z4035⟩⟩,⟨⟨Z431,Z1275,(R Z2062 u72 72),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u6 Z638 6),Z1494,Z2343,Z3566⟩,⟨Z847,Z1637,(R (R Z2592 u113 113) u122 122),Z3816⟩,⟨(R u6 Z1073 6),(R Z1875 u5 5),Z2803,(R (R Z4057 u51 51) u115 115)⟩⟩,⟨⟨(R Z469 u66 66),(R (R u27 Z1345 27) u59 59),(R Z2142 u58 58),Z3318⟩,⟨Z686,Z1519,(R u63 Z2396 63),Z3614⟩,⟨Z884,Z1704,Z2712,Z3861⟩,⟨(R u7 Z1120 7),(R u6 Z1921 6),Z2859,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4136,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1170,(R u71 Z1994 71),(R u57 Z2926 57)⟩,⟨Z556,(R u124 Z1420 124),(R u124 Z2268 124),Z3384⟩,⟨Z745,(R u63 Z1549 63),Z2481,Z3713⟩,⟨(R Z977 u52 52),(R u43 Z1748 43),Z2762,Z4019⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4163,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1213 u72 72),(R Z2033 u8 8),Z3178⟩,⟨(R Z602 u5 5),(R (R Z1479 u89 89) u125 125),Z2330,Z3472⟩,⟨(R Z789 u72 72),(R Z1613 u64 64),(R (R Z2562 u52 52) u58 58),Z3759⟩,⟨Z1039,Z1839,Z2787,Z4041⟩⟩,⟨⟨(R Z442 u2 2),(R Z1294 u58 58),(R u57 Z2072 57),(R u124 Z3301 124)⟩,⟨(R u6 Z647 6),Z1500,Z2351,Z3572⟩,⟨Z858,(R u1 Z1644 1),Z2686,Z3826⟩,⟨(R u70 Z1089 70),Z1886,(R u63 Z2808 63),Z4077⟩⟩,⟨⟨Z474,(R u27 Z1376 27),(R (R Z2167 u105 105) u122 122),Z3327⟩,⟨(R u7 Z695 7),Z1525,Z2410,Z3620⟩,⟨(R Z894 u66 66),Z1720,Z2729,Z3874⟩,⟨(R u7 Z1127 7),(R u70 Z1935 70),(R Z2883 u64 64),Z4098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1473396 ok1473396)
