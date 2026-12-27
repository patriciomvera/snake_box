import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2456281 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 131407411994831) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 100065759117336) (lf 11208532131) (lf 11208532131)) (lf 33539064504349) (lf 52232641470487)) (node (node (lf 1695879) (lf 1153060608667254972) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 15435874376) (lf 129204361732267) (lf 129204361732267)) (lf 292768064666468384) (lf 68725718605853)) (node (node (lf 84023517438318590189256710) (lf 3277117) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 127008023044291) (lf 141302345490653)) (node (node (lf 4093911069) (lf 139271) (lf 4093911069) (lf 4093911069)) (lf 855784546461073558) (lf 6376005711) (lf 1071983720075411622))) (node (node (node (lf 873787397950718084) (lf 15906513073) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056227) (lf 12080185396) (lf 12148056227) (lf 12148056227)) (lf 103916399665325) (lf 123709622509781)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 128657222615126) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595545760) (lf 121510733455517)) (node (node (lf 1253401) (lf 3277149) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 468414498119122952) (lf 8302034753247350751392)) (node (node (lf 2214846491) (lf 14228185172) (lf 2214846491) (lf 2214846491)) (lf 101717107974297) (lf 53331750395977) (lf 59930564976683))) (node (node (node (lf 1368199) (lf 1859763) (lf 1368199) (lf 1368199)) (node (lf 15503646887) (lf 123157516910646) (lf 15503646887) (lf 15503646887)) (lf 9298010295745849426076) (lf 52233044189267)) (node (node (lf 7748434236364146507923) (lf 3260687) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 16643981412) (lf 3288719403) (lf 3288719403)) (lf 14161600707) (lf 1826911)) (node (node (lf 6789122479188201341064) (lf 1089553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524872212) (lf 129206509461699) (lf 15504007363)) (node (node (lf 8191210140627843104918) (lf 16912539772) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 102157552558725185994768402) (lf 1071986469458493610))) (node (node (node (lf 1679517) (lf 136904768684216) (lf 1679517) (lf 1679517)) (node (lf 828759099600830600) (lf 138550948364346) (lf 828759099600830600) (lf 828759099600830600)) (lf 106115691405495) (lf 122610245001371)) (node (node (lf 117110136283283) (lf 3309861) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 117111747289283) (lf 123710025162911)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 279253966913945638) (lf 7315628109) (lf 1892455)) (node (node (lf 7084274890716363292816) (lf 14362484822) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399583387) (lf 50583239802900) (lf 139104127639757)))) (node (node (node (node (lf 548883) (lf 17248936173) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 116558433779736) (lf 12013854883) (lf 12013854883)) (lf 35738221977645) (lf 51682885550102)) (node (node (lf 927837191354318982) (lf 141304224751809) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 117661971955796) (lf 102816082649251) (lf 102816082649251)) (lf 106115691421857) (lf 68725987057741)) (node (node (lf 100615985504407) (lf 3227973) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 1035945575395639430) (lf 123710025179297)) (node (node (lf 10805813403) (lf 10201653272) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 14027448519) (lf 66527500755017))) (node (node (node (lf 303109) (lf 17248690353) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 123157382692916) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 123709622509721)) (node (node (lf 5570224147) (lf 3326211) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 14630551642) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 139103322218709)) (node (node (lf 144128933447761928) (lf 3178861) (lf 144128933447761928) (lf 144128933447761928)) (lf 31339638579221) (lf 58829174300739) (lf 9445746396616225063072)) (node (node (lf 4228112411) (lf 14630838362) (lf 4228112411) (lf 4228112411)) (lf 136902151184567) (lf 15101206733) (lf 131407546245347))) (node (node (node (lf 684626317392527492) (lf 991336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8486322024707295297670) (lf 136351656640566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356244511) (lf 50033349713947)) (node (node (lf 46732801122323) (lf 3277077) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 138553901154406) (lf 3154468903) (lf 3154468903)) (lf 8338874188302428700867) (lf 6510338135)) (node (node (lf 7969822190145161576584) (lf 12080021509) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 99517816152213) (lf 1053955576194228418) (lf 1053968771877191842)) (node (node (lf 53328528777241) (lf 12080783412) (lf 53328528777241) (lf 53328528777241)) (lf 33539064422427) (lf 14295916691) (lf 68726792478821))) (node (node (node (lf 385041) (lf 8389492828) (lf 385041) (lf 385041)) (node (lf 1044936280432230536) (lf 119859653066816) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 106115691372703) (lf 999920078253801626)) (node (node (lf 117110136348821) (lf 3244331) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783085) (lf 116561924366468) (lf 1008928926708973726)) (node (node (lf 120409073901723) (lf 15033171973) (lf 120409073901723) (lf 120409073901723)) (lf 279253416822489110) (lf 14832738507) (lf 468430992672604198)) (node (node (lf 8265006124671490523280) (lf 15033573472) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 102816351084699) (lf 121510599237843) (lf 1135037413930401964)))) (node (node (node (node (lf 1335429) (lf 16040927441) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 10201366552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311901) (lf 122610110881943)) (node (node (lf 663569) (lf 17249018081) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 126458065109076) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171377) (lf 105180088500219139439820828)) (node (node (lf 118208171532435) (lf 3162443) (lf 118208171532435) (lf 118208171532435)) (lf 12282405043) (lf 57729796874311) (lf 123709890961617)) (node (node (lf 10805813397) (lf 12214919222) (lf 10805813397) (lf 10805813397)) (lf 35737953542169) (lf 14966972619) (lf 1908967))) (node (node (node (lf 1351813) (lf 1153052362329948336) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 136351522422836) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472877) (lf 136903762026649)) (node (node (lf 10403094675) (lf 3195149) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 138553095848026) (lf 11879686309) (lf 11879686309)) (lf 5033746499) (lf 139103053717709)) (node (node (lf 101715094462613) (lf 3252619) (lf 101715094462613) (lf 101715094462613)) (lf 33538930286629) (lf 12175328513094859710530) (lf 6778806339)) (node (node (lf 12819112095) (lf 1106020) (lf 12819112095) (lf 12819112095)) (lf 12953526453) (lf 6107603027) (lf 130307900334251))) (node (node (node (lf 9887797121271134814212) (lf 8121024568) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12416589991) (lf 116560715481146) (lf 12416589991) (lf 12416589991)) (lf 4362592311) (lf 414381199000682522)) (node (node (lf 46732801187861) (lf 3277079) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 55531042021443) (lf 6376087639)) (node (node (lf 50031738724379) (lf 12482723845) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 5167996997) (lf 59930162520101)) (node (node (lf 106113677910173) (lf 12483436602) (lf 106113677910173) (lf 106113677910173)) (lf 279256166205636634) (lf 14698569923) (lf 68726792478765))) (node (node (node (lf 647199) (lf 141304224653533) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 128655746220096) (lf 58827831877675) (lf 58827831877675)) (lf 864796144299327646) (lf 53332555817045)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (lf 12953460911) (lf 56629748359235) (lf 1843297)) (node (node (lf 981886983952629915) (lf 15435874309) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107859607) (lf 15906513101) (lf 131407143526567)) (node (node (lf 3422855203) (lf 15436226662) (lf 3422855203) (lf 3422855203)) (lf 846779546229620890) (lf 119311307415701) (lf 7449960495)))) (node (node (node (node (lf 1597575) (lf 17248919785) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 138548666662936) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 999917878962176150)) (node (node (lf 1712273) (lf 1157563659344150720) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 119861129461846) (lf 3288703019) (lf 3288703019)) (lf 141300197728417) (lf 139103322218715)) (node (node (lf 7895918115861830975622) (lf 3211601) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550856883) (lf 57729259970569) (lf 141302345474209)) (node (node (lf 14832345237) (lf 12886007872) (lf 14832345237) (lf 14832345237)) (lf 11511308769138242404376) (lf 16040845519) (lf 61030211084363))) (node (node (node (lf 319495) (lf 811059) (lf 319495) (lf 319495)) (node (lf 12282290339) (lf 12214403126) (lf 12282290339) (lf 12282290339)) (lf 7084401006900703232156) (lf 1117012018962530456)) (node (node (lf 12013723795) (lf 3326221) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 136354475212896) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 9298167940976811344028)) (node (node (lf 101715094446217) (lf 1089543) (lf 101715094446217) (lf 101715094446217)) (lf 270246767524986916) (lf 120410282221763) (lf 6913024035)) (node (node (lf 14966579355) (lf 15704580202) (lf 14966579355) (lf 14966579355)) (lf 16711622837) (lf 5839151171) (lf 131407411765419))) (node (node (node (lf 1286277) (lf 136904835801273) (lf 1286277) (lf 1286277)) (node (lf 12416589989) (lf 12483067962) (lf 12416589989) (lf 12416589989)) (lf 4228341807) (lf 122610379350171)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 55531042086981) (lf 123710025195735)) (node (node (lf 10404368998033204142098) (lf 589829) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846776247694688404) (lf 6241787981) (lf 486445941139456036)) (node (node (lf 106113677893785) (lf 1187912) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559979) (lf 51132995625029) (lf 13429788191944845393964))) (node (node (node (lf 1433745) (lf 140754468831420) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 14362001480) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1581121) (lf 51133398294605)) (node (node (lf 47832447000599) (lf 3277107) (lf 47832447000599) (lf 47832447000599)) (lf 1581233) (lf 56630687948871) (lf 53332622835744)) (node (node (lf 1946378261) (lf 16643981317) (lf 1946378261) (lf 1946378261)) (lf 855785096552530086) (lf 8707854109071898132676) (lf 1071984270166999206)) (node (node (lf 6644097059) (lf 16644186232) (lf 6644097059) (lf 6644097059)) (lf 35738222026797) (lf 972894631594852500) (lf 16040943823))))) (node (node (node (node (node (lf 155655) (lf 131407411994799) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 102264782405656) (lf 11476967587) (lf 11476967587)) (lf 68723570860085) (lf 51682885648454)) (node (node (lf 1433759) (lf 7449862207) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 15704342600) (lf 102815948431523) (lf 102815948431523)) (lf 292768064398032928) (lf 53332555767885)) (node (node (lf 87421443301523) (lf 3350935) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 127008023109831) (lf 123710025212065)) (node (node (lf 4093878293) (lf 1105937) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 5302214727) (lf 1908841))) (node (node (node (lf 1089541) (lf 17248886993) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 116560312827956) (lf 99517413499043) (lf 99517413499043)) (lf 103916399665309) (lf 136903762043093)) (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 136353804124246) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595480224) (lf 139103053766861)) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (lf 6863008549520194945170) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 2214846487) (lf 14362001415) (lf 2214846487) (lf 2214846487)) (lf 136901614297269) (lf 12396576851988690042896) (lf 495455339820105802))) (node (node (node (lf 1630343) (lf 1728691) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 12214632502) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808193998979228) (lf 51133398278219)) (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 16912449636) (lf 3288719399) (lf 3288719399)) (lf 15235342531) (lf 53332690034775)) (node (node (lf 7969714099905612644488) (lf 1187973) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447603) (lf 129207314800843) (lf 15504007331)) (node (node (lf 1318945) (lf 10200743953) (lf 1318945) (lf 1318945)) (lf 16711622809) (lf 14430150867) (lf 1062978719843958954))) (node (node (node (lf 1679533) (lf 1153058409375531192) (lf 1679533) (lf 1679533)) (node (lf 1044936280432230564) (lf 12885491776) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 106115691405487) (lf 999920078253867210)) (node (node (lf 99516339658901) (lf 3211559) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 112163408068740) (lf 122610245099727)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913945622) (lf 3984911095072614334532) (lf 495453140528414790)) (node (node (lf 8264866511433774596240) (lf 14630469649) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911276715) (lf 46734747664404) (lf 139104127639725)))) (node (node (node (node (lf 548899) (lf 16040960209) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 117657945423896) (lf 15235080355) (lf 15235080355)) (lf 35738221977629) (lf 423386199232135190)) (node (node (lf 139273) (lf 17249050849) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 119860995244116) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744829) (lf 68725987057693)) (node (node (lf 118208171548823) (lf 3342661) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 1035945575865442438) (lf 141302345490641)) (node (node (lf 10537361557) (lf 12080021511) (lf 10537361557) (lf 10537361557)) (lf 35737953558553) (lf 14966989007) (lf 66527500738633))) (node (node (node (lf 565253) (lf 1153052362330144976) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 12080414772) (lf 30239724199971) (lf 30239724199971)) (lf 106115557138605) (lf 136903762043033)) (node (node (lf 3422773267) (lf 3211529) (lf 3422773267) (lf 3422773267)) (node (lf 11611234469) (lf 126458467762266) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 123709890928797)) (node (node (lf 252219172996694036) (lf 3309933) (lf 252219172996694036) (lf 252219172996694036)) (lf 33538661834789) (lf 58829979639883) (lf 1859683)) (node (node (lf 6375596059) (lf 15033171975) (lf 6375596059) (lf 6375596059)) (lf 12416639129) (lf 1008921229322190992) (lf 131407546245323))) (node (node (node (lf 237585) (lf 8121024568) (lf 237585) (lf 237585)) (node (lf 11879637157) (lf 138550679928886) (lf 11879637157) (lf 11879637157)) (lf 4362592315) (lf 423388948615282762)) (node (node (lf 29139004497941) (lf 3326229) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 136355146301546) (lf 4228243499) (lf 4228243499)) (lf 1613893) (lf 53332690001951)) (node (node (lf 7969822190145161560200) (lf 12080685108) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 1053962173398221003) (lf 57731139264581)) (node (node (lf 53330676293661) (lf 12214255633) (lf 53330676293661) (lf 53330676293661)) (lf 32439015923739) (lf 14698602707) (lf 59930565189709))) (node (node (node (lf 647185) (lf 8389492796) (lf 647185) (lf 647185)) (node (lf 1044936280432214152) (lf 123158187999296) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 105015911309487) (lf 990912328639266970)) (node (node (lf 6641530511650192507012) (lf 3260715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702701) (lf 1630279) (lf 1008928926708908190)) (node (node (lf 120409073868947) (lf 15033475168) (lf 120409073868947) (lf 120409073868947)) (lf 101717107957927) (lf 15906480331) (lf 495452590436827174)) (node (node (lf 1335331) (lf 819217) (lf 1335331) (lf 1335331)) (lf 855787295844221098) (lf 119311307530437) (lf 1957999)))) (node (node (node (node (lf 1597573) (lf 17248936145) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 126454038577176) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 119311441649815)) (node (node (lf 1187977) (lf 17249018049) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 128657088397396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557171361) (lf 105181121517887267174711324)) (node (node (lf 118209782145171) (lf 3244363) (lf 118209782145171) (lf 118209782145171)) (lf 12550840499) (lf 44535120453641) (lf 141302345474265)) (node (node (lf 12684894365) (lf 12482723847) (lf 12684894365) (lf 12684894365)) (lf 66524816023605) (lf 16040714443) (lf 16712016103))) (node (node (node (lf 1613957) (lf 1153052362061512880) (lf 1613957) (lf 1613957)) (node (lf 10846928735012479320070) (lf 138550545711156) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 139101174472861) (lf 136904298930329)) (node (node (lf 12013707411) (lf 3244301) (lf 12013707411) (lf 12013707411)) (node (lf 12685025453) (lf 15033204832) (lf 12685025453) (lf 12685025453)) (lf 6644359235) (lf 139103053717661)) (node (node (lf 119307280507017) (lf 3187075) (lf 119307280507017) (lf 119307280507017)) (lf 33538930286613) (lf 12175328519692063703115) (lf 6778806307)) (node (node (lf 14966595743) (lf 15435874311) (lf 14966595743) (lf 14966595743)) (lf 106115288703129) (lf 5704933443) (lf 130307900137643))) (node (node (node (lf 1286289) (lf 141303956185305) (lf 1286289) (lf 1286289)) (node (lf 15637815463) (lf 117660227125306) (lf 15637815463) (lf 15637815463)) (lf 4362592303) (lf 423388398255423514)) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819243183) (lf 46734412161093) (lf 6376087583)) (node (node (lf 50031738740763) (lf 12483338298) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571364) (lf 6241755211) (lf 59930430971941)) (node (node (lf 123705863954589) (lf 12885426193) (lf 123705863954589) (lf 123705863954589)) (lf 279256166205571098) (lf 14698569875) (lf 68726792429645))) (node (node (node (lf 647215) (lf 141304224653501) (lf 647215) (lf 647215)) (node (lf 58827026554915) (lf 136352327729216) (lf 58827026554915) (lf 58827026554915)) (lf 864796144299262110) (lf 53332555817037)) (node (node (lf 30238247673875) (lf 3244337) (lf 30238247673875) (lf 30238247673875)) (lf 12953460909) (lf 56630151028807) (lf 53332622934096)) (node (node (lf 981886983818403986) (lf 15436128358) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642841239) (lf 14832738501) (lf 127008828350631)) (node (node (lf 6644080675) (lf 15704342545) (lf 6644080675) (lf 6644080675)) (lf 855786745484361882) (lf 121510330671253) (lf 7449927759)))) (node (node (node (node (lf 1335443) (lf 15906709713) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 100067638165556) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115557187757) (lf 972895731106496662)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 123159664394326) (lf 3020251173) (lf 3020251173)) (lf 106115288670369) (lf 123709890977949)) (node (node (lf 7896026202252887867526) (lf 3342673) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12282388643) (lf 57729796874249) (lf 141302345441489)) (node (node (lf 14832607389) (lf 589831) (lf 14832607389) (lf 14832607389)) (lf 11511308769138242387992) (lf 8781650092566125297862) (lf 61030211084331))) (node (node (node (lf 581639) (lf 679987) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 116560447045686) (lf 15503515811) (lf 15503515811)) (lf 9298023808194401697964) (lf 1117015867454570648)) (node (node (lf 14161207443) (lf 3162383) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 138553498501216) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 9298167940976811278492)) (node (node (lf 119307280490633) (lf 1106053) (lf 119307280490633) (lf 119307280490633)) (lf 270246767524986900) (lf 129206375243971) (lf 7181459523)) (node (node (lf 12819095703) (lf 16643981319) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 5839151123) (lf 129207851638955))) (node (node (node (lf 1417349) (lf 140754200363224) (lf 1417349) (lf 1417349)) (node (lf 15637815461) (lf 126456320278586) (lf 15637815461) (lf 15637815461)) (lf 4228341791) (lf 121510733439179)) (node (node (lf 117108257235091) (lf 3277089) (lf 117108257235091) (lf 117108257235091)) (lf 16040452267) (lf 97926090784102505085681668) (lf 123710025195727)) (node (node (lf 102815008792731) (lf 1089608) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 7315529805) (lf 468429893160960036)) (node (node (lf 123705863938201) (lf 14227767313) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559963) (lf 51132995624981) (lf 16980484331))) (node (node (node (lf 1695889) (lf 140754468700348) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 14630469704) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738222010401) (lf 68725718605909)) (node (node (lf 47832446984211) (lf 3211577) (lf 47832446984211) (lf 47832446984211)) (lf 1466419) (lf 98531217785703672605851654) (lf 53332488618016)) (node (node (lf 4093878299) (lf 16644087928) (lf 4093878299) (lf 4093878299)) (lf 855785096552530070) (lf 1695823) (lf 8781695141208057757862)) (node (node (lf 3422904355) (lf 16912449553) (lf 3422904355) (lf 3422904355)) (lf 35738222026781) (lf 990909030104334484) (lf 16040943791))))) (node (node (node (node (node (lf 286727) (lf 1076488969238724782) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 105563317338136) (lf 15235063971) (lf 15235063971)) (lf 68723570860077) (lf 51682885648406)) (node (node (lf 1695903) (lf 17249050873) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 16643981384) (lf 129204227498147) (lf 129204227498147)) (lf 292766964886405152) (lf 68725987057749)) (node (node (lf 100615582834835) (lf 3178821) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 963883583311200390) (lf 123710025179345)) (node (node (lf 6241361941) (lf 1187975) (lf 6241361941) (lf 6241361941)) (lf 35737953558581) (lf 7449862223) (lf 66527500755045))) (node (node (node (lf 73733) (lf 17248886961) (lf 73733) (lf 73733)) (node (lf 12148121765) (lf 117659824472116) (lf 12148121765) (lf 12148121765)) (lf 139100906021045) (lf 119311441764505)) (node (node (lf 1812127763) (lf 3260675) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 138552827412566) (lf 7315234853) (lf 7315234853)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 31337759301653) (lf 3211625) (lf 31337759301653) (lf 31337759301653)) (lf 1482805) (lf 50033081294923) (lf 9445746397716005126304)) (node (node (lf 4228128799) (lf 14362402902) (lf 4228128799) (lf 4228128799)) (lf 12953526455) (lf 14027448525) (lf 495455339820105770))) (node (node (node (lf 9739988966106397196292) (lf 15168323762) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 126456051843126) (lf 127005875298467) (lf 127005875298467)) (lf 1564735) (lf 51133398278171)) (node (node (lf 29138736029715) (lf 3195157) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (lf 14161633475) (lf 6510338139)) (node (node (lf 7969822190145161576596) (lf 10200743941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996995749) (lf 129207314768067) (lf 15772442819)) (node (node (lf 53328528793625) (lf 10201735192) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433594008) (lf 14698586323) (lf 1071985919098699946))) (node (node (node (lf 918828892453732484) (lf 2072701) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1044931881714614408) (lf 116561118134336) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 106115691405471) (lf 8191345281055680184474)) (node (node (lf 117108525703317) (lf 3227943) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 116561454579844) (lf 122610245099679)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 252231819058266134) (lf 14027432139) (lf 495453140528414758)) (node (node (lf 8265006124671624773776) (lf 14630920282) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911276699) (lf 414377900465750036) (lf 16980484301)))) (node (node (node (node (lf 9518817198302440767492) (lf 16040960177) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013887651) (lf 119856968712216) (lf 12013887651) (lf 12013887651)) (lf 68723839311925) (lf 119311441748167)) (node (node (lf 270353) (lf 17249050817) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 123159530176596) (lf 129205167055019) (lf 129205167055019)) (lf 106115691389089) (lf 68725718556749)) (node (node (lf 118209782161559) (lf 3162439) (lf 118209782161559) (lf 118209782161559)) (lf 3959840787) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 12684861595) (lf 12080701492) (lf 12684861595) (lf 12684861595)) (lf 66524816023607) (lf 16040730831) (lf 1621361843598311496))) (node (node (node (lf 1122437) (lf 1153052362330144944) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 126455917625396) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138589) (lf 136904298930389)) (node (node (lf 5570256915) (lf 3227913) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 128657491050586) (lf 12684992683) (lf 12684992683)) (lf 5570601027) (lf 139103322218701)) (node (node (lf 252215324504653832) (lf 3342701) (lf 252215324504653832) (lf 252215324504653832)) (lf 33538661834773) (lf 58829979607107) (lf 6913040483)) (node (node (lf 10805829787) (lf 15033491552) (lf 10805829787) (lf 10805829787)) (lf 16711622839) (lf 1728595) (lf 131407546245291))) (node (node (node (lf 368657) (lf 991288) (lf 368657) (lf 368657)) (node (lf 11208532105) (lf 105565599039546) (lf 11208532105) (lf 11208532105)) (lf 35738356211759) (lf 423388948615282714)) (node (node (lf 46731190542357) (lf 3211543) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 46734143692867) (lf 6510338127)) (node (node (lf 1269787) (lf 12214255621) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 1679437) (lf 57731139264549)) (node (node (lf 53330676293657) (lf 12215001142) (lf 53330676293657) (lf 53330676293657)) (lf 2287666513556575436826) (lf 14430134467) (lf 59930565189677))) (node (node (node (lf 253959) (lf 8389361724) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 12885721152) (lf 1400875) (lf 1400875)) (lf 105015911309471) (lf 999919527894007962)) (node (node (lf 7822122132367603810436) (lf 3309867) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953460911) (lf 43435608825923) (lf 1008928926440472734)) (node (node (lf 837756402579759250) (lf 819205) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015777091751) (lf 14027432133) (lf 128108608643271)) (node (node (lf 2617548835) (lf 1187940) (lf 2617548835) (lf 2617548835)) (lf 855787295844221082) (lf 121510599237829) (lf 7449960551)))) (node (node (node (node (lf 1204359) (lf 17248936113) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 128653061865496) (lf 29140078338083) (lf 29140078338083)) (lf 68723570810909) (lf 122609976533143)) (node (node (lf 1319057) (lf 141303956119745) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 136353669906516) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728441) (lf 123709890978005)) (node (node (lf 118209782210711) (lf 3342667) (lf 118209782210711) (lf 118209782210711)) (lf 12148170915) (lf 57729796874309) (lf 123709890961569)) (node (node (lf 14832378013) (lf 12483354682) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 14966972615) (lf 2040041))) (node (node (node (lf 73735) (lf 1153051262549885104) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 102266795671606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 139100905971885) (lf 1117015867454570708)) (node (node (lf 14161191059) (lf 3260685) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 126458870415456) (lf 15906250925) (lf 15906250925)) (lf 6644392003) (lf 9298167940976811344076)) (node (node (lf 119309428007063) (lf 3219847) (lf 119309428007063) (lf 119309428007063)) (lf 31339638464533) (lf 120410416455883) (lf 7181492323)) (node (node (lf 10671579287) (lf 15436144742) (lf 10671579287) (lf 10671579287)) (lf 136902151184565) (lf 5704933395) (lf 131407411962059))) (node (node (node (lf 1417361) (lf 141303956185273) (lf 1417361) (lf 1417361)) (node (lf 15637880999) (lf 119859250413626) (lf 15637880999) (lf 15637880999)) (lf 4362592287) (lf 122610379350227)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040468655) (lf 55530505183301) (lf 6376054863)) (node (node (lf 50031738707987) (lf 12885426181) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571348) (lf 7315497035) (lf 59930162274341)) (node (node (lf 106113677910169) (lf 12886089792) (lf 106113677910169) (lf 106113677910169)) (lf 270248416591036442) (lf 8043744303020015894674) (lf 68726792429613))) (node (node (node (lf 9961593105864873607174) (lf 141304224522429) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 138551351017536) (lf 58827831894059) (lf 58827831894059)) (lf 864796144030826654) (lf 68725987057755)) (node (node (lf 30238650343447) (lf 3309873) (lf 30238650343447) (lf 30238650343447)) (lf 1450157) (lf 56630687899719) (lf 53332622934048)) (node (node (lf 1286173) (lf 15704342533) (lf 1286173) (lf 1286173)) (lf 100617327796375) (lf 15906480325) (lf 131407143297191)) (node (node (lf 2886000675) (lf 15704662122) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 990910679573217476) (lf 7449927727)))) (node (node (node (node (lf 1597587) (lf 15906709681) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 102266661453876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 106115557187741) (lf 999917878962077846)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 14362116182) (lf 7315234859) (lf 7315234859)) (lf 7121298999747529801888) (lf 121510733455565)) (node (node (lf 7896026205551489900678) (lf 3162451) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12282388627) (lf 468418346611163204) (lf 123709622460577)) (node (node (lf 8117414157133615939732) (lf 1105992) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719541) (lf 1712209) (lf 59930565173323))) (node (node (node (lf 1122439) (lf 6577340466) (lf 1122439) (lf 1122439)) (node (lf 12282355879) (lf 117659958689846) (lf 12282355879) (lf 12282355879)) (lf 9298023808194401697948) (lf 1117015867454554264)) (node (node (lf 12013756563) (lf 3211535) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 15435874404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235326147) (lf 9298154428528259072156)) (node (node (lf 119309428007061) (lf 139269) (lf 119309428007061) (lf 119309428007061)) (lf 252230719546621972) (lf 129207314784459) (lf 7181459491)) (node (node (lf 14966579351) (lf 16644104312) (lf 14966579351) (lf 14966579351)) (lf 12953526425) (lf 6107586627) (lf 1071986469458690250))) (node (node (node (lf 1679493) (lf 140754200363192) (lf 1679493) (lf 1679493)) (node (lf 15637717129) (lf 128655343566906) (lf 15637717129) (lf 15637717129)) (lf 4228309039) (lf 121510733373595)) (node (node (lf 99516339626131) (lf 3178789) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 97926681079912863791333380) (lf 123710025195679)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 6241755205) (lf 486444291670442020)) (node (node (lf 123708011454621) (lf 14228267092) (lf 123708011454621) (lf 123708011454621)) (lf 103916399648939) (lf 46734814781461) (lf 15906726093))) (node (node (node (lf 1302663) (lf 1153060608667254972) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 15033172040) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 292768064666533936) (lf 51133398294557)) (node (node (lf 47832447049751) (lf 3277113) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 118211393151171) (lf 123710025212121)) (node (node (lf 6241361947) (lf 16912449541) (lf 6241361947) (lf 6241361947)) (lf 828762948696850582) (lf 5436465227) (lf 1044962122311188646)) (node (node (lf 6644129827) (lf 16912621692) (lf 6644129827) (lf 6644129827)) (lf 68723839311931) (lf 990910679573102740) (lf 16040911055))))) (node (node (node (node (node (lf 286739) (lf 16040960233) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 10201137176) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 47834259308566)) (node (node (lf 1695919) (lf 141304224751841) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 16912449608) (lf 129205167038635) (lf 129205167038635)) (lf 106115691421881) (lf 53332555767837)) (node (node (lf 118207768879251) (lf 3195205) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 1035941177349128326) (lf 141302345490649)) (node (node (lf 6241624093) (lf 10200743943) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 14027448523) (lf 57731273498697))) (node (node (node (lf 172037) (lf 15638077617) (lf 172037) (lf 172037)) (node (lf 810742502000967812) (lf 119858847760436) (lf 810742502000967812) (lf 810742502000967812)) (lf 139100906021037) (lf 136904298930391)) (node (node (lf 3422740499) (lf 3293443) (lf 3422740499) (lf 3422740499)) (node (lf 7315365933) (lf 123159932829786) (lf 7315365933) (lf 7315365933)) (lf 9445602263833815416992) (lf 123709890928845)) (node (node (lf 31338296188951) (lf 3342697) (lf 31338296188951) (lf 31338296188951)) (lf 33538930286643) (lf 58829979623499) (lf 9445746397715736690848)) (node (node (lf 2080595991) (lf 14630469639) (lf 2080595991) (lf 2080595991)) (lf 106115288719513) (lf 15101206735) (lf 495454789460115498))) (node (node (node (lf 9740205138888510980100) (lf 2039929) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 128655075131446) (lf 127005875364007) (lf 127005875364007)) (lf 35738356244535) (lf 51133398212635)) (node (node (lf 46730922074131) (lf 3227925) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (lf 15235375299) (lf 53332690034719)) (node (node (lf 7969822186296669536392) (lf 10201636888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995733) (lf 981897982156300482) (lf 15772442787)) (node (node (lf 53330676293663) (lf 12080021521) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 14295916739) (lf 1941613))) (node (node (node (lf 253969) (lf 68726792364093) (lf 253969) (lf 253969)) (node (lf 1044936279761125512) (lf 117660629778496) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 106115691372719) (lf 999920078253867162)) (node (node (lf 117110136316053) (lf 3162411) (lf 117110136316053) (lf 117110136316053)) (lf 1369121227842879504) (lf 954875284410613892) (lf 1008928926708973774)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913847318) (lf 13758980293) (lf 4058752127208773959718)) (node (node (lf 8265006124671624741008) (lf 15033171985) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911211163) (lf 50583239688212) (lf 16980484269)))) (node (node (node (node (lf 1204357) (lf 17248936169) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 123155503644696) (lf 15235113123) (lf 15235113123)) (lf 68723839311917) (lf 122610110881991)) (node (node (lf 401425) (lf 141304224555201) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 14227898452) (lf 129205167022243) (lf 129205167022243)) (lf 141300197744801) (lf 68725718556701)) (node (node (lf 100615985488019) (lf 3342663) (lf 100615985488019) (lf 100615985488019)) (lf 92484965266054652776169490) (lf 57729259987013) (lf 141302345490593)) (node (node (lf 14832345243) (lf 12214255623) (lf 14832345243) (lf 14832345243)) (lf 66524279136281) (lf 13893198023) (lf 16712016103))) (node (node (node (lf 1220741) (lf 1071986469257216176) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 128654940913716) (lf 56628540137507) (lf 56628540137507)) (lf 139101174472885) (lf 123709622493337)) (node (node (lf 10134659219) (lf 3178765) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 136354072559706) (lf 15906218155) (lf 15906218155)) (lf 6644342851) (lf 139103322218653)) (node (node (lf 252219172996677640) (lf 3285391) (lf 252219172996677640) (lf 252219172996677640)) (lf 29140480991253) (lf 12175256455500821782594) (lf 7181475939)) (node (node (lf 10805829783) (lf 819207) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 5839167571) (lf 130307900334283))) (node (node (node (lf 630801) (lf 8121024568) (lf 630801) (lf 630801)) (node (lf 15637733541) (lf 12482838586) (lf 15637733541) (lf 15637733541)) (lf 35738356211743) (lf 423388948615217178)) (node (node (lf 46732801155093) (lf 3227927) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 138555109113976) (lf 11879702699) (lf 11879702699)) (lf 55530236715075) (lf 6510338079)) (node (node (lf 32437673631771) (lf 12214902838) (lf 32437673631771) (lf 32437673631771)) (lf 101716973625493) (lf 5436448843) (lf 59930162520133)) (node (node (lf 87045020344130017658339344) (lf 12482723857) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 279256166205636650) (lf 14430134419) (lf 68726792478797))) (node (node (node (lf 385055) (lf 68726725247036) (lf 385055) (lf 385055)) (node (lf 32438747504683) (lf 126456722931776) (lf 32438747504683) (lf 32438747504683)) (lf 864796144299327662) (lf 1810525)) (node (node (lf 7822230220957683957892) (lf 3178801) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450159) (lf 47833655337027) (lf 1004422578034032798)) (node (node (lf 981871590655615122) (lf 1089636) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 14832771277) (lf 131407143526599)) (node (node (lf 2885984291) (lf 15435874321) (lf 2885984291) (lf 2885984291)) (lf 855787295844155546) (lf 121510599237781) (lf 7449960527)))) (node (node (node (node (lf 1335431) (lf 16040730801) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 136349643374616) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 999917878962176198)) (node (node (lf 1450129) (lf 17248821441) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (lf 106115557105825) (lf 123709890977997)) (node (node (lf 6715326495144419672198) (lf 3178833) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12148170899) (lf 44535120437257) (lf 123709890896033)) (node (node (lf 12684861589) (lf 12885426183) (lf 12684861589) (lf 12684861589)) (lf 66524816023577) (lf 16040714439) (lf 1925227))) (node (node (node (lf 188423) (lf 811091) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 105565330604086) (lf 11745419427) (lf 11745419427)) (lf 139100905971869) (lf 1008925627905638552)) (node (node (lf 10403111059) (lf 3293453) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 128657893703776) (lf 12684992677) (lf 12684992677)) (lf 3615931174303144902723) (lf 8265136760400524181660)) (node (node (lf 119307817394325) (lf 1105925) (lf 119307817394325) (lf 119307817394325)) (lf 33538661720085) (lf 129206509478091) (lf 6913024067)) (node (node (lf 12819095707) (lf 15704342535) (lf 12819095707) (lf 12819095707)) (lf 12416622745) (lf 6107619411) (lf 131407411962027))) (node (node (node (lf 1679505) (lf 141303956054201) (lf 1679505) (lf 1679505)) (node (lf 15637733513) (lf 123157785346106) (lf 15637733513) (lf 15637733513)) (lf 4228341815) (lf 122610379350219)) (node (node (lf 86321931657363) (lf 3244315) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 55531042054213) (lf 6376054815)) (node (node (lf 10404224882845128286226) (lf 12885991488) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 828761849185206420) (lf 5436448837) (lf 486445941139456068)) (node (node (lf 123708011454623) (lf 589841) (lf 123708011454623) (lf 123708011454623)) (lf 279255615845777434) (lf 1744981) (lf 13429720636300764741676))) (node (node (node (lf 1302673) (lf 140754468831452) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 14227767368) (lf 58827831861283) (lf 58827831861283)) (lf 860289795624386718) (lf 53332555816989)) (node (node (lf 47830836387863) (lf 3227955) (lf 47830836387863) (lf 47830836387863)) (lf 12953460909) (lf 56630687883331) (lf 436900847076114464)) (node (node (lf 2214830107) (lf 15704563818) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 15906611405) (lf 1071984270166999238)) (node (node (lf 3422871587) (lf 16643981329) (lf 3422871587) (lf 3422871587)) (lf 35738222026805) (lf 990910679573217428) (lf 16040943847)))) (node (node (node (node (lf 1597603) (lf 17248919761) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 105565196386356) (lf 11611185315) (lf 11611185315)) (lf 139101174472891) (lf 999917328870719638)) (node (node (lf 1812111379) (lf 3195139) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 126458199326806) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 139103053766869)) (node (node (lf 7896026205551422750854) (lf 3277139) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550824099) (lf 360328107062231048) (lf 9445746397716005191888)) (node (node (lf 1302559) (lf 14227767303) (lf 1302559) (lf 1302559)) (lf 12416639157) (lf 53331750412361) (lf 59930565173291))) (node (node (node (lf 1237127) (lf 1859795) (lf 1237127) (lf 1237127)) (node (lf 15503581351) (lf 119858981978166) (lf 15503581351) (lf 15503581351)) (lf 9298023808194401632412) (lf 1794139)) (node (node (lf 14161240211) (lf 3244303) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 15704342628) (lf 1433647) (lf 1433647)) (lf 13624729795) (lf 9298167940976408625308)) (node (node (lf 119307817394313) (lf 1187845) (lf 119307817394313) (lf 119307817394313)) (lf 270245118056103956) (lf 120410416439491) (lf 15772475619)) (node (node (lf 14966841503) (lf 16912449543) (lf 14966841503) (lf 14966841503)) (lf 16711688377) (lf 6107586579) (lf 1071986469458690218))) (node (node (node (lf 1417373) (lf 140754200232120) (lf 1417373) (lf 1417373)) (node (lf 15637881009) (lf 136351925076026) (lf 15637881009) (lf 15637881009)) (lf 4228309023) (lf 122610245066955)) (node (node (lf 117108525670547) (lf 3227941) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 97926681115943859833552900) (lf 123710025162959)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 31339772698647) (lf 7315497029) (lf 486445941139210276)) (node (node (lf 123708011454617) (lf 14362001425) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648923) (lf 50583239802948) (lf 15906726061))) (node (node (node (lf 1433735) (lf 139104060407996) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 819272) (lf 102816082665643) (lf 102816082665643)) (lf 292768064666533920) (lf 68725718605901)) (node (node (lf 84022336846697872777953286) (lf 3309881) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 127007486173379) (lf 123710025212113)) (node (node (lf 2214830101) (lf 16912523388) (lf 2214830101) (lf 2214830101)) (lf 855785096552431766) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 3615787041520735256611) (lf 98966247473176) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 33539064504365) (lf 1761367) (lf 16040911023))))))
set_option maxRecDepth 524288 in
private def p2456281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c44b0862b172a2b944ae802b0052009c5b24b958a4225145e989490052009c1d78b9512992f4e5e98b630a4225141dd886117ab18c45f84bd392c214844a283bb0c562df25e6c4f50ec524fe070816b018114862908979127e2f0e1ca884c927f14844bc893f129a2f0c4aa80f112920c441ce8beb06f92f0e2908979177f0e5c4264bb787622f1a5cec3b1171d2e66189841906a52d561d882f9093924fe2908979071e2132290c0f1127e03e44a68b550a422fd25bfc40307a114861c18029004e14844a4839112aa22245e0897d12a20bfc5fb4521969609044b8802b004a256427a85210f0e25b25bec86116c71e0c5bf4b55927e03e44a680f116c62df45cc895507522d525cccbcd039a2fcc4b44b7d929a2dae1d6885e96c725345b18969112a221c4aa897d176e25245a583a304522efa5b1cbcd039a2e725aec8410f7d2d462e58bd8927f25840788b51127e2d744aa838310ba1e0c5d58b7c96bb0e0c1c5894d16d621744b8878316e625b249fc93f0c4e25a4311895d0056009c4428b98927f00ac013893f12aa2254444896912fa2f541c18ae5805600942e1861b17a6218249fc93f126e008c1c58391129a25245d98b4b047a08e4572861b0c3216540df808896a325845b18b5d16a12d9619e883b0bc52d7631389690c4625745ed89550056009c2f38029004e19bc342897d10f60fd42178bc296a32d8c5a8895517be25245af894d05fa2d725a8c0f112c22d8c5b2885b0f06170c30d84eb005600945a84c078972141a5b1cb9d16c61114078844b08a225444a68c058632300e1d6837a96c72d8c5cec89312a92d8e4b08027004a2d8c3138b9d12d12d8e4b080f116c62d964ae8bdb16ca25a25edc027004a2e760e6812e96f30e8c4304b658056009c5ed4b6392c203c449b8027004a170c59b861b09d616544ac812f039a25a438085f50972141c5bc894d173a2d8c5b2895096f300ac01285210f062de2600c16b07e52ffe217887a973b24fc49b8023048e09145ce808897fb1f1c4354bfb8fca2f5a5fbc403067d2fd65fa8bf712a92fe6396876297ef0e0c5aac85d0f0600ac0128bab16aa25c25fac383005600941c889491696090442e89710f062d525f9c62d17e32ee44ae4bc188c22f025f7c2410ef12fae1208beb12e12fb62cb883297d721243c4895897d30b740444be78d8a2f9633a86f497c71e3c42d4be18746217a5efc3b510bd2f763c4884e97b7178c5d085ad12ca2f6636c861896bb00a40138b5d10bd2f5e3f3806497ab2e5c4ae4bd38f0613ac5a84bd18fda1daa469c93311a52f3e1fa847e979b009c012812e979706fc23a48d5926a23525e4c319083e0fb25e3c2f909492f1621283ec97870d044a44bc186320dea5dbc029004e2eda5dfcbb912ba18b44308783048225c44b68959177b13d45ddc72d0ed12ee6015802717692ede2068340976b16bc2f14bb386220e8c1bd4bb187fa21b25d7c6e30a8619b25d6c4e10be92eae3c983bf10b92ea63588876974f189c5d2c89510b52e7e311886096d70eb45b54b65878e00a40138479039a25a45b28627126e008c1888b4b07460dec1238245173d2e8e311885e96d709043c9837d16d6140456f4ba18056009c5a74b6596ca25225cfc473173b2b9437086189737170c30d4b9992fa2e5e34285e6972b0bf419e4b9386220e741bd4b918dca187a5c7c2f9094d2e2e2e28b8a971b15143364b8b8d2a199a5c4c3bf170f0be41344b858c4e2d125c1c43100c92e06188839f06f92dfe3c98b7d92da2dcc4b84b7b877221825bcc1cd12d2189c430885b0772221c4a4897d081a048a5bbc73516eb1fb43b14b738e5a00ac014875a96e319d44364b6f89e61d8a5b6c62d10b52dae49b802316d30c7418d802091cb24c44724b67875221725b2c2ff06792d8e18c8381127e24dc236846b01112d86014802706792d7e1d4885e96bb0ed419e894896b70ed45acc89310b92d5e39a883c96ab256427a852096a70e745a64b518a4225625a7c5b10bc52d3621784a696970c441d1837c9693189c5a3c78f168b224442d48eb91b224bc4754b4385fe100c19c4b418e6e16e441e4b3f89ae1d6a59ec72d0eb12cee0cd86bb0ad215dc3e14b398b6220f258fc569163d2cde2e186230c31048e17e833b08fe048c1b14b35858209e2599c91112662412592c59716492cc614787c4965f08ec596c7930ef92cae3fb87c496531cbc3e487a2964f1f245784b2585c20222591c74300412c8639787a6963f15ac43b4b1d90860f7c3334b1b84fe0fba58cc0fd01f62c5e117823115d72bac0064b1581861782589c0c306792c460cd83ec961f0fb40df8666961b05ac3334b0b81f20d8a584c73f10892be6006821915f12c1e3518064960b10a457a4b03863e0c8401048bd8f7e1f1415d856b00c922c645e88a180a22284458489b91360032580c7450a8a1f0a57fc7450e8e008257ec0d115f7003457cc051113624cc4574af7922224cc48b4af58fc61f840324af3862610641f64adf90822b7a578c40d10d52bbe26b8a7c95db14fc2644aeb80ea227c49a88bc95d322f403a4ae7897a12ec3de4ae58b9a173c0104ae384761df2570c10d0c352b7e120877c95bb08841ab4adb81ce17e256cc38d10992b5e1c98a3695ab2b4c51b839314352b4e1c4838d143d2b460b6800f00c9) (q (ReplayFast.packedGroup 6 0x332637e805700a61afc36c86bc8dfb01ec03b86ed0dfa332266fc3c30c6d33762d78cbe99b7006c00e874899b31e0c6344cd38b5e30ea591c98512861d045914ccd812a024c1c1839702922712664c9dd13c233344fc8cc90cde334c4e28849109a1e0c4278cd793e2335664889ec99a7025404981430186327a666c07b00ee333438086ec999b333442f4cd199822732667c3f510d9333666489e113ba1b043378095012633343808ccf138a050c06189dd193e2782667cccf18822722667c5af17c20eec4e68cc11389333603d80770dd933264ee86c11991332e04a809300ee261408c811f0742052a664c0f1198f2784662c5af0c09330e06180cf06aa2722660c0f90c0932fe26b85de997b1f243ac4cbb8b5e177a65cc7eb0ec532de04b8093075a309a657c5d302d931a63b389f50e5e1d644fa8099012e01ec03c87c718e2214c6344c97875a0df2638c7c918e222144fe4519818614644e28c9713ba32bc31589e113b232d62d78cb389ae178a657c9f913ea1d9c28c89c5192e277439789d90f162cfa64bc63118d727e44ec8c438f16212261ec3f510fd14663b38099012e015c02a8c6b0a321fa461e89f918861e0c64b8834993b0ee442e4c9793ea1cbc3b38cad13c2325c4f4889313aa073464e4ca58d921bca64fc5af0bc132764fa87670e5e1b2464f86f8988727d439787670eb130f64fa872f0eb21e0c3c289f1109a213e04b809307060e3c621451993ea1d9c0618c6b193a1cbc4278c3d194a14644f24c61848a1e0228cc097013227d43b389e9195e2774397807b00f21d643ae878310662014659878313d2048465a89f910ba27641c18519025e2eac6304cb5908e18ea659c623196331744fc4caf8b6219c42f04ca780ae014c6534ca593ea1cbc3b38121109e31ac64e8c3d00f601dc02b8053128621ec2f780ed003a02d405885490cda1bb465289f9195b31943ae4c3d987a2794655c69910f530f604c809500f601dc31f8c3d0bde18843778724987b325c61e89f8995316c42f04ca78bde1ada652cc6b0ece27d43978c5d0eb131ae4fa87c913fa31ac64ec885111a27e464dcbbf13a931ce2a4866c98d7213c3e389f50f9221e44fe484f93ea31ac4fc8c9b0f9227f464e8351069a31cc4274c9d98d627e41fa80c30ece327264dcc6b13f20fd40618767193632764e483950681326e4fa872f06a20d346398758909f10bc4ea8397109d31ce04b80930f0609aa635c76713ea1cbc63589e118ca1d7463989f498d70fd464d8c9d0f8e31aa651c749108932763b389f50e5e327464b89e8994315243354c9d87ea326c3b389f50e5e327444489d5039a1b2437c8759193f1d7428a89d8993b1d9c4fa872f193a1d643c1885c96eb13d45ba4c9d87ea030c1c1834d0682272264dc9f518da27f264cc5af0d0a178264bc62d13b2277426b875c992b0c141b14c93812e024c1d6826a99231e144244c8f8f062122646c39d094d322e26a8756991316e444d4c878f9221ba642c0f91907111c1b14c818d0a21a263fc1cd18fb112c23f4c3d93b230f44ee4c7b8d0e31e62d985b515f531de39787cb09b21d5a63ac78f110a2172639c7c70f9231ac4fe4c718132025c637c7c7106931b63e4886a98d7026404b807b00f2221441a8c6990621e3c4024c67860a20f2630c1cd13a91d9e109809701261d9c4f88c6113f21e4c132826b045209041c183bf077227344ea89c905fa318a632c62313b2135c4ee4c6388a20d82630c76713e2084c04b80930f2209ac62fc383109931763c589d8913f24d444f4c5b839622c6458807498b313ac3034c578fd220ba628c2fd06c51d9e1098c4f0ece314442b8c3698ab1e9c3d285550a5d314e0e3844f0905314604b809304d6214c61bc84913f11d9e3b08099012e01ec03c8c4f0ece1f1c61b4c4f8f0e27625dac0cf17691d9e10989f50e5e025c04987570ece0e0c13082290eca1fb44fa476793ea1cbc10989d909ae27743b3884f13f131363f687649897073437c4c4987ee11fa3b3c099012e024c311879513c220cc13284f50fd608a43b34c4784820e02457c8af00a131161c4884c913b1b04362889c988709a412089cc988316bc61fc0cf0bc130f63c58c32913b198c4f2489b913a226a61dc4f50c0530e6206886c986f20144184c35819e0cea619c4d70ead2ebe2e58bae922324cc488443d8976159c273443b887a017c21d4c318b8a199a5d4c88d185e2e0c3f28ba8985f21ec43c86b317f530b6396872f158e1fdc5654c2b8172045a614c3a5184f09041344b8388662e0a612c5cb0b861af2611c7ff04861de2610c3a506f12fae2818bea983f15dc03286af0fd130762b984e698371ffc4194c19812a02644f089e90c4e1c9a60bc4310fce1f945838065182b10cc43d443190ee21e42188b069827172c33686630c3e02dc352816c982306bc0dd84a2960f1a945834c0f8b26161c4194c0d885e0d525cdc6251735302e36f871e97af06542bb8bd698130be424f4bf7872621325fac2ef10652fce179826a97e308e41be4beb8ffa1dda5edc24506f92f66275878097ab25d43e4896c97a71cac1148778972b0eec42f4b7d8e7e1dda5b2c22906f92d8e315886095cb25e4572838316c614844a288610c562f544b04ae592f22b94290894517aa2e545be4ae592f22f4c4a48521128a) (ReplayFast.packedGroup 6 0x19bc6a186f10d2a189c60c86190c2e22540898ce113aa27f44a18985187227241d1831106ae21145918aff098608143a44d4393c22d344fc85e90b961bbc02980570d7e188c59b86170226350a639caff098631ca6a1c6231a2a172c6a18d471ab31e544304d4780a6250c4c2807b074603ac60385f89a87172c2808b2316d22112697c3a917bb224c42f4b4d93c2025c049805300ae2d345ee884d10921e0c69786bf1a0e350c6a34d2f8f061bbc04c8097012a024c69787270c5227644e28789177e351e4f88c2913a934be2f485cb0dde1c4c44b861913aa04346874d2d80f201544a189851abd2f766968d4717b934b669789cd0dde026404a805300ae34b41c786bf138a18a43934d4793fa19bc6978d4190d2026404b87c710621fdc4fa87c913d92f765ee89f09a5f273469788971a8134be02980571a5e1afa64dc0e106a92d3604b8095193627344268383071a0e244ea89c9111a2d326a0cad913a933f642287bd0f7e15141068d468edf17a42e586ef00f201544a1898500f6015c280876f108a2c0c6ae866d0a921f6c3fb87bf041a0a4264dc5e913c2172c3778c9b0c3e35042808b69108a1dbe3b6876f19f935062f485cb0dde261403d85070986356264dc9e1021a271464d8d409acb007405b8c729ac71eec1f94d61908217a403c805512862614222845708a227444ea841f07da0fac0b58d5f841e2bfc1494d5d80ee014c6adc0bd02d9356625f866d1aae21125b4c943130a2da26abc07700a60c6418e816c9827172c30f811306320c6c6098545004135561ca88509aa70c4442246fd8632211235ec3bd093917a63778099012a014c02b85e90dfa1adc35e888b0e4d1bf637e8cf799f227e2672c32310891bf637e8cf70bd22f8c3ca8099012e01e403d8cfd19ca20d26a8ccf31389353e396883c99ef221437ec5e90dde026404a805300ae1aec3938cf7112e22444ea89f90726341c37e4cf78dde02642f4809500a6015c35d8727112227e467b86ef013217a404a805300ae1aec393884b1a9b22444fc4d4b84761de25eecbdd13b1352618988449a8f2c0c14846fd8dfa27226a2c3171089350e3c489d8994f170c30b45e98dde014c02b85e90de21c4c65389e11832188431489f90d7a27146a0cb531099329e2f489e50cde16dc65389f90c5a277469fcce713b134f613683ce8bab006c00f85d4994f27943688ca69a730fd443c4d318e5e1d6245fc8bf00e9329e42685e913ca19bc65386a913ba27642db85df0c06143c4244b53872e0e3c1ca89d5139a2d4c4e44ca7870617a4389805300ae19bc4fe86bd0c5e34ac4e2839713a917a64f280950126014c02b89e90d6e1aec65385e91a6205041c1863113f218944f089d90cde16dc361860310a214443794d3193d2271469889f90c4627644f085b70d8634e461d89f09a731b0c2db8cd199a232de3c78cb69a6327144f4866f0d8a2f0c4e480950dea07344ea888d085e2e722f4c0f10bd21b143128d308bd31b1407885e91a63278466bc5b70c0917a64e285e90c4627e466b8c9b911a326a66bc9f9138a01dc4c2866f19ae2f0c4e48d3118562112698cb531a31335e69881131646335a698c9c501e201dc4c289cd022e34b400d80b71a6234e44e88d3b88ae325269cc84107da107c64d4d31908201e403b805508ea11dc20f83f110f21ec41494d298f1227c268bc077130a039c07081169a2300740b58c72999b03c41b14ccb812a024c1dd86311a5131be2db8cc08dfb0e341cb8ccd139a271408280e719951bbe63786fd00f601dc37686950ddd31be37e8d1718de34c45d189f898df345c68889fd0dfa19bc1c18d3918de27e2692c099012e3492637c099012e212c434878318dd34e63118d378f2a216a69ac077130a04c405781169a2f345c688866f00f601dc38086eb0cb234c44fc89fd112601e403b89d508ea21b41fa840d07fa27244e88d3386260fb2698c6fd1a2e2734697c84d1a5b0254049838307120e3c4e489c50c4a34a6073814a9a2f34444fe86fd0b8619bc04c8097012a01ec03c89851286345c4fc8d290706341c4ea88490f0621b443483f50f8e1274417846113a2100c4e4831106aa21140708b2315fe2012695c097012a333c2534d299a2e349e42689f89a4b20d4691c7c710d134864e88d1f880621b268bc6fd0d8219bc3118d15138a345c42f87011a3627a268ec46113a1346e4498d1999e6275268bcd1113fa19bc1d483a313aa30e44e44d15812a024c0868d13875e0522688c6fd00f601dc34f86a90dd5343e5df89c49a1b0bf419c4d0b829a193265cc4eb197134060618d009a1303841ac4d07812a024c1c1838d072e27344e2810d0c4a0522682c10d1735340626585f899ff336c4224cc98986141a37eccc90dfa27746568d0119fd340e3db83f29a031e0c424879513f133fe3ed8099012e33f43fb883513e2221466a89f8995b32b44fa4cfd8132025c4198871105d33ee04c8097110a1e3c4194cad99f227e444289ed0f2e026404b807b00f21cbc65687830f1e276440284d719ea20c2656c72f0f2e31c442d8767195933e64248cf798ba27b267ac7c70ead33ce0e686f499e3033c19e4cef819e33b626b85e699d70bf441e4ce9997e2762673ccbf13d933963ed880499c71cfc3de4ce180a6250c086811301d92d4e04b809516a5))) (q (ReplayFast.packedGroup 6 0x150c3314df38e4a1c7c0ef86389be31f6c43c4def883e2f5c2534ded83b2129a6f5c5990b1620ca6f4c82d0b1a20d26f3cc4314ed378e2a1873f10021ef26f0ccc1141136be1c38b0a9b1b29dc6c68daf1bc22a526d7cde314ee36bc6c68787151d37963d9866a9bc736344498a9514ee37863c58a8e9bbf06e41f64ddd8b521c925ebc87917ae21ea6edc7dd0fbe01926eccaf510f1375e14383ea917722ec03a4dd58a6e1ef26e9c2af052537462ce86f89b9f1a2c6e6c41510d9372e0658415067537260c2833a916f014449188b69b8f1b446e2c5b70c05370e41b87569b1b36cc6c64dc190860fb26dfc675151536f638e88349b7720b42b888329b7306cc2524db785fa03e41c383649b6b16b43014db3877e224c6c54db18c4e217a6d7cbab152136b60ee84a2913f227c0064b5d96ba0faa484c931121136ae16282c306c136a641d8cc0920f246449a89069b4f107c43c4da58406089a6d1c67510d1368607c8a089b3f0aac1f54d9d845e1ce43b24d9b96a218642e7816e9b330a3c1f54d9789961d6a6cac2e5045209a26c9c5cb108936460d6818903c5363e0eb8169038136364248a949b171e5442e4d8987ea21aa6c3c5b71515361654888490f1229da67fc3f307d6063445e40bf817e33fa486c9331219360e12083789b030c1422b83d09aff09141c04d7d8b8a1a7c43d8c311af7198c15d818d163e0192238c1bb037e2cda237c471010611ba6bcc789109135de07c86069aeb20e43b14d738a0a16242cb882e9ae311b45924d6f8d661ac40324d6b8d5a1abc0324495892a122c1bc4d6780c2018c21c4d65837e11ca6b0c7851095355e1ab8353032e03b26a1ca5d07fa29c26a0c5710b5534b63968c329a4b111c1b04d1b8f2a32725f4c04117d1346601780330bf133f62d88cbe99d3172c3334ce7856610e2672c2ff05fa28d2670c5c30c4617da66fc1bb0c3d336600e801f19c913163338669098a1522661c72d0e5e2b12656c18d0cd522ee49988ba989f12ec2a44c19805e065c5fd4c13805e00cc2fd4b0380ea03fc460892f11a11ebe17f83388e2717a43d7869f13ba0dd434c89e90e2627c43648cd313b11ebe2f48b030d2a27a44fe83750cde1ebc31889c51826216442986c91a563462609c9fd0d92346c69247af8cde1bbc2f483750e262c0c34a89e913fa27b457f89f10e5a276427a87af0ec52da63e4886895ff313c4f847af93e21fac3f689f50d92171403c8055128626143d78d2319f91ebe2e28099012e250c4c2805715fe1d1427185f901b602c44e2866d0f5e346c4184b2d84521da2389c5e90e261a7c581c3750cde27b44ee85af19d11c4e581878f0e261cfc2f483750dde014c02b86bf0b8a2114596873f0bfe261403d8505169b1fdc3bb4b2d8e7e15143368d5d07d22caa581c9d906ea17a434a89dd0b5e19bc67347138f1e1c4c1ba805300ae19bc58189fd10b6224444989e90d7e27543648c391392332c6a84b238cde21a2581c88510b51dbe4fa8c7110d11c4e3b7837500a6015c3378b030e2627a435f8631138a224c4ea86c919e52c0e3b789fd0cde35023b7c3750bfe17a434c869f0ede221466f885c8edf33644f643758bd21bbc03b898513c2172c5a689f916d218ac3b7861f16062114615837516462cb44f84b238bd230644f08b4d13f22da431585cb160621144c286ef0ede187c03b8c2b1286304c4fa8735164531963c3875a960727843778b4d13f217a43b78b6918ca1bbc2f489e10b9630645a689f90ede187c58189f110821cac0788b6913b218ac4e2869f13ba250c4c28aff022602bc4f689cd0f0e358459f8213195a272417e838706c532b64f08b4d13f217a45b4862b138a306434c89e906b20d5c1fa842f07062754639c1cd08fd31962e5861f160627c43958b2393b227b463287870ece1d6a581c07b00ae2c8c39f8d648edf278460c898500f62c0c261876e960730642f489e10b961bbc4a18985108a31cc3368d5d07d22c0c65687db160132b64f085e918321a7c65689dc98e7278460c898500f612fc3b7c76f0a0d2da62f489e10b961bbc5a689f90c2e13ac30c8943130a350c0898b69108a1cac57f89f5164631cc4f8885b0fda1e0c3b14c7393c21bbc5a689f90bd2172c30c8d430226306430b8b69108a1a644f4869f13ba34544e28ce101e221d444489d5039a31cc1b78355198627241c8812a96d3355c6b38b6898e701dc0298943130a01ec02b88411a5a31cc1f5816c9a872d344fc8c19110a350a6b3c4bf0cd9350e4e686ef0bd227842e58b4d13f2306430c86171a422754228885f0ede0e0c4e680f100ee26146a18117077631444e44d43930a01ec00e85069a432224664c3bf10bd306660c8b4d13f2278402980570c46189c35f4c19983227f43378d431ad627246648d210cde17a437789e10b96186430b8097012a250c4c28b03097e12e433685f907be0f9469a849d18722752664c5e918321bbc4f085cb0c3235ac30b898500f6359c0838845164633226b6c89317c531ce63988449acf27344e482fd0b9618640788077130a271408b8387016e0d8c03d80571acd35ae5a68d4713f1359e22284571ace27426b4c89317bd359e68883f3108a357e3dd866c9a8f0ee46ac4d438dde2d344fc8099012a014c02b86bf11221c9a60cc9e1169a27e42f485cb0dde) (q (ReplayFast.packedGroup 6 0x271468a89e091d70564475827a9d7f16bc301803b09f53af63978aa09d771a9460a4eb992c639144a34eb79c9238fc37a4eb58b663ace39d883c9d631d1c14287be9d5f0fdc0e3847e9d5b16bc41e4eab83961bd2754c2ff08023a9e068833a9d4b006400a80409af721ec43b8d7b0ccd3a8e2c88c4e9afb05341e84cad8d3e21ec43b82bb0b8a304c6be8cad032e019458f866b01623842656c2bb0b8a1a7c60985fb0aea138c03284bb1959393e0618e4e8cf319e471c4ea18ce23a7e2d88c3e9d3b1a1c34188a08bbb0cf441b85dd0eb53a6e2f38e9909a622ba74cc5b30b6a226a74bc6831cf539163158e449d2b16c43388cbe9d2703c459b4e918b7e228a747c7d900a224b2746c62310b53a2e4f789b3116134063ad8d0106793a262e186251d0f043430c4e858e763a0e2de883c9d0318942fa4e7f8ce639ea73ec393109539ee2d086f29cf304341bd4e77922222ba27dc5af09f620f273ac849155d39ce7098e349ce316bc3014e6f99a62aaa736c3f71bf62862735cc3b144139a61e088629ccf165c2824e6581ca17f2731c5890b55398622d84591161397e17f8e5d8b6e20f272dc84106f5396606a88a51191395e3c7885c9cab18c4729c3af10bd39460aa8afa9c9f0e0c19d4e4d8c623912725c8c711653926048808d0df1391e397883c920b241435986b115ea2e0c43c490d8c9a243432549e593ca006400a8017120513ee30186f3096615fc2f085df019214342ab84fa9c870bfc41e4bb9977216bc7214e458782217a721c6710c96160c487490d8c06181448681a7107a055c1808e419146235a71ec1a3014a05dc0ab490d8e5a1ccc71e490590ee21ec2198af489f71374482890d11361ce427d490f8e661cc4396803b0bbe327c26b80c9121d38fe0e788a911b538f601d8583121f13ec006890e9c771a0c71cc4d90bbd38de71b8aa70da22a6a71bc6c50d922a6271ac30506c138ce14087c09c6317e425c861a9c5f2ae433a8aae99ff0a3c67f4e2d926e260c56c897e9c5703a421683549c5303e43044e27948e1f245214e2584861e02711c28f1bb61efa710cddb0f79387e04385911c3b1f144c682909c3716542c884c89c33010c01f861a9c2f06f408e4c4d8e6a313270acab70cea2ab2709c44b08ae28da708c1b902d9383e28c89ec9c1b330c705c7c90ead382639787569c0f020c3764e05806200bc1ab46e98e8e0c5442246e78dd202143734e03810201f43764def901e20643de4da58b8e1d144224bc9837a047a4e0c7410eed26f64dc86bb0be926e62fc81990be926d618b85c9108926c6089837a935b0aa43df49a9920619d44b349a580c205b24d0c031005e0d6a4cec04300821e024ccca43075e28424c8c4e30be926363de82af0f8926264468dee8043258c010498592be26424c1c957131925fe4a7898892ef25fc4c2496792d6260a49bc97b126d24d64bb89349267256c4994931929624c2497c947125d248e4b98922923f25bc48f491d92a62472481c967120526562308bc88113250c04448f9928623e247bc94111ed00f6016803c91cf008c473493b80623692024c02d009101160458044808f022c0234045806a0112023c035008d022649d8088803300640444017802e022200ac015011100864d2802093232684010498d933200824c4c991004126164e08020930726b40104937937a008249ac9b9004124ce4ce802092632634010492f93120082491c9b50041247e4d88020923b265401049039352008247cc985004123de4c1802080ff01fc010407d80fa0082021c043004101060208020807b00f401048e7926e0082040c081004100fe01f802080a3240c028400d92060032465c9031195229e49188a680eb24bc03a48a9925e22a2452c92f114922d649888b4914724c445148df9262237a467c931119d231e49888c6915b24c445648c5926a231245cc9331171230649988e68b83247c2e048b9923a1702187c8f9061d22d647b830e80eb230403a405191720142459c8b300a122a645a8050801b22a400648a7914e0032452c8a50019228e451800c96631d1c5984e018e5e2ce2091c387024537fe3c38d2c963300dc58c4b1780722c5a5ebc09517ad35ce0218d72817f02f405f4d118ba6344260bc88d182d2f4639a8bd09ae3010c6b84d7f863635fa5e2c3131789308e3a18c22820300dc0804b2b8e7e2caa173c08f05cd073e04681ce81ab009c06a421b8052086a10ec029043903fe01b80fe846b00e411a4233807208ca27dc03b09f5137601584dc89b700ac26d44df8056137a597c743165d011601280448b4702442d14047804a011a069c02701a536961558da49b2322246d34d418132350268ac62b1a29301e0218c06983b00cc60e4c2b807e30aa282c0430a09142602185088a17010c28545078086141a272c03309c916ae04c85aa81d700bc07540ed805e03b2077c02f01dd078604a81e083cf02540f341e9812a07a2024c03d00912cd614c8b3483c702540f14b2580862c9208bc03f022d046601f8118823b00fc08e411b807e046a08fc03f023d079604a81e48493010412444e78066139a271c03309c513a601984e8844f00c41134c59812a3642627c567189d10f6019843c86cf0d9c1b18229107631643bf4dfd8632360a6fdc1cd072211fa6fcc19b0d7e37de03184429beb) (ReplayFast.packedGroup 6 0x16dc63a8fd6921f1f6c3de436b92c625ac007801100263f344bb86c90112210c487869f1a3218c4481895b125e16dc0098011001e330461d860312fe25cc275836a921f22144b5895f0b5e017402c86b70d9219bc0098011001e243c4978fc3187e24c27e1c3111982253a487c95f0cde0bec02d80130022003c7e1890f12610dae420836b10b21df27e6c96b12c61b244b180890cde016402e88650d76210c35f8d190026003c0088631125e1e544ad8fcd124613d47e88e29129d3f460098011001e0c445e489311872255a7e6c96f002600440078fcd10d21f243fb89349f9b258c421884100b2004c008800f0ef21ddc1148505010a16542c7866d02da0c4c18c89311b6e253a044c96b12c6210c0098011001e304c4af808912ee25bc3428fcb8b5e32fc4ad4bc987522d625dcc68517612d7e02d805906260eec21f89a095a313642688afa913f1a1443640898112227c4448fc910f5227e0448963002600440078ad1113e24c2568c96b1086304c4af894f0b5e1b24660894700b200bc01680130022003c1dd8cc501e205040e18ad10dea19c4481489f92c625ac4218c1312be02244a785af0d920bec660894700b2004c008800f113e240c5688fcb10862f2408f81b50ccd2b4642181e5035a3f14333490f8d9216bc49c802309f620f430186f30afe243a44fc6c90b5e24e4011867109f620f45dc8602811325ac4b186c91086304c4af82fb127200bc01680130022008c0078311063224c44a9808912ae0fdc2258ecd075a251c66283cf07a203c444f81410ce2070c37a40899086304c4448b5f0c6e222443b87c707520c644218c1312be0044007801312d6258c36485af05f621044a1805b00b201744ad8fcd15a23f4433389030ce23f4c4b78e011bfe3f5449a89730a0a02244018f289faf30ec4914fd5810e0bec0098011001e38046ff893512e6200470e4fd3801e004c00889030a46192a7e8c8430dce1bb47e7c5910cd53f36017802d03aa04240a04fcb805e00b41e181409f930044007842f083e0c8a7e3c8430c4634627e2c1b303c93f0e1dd8fc3086e19bc34f86a30e2601944af885f12de18ac4ad8cdd12c53f0e4d0887b0e262c1a7b0c6211ec134c610c8d309f830eec7dfc0e706a93ef6030805f0fd13eee27a8d769f7310d421b80649f6f109c2148d6f00ca15d443b4fb582c619aa7d9c3ed055a0fca7d8c2c903ea09e26e9cd3307e20b646e94faf8eb23eb641c83389f5706cc0f04fa98aa2136a7d3c9e9002e00544b34af9842e2be25a6c73f16993e962098fa38faa21aa7d0c733060220f27cfc3a306f13e7631085f49f37100c19d4f99836a045a7cbc7410e8624d27cac363059a0d927c9c241075a099a7c8c0c506060cea065c40d07220d0419c80cb018a20e418087590eb61f4c3ea84cf15f538764208e1c9f1f005c00c803e9f1b077c0a54f8b8fee1de27c4c02f006617f2605c5a718153e1e30d8595180d3e1665a895a9f0716a43944f8185ee128a7bfc5b10c993df605780ea9ef7222c43d4f7983de0a6c13d41f383e608727bbc8951c993dd644a8b5e9ee7077c3914f71872230d27b7c4b909c53db62e286950bed3dae25f858f0a0932d60678cb49ed316c45ab4f678dc21b7c7524f5f8e7a20f2377c6ef1ebd3d96017803312be1aa42fe46ef812a026437787289ec71aa47b0c5c30bed3d7e04a80990e4d3d76028891a9ddf0bfc2008eee9eb7033c2f14f5989ea1d8c41b86029eaf1e3c4304f558d16101c43644df89be24244594c3d8cde30f27a9c5f51ea312ec7a7c56709c53d3627a851c9dd716c42ef44ef89de3baa7a5c1cb030a1bd2589c21316253d2631285f69e8f171434f85f68a4307f42904f458b86171471b4b6f8fe62dba775c5b90c05227e1fb82ff0b5e180c77b8cc5107a12cc0d381fd113e228c46688d701fe0e147754f4381e23312689c10d0c56344a7a0cf2519c13cfe6708f2518613cf62c785489e573cac3314f3b9e0e0f4279cc5d3063a2112797c6771e5d3cde565872f15813cd622b8b0a9e670c6c798c74710893cbe0a8864c97b308a45ec4f2d83720302795c1b90cd5156637c85590de93ca612387809e4f148c3de4f25831602c40754f23831617ea6e4c2ff08023722790c3f707a13c7e31e86189e3b024404686fa9e3710144358f19853a0f3a78bc45b08b22ba278ac44b1e270ff46394f119392005400c801712613c3e46d81a3039d36fe3428dbe9e1b19ec68f4f0b8b8617e2784c6751a3d3c1e0d380a502b13c16781817d07a13c0e34888a912413c0600b89369d9723647654e4b9c96035273dc6891cf53bee3128efa9dff1fb45634efd8b3e1be277dc10d06f62e6c1bf831b063a17d425c80408a431e7c13d4025804e0094290812c9df315942d54ef78b7602943024ef591b20562779c00700161702778c8d3115d3bbe068833e9ddb172c3158e869dd70bfc754833b0192056236ac6d50c093ba636a86029dcf1a1468f4ee5861a226a771c72f145d3b866f485aa9dbf1b246624edd956a1fb455b4edb88963b3276cce9d187e3b5e2d985b5113d3b563648ed38b5e3302768c20705213b3e75d8af508613b361fb8dfa9d9705641e84ec9848a140c7524ec787a235f60a68666895f12bc41e487d90fa199c1fa8d7c9d8b16d406485e09d8719bc64f4ec1939a)))) (q (q (ReplayFast.packedGroup 6 0x33264a780f907fe255c0e68385019e04aa654c94f05fa0ffc4ab83851d36332461a8e9b1992033c1ff89571952348274dc94f05fa0ffc4ab8385002600440078977081a3aa43168e9a9d530ffc4ab800f0022004c4bb8ea91d7319bc61c4ea987fe255c206894f05fa0e14019802f0bfa3a6e61a895e9a43004c008800f07ea10344bb888710f5017602c8033005e01742fc8f890b8a1aea1ffc3ff12f60efc68cc7951fad0ffe1ff805b005e00c4622894b08320d6266ec7ef11753116622894e9827117c07a83629353004c008800f12d6304c4d44cad8f16212a62fc033005e1a7c604c5c50bf525064468c0887ff253c62f83ff00260044007893712ee004400780131fce311449843ff801e00440098c5f12ee253c7f389311a4225ac1ff8941070e3a6c0108ea1130a254e31189438b8634624a0c94f001e00440098c5f12ee34844b583ff1112251c75c89410c62256c4af867119b90ffe4a7800f0022004c62f89771fce24c44448953060a250c4818cad12be0ffc1c38ea887ff003c008801318be25dc444894f1286240c656895f1fce24c44a9830507fe033c754ceb90b5e2eac4918d4f12dd337666e896e9d37254c22b830516152506017802d001e0f04722814b028e075408f43ff91120ffc4a38eb90782115c182802d00620d8c1b080f104523fac4a0849704c125064448ec310f50ffe4448011001e004c7f3893108ae0c1419d83f510f619bc61f830506760ffc19e8ea912b60c144a0893900460d840f68e9a9a43004400780131fce24c44a98457060a3e347f88d209ecb004c008800f0c4e18cc4b18f85125d33260098011001e26143168f6498bf254c4a78c5f1992252c7f28fe312f53f964a78fe5109933260098011001e3e344d08f8d08ae0c140098011001e33247f8c6270c66258c585892e999322546644f8d805e00b41c183870712251c4bd86331f19317e4a980130022003c4b58c5f12623c244818d1f1827004c008800f0d0a304c2e2898498bf016c01780130022003c0188fe306ae317c49b4fef895614ba480c0fd0c09105e4548901082d3fb6283861e9fd700bc01683c102813fa60678f9a9fc7016c01780311fc53f9e02d802f006210bc1ac4fe580b60e0c1c48e0512953f8e1da83569d5f10641f5444988923aba654c0130022003c33786991952240a7f0c2171dad0bb611f82ed05c53f7e11e846706fd3f7614687be9827004c008800f0cde1a1460989849f8f1d3c434405b80b60e0c7e34fdb8f1624ca3a7c83d0e9e177a7ecc7550bcd0226424893680b7016c0444fd7805a00c47ed405b80260044007805b126e00b401882f9191e09aa5fbc1bf03720fba044c0130022003c044893112ae004c008800f00b62fdc49b4fc780260044007805b1343213449b408986260c444d083f501123f1c0448fd7002600440078311129e26841fa831312a610bc7ec89769fb70be41354fd980260044007884310da3604337814d1826199c4af867b12053f5e1898953002600440078311129e26841fa82fb1086250401186c11f8e10bc4bb8f1b10da21ac6c0866f02fa158460988af12be234c342867b12d6240c78386d9198a258a7e3c0130022003c02d8937129e254c016803112ae0e3471a847d04520b9413040898622253c189845712a5016e044894b06263f1c4d08fd700b601644428893087d3f5e0448d1b12953f563138fd3912a2f7a7e6ce9911ba086a7e3c0890772252a1a1c7310e66226a044c00f0022004c1a18977110a02247e6885b0c4e25ac009800f002218ac497885d1f8e257c4b780cf068625dc4ad84d7077e255c1d6894f0bce19bc43d83f508a237ea7e6c96f12b602247e3895f09ae1e0c007801100260d0c4bb879312461cb47e4892f019e1d5c3e388770cde179a7e4c62b1e6b0f0c42f43438f2a02247e3895f00260044007896f06860e0c430862b0c4e256c497896b1a5b135c0678b968687256c0448fc712be0d0c0678947190b18ac5afc3c310c10d0e4b780891f8e257c26b82fb00260044007833b081a260c5d38b9712d502260098011001e258c0448fc912be0d0c4988b5f125e3e144b74b5f878634b4044434386860224017802d190a251c3198b5f07763e32642c9630622253c1898953190a0bec79a4fc9908618b468c4c858686022402d8059070632144a58313134210fc44a8d1a990b0e0c0448c85128e34b6319889110bd32160078011002602241c3839112fe260c44a879516cd0d0e04489631086016c02c80130022003c4438fcd182621dc43d895f0f8e0d0c42e885f0f0618cc497895b190a25fc188831908722eac4b78d2d1245321643d82fb06ba3f244ab838b1fa6252c1898c8512a53f4e1ae88431826257c0098011001e0c9476983230d822c74368890286870d0c3608089110e3f3443d800f00223f544a788431826257c00989630b5e0f0c660892e8687003c0088089110e3f3443d83431faa0c8c0098fd3163a240a7eac34300b6016418c83a908713f4e7e688431826257c4b185af0026004400783ad0786253c4978fd18da233027e6c0130022003c49980890d52257c4b1896f0b5e19bc65f4fcb8da2334a7e1c4f50da2180a1b5c14b028e06bc0f2408992c60224337836b12be3f2c4b7436b86d6258c4b5800f0022004c7e689770d92022434f890312b6) (q (ReplayFast.packedGroup 6 0x10a45d4501592f610dc43d4fad9f5a1d6a809c791202308fc3bc4c8b8fa6322a807ce571489403673d86f30dea167c0c088b0a017273400b8015003225fa804c88d05f220d2692ca7514c234945255007862e1cfc18a899d0626387425f87910eed401601580290ebd400e37d830711454006028892d0fad3ffe3a88fac9f9f17147e78c309ffb17242e3892e9ff7271400b8019002a24ba7fcc2fd1a9d3fde17e838506c13fd60e586870de93ee6421837906fa3ede0dd81189f1f0d5c05a8c1e90b3025c049826510b209827b3c07900ee01ec2d685c50c061b0c4f2400f801e3eda77dc00f1f713b660078f669d9f003c7c74dd9801e3762482c00f120935ee0078d7a9d93003c77d4ea5801e3b3a218c00f0861388e0078ec89c43003c7524e19801e388a67fc00f19fd01fe007807e9c07003c7014ddb801e388203ec00f00f900fe007803e8103003c0404041801e01026b7c00f1c31010e0078042933b003c4ce4bd7801e2f5a4c4c00f131135ae0078d6e9aaf003c6b54c2f801e376a60fc00f1aad305e0078c2e97f7003c60f4ba9801e2fea5c1c00f17512c1e0078b82960b003c60b4af5801e2c1a032c00f00c922f600788bc92f7003c57a48ab801e2c12023c0cf039a34644bd812f1db222ac0234ff38fd61e8a7f8c19b031e0fba7f5c9231922247a7f3c57509c53f8e27185fa9faf159c2a34fc5831a05b27e1c6a91f27222c43b4f8985560a427c2c42f032a21ea7b2c3b1093d3a6e0c884a29cab063c0b74e0587720d5257cc4d909a22be23bdc73f0fee1dea6dac0f70dae18126c5c3a508c237f268cc21706020cf2666c3a506fd2d9608a837a93531e545a249a18e7e200c7ee49738faa103c435402d836a0462011c80b0e49004e3fb873f00231e445f7400f802600440078023005a0eb44b9497b881208641a0496f89ea01724b5c6e50c31258e2db8fc292bf0b44252495b8b6e3332017c5890a0d00b6016897b1a3200ba4abc0f116c9254e1148266805f00440078013005e25ca02dc5a7105501660e6812a805f01644b58891005e257c02c896b0022003c009805b126225bc7b2885e80671a1401940599b16004c007801100b222144bb40598022003c009805b126200bc4af8fe512ad00ce654883b187d00be4ab80130022003c4d0895300b2258c497802f112225ac0e686c9110a25dc4d486f4805f004c007801100b224bc42f885d0c5a256c4a9896312d61b240e680130022003c3c7892309ea1bd44b586c9006600bc3378db50bf5333636886049343004c007801112e700b449b47198d8a33ca0a3c6c50de900c62db86c30c0900b642680130022003c0168719124500b61c180130022003c4b98985028e24dc011802d0062268238cc0130022003c4b98985028e24dc648896e828f0e0c0098011001e016c4988059125e0e4468c898280bb16dc361860280b3008c02c802f005a3954318814b028e3e240d7871900ba22240f24c5f8d0a32ea4b9c97312f61e541c18fd718be255a02dc05b1c09317e02d80130022003c702885d12622244442896b1fca25da622c7931f2525ce1c1896f004600b40188c9112e626861208c8f04cd253e2d786069297198c4a3c5990f79250e1d3810d178124e6086862916a104b6067812c859b1f1c57842c3859a0b0a0fbc1f703da0ce2161c2c308f91bee18485b51079160637d85810b4512d604e8afa87ff133457d40a5884a0d62011c0a50046252c02d83831c090a7e33d886c83f316c433d85e0814b004c008800f1342008c4a5805b005e00c41dc83568047253c17e8c4518be251c1ff89571d36008c228838500b200bc016836301e205040e180a503c9008e01181b118be251c016802f037607e2011c3ff188a008c62f894700b200bc016800f03ca047c0fcce9b0281050e2048339053e11f2052c1ad0149008e1ff8957129e0e1462f8947002600440078fe3004502961ff8957129e0e1402d80130022003c23f8c4907ea3e12011c3ff18be251c6228ccd0216250c4af896b001e004c0088059005a00bc0a18fc50c32172c48186710b5a070c0cf894f05fa255c1c2893900461144362883d1d4e0d8c1b081f90c963dfc62484b5014a39040ab4f0b8c4a3c2a7f2c685187133361ff8957129e317c1c28fe507fe255c4a78451188a01640f28c5f128e0bf41c2802f005a33327f2c947002600440078fe38c5626827edc28d07e5250e31289429f1b22844664ccd999a050a622c3ff12ae253c22882fd070a333462f8947001e004c0088c45004218a4017802d1d36051a7c2c3ed12393a6e007801300220ffc4ab894f18be251c1c283c3126e212c74d896e99930b8423a4c4598be251c62285ff0c660f0c6644ec38cf630e2754c40d08f9113e17e8385089e03f41b142158812085419c4ea788163a9a622c0130022003c6224c49870a111c6244e9b802600440078fda999300bc016800f028e052c0d7811e988b311449b4c5f802600440078c5f178624da62fc94f07fe255c2288c5e9953103461a4c5f87fe255c00780110026317c4bb840d195225ac0e6894f070a11fa62fc885001e004c0088c5f00423324654896b12a6257c06783ff12ae25bc4ad84d71bf6179c1fa866f10f533261ff895708a2253a62fcca912d6253c0098011001e33244c28c5f120634862db86c31981) (ReplayFast.packedGroup 6 0x24c4ea80ef13d21a1444983bf1a55024e04c80970a3227243f589f9012632dc4f8872d0f2a324c41782130f8e1d6261bc6311ead2bfe3648e7093f327e463489f913921fac28c8aff10910a8615082e696271b3477e4aff8ede1e0c5f749c9939232c428c8cb715fe2722049c78300aa024c62e89f9075a324c589822681271e0c04b8093186e27e43c289f1073e309a61bc9d90f0e41424e8c72d0ec900ce1c88032939303bc4f48c3713e2272482589e0939321244fc8c3713e21cb428c835d01de27a42ff8ec1039a1d941148cf719a203bc4f4847900f201dc4e884731db6272467cc3111f3d33de07789e900f201dc03d85cb0b8627944ee86c519ab19c437a4ccb8b961bf261bc519196e30da5a9c7c90e5e31b43ac83f504260d4a589c097012609ac1008268939b09ac1348201044d271625f85068a33273428c89f9071a413a2f4c7db10ed14663ca89cd08a2025c049807916a627144e483b904d609a411082490bd22784665851913b92716389809701260e1417e8ff719aa271411489dd13c209945898ce096a71e5422880ef13d201e403b807b0d821b2436289e113ca2d4c788838505fa33541b18e9313b92d4e2e5871316a5271604b8093070a0bf47fb8b0b045227141e182689997332c4e2838b1b522c2a28cc795012a024c2d78cd51982180c30289c9138a13ac0788b7b07722d3428c81408bd31e544e680ef13d217a44ee8cd51392346c5bd88850c5627f468e89c499ab025c049838505fa3fdc114826504d2084c1e18cf1138917a63898097012601e402a8057203e170c3118ce109c6007c25c861b1a6a345c43082270f26092413040ef8bd203bc6a64cd18ede1bf2427c40d06eb0bf419d40ef99a203bc4ee8375109e2784683884c86eb3344077837513b933462f4889713a91bbe00d816c8bd303bc4ee86ef0c5a33da1bac62f1a1d03be0778cd10132025403c807700f616bc2d889e106ea279431486d90e4103be66880ef0c6633da077c0ef13aa33442f489fd012a024c03c807700f61bbc44a89f9109e0dd47ae89e50cf6178406183bd0295331e20884d38d1e21b2077c9d901de27e466a8d291091052634684d30bbd03be04a8cd10c66024c2eb871301321c8436080ef077605240788cf9198d03be1e180950126014c0a58149015e03ba68ac3af10c133e604a87130132334431987210d8217a44fe847900f201dc03d8d150db211d44f2867b053e30e45d88f7f07ea27244e8814d1a653356668884915b21e0c66a89cc99a333e469386ef0bfe175c31c8cf91a4e16bc4e28099012a1c4c39289d90d8230ec4f885af19a1415e5a584749a4f349c6a650558ba22112829c38b05fa1d9a828ccb713e1357606783409a4f211c67c85ff0bae349a69fc3a51b052c362e98b0c9a4f18e44274cf98bd227f404c809500f201dc03d89e106ea33e44fc86270e421b644f2867b0b6234fa5a9c76f0cce21141898d5c93eb0ff443545e9911617a23b3c45116151d7e2a286628bd31bbc2f487c713ea27e46938b53138a18bc4ec89dd0fb627b43b384d70f161d7a827ccad13b1349e69389f58dde18b44ee89d90bd21f6c4f684d70f8e27d43b3872f0eb917a62f488769ebb026404a8f5d0e4117a634c85e89ebb1b647ae504d86ae02bc60f5049838a1bd281dc4c30a0d3d7642789e09c1f0e0412a837a9aa305ac1f84cfb8fa621a2634cc9113e1315e42083a506f51dbe3b789f913b2315c3c589ec98af1dbc61b48f99eba168a44ec9190b451ea633d88688edf27b403d807900ee1ea402b87130ede354470787470e8a23e40708f1119f6276431189e118ae41223d4c9dd13b21e5467d89f118ae1dbc04c8097113a278463485af09ea40ec3d48603106a1b2444889e8a077026404b882f18e31f1c6ff489d98ae1dbc3958099012e189c31589e9138a31c444e882f0f8e30ca44ec7130132025c3d487b5106a2274442889313fa275468ec68519e531c662b872b13ea31c46194cfba076315e57f87830ede025c049873f0e86315c3b88d1d10ae09a262bc099012e015402b8cfb18ad412e3648f5913b140ee81d876ea09327c427a874700aa0c94113876f0e562cb442c503b8e7e31a26a8c83f208217ea3b7c713107e015c3b789dd208217d23b7cd370e2620fc395807b13da2214449889113fa27544f489d90d0a40ec3b789f10f0e334c61989e10f9227d43a3874511f2141c30d81071aa11dbe4fe89ed0e7e1e3c3b75047897a139a81dc83f0132025403c807700f6015c360903b0e4227844f486170c321b1444e84c313ca15243338747016e23e2822c451071631ca44ec83f1139410e0b5866aa08312f4271503f897a3f9a68ec0551a36089c42c40bb85fa0bfc68e89cc817302ec05c884499ab025c0498241075609a2187c8a5061d213e66a89f10bfe025c04a809300ee323c4268383109e2714134814b02920904057811ea07b1f1c417503b8132025436086c90e4227a281cc0e70bed40de3ad8839067940d61ce8354a0670be441650318f2a0eb442e502f884a0c4c1f5502d95ce3d3a815c01d01d940a614787c2a04f0c4c1a990258842108c03250238f262dea80fc5c3203d40862e986e502ce199a80fc6230be940762bb819b00c93a462de8e90a0370c4c7df5019a02e1abc6ab8ba9084e21e280bc87b10ee))) (q (ReplayFast.packedGroup 6 0x43661fa8c7ea1af31fc54d50c7877e18b444a885ea18b170c2e3883f21ae212c3c190c5218e399c54f50d78b86210c41f838321ae28f486c88490f0643148638f67153d43662e190d7147a0e0c2e485c70042210c04a50d78706170c2e485c70042210c1c4838f144a282c0738adc85170a2c00b50d590461c8a869c84301d20d62868c41d08360192867c87f219b10a4865c42700c9432629388b0a033222c80c50c78b86431454f85c90b8e08ec0104e678ef2399c3be50c58b861e2453c50c388c20de2860c16f00ca06dc213828307d540763fc87fb0029014e029901ca04f014c813501980a6406280bc053202d003e029800e9df7014c77d4ed980a63b626ecc0531bb1241602989049af7014c6bd443180a610c2711c0531c4538660298e1899ff014c67f4ddb80a6376a00bc053002d005602980148033014c00c498980a626226b5c0531ad535c60298d709aaf014c6ab4c2f80a630ba60cc0531831305e0298c1697f7014c5fd4ba980a62ea25c1c05317052c1e0298b06960b014c5824af580a62bd2024c05300912c960298b2480cb014c03248bd80a622f24bdc05312f522ae02988aaa17f0a9c20b4e5587e20fac0db8e54a17b16cc2da8b16a177014c67b80150032005c021877ea1731f6c3e050b780a61a8434e8064a16b039c0c981951f7e210c2fb50b39166053c45f4cbd8e5e32f2858c2b7044d42be029804904c142b61d58e78a1570e447c850a980a63bec43c82b906b13c0602980191e01429e3e48dfea14b20fc851c5750aee17ea850c38d109540960299024a13f0adc84ec19b087d426e15d82b906b542663428b68804720240114f6780a60df43be8f670ef1425e0c7881ea12b02bc08b4ddf837e377a849c0530d4e1aac03250918d3a19aa847c7c30f7a0b6c148508d82360702845c053002e005400c891ca1131ef484487c0918b231446650898e8e0b64148501580a6405443b4ea580a6222475250878d9230ea5eec3bf17b93cb6420883f037a3cb2842c01f0a820a4a841c0530a7a019434d815d0ccd42063c98778a0ff044c1c0507d86420c7c498507b8a0a3ea600e8118903f06d47d446d38e46207c39046918e5e31b43e48b690fe21d646458187054622a4450892115d21b3c3698690a0f3058c1f8507785a620ba83ac38f143541ce44b9032a0e3077c393506f9f6241b646088aea0d708a44e8506980a620b441582f70b52355c58388808223044403e506783760302832c7c70b3a20aa47cc6850d92334c2d78cbb193e180c434886d194a13640c184f90faa23e277cc5871df1418e22b830506d14186029870d03ba30bc4184c21847a3082055c0ab02ad417e11d8266a0bb189c30b505b848e1de282cc59517d141463f68a2ea09f13d43f68bf89c171cbc705504b89ea2fe2814c4f520271e1c5fc5003943a0c1450d4fe98ad21522361c6c30de5320e1c28c829fbf017c35f4fa9816e05b27d1ca1f143627fc50e8f9f8716111c7894ecf80a600547674dbf9b7e2a3433d8aa695fb16cc10b8afc9f3710f43368663031e15cc35f4f99847a0de202cc0cf072201627cbc19708853e260298017003200544bb4f6783762c927b1c2df19ed3d7608a861899ef014c67b476787161d9a706c7971c1934c63e68d3093630c744d846b980a6062c03246b58d6a018435c490d8b6e243277ec83920052be60148af89da30bfc7cd4ec985fe3fa2718c5c71c613a2e4b88e8a99530e446544ec18b863b2270fc5991c3d3a4e3ff90129c4b1d0c7124e218e8e40a26e1c3a51fbd36be3108f629a9b12ac7d44521853a148269ac2d71da127162c789c49a57080c7c44d29816e3e62693c73f1f2d34760298017002a00644914d1780a6005c00a8019130500b605b802c9a1f014c00a8019002e2672686c241158d341e06d80c097d3014c5f44cf7802e3882668ca971dbe2a9265bc41f10f532c622b8e34992b0e146864c9386aa030c2f34c5b838e316a635cc6304520992634cf551cc12d7e36286750de527f60678387067927c6306885a93db14143be49e9862204341d0837c93c3006c075405380a627b24eec0cf070e0cea4ecc0f10c11275620689c988a2048a4c8c0e710b30edc1ab476f81ce18ea389c50515c51996201886a86cb141459742c58c622d7a077c4511fed02ee10482488167109443f4099851e1efa04bc0e706b1025611c83788127111c64a407b88fe121416282e680f3370c2ef407785fa0d9202bc5fb0bfa170c31d4055880a3e8a029cc6b01262754449805301262eac4ea405393b202644ee8713012627543b7805713e21cb43c389c91322014c00e85c909c617ec059884480a727c44fe89e101de27a44ec84f50c6201dc08c80551ece014a02ac097012a01e403b83b5094a129c20c8477165a2d2a029c63113fa01dc08c89e101de01ec3768713012e025403c805500a6015c78880eb0bf6138c00f84bb044e21641d48bc1094a05b405d8665107a16dc4f2485980f2092442c4c5d85fa36ba4c8c09313aa02644ee89c90e26014c02b899118ba138c2e38bdf97be17da62ec5fd17bf39345ef80ea932300742e4899093fb1c4c029805719c2188c80f8e4517be138c4fcc01d01d52726049889313a914664448baa813301e403b809313aa02644fe8889012e02541df84a5094e107c81884768133) (q (ReplayFast.packedGroup 6 0x26948e986631c3e1664823908980c642224d2c43d134a006433584e7107e018c8474e3385c238cc8445201802a02228ffcb0d10a6198a8fdc0150b22410e2e99042891b22542464d0988560c5c68451c78c3e185c3158d28a2ff297c51882ff07a13c866698ac897bf2124827485190a2413a012c02512892b5e5278a5b1f76280a49ac2ff1e4102f68bb84cb0f062b5c2e291bf017a45540b583db02c60f9443f88530cc645fc23189351e8e471c316889517bd471e8e38e02926b1b8c49a517f95ae171405e917722aa05ac429866307b621fc1f291bf0f0647ec23a807f097a45fa8fec899106147ee265846b23f61b6c49ac019126947ee2e28f47108a12f470191e98c4635ba7a3c4cb2331214e62784bb010102f656b91bf0b8a11143c191e910fe455443b83f5239206342458f4702da207c42980bd1ea2198c383847308de021c16e86ed0c4a0df41c1885114e62ae46398a16a3f340e42fb909501c244bc30d51f786220d5a8fac62123c947ce3ab919ea3e317148f7cf510cc5478e2e291e30cd141468288a2c9c171e0c705504f95822b2c5428aa3209e2b1a8f6ca4b233728cc5528c5d1431382e265919a926b3e2448f8e0b126947ae3718019002a35ba8f4c795233b132c3c1919ca3cf212452f51e58c32329c767811309fa010a8f1d1c90bed478638287071061477e3328a30a3bb12e428251db959a1fb456451d9a31a20c44298898a3af0edc1aa518d8ada16aa56bd18d087a13942e884bd0cd60f944224ad395a629241c28a7295a72b4c56b51d590963144524518d887a46c48c6843d0cd6174427251d38ba2174c04049a5803200544d284e6a3a30bfc75651cf803213928e6c88d1061472e7e2887ea39302c48d751c7897a21128e2c5af16ad46ee2e885d300fd123642f848d0e51463627284e9003a26928bdc06100c610fa8bbd17b22ee46fc00b91bb0f2a46328e1ca6d081a28aa8dec223057946368de917722aa0f6c43f917b237e005c23584630f221e0c2659195231a29d48508a4aa31b132c8c651bda2f645dc8df91bd002d47063078504a37f06fc0db8c30a37b46ec0419177003e006c271806102da45528ddc747236946e61448210a36f439442551b585c20b643df51b3912e20c28d8c1bf036e19a28d7c18b02d945ee042917b22ee007c00d84e300c205b47e751ad85fe2dfa89acab514b629bc89a8a2ca3572a4c39a8a90a353293c5298a5b234f468461d51a58856468e1ce8352a343294c2d78a50a2e745cc547517b8f2a45ea8cfcabf153a2af453f84f516ed45ee8bb8fcf07b621fc265878322f61644710919d8f22466e4249194a33321245658ac11c162b3a8cbc3b31f7d46565658ac11c1a2b3a8c9d181231d3bfe77f8acaa3232afc3f68abca31f1d6c4248ac0a31b21245658e0d1581462e1dc90e0a3130ee41a9517ba2ee171400f917b0cc5461e55286c9157545d68ba8a9ca30b2ad43648a9ea3071d0c422518199862afc39a8abca2ff1714422517d9da628628bdc53509c545e655186c9157145de00f84e4a2eb1b2455951738d0a2aca8b8caf110d229943428a6aa2df2c5c1b0516d80ca14f46ed516b86261efc3ee8c2f20f3409483c5169837606d41f9516785ba11d28b2c1b5016e047a8b1cac90cf62aaa8b0c06100c61102838c89720e11d7e2e8875ea2bf0ec41ad4f83912e3e0a8aec56d0ae61ca28adc4670949456617c879104d12bf659f8ec50bce2bf42ef5157886a1f9c43c40a5862602928aac5c51f9e454e627866aa2a31fe43fd8ecea29f32ec2ef85b11531417e110905ea29b05a4618514b90820d5a8a4c317062a44ba862d0c5228f189481c51458c4a450407385f70ae635ac77d9143844a0d6a8a0c0e71e1544fe083861e9ca30544728513d8e861d044bf513b83720c641f98ddf055a0a4a83fc31d002a091c83f51398bf226e40755137847a0dfa89acecd142544ce084837ea26315143de512f8a02010a6b8c40d08fd1db62818d7108d611b43b6512d9ec61df288ec50308d2119c88e512b8a021e02894c46107d934fe12083a50f2234fa893c113220534fe7b38d3ea24b0b4c41850db90ee436c7bd51238b3206fc1708016a243044c2e7861ea23f11a45f48311073a119c767837ca23b005c888511b9006200476751198ffa1ffc767511791be22ca88ac545211d444e188839f1b0544462808503002a010a887c19303c1443600c8015002e0082885c311073e43d23b6d0bb1a1e1db441f861ea213091c711861e9afb2ec41e8866f1af9441e0cc80eca20b0c441cf8f98a2071d0c3a0803ea2033f9c2fd45898b12141287fc62f212617da841c6dd210543f63fd82ef105d43ee335866303721bb287cc7c10f7a083c1484cdd8fe23372804c791201143de21280b306aa038c5d450f584820df2879c67b0ca143c64128819057910ae216842b00c943be670901f032e15d403250eba1d6199a876c5c5186243ae33181630a7a019225ac4510e6e12d2874c623194d375e2138dd6a1cf0eb443050e5a1ca28141c68a00a1cb0e5c1c78a369f571ca47d5871e95f721e443b86b11df51b0e33886c2896b10341c282fd06c20d8c61c8af102860cec0fb81850ac212d2202c3d707a60c2c1868407080a2bea871c889120943861108352a1bf0ee451250dd90f621dc86dc7e51df5) (ReplayFast.packedGroup 6 0x2f43c191ff1d4649ee82189371262212c01f804107060e241bf897ea3f305a41f94feb86422112716d23b087a1e0c7a89043011237ce18f91829b3f0c7c3a192b08487090c00b4851912e37ca129c28f07e5093e21e80bd0626139412785730be642dc8128d9f1349093e3ca843d016613942e28313017a132c12985f11ea2138c917904300c621447f591f924f600fc03f8293049e0fac20c8e2ca4f717141899182a46b0c4c20c9196a3f33cac6f1873f1b261bb27f5c3130f063fac8fc8221011147e63c1923506ad3fae710808890a313942e2843d245e3d4479590430db63fac428519994da1f245384feb8f064acc044485189ca10f412985f1062618847a890430f063fac1108e2106ae0e0c428425389ca17142fb92af017a10f4059825301c248bc7a88f2b0996444c8cc808123f21bb28ccc7831c424662129c4e50b8a17dc0708feb087a13942e280bd016640e42fb80e901c24abc95a85670cc6424462c80491e5615b41898221255a3884371859924f6094c5aa835304be47f2129c78308320d348fe825306fe46dc82752b58626409403283eb05063faa957c4e5087a02f43c892aea5670c4c3a18221256308ec8dc52af8b8a17dc07090391ea201249178f2b0db64ab47f5cfeb126d4ab61898221002e0a2411b82ef07d60d3413052ab8d0a2a4a954c1690dba19a28dcd1b9002d4a9e6c4849ca4f749ec08c443d8f2a10f2703c0871c0d4a962e2923f0bed4a8e2e2923f22aa313c950c08523914a7e098885ea53b49345485259a4b22a92926d24d15914a6e421866b1e56356a94ccbb114e54a5e436920b143a30e4526525fa416497c50e52958b961b64331529385fe0f3a948cacb16ee2b1a947ca4f0896298a946c62f20714a2e67b8ecf06fd4a262ca8506a50f1994516528587ea030c1ac5283816e00fa5c8c5cb17214a065308a570d0a294293fca5b089629ba93dc1bd24f549f652086c9147949ee0da8668a4eb1b7493a8668a4f31b74618923d035a49de40788110e4949d60d68724a4e706246ad5271870649be4258a85158e3d64551494b8a86252a174c28105d20af2666c03f008233324a3c543128d49b6188839f06a549ae1598440a4d3150c36d8662a4cf01241e28260a4cb2a7c6608a12a4c7330450a42cb87aa0f44165827aa4c3294c92c8d1ea4bf1034526525d95222a2461d8a769d37065c74d525b9c92279a92cca9b0d0a2a2292bc49f09460ef462c5255a22e086a927d24f1475494e1828a489c4b343c712899ca4a302bc01f524f888e2992926c6851569492e1d88356a4931ef416d87c2a48f0e241ca8a00a3df1f040438290a3cf087c10851d982ce01f2708c22506a5315e2c98c4e983b0ab41ac443d817a1e0c8f78c57183a10f427180610ace1394917866b247e3cac43f8b83029a384405b83f51ace407412787c104da479c70983d2887b20fc2e285e9087a37ba8c7ca4d08a228d262bd23b23d2315c7a88f2a98af47648f780bd09961e0c27182f900c2018c2b384e5245e19ac91f8e11016e17dc00d901d23c2423c3e0872b18ae09b469a8291010e1bb43128049231e084c13083b12006212452f8acf149228c422b8403079d491620183d4a487186c0578d6ea4831d1c145c28b0f7d47668f491ef09c60184031856709ca48bc335923f1e56384400d901d0f820a442fb808705de47848ec523d82ba059c91e8064a47f198c91b866aa47b3ac403e500399ca400a8f7d1ef24771714272523988ae28ea91bc1b9239147be8ce8c1d23de3d44271866b00c238443c880be849f0e7c908824f06fd48d61c1884b232948ce14a82e2a46329642258a6ca45f3d4427185730cc548b6530844b14e9307634f8c1c9a8748244368b691a85489653a8e6d146547c67d18a28817b1e5405e51eb876a0d528e6c5c521d2489430d416d8dc62f7a05ed1eb097a12ec0b680bd239a42dc91491f0a457290c1c48a2aa4530a1c3e1522795421b2455b52258dc63b3a911c84506420c7c6b74ebd9d7a2a728a8cecf22a2150c3e049a586262692910c3e70cd9487e0dd8ecea43b17b460e521b94be347c518521986a60d6c18b80eca42f1a6c0325215952e16bc55252138332066c1ac51cf810a473a908c39f23ed483e52980f91405469618891a4a4070e848fb416d817a480c0b681bf0cae38cc8f58ae70b3200620b6c16d017948360dd81b700fa0c74060520b88060ff450f520994b2481e5d88a6c82db15cc2748f5109c61714350866d003a05b2902c42b06a944961709124a4071e548f8c0bd239a1e0c265869f233147ae05e91e98ae6138a8e7c08708ed473605e91bf8ae613a28bbc2f7239942264248a9519762a8a0b6c1b702d926968128358817b42244d291cf23d602f48bb8783237e47ec2e28f51240619ac3f5859907ce00643e1893324021cac39f8d1d179a47a488651eb934a02f41708f512405473e8f89089934a02f48bb843d2362410c84491eb240616648e752038f7a1f0441f83e70cd547ae1708ae700fd42263318669107e0f9c3e150478b9647aa6fac5d31bea0052816c1b700fa174c33349a5a08e45dc05e89a5237e47c4844801d002a16648165089a2ee02f44d291bf0b8a3d44335816d00c2017c820908ea05b40b484484e2a08f02f4170902d1c65387e521838f1421269621e91b11c66))))) (q (q (q (ReplayFast.packedGroup 6 0x1a462e285d70d821f2496390050fda1fbc4f789b30d222a020edd2170e3e1c940ed818919d218e20e9c221062a4ce40e9815d1296199c2e588589deb20ec2da8fcd03da07bc4e888830fea0f5c1e7807502f63bd299dcfa5115d4ce63a392bf2483490400b5115803e1d1488a52e58ba64b9242cc63901c62162920c7fb24814cd644b8b9ca4f30ec444b8b9d26660d6c99a80ec99731d142a284c91972376a5c5c5c500c61a545c5875f24f247247f15327844a333c6fa807f264d37d610f828505790ba611282f500be018c1d8889708564cac99982e906b637d407642e3844a0bd42e9866724d202c40b38015203a0a043df914b2422095423782e2a66f1fec00b533583ae1c5c80e91b2a6670ef40ef84a6a6631d142a2898ca65f296c996cbb114dd4cae44b81d717394ca65278bb114c54c9e48e807d010200f40208bb104c20ec468b52df82c6485c96f81930e494c8629e8e20904b14f40cc806484b739f412f825b104a225c99052c5930a1a144b3506786424b1483380149fbb1d142a292bf1fba46fa992c1630cd941e6189907900c94c8e75891e70fd641aa981cc391445096e73e825f263e4094032825b03ba2e7212fc5a92605096e990825b04be409a98fc42105ea4c7a990c313261a409498f8065242e058c3af8b0d07e20a3c16c902d007e01045c08474a63f0a1c11282bc81130c4c8128088a63b2b1c56587ed13ee25e47069290a4430c642e29221263244c43fc87fb1e0205a47d992daa26333fc49b874522614886236846b1e02150c3fc92210f814c6e2e5816b06424b145d783f30dca0a3400a4cff8e8e0c7c67f531986424b123b1c7f309f21d8a98bc46308ca3c0298ac46d08d63c02876d0b721d946f614291bca6274b34032530d8626409498651af98621d7c9788c09247a46ba988cefb10fd4c3e3fd82f108c64184251530d87da0fac0b19304a6171f7473e9302a6131b343678ae911421a2c208886ca60f15843ab5305850e0192981c7dd0a7a1a5c2bc530195ea43aa97fc699111617a297ec53d0af1134e20a84d299f71a2467d4cf58f06132c67a800ea1b713643e987569cef1a6444590da9c1b2da465e8e0d18da2ca42ae82a3030e160c73b8feea5f72d4c42192c6a5f3107c44052f7835a06240f052c796d24b1c59452f581e20df2979d11f06f54bc60708c08a5df021436e84c4a5db1b2453352eb820a00fa56dc5c515b54ba6510838914714b9e511838914754b362e280e925994b960b08666a527100c94952e1a5c228c2971d0d1225102261f887b301114b865788a728113410c33588430ba20fc41478088a5bf43ac33488430f660fc2894c31922514b7685b8fcea5b742dc61852d9a5aa2a1a96bc54920854b5653b868514f947ee8fd8b0ca5a72a1c27a8aa4a5a3109c57a52cf88da11ac00b4d5186423542966d0b70bf54b2e2e886670cc6058c29c8064a59319bc43652c78cde148c33152c582d62c347d983ed0cda42dc90b819b0ad21afa780c0151e014b0e42183f29fbb1fec7ee52178d2e485a838c62920e14b0600c8ecf1fd94afe2a187f90f794ad6209886c8edf17d43b785faa5333ecc85b52718fea1d8a7efc0631fbd49be5638a95150a2a8c8bc8cd2a4af34cc1f882d90525487615b8442a37f174400c81690cd939f63c8800f801e39f28ceca73081a28c27c0cf8100c92f7e94c8a5e887b207c30f424f8e2e128a05eca2f187229c2007c795001e17b42e2824f0ae602f47b78616817b003c34f8695216e17cc3378783017a46745ef84bd09762b9c58092290fd60ab4155843d24220d6c1c183b724de46dc8bc40bd801e1a5485b85c5049e02f43c1919d097612f43368bdf05ee2c046f782ad24ad46768f4800ea1130ab43e14e7da37e003a4a3d0d107dd10c6444843090ab128c42a849c849f1e5412746559576295c5d88a6a849f003c2b9824f09d1139e5678acb16d22b02127c00f0d3e467412784bd001e195c265878324924ad4273866f2111139e127800f0cae12f4924894700321a7c58090b705560aa41568287256a17cc0d98ae70fd61b0433780bd0f0637bc3fb84a3087a49c41ad443da52e2b3c5198e7d14e9093e00780bd087a15cc2738659243a195485b8695257e3ecc190824ea57f0c7c14183f2a57b29845528a4b152e4aee1828eaca573224493a52b78c6240e295ac6e30dca00628e6c62323994ace36d86dd00314ac6520868514754aae9558ab6a3e746048f9400f8f2a003a956c72f159948ee3e489f4a3970e7c1aa50d585f20e9424e494ba1aa1c82007c00f0976174400e923b129619ac79591caa4f72a542d78aa2a477252c00784bd09761744335887f07be2112865c87f09c2432a7a7ca2f152629c455b805914293d1e524845114e538b67698a049c1708f41714d99957a29fc54e8cd3151d252e00784bb0f0612f42728f468cc3162c2cc883089cb1744795894b24920062107c20f1089093e6b78e0282db0fa43e1400f8f2a02f421e800f02da1984127878309c91986710866104a5358e42086611ac51396271856724f50f8618f8d9884a70c7c129416da4763d3c331400f9c5a4ab491d843d017a1e0c9588ea30cd63cac70584e510fe003c1f0880f104a4acc0b68016a56708dc1714e0b9c5a382a958d23b245d4abe523845114e14ab691d843d049e) (q (ReplayFast.packedGroup 6 0x3ac403a8ae911b21a4452f8a850a662a5426b89bb12f21e0c4a08a3105fe2dfe41e8fe10eb525063488a5f0b9618fc77d9157044a2c1493690f114e629241368281060a0f5c1e7814d07f62ebc33681591e02151404d807c8d230bd43ed8fdd084e37d22e0c3a5012a26c466645338fb639f42e2869f1862198c43f875f10ee302429e880f0d7248f421391c885d3295c17f8a2885c729e43648a7c859b2c1c1d2894081131e0c31f8089191e2b0498e8ace83a72a844b089df0fda38345bb416196d22b12044c1610f06074c2e28c8f12f226ec4fb8ac715822a14567872d16de0b8c55c808914be0b3455184f50a660ba467a8c8b1eb2182402a8f550ede1fd44508a3115d2069c8d6453389ea19bc85b82971eb2182443686f50fea068c80642cd991e022452f82e315721e0c5428acf158e2b043968b6f13ee26ec4bc81d30b8a175c3cb863f0bfe0b341748cf5191601547aa88b7115223b42998a3118124bc4074923f197214f40328c2f126e0a143a38315264514ce46c82ff235a4a4c41e80ad02b21704037800b04f5025618d809485d3322c17442cd94be17143c1866f216e1a743508bb10fbe0bd45398e7d1972486c1128d09264d022664782e315721e0c5428161159e2b1c560872d16de27dc4dd897903a6171467a8c8b0a6631a40448aa30ede3d6461d84ef14621fd42dd8dcf1f4a22cc45788a3117607ac0cf893723f6381c58640898f06074c6478ac715821cb467a853301124c6c49b8b8b16fd02260e98c8f159e1e0c5638ac10e5a33d42998c6901121fe43fd8f01037e4532044c1d3191e2b3c3c18ac715821cb467a853318d20b8c348893702d640848218baf240214f42d5931705de022453991fd059a28c2634c66f216e21b43ef82f507ea37d25bfccff0b8a44c449b87df185e151485b8fb485c71e0c6478a8502c22b3c5638ac10e5a2dbc4fb897903a6175c31f86f103b60b8c55184f518e2297c67a8c8b17762f3411487eb00aa31a461d84ef0c1228c490d883b01e22c647818a491b9205f41c18b7f088a0dfa638cc8f150a2b1c0e982e3154613d434a85c524d21e0c0b08ac10e5a2dbc4fb8979177613bc30480f11632292418c93151c1d31a634a85c50bea30240748c2f00ca46bc17a91e085c71a5494a8f5105c52e2e129880702d24ce2348c747051e2cc418f8e190f7e150c02f87c721da2cf4372821317d246e2299c5c50a8a32e40b186a10cd50b8e34a85c51f39097e27a8e288113401485b8783261a41e403283e7259a022400741d38f2e05843c1863f191e25e44dd89f7158e2b045428acf152a1cb45b781d31462135c3968b3f21b63e942698217115e22cc4888e990a6620f418188a309e212da0e9cacf152a097c54a872d14be1e0c54284d7167e1d5c10987c719a62a8c0e98ab90d0a2ec443685e714e60fd4061915e83a71b6417181d284bf2b3c80283c7064a1e0c542872d09ae27dc4bc8b3f21b61d5c10987c719a62a8c12f8ab90d0a21b437a85e707ea060406190bf06b607341db8a1684bf1b6412f4601865e178a174c05518d1096e17c83b1112e10ac24f41db8b524c2a0b0c783191e2b045428acf02c2076c54a86911595076e56084d7232905866478acf15822b1c39686c103b6171412d8a3105d2297c30090b725b61d7c331853d00ca05740b0893726721f1c33246018d820a5c3ef8b8b15721b345188a5f05fe27dc4dd89790d82486c3378689186231a4202c14d16fd0ba651886c10f0643b43ef82f51cfa48847ee8df514920fd420d82b705fa29cc7a38ad323aa20f4300833b1fee2a8c06182291e16499a12dc1db0b8a1b0412d90b70ebe198c917853d2625096e64786c103b6096c52f8acf15822b1c3c182970fbe0bd45c582251cfa2ae48bc9141009233ec7aa86cf0d9a27dc4dd8979115e22ec3fa89d1045208c4130839f1491096e80290ec83b7323c5678ac1158e2a143c18a9504b6076c5188fa514be100c26b872d10da1a343ad89f709a625e445782ff0e5a26ec10b8e991079076e647825b14be2a545678a8515822b1c4fb89bb12f21b043c1863f064a0ba455c81db191e18fc3c18979137627dc5638ac1150a2b3c54a825b14be0c941748ab90d8210140e9d11503a50ba639690db0d0a37fc3ea84d70e5a2cfc17485de83a739f490b81d2880b323c12d8acf0d82017c20291791fbe172c3338663103e16164e2861e880b2b04563872d0d820b8a174cfcd0b6607b40f789d11106161420281ab1de90b8e11282f500be0a5c1928a5f150a2a5426b89f712f21e0c674875f05d229cc17189f5198e24dc3e988b703d6238410d875a84b7323c54a8acf150a2b0456389f7137625e4360878304b628c493b8ab918e2076e40c881b0fbe076c6174c7198e2097a93bc72d21b61a143968fa515fb135c57e425f9fba39f412f921700ca43ac5868163107e24dc129828f267206c493b87be98e33f7451882f51bea106c5398c71187131e62f385df01a231e2638cfdd0cde1a145868b1d157224dc7589339101e20440b4872503623eca12dcc8f152a2a145608ac718e20c4c6478a8515822a5426b8acf158e1cb4360878304b62ae43428b3f0bce21b41099284a00b1f7c98f4df5850e35446fa893683a7097c03281d325ca24da674c66f199e2ec493c8a7290b31084112831306a5) (ReplayFast.packedGroup 6 0x1a6465588771df615ac2b8927522bd10c61dc843111122ffc63b8caf15ea2e5409d909aa64722148ab8af521b94c86284859aa63f085c0d0531d829a36028e3c5cb0cce198c4e291c6a6331cb4721531785ba09228f7ca611576286453a8a33245a3b3284bc7470b96425c30f903b0b2e47ba989c5c50d2a18b42fa530d807e2d2a8fbc213018647da985c795001d4c1e2fa93018cde4a5a97fc83b060a421c52052fda00620f2729c6331ca54a169428352a5f7080402052e594c64b545d852cda59a2a6c27a8bbb04522d2c0788606a59b4afc1fe9087113e2a2295fca6524f2299a955ca5314a2293c93c8a56a5334a0494b52958fda4bea948cabd156a2b14548909915914a161098b3ea4f31b24669523b952e29945288a9324762a3a93bc01d022d48e691c8a50a4d31fb455052678fda2a0a91fc7ed1525488658c8bbaa43316a421550978cc6425c3365205888e3b32900cead154547f65328a1f19e228128f0cab7039a28528eac22f1f9946e615b88eb831a01920d0c47d08fe0b040d088eaa35f157498351a7844a49b2841d2172106198a8cac5431319464e1d89204a2bf01842bb8512a29b174c98c51319522493499750f1831a10fa845c5690cd941be78884032115418661891c91811413e61792be8cb3196494c5021a5562b327f5ca53234e293a7f0cd43250245cc95587c913ea299484c8a6a9f4f07743924f9d877a12927acd20b10d513963a2854509c93c5e4228d5f907e05ac6af8d509e172a1c96c93289deb2a9492c8ee594ce2ec45294ecb95362a945298f1314cd3ac6083803e9d3b2ec452b4e77a47e3022707c83b1d4d38363968b3d15f21d5a6facf2522a9379650e8395140534261438d509a0f0b5c103824899eb06f43764ce982d60202666c53d219932e64bd887e995f0ec421786a315ea08941798075234a0d4c18a824905ba0b5c24f8871057931ee0b18de520f131de1d8842f0d3e2bd43528225243131c618984250166475c071897a98d308940324b8ba13642da5bfc28f04212bf63a38210928306440c98354926f306443b49298146035246ec88d1102129c0ec8ba891071f74990487d90f6206443f47d9863e0fc2348c2d907d9177617887fb20c1144e3318caf0cd110f634f8c170bd221dc5d48c19031a455460442c98b5e28ea10dc0191f4d04a68688463094502262ee883c80eb0ec41128260801f1e0c04480752302323c5638a8515961fb410d869f170629cc1648c4d25222f3455186e5087a297c094800f22aa206405f8fc5182d04a636c8ab904521b042e285f51812184431280c3142e073476d86f91462144c5c0812f02520d7c524443d8d3e171480b88191cfa21fc05985f5181210a431280eb066f336c7f542c98112086c34f85c500ea323c3c18c310cc635ec7a889c5103230240c582c9087a413a164c69f186230242e285f501663c94312904e843701d46478acb158e1fb45428ac113ee26ec4bc918101121e0c31f8a9509ae1a441648c4d16de31dc59f8e0925222f340f687c70f9a13c455186d915720cdc10d8a5e866f27dc4dd8979078e02cc5188c790d0e22bc460891100f10b263c1808900ea323c3488a8515822a5426b8acb158e27dc4dd897923020b2452f87d9157231dc59f8e09252231340f687cd09e2086e19b821b1f9a2374772883c8fb32a1454a84d715962b1c4fb89bb12f2222c73b8a3105fe20f45bf8e09252216b43e384f31e2e21f2164c783011201d46478691150a2b0454a84d715962b1c3f689f7137625e48c083c70fb22ae41648c4d18ee2cfc7048cd303da1f1c3e68aa30166172c518866318f2148c343906f0f4d14ce4608fb085932a545428ab90d222b0426b8acb158e1fb44fb89bb12f246048bc86cd0d9e172c333866302c6148c5d480b31462464c10c8533189a1e9c74e82c915d11f6680c80888d232a545658a8515822b1c4fb89bb12f219bc57a82970a67135c8c0919318ee177c6268afd03da3f3219bc2ff042e2bf463d883c80f33ec462a4075811221943c187970fb639f403a8c8f158e2b04542872d066e14cc52f80790fb228c417f883d0b5a1a4454a8b8310fe29cc6b3887718120fd42258935101e222c0618197029a2ae419d806519723b6c5698eb1126e285c928831d1a0d1a4626b8b3f0d221d5a3ecc7db1cfa4c4480a882325f91a4615289bb12f20bfc10b883d1d3216bc4948aa30fb21b6474b8ab880f31a7c03c8a948a671f6c73e88830a664bf441188768a671f6c44190ce866f323c5428ac1158e01d404487db0f0614cc54a833714be01e46698aa30b96199c331814d0a7a4c442f48a31111a29cc0bfc44b126901e626b89f712f21e5c432866f15ea1a6414b8ab900f2179c74b86f502fe3a3a19bc7db1fba1a4457a9301161a20fc19b893691072bd432b8659084e0a1c914884107e10cde43b828f101e1efa03ac089191e01d497f917880eb323c5608ac701121b043ed85cb00ea1d7c33386630a7a27142f4880f247a4ce449b80b70c3d01d654286c10a662a5426b89f7137625e43c1863f0cde1a8c57a8699052e2ae436686cf0d22297c03a8337059b1114225845714e60b3452443378e5a1d6c2f385df13a2028c41d85b31dea07b4452833701a23b2a03ac6c115ea1a6455c86cf0d9a1a8c39689f713761f6c3f588830fea))) (q (ReplayFast.packedGroup 6 0x437a6bdc26f110a4c2c9a385cb1af64d2635186a515ea0bd45d48ee19dc220d29a3c26f26164d225a2cb05268e2d129a4c8850c6e216a9a3d1810d4a2bd45d482f510f220b46f483f5056e201416f826307064d1c5128a2913fe3b5450d5347907a0cec2d780cf14154d1650d8a411d9a28029a0c8d302b136866d08a88a67b2934997caf114393c168258a571e0a283a97fcf6304d1482e5288a8d14ca288c504920b18fb07341c88c7ca5f720f46679328991316ec6445239944628ec91c8c5d141135f61fe8d7ca5b3103419d4d158c663452966ca01128a261c4e184b510794aae31983c310c549e6641838b13fd49d651a90531405493e56492bf152d48965d88a669e772a345448a6514ee0ff422586c9210e20ec99f8f551cf63c6c79d5209a4162a345328a23267e112c34586891e7627d414e9292a40f492469587c2a1bf0f0c42e4f0585d2482c5358f7114512d165468a6514463b6c50441e7833a06c40f34ad796b2283a137c26f15ae189c9858b4495af2b5c54b826f26162a945618ac911223d345434e69912a18cc7344bb98746217256bcf05077e09bc448930b15ae189c42d4ad79e0a0eb47828bb9234228d41e18ad714a52ee67828383177229bc5228a9f088e0c1458583c314252ee67828bb914da290c223830507860e0c86f8a9ca3ab18cc86fcb0b14212ee61378f05177247541e18a3d060a299c1fe8a0b1ee2437a8eacbb922420ee48014bb9877e2944448930b10b6189c31983ad177136f617c826904d608048588227094e0ae46de51b985f209a4135820104920b7c16e88330e3a1292890c72d1d593c4e5338a05196a298a4a9c0cb1776084c4a94f0584de4c2c7824b59888e2d62782c89110b93b1e50d92bb1449320e1c2838714092ee65328a09249e28ec5448b59860a0e2c5854b299e363c122c2ca65249e3c4c51d4405951e2ca454943d3a3a22a92137cb5904de0f4c55d8a8d14ae29ac1fe83b914520ba47b883c3141d0f4e1378b5907a6298453a922d077228cc76683c314310f4e1e985cb04de2d642c283b908090f4e1378b590b0a43c41e98ab3151a295c54d872d0b5e2ee4174883c97730e8c6338a4087a70f4c5308a9715862a9439685af107a390c1828a330746292a1e9c3b91d8e1a141d683c3240d09be5ac858504de2aec5468a5714d60ff45dc85cb07a628a41748f71141e3bb43158a410c3203c46414bb984de2ad4559872d14ae2a3454d85af1772390c5144bb996b209bc5598ab50e5a2aec5468a9b0b5e29f43c38a57107a4b3497f426f977209bc5ac930b2242298453a922d14663b345b18a18a2432ee42e5826f16b21614202c40520971a1494b440594a2299451182ff089610143334bb996b243c41378bb914c22a5c5618aa5209628ca763ca51151e299451182ff07fa112c396883d0b5a3b1a137cb5904de43c68988ac884df2d642c283d304dd42765618a8721371e1c59f509794c6429c538506583160d541ab917b23710f4e98588610c56172c83291c684df2d6431f8bb914c225f44df89fb152e2b0c552918714ea48b439685af107a38ec6688603060a0c2c1868ff501e213dc27c8a4b17662d2c45288a305ba236445984731e0e0fe40cf83d304de22fa5dccb590c7e2ee494091730d0a1a2c3448a6507fa27d43ea8f3b92ba276c45788d314ca4964364844b24b24b6492e84f510763cec3044bb996b22ee2832c3110cce21140c5914b06aa08948784fb98622174c2e88fb925f6307a5dccbb925552d661df8b58a0971cb48e84f4d8e5a135c3c3904b1e9a1d5c3f5906496b34c2c5ac418b8162062c0764585a136224c33790970b0a195284bc66f24f1161684d88930cde4c2c2c28861077248922c2d3411fbe426c449909d0cde215c315912114a2298452c8a4f214e37fc52e87c70b0a4cbc50e4585a22a172c374891d062e0d5442292510b0a425a890d3410c56426c449866f22424cbc9a15121a136224c337912124122b0a890d09b11263f7c84e934110ae18ac8909275064a19bc396933d12fa26fc53a8a871432292c26b8787060a0e2c2ef8757167e318c15291d4a67b426c4498fdf213a4d0442b92750b9619bc5d89284a6530bec41d933ca50b1cb45318787214e37fc53887c70dd244544c18317250944861888355033203b400e9121022626c42838b4b05ba02142395275a136224c3379328a40f4cfc93a9207267d4d0684d889326814d0e5198bb1143d4d06955866f17714cf658a8354a44b4cf41e183ad24494cfe9948a50a65f4cbc99ed29714c14cbe94b8e6d94ea48b4736532d94c633bc5024bb9a6522ee495fcaa5230e334c543509ba616426c337885d257e216c31583ad265a29445308a4d14060ee48018ca914394cb632a83ad07724896709929724494afe93c83ad257e25444e78a5314a2298452c88f914ad4afe95f8654a40f481c5258aa522fb461c8be5207a40e2ec49964f1387163c4a996ca6725cb25544e988f8a57f49e49948bb915861cb495e4bb9a5ca2ee495f5329952e4c9e5d88a64a4eb25444e7927514a549e652d932d159149d653088f914b1457e51c92791479426e1df909a9d7715dc75d509ba616217275dc56f106932be4368a96898b06340c984c50cd2161c392451399561a6475d8b07163e15c493a851298ef0fdc0914b95910e) (q (ReplayFast.packedGroup 6 0x23de5528a9714960bf475648e79f12005468e8e6d0032005c10d910d123e239c47b88f88bbb020c0b486670cda15a46fc8fdf0d7e0fc40cc90670862152400f829288631514147807c83b7299461c8a9683a709bc36e86db08620ed444a81d315222a7c68e85af03b6460479d41d384de1b7436d843103a62c62218c3b5112a3dd4188911f06f21c244af928a83a709bc36d8431076a225436e863f1ca62a9454e910d14f21e1c0e981db85e21fec2ee84a70856076c6dd4e5384de1b04735872d26992c661da88951cda0bc458c8f75223e1c242524b19951e29dc54486c1147613d43c3872d12ba276c6338b6f0b722eec58c860893df28944f78a2c907309bc36091a919a220e45488a9f14de16bc7e28ac90d32221c7299015261629127e2cabd04de1b7436d8d1d13ea1f1c3e48ac5112243c241cccd1264620e2729c8870d3221ec77d8b1f202a09bc36e83a31ca63ee47e2483984de1b6c36e883914ce2a9454e910d13ea1f1c3e48891154243c63fd8512907343c489b88390e5a1cd45368ac313d625b45d889f508961a343478f1b200144de878826f0d8222448188e6aa1e34c8c13786dd0db639b45328a97247627d444887fb0f8e144a259c4b324dd36e6135826705a20922259cdb90965334613786c119a228b27f5c89320613cee79d8a5a9cd716bc61d8c67147136e613787951b7133465128a2313df16bc73544b3896627bc6688a2c93df27bc3968837153a2acc8438a7e93df09bc25989ef156a2a4454f8a5b145a16bc7038d651dbe03c45d98f3b98ce2912668d32321e127be4f7826f0d8246a24f7c4b319a227ba6ccca111982290a668c26f19a24c8c4428a250b5e40c497e4cd19c0e35943608d991e762ecc0788feb19a22aea7f5cbb301e233149124f3ba57e48947568305146e4ac45d84d99945228cc342934293df12cc51193230c7e3cec54b44b383fa2b1c9ac81fd24ad0ea61d5913683fb4b7c36081fd1b3246a436d86dd0d8212cc4f78d1d153e2a4444a86c11d4a0bc45098ed3148a0ea423391810bba12924f7c72d106e3fac54e44b389661a6444389ee9fd730ec53f49ef8bd24602259c8390db61b74378863f09663fac4b889ef1a3a29bc56482bf24fe2ec44fa868d0d1e3c6c94988b711da14827f5c63f0d821bc4259872d269a2a7225ac4b518c5366691c92df0d823fac0fe8d99160a221c34c887b064a21dc15d843902ea0fd43e382ff0fb649347568a79153a135c3c391f2a49b0bfc5328a8912ba267c547844b206228ec41e8385161636f62dc85bb1cb136660fe8d991d4a1e5419280491b7939067208ea58f2a39a2720c0490f2a36f61df8dbd17b9366617f86f10c7e12cc8e889df12c2268c5338aa51762112c1fb868d0d1e20f42da85b30bb63c6c1e7833f116607bc4514b2994da3dc4508451385de4d72259c2ff14ca276c4ae8a9707ee2ec422589f50ac22ca20fed2df0d8218fc2898837107236644d98ab5152225c454f8a5b249a3a9453783f724fe3fd476f860307a20f3c2598ef71e0e07f4720524d9b322a4452d924d1a3e2b226ccc72d0d8236626dcc893077e0be46f586ed037e36e2930c79526953a9675291809a8320cc6a0882c8a27144c91cca9f152216bc7218a5a8a274b7c91c85129f8b19ac05fc0bf1f8948e636091a924720f0444982f90f2a37ac37681bf24f148e61928b05247247449308aa4a473224c5449031247139b600a80191cd924ce00a8019002e24ca94cc38524130e445004e6d802e261272cc385192a0cec10b8e588a274b7c36091a92532482428990df07a52d1651c8f4d1485144e17f83251cda2214818879526962d1443d83f5107a16bc2894e6d9cda2aea94cd209152e2a24547879514ee4d2c91f9028a1bf22143ca90dea4132194192920925314896432925924494d763ca882ca413219477a91d110ca0c9431f9208a6b7236478352df84de2b1c96f93598e5a2b0296fc26f24af2a5492b8a5ea547034434385e0a4f307542525257a3a22a8a0b9c01b02e53ee62e58fb8a08f1b9482350f7837e43da8a2c3b7228943ce2d890f2a1df014c877516f9116455c6ab90dca01b0d8c07e80fb22dd011e1c880469c9339248064dbd912e36f263dcc7b00c9419e0b59066896b00e425a50c180be4b7a0b9d0c102e53ba627c8ee89f9b00a47e651f58626495a8f2c5c323c944ee2e191f4a1ef020c89d50a9862643da6e9c06321511c3e1898dd28bbb1c3c2ee45f38be64a8a816c1bf205945162e19144a0d3225c834407585e601d28bbc7e722ed491617f9244a3170c548c550ef857643ba630c74318c143162ff90c4a12317148484f85891e3e12711c2471c4538663a38e18a38311e493c4ad3864a2b4a842c59523813fbe04390848aa315447f75273835a49ca83ec31320f93f5e25d8fd680a70aec0295357811a023c2425355838e1bd29a9c09f05954d461fb8f70a51f4a3c53e8a6314423b34503534f94fa298c5108edb140d4d366698a7ea4cb2a4454f9185148a16bc932534987ee3252985c305172b460441e451394ce2a6c51e8a0b071631fa262c699172a32ac43b82bb0a26359c26284389af70f0431b426f84de4c2c44293491af54d2e44293498bd24d1e34c93489af709bc5829323110a35ec34c8cab10ee359c2628ba89af709bc9858d7b110a) (ReplayFast.packedGroup 6 0x394e1d68d5f1ca5425e53a909714d947ce4348c39017a1f245155151910a40c2467c3ad063225844675105a20a11448b59151226e1bd28b5ca09152e288c2068122a2a31a1450c8a331f120bf47fb82ef19e208a4109826498e3172c30b8619138a31c28a5ca8d14d62aec5208a0f195228a289bc1cd13fe30e450c4ca985fa32a2882ca4b147628040198a1aa0f3292c61c8a1aa0af20541344b6387762d8a823ca57151a29ac50793511451407663f89fe9fd32994504838b14753e665328a091476288c9028a509e874a3c5274efd97022fa45d94eed8cda3fa43334e538dc61b943088cf7192d184e309903b0986325c11c80809abf0c642358f9898a30e146284c7388a231ca638cd290cd92fc615d844292c304345f844e98aea13a2467c62b1dda39e423590468fc30c6466583ad1e761d1c18789b102d6044c2368baf09672fa41be430f807e01041be424b94de28b46548a12820736cc08141db8a86474c335410382062a7c544824b1542076c5528a9d0f92233a0edd32303b5092e0818a6703b6211c259830f24b22a9412587e091cf22d445947e1947a2a7c54e8a890f2e268c4ef896106260f1c1dc87e1119f37fc53c48b5907a22d42ef47e18e5a1f4c3ea86fb10da331c1fa88b3115e38141a988c10186084c3f085e5107a22d62688efc8fc3233c228883b0b66228c117836918c607fc1c5827d00de0402125c8470966220c189824b23e50c3e9128c710e8a00842e987e08207076c99181032302211c2598313061e2a444ae89db151a2994547923f15262a5c3e48b690d121a2c814886b12e610141fa88b3231224241098d4d0eb90c3e0ed932302064a440ed932302060c3c2d783b92302211c25983c70c7e22d44b489ab13ce29ac5598ab714822aec3f687c916ae0c24183886910d6331c4b987a30cde1a341fa88b30a46410c8c588a30952239a45ac5af23023d0c45a8d5f0b5e25f48c389bf159a292c8ed8ee916ae38ec30187a309ee14bc77e8912916b3d0c2d79181116a357c2d78a7512fa461c4fd89bf159a2d5c3e687cb0c063fd427b8efd11650c3e2d781db07724c8c0819181226e076c081932307723d0c729863f108e12cc1e381db02064c8c1dc835d116a16bc8c083251abe16bc4be9187137e2b348ed8b571dbe180c3d280a709ee07ec18748b59e8622d455b87c9157522d67a185af23020c946af85af14ea25f48c389fb159a476c7748b570f9a1f2c76f86031fea029c27b88b3115e22d448881fb18a93d0e2d7918115662b0c6afc68525f5342618488a2995f0d441f84103908e12cc0ed810311070c4c3a3828f20ae45ac3fc801702d20fc4441902498f705ac41f8d5f23f219b2081d239107e076c991884709660c4c8028d0902d6040c703828d0cda14f483c4103908e12cc0ed8313264648e41258d0902d60ee43ca8861107e040c23a91fb229a0fb433786c107ea32bc63d8db923ea012263dc83f06a23d0c0604103908e12cc0ed8313264648e4684816b07721e54430883f020618da125c7452646211c259831318f6092c2359104849748ec80e83b90e8a0c4c00a91fb0a86092c8c4914b00a649443e083d91765092e91d801502d620fc2a1866d0b1640743ca83b90e8a0c4c8a88d5106aa1ec4928882f04962d2a8a8d23b002a05ac2a1866d0b1647ec80e879506260d4402980c122a220bc1ec824b19f148ee236810f176548e60ed884709660c4c91c85d31089040e06c8103018148e642384b303b60c4c9918d08a0af1fec146916a91cf01fc04088e69a133cec63dcdbd00fe239e03e88e68fc30c4c21287e11a12375c020807f00fa00fc82b47e195ea02cc3f08c7aa44b10948c551f98a7a40928fac0d902660302638c31323e6109463880a506a60eec0c588451e762f142e991bb00fa11d2638c31323e6109418983b9044a0d5457a8c710166062c3f08c7b178a17448dd902d08e947ce79c8f3b00824c328b8d02500ca058c8fa513795924a7497d50f19f660a4a82ad347202d3f1618c8378896b0bf41c284b519d5072634381c90de93dd60e386f8992f0c6464b4e6b90ee4b4443c4c058a8a46fa4afc5450f89076e42384b303b623de44290170d461a948668ba910f1076e82a924f1f8a23dc0ed895f0b5e021c04288470966301455a8a6b0e5a33ac5208319187219bc8fd8dbd1ca72adc3f6902914f936f62a187f91e762cc40404c058d0a3dd461c8a6e83b723dc42384b315222994547872d1ca6076c2a187f906322cc479d80811d72410a47bd055108e12cc73586ed037a06fc6028dbd15922b0c39688f6a09f0c846ef8fb31f2e03026decfc51b7a257c82785af0e5a3dd46758c05148136f65488a8f0e5a30140edca65081a2a344cf895d1476076c17e845119d6048c3458dbc9cd739ac82ac9c7129228b45128a23145228ac47c8a329cd7493c7358fc5a4b230e45334e6b9cd6257c42384b31f8a413e537929d18713f162d7872d1eea29ac2068ceb14820c646368ab71e7630e43378b0d258a0a3c96783f319fe05a499b4f759fca4b92735c84709662a445328a8f0e5a394c73583191e7645c461c87c70cde2c349629339051e11b48fc4f3b8e8a4152735ca3b03b60bf43379171161a1d7c41e87c7258a16b499c831f0bb9394e5328b2715252c662a19325209d257e53691731871)))) (q (q (ReplayFast.packedGroup 6 0x1c1442d424b87ea4b22108c71110b502ee77e88910f2a4aac02480bb0d821b6c36e8d1d05de08441dc886304d21c1416f883284233bf480c889120621e5495580bb0d821b6c36e8d1d05de012410884451992144c41987c70b3a092c5328a9715e2288a125c431233632a42d7904d049629bc5318f4d14d9092e2d78ed314264b344ff421185de1b7436d87952032224442d8705106620d47b1821104ca0c7c11bc2b9044d02ee77e88910f2a4aac0249031203202ec04182ef04960ee4134826b22ce08dc112914d00fe147690b92ca849702ec17780831dfa22443ca92ab009240c480c824b088a33248b38513106636ec13282690b3a0ae41c192170fd243ac2d6851d10b5092e05d82ef0106021c77e88910f2a4aac02490312032216c42e83830e3a058c97b824b185e2fc458e8f630046099415c9216963b20cc3888fe907d60bec58e91811d5a2012125c2ef0106021c77e88910f2a4aac02485130ff63d8c108826505f6084c402824b163b29945498a9716372a3c5938a22900b2a845338a25153a2c9c552424b9122201463d91fd08a2092a402ca3d168a291238ec71d100a485c0298b1a900b3fa496186668e3b0bbc3ca88910a2620d416d82110e222c741f742118106021c16d8f6307e60fac1328163243902ee77e88911a363bf44488795255601248189019042211d47ee85a71b821a6c90b82f51bd20abc15c8bf104ca02ec1f542118f2a3bf4448808502d21c740d88211100a26a46ba8725105620cc15a92169aeb16a438892ee84233bf438e81b1088a22443ca92ab2062406410887df185e485c84190c10e4616b42ce885d0706147682a8431947a28ec5228a39148613d426b87870a39084677e871d180a3bf44488795255640c480c885b10ba0e0c6ba82f504b2094490b9083161a4aa4816883f108610c41084d759dfa11140b48891105a20d43f587110cce16b46ba9055a33641545488a8f20fb3fe45115055a0aa32a65338a251952282a82ac24b209b0bf44ff8a211f7628b2125c24b224247526baca3d1476291451c8a43224213d43c38d748e3b05a404288910f2a4aac8189019229a39ac08d88050382216c38a871d25724bbc2b5882aa08b0b4c419502194ea292c22891ec9b831c9497b81e10cce064c6e04fe9961a0a2413f92cb00fd3f7668b910d20163fec736d0531e213476736910d1266334c68e4f9986320eb464b8be906f53d3e3198f349e63012413542c9859228f24eec2fd13b93c5e90b90ea9cd730140b4914d04a601f2602c083010a301265bc8870d3232ac7358cb7085243342b88b1f0e4a1c7c954863303c13c2e5329303152d3c1644983bf17ba0be43ca862b1a82012497f4efd9b6600ca729c2df0f8936f691f8a9093e725d44db89f31161364e4b689af13d622c2657c043007e187a63dca3314960bf45198a4b13fa286260fc085010605a403e91bf052615a44a344b3821a0ebc2598e78864711cc945410385de08f41344033983e0c8c9918325020600cc13786e50dc61b042e5879519960ee463d91811fc23c2c54b8ac914c229d44df91db14962b0c4988caf18ce1e1c1fc8d9d1f9931ee63d8585951a282454b858514a131ee0248f0b0dd236e41128213195e44c463d8a6b15661cb46de4c7b98f61a14536886d07ea4a12657cac915861cb484d4c1f8646040c019826f0dca1b8c3ca8b7b0c223bf2191c103006609bc3718c1f195e221493083230f2a4d1a191c5cb10f621dc6b38ba9031a19ac2a4801d003e131c1918d92995f32bc665c795190932be8f7914b252e1a147cc4c1f8066040c8a88795190a47bc782920a92471a1466546918d220fc2309ccf3140d05863e48a2e81db045476740338f2a058408185cb0066184c1898b7b077232144918337183e0894110917100c203b41aa83f5126231ce436886b20421f248b949319576286453a90451495248e02485cb062621143748f3b1b72084c4988c730d821b8c37286111ca6248c78b8985195e39b2491c313124632bc68e4f178e5636f2729c3131306345c657c16b01820a346574dbd98f62acc84d8a7c98f71a1464086f30dea1f1c2ce81cd21fa3fea639c3131e76172c374884518f636f403f807d258124c64bb931b02d631ec5d786e517d23e24467c2ef04d1184e019879502c2040c4678c852296184c5328a0914762a5c5118fe9081a31ca309d14b00921e5408186130cde1a148e38a19146629d436086e30dca24c2309c613199702f484c91f314d9233e3ca8161020632144678a65147611448b548cf82061e5464281612296233c36086e30dca332c34286f5226e29b49968a1e9997012450c8a3314ea24c61c89104919f040c2e591c70cde37e430988690f8e3f744678c39265a29b2467c7e120fa3c5c49847e1863e3cc2309ca1914662b0c6778a8682c3221482a4033a2a2040c46783ad06321e542e58ccb0fc221843958cdb0c26394c30f8033209a084c112822122e200fc03092cb01da19bc1aa83f51e9e2af40b08ac89e9f3d3c436909c9e9f2a3c5498a77152e1e1c94a4033820645444678f4f15222ad45378a13145a00cc5644f4f8206332c3ca83ad10c21f8466d86130b96394c30f80f122a2233c8538f4f0fda425c54792c7152d425e84b91f50d0a47ca8faca1900b228ca853ca8d15662aec53e90a7156d) (q (ReplayFast.packedGroup 6 0x25de1dc885892472014716866c9007200c80848f78a0a3d32386c241075a13167b38d82880b221c42d42eb943a49d452642d7910e131216ace2d097e3d32108c1fd14c9081e1758a2a83a725040f240418176084410387410e861cfc0208169037e126a020c0bb0f1e074c5e482d503a623dc05d878f040e084416b86e300820054235907e80831d0c3a0910312ce01044c2807f130625dc5a58fe51e210b5e37685950b3241e216ac1d304221b6c65441d39b66074c47b80bb0f1e081c39f87430e82210441f8211183e05ac16b80870ffe381c34884050e1a1dfc5f482d48e1b185430780c1069a2182202c9ed1bf24b5a0e9cdb3017608443c782db11221b6c58e8405002a074c1678c1a880b02ec108878f040e224442d863310ba1b6436d87430e8201fc1dc8fdc85af11d41b642d585ae074a103c0bb040e0b5410886dd0dca101224dc08300fa0c841b6440591261e3c5f18d7b10b90d96611801685ab081c05d878f1126084440282d51e0a1bb216ac80506ca005c16a43658ffe0bc460d8dbb02531c3409442d1933a02ea103c21101761e3c47b880505a2007c18f8c23002e1b743728169037e377c1f9825307ea081c3be84eb06ca16b4639908286cb35246fc89ed19410b4605d82110f1e201447b86c120aa352416887f7169a33a43bc84eb22da08a40b183650dba1b9424d8e250a8a3cac3de866f1bf21f1c6ef83190809177653a84511495101620288690861101651e82c90c050d966e0836521750b4605d878f20aa352447b821105a2020c36e81690936389420284bf1e563f7c6fc829317ed101605d821105a205a40df90f711ee1e3c82a8d4909361b7440287770efa41343f582290cd6148c8338431080a31cc49191c314d628a45938ab6886328cc0778a7485a31e3c4028dc105a2389400a82b503a50b463c78805003a00642ee87ff05a210c2402c5950b321dda2eec6ed225e3d3224dc1bd037e413a1b6d0f107e50d96401828d0f8a074c2a2804285ab1b7495980151c490b4616a82d10ef10b6e382870b10b50ad616b82db0ef1084605d8365042236cc448878f10b6189c42e8cb70e7e1d0c3a0883f056a17742828d27008225dc48f877f0fd64b1a15accb7010a021c040914d08ea0db41b78c9684230d9405d82110f1e22443fe85a71c5a20cc41582b5242e1c9438f86690c66126c97b451d8eba0cbc41e42eb951e3fa4594421186ca02ec3c78d110422006c00f8c23002e05a477685cb1ae9084605d83651a2222443c790550bba3894687851d0d2e0bac86882f7042200642328c111b1d0bae1b280bb0f1e344482a85dd1c4a14746878211237e12fc402421191221e3c17582111835201605d878f20aa0d9468885dd1a1e19bc4028cb71a9222447a6877d02d208a442282fb0632217442d8c7b07061c54810811b038211146fb8361143537de4368f0b081a4cb48e14d118f1e1fdc5a68ce91e2e14742e5850499d30a1c3ef87be933b22545d54805a25e41721b2c0bb11ee0d9441f87430e7e307c0b58b0d0bba19b47ef80870a6a422a2eec16b1a222c321b2c0bb0f1e20147cc80bb0f1e201418f801f11ee26746e084650bba172c1b249ed80c237da402c0bb0f1e415440287fd1c5a1ddc33684ff19d1201647b899d01761e3c6e08465037605a44f68d490bba19b433382fb064219bc03e84bf17223c2c4028ebf0b5e20f47e392ac93db23dc05d878f13da474c58c49ed8176370423289eca1171afc149819b1aa141e6120877e98c3164c2c78c6085070a0c1f84d11a1163442833ca3714964ac483c45dd9a92177282ac5d10ba638924f6c169180a01f42e989ec9b833d345f48b250ef127b605d8d490cce19b46fc85690a8a1afc712819906421a44833499d81761e3c47b914d13da172c6578beb1be6267482a49ed91ee453405d878f183e27b43fe8dc10eee13fc11d8080a107461c3018aa4983f1d043a18d2712ce26144bb9099123d27b647b914d01761e3c4f68893133a0c7c611801702d20fb45b3885d0782124c846499d912623dc8a680bb0f1e267471285d11a1e3f7c60f801905e21ffc6a049ed81761e3c82a801f063e308c00b816907e6081c4f6505591ee453405d878f133a38942e88d0f209a12fc8df866d0ffe058c3bc86bf05a215dc2b7882e9c4b0104021877c9a1f198c33381691e9a2e3625f8042933b45347358e250fee30bc687899d02c646ec5c6504d91ee3f7c05d878f0efa1ddc02087ff1ec6174414981691a9237e41f74aed89fe2bb2657c7410e8632ba822d1c118c53fa651582fd14853e6611d8dc09c4b453473589a10032005c021912d1c493d3e1d68dfc9d7f25b45158a8f153a2acc8ba8ebe9e9b1df47b187769aeb1e4c2828b2f1ae938b62c9858f0eed37063bc85970ef935d628280410ef934768e09208995330046544cd1a4ce2a02654cecf1f3131ee4488f4e98030eb46af40bb9dfa02ec5a2c62713512c76664904508e920e639a87a48a2714e42bc426f8d22354418f807e83fb299c7168a3683a70c8460040bb9dfa211c05d81fd04de20e466886c103a646a205dcefd112202ec58e831308320ed41aa8b4508c23a9402487950a252d1620c8af30942077c0c5449b91220bdc90b87250936217258ecefd1c8202ea38ed1911799144e44883bf23722f72218c8911066) (ReplayFast.packedGroup 6 0x380e7018a531d971b246d44e0387162d647654cb7940a299c52686c901f2380c831493f8f1e2d6c8c783b918ea346c4b386c11c2e32dc53a8a0514ce1a1407c8a650092417c49f8e13149a0c141b48e039c5208a427590570efd32de70b878f16b6463c4b3918f1c0e1b9c3c783b918ea19bc5ad8cb7142228643428a090b8a012482f893f14060ff44fa8c6d0f8e28546efc4e5008524fe37385c5062621143a0893f1c0532de22886c10cde0e2c0e68da908fe3b2c92c83f5062617148c58ddf108a1bb48fd8cb692cf29ac5208a0f1536259c3608da892cf29045078a9b0cde03e44ad8aa716b21d9c6d48a5705f62c3402089771e8a4b2c8c1896693070c4c42291830e82260a6d4cda90ecd47a65328a0918fe294266ac5b119a9351650c8a750e322ac2021c78f169a1cfc3748d4500853af65a6908b18cd33565468aef95de177a5ecca8f16d22a4a5e9cbd91c6e384c5e98a53198228d25e9d1a91c6e2f4c6608cd514752f4e51e830518ce3af43fb8bd299ab07346608cd5147d2f6671b8e131402280c5048a11141628341828e5d0e5e2f643fb8a14a31f1e3c4488c9c9b0f361c91c8a889c27384c8c74e279c4e292a556caa915621f2455650bb83f2178c7f4ca8709ae2b0a7cbca7909ae453a6c3d2391b0d31ae5058a9b19e6299a477cb23033917ae53a867b14c9117638c8a08868317ac2f8920c83cb47a42fc41c59f0e301c042909482573ecc7cb83ec81e7064c0d681e481d7188c2e191f101864c042fb40af8c46170c05785f70bf215cc271801d097238c408b81bd0c2d02be31185c301e61b048748b37015e44e407584b900c2138a079d2670c4621841c183bf01863c94024812b068229d45028a3714da29ac17e8d19067a0cec6e58213054623bc3118861077e298c9338a7512aa265c4e98e7b0dea22bc0e280f308ba3922477c5c30cde19d480f8a691ea219aa079c62310c20efc4aa89971d1a0e0c2e1836306c203c40798229166e186c1a1889b04ca165441e84a9102a0bbc2de850721761b945344341a4ce188c4308383077e030c09580490682103455d8a191496073417e8451067a120c10982e518d50d069ab833b06820bf47f48219131e28e45008a41039a37ec03d845508a623bc58988ba8257262c4a489c7145628845198a1f13fe28a450d81cd08a211fc2078411025e04ac37c86f50ab2145c079851b10ce22bc1a18756a3e347bc80191f1251f0cec2068403149949ae9359094a4ff49fc520528b8d2211d2942c1bd212949fe50d8a0124f328dc76d8a34a4eb28a45358a4124df11446284283863e0a0a708ce1100c93e1e31185c31f0e2cda935c085037a301c87452678f2a221474647e38b8617e489c80af003a2cdc944861a89e721ec3f18d5689e313c42798aeaa4c336fc5588abb0ce22a5a92bc87910ee109c6ab473b86861cec3eb524f9f420c047af87d695f7014c57d524d8e7e48fe3c9870ca3ef47dc2f14e539a6a394a91ec26904ce0bcc113523b9082210c264503d93a22cf43f5903c80eb01d403252398b6216bc54c522595522acc0188a9ca43b10ac8a18064a417088411c8266a41306ec23b50b5997a085c698872f16d231b48d7832b082a20f44598e911e051c9e10992070e561d6a2c6c58d0b321c9a0a5c0e9077618c485a814aa3fb0c4c1aa902701d20ae403251f9982e202443f4ed194be3b4451844df8aba137a8fad131152946a651b8a05060a46a28f9c38b142d26b63ef89ad105944867678cf7224147b60ac82caa3ab19bc5d851c79406277450e47cf8f9e1f44459407991d2244c03c4bd3907a2f4c1b04f9d83aa3e728dfc3f504ee0f3a8ddc793193946e625f8504a3532c2c5334eed82d23bb249acfe11269466e0ac81ef07a945c65468a6514463b34504516d8402092236ac8b3115e228c36a80fb1f2945ae0ac83d4a2970aac1495137846227427eec31102123f724a7c03b006e253c4d146d59176226c07d86d49f331d0c7cc5131950a135c5604aef951a2bbc5594901844a0d62365c6cb12010fe61028226879b0fe423e8299079944b61fc88a0a2432e047884b03806e2c0a882c73f0f26200a87ec49f094a434421582bb032611023c4cab50f1229f2878cf05150243ae3c58abc97b316bc41e83611ce21cac5ec50c1956a2a3453e8cd31535429e06f85faa13b08e41c0509b836e2cce599866ca133324484bcbc31421382e1778e0aa11b2b4c56a8a30a0eb491c83a89fe9667163c25f8eec8aa3353459985508abb15742ab86f2a1172b343978ac2977b2a1c5528bbd158530766958c1ca0ff1d7c33186670a7a0574617923ca09f2a6c8148ab2a09b322441e502190760f42167cf5109c61f042b682cea02308a45dd42cf859e20ba7eec3a106f53dce3178f729e2f0bd4112826a9e1701241324935926a28ca782c7850f1229fa75fc2f504d60ae44174df9894249ac2524df782ce3bb26c7d0e510991c4e6bd871300f935ee3a0874300f93446688877e926b298449a8a7495db1d0457680188d7b075435e4d7595962b043e48ace9a4f072c23f49a58626269421082ab07e134463a085049a1f1d044224cb78e820202650c31b230530463378b68971718c42e2903901ce0eec5c5863107762b6c73e886095af290456b8a56964f3d443e08f51207e1f1258ec6311e69))) (q (q (ReplayFast.packedGroup 6 0x149405d8041204647ba292cabb24c2351208bcd47022d10c631186311975045e08b8ac91eae0f0c6ca4117822e0cde1e18d58822f2b0c3968761149628cc53a8abb143232ec0e685c323de0f1c218822f0462149408b8931066e0fd489c8e15097231c4283452585fa11444fd89bf12fa2ac45ec883d24de048c0548e9101ea102420588d7117e22cc0ab86730a4a193a08bc761149628cc53a838508a235445e781169aa311c43728e6a822f170c70a8c711f120a346a89139022e3e1a638c59518e110c62188a4a9c2b185c30d86e50dc634a47678c2b0d21380e2fc857319c136563c783b91b6636545c280ae9b2b350c5f18cbb11222aea6a1c62d127d344e1628cba99eb45b41354cbb8de224fe49f8aa4996f042c0838365007d32be3bb883f227e32ba649c615037a3d3263ac62b17c5307e51085d70de2281c7a180411d4229ea5c6c0cd0bc1074e1dd83111a2639e40d881d296f31e4c188910b224e1c32496c10b22311cee029819b0e8a15cc25d908900c913361d88858801316c414f88690bbe0a9c0c1855f115e22a402888c9121624b4266800901a60cb45bc873b1079002600480a11f8e1372266c5b10bbe157c26b84cd0fae2de406980a1013e20f43ce90f296f3177c2af8ec5249e226a566c6c50de5259e2b986ba91ab18b47b6465580be1aea309c73f1a910d9e5368a110e322aa2021c3b9004302dc8c7878f16b631d41b386130caa00845ec86c514d22e3452a402196f2010c3c78b5b016e31d40108613231e0d9c32a8b6300924cfc36786cd183e2b0c50c8a871fd22b344b38c9314c248b44df89fb19da177c46a883b15d209d41e74c9387ea324a4b3c78f16b6463c05b8c750c26195453a81cd245a0bec1888a4b0716259a64fc3fb2259235646a8a1914c248b44df897d0c7e031c06681590bbe20ec76b827707ad307e3098b7900861e3c5ad80b71a85010e2e5878f00852e3605b8bb096f3184c63a918f06ce1e3c5ad80b7004219543648ef48c270d9c0108c751eae02dc8c780411c6e2de43098b8d1575184e309886917b31b1455846138d8a2ab21b3c0210f1e02dc8c78b5b06ce184c5468a6515122d8c31bccf31411184e1b38c750f1e02dc8c78b5b0c6e184c5358a9b1d3a2e368c78ab31eae02dc5bc8b69156d2de63c78b4d0e7e18346a4492fa3c229c2309c78f16b6463c05b8c7500420d9c31b8613153a3b940208f968c271e3c5ad918f016e31d41b3863716c6184c2f380c310da0fd41aa8313062a0c5c6a1912f1699184e30984d714da33cc50846138c26298a31bcabb14ea2a945b18cf314310d9e63a8021016e0d9c54b8fe919750d9e3c78b5b016e00841b38d43169a13ac31b8bb11ce2299231bc5ff2342180a1b3c78f016e31d4010886d07ea463c1b3831306aa030c07180d9183e18dc64f8bd88c6f2d343fb8e19171a376a1b3c5ff00423d5c8c7863680431e3c7ab8c75016e463c5ad8c370c462de40108a6b14822acc5078abb1536114407c838b10d21f2455b87f706cd008661b80490f1e417c78b8f570c4631d405b918f16b624bc3608e37230e42dc3648a6717620084529492f96f23d5c3118c370f1e31d405b918f16b631ac497893f927e2862497c78f16b6463c05b8f5710ba30dc3118b790092417c192925b0dea1bcc436886907ea06042ad892f196e28da497cbb1039a280c508831316d20d548f080e11b4a24ba65bc955196e0f1c85f4b79986e01247ab86230f1e217405b918f16b60c44386824121ea20fc39f874104d203c401688150efe13ac8428b331c6e18246354ad795ae29aa49fca751c06292a2c2ca9b154a19d454c40b78b0a0e8c49f8c3700921e3c5bc862318ea0c44337918f16b6444c386824121ea040c78b905f03761cfc88180f1016e11cc149911923f60fc43bf8e3707ea13ac67a8d951c29377e7fe8a9a9b2b31b49124cf58c122a9249fc585074631d4188878f16f219bc8c7926119ea18ac692870d21ea24fc05b91029a4b20fc2e89055048a399a67ad18f0b0a0e8c63a926100820c443c78b790cde2d6c8328fb9127f43d4333866b0c22164467a4585a31e1e3c5ad83b916f631d42c2862324c2172c020893f1fc2010e5a68501008524fe8c783b918ea1e3c5bd85850c4624fc930804125020c145ad8e13190a012450c8abb14ea0e2c0e6896794ea34946ca84828b0b0ee463a878f16f6463c2c2863124c20104940893f1306259c90a908309d63af24c1c83f0ba2174c712823b1ccd259e3c78b7b0b0a18c48c79173077231d4930804116b6259c535898300863f824c1d28124c219bc4fa87c70f92139455b4967877231d43c78b7b0b0a18c48c7926100824a045ad866f0d0a29941fe886b0f8e377c7f0493fa562292a2c2c3b918ea19bc8c7878f16b6259c2c28a3714964ac433a8a3f0b8a24fc51a89f50f8e377c713493f8b8a0c4c422913d25e23d4482145858f1e2d6c8c783b918ea259c49f8585130601049304983877219bc4bb804920be3ff482b8ecb14ea19d453485c5161a260a82bc66f143219d450692cb161a24ba7fec66f154a19d454c8021a5962c340104e03a30e36a22c2c93f0f1e2d6c8c783b918ea259c70985851c06012482f4585a4b21614342917c9c071e3c68d83b918ea463c5ad8049196e380c50c8a031ffa19d41828d7d1419) (ReplayFast.packedGroup 6 0x21a4337819d2362008c0748dbe8ecb2b0c564903108771cb45678785167a1d94425821304520e0c1314431836206fc4068809100e1f1c1fa80532362008c218846908da10ec5dc886b159e2b0c6488ac888630fd456a8f890862121c4318cf51f1510c62188f8ba4c221b27c4cab115862b24525872d1f1220f418282fd14c2108c5194f898b6e16c45528e8d152d2b561fa8ad5085621ac5678ac31592292c51983891ac12b561fa846f084621ac5678ac315922b546b0443190d610c27a6c83f1de31efc2c987c29dab1efc3e2856b0a8d39be42b86188b9f173c2e6807c9bc306fc00c4d5d881a35725e0c3a5178136462b985f8974311ac7ed4aef81ca066c2fb49ef810a021c23946b595be43d20fec0410d6a22140fe490d99e62832444ca2919e6287a27dc3f107d606dc23a421591ae23644518215115107f644480410d6a0c3c3378aef22a2307c6c381fd148236441e18e57218107f66f080410cde1ad4187888915de307c8a889ef1f1219bc02086b5061e07f46c384fb144a30fc50544fb80821ad418784fb1daa27fa27dc0410d6a0c3c8e0866f078e0bf47698b61141a261c17e8eeb1fea49bc27d84d101f6135c48649ef9bc2010433786b5061e22245778c1f1b0e45441e383c31cae27bc5338a6314d2258c53749ef93de457c80749ef93de29ec7378a9893df3dfc325925b1fea1bcc37a854f13de114417e838524de2e840a18ef11c793786020866f0d6a0c3c4448aef183e361c8a88a3b1bc20f0c72b925c9bc337845444c1f9f92307c53286371519307e3ca885d07063f242ff91511e9a307c50f8a691d42281260fcf89183e11440128ff51d2e496c37a81cd038e27fc17e8c511d8a050c7c681009f1328fc50d8e9f14013d3666a8aa69b232a6c6608a0e95df01045778b8f951a1b145454b0d84ca20343bc4aef80821ad4444830f0cde0d9c2d886c515dd0d9e5138aa714f6437c1b38cef1419222602086b5077e107c6c888890aee1adc0ca8b8e93fb1a8405d40df81be01f24a0c2fd13f90ffe3af8b0d00f9078e4a081e2829316c40fc85df0292033406383fe8fb30a3c3ec4f43912e3e9a741c7371d05087e244910e8437087c10d91e697bf2f7c5674f118e82140430b86df1927186c64986169e0303a435585f69deb16643754ee5900a3d32767c8431f1d3af655986c515513ace23283ea9c57119400c4bff95621b4455248dd97fe10bc1d882f9111a2ea45ce819511b9387e897878117e62fa2606caa312b62aba5ffc42f07622234606888d085e0ec470f8bff0aee48740ca8b9c9c3f223403f910717fd303618b8c0d06a6037415c80650aee2ffa66fc5d30ba201f25f9c1bf19bd15d670f884c80ff2fcc71285750aee38ac1d8807f1d3b08ec73bc2211cdb1e4417c82629c5703842e485fa9a1f447c889407f9a1e01f603e807e9a1f2fcc2e38d0e9c4b0ec4715842b1c212fce1d8879117e62e0c71285751f7a487407383491d3938963c8884307620be471285770bf6039c1a48f309c4b2e0c3c88bf31f7a0ec490e806501ce02060248f1680ff020403f801898df1b446374bf39cda0d2418a80e901ce038439f83b11c4a3a7473b8bf29d3b15d45f9c06500922fca73bc73f1006210c2b5900709921dd402482669cdb1cfc3c88e771006428c7364e77908617242e3924b04423892736d1930fee401a72ac7f700c21f7441785651ba505760ae866a9c97434423284a29c2b0f04315886299eb1e543189031009233d41344ce58ffe1ff400c4bd38c721c8a48fc73f1f1508466c38e37123e3394192883d208e0844396927f24ca47043c98bd29be3296c5378a4516b2284a6e9c73f1bb536864368ace826704cc0244d95874239e26b7c01d22712f3e5e78a6c9aa329b43c58a629a8b15cc0cd86ba9a2f085c0038d190672060c7254cf7873e21646b580b2979f310c531479d8cea20dc434879d0c952f1e85b8e7693cb1f1c3d4498f806e00e403b898e930b0ef45e3497f819e07e2499c62708091abe43d86af1bb1247e6cc8a9c923b15d42fa490389c617e23bdc08708e91ae61d18354861f221418744f39b42256a260c5f50bee15d435c430f884a21ec18784c10d3e0102187c42510f221ec2bb831300360c3c6ec80650e1e02c46e944c1884a21e443d8577062639541578065061f066470242579cce13043be41d396c6074c12b89e8802f005c92b421b8552099201ec7910ef5006600a897f1e01005e45584f2802b24cc00a80170032240c5e7910d123a3fec3ca8903007a345c187900b1d96086c448862d10c60ee4736491d92060cde318833692071e5400b8019002a261448f84d7123a22144488f89258a3bac48180bb0082010c837886c923b24744f28019002e005448f898509ae16c468d8f1110ba0f0c7ad8ffa923b005c00c8015130a00f468b830f2016010448e8d1b060a3c4442e83f707863dc47fd403d99ee006400b8015007a2e263ca8b889a2719c42ef430f9b660c3a65dc89120612f3e3118bce861f0eb418743238d5217a2187c019002e00541878319064531c61c2884e979f170c6b74b878d5217da4bfc84d170e25fc68b4b8790921e0c1c18019002e005401e8cf7170d25fe00c8017002a213456c8393224225fa4bec88d1be124c62dc8eb288632aec218811719961e546894117822e)) (q (ReplayFast.packedGroup 6 0x6fc2a4836d0be64c1a27fc5c50ef21ddc11d84ff010a141435fd1dd1add13fe00c9167100a38b427f807d229a4c048f1451d91aa4c4c34a8df487a718c4164c3c31ead03066d9851d078602ec3c9804107a609bc0608ec717de11cc4208d8284df1e4c043823f21021dfc3a0826f0a0903064b58db30a3a02ec3c980410066006466c80432006030440286e30e5620f47f092148183010405d87930a3a36cc4b5801919b2010c8018f9923a6384c1e980331f362bb403e89230e5621041378935029a19b43338b330a6a1dfc35f822903320304078883d06d20b22491c923029a24d266cc3c31bed25ae28e83c3017637dc05d851d12d636cc020803300863f84833908b1dc6298249ace1312691c4e4c180850ba6344c66c871287a736cc28e80bb008200cc63d804319ca0f4c4b5c5cb0c56042c4b543d39fc20f4a763c3c30f2609045fd810912a61ad46b2909a9bef18cc7ab451d9b66010405d8f2d0a3a1e4c0198b851f2d34763c983ad194332840248af5988a2bd4613451d9e5a02ec3c980410066012428e83ad048231146138c838ef62bd615882268a3b400c57a851d143a0d9c763451d9c26400c6fb851d15eb29945448a090ece28ea28ed00315ea347428e80cf251d147650a8a071422282c96c872f0f92135c2d7851c95eb28dc6418af484a31de412888329f2f3f848f74df7a1164af22e9c5d3003a02146fb43d3a1162a5c53083d314653cb602180ba9dc748546334d7b8e5e390a6a7c3ad1ead344e3a0874300f92b761dc8adc99ab14044e04c1f832e0adc1a88438965f224c72248899112173c42183af12c118362e78b2f0c1a3d5a60ccc3914d127c66df8c3891132d142e185cb0b5a00cc9308db3111227c45358c39157527c6019926113e229945048b8f19e527c6019888924c227c461f8a1893e300cc4449261187227c2444d26113fe289c4448a28982f19ec94b4bfb908620fc91f49f194ca30fc502493794ea28645258a331576481453048f78b9e1e4c4f88b2e910b47046418a1e8d0729d4532904b14d5190629590c889231ab458342d797ae129a16acaab0b622a4210acaa90b622a3a019c7950065084660b86a9126e2e1a103c5b11a2507f69318a46834f1d0416a410f94d2112c52a40a99452287480e8a1e80672214818849103fa21ec60c90dd202e1f9410385ad19aa0b5c10385ad09222ea444281fd10f610cc80b90311c261f6c86f90dd031a0fd43f28033015208443208a69144e2a9c6fd8a0c815322140fe901721ba12445d4887b086640c486f885d0706384c16b82070fb61f940c685ad006623dc087900307ea05d44238c1f06c62b9405480371c2623dc801904717f636048f486710d06069c2d98a69144e278c10a815897eb030403e45499e5a35ea019c0330cd6199c2c885490e82336216bc207110a216c0fe901709221f6c313862d1b0e0b5c36e80bb0db60b6c21ecce517ea0062103c491175222140fe887b0866405c81887db10b6437c86e83f5087a18b48018207107910f62488ba9110a07f443d8433202e40c43ed90df21ba400c1fa843d25fa081e1b382070e5e29c450a8f71152523de51b9345146910f62488ba9110a07f443d8433202e40c423787db21be43748018193031a30643f2843d24ce3354373883f0b8e172403e811b03822e547cc88f699ab17ec7f3904119b12fee51a91c714a12bd68d48a4c86cf3b8c51541fd89221f9c6b58af50fb62fec337888510ba353c86f81fd075a36cc0878c1f042308443628cd5151908461b38a8a821f361c108403f821e00fa444c6c51111353e4428d1a842308447cb4711a006353a248c88510ee21e40cd885b0922019415988350e223b82248c88510ba066c0318ebb0d5a1ac424881fd1a3610e27cbc9ff144e28947e88a1a9f1f077c44b84a6857315dc15c8c2f0fd13e36178915a866b2cfc19a85e299f333e47db8b4a9f17223c4404f8988a2287a785c6c914490c5e18a831700f93afe07183a106a9037606e807c9ac3062c1aa4bed81e2256a5dcc62714ee258c54449d98d922762137c793190908361378691041a0c86190807c95ab14142c48bec820b09043c88d8321ea06ec7b3911922061d0c3bf8113020a16240248ebf044e099a4a9c3ab22651dee00f87431ccd1d963c3895288771fe43fd8018886302143bd41398fba30bc3ed87c70fd61fec3d687f90fee201c404880d0f5600640db81b108621d9409c8ac315922b545dc846f0fb2092411b8263078a10ea5dcc1b1094e2ee41df8ace977311145618ac9149628cc1c183bd05fa0d841148785167a084c7854ad590962e74237484b86260fc209cc7f70fb630bc3d587fb0ff200643ee84310eca06c40df81b7101a202440387ad0f8e212c56a846f0fb20fc41248843062619b411b813910ba21a4337819d004621ac9308e2f238603943c291b6827304e41e2c3c31e1504e61e2886904ca19bc09c819c95ab06c4406880908ca129c56a8bb90f8e35843328a2a9ac30e0c3e38d61077e477a5dcc38314b235841df8a5e95ab1f1c43481b1037e06dc337819d2362008c0749260909706c40db88090f8e212c2328b9d14b61f1c943484b88de29bc1f8831315e228b23b2c7c70fd6201c404880d0eca2b5423684690f8e2934425932e95ab11a43e38f59109706c40df81b70f8e) (ReplayFast.packedGroup 6 0x28d470990030eca0e146758af5045207b43958e67089e12a40a186d4949f439c175495782263e1a3b2ca35149a384c7fb47118c12255c5e844ff961a2bec80a41d389fe28d40e98a530e221d9452b862d11221e545ee8c7b10c6293450183b920a628723b2ca4f03a6294c36484ff146a296c52c872d12a2273c3c384f516de1824277922089ff36cc0e98a530066298452d871114b225444e78993149a239c316863114ae280c52780490d921e1c27a8609177603c41148b4b143a1e541d6876483a700cc388862309fe29545c28d2f1976298452b86750d8a293460b81d319e6280a60bca6114ae19d494b4b858066298438880eb8c4600cc6658d471b661e5428e8b8501d513fe3888c170c4600cc5308f971a8e36cc3ca851d09fe03aa60bc71117c3188c473c79521cd1c4605d8a550e22295c52886710b62296465f8a4e8e2302ec52a8a5b0e2229445278fcb14a622d67ea8e408e231c4451a80bb14b629545288a4f1f96294c3138033112229845f08c168e23296c05d8a551f4e29645288a03116a16c43968951139e264c38880331f362984526867b10d2331c4b987d311cd1c461ae8a5b0b621c427cdcfd51f3522d652b8a5b0e5a25444c986c50ce216c445a86fb11ae3dfc0e48f2d02ad3e9e6658a5b0176294452a8f9b94a63f2c5274f97878602ec7c4c6311ab13d663188bdc9e7f2e2c05d4a5d94c2296439f8a5d0f924cbc5278a590086310c52f4089842e02247d04ed983be0e9c25249078b9e27a475f823d1db1137626e89070b453ce60618bf49e5b1b3c8244009801207e2044c83710760222788c7410e864942771c1d70e493b1e0de911a9d7f18a47434e7382de211270fc6c90c110b3e3fd82ce978f17145e34df786ba39ca174c2e9208d0b3601982cc9abb0e446ae4d258b9634924c1c5cb1305258618d89608937059424d4df58b9e490a6e9ccdf23fd324e2e28c9295bb0c5456e4d9586223afa5d0c7f71ba52bb62e68f108ba3174457645c986322e8218ec3111b2905be2e3831c81c30c6c0b7407d81c201f20afc15f00f905960b2807c8227044c03e40d781ae01f206dc0db00f9036606c807c82d705ac03e40b5816a01f218ec5c900f902c6058807c82df0c7403e409b813601f200ec01d02dd046e00e811a8037006c0b741198036046208fc01b023d35c65048a0d053e28622f5c5eb14d135be338935492d70ec44b54bb997722a2a689cda3145106260c981890fb1344653485b114c902e605c811a99f33eec53149b5936a369403e450b8a16132267ad1631521336e79c8f3300f926c64d8809500f90c8618f832099b31b147bf48dd885e237443c41818302061c37a4c9b8cea30e2649c0e50d4217da641c0e72405315e1e08c458c6221825edc15311612c965868427115635ac43b4b0d90f61acc6ec4107820e440a57ac40d067124d62808c9289670ebc08684b310862f6c2e744b3875e18ac7438ae10a0624d40df8af5108212ca49ac9b112692bd63158ae10a063a1c0df84b3164a0c6c18e8e1e92d710b424e4935a25e18546bf492f837e3702491c21318890dae073836a91ab1d848c880bb1246188c46a9268924700cc3b080bb0fd6214c6ac83c307720eb408b876120a20e0c3f6892f255e35c453848d599a21e1c2f948858182219e31689a890a71e541df8bdd11260be467a80871a8117ce03b8cd1006646448ed8795230203043f687f30fea214c82885f3058a2852429c07719a213d43f6918101822e2c50a8db314e23b2c5238769045233e466d89b48be713d43648dcf1f4a322c30480f713e515ae5628a83179a2a82289c6231a8d13fe34a862d0db232145bd8f3e80ef010c03b42599082326c68940779b6601da0b3ca0f070e2902054c77b247901de06083d302ce012431686230f2600cc03b877b0a9213fc42b825900920994177877b05ea0a4c85b893f0a3a17142b587c70be627b4289884109f6400c3be8f510bf6030c94b8867067602a23bec7410cc63cac84286bf99ca1dfa2f9d0b70b8a17ca2b5c04904ca0bd485b85c50ad617ce03285f30ef2399c3be8ce5097e3caa2f9cd132082429a2b5c04904ca0bd485b82ef0be62c342b590a51e4a42422f9c9ed0a26210427d8f592679144e3bc8e67102e1384289425984b208de11b822700c63b8227fc79309fd15263c983ad15e901de0b380c107a608a412080770a3b22145008a1b072228da27fc2691906099a03bc03300ee292c7138a1b15e228da03bc6230c5a13fc7c482fd208a281453380f900ed13fe1b082fd143e27fc5128ecb1451059e06084ff0a3a1ffc3fe81668a3b13fc06087931eae0eb41df902307a617140198549022e1ff4672851d0be61df435f8e668be717142f981b90e2619bc8aa85f48e2721b405e8b69238517ce11d85f30ba717142e9866d10a644e22f9c1690e25152627f80c10f26408c1e988d526261a547928c570cd2201436e86d923ba3b920b3d02307a600640b385c511aa4c4c34a8f2522a513fe3c980c10a3a13fc043823f1a22420228ecf57075a408c1e98793015e1b6434a8f3e89ff03043c98f57075a0efc019902307a6171428e811709fe21043a08d1302ce11d42a48f5109c61a7482192a48a9317d42fc866f1e4a04ac94b41679a261d0c42080331eae0efc1d683d3022e408c2e281670ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185438d8115188d1c6e30a8cb70a02038471183810f221df230ac791048232dc43285030c2a00640db846d037e045428080e10e260df43bc8383107e1d0c5998619241a2ab40618cdb178e18846554615996e447428080e10e261f1c4328083048e0b4c30a87910ef21df4416871b107e0df473788988e37140c3bc877d186a20b441f871b0c31185665b886508d6091c28080e10c2a0df41c18cdb178e2d244268d7499b721944268d75042a02dc46d8160996f1c4c5cd4bc98dbe1b8400c4b9b8f2241e2389ccb7173608540b0878f10ca1ffc6728bc711b602dc18c846d17921c4c33a8aad1a4a05a46f9836c996f2e6c44883ad1cad2e6e4328ce5173635d2655c1f9174932168cc88651aea21343fe839707263e640088afb02c231763a092eb2215316e6728be90efd30d6672907700312e6e4268241173604244a9910b08d205841c9919897370e0c57d8049072e45648cc41a590ca389c3e3884d15b248ac8cc804505f24cac44b81a497233c1487549b78dca1b8c00c4975957a1f2456248db91b62a844db8975233126de46d8aa10f2a224c7468ee7174925d66658b9107222bea46dc79508060bfc37888651a3e19d4342868b155a2e9403b91811736389c22b8c670b7616e462e8afb11b6315c3e49199136e25d472c4b9b9a3e1a145d28795075a31146d98afb1db646625c8c795078e332c57d8ec9174a2b8e3118861075a03aa10ac3a30041002610a8afb0782002210acb91174a1e3c5ad821522e62b8a10ac0c104292e464ce90c7174a219405d8aad0cf608544cc8afb157a2e147e58a9d1faa2b8e61f8160829320f41838148801326640908f891eae18cc5d2917313d625b44d78865018200224ccc12113d625b44d7886518f60f0c7c48ba5017645cc004c0091559236e57d87c70cde45cc2e286310bea17dc81c8e7d0186058462b8a6d18e2266443048ad85ee424a02dc89719ca016c672801905e220b23bec5010a0604541b281128c070c1c7af45118a22186a0c0c3ab0301041e288861b0c2e042c0838ee48a2320fc57185ce89bf15bc2d5447b8b9e1e4457d81cf0a0227ac4b689af10ca0e0c0c08e27190a35d41c6922b14da0c5c06c81d517ea05148ec86250c522ab49308009174909be4328e2707061e443e38ce500320d9411f8e9305de09bc1318841105a35d41c6922b14da036411283550832122c91941cf8a02140c65b41a395f61e0c0d1810b19ca33543bf823b1d61068e57d838310ca073c0d18d74839f1834315861a83472bec1c188651c4e1e0c3e3838d245629b417c81a3112e3e3c0d2d2191069068e0d186c11d7a260c30f41a385f22bec5cd9173178e2e944f5896d135e21943e38009155a1bcc5c8859d19ca20ba0c0c10d0d6a43d428080e0808b2f1c0c08685174a219433a8aad0b8a19bc42688470bfe212462187831e0a2af40228393072e0e340b08afb1c4e0c4481c876f048221147a8877c808b2f1c621896d03021a2c60b925b157e1f3c45687d109de1a1426f886510923c1455e89af0f0619d42b0884d07061f1c53682f908f6048402281cf033e3394417859d0df2147c0d281a309d618143bf883b045209041b48e26839f1f4445488db00a2245445784ef19ba073c37c8b130a2230d43018837191209cc62a447b8092309c2ba4181909a305c5e38849188621b492d8e7b0de61bd4288896d054e11ec0c086091152049c7874bc7978e2aca61acc35157e1f544f94c358fa21f246c94c178bfe1b248ba8bc78f922ada550caa10f922a725d2ca930f922a3a5c2ca830f9229fa5a3c46708d20062586c31125e505860b08a2a95f728543e48a1095bf225c21584a1093e077417b8064836b2b7c0da801a95bf4a0c0da801c94bb1bfc8ee85f494b71884281861694af1bcc37a855b18b50c8e445832294ab18a45704a53842e1d6a528c91f135a34d2527c79105f240cc41788971df128760ef88971309280e5bc8d1c93271e4c3868d1506360c44024854883a718b45a340b79b66074c0198a61143a02dc52649518e7e336a491c62d174902de05b8c3883a70ee401081d28dab0e8c1888379169606ec7d442eb8376046205bc1d305d6294405b862d1a9e02dc1758a510cde074c51a86d5110e22545308e13149a248c50e8c7101863d8462883d3241d24ce374807c924702dc0e982eb14a218b481146d583a60bac52880b70c5a2f8a05bc2eb14a2074c05b86d51266188c49149338daa28d452b803314c219d452a82eb14a217140e980b7143a1e3c337885b0bee224c0618c711499248e5298a35143a18c450190531b66293236ac2eb14a2074c3c78bc9149a295c0198a610cea295405b866f0daa00cc52e81d28dab17143c7884501c2248c02f86d49247171494d84bb181217d43b2c63113f11b5636a84bf15bd1b562e28f2b178e198c25c8ee485d7175c17586f100664a02227c6cf1ee90bae0e98a57231e074c3c98a1d14ae074c1758a530c4e24cc5768a610cf629545a880f1174e29342278a351c263142227c1d301c2044c3a1870c880b077440f42eb85d6293444a8bab03a50bae2028633140616bc50e839105d62984443885d075a28d48018c3507ea32ac7e88a5485d7280c23c804905d628740e989231ab910162d785ff143a074c4a889cf13261014530868f0d1a2e945268a4f1a2a) (q (ReplayFast.packedGroup 6 0x12bc064833f0ea227aa257c2ff107a19940348067009612bc46b88e902b2148492244af85fe20f44c0893d095e228c7d089ea895f1cc44f541f38ea207ca256c4ad095d358e178889703be3e3c2528053224902063ca8b8b01013576112831106ae34be6d2807c9a4b0c841f84d1d99be374c751866a9a2b1e4400746c78d8e35ba66dc24104c5057666f819b032e05742a28bf4999b1a540b486dd186132de06d85f89957007c3a38ba4990b0adc0cb80648e370e946e1837b136e2d1c38d861e988f337c0b5866b199a266261bc321108930d62e385f70bea03944bd90ca8a0b188c6b685048eeb170c31190e90c3606f43ba4c1781b617da5c8c6fd063236940b7828f174a3d345c84be383ae392a5eac1b700352f1e18989b5051e22f43ec4ba58f7e1f0c2c98546972327b45c2c3eb08da11ac00c4b0f953629045538b0f14510ebe1d78c448ef301f41aa405d8b86188c670805d0bf1090e41f85cf0eee1de4281824296eb256c078910a96b71d043a1807c969347dc3ad4b0f8b6e33aa1b5c62d1fa5052e1dd863102960daa443c3191e76171437e8f3307fe05ac2e4866b1f9e00648168d62802f221c00b4afb8c4e173482e861b0dc249da56dc40313b92a8631186270c5636fc02080b70b963bf450192b108ae2a846d982e90d0a45c2556c7930b961cfc88287f717d626dc83f80189543010c77e49e18fee1efa06ec0dd17e926664cc86910cce19ac2c88018933305a45874983908617d24bacf250255240e06a800726a51ae618886b891b719d495a48d587220cea429c9f913c237d23bad09524ee240a3a7c19707dd1c7603290930e3e15b42fa471985c2487a2f9c1d7003109be33d8bb0838b1cfc18c86fd134205bc710828f18c24b3c00c91691afd06965218a47034a431c4498bab148a07143c38a38838b2914449872f0f2a214c74687eb147a2f3451c41a5834a28dc00483b90be506960d28a43148e1cbc3ca826f10c2188c0e28a3c8be72bc450d456b912218b4431426f946e074c01080771482286c64d8a3e838b28e45228b75148d0696521800914721e1c52281d300ee29046d18a3e83470f0c0d18a391486291c3978c37148a1e1c3f68bcd199628f20d1c631075e3562004c009170905863708f5c80bb15cc82040098012219402e81a31ae905261d08fbe80bb06948cc886500ba2a841378aad0ad617cc0a48161081a1c642d88ba5038a21b238cc8651c4e058417e80091729052602e8aa11a8e188c0a441c58b860024337867519c2407c5e381c51f0e4a1482e414990ca09bc5568ba50cf615ac7138bd50b6217cc57d8cbf13d600248c089af157e1f440a445f380ba332c550456b8ad617ca389c0610b5215cc7d5456b8ad6351c0b0886504de2ab40d28c9b233115ae432826f155a017455081a52332188c315862715f62f1c6df871884df09bc02e8aa100122f8405d426f801202ec02e8aa1110a02be3ca8513199602ba02ec1a5233209bc004886500ba389c2b58aad110a2f1c76588d515f640a44cc456b8ad62f1c2db886500ba389c13784f518f635dc57d456b92de09ba02ec26f09ea219465d8bc70ad60174556456b99762f1c364856b02c20e8c188826f09ea00248c08711157e1e1c46a8bcc8ad715ac2f9ccbb178d15ae137856b0f0e2afc1d684f511b61b2405b83190e2115ae13784f50bfe00248c088650e261f2465d8bc70ad6305c2f98dc515591c4e137800923021c722bac83b1875069643281a51aea224c2ba90311c4d15d643281a51aea1c4c3a78623154218c40248afb0aea05846db822917111d3e43281a517ba35d22bacb8510ca06946ba87130eea2a842ba826f0f8e30ec3a785b715f62ab462b86311cfa2b6a3a7c26f10ca06946ba87130eea2a8427a85750e9e38a471347758c4635a23a7c865034a3fac6ba471390ca06946ba8713174a0ed400480bb155a16c433d918125f51c4e0b08865034a35d400480bb155a2e948c085b10cf621b441e832d03f115d643281a51aea00242ba80bb155a1b143688bc7116a2a822bac865034a35d42ba90c7178d15d643281a51aea224c00487c70d8a1b245568aa11c8a3a343118e7d0a0b35a43f1447b8d023732137c00912e906965c2800903472e444244045a1263dca004c865008a35d403b8865155a06948cc81a315f621940228d7511261e3c2828e270012074c7468bc71a422a82004c865008a35d43c78b5b02c21414713838705fa2e9400480cf0cf616c467887550bc9068e43285051c4e01146ba878f155a06948cc8b5b02c20bf44498e69034638545d29261001248e43a741a590ca141471380451aea11440d28161081a0a7c0918ba507a62bea0d2c865008a010c6ba41a38c622f8a022c045233221942828ad91c4d01165c2886504de01143c885051c4e310c4268849245606941c1838f1542068c23d87751ced09be3c887c704de41cc5e3426f90ca09bc55686f1008a02143c887c705f220bc77c85ab0ade260c795426f8f221f1c17c882f0b3a2d7a022c8650f8e1e4402d8ce50a0a389c0228aa119aa2e144248c43109a15d41c7826f0a06068a022c045170918560b48af28a0b1f1c38986150a0a1df63c8801105f22e6c3a08d728e3716542c786628a0b1854389879100222e6c42087410a0a321410a83ad0209185665b850101c2) (ReplayFast.packedGroup 6 0x28322f5c00b0cca0a94201886d0ac200a404787388a431e0c005802902ce023c20182ff13763454557879115822a145638219042e3a0c396883d19163a4472888e911660b2c3408c8689f3225c2d384f90f5e059c4dd857b010a002c014808f0806199443687c70ac20a942908aaf0d0239842f58acb08760be441847af801600a40b3808f080619944368561054a148439b8987141a1ce634084af11651cde3c18d548a431f1c0078de3001113e62d388970cca1f1c41587f9001111661d28f30853b077c14e8f8e85ab0be45a384a503ae00640248102853b169c6f488331bd6014c01141258712290451b8a1d248d031644b8ed880170bfc201833f10da061433786650ac21f1c06180270f5e059c04780090f2e03142ed80a3053a03541ca8387072204944dd8ac1152a29245398fa5002622dc56388ed05aa0f4492282cb1cc2002c0fa84590c7e38bc7b08c0c88b31fcc4578837117213e43b542d59152236454a85ad0cde05343228f0302b22abc378819f09ca199c7e793390dda00640898dc2853b100c43686650ac2023c17f88c31192234c454829d1e360f5422d864502b1031617f8403067e21b40c286650ac2009c3d78167011e20f416a8395018a26ec560834326750b5617f883d0cca00243cb8403067e21b40c28561004e1ebc0b3808f064a0b5456089af200248ac14e8f1b00260f5455e809f0e721cdc45288a711b223244768459053e035216ac40310da06143328561004e023c17f8fa51f4222a445b88d9119223b448182cb0cf6134c201886d0cca0bfc2ed80c9107a05640d482d488b3116422d852122d50b5694991ad05aa1482257c40310da1a043328561011e0bfc25787ce8fa33de494947cf83e620f2168c6650bae1f442018c6d10da1584378808f05fe2d845a18dc91e061f3c46f82d1000a0872168c561011e100c17f82d1095e20f2168c73d0fa20b42382c70514b91bbe4dd897915d517ae0b389791376023c94991ad04ea05445ed42d19d0a1e7c16844af8c8a3a440f7924485a339441ea41f3854a445c0f94291900a24ba0b3c4af052229b40b382d103a612bc1488a6f08060bfc396883d112218b4192879518f640c4746851d14ce0cec2db80c31eda29a2148c167218e0b420b3c2d1095e100c1488a6b112627ac3d787952062315c0b342cf89ea1c42148c40310da19bc33285610f8e373c5b882d1095e023c17f80090f2e0a445368aa912da224c80082a51e360cfc22b80c31486302473e8b66852319940048797080621b42b08dcf16e20b44257808f1f4a0a444b28a69116e22a444988ed119227ac2eb840305fe1ebc19f8903070e40c451f42918cca0024201886d0cde1f1c16882ff078e171427285eb067e030c2fd8ce11cfa138c7a882cf245e018403190fb21223cac2cc86ef05222c9a2f5c6650f8e100c436866f09ca0b442e28fa50f2e15846e78b71095e023c17f82130052085c3a888b7115223b446c82cb0bd622c4799809b02b201bc22d827b252517ae22b8c67252602b42f548b1932628da341c3871a7517ae7bc82d580de0562168c2d10bd60b5405d840310ca0f1c33287c718e61cfc3fb88930f1e29443df42d18bd60b4416a45eb85aa02ec257840310ca0bfc19283c70d062994536878f112217ac43183830676033c63d8a048bd7189c3198f1285ab12bc43282d50bd6347a16ac8e1077e0b5444a8e5685ab0b544588aa891c321949308d1e91630b547868a8e85ab100c43288b112e22a444d98aab19ea0b5443787c90fa61f54047840305fe390c7d087310ea239441658eef20d922c625782ff0e5a20f46c38d1117ba2a8468f44af85fe2bc42258c390f8e4a4c8d6826d095e0024470898111622a4405d872d127a2a2a458c44b15e212bc00488b105fe17146be91ad029a30e43378fcf0c7e1f1c949826d130205f42b08f1b08f2023c2018325078e1e544c789e10c5a18c4376934f226a067c3c3872d16e620f445780ad268127864308e4f0bed22c61e38795131e22c44488b6c931f1e5457148b18f2a0bfc61c8af10f8e112c949826d095e00244c091ad02fa158478d8479011e219419283c71c6e16144c783af226a4d3c27a878712c61cb4938860916de2dcc4d38a0d01ee22c24c7c4af1872112c8d6817d15e2158494982ff1e36023c20189e107062d845a18fff131e22bc0f7904c93c32bc43e3844b252609b4257800911c2100c6368c39235a05f42b082ff1e3611e40478325078e311494c8ad724fe00946d48ef71a2e3c240d048e188060bfc2eb8ee71ee20a7c47080bb13031cfc4f048e1880621945538c7b1ae112be57882ff08963c6c61c8561011e46b40be898116c222dc5a1929311c212ba4c0c98107220e0c3ca8a11188a2a3a4c0c47908060bfc7738b2918f62aca257c1ef0439023e25789d3011e0234201844b090112be25789db127227dc4c08b4313d7084c4c9cbdd0f2a0efc17c86311e612606449903117ba272c3188387138524f6322883c9273013c025806900d601340338d931886275a442c791206512be68f86850cf6279c4f184af13ee175c05d808d127a270c4428793127239a44e58c4913a524f62eb80bb15b6272c44289398e7e264a257c67b13c61a144f3840305fe2f0c4e184af0b5e176c4ef833b12720e244e544af85fe100c33d8665107a))) (q (ReplayFast.packedGroup 6 0xcc20f8a5f160a013c4468905152a16c43ed806714624c645634067885e21e2027c033155d013690a908280971a3471c401793ae02344f1893913ee0e1405d83c32626132c00b89df00ce01a4026806b0096013c745808b012213d428f43c3802e0f0c4ef408d802e277c0338069009a01ac025804f070a023474543c393ce1b2492d408d92c6275a00bc06700d20134035804b009e0e1449c89f7011a11644e9845b07720f0c1d689c71386272c17e84af13f6499c6c989db0176278c62484f9139e279c00b8e0113e512be49c89f708b60ee44e3838308b212ba22dc93913ee116c361c6231ab1116e22d89e7070a24e44fb89db0176278c3388f1c88b7116c49c889113ed116e49c89f700ce01a4026806b0096013c1c28ba313ae364c4ed80bb13c63a546d889e688b324e44fb88b5127227dc3ca88931c2a01240054385927227dc1c28043138d0e1649c89f7070a272c1d68e57112224e44fb83851396353c3c0845913f50e163c089fb127227dc3c9838513a60efc22d892308b23d5a22dc78113f624e44fb89db08b6278c0208167139d116e22d89df070a274c3c089fb127227dc3c980910cf631044e18e690d86279a1c2c781070a27ea22dc78113f624e44fb879308b6279c3138d4f16f6271c3c489db07a6248c28e84ae8f1324e44fb845b13ce189c6a789cb0f262dec4e3878113f6175c3c4867b13c62d4402080f1174e384c62889d28f1324e44fb879308b6279c3138b7b138e1e044fd8ba71872274a22dc78113f624e44fb86f108b224e44fb845b1ada274a22dc78113f624e44fb87930f12353c5bd89cb138e0e161c2845a8f1327ec49c89f70c46276c0218fe5138d1e0649c803313ed1d463a18cb68e731a9c7c14257907e095a39bc15f00c91c6e2ca8b468bd719142f547178092309a341c7fd1a1d19164c8822102dd17ae0738991044a43fa2c0c31921851486188842f234513e675089da895f274c22dc40d26ad11664f3925b1e3a1b2455089de87ab08a448f42d5855a355a168c73f0a021e0430b8ec70c350a962fd84cb0e4d08de1889034843b0c5c71241f38b021bd20d4c1d70e2e10ec8d9417587663e3a092c3b1173103163ac886b04260fd48c4408f8786039c7df9039171617e4577896680170efc44982f90f2a2e2468d826b040208da002c5450641000e00184d30009000e062840302ce000c436866f0cca002c17f83c7000a05f46e483d1248a0e0c1ca8ad3072611140f78a0514ca265c7608a6708b248c2002c0030cca100c436856100160a94014808f05fe22a40f988d9107a049422d844b132e17ac002800723350496201886d00164a4c8d681ef024903160b380030cca100c436856100160a94014808f05fe29cc2259293235a07bc0be88b71256031441e81258c8a0012062c2a50ea21e7c3eb40ad8c5e18a493d400380060b44005840310da02b4062929303de1994201886d0ac2002c1528029011e22cc0b389bb05fe07cc25780051079031600580290cca100c4368561054a023c1688003015a22a447e88c9024211e417f845703e60e6419d883d0bb624a2056c1670806219417f8325078e05d4345817d1b922ae41e88383112e077c2228df880070b4423c800b0426059c20182ff10da000c345868102fa37241e8844505f204940628aa71a2a0b54036c7891091000e332840310da158400582a50052023c17f88a9116622dc46c88df11da13e40f9883d000617ac002800703de0f3c1ea845b02b100160058665054a100c4368561011e00a445b88ed1166237c45488d905fe087463682cb015a056403781a90fa1000e001806d000a26ac10e8b7118da47b227cc00b00521994201886d0ac20a9404788a911b222bc16882ff0de2225c0ef81f3107a26142229293235a07bc05686451e0605640368e9888b30a940148c6d0ea20b2c41e88ed0b7616e445342d188060b4422c84f90a422dc44d585ea8a432f0c50644f988b2100c168886d09f214843428bc3141d14865e18a0889f31994004879708b2100c436856100160a94014808f05fe175c27c92470676372445488b7119223b45e1890289f317140b382d10cca1f1c201886d0cde002427284591a2a0be42b0800b054a00a4109808f05fe0e9407082630472026c5e18987141e28446e782170ea222cc451883d0b72282c089871a88b3059c168840310da002c1098a171c5e2ae431f8d151b9e0be427c8459149113e600580290cca100c4368561054a023c45488d91b023c1c34142d5874a336a168c16705a2285c29084f905aa29241c3873685ab225c1d282d48e6f0b440b38a1708060bfc19d80cf1f22372c4dd852109f21bc40058029011e29246c08457252607bc14d873710de1ce44598f0311be228c322821d0e6220f239cc40305fe023c0b3800b09f214841688a171b963e4419d80cf152a29246c08457252607bc14d873710de19bc061854d0cfe2abc39c88d71826056239cc5c5137600a445184a91fc51cde17c89bb112e084c3e39033009209947b1819f0e6e1f4c5604737805222a445981f311b2228c41e85bd02b10b4629084f9080621b439b8dc905a11cde44b838305aa491a168c2ff011e002c014840310da19942b081f3107a0a9445b88ed0de20cec2ed8f030bd61914002899f05a20b2a290c52102ce1cdc4c385eb1a2a) (q (ReplayFast.packedGroup 6 0x73426b8f2d1626179c2ef80c7019a16cc457889b11761fd411689d096c3033c5548ced14f52d461148db6968748ec19048e586263aba2eac5d50dd110de0cc843706a908ce45f88e504652ca65838f8a962f1f94440464184ea09c43204b059472281c53e8f9f14c52c0e9358f868a0f02140418507003e092257ec1bf20b10c6e3748d2e85d70c6c1754af98ae63dbc3ba4aeb8d161bd2574c313051e39ca571c911115d2b6e0738d6b10ea278a568c5c31e9119560318654862b0c548c14a5d84424842523c3110291278e1db9142916b01f42fb48578e7e20043e247b593c628423bdca1f143622d45124659941e2a6c52080f924e9185642186448ba7139c0b7411790b6224408b44e784761dea1b8c0e106e22fd220dc0e503390ace18c82b300310e26110812482bb40943484135830e2382007c5c5010605a4666800f003e04d41c4815d06260db40df81bb08da30c496d8b330cde1a7c34e89a50bde039c30e8789127d05761c4800f003e05a42e2815d0d3e3cac6188d1d0a72297486687e710fd05761c48135001e007c6668169010617140ae841b0ba643dc30a84e71a3a17d2273c66f09cd1856007801f071205a404185d302ba106c87b8135199a1714318893f0c2a0aa479546158712003c04285c50cae313c2fd8a5d00be27e22e9c08302d20e240ae841b026a333400785c5186219b433784c70dfa139e3c48337127d106e2e289b7166643a20aec15d0713003c2e28c050a8a1d1479590b7050e48a415d8bf682bb003c00f81690106057418c82b388da0db20aec13502b90aa6337878882bb0574846884c82bb2b3c6ba92e0826b003c00f8ccd02d21714232861502ba139c61892db166619bc34f869d0836251c154813503aa06bc2e9861f0566127c449863a841f2b2c5178389148d04d6232861502d2139c618869d128e4b6c154815d0d3e02142e2866d189e106c337800f003e0704725849d070604c42e98857041d04c609a81310bf1139e0ae84650c2a003c00f81690b8a06cc2738f2b1a3a14e42fd85f514ba43444a3805f055227e409e849c89cf05740d9846502d219bc34f90b70d3a106c4a382a9093a0ace1c183bf041f2134273415d88ca003c0b485c50a8a3cac84890b7050e251a007c16902ba30c434f8ccd06424b6c7d984650cb22264107828700d60acc02985c50cda211439f87b5001e20b232cc16902ba30c434f92db06423ecc232820f050e01ac1fa8ccd08da06ec33785c50fc22fd42f780db10da045a0aec20f064217140df81bd0cb20574795420f8b8a0c840428eed037e05a41f9820f09352ab65678c6d158105760b483ed1f6614f4129815d00c9297600f80830b8a42dc1498f2b0bf62fdc29c90cd032e43442214a57a0d60df2528c28f15f927ee66f816b0cd527de4419025050e05ac42549f38ca6193c48f8677116526662e2899893d7072c0e389e7a68222ba4f1ca6d1d962aca4f0caa71d9629a24efc631140e283c4a286750b6e1b2c6e788db1cfe3ada4edcaab14f63d6427a8e291419275e6f88a9e93a70d441a6826a8faf1f5c53c49cf92de298a4e5c8a511b1271e2058d26938728942db8a26937f226c45749bb94122a247dd8a76936703e4829895b144d1bbe45d88ae8ad71e541dc856a87872a946388a24806b00d41e14017802e1bba4d7c017200126ae00b8e3e934f00d400b8a568c83005c01a86409347005c64f499f802e345a278c035002e13c24cdc035002e2b424cbc017006a42d24c9c01724a9263e00b900c9317005c5814987806a32224c0c0171d1d12d600b84b492e3005c01a8e0c882f005c20b4047806a005c0234967806a3f324b0c017006a4c224a7c017006a31e249ec035002e39421a1c035068524e601a801719b924be00b8035216523e600b88f89257005c85e491f806a3a42482c0351c91240e01a801715f1032e01a8017019523f601a8ed691ef00d474c48e1802e3c0a006c0350019229601a88a4914700d4451489b806a226a46fc035002e2ba245fc035002e22fa45dc017006a22ea454c017115122de00b88b680a3005c02848b3802e22ca450c017114122be00b88ae9187005c58b48b59d9627fa458d2ed14d5229e0b380b690df1e1c50947d794c63b2c50347d184be40a450847cf8da2192a3d7ca2514ce30e45524789801221a23c0ce210ad232aa175c37d05d60de228fc51f0be91c4e8498f608a3f1c4c27144fba4a6297a22dca5f158e2b04524872d18cd11663e285911da904b63a08743022100ee0ea810b028900e60da861a806f0f3c1eb817b1e0d00d601a89bb007626ba01ac035134600dc01c89b303a6116a01bc035134611644cf40358f02147c4c38039136613ec01a803723761e4c47b8a0313163a3428e812d133d1e0601c89b309f62eaa28fc039136631d427dc033137e00e44d988930086265c4c584fb134e01dc75c8aac89f7224464d89aa89f30eac4b0403b9886266a01cc9af007200ec5dd8787133512be00b86751b4621b4325864d054e15540bd900088b726ac36480370076182222cc5ff129d0f0e1838d08870b0c441209113073e442c7b38f1106a902467858a28811b0a3c143816502b614ec032406b810602145c284fa80d301ac034808b8fb6223443c87f70fb61cfc3de888d163e2c1a035c033158101a63ed888d10f2) (ReplayFast.packedGroup 6 0x30604e83628043008406088911a3503060608cbb00410b6e2d890ba81830304720802084a3157c2ef40c18bae00840608891096634dc31383b5009e02ec39f878f1cae1fdc5a689ad04a2485c16d875f0b1112ce63d80208183008463d85d709660ed406044b3968a0082060c0c1009d0ed631f83b5143e28944ff89b314350ed61da8ec314090ed633d8ec31882299a010cdb3004105e604f817902ad0086010868509660ed402744b38bae21b405d80410086497a1dac6850f121e5c4368869054e16c4362864b0c9a15540bd84b319fa298c2068a2100860ed2259c96d135d0ed634286c519fa25645318a8119e623e45038ccb14f100861da8a7d0042152455a40218bba224c01083c11cad0ed60108b2f0bb900862ee867d14520ed42eb8021096519f62eb867d12fe283a33ec889009d17762ee8a2914d6175c33e88898082229a33ec5d713e117762eb8043096702ec0278dbf0965152654d81b519a512ce2d88a7d197e2aca0f4c19103d10b26019800a826705941f641178cfa17840bc864c801704cc0058013159212cc1648a87022e2a5c63d8abb17b2334c6658aa48967045c54b82c9009e16c47f48a1909663d6c519450584722942259c13300160c44926800b07462a1c08b8a970592013c2d88fe915862b2439685dc8267002c2598a6106320eb444485051a9e2fec87a918302661522282c00b075a12cc53083190592013c5438117152e2b0c56491db0f0e3f2c5528505021a295a282c8891466045c54b82c90a09222600583ad2116045c54b82c9009e16c47f48a87158624dc10a800a89670b240058117152e2a1c2598aa517fe222410a8f209113045c54b82c92116013c2d88e43146512ce08b8a970592013c2d8800b133a28cc44482ff127e12cc5ca493f8016045c54b8fe91432280c49f499d80160eb4164908b022e2a5c02785b11fd22a1c5618b79126f2b242eec787169114968158ca2809b013454b42c9822e002c05d8013018101369308cfc8017045c02680490592177400585248bbb045c02682c90bba01046d98043126d0b262ee804d0592292c08b862713b22ac402080b7147e267453a4a3f94322d6455249d99432276452545dd809a0b245258117017617743138a3f1549177608b80bb1b661492026c2c9150e045c54b86330c562a948c38f21059218cc3158117152e3fa43c98117242a17745a684eb0099177608b8a9700ee49842ef42c98bba0b245258a99022e2a5c05d804f0b622b0c7fc8ac88bbb045c54b8fe9143217745348a999a8e28ca534c117152e24fe067893e947f013c6378a188bbb17748118a3293b331bc55245dd949628645ee85dd14ea045c4ec804118ee02da4ecc117152e141650c80cf1fd2141249fc117152e02ec282cb4f009d045e4ec893f066e28fc311856b0a0a1e5408b450595f2141251fc9d9066e36cc3ca8d43022d27664ec8cbb1575289e617828702d61f042e48543003127664ec8be11549276649f8ac915862a1c3c385ff25a60cdc024879504ce08a45de4267875a17fc175810f04ce089c4ec8b4a927f0cdc6d9804316c6074c3c78337022e188c49f4a0d837e2fa2458c4311da91c461d68710836b36cc0b3c0811c6d03260c681b48123032406889be8103024405b80810086059a040c091016e059c05d85c5012202dc45886c10772020485b89f70dd21d7c96d922f23b241824fbc00913e927860a6817e812322c4020809113c201dc8c249e19162010404892270b8a1b043f692c722e902462e2800f0d8243b421d87e100c64cc41ff89f70cde30e4048416782ce02424edc35f1775266653e904f156900162e2869f1972058c7da8005133125961558d6a90c71acc5d442838d6632dc0b9c6b11ad61a7c866817305051b5641f85f685630eac975837c845b05bc2fb410f84ce0ac413440cd809e39d2054d1b30b4e16a45f18018809f013c05480cd24c22ac45458795112231ec64e8a0d144e033c0878a9915422f744318a69075a2a9a087ca7b01522a2c0669261155231ec50688910f2a327465a8a26815302a419b8a0c815325940548a270086043c0548a2714f603343378aa915561cb43c3822d15ba48440b782131b2e17ea116caab0152289c0908049077229ec0878513153213d455487870f2a482c03e90110da9043e09080cd0cde043c1168a990ad7407c5818ce0845b043c51f856b0bfe1bc471b89db13c1043e0548043144d02a60908325021e2aac5b18a3f0f262d8454c856b045a29a41df804916a202a25b1c793075a2fec650410f96c22a64554856b0066224c5588a6920a6103451f8dfb075a11140878a7b1f8a1e1c27a901096c3033433792670c46338455880c3112629a44738aa798e228fa2b5c867154d03360668a8b0ad62c7450689658f2a36cc8188e8d10b628fc54c862d13c115ae2b58a270066224c60c8ab0921b170c311901f13721aea2b5c0cd1516144c68d80cd15160ee43ca856b112631145538a691c6e2432066caa9019a28344b28a7b09ae3cd4315914e92cb013c558889314d2259455580431872289a4b2c89314d21e540278ab112ca03345068a7b1872289c5b18a991c6e334a4b2c0cd18f62832066c0cd1562013e423804e845b3b2c51f40cd94f62d845138aa912ca36cc68d804314d222445558aa71bfe1f543c3872d21b6)))) (q (q (ReplayFast.packedGroup 6 0x110a388cbf10ebd153e0b78631182d05de1e98b62804b1b142db864b0c9a256c01286f50de605dc71e854f056b234c457403f807e0b220e2c74712d900fe6d9803e8193170c18c8da50fc2044a01fca61038a1c3401f8be10012013c6d18edd133100fe0e28a6110ca1c3418c8da501922a5c5c88747056a27b401f8f510ada255c37385090e220fb49418c028e2311b42358aa4807f0ad438680c910ca2a5c5c88747107e0c646d281c514c200fc65b85f50e221f8c2b7856908da11ac3738509154900fe4328a6101920ad44f6870d152e2e443a3883f063236940e286230c621b9c2848049007e17ec79289750b920fc423680190f761edc54c403f8e1a18c43118063063236942b785690bde00fc5fa83ad06320dec8188795139a0f9c40a87c0807f00b401f85c9154b10ec486c59b00310ad638680c910ca2a5c5c88747107e0c646d28a61009e24340b38aa5137a0eb43188049056a17ec33786bb031e2fd4078895b006300c454d42b58e1a0c646d280df00ca0a1c17a8795056a09aa552c70d06323694271490d8e1a0c646d281c514c221944ab890c952f032453083a3809e1f1c53d40c98e1a0e8c54b80c90fba40948fe4a978e1a0c646d281c514c220fc3a3893300ba38143738509204a2a5c01f8ca9087614dc54cc5a50b352a5e18c8bb307b62fd2064c70d063239cc4228ae91e9a4b3c0648bb2806300c46354a819872117a0e2cd8b009e29840e2821514f7368c4358a29081a29aa538c6750f1129a618c8b08838b1c343e381c500112986433870c94a33754032470d80660eb418c879514a2085408287410e19294600580211b1a32ec546804124c229945c786f5039a28246658a3f9b0e49722eec1c70bb928f600f85c71ce612f43b2c5f50eca17ea513c0d5067d286e05b8a5e867714b429389be857b0bd415e428386420a0a0c2c5590dea22bc0c2840b06752276450889c81331d1c04c476d86321bf458487430e82126c089910907010dc608683191d0e187c280876d1cf20e046bf813d06e2059471140c181420302501c3111df6365470848378bbe179c41b85b501a6232445482a3054e1d72297c0e723ad12ce259852e9403085c45149fd93561be24f8c41906260ec41aa497d8a061afa359c42f12f90de61ce831106f105ce359817292270f8412981b9031a006a416c9131d7d1c2e416870b105d032618c8b8501920fca413c2e1037e166400c4737912e3774594424f912e093c58386ad0b521f9439284971061093e44b8737049e2ea44108dac849f16a444b90691652209c1274737912e22244408f43175102361468287011a006429b8fef0e6d27662318e2a93930be47b249b38fa62282330c3111c4a1a9c48288971f061c7c3308489012a26b60b78bad0ba108b61108351045919861888e2505f2127c1a98b47044219840b7891c819b077c317873908564cd2027caa9009e2abc066878b14f5267662c90d492ff1d64198886a882f0be47c741838306105a4b6c31f16fd0a4e14983ee92b31b9c0e042b59e4a32141f84293856a0a4a4a6c3771ecd22d63fb882e8ba305bc45a44e5801e1394190816b07e63f3c1468018800b2c9434f80050642311a162c2f9093e2e7481981b119c9069618b89b481971cb45dd9271046502be1628a010196069452080af24fa00cc0218db31496286c51b8021039a28ec37a8675009e171493c800f00ee1e4c882873f169a30dc25c85d0800b1a7c002887309c902be0198a4b004228ec05781a581960b2401081d31475032e4ac80cb10ce2902065cdb3006625fc51e8a45147213d4162804914021bc493e896d12b2253452586750d121a2c02785c50f2a032c1dc8a43034a1cb43c386e916de2f346dc87f504261d6430487d501ee1bba065ca39148a292c1628a01146e253450d8a43081a37ec22a84530e5a1e1c5b788df11420864065497f92da19bc4ac82c50ad525b66d9803314961bc44ac82c512da06d4311855f1a8e286a4b6c2c5140233cc51b42c58f2a0b144acca3b004200cc525444d86222c22118c231089a0d8203ac5a70b52225c12d842b173a06c40ee8be900e9255650e8638927f0bf47ca43ff91060ffa49bc3bd1bd9244e27c85ce920b0e742d485a7168e2b7a444d1771aad213e17c93328347068c05d471192ea17dc38885f88aeb0c0c0ab455f8cfa117c20683250042239c2ba855f0b8617140278c9b0cb115d633e845f081a00846ac88e70706157c2ba81b51d7215aa2bac02108be10342af8c390cde15ac2fb80c3109e0cec5228a390aea28f22afc55f1411221e00c86eb0c32425469485f70bf2351434847118ae61aec0c78b1088bf229c33e8887009e298c537802114ca117c3118a6709ea06d43188a0504be28dc3c783190e2229c2443c67d0042299422f862314ce298c537896f14d51e3e18c800f0b8a1f8421d88871b4a27f451390b688bf298c0108a6514de19f43ca82c511ce281451b845f0cde15ac0da825f14cd117e33e88e714de28dc17e8a6b14c600845328795058a2814192851d12aa29b4057872d0f0e06d45338bcd0fea2c2c22f8fa5120a21b23afc28f07c227b4655467d90ce15222eec45508fd162663884b5018616b42fb454980422a4405d8a65081a31ec50485490abf272451d454991222ee45b544b39146244a1dace2d2371) (q (ReplayFast.packedGroup 6 0xe442f880f10c100e61e0895b0f5d00c60128005007e170c3f080310072057c09840398b86188c4dc805f00c212e43ba861b0c2e324c07290ff02163bd2018c0310b861f840128005007201940d180bd025604c61908d03186d04ae2e1803900ca068c6d28313199627e205ec0b11b4a1d1429d816c807300c42e187e10c46001414380390bea338409c80b590820c8425d9228807300142e18623006200e4213828700c600fc05a8fb310820c849148b010e7612fc35d861b0c2e2bec098870110bd02d600285c30c4600c401c8427050e018c3f083df017a02d201cc28707d60fbc420832124522c0425f80388063170c3118025000a1eb487783ef185e017c7f884c0804b001401f8cff02de0094143828d001e013c018884106260c841ee81890c46076c3e3820d00ca26e425c86170eea2f240728ad1025635ac5e48a7b001508362bb891c83b71ef4573853b137201920c4c02500620fa41908841000a33fc007828d050e05bc01f81890f7a2b9c29d854100ca00544dc862d0c6202e437381c1032a06442fd419b97ca19620c4c0251b6600c4189800519fe003c1648867074504ae871818909c22b9c0958065112617dc0ca885b103a21520c4c5f5137a15dc2b487bc82571384573806511263a6c40e885a8063001467f8025001e0a340b7803f1b4a39cc39f87bb03120fb40cd854f006217442fa85f7208215b4928856b0a1200cc4f681db02561b9c44a915c8257166c0e08014806300cc0028cff1b4a06240b7803117ea24cc6d9812a823b18b407c89df13fd00c63168623001606d40028cff004a003c027803f1b4a066c2a7828701e204740de8db319ae377c01841db8926126442f419b800a00941438d6b0016062412583ec831300940028cff1ce61cfc3dd816f1b4a003c146828702be02c40b280650032068c0cd90930ade06220cdc00519fe39cc39f816f1b4a02c4012828702be01940d1828d02ca00643dd800f0daa17ec316856d03131424373859a801f0a34143800f21da42dc00c85911f9e27ec1f48f3a804b001467f8025017a21044af8320817b36940b583f2804b001467f8025017a04e66d280b107e502f605e8025000a33fc0b7884106260c843e284bb0bea18c44fc8f250e9d02f601280051fe204e46178cff16ba1efc81290cd21a221043a280b10255009601280bd027315dc2b487c0817b00140128ff1017900960028cff02de009205ec06519d200140328cff02de21046eb8025016b219c35d4025964e17ea002cdb3007e00141f383e51b4a00940b7816b0162057c0db8cc9185e1f0421885471fae15a42fd4025800a0f946d283e70fc21d1c2e28bd500c22e9409c87e10b8600942e2800517aa0f944ec818f0312013c2d687471b4a0f9c0a68b3108b2148c2c381db1c6e194a012c00507ce1f842e283e51b4a1d1c0db803f199222c2002c005016a00943f0828f0fb202f46558f4d13b200cc4f640bd804a1f6445587c707ea21ac005405d851e014c3c04025816a001401f816f00ba02f46d2874507c60094311847119921f1425d84bf0a82407c4dc85f921d2186c42986eb0e024a7a012c033017a36941f18745004a1f1409c87c2804b002c05e8da500ba05bc05a8005009e14ec25d8025130626f43378523009e066c51289c30f9d066e0e9867c804b00fc00583c70c5a18c40da851d0cb219d43bd8c6b11b6009205ec03300ba00fc218816f186e1cfc3958321016a00140058867017a066c3118471110d066e0278b0f0cea2a043bd40bd864205bc01f80db0a9e2fd432a81bb03364a2a02ec16f016a0014027803f21c6002c05e8c3700ba1cac1fa848b090e217c5d1862d16e22c3a05ec9d91b4a1d142a083e30ff21f1202ec03f000a438c23289d902de0c8461b83f10e7e0a1c3d887bb0f6e02f45fa820d059e017408e42cf8c623ddc27189bc841b05bc0d1811d0c6236442a741a38c46380a05ec0df24a2019405e858b0b2a068c84985ef1bea1b9a0d1c5790be237d424686e6817b2cdc2d29320816b0c4c6d280bd083247ac3ec80b5126502f6002804f061e002c01f80bd107e16b40b785c315d21f641fa902508462f1c3f59123199206c40d187811c42148c2b281db036a192c33a80431331076e316872083472ff400540bd8626369401f87e11a9224cc5fa81bb017a33240d183d91c09068e42587c1214a409205ec7bb109640942b480818ace17ea002c5c50fc200142e289d903b6150c34e90b70cda4344143882707e221048ca40058b8a1f84007803f086211d46648005186219ac2a28c370a9e1cfc433800f007e15ac37640058b8a1f84002800b0cde42dc9988ccf041900fe18c870d007e17140408da512a21e3a040c03f0066002c386800f06320eb465481a308c21e541d78861173e01243168081088643d43af866f216e31ac4bb80bd16d20b3c53f475f83461c341d6803f0f2a2e7c430862d0632003c65483af0092110c87a85c5108a325c10584610066002c040857b0e5618fc2eb8fcf02c605ac1ed8a3d001249b4109875f0fc60b3c54e47e38eb21f8c43742cf957a0b3c55f47e38eb21d743c38515156a312c537475f99a229fc54187a30aa315443ae444386ee00b408792dc834730041d6803f06321c342e28845001e0d747a7809506f60db40b584c3239a068c016419b8336) (ReplayFast.packedGroup 6 0x10c79f804f0d8a0eec0058d59004218ac3188a3e816b02ec5329261176101de4f986730c9d01063d286410f4500fe0109326804b00c4020803f0d860094546403f807e04841dc80050062010403b800b24ce0ba203bc031000a02dc1dc8003145101060188ab30066002c01081b5000a02dc53583fd1536010455a896914fa13d4225886b1762371c02ec7d30faa23840be9021187501060188a9b007e048400280b70066002c0018ad7042a28a201fc0330062283c0058021066e2a32018c2c90042219c01882c900730014453401b94ce282c1c58005016e299c1fe90d6800b0b2401c8005003636cc22f4039800a017416480210082287c53283130bd600140208a05003629bc01c8a67007e02bc03b804f0b6e33e203bc05d05920084002804114ca18b450f83130b8a1a549898845097a224428f404180ba0b240108ea50082431c51140418592008400d803f007202bc1b580411b0e26ec548405d9b6600e4019800b036a0084002801b007e02bc5338a6f143e299402e8b8b14c6097c502405d800a29ac00d8a6f0072299c4e7804e806b080c8a5400f826e078a002c02500ba010401c8d87006a006c01f80af15220014187907c800b001401a800b00ba2a4c020804f007e02bc5b49261001e26a202ec077017a00e419b80330016001401a8009016a006c6618479007e02bc3c380b900b902f64338005006a02d401f80af066e01dc3c384f516ee2adc7658a1480ef0cdc01c886708f200fc03b80ae81730c4c062408f8c8a023a05ac867000a006c56280350066002c3e48039153e00fc0578ab51b4621ac765804f081a284c5c58a2c806b0b2401a8005001101de3eb8a7c806b001401a80390036467a01ac021007e02bc00d8039000a21a44358187081e01dc0208dbd151625745498a8923561e8c33f852d1cba00d4459407790d6103c434818707ea2bc401f80af08f200e403b83131f8202d431687b5153902d63c18b7a80ef006c01c8005078e41445168a2f144a252439a88390f4628842a984f5115e14cc5e840398172006c03b80b5000a499c00580090c46170c8c08db3066e351c5179051007221a43d1804f0cde148c7a0866a817301dc933800b0c46006c6d983370abd02d631189a880ef006c0128d8d00ee0b2431385491a8e288a03bc0250082013c5468005006629c400540398036344c578845e8037010c00d80390f260efc5cf803f000a14640058923036a3d5c23c83d3015e01dc3c4804f0236161202eca2514ce275450540398072074c00d4039800a01dc019800b000a013c0048a7a8037006c012c0210591006e1648d8d14ca001454980431635003e16480210c4e006a002c00f059200840028d8d004a1524018c8911a36288a012c03f015e0b2401080051b1a29942288793004a288c1ea8ff6804b003c1648021000a00fc0578041009e184c1dc90230c1a006e31984f31511003e0028033001600846c6800e802b2314080400f8066002c010800514ca2a344ae8041009e49843cb803f015e0f1c5c78da310da30e41fa840f0822288c189800f1b0e1754544864d0c9634840a6855514120fb434888af077611d4469891106aa067c06c8157095203ec29885830c15003e019800b00420014020926114ca2e3c5468ccb0c6d0016002800f0b5a1714027816f07c2094c0c6814d002a00944bd8f4500363882012c015000a003c0b782530b8a0f840a683f5009e16b4018800b17fa38840da801b8a46194a00ac005001e05bc12985c507c2063400d81ad00ba244c31680330e421c8c44a8015204a15c42b28e20802b094c1f0818d0e21003e01287e1002a003c0b2843a801f00540028da50e8a0fa405a87c30976003c7f88f22801f00546d283e90e8a02d43e184bb0a461f840078313029a00e43b2804f006219bc71b864e807300546d283e90e8a02d43e184bb062618b42fc803913f102d66178025002a056c21d40158fc20094002803f0262369418980150f5a1eac1f782bb044e2cac3fd8809101a201c12483c510b900560028025026236943f08015023a02d42fc85fb017a18b431880b8817b04e459240b589c202d403240b9801e013c0058031036a00fc3a280b91b4a0094002866f0bda1aec29d8b4309d602f40e18dc70dea2a6a095c5f70bf2138435d411d8fc200140128131001e013c00a8da506260bec2548031007e030c4fc86310072057c00581b5025605b414387b900ca15342708b430bea19bc275811d015e16dc005884710d221b441e82a72386182c326873315ca03ec0bd89be82db1d141f787c3167612ec2fa400f801e2c02095c0050c6204ac0afcb25186a04e643a8d6b050e0fba095c031007e36941898025015e0f0c533811d98ae203c72640398c6226a200ac005004a04c43a287e1006200fc00a8197033203940c883ef09ca02e414687b9007217c44d480bc8073001401281311b4a00c45a189b90b2e18b44ac8018802b00140128131002a12ec3dc8ff10bf50056018803f000a00940988745007218c405c862d0fc21f0c007804f1b4a0f7492483130dce38dc00a887f033a002c0e1843b03a2066a08dc11d12b500562f68195168607042cb801480731f84002802502621d143e1800f00be00c42fb866f1ad6424c0ca8039017b1b9c0e0843a80733694189804f0062009401f80f10236))) (q (ReplayFast.packedGroup 6 0x7ca2f6c325072a0fcc0018a188bab0ef42538197028913163a182450989174e3c8824112f90b764f482dd0639174631784f3042108ce3b492710466001c4c545cd979220b20edc74503b5172e1cf8d5c80030c0400040ab907602aa1b7c68b1d550b163c882c4811b0264046409186de024225dc7410975110e36f84428b8f18fc35d45c58c7e1baa2cdc63f0d6d007631f801c8a9718fc2a545478c7e151a0b8c63f02e1165e31f86e6809f19ac02745878cc6013a2c2c667009d160e8ec804e82d705ac027457f8cae013a29fc53f009d15c634e804e8ad71a8402745658d4a013a2afc65d009d058e0b1804e82d305a4027455d8cbe013a2adc65b009d155634f804e8a7314e4027454f8d46013a2a4c6e5009d151636e804e8a871b6c027453d8db2013a29ac69b009d14ce34c804e8a5f1a5c027451f8d2a013a28ec543009d1466371804e8a2714d402745098a8a013a282c53d009d13ee66f804e89f3172c02744f38b8a013a0edc5c703b50006000899e858b0ec416244e590ca31ca26ec6751761045e2d88116809b18fc02644c18762198214ec897053912f62c58704820b03840824211911608421b9c55709b902461b9894c804f009c04842b181c20ac225dc83f0ea10b462e682d080d73acc035448d8d8a1e72015c02b133500a60148992890f018c4d24475979244ea238c4671841117e1d08a02863f0c7c282445d8b86174a22dc7412255116618c8b848887170c52d4427873a2c32211c4f9120d10861d8921c87ff1cfc40143c587560f120b9c31f02e50ae65d482b887e7379450d43e9a5d2057a1f3d22b02550f86973814a843f06c410f43d399ca0f021e2c10d09f2173c1f0418187160f7c1c983c514de0e5450283830f220f040c08ce507a6299a1e2c3c507bd0f968568a0d07750f8e334804e87c3090487a837f10820384280912b104e187a1efca21188628aa1eec66d009d0f4e1c5838307260e545028109078a29bc12080130f221ad487a837f09d6210c0db81bf1b8e2ccc02743c5872635e453143c384720dfa1d4c10d09f2173c75f8a55179208f41d483bb05b20b8442080e1097e1f121e0c79117362fbc261884102090efe5198167072629d2017c02f0c3d0eee08683ab06f90ee64208743048e1d040898380876b03a488043af87ee0f3a1d6c003027100160028efe874700144aa420f800a083a1c5c00521190dae0029178866f00145564057800a015a187c00509f50ba60028f1e802f001400b40ad800a02b2167c00508b50b260028f36856b00145ef4267800a2f4a12fc0051b4109760028ed084a700148fa424b800a44c2124c0051ae9089e0029314842b0014900420b800a3d1a0f2c0052339078e002876e83a7001442841d1800a2b4a0dac00522fd06ae002921a83470014686419b800a30b20ccc0050c6906560028ab8831300144bc417d800a29ca0bdc005159505de0028a4882db001444c4167800a2b3a0afc0051509056e002863a82b300145514157800a18e20aac0050c79052e0028a94827300145184133800a285a098c005158d04ae0028ac0808709941de8048807f001455c8acf0262001455c86c5009e1b040958acf152a1a144bc8c39176221b45188a1b081e0c4c1ff88831fbe2b0467d8961057e00fc00c8e6b02d230140214131800a2a543428eab12f21e5c61c886910da33cc379840f0ab626bc8fa88368257001455c8acf152a1a1455191791d56227c002868512f2103c57f8c5f0aba1bcc286857f113902ae3258651035602aa08ec7d31b45046e2db8ef70c9903de0b7807d03ca1742075cc431471031615a8156817b0ed43bb40bb81fe13dc45288d0817318940728e30816f00148728a4923e629ca05ac0051492319c52f40af86060cea047c321026502363df808d0f79010e66f81bf037619b44128bf4807f337c4db8baf16321d140b54039851a11ac7054033800a25e452f8acb02aa054419d4031884209fc4254025a28215cc2978991228a409484f40218632082c9678380800b36cc002401b80e20562005c93d00ed0016019800b0042001405b801b004a000c5114025804a006c0bb802507a60014019800b01d600e2012c0050066002c00d8025007e0cdc01880390c46157c7d140398036009400280b700061dea018c03100360014005925f016e00944738623036a00e450f8949145a27fc5108a250896421c27a896f107616ec70f80f71eaa3c6c1e88e7b13cd00fe019800b004200c400280b5016d006e0188005016e010c019800b0036008405a401b80360eec018814b188a18c40738b8b04ba2b7405e808f06b605bc18b8aef0255006e00d8005016e00cc6a3851300162a8401f401b8036010c00280b7015e00cc3ca800b001227d40628a66815f00c40b382c88037010c00d80bb009e02e401280310066002c930802108ba299200dc03307721b0c00580b900620474533801b023602ba08ec005016e002c0218031036a02e43ca8025018a112c08d80af160a0c143b38e7b1eaa3c6c4a288a113ae13d43e886090fe61fd407e88de8237001405b800b07fa02e402483b90f2a3c5c012920b176227d45b8866f0f8e013c88a807d18121ae48bd84e2818b01240128a6f140a298c536825f09ea1e1c057901104cd02e601980b8817b039c58e8add15b605bc95b40b9804a) (q (ReplayFast.packedGroup 6 0x1cbc3e68b390f961f1c2d982cd004e23dc45786871fb23bba166c277111a0c7444682cd0a9e21da18ecd39079d05fe09c818902f6065459c817d1c86112c1fb817f0b6a16cc4f583cf02be09d413b8b13114624ba0e4c19503120c445ab85b50b66019c0be8611089604cc67981c90cde22bc43f91bf113501ee0bd82ff027201ec03380bf85fe04e418583c7061e0c3441d82fb02f61cbc0ca8189069a0d1c360836b09f2211425480bf063a187c4f7903a8953065409984a90c4f1a1c5c644a9831212a21a3c17d000a04c40ca8189068e13e4422861102660724254c8af0056226c2f184a9018629743a44611874202fc52b860f8f0e057a1a3c1950312056457f8ff509ee26fa05fc0f1021a02fa03dc2ff02720f1c18782fb0bae1cbc0ca8189068e0d34306807b074217bc42284f909f6056412292f5198901ee0be844b05fe04e418583c7061e0c3441d82fb031204cc7fa8cf3039a22dc015866f0df223d443f859d07ea31fc240838305ca2d2403d8783221627bc38c882e8c1b1b041b584f9108a0c542cfc7410bde044c174434d90761b14338860c868f0bfc09c8067911a019a05fcedf02b1002e124814b170609240a5817b0f9a1f2c3e3800b09e6155443f83c9037a0d1c2fd8f510b0e013c0dc80be868f05f450d844b026200141fa84f3032a15d425b85f5069a16142cf86250c2204cc0af8c7f1db61e1c1c180b702720d1c52b459f821205621a6c19714360fd40a691c9103e36041e881b5036e05dc17d834d06f506f60be8a1b0896155443f83f509e6065421881970aea12dc2fa81bd0b0a05348e4881f036e06d4073859e837b286c1fa817d032a16440de8ce50dda18943078133173602dc63f41bd832e030c50d83f5032a06f40df859f01ce04ec09e8ce705661e44613459f87ea05f40998c7d18fe04e41c180b7068e0dea2bac587246e013a25bcea3189e4a842c2443182fa155443f83f509e617ec7a8804f031a207c2aa84f3009e053450d844b086205dc88581b48863155427983cba63a013a1e4c55510fe0fd4279817b01664334019813300e205640af81f7077617ec2fb8f5109c2161c027908502d205ac3c8823b0d7d0eee06183750dfa0aca1bac7430e82036a159c13902ee0e2c1ba41f78262001481440718aaa13cc0be872f032a06243128ad10bea057c7a884e10b0e036c28c854900320afc0388131180e1e1c6828b6f04160e2c1e0847e80e31d0c911403382fa00cc222845508a6082c18c81390722155427990ab00e2056408486fd0e861d040b5836d1c0e1612084c131015f001404bd02902bd01c6279818902be01bc09880050f0e27445fc81f709e101be37e876d0e860ee43a0851902d60aca019c1391bf60652005c17d049205ec3e687cb032a1f1c362800b006601c405783bb19e60afc00c86c502fa114c0a580af143605ec397813300de0cfc05984250626025c6b582ab00d501be09982bf0032286c0be814b02f6062418c82270292042409c806f070639e41bf8159047216dc68582b287770654362817d08a6286c0a5872f03120214062813307920c640a4813900de0e0c1e9813100ef057c814878702b2274411483ba80df1cbc00089c7115222cc46c891f00ee01ba0a4c319084a05221e4c133029610c419f80b3084a0c4c04b8965205d0cfe0bb817d031204e41c58ceb0002271c19cc91f116503160be8cf3032902be3628a1b02f606243378677016622a4459813911b219dc397806f0c863e8403bc0af107901be03787a704e6247c03b8575107901c601982490016286c0ca817d02f61f343e5872f03121f1c1e4852b0f4e01c4337867710fe02cc45488b707ea04e446488ed04f2001c18081ef06720cfc1c880d480e305ec362852b00e20624325864f079616fc0e580c487971b1437b859f02bd0f260ca86c502fa09240bd87cd0f9606243e381eb134d0f060e581c70ddd07ae0be81890cde19dc43f88b711420fd447a88df08aa071c173848080f701ec1c18d82806709240058a1b032a1b140be817b0f9a1f2c0c487c70fd61fbc00287f10f3200cc327866f0cee21fc05988a107ea05442ee88de806705ec3cc87f1000a1fbc3f582490016286c0ca86c502fa1f343e58189029a00cc2228455041624e445f88af0cee192c18c81890b5a16dc48f86fd02b207ac1dc836c80670654362817d03121f1c01980b30cde269a019c17d031204e40a889c7006622dc0e688f505ce120a0a8c13907060f040e840338d8a00044e388a11166237c48f85dd187a192a005c17d089606540bd87cd0f96062400586c50fde1fc43cd879902a219dc45088df02a6194c41d83d6801705f422581950d8a05ec3e687cb0e5e062401987a7001609dc33b807707960f2425b815e806705f422581950d8a05ec3e6872f03121e843138f2f0066191c1eb830d06160cea019c1950d8a05f42258627078e1934019883c8c4f20ec32483d680171e9c32582770b7a002a0a8c7ef0fe21e64327815302a21bba311c48104ea0b9a276cf2f02a2408225bc7cb0f9a22cc450872f079e0f443d0827504ee054c49e891f11be133c27684b68067286c18580328c1b1834296864a8c1b20f47bf830b1279031e063802a8a4b0e7c188887f24da0d5421b8221044a173c6b585248c1719bc43a93288bdf1d0c62e41f38396) (ReplayFast.packedGroup 6 0xfee2d385430e490946128800902ce406400343d799d604e2128c25104910e1e21585a920e10ca61c38132854f12fc79e4251943605dc1fd800708ae1f1c44b83af061e0ca40a5817b031209441eb82a71e3109463e3800707f60ca40a58897075e16c42b0825087af16c475a883d0e7a1e7c49e83d687f70fec09c8a1b0802103600181668803001c3e3888b080214cc43b44018652052c2d88a1b07f604e47218a1b02fa0fec09c83f702ee111c187817b0f3e0f3a1fdc00722de09221e0c14d0b090dc64c3883c865f059c1d68a1a8653001c180c7c71f86092213cc15918de04ca13ace5d02b109ce68292891d11001e003812a80870be40218e6c84bf47140ac422b92c60562101c5c31d0107460af8195031205642778e7f127903fe76d819481a30fd4206887f02cd02962b2817e812705ac027407989de057a03bc67504bd00764b1815e8017148c2c340078f8e09240038a1b04ea01dc41d80071436002c0bd82490f9a1f2c397819503121f1c0be801d014a0bf4180830302ee01e4196832f0652034406780270bba11f423f88a9116e22bc0158133127223444768fad01fe2cd43c18edf0f4e05642968529096207441e0813105862f4203cc195012601e2052c7c70492002c00380771076286c09c80b30cde080c58a80a48407286c09c842505f600d40c7814d0cde0654112806519b2153a0bfc54f00c900d64258691006901e612585e480d7020c01a806a803b0bec50d817b088a082c03c817f027202cc21283a1205e2f140c7835306aa00d4101845f010602c400e854e82ff05f441d819503120c04181845508a605fc45d92a3115d05fe3f792a3116e22bc476889b04f214a45904079888a175c41d82fb1436065409980790272033c1808303187e024e343802b0bc501e62128bc50316472a03bc00b045616bc0ac87c702f609240038a1b012604c47b4807902ee01dc446841f03fe250c4ca84610aca153c62c8f8080ef01e40bb817d000e286c18c8093000a04c403b800b045616bc0ac80930492001c50d817b0f9a1f2c0c487c7026605fc09c84250a4901e6005822b01260014098800702f609243e687cb0f8e01e413981950d9a16cc2da80050262286c0bd8189045e23dc45188af11d21a1c7d88b210afa09d40be81cb0ded09d64468da680f316cc2da872f1ed21f340c48273045e228c03c42738c1e2742115ce4702f5024e005817b1c02002c0bd872f042a09240038a1b0016175c3e380310126111427c806f0802082a018c4f901660c4c18a88450aca153c3a0806502d6121c01880d91e220ddc1744093801609240038a1b02f604e43e687cb03121f1c0498133095205fe06783911d4e33c468c88af0eaa23dc2f140938e5e06540c480930cde1a1c45781ff078a05fa0ffc88d25f1074627c837106ee11ac3ff83b920b505fe0e8883d0bb6346447b40938bae094c09085ff032a0624762894f0bce034445488b711a223d41e2817700ce0b9c03d817d03a23144629810080f7223420f831d201222043fe84de80cf1cbc1398217045607fa02cc5d7032a04cc17480f100b1001e005817b04921f343e587c700f6001c0338139032a1b1436686cf02f61cbc200817d08960fdc41e8eb50b6a09d41e74067832a1b3436786c500f605ec397818900ce05f42258093000a20f475a85b502fe09d613a8277002d05fe1e78c5507f62b8a049c17d06d6065436284f90d9a1b3c36085d7003605dc0bf83170a02187c07882bf19ca042c05b8092857f14043c889c082ff05dc27c831502fa175c0c488450e82053c174861f01b22fd40a6858322220afc46f89a31b01053e27c88450e820c549418f110b0a15942a78efb1202019200dc3110c19001e3e3817b0f961f34124800b00f60f1c397817f000e006c09c8215029e116e889910b0f2209044f781150e320d9422d811286ef152428c8018869b09142e7824706ee3594174414f911a10bc162401b800e1cbc00d82150fd61f1c278831d0469006e1a687cd0f961cbc0c484f11c02391c2da85b3029e085c77783d700a222a448a88d900363152278c1950f8e13c41a3c5b10ce20d1a278c44b095305f4200c88d075f21e443b854f160d0d3613b87cd0f961cbc0a74347997e057a11ac19502fa072676683c50265053e0ca8189107a23dc45786871dde1d544a740078ec21f343e5872f03121f1c0bb8457039204e4003834704ea20f42da85af11fa23dc46688e3115e10046c089dd029e08d40808368868f001c09c817708ae1cbc0c48eb50df6226c1e78401115d067e0bb8457075e05f2003c13902ee115c3978189000e09dc10b8c670b62067c18e934902f90c764468884833f33940cf8eef13ce0f5a0e4c1770f9a1f2c39787c7039209dc633800708ae06540c485b100ce05f41e783d707ea21fc33789eb0de907263e38195031220f447b8067115e3fd40be417f8f8e05ec3e587cd0492002c03d872f032a0624098800502fe05dc22b883d063a0c94033817d068e072447e88f711e222bc1fd81cb0c460f3a0e4c27703910d1e3a98d9d12cd0c760bb872f0df6115c41e87cd0f96062409c831d11ee22bc2008eef1b020f3c3a9814f04ea2fe4278815e863b1cbc13b82cd842e072611781fe82ff09240bd872f0f9a002c3e387cb00f6001409881c9027205fc41e8189032a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe41fc882e86731cb43c387d3107a367419c440d88ca1af203bc069032a059c21d87f9000607540858a1b13b212741fa840d038201dc0b4440d832a059c03b854887f301a40b382f902723be4206806100c6169425882f913b20fe421d88131f390fe63e08ddb1a0e0fe4131440d9df23b8440987c11a0e24ec131433385f21e4406b813f969a395473188b480830fa4022832907160e0c0ff804101ae0654206807b02ce04fc2478ce50ffe368c085846506ee0cca247c38307160ca40228041081a04fc06b807b07d2059c3c881ff05f220bc10289d9254d11063a18d4a840b140c102413f81ae1e4417c81d519ca22144178cd50932123c190813f0b160d942e2816b07d904fe3c88ce5105e090c65781c31cc604fc03189cc881b0e2c194804500820fa450d840d110a14b4220440d8272223420644418b260fa41c1838b0652011402080d70f22083c17c813905fa221441a8ee1130a339477c856d0ade06fc0db820307c60f84700812a81af1e4417c81df082e225c50e9073053a339438c86e10b3101061f481390882286c00183e9008a0ca41c581670082077c06b8153883e2872020c38b07d2059c4468a1b05f2011419483830082129c24f81d5097501061f481950716059c446820f026200140ff8593031201141fa83af08ae1cd436284ed1b02054c02044bb911a12248e784771102137c892444187d20e2c17c8383088226240b3444187d204c41c581ff041e057c09c812b0e6a18ca219c8410e8a05ac1f844038a3a27621e0cdcf11410cce0b481c08663268439f80990f7a1474284850513b20064047d0d1011d0bce3328a1a840b162c657411f8e7e2004273408381061ef206bc88f266622041798d56815b1ef467480838a0a0192033c3c11b0101161f48045032a0e2c194841b02ce1f1c08f838b0652106c022819502ce04e43e38067185e076443583f50806286c6d1856b01ad019e164806707160ca420d816702720f9c3e3805f90d60cc43ae404580ce0e2c194841b02ce0e0c17c83e7112e077c50e8f8f0866014c02283e100be02b4041844113b2177c33d83fa81070ca41c1838b02720be420d8f8f02ce1074258405f85f23e3c0298897143a077c0af87c71f061b4c39490d1037e169c40d847717d2098c8588205010604c439687870ead01160ef88970c5e1ce40228065037e017a033c38306520e2c17c84cb04a6019c44b81df1f1e18bc219873900a63994032406787160ca409c8253032a057c1f384cb0836059c3e3862d1032019c3128333185e0b244bf86250b86132c3c3851502622d7c25d8e9306ee070a199c0e50bfa368c2b541c3820e073c30c406786d605641c583290b2604e417e819502be0f9c26784d50836059c0c487c700ce070c0ec8aeb0df230bc28a820f059234c441e88b30b7628043ac406787160ca41f3841b0272057c0b381950b260bf41b5850d02b2133c26a81890f8e048423c886b1b8e387c2098415066603f407d88b3115e30bc4d588a3041e2c4c03388ba8a1b1f1c287850d16be1be40e18333185e0b244bf462d87160ca420d81670f8e36241c1838b065204e417c82530996106c0b3815f07ce1f1c253849f126e070c0ea8c2f059218b431881310c671e1c4bf46318c4a1e4425d8beb1b8118b60ca815906d607dc3c88ce51ba220ca20dc2f91752223420d43298b2641d419481388c571cb4098419d990220f47d2886b19f6373c2dc80510662242c26d875c81af058c3ec819d09f6035c284804e8c472764258443385e60aec999411f99020f8202fc62f00be039438990ff028a047c0b7441b886624da199c15910d60fd419984031932286c434814b02c619bc20d461186ee161a273c51d0f7902f605e84e7131a13ec10f85868c1b087c27d85e58a3a17562a18586892314142c3441f912e2c1c219841f175212442d491cf224a378439b40838106021c6e0459985f241c431485a90c321c8c2ea8b071849164e0bb83e987d2310c1f3452d83aa3392294c163009d14864ec83ec89e313dc44d44bf8b5a16c42c344a98262334c0af424f82d61612124c24f0491124e00c8ce51e510e9e7b88132849f1f1c1278f93000d0e8e299866f0d52052c2d883018256057c65f814a849f093c0038249029614cc2d8866f04a6177a128c01f0e8214042e784c8849f001c354824883ff001c0ff8301029508ae310822a83ff07fc3e38007112e093c4408248849f001c128866f049214cc6ab824f03be04cc74f8139044a1482127c0070492355c17b85330b62094433781ff112e32342538139074e30fc099421f8a5e14d403241ff800e0e8c12881ff097e001c3e38249025610bc39b813903ae077c10f8493092e04cc12780cf02be012404a8cb32162173c2d8826109523d8a0ffc5d7097e001c0ff85a703a6001c1d1c491049107fe1d184f1029607fc50d8007027214a4354840c8a5304e40a581ff14361f1c003852916521032294cfc322c107fe00390d10d4e07fa278c42f04910e8e1288b47097e001c12485d7112e2c1c2d486ad07461c7a25fc007112e09443e38249097e225c4408d570e061bfc44482f70b322d1c25144bf960e1ab443b44b18006286a254c5930b0d07fe3e381ff04910b7e17882df1061117e0988455803a0562223cc3b02bd100644b81690a8a075c2c284f904cd) (q (ReplayFast.packedGroup 6 0x3a8c2c241cb975221fa0b7cba9016505262798575096e17d206ac2510a02152c2c88ca6812b035404a884c81f714fc2ea40d5812a05f407d814909fe072c1fa84251df621d443984ff02de07440ac815f01aa13cc4ad896301e2442c09840d5889a04c44b185050aea03520e8c3110b860c6c6d7416f94360c440ca81d102b20dac63f81331906039c1d081f50b5a05bc302820125e907d60af812b089a17ec09884cb1ea21e1c39341d1832a03cc63f8132839703ec0a4817d148e04cc19187db032a21fc0e6834082930524354819502fa03ec6b58435148e04cc0e685550cde1b1437a8194834326b40324149a2de03ec0d080e70292291c5688efb02b2057c09580fb0fca07dc5ba8430834306540be8133012a06841fa842518fe286a0d0c0fb062221fc5d480e9239503ee12684ff0f2e05f404a83230fb6082c1758adb01ce06540bb80b310fe2b441878a1b07ea05641b58d3b01f60d846c083cf08fe11f40fa81cb053207440d042eb849a0c8c0ca87db02fa025409981cd05d60d0633781470aa90bae059887f21b2286a126d16f02ee05f41648195049a19bc2aa8d6b0d8a0bac0ac8ecb0b6e3974099864d061e039c0a6848685d745140be8195049a1554362866f056333cc099424d82fa05dc0ca824d02b23b2c09990dd05622ea440c887310120564095815f03ee0bac0b782570402434a175c0e70bf63f9c25c89c0856305ec0be8177049a05641b584510256062404a80b3262221fc1878a1b0a9a0fd4631815f1b020f3c0fb84ef03ea09c449e81bc849b05f404a819502ee1144124817b0256170c0798133039a11fc1fa887f10fa47e45d483b501d233542fd815f0262132c3c38e0881e7170c8a3409581e6141c158824d0092129c1c184e70d6201841888473108a137c3f290dd012a0d02169c43b217102561888351012a0b4c03e84c70af2208c41489d28563141c03084a7175233da126c383094e03cc8b785070d6205060ad82eb135903ce28386b122de129c18883831906039c52384e7044217ec27092eb17ea03cc0a0824d0561141e253831107063bec1aa835301d231a2273c5c302de1854175c23905d5137e2aa85c3094e0c441c19145009211cc2128efb09be17ec52e8f5109c2044c2c3837d047a0dda26fc311183e15d404a853900f911ce253831107060d5443f80e91751098611481a30f0e313204ac23904c20252169c3110be213844d689b1047209861be826103760b4c23943418bee17ec2708a5d1362044c1a0817117e9129e05b80e7228a18542678d6b0bf63d44257815909be129c4ad9165009d137e07884a6899f10d44f144af81d62f3a253c383016e129c30a914501ce1234075812b02ee05640af8a1b095e3efc4f18841062e35ac43d85fb10fe206440484b90fb61ddc0fb44af87ea3bec6c086b1029a17ec270831706ae08845fa44a7884a406a075c38d01d6290a246cbcf02f9107e0ef862f0e71105612282ea81ab13cc2fb85fb0e0e159c2c340c181820352206cd5514290fe60328d6b0bee065c43f43e9829637fc0af43d787ae05da1f0d1d102b10f667448ec10e3634121c5c6931152248215dc87710f60aec2c38585163e23aa1afc51d0b0d0d6e00f8e19166201842a341a98a5e087c21582f70fbe06a425343298e56066c3df431d862e438403e427590821d1c3a28778841f481c2ba835a81fb14143e1408d809e161c0dc8d5a80bf0234579404582c6127470c816a80830f641f4804104ea0dac0ac859302be017c3f580450fee03f4098404580be1fac1ec83e904ea01dc1c582f902720114194820f03fe0c74098879119ca1e8c291835f111a059c001886b14360fd4206435f83aa0be441a8ee1130a15bc0df81b707c50c761f4805f0fd6057c1ec804104ea0dac0ac80fd0b25017e1f4815f07b2010413a836b02b2011419481210b260e2c1f0805f0262001407ec4f506be182202fc1ff05f204e423c8791063a20bc0b3859d025605640ca818906d6057c02f84d501fa1824287897e81fb03f44358413082a27f21f0c3e9008a0e2c1f0813107cf293c67143e184ea0fa41c5815f00820dac0ac80450652164c1c1876109ea0fe43c183e713b618221ecc72b07d201141c583e705921cb40cd8131075b293c3de427587d20e2c1c18329082e077c03b8a1d083e059c09c8275099d0d7e1af876a84eb225c297916107f6276203bc3e900820e2c03b827502b216dc1eb859284eb059c03482c880ef01041c5859307d204e4194812108f201dc50d8275075a065433a81590da216dc0c486cb091a368c6e788db095e1f4c75b43ad8e560fa4022832907160e0c20b8a1d07b2276477882c884eb0fa42c9813905fa010413a407787d20eb2020c38b05f20fa409c804506520e0c020806902ce0ccc03b841707c246cc2d484cfa1a212c21f0c629143a105c17c843b0ff21c643708465007618748389161190a141c408826280ef0fa41c1838b065201140208333026201a43cb815f05f204e42c9819500ee0fe43c183e70672011424e84f907d20e2c034816702720ca40018a1b01320c84758816b17ea030c06d83e104a62e5a24ec5090e8a1ef224cc7f5226d0ce60b3818908f61cb467d83390faa08643ac433985fa1cb441e8f09116e22cc19c88ed123e1fd4247c27d05990ce619c8da287f3) (ReplayFast.packedGroup 6 0x43748ab80a48327153c24841739c1e4a8a0a4d0150aca153c77d8dd8827b109443c4071800201c40a4817d029604f48b7812b027205cc80c8a1b05fe0fdc0c983a9074d064e8b78139143604c439683e0829b08644c0413d82920924000814b027a04c40af8dff025504f60a49019143605ec09e814d029200040a585b11af604aa0a6c14922de04e209ec1490746222c0a6813d00e1064641e86010eb906168788848829345bc1da413d84821e44299888b10ee04f4405882100221dfc07fc74115a901c607f807102ee45bc09c82fd0002052c095817302621cb459c814880e303fc164800102964064187818502b22ce40384185861e3ab20b9c7db0fee1cfc3df888b0bd20b5435741658a66053627c853d057501c6445916f0a6613e429e80710b0a0594153814d0c2d05966b38b16829b187c3148d288293222c29985e8827b222c299887b10ee2ea40c983fb0e4a151421e412382d215142c240ffa2de0942075c0eb1099036e0be8391075204ca068c4f90a7a185a065c483054211fa064c97b00ee018c988409d907a180459f409b8b92006204ac5450031020e2d8867880ef25ec04140718a7a14cc019c4f90b0d008627d824e802b2ea43548b870bea06447f387290972202c4e04001812a084400085c30b5a0ed40af8159032a421c098879108b900060108033012a0844038843102fa057c09c812b00020e0c03b839102660f143128ae1021a3a1c09884eb0b2a17143c3872d037e2cb41bf400182be175c04a85ff0422065400a8a1b02fa0d740ca86c5089604e417f85d71db604cc3128ae1078a13ac09881431cfe11243c3872d16de000406540158d8a05f450d844b02720fdc0bb82b31db649bc276809d0182112400a4071804200cc04a821100e210c4099817d027203fc50d40718aaa2b441018f510ae9015e37e874300e1008602b8033004210c409580c901361bf4534874504e5026e019809500ae0084218812b019218940908211032a04e40af817d0fb601040bb820b05fa318c114809b0a9a43341fc887f050e0ca418d828305a203443c3813081a3340410982bc813701040be813902ee271c17e81430312175c19f88af0e56066c1a18ce90132076c04d40c98422065436280950272057c0be87db02660e4406d81cd06321bf453480c90e5604c43c38b6f1cfe1bd437c866f0b3a03446fd8485088a114c172838106f607ac1148255043240f206fcab30f1629f2010c0570066025410885d70862057c095824902f60b240ca80df0242189409186fd1d122b8408685950986171401082270935048e09c817d008205dc10582fd02860cfc26a85270b4219cc2b140df80ae084421881950d8a0b240bd82490256025409c815f02fa04cc1c881cd01b61bf473f86f50df22c4c337813b025e030c2fd84cb207e1d7406882191bf6114c0f540db82fa07341c886c5031205dc10582fd24de03d40918409162606142418dab117501c637e876d0e8211ac23681132222187a02bc211006602542aa80570a920ddc06f86c110ca10c40c4817d02be04e4095824902f60b240ca807101b604ca038c09502721554568820301ca132c0e5875d07ea433410c854d00e1036e2eb8391039a1be409d812f01863d2c2fd80db099608643ae413b8a36145c70440df8aaa0a3416987db0a0a433a06dc6f50ab20e2a02bc2990b0a161c3128f251ea2015a019c0db0066025406f87db086205f409c81590256286c17f83f70896397469e832881bf036c0198095076a10d206dc0df0aaa00cc10880950bd21f6c43f8d67032e10e467382ad056e0c6c2fd85f50aea056c284813b027a036c3a388bd101e09aa06fc5550066084404a814902b610c40be815f027205640958a1b07ee112c0fb81bd175206d4072814d049900ce01980df1ad60a1c431855504220254218815f027205640958195065216dc675817706322c24843813081bf00cc0b986b10aaa19bc1088095086205f40af813902b204ac164819506d616dc0fb8ceb02ee0c6437e87412082037c2fc815b25d6342c5fa40df86a20ac2019c211012a00cc3ed887f07ea433421480b1076a057c0ac819502ca030c2fd8f511742037a0b2c1590422065404a815f05660c6458480df92de04c2058c505009e01160228169087500ce04a8211086205f40af813902b204ac164819503ee00cc2cb85b719d605dc18c86fd0e821d0c05885f70bf6056c7a89041207e4bac2b6887f17ea0f6c0b28ce506e902c637e87430e820c641a88f1101be02c40998ba901a237ec2228381048e0db2019c43102b208440af812b03ee0b2404a8139049205f40e88ba903960344866854d00660f240998219077617ec265875c86eb0c6437e874309364bac1c082470ee62432191c79104761dfa0e8c16303a217ec2fa80e502b508461088095064640641ba84510ba10dd604a901906460dd42798451886210d609c815914360b2472f4375812a406419186a9086205f409c815914360b2417f83f706ea39742fd8f5120321aa404a804f1ef63f0c0c687e7087110c604a83b5830221321bac13901862354099435186ea1bf20cbc197031a0d062fd8f51009d0c6e7a890410f850bae29e829989e63d4c2c342118b861884108425180822132126c1d10bf508066378158829313cc0a485f683eb318442b41d1809e))) (q (ReplayFast.packedGroup 6 0x1f6c02290cd0fb213ec02b805917960a3421991b480b343341f7828700da21fa02bc7db008a433403783dd050e1424692403783a205dc09580070fb6015c02c813114361cb401b8383016e02fc2a7850510fe0fd463385ad0795031e360836b09f2064a05fc1490fb63bec988856500ca0bd42678225237a0d4c15e80d91082341c2848def04c500de0e8800700b2286c095805702621cb41878177041600040a58071032a05f40c48797017e319c2d985b51bee34ec1188ff5045e228c46b88e9006e3c1c1e6827a817f07440038059143604ac02b81310e5a0c3c0bb8001029601c40ca81890d9a1b3c41e892b1bed029e282854f0fb6029c1f1843b036e3f72056c7db0fee1cfc22687bd0aba156c053d31100c2064c41f80c880ef1f6c02280770107153c28280b11c4213ea03bc5c9063243343ec83ed07e213ec23682870032019428e85650a5101be0c9858500db159403240598fb6011421280b3109615942a7930480af001c3ed80710fee1cfc08f890f093a1efc28283171df64c442b2857f0abe01dc056828505560a0423783590032036492881e90381011e2d881788063299456c8a3a800f01b4003800100e2006e0ca801782960d1c095400780da006c002813102560b240bd80710002001c0a5819502fa00c42d6883b0b6616d412f805700b204e400b813300de1b047fa860f12e1005e0c481cd0722033c04180170df204bc09d8046802f1b34367801681070e440e6845308fe102c023878712e1005e06783911a32005a02cc06d00e20004003817b059204ac00d8131000a00c402b814b1076097c2d6805905ba0ddc037405980da05ec0388001000e0b2400d80050262052c018883b04be1e8c2918839032e0c9409580570266016406285d90eba07bc14d896680b31b0425f887510e2149202bc001029616d42d7883b00e206540be8189041605dc41c80570242016409c804118a23fdc118822f11fa23344788101038e032a02cc5b503120c940418a1b04e209dc4b388fd167a1d7448c878709b217640f9802a80af05dc41d817d031204cc05b81cd06c208c4065822f11fa23c2018c06d00360014098812b059205ec0388001000e052c0ca817d006213e402b813901d60164099806f0a322d5c17d83e480df043430f84eb2026057a02cc1890322135c0234057800201c4036814b000e05ec164812b003604c4002803109f2065c02b883d0f46148c02c813307420b74305861080b301b40bd80710002001c164801b000a052c095813100621e8c291883d107207ec13681951c76015c27c862700b2161c28c806f143609c405f406f884a116202cc66f0aca153c2ef85e100ca0a5c0634057800220f417d830f10721094041826d07e2058c0c5816f120205fa018c195031205641b5825f198a3ba40538e3b1ce220e43d184f703f612ca00dc06d059201c40008007029605f400d85ad0b5e05640188059029e286c02b8519044e01ba0a7c139032a112c0e440598272052c41d812b032a05f40c4820b008201640b9814302be092c74b875d115e085c47b405982ee052c2d781590b5a04ac0ca817d0d821b3436780590242092c0a782170eb9053e2da85af0b66062447e8017119a040449f405980b2052a018c06d0002052c00d85af02b216b43b0812b059205ec0388007006206f418a8a1b029e07ac1258e090eba1e0c10983b703b61d042808cd51d2633941bb810b0c3d07ae0ca817d031204cc05b81cd018a31fc37c85590bb617644d1812f1c12249409d878c829f1b042d68001029616bc0ac83150256053c1258e090eba1e0c10983b703b6140466a892d0c3d076e18b80d906ad053e03886c10b5a00040a585af02b20ba40a78d29062e0f7415f85231fe506f627c81bd04060c4418a88450a3215243a08be903b5006e03682c900e20004003801b027204ac0a581cb84a6064200dc06d00e2000400382c90036072c27c8031062a20f417d830f108a080c1e28741069a076e0898b8083971d840958001029601c40e5813902fa06547fa8189107a3e840c8830309a2135c481800d0eb2249c3c641cb82b200040a58071032a20f476f80f1221600040a58177061e3b4c0418132803701b4038836b09f21b04164817d003604e41eb80571436112c11a40eb99d605da00dc06d00e20b24000836b003600c405a40a185ba0dda041c313084a0edc8eb90a906a6038c2a78c6880db12340e880eb00e200040368ab3151e2afc33888490b62177c32586f3095614ac28a837280db01b46218a8280db000407581d11bce2efc2d8872f00da19c44268c430726045c41e85e10106192c37980a10a56168c06988cb123505e62f081791efd01b63978071000207446f38bbf0b6201b4507883d05f6072c520824103b60eac1be8bed153507460c2848d03d607445df884d109228441c181810f0617bc1888845098a13ea0f5c1eb177e310c4268849070606043c18311098a13ec42285ef140d080e27c8311037a21141dc837683d7310c56c8a3881d701c407586c500da03ac36280710da22a6c53581cb1482076e5df83c5141d03ae0c280eb0919074656c8a4281d7074436083b5000201c427c81bd01d507460da86c9153a01c462182e28397037c85041bd862a0c442cf8844806313e418a8031084a2ea40b1870e836b01c406f8848832f) (q (ReplayFast.packedGroup 6 0x2264ce912880f721340c080410706061400ec01d009209041e9846912a501c63fb833080b3225c0ef8f8d0b9900be1f589471856366a009c00100e204ac00981310e5a052c09c815f04a61e1c02c838300820cd42d685af0b62056429e8ebf02660e440be889700f60be40368f33087600bc3ef87dd0c1a2d1c87e402f8a7a46cc24e8113005d016600081310f0e1cb40b3818900b216d42d98089167e085c45180ad0432028434688b2815b1a3c2f340898002059c02c85b30f0e37fc013c7d50fa6022401340598f0e0162053c461143502862da802b0bcd027e20982191f5d02760868dc30b9901160b18c2f008901c6009818480b31cb404e401380e2052c02c801304a6000431481670f22041c0e7809f009719ec7754013800201c40a581590b5e04e4095816700b20284009804102ee0bf4053817d25b233ac57a8fa10e62086402540a780021e4409c816705f20ef450e829d0c45012e0258026814301c41648249029605642d78139039604aa04fc53d09f2186202cc001013e02840b38139029604cc06780590e7e1fdc00980410f22110466a85cf186e097202cc001014204cc0a5812b00b205dc09c809f02ce033c638817d008205ec16d825d0a7a13e460882f90f22225c2c385850802303c0d3836502d502962c38509004102861ef90971786310c503409f80e204e40a5813302b2094c5da408b883a022a041c00118862a1a038c25100b3000402c83b502fa059c09c806995e2004c1244059912e0be41d2806d07a5007617c8791185100564ec801903ae1282003c01d02610006041901900d2020c8b78041002a001c0008a9d195a29e2000c0590da216dc04f808300d20004801883d03fa1cbc6cc400180022234038408380d2020c00082f9111a10bc1d88b9d13923e144c481b1175212ea04fc0010d6601a4041c251000d01a60038c8f00020e9417c8001111a01a458387e51d7621da034c001111a0b5a003c00100d20b24041809f000d01c60ef8153109d001e00a8159029616bc0008069111a02d40038070813f000409582f9111a0e9404f8131034639b446e810507a6007c23490b1093d027e000801502b201a40bd87ed012d020e5c1800080e305dc09c815905fa3ab40a54015802a0004446842f17ae2e7200ac001170601c400a8001030a01ee8c0812b02be052c0ff81310f0e30ca038c01500020614034406f94563244516406d83ae11a4252401580022e0c00a800105f21e4403b825080b30004446806c802b000417c879100ee010400a8059025604e412981ff059205dc038841b00f601ba038c001032a052c44681331d4201b61d787e71752029460a40158f220004446806d0d5218842e18015201216a4594406d80020be43c88077008201c40368a8f195a29da036c001013e0be43c880770082020c5218a111456406452c845700021e440368e34810701c404f800105f21e4403b8059111a020c0b2409f8002106c1de80d681172764251406d928208a403640838b62020c0458a2119d628e2045c0411959020e1b3872f15061e2c206407180020be43c8807700b204ac12982c900e101de1d283c50e2d01c60008059074607fc446804102ee405c037ca1b08ae1e4471a82290eba01b6109804280b3022c0004047825604c412483e88063030c210400d89f20ddc006401b8b862d6c422400d86be16140b48018800f43742128313027a2ea4909818f006900060008071000e003400d8059006205f40a5812b0b6204e40ca8189008e286c17f80130c5620f2023c6710d8a0f1c3638ec50b62177c2688fa11396011a02cc031025600340008031029616c403881950ce21b1419280070f2e1bcc08b85e10bbe38ec7bf864b018a134404f857d0a62034c46589148063006c00680070f2e000401881b50b621b1433886f31092081c2ab85150c9612ac2be853115ee168a018c0131b09006e00680070fb601c4000806d003600c40ca814b025605dc36286710b6201646334031909a00c42d8806f14d629b451b820710921d2c633406f8b620e345208a4319221b143388a450fee1cfc01b406d84a206540a5812b02ee04e436286710b6233ac02cc72b033600de793864a803700340388001003600dc18980070fb602cc0068071000221341c184370b3615a45d08184806f28d456c8a4c801b001c3cb8071000221940e8818902fa06540a5812b006e003409c8059002604c4396815f04963a5c3c38ff50eb605343ab405983a201c40ca817d000e00dc03b8a1b0896003409c8ecd02661b041b584f9021a187c03b8a1b002627144f083dc801b0744003803700ee286c1ae812b02fa1f6c0388001062202b4098872d00de0e0c036805900c215342a78505001a13e40c9804f108a0ddc40f8e331cb50036098814b032a06240ac82150b5e2bfc8438ee9061a0c2c27b800d1236168c22786f9039a020a037c1d10256001c01b80ad02621cb40be807714360d7403881950fb6000403780590a9e21fc1fa8c7f0bba04cc05380a1010704c40a581950312056410a85af15fe1814186830b0175016600380370fb60162037c7db00db031c02ccefb2622159402bd1a700c900de0e8812b0002052c0be80070fb61e5c1058177006e04e402082fd00ae286c1fb819f04da0ca464a8ea70286360437d931e80af001c3ed8083000e) (ReplayFast.packedGroup 6 0x329c2c78b30813f05f40b2818902ee082c17e849901de12d457a822f0432027c48f88f305ce3aa204fc6210a3e1622017c0130886276431085c30f2200740688aed013e00bc30c86a70d56138c7be85f8813f1e4417c8bc9183616a4094402f98161c8c38f81dd03ae16a400c90d100ca09fc0174093818e11840b484fd0b81022e04387f90151016e42680370026147c279813905f21e440d88a1b0246339402d8dbb1066053c2d382af13b20bb400c4039909a00dc3788139025605940c480130bae014401c884d006e024c045809f1436009e3fb889705f21e444428833004e30ba04fc1390cca0592045c08b02c9024e426813102b2024c368884d02b216dc2234093909a059401b81390026147c09e84b08073213401b86f1027204ac0b281890026175c01c8051932e05ea01cc0bb002600dc2e1884d02720144049812b0362286c0b2809f026200e40bb88690f2e05940c4867f0d0202d205dc013006e170c0498013006e21340b2812b00a21f4c3ea81390176031401c8177078e04c43cb812b02ca062423d80b589320bf439680b4818b06ac0b240bb825604c439681650fa61f543cb81890d02000c50d803902ee0bf424c80b5823e20f2028c8970c42170c28f853d020e1c8c2c284050c3100de028803702da21340b281e5025602ac05a4051806e05b4426816503ca05f40ca8139025606240288159017604c4055c19710d605ec3e380aa81831f1c055824881771cb43b180430bba237c3fa82c313a1014601b884d00a20652055c7f70e7e1e440624051909a05940be81390256004c09f805101470924578405182ca07940be81390312175c7d28cfb1b9e30e4454866f0cea232400680450b9205dc10582b31bf60302021cfa519f60f0201bc0a3109a010c0ac836b032a04e409581650312004c2eb812f037a286c01b80ab02f60b240cb8fa519f6373c02888a9115e242c46480bb0eba00740bb82fd107a24c419e892909b6143c714412f825602d6307813081472134021815906d606540958013014606f450d812b027205940098159006e02ac0bd8d31059206240cb8cfb1b9e22bc65e8217016900de0b287c7049201c439f87f70cea16dc01b40a3827205940c48131027e0f1c05180ab02f600140a440ab90d2368c337813c814705943e987d50f9209241e3872d0312373c45788c1014605dc17e849904fa20f416689868147373c3e987d5078e175c047867512de02ac436408f89e604ba021c84d002604ac0a1860f026206540da81c71436023c164817b0272059400e81771b460bf42ff81650312175c7d28cfb16d2373c33788af008620f43ae833d014612b445c408f8f061cfc3fb8b4d020e2fac66a89d906b60be41ff8e55011e44420e3c84d037b04e40d8c00302c905a618c8bc108e203b20a1c84d032a04ac0098143026206c4124817b037a2134095816500262da46d1866f197a010e2e182130f22010c11f823b06ee16142c3802102d2069a0dec84d02720bcc0b241b1909a004c0958143026206540b281b1020e368c0dac1a302c906c6426813e83470be43c880a0800300042e3419f800217b20cdc001077d00fe000803e809b0004026419780020cda0c9c0010569064600082da82ff000487e417980023f7a0b9c00122c105be0008fbc82db00040b641678002292a0b2c00102cd058e0008a1882a7000421f414f80021fa20a6c0011585050e00081950272059c0c48761028609240bd800500060526698872d19f6373c45b88ed189a3ec43d241438002065409c81670bae04fc0838da30002059c3e987d5032a19d41e387970312373c43683f501560ce40bb813b88c2250c04440ab9152236445989090e5a02ac741883d09b6294c48f40ab81560cb41958d4d206d041e2e1813b008a276428c8106827f000419740998faa26ca03dc4f30a3e161a01cc07b0c42170c0b0843b013200e2080c897020100e631085c302c200e423a413d89e6011409d8403009d04ee058804521a2251c1f6828706420194284856b009d04be058804525c5047e17e872d116622dc48f88ed091d02c62b887dd0161045e02283ed0d2227641bb81078a3a0f72082c43b007104068d980a90b520a348688b5c81d71f5443582a30eb101ee3108c2f0d56077420e807b0da5034644b80d0818f188418c8471018d0346427841f21a1033e31080d08193000454340c79792329a062c82b1df21ef2061c62105d502b6177870a8127188405640118f2200445cd84410e823dac04940bf8a121f12038c7c700e2002205dc2170e9a02d61958370815b1e4457687f7169a0ffc22091111792044430c40a18f8e04fc004408b8f221f1c00487f720e501ee44b930f1791009e2d381dd0115004e0508001004e010403d81670296004c0ca8685027204ac056813102be02d405d8133128606aa05dc0011a5a059a05ac00102ce06540c488f902b102ce00e8040804f009c050c00100f605f4009819502ce04e47f2814a804f0004009807b032a052c0af81670d0a04e409580ad02621e1c6ff8cbf0b66009c05040ad8002004c03d81950296094c0b38685027202b405983bd016a348c19940b580021e240b340b38002057c0b3814b032a1a140958cef026502b60008167032a317c0ac401d874a0072050c00102ce0654342886d0826134c0958d190141)))) (q (q (ReplayFast.packedGroup 6 0x4cd48e782e10be5016651d838f1411007e000805705f2225c2e186211e02016c02c90af239e4c5c5f4801f03ae1ce410e4057800218a40ef8a1d082e015c0df8477085616a46b18f82813b13e444b86210a3e033c6058c070be9015e0008387082d00c6000831108e203b45e4809d00de018402b866f0a5e00c467640578002018417c805100ae144c1f1818b103e047e11b84891725015e000842b00ad044e000889703521792086cd35215d041e00083111c4a15c40a0410594820e3c507408789f2021c28c851d07ba0d7c0bc818f185e43e205fc001062e142442082f91c3a02fc3de898d1ca60b643ee817f103209a2080c0010c4a389481c8573228103b600080ed084d036e27980da814f1e4417c8077014d03d6454935a81af45cc3c592d481ab00042e183150c4217d407b86a701a900ee000879108ba01fc1d89141218a189406b80e70ae6070c01d9041100a1712053c0010d061df200ec6810cfe22bc053801c81df00042e187f70e7e18842218f0102c230bc2498501051603da05cc7f707cd023600083170a1202e4216808c817b1fdc3c8873f0179038600087910fee1cfc27c8b7d19aa3a4c2209111062e0ddc08885830c3207045fa8585026e1c540f4403d80021fdc27980e1185e1f7c074856b0bf63f9c59384b91a6a00f2070c00101c21fdc39f87bd0f7e12747b58317064600f403e823f183a34d2072c0010fee1cfc03f83ac81c3000427c87f70e7e1ba415f81a481b7113400040d1800213ec1108ece8193225c0eb854504cd031e1c28000809b013406440c5860a38d41b180f5118502e60008509041d01860008897073a01840ee853515be0fec5a340b39aa6000203dc00109e6147c03d85090a0a24cc7f140a7861a226a051c13510d5024e00084f30ae214142ba82a506ad023e020829f030607e2034c001073a06a4034406f912e00042e186211e0205840378b4708ce1b7c60591e50e3a1a9c11191a480df0004482839d0b861884780837915be018c106871d05be2f2202dc001044a088484981a080b3000417c80cd076218842e1825b13922edc2d486a7041a08b40eb8c0b23663d8c85740538002039c079856b0ae21082001c57106ee000a021c001073e0c442e18da5108a3ccc49982750226172c5fa818d02a501061928000803b19fc34088af127a230416540139b461ea454640078246179400c400389f21242000c001003a000c0c0819b03ca05443fb805a80070074059800180a600040ac812b02be07dc0298001003a010402181390026059400180071435014e0378043003a0e540c08053142600741ca818100a601040098a110bae1cb43c28395128a058c1c1889705f201b4378819f132e25fc2308a150f8e10ec0804053912e0be400e8041143a213c0ef8b470b4e004c317858d0e52014c8d94043800206140ca8159008604cc09c801d072205f409881650082004c095805903ee000c047405982561cb41c8817d031205940018a1b00b205ec124819d064e065a021c121000206141b58159032a04c409c818902ca004c09585d70e5a057c3c384f519f6010c049817d03ca0dbc0758c3b177622a4457883b0b76261c0f688c9144d024e00e804106ba11e41cc408f943625bc0474043808623ea02cc72d011e19d42db886d064e20f2000c01d00820004053813900b205f406d80a280b304e40b2801d0706010402c80130126000c1f940a780de00741c180010302010402c80c6800302e40ca8139003a01041c1801302560004099839102fa0384053815f01ca0c640b48581018a0984068817a81cb059433a81aa814f17040d880a681c304e400e8133072205f42e181650082000c50d846102d204ec2e085190a7e43442b885868003170c1c1810d1d121894682859501c217140d981bf028a3b0473c837f1cb6039418c820902be2714000826100c60834847817a81c33a2468285950c4a05941c1837701c205f41f28d5f180e260c8ea8a1a81c304346e140d18e8a10ec2a08ddb083a04ea05cc06f002602e400e80c7872a426450940b9803a06040208383021a3a244a183d91a0a16545a38e7901c202e406383770032000417c81730d79031e0c08dc3008103162368b648147028c0b240bb8632058408a846d213a173a05ac6e103ae225c31087390e4622b4725409f847e233a005c8690f4619bc005409b8cde01a627c853d0bca161c4e285090c3e0454920811280b709244354051912e0fec5a384a4807309244344037808a0f74284851d06421482017c56b00c9009e2b5857100c9007602880390f06213409c801d004e05940be8177016a028a013c84d02ca04e400e806902f9007601b884d0026225c00e8177038e286c01380d1005e09e402d4051909a04bc01cc039109a05940be80370de204e409581890026175c04d809f02ee1e4402880b587aa03ba04fc84d0072059409c817d00d2026e426803902fa04e40958165031204c4396809f02b2026c0bb820b05fa12d42dc8763131d02a66748a508137213409c8165002600dc0018a1b0262027c05484550135001e0ac8007013713cc28f809a815321340b280370de204e409581890026175c028409b824601142f2809a813f2134098812b027200e401b8013013e06240b2812b0006286c37885d700a218842e18161087604145e491e50032) (q (ReplayFast.packedGroup 6 0xa3c122841503ea0714096845880431e4427c853d0066048c0d38ce508820082059c4f3016606bc0d8874102d60932054c79108ba1884576818d01ee016c11d87430882308c10d82651792424c40a88170e3d01362e18139003600040d7874102d6009a020c013026e01c409c8791022e06cc0c0804105f201fc0c7804d0376276444b81cf0525017e02f89d9037a03a405441438e7e170c0d781c2801b170c09c80b1008a05543488183001a0a1c017408b83820194143831a802b050c17c801503ba30bc04540e388c60a340d240a589e604e408880e3034204ec0e580a501d2072403284e10a76386c28540eb90d6061c3ac80eb235e00a44548ef303e220f20e7cc59028905fe279801300e204e40038173016201140aa818100ca0fb4074856b03cd009e0bf802709e60d0200dc13909e62112000c01b000100d601a8000835306a4000405f80be00020e5c2750001072618e8000838f139c00040f381e6000207bc0f70001070e4da8000804b0094000400f801e00020e0c9ad000106fe4e4800080eb01d400041bd93e200020ddc2c5000106e63098000836b241400040cd819a00020d9c389000106c65ad8000835f0c5400041ab93c600020d2c8e5000106868d38000833f17ac0004125824a00020cecaf30001066e30a80008333108c0004197990600020c8c3170001063e12c8000831b3c0400041839096000203fc07f000106067128000808313340004029808200a20bfc487000105e678b800082eb2d4c0004173a00a00020b8c859000105be0f1800082d348d40004167a51a00020b1d10b00010586215800082bb444c0004155a04a00020a9d01b000105468138000829f1ba4000414d9a6600020a4cb99000105165aa800082872e740004141873a0002074c0e90001039e0738000827f0c44000413d80820e6a09dc355000104e6189800081a70104069413788320002096c34b0001047e1a7800082330884000411787620002088c39f0001042e1db8000820b0ecc00040fd8afa227206bc7910a7a13e431481c2809f16a4390400780020c4c802804501ae087c27d804f000e14140ae40338a7a00ca048c001076e1e446fe910b0bde0242008c12319ca0042038c07101fa046206bc001008a035a07ec84900020edc00983130f0643c46fe82410bde3d9a071c00104420c7a06bc28f0fb21d1c81287dd01f901c60418001002610641d98417246a363442480d721e201c43c480c793ca02e2038c0010026106491a83b3082e212487880d700e221a202cc00109f2106418981168027213400980c7095d004e0008013018e061442683830f220be402c889701ba012403a8833106a3394067807f0aee075c0ab8f8281bb000444b82f90f22033450e8417085616a46dd8ebb19ca06fc0e9405980020614426838301b20be43c88013018e020c06e81050092056c78b826b00120164342878910d21f1c05c400980021e4422e80e50012368c07185711359038e0008e2500ca0d242b585f681bb06144268383018e004c06e819901c6020c3c480d71091038e00082f90f2202e461780e303b225ac0a283ff2411037600080c70026061404182f90f2201fc07280a1105e3394000861501ba0004004810b09c20aa40f1410b80020c5c6c4919681bb000400481d501ce10ac21086bd036e23ba050c0010c2a039c04284210b5607648e7896a810b00042b7856d03c500ee06e8000802700040c2884d07061e4417c80130076225c0248075013e09ac419883517921fdc672816f05723b8a01dc001109a031c009803b030a0e0c06c85cf05f21e4402480a122b2027c135807d02aa01640858019022214448a480848223173c088812d1269042e28186170f520dda042c1550b9e0ba428883770a0244440c881b91e7101f6000808500fa0d1461581bb035e2d52042c0010b9e1e4403e8841062e0d145f585010032187c5f981b316a901f6000807f0b9e0be43c88e2500fa1dc4422407d800201342e78cd5105e01f42b7918d0bf501363fe85a5105d00ee0b3838f02c5004e0c280c7109a0e0c02b803b00021e44426838301b2042c17c80850b9e004c42083171d26140400c8b4d17e6187c35e854907ea1394026814c8217042c0e78eb119ca2702009c84d0706036400980838106053206cce9d0001004e00082f90f220284042884d0706004c672801919aa35041ff823f01b239b41aa822509160a5417640138b9e047c280861f0026152208fc00101b22fd40098582810b00043c880850ffa140c5f582051f32090c66a8b7d195e21044178eb101b22fd428c816f02e100ee01d8052818f06144268383018e047c09ac00106221e441209113221627bc7b381bb18b617bc83d411f818e061407fc45b0001031e0c2811f00020c443c882411a7e0be43418b9b018e125407f411f830a01de3c882f900ed029e000807f014d0466257884c8103000427383110bd618840b08f0100b60d4c0a982f5215e08e411e847480db10ec617883080a300041888e250d4e1304273806f05f2225c03680510e1202046e180190a260f8c8e4811e810304640168fa924a202041f1412f800204a40308311112e0bc417b8095043e019413380c9092e00642898d6107c504a60008905112e077c7c680950e4a14bc10f842b05ee05d204ac5430129033e000842b04b6) (ReplayFast.packedGroup 6 0x924002800a803b004c01b8195001e04e4001817d003a00b60a58025807e1a1401c401d804a03ca00ac9f5006d003e0098a1b026204ac396801d029600540bb800f25760562007c003002a00740238041001d005600980370256000c00e8043008e052c007817d1436005408880d100a20154360804902ae475408885e50b0e161428492f7005a252c02b81030031015e08881b70786160a02ac037002600ec0ac81310e5a27d45d887d50fa61a3c10a88af1ce20c3418584f080a3004c01b800f00060074023817d143600544fa8bb10f8e026a023c0370026052c0be826f1435010e009801d029604c402181590b5e0b3c00985af024204ac1ae815f0f0e13d47748cd30dae004c095872d0466181a021c013006e00740a5800f000605f450d83fd03320a7c020c4f90a7a004c01b817702fa286c1fe8bb10cde019a00ec03b006e004c001817d143600543cb83fd026204ac3968041008605643688e5d13ea2ec418587d500f20072021c0130082000c0be8a1b002a003c00b8133008602dc0af8013007604c4095878702ee05f450d844b0e5a0b3c5b785bf0b7a0312021c11101010106009800302fa286c00a800f0262004c00f81590bae1bc4095815f00821b0403d4041806e00ec22583fd13ea01745d8401f8a3e030a00bc0e70336067c317816721fe06442fc873b0355003e009800302fa286c00a8131001e00fa00ac013006e09244fa400f802600ec01b8a1b02fa06540b6844b07fa04ac396800f0266073400a804302b20dac4fa8bb106de1f1c2b087d5114223c448c86f90902167417282e7106a01cc1638783179a168a00ac013006e04cc0be8a1b1f3e05da007c013006e00ec50d817d032a137422583fd0256057c67d800f02b20dac27a908713ea0dbc70f883b0faa03d41e8400f802603cc33781928007004c0958003001e005c0098131002a092400f801307d1007e009801f034d005e0018017006300dc009814b0b6219ec18040178026000c00b845e803f08ac0af4017801e01bc08b801e801f00dc01d8013000611e409581950cea00cc00783c7002e052c6408cfb0faa023a00bc137022e072c02f843b08ca06740d68144801f004c0018195002e00dc01d8013143604ac00181950cea00cc23c8131001e05dc18782cf08ae16fc2de8da319f63d5402a8099115e23ec44d822f1c6a0da409e8127028d003e0098a1b027e003c0c0854d006100ce009803716d205ea018c013006e00ec0ca86c50cea04ac39681590b6e3ba441e8dc5023630ec18584f71136245c2d18acc801f04fc0c087dd00c6045c0e382f9020211c407687f90a6e1f04695810c8007000c00780310026001c0234031802600c4124800f02620fa40954031802600c4187800f0296000c098812b0e5a085444b81170352015c27c853d0066044c2c285091a523fb2018c013001e000c0988041000a004c0958031012e0562018c0130282052c095803102bd01060a08129036a018444b81a9185e01a4064812f00d9003e001889701d2000c04e800f00260564084812a801f004c001800f019a147c27981310256053c0af80490f0e045c0388841017e02343ee80ce801f05040668050800700ec0098037025604c40ca8003001e052c34288f902b201643c4400f8026000c020817709e605a42eb8137027204c4095872d022e06cc09281810276084c2b880b1038207240bd8249000a01ac00780e3028a1b044ec87a30af614640ac87d10aa101060b4813708c20222001c013032a04c450d804102ee000c00980370076052c342812b0e5a057c12987871bfe2dbc67d8cbf113e12643ea85b5080e228445988df118e179c79680d2800700dc01d801300820c3c0bb8a1b032a11e40958131000605645a082cf0b7633ec02a8f55115e22dc44d88ff045e32c483180f90279000e00980370076175c098812b0e5a17fc0af87870006092407588688007004c098812b02be1e1c0298049022e13cc0388191029e142405f843b0ff6152400183dd02c249cc0db814480e3004c08b812b03021f740494041802601040a5812b0262057c6ff824900e205641b58cd280e304fc23880ed0ff2021a020c0130262004c01b84f3028204fc09581810ae2057c3c38041020e11c4001817502f50106009812b02be1e1c09f872d0202065c0b782131b2d00ee0098188806f0594009c013010500d63a0816a8027004c4248d51177e037a009c0411b1a004c33d8789018e0612009c117006a01c408b80d100260614024915901b2362c09b81390e7e016402280b9006e06740c18c2f09d21ecc70b8afd099200ea01ac013026e01c409c81490276062c01a4041808204b43c440df909201c4508878b140d010602080711b1e01040a180130272061403880490cea212406f80a91aa2058c078895b109a0e5c505412d80e201040c2812d1b1d050e0208071002606140bf81431b1d053609c8691029a2f2c2c24041830a039402040e38ae214e42c34015912e038c09b81170029069e09c81b303021a9c0e040e9826e13cc28f81a1036606fc0b580fb13b100060008f6080bf017c0de80e9185d068609c8691012a1612042c4f3027204dc08b81b3030206f40c78571038207242f885390af213242c384bd0109050e27980b3822202cc37e818f0ae20552096c0130272050c39f80710386))) (q (q (ReplayFast.packedGroup 5 0x654004800b000600340be802f006219d4002403189e6036c059402f802600dc0ca8009001a05b4001802d8182005e6d1804c8013004c0048a1b001604cc00b817d001e05dc0138b5902b1009e0018791001618845768049032202a200bc0030f220be4053807f112e41cc41a85a9019d002601b8013032a286c0058133001205f400780b71e29003e001811101fe04d2004c013006e000c3c88195022e0be405380d90092027c8ac817904d601f40ad80088017004c01b819b0016005c0b382491645002e01b80130216002c001816d001e054c1fa80aa801f004c01b800b032a05f40018a1b07fa27dc5b8803c8017004c01b80cd000600340ca80e504920b246d18013006e000c072824902f6066c03f80cd020a05a417c879100a60284435882f07ea1fac672818f0d7a0a44005400d814e000a002c01306d60ac40ca40038026000c0068159000a1b44254814a8007004c0068005001e000c09880130256004c0ac813902fa009c0cf8097002600dc4b981590b6e1fcc3fa802d10d221b4208802e805b00dc01d86810cfe2284009813302b216dc016402f802600dc01d813302b20264016cdb511bd009e00980370076056436885b7032a047433a8ee906de21b4843840f113a3292002c0130262000c0be800f000a009c0068159015e04aa013c013000e00fa002c013006e00ec2eb800f000605f4098812b0e5a009c378800702f6092400288690f46154c4b980a2804f00dc0098003001e00340ac8027026613cc0be812b032a0dac0e68ecb06de05dc0888171006200cc058802f005900c6009803700760564098872d0cde1a24016817b049200140fb86f912e603f43d1402d89e602c40aa80a4804f004c09580e7004e057c02281f6803b1e2401b400d802600dc01d802d001a0074007800302fa04c4095872d006201040bb803902f6092400288690f461a04321883d0c060c244b9833a807305cc01c40418c42170c0c6805b022202ec0b88d5f02a207848498bc9009d00e631085c3212606342fa8c2f00ca159c710808a805b004c020800d802600dc001817d003a04cc0ca81cd17ce004c001817d003a04cc0ca81cd001e04c4095872d005a02dc1058039001a00fa01cc013006e00ec0bd8249000a11fc4348187081e1a2445b88f50f4a120c16080ca805b004c01b800f000605f40ca81111abe0ddc0168013006e003c27c813102561cb400680388083003c098812b0e5a010200ec013003a003c09c800302fa04c4095872d033e010401b8013029619ec2d8819902ee1cb443487d50fa620f437d8307198e00a40158c6502bd010600980370a7a13e4003803982f6) (ReplayFast.packedGroup 4 0x5e00187f70f2202f40568094801b00140018091001d002e00480d70005002601b8013000a05f4000814b004a0652002c0050012002c02488970002000c3c8811705f201d40bc8833043e0324672400b80120014001810501b9002600280030012012429e88970f22045c17c807502f220d4419821f19ca075c01140098a7a225c08281df0c5241c439185a9043e058417b8f8e800b00dc00981950002052c00181a319010006009800b0266003400081770402009c00240018026000c006800102b22fb40b14001800600340028009027203bc000400d801a0014004800b003e01240098003006213cc28f812319ca001c1248019002e04641918d9f1ed616542c3401789e6005c0b5814c8033000c3c8851f09e603ec00c82ef047e027c13286bf023e12e42fd40179b1200da006c013001604cc00b801b02b21b442db800d198205da00dc0050006002400580770886170c31080b513b2006400d80f70512069200dc50124ee186a000c5c301aa000442286a72081005e0028003001204dc279851f034213cc00d81af0069001600980370012002c0998003032a00140bb801702fa05b4765802d02b1005e009800502ee06540058133002e056469080170012000c03f8084802f00dc0098009032a000c2e181b90492005a002c013006e)) (q (ReplayFast.packedGroup 3 0x1c0ac85af000605dc00b82490592007441e868d0d1e0c241838001002600dc0be814b12e600a4015875c8007001c0058009000a000c3c88241001e044412b8049021e087c0084007802600dc002800d0012000c0be80070492005450d82a90041001e001800708de0382006c0050026000c0b1815d01fe04542e982268017004c01b8009000a05f400080030242002c0ac8253001a082c00d873f0fee001c50d801f04da00643df401f806e004c0be8a1b07fa0c3c1e7401b802600dc0a5817d02560b2400e868d0d1e25cc009803b02ee052c2d788b3118e1bec06985e2802f004c01b80071436005c00cc7c713e9) (ReplayFast.packedGroup 0 0x4c0008253002600dc000814b009600dc009812b0002052c002817d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456281 : (runProg 6 (evenMask 217) (s2456281,get4 s2456281 0) p2456281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h59 h61 h63 h64 h84 h100 h114 h120 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2456281 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2844,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z821 65),Z4017,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1487,Z2183⟩,⟨⟨(R u71 Z310 71),(R Z3210 u122 122),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,(R Z4107 u100 100),Z1034,Z1034⟩,(R (R Z1611 u64 64) u160 160),Z2339⟩,⟨⟨Z496,Z3602,Z496,Z496⟩,(R u57 Z1225 57),Z1786,Z2464⟩,⟨⟨(R u6 Z647 6),Z3939,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1374 u123 123),(R u7 Z1967 7),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2901 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z873 84),(R Z4051 u100 100),(R u84 Z873 84),(R u84 Z873 84)⟩,Z1512,Z2250⟩,⟨⟨(R u1 Z376 1),Z3320,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4127,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1636,Z2362⟩,⟨⟨Z527,Z3746,Z527,Z527⟩,(R u121 Z1261 121),(R (R Z1823 u44 44) u164 164),Z2483⟩,⟨⟨(R u7 Z688 7),Z3958,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1404,Z2022,Z2710⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z933 84),Z4069,(R u84 Z933 84),(R u84 Z933 84)⟩,Z1532,Z2277⟩,⟨⟨Z417,Z3386,Z417,Z417⟩,⟨(R u7 Z1113 7),(R Z4150 u114 114),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1681 65),Z2382⟩,⟨⟨Z574,Z3901,Z574,Z574⟩,(R (R Z1295 u58 58) u154 154),Z1890,(R u121 Z2528 121)⟩,⟨⟨Z735,Z3976,Z735,Z735⟩,Z1420,Z2086,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3102 u122 122) u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z998 84),Z4088,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1561,Z2317⟩,⟨⟨Z457,Z3495,Z457,Z457⟩,(R u71 Z1156 71),Z1724,Z2415⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1925 6),Z2594⟩,⟨⟨Z786,Z3996,Z786,Z786⟩,Z1462,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2887 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z832 65),Z4021,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1492,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3303,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4113,Z1041,Z1041⟩,Z1616,Z2343⟩,⟨⟨Z506,Z3635,Z506,Z506⟩,(R u57 Z1232 57),(R Z1796 u100 100),Z2468⟩,⟨⟨(R u70 Z661 70),Z3944,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,(R u71 Z1991 71),Z2655⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2905 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z4055,Z898,Z898⟩,Z1517,Z2256⟩,⟨⟨(R u1 Z383 1),Z3327,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),(R Z4133 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,Z2367⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3810,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1272,Z1864,Z2487⟩,⟨⟨(R u7 Z700 7),Z3962,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1408,(R u120 Z2051 120),Z2727⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z950,Z4074,Z950,Z950⟩,Z1537,Z2294⟩,⟨⟨Z431,Z3417,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4156,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1687,(R u63 Z2388 63)⟩,⟨⟨Z578,Z3907,Z578,Z578⟩,Z1303,(R Z1901 u69 69),(R Z2537 u114 114)⟩,⟨⟨Z752,Z3984,Z752,Z752⟩,Z1436,(R u121 Z2100 121),Z2758⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z1002 84),Z4093,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1566,(R Z2326 u125 125)⟩,⟨⟨Z466,Z3521,Z466,Z466⟩,Z1191,(R (R Z1745 u100 100) u114 114),(R Z2431 u127 127)⟩,⟨⟨Z622,Z3923,Z622,Z622⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1940 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z791,Z4000,Z791,Z791⟩,Z1471,Z2144,(R Z2804 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2891 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z840,(R Z4025 u114 114),Z840,Z840⟩,Z1497,Z2203⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u120 Z3307 120),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4117,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1624,Z2351⟩,⟨⟨Z513,Z3661,Z513,Z513⟩,(R u121 Z1246 121),Z1805,Z2472⟩,⟨⟨(R u70 Z670 70),Z3950,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1387,(R u71 Z1999 71),(R u120 (R u84 Z2680 84) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2909 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4060,Z916,Z916⟩,Z1522,Z2265⟩,⟨⟨(R u65 Z399 65),Z3373,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z4138,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1653 1),Z2372⟩,⟨⟨Z556,Z3854,Z556,Z556⟩,Z1280,(R Z1875 u5 5),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z720 71),(R Z3966 u114 114),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u84 Z1412 84),(R u57 Z2070 57),Z2733⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z982 84),Z4079,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u63 Z1541 63),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z440,Z3427,Z440,Z440⟩,(R u71 Z1142 71),Z1701,(R u63 Z2394 63)⟩,⟨⟨Z590,Z3911,Z590,Z590⟩,Z1312,(R u6 Z1912 6),Z2548⟩,⟨⟨Z768,Z3988,Z768,Z768⟩,(R (R Z1451 u61 61) u157 157),(R u121 Z2107 121),Z2762⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3198,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z4097,Z1013,Z1013⟩,(R Z1583 u127 127),Z2330⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,(R u120 Z1198 120),Z1749,Z2435⟩,⟨⟨(R Z630 u69 69),Z3927,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1356,(R u70 Z1947 70),Z2633⟩,⟨⟨(R u1 Z800 1),Z4004,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1479 u125 125),Z2158,(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2896 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z4030,Z863,Z863⟩,Z1508,(R Z2219 u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3313 u127 127),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z4123,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1629,Z2358⟩,⟨⟨Z522,Z3690,Z522,Z522⟩,(R u121 Z1255 121),Z1815,Z2477⟩,⟨⟨(R u70 Z677 70),Z3954,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1400 u20 20),(R u71 Z2004 71),Z2703⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z926 84),(R Z4065 u100 100),(R u84 Z926 84),(R u84 Z926 84)⟩,Z1528,(R Z2273 u100 100)⟩,⟨⟨(R u65 Z408 65),Z3380,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z4144,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),Z2378⟩,⟨⟨Z567,Z3897,Z567,Z567⟩,(R (R Z1291 u58 58) u154 154),Z1883,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z727 71),Z3970,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u84 Z1416 84),(R u57 Z2078 57),Z2742⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3098,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z988 84),(R Z4083 u114 114),(R u84 Z988 84),(R u84 Z988 84)⟩,(R u63 Z1549 63),Z2306⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,(R u71 Z1150 71),Z1710,Z2409⟩,⟨⟨(R Z602 u5 5),(R Z3915 u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1320 u122 122),(R u6 Z1920 6),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z777,(R Z3992 u100 100),Z777,Z777⟩,Z1456,Z2122,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3206 u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),(R Z4103 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1587,Z2334⟩,⟨⟨Z484,Z3559,Z484,Z484⟩,(R u120 (R u84 Z1207 84) 120),Z1763,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3933,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1370 u123 123),Z1952,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z808 1),Z4010,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1483,(R Z2167 u122 122),(R u120 Z2835 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2845,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z4018,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1488,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z311 71),(R u63 Z3231 63),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,(R Z4108 u100 100),Z1035,Z1035⟩,(R (R Z1612 u64 64) u160 160),Z2340⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,(R u57 Z1226 57),Z1789,Z2465⟩,⟨⟨(R u6 Z650 6),Z3941,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u7 Z1971 7),Z2647⟩⟩,⟨⟨⟨Z35,(R u120 Z2902 120),Z35,Z35⟩,⟨Z876,Z4052,Z876,Z876⟩,Z1513,Z2252⟩,⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4129,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1637,Z2363⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,Z1263,Z1852,Z2484⟩,⟨⟨(R u7 Z691 7),Z3959,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1405,(R Z2034 u56 56),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2944 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,(R Z4070 u114 114),Z937,Z937⟩,Z1533,Z2281⟩,⟨⟨Z421,Z3412,Z421,Z421⟩,⟨(R u7 Z1116 7),(R Z4151 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1682 65),Z2383⟩,⟨⟨Z575,Z3902,Z575,Z575⟩,Z1296,Z1892,(R u121 Z2529 121)⟩,⟨⟨Z739,Z3979,Z739,Z739⟩,(R u84 Z1421 84),(R u121 Z2093 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3104 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z999 84),(R Z4090 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,Z1562,(R Z2323 u125 125)⟩,⟨⟨Z459,Z3500,Z459,Z459⟩,Z1158,(R (R Z1742 u100 100) u114 114),Z2419⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,(R (R Z1345 u59 59) u155 155),(R Z1926 u166 166),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z787,Z3997,Z787,Z787⟩,Z1465,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2888 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z834 65),Z4022,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1493,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 Z3304 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z4114,Z1043,Z1043⟩,Z1617,Z2345⟩,⟨⟨Z507,Z3641,Z507,Z507⟩,(R u57 Z1234 57),(R Z1797 u100 100),Z2469⟩,⟨⟨(R u70 Z664 70),Z3947,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1381,(R u71 Z1993 71),Z2661⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2906 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,(R Z4056 u114 114),Z909,Z909⟩,Z1518,Z2259⟩,⟨⟨(R u1 Z385 1),Z3352,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1089 70),Z4134,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),Z2368⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3816,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1274,Z1866,Z2488⟩,⟨⟨(R u7 Z701 7),Z3963,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u84 Z1409 84),(R Z2059 u100 100),Z2729⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z978 84),Z4075,(R u84 Z978 84),(R u84 Z978 84)⟩,(R u63 Z1538 63),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z433,Z3420,Z433,Z433⟩,⟨(R u7 Z1124 7),Z4159,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1693,Z2389⟩,⟨⟨Z579,Z3908,Z579,Z579⟩,Z1306,(R Z1902 u69 69),Z2544⟩,⟨⟨Z755,Z3985,Z755,Z755⟩,Z1445,(R u121 Z2102 121),Z2759⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z1003 84),Z4094,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1571,(R Z2327 u125 125)⟩,⟨⟨Z468,Z3522,Z468,Z468⟩,(R u120 Z1193 120),Z1746,(R Z2432 u127 127)⟩,⟨⟨Z625,Z3924,Z625,Z625⟩,Z1350,(R u70 Z1941 70),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z792,(R Z4001 u114 114),Z792,Z792⟩,(R Z1476 u125 125),Z2145,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2893 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z4026,Z845,Z845⟩,Z1499,Z2205⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u120 Z3308 120),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z4118,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1625,Z2354⟩,⟨⟨Z516,Z3665,Z516,Z516⟩,(R u121 Z1249 121),Z1806,Z2473⟩,⟨⟨(R u70 Z673 70),Z3951,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1388,(R u71 Z2000 71),(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2910 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z919 u20 20),Z4061,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1523,Z2268⟩,⟨⟨(R u65 Z402 65),Z3375,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1097 70),(R Z4140 u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1656 1),Z2374⟩,⟨⟨Z562,Z3866,Z562,Z562⟩,Z1281,(R Z1876 u5 5),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z721 71),Z3967,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1413,(R u57 Z2072 57),Z2736⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3095,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z984 84),Z4080,(R u84 Z984 84),(R u84 Z984 84)⟩,(R u63 Z1543 63),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z442,Z3441,Z442,Z442⟩,(R u71 Z1144 71),Z1704,(R u63 Z2398 63)⟩,⟨⟨Z596,Z3912,Z596,Z596⟩,(R Z1317 u122 122),(R u6 Z1914 6),Z2554⟩,⟨⟨Z769,Z3989,Z769,Z769⟩,(R (R Z1452 u61 61) u157 157),(R u121 Z2109 121),Z2770⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3199,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1017,Z4099,Z1017,Z1017⟩,(R Z1584 u127 127),Z2331⟩,⟨⟨Z477,Z3547,Z477,Z477⟩,(R u84 Z1200 84),Z1752,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z631 u69 69),Z3928,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1360,(R u70 Z1949 70),Z2636⟩,⟨⟨(R u1 Z802 1),Z4005,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1480 u125 125),Z2161,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2897 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z866 u20 20),Z4048,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1509,(R Z2220 u123 123)⟩,⟨⟨Z368,Z3317,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4124,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1630,Z2359⟩,⟨⟨Z524,Z3696,Z524,Z524⟩,(R u121 Z1257 121),Z1818,Z2478⟩,⟨⟨(R u70 Z679 70),(R Z3955 u100 100),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1401 u20 20),Z2005,Z2704⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z928 84),Z4066,(R u84 Z928 84),(R u84 Z928 84)⟩,Z1529,(R Z2274 u100 100)⟩,⟨⟨(R u65 Z409 65),Z3382,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z4145,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),Z2379⟩,⟨⟨Z568,Z3898,Z568,Z568⟩,(R (R Z1292 u58 58) u154 154),Z1884,(R u57 Z2505 57)⟩,⟨⟨(R u71 Z729 71),Z3973,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,(R u57 Z2080 57),Z2745⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3099 u122 122) u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z990 84),Z4084,(R u84 Z990 84),(R u84 Z990 84)⟩,(R u63 Z1550 63),Z2307⟩,⟨⟨Z451,Z3472,Z451,Z451⟩,(R u71 Z1152 71),Z1715,Z2410⟩,⟨⟨Z609,(R Z3916 u100 100),Z609,Z609⟩,(R Z1321 u122 122),(R u6 Z1921 6),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z778,Z3993,Z778,Z778⟩,Z1457,Z2124,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3207 u122 122) u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),(R Z4104 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1599,Z2335⟩,⟨⟨Z490,Z3582,Z490,Z490⟩,Z1216,Z1769,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3934,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1371 u123 123),Z1958,Z2643⟩,⟨⟨(R u1 Z809 1),Z4011,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1484,(R Z2168 u122 122),(R u120 Z2836 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2858 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z828 65),Z4019,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1490,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z312 71),(R u120 Z3301 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,(R Z4110 u100 100),Z1037,Z1037⟩,(R (R Z1613 u64 64) u160 160),Z2341⟩,⟨⟨Z503,Z3632,Z503,Z503⟩,(R u57 Z1229 57),(R Z1794 u100 100),Z2466⟩,⟨⟨(R u6 Z651 6),Z3942,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1376,(R u7 Z1978 7),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2903 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z882 84),Z4053,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1514,Z2253⟩,⟨⟨(R u1 Z379 1),Z3323,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4130,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1638,Z2365⟩,⟨⟨Z530,Z3794,Z530,Z530⟩,Z1269,Z1854,Z2485⟩,⟨⟨(R u7 Z694 7),Z3960,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u84 Z1406 84),(R u120 Z2040 120),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z939,Z4071,Z939,Z939⟩,Z1534,Z2283⟩,⟨⟨Z424,Z3413,Z424,Z424⟩,⟨(R u7 Z1118 7),Z4153,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1684 65),(R u63 Z2385 63)⟩,⟨⟨Z576,Z3903,Z576,Z576⟩,Z1300,Z1895,(R u121 Z2531 121)⟩,⟨⟨Z746,Z3980,Z746,Z746⟩,Z1424,(R u121 Z2096 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3158,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z1000 84),Z4091,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1563,Z2324⟩,⟨⟨Z460,Z3501,Z460,Z460⟩,Z1163,(R (R Z1743 u100 100) u114 114),Z2421⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1935 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z789,Z3998,Z789,Z789⟩,Z1466,(R (R Z2142 u58 58) u170 170),(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2889 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z835 65),Z4023,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1494,Z2198⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u120 Z3305 120),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4115,Z1045,Z1045⟩,Z1619,Z2346⟩,⟨⟨Z510,Z3642,Z510,Z510⟩,(R u57 Z1235 57),Z1800,Z2470⟩,⟨⟨(R u70 Z667 70),Z3948,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1382,(R u71 Z1994 71),(R (R Z2672 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2907 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z4057,Z911,Z911⟩,Z1519,Z2261⟩,⟨⟨(R u1 Z386 1),Z3353,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z4135,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1649 1),Z2369⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3817,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1275,Z1869,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z714 71),Z3964,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u84 Z1410 84),Z2064,Z2730⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z980 84),Z4077,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1539,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z434,Z3424,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1695,(R u63 Z2390 63)⟩,⟨⟨Z580,Z3909,Z580,Z580⟩,Z1307,Z1905,Z2545⟩,⟨⟨Z758,Z3986,Z758,Z758⟩,(R Z1449 u157 157),(R u121 Z2104 121),Z2760⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1004,(R Z4095 u114 114),Z1004,Z1004⟩,Z1572,(R Z2328 u125 125)⟩,⟨⟨Z469,Z3524,Z469,Z469⟩,(R u84 Z1194 84),Z1747,(R Z2433 u127 127)⟩,⟨⟨(R Z627 u69 69),(R Z3925 u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1353,(R u70 Z1944 70),Z2623⟩,⟨⟨(R u1 Z795 1),(R Z4002 u114 114),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1477 u125 125),Z2154,(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2894 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z850,Z4027,Z850,Z850⟩,Z1500,Z2214⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3309,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z4120,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1626,Z2356⟩,⟨⟨Z519,Z3670,Z519,Z519⟩,(R u121 Z1251 121),Z1811,Z2474⟩,⟨⟨(R u70 Z674 70),Z3952,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u71 Z2002 71),(R u120 (R u84 Z2691 84) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2911 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z921 u20 20),Z4063,(R Z921 u20 20),(R Z921 u20 20)⟩,Z1525,(R Z2270 u100 100)⟩,⟨⟨(R u65 Z403 65),Z3376,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z4141,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1659 1),Z2376⟩,⟨⟨Z563,Z3868,Z563,Z563⟩,Z1283,Z1880,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z723 71),Z3968,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1414,(R u57 Z2074 57),Z2738⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3096,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z986 84),Z4081,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u63 Z1544 63),Z2303⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,(R u71 Z1146 71),Z1705,(R u63 Z2399 63)⟩,⟨⟨Z599,Z3913,Z599,Z599⟩,(R Z1318 u122 122),(R u6 Z1915 6),Z2560⟩,⟨⟨Z771,Z3990,Z771,Z771⟩,(R (R Z1453 u61 61) u157 157),Z2112,Z2771⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3200,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4100,Z1019,Z1019⟩,(R Z1585 u127 127),Z2332⟩,⟨⟨Z480,Z3550,Z480,Z480⟩,(R u120 (R u84 Z1202 84) 120),Z1754,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z633,Z3929,Z633,Z633⟩,Z1362,(R u70 Z1950 70),Z2639⟩,⟨⟨(R u1 Z804 1),Z4006,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,(R Z2164 u122 122),(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2898 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z868 u20 20),Z4049,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1510,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),(R Z4125 u114 114),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1634,Z2360⟩,⟨⟨Z525,Z3697,Z525,Z525⟩,(R u121 Z1258 121),(R (R Z1820 u44 44) u164 164),Z2479⟩,⟨⟨Z682,(R Z3956 u100 100),Z682,Z682⟩,Z1402,Z2011,Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z929 84),Z4067,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1530,(R Z2275 u100 100)⟩,⟨⟨(R u65 Z411 65),Z3384,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,(R Z4147 u114 114),Z1105,Z1105⟩,(R u65 Z1676 65),Z2380⟩,⟨⟨Z569,Z3899,Z569,Z569⟩,(R (R Z1293 u58 58) u154 154),Z1886,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z730 71),Z3974,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u84 Z1418 84),(R u57 Z2081 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3100 u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z993 84),Z4085,(R u84 Z993 84),(R u84 Z993 84)⟩,(R u63 Z1552 63),Z2311⟩,⟨⟨Z453,Z3488,Z453,Z453⟩,(R u71 Z1153 71),Z1716,Z2412⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,Z1322,(R u6 Z1923 6),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z781,Z3994,Z781,Z781⟩,Z1459,Z2126,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3208 u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),(R Z4105 u100 100),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1609 u64 64) u160 160),Z2336⟩,⟨⟨Z493,Z3585,Z493,Z493⟩,(R u57 Z1220 57),Z1783,Z2462⟩,⟨⟨(R u6 Z642 6),Z3935,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1372 u123 123),(R u7 Z1962 7),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z811 1),Z4012,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1485,(R Z2169 u122 122),(R u120 Z2838 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2886 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),(R Z4020 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z313 71),Z3302,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,(R Z4111 u100 100),Z1039,Z1039⟩,Z1614,Z2342⟩,⟨⟨Z504,Z3633,Z504,Z504⟩,(R u57 Z1231 57),(R Z1795 u100 100),Z2467⟩,⟨⟨(R u6 Z653 6),Z3943,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,(R u71 Z1988 71),Z2650⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2904 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z896 u114 114),Z4054,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1516,Z2255⟩,⟨⟨(R u1 Z382 1),Z3325,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1077 6),Z4132,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1639,Z2366⟩,⟨⟨Z533,Z3800,Z533,Z533⟩,Z1270,Z1860,Z2486⟩,⟨⟨(R u7 Z697 7),Z3961,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1407,(R u120 Z2045 120),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3052,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z942,Z4072,Z942,Z942⟩,Z1535,Z2285⟩,⟨⟨Z425,Z3415,Z425,Z425⟩,⟨(R u7 Z1120 7),Z4155,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1685 65),Z2386⟩,⟨⟨Z577,Z3904,Z577,Z577⟩,Z1301,(R Z1900 u69 69),(R u121 Z2532 121)⟩,⟨⟨Z749,Z3983,Z749,Z749⟩,Z1428,(R u121 Z2098 121),Z2753⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3178,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z1001 84),Z4092,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1565,(R Z2325 u125 125)⟩,⟨⟨Z463,Z3517,Z463,Z463⟩,(R (R Z1186 u20 20) u56 56),(R Z1744 u114 114),(R Z2429 u127 127)⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1938 70),(R Z2617 u179 179)⟩,⟨⟨Z790,Z3999,Z790,Z790⟩,Z1468,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2890 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z837 65),Z4024,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1496,Z2201⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3306,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,(R Z4116 u114 114),Z1048,Z1048⟩,Z1623,Z2348⟩,⟨⟨Z512,Z3651,Z512,Z512⟩,Z1237,Z1802,Z2471⟩,⟨⟨(R u70 Z668 70),Z3949,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1385,(R u71 Z1997 71),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2908 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4058,Z913,Z913⟩,Z1520,Z2262⟩,⟨⟨(R u65 Z396 65),Z3372,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z4137,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1650 1),Z2371⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3823,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1277,(R Z1874 u5 5),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z717 71),(R Z3965 u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,(R u57 Z2067 57),Z2732⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z981 84),(R Z4078 u100 100),(R u84 Z981 84),(R u84 Z981 84)⟩,Z1540,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z437,Z3425,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4165,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1696,(R u63 Z2392 63)⟩,⟨⟨Z583,Z3910,Z583,Z583⟩,Z1309,(R u6 Z1909 6),Z2547⟩,⟨⟨Z760,Z3987,Z760,Z760⟩,(R (R Z1450 u61 61) u157 157),(R u121 Z2106 121),Z2761⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1006,Z4096,Z1006,Z1006⟩,(R Z1582 u127 127),Z2329⟩,⟨⟨Z472,Z3545,Z472,Z472⟩,(R u120 (R u84 Z1196 84) 120),Z1748,(R Z2434 u127 127)⟩,⟨⟨(R Z628 u69 69),(R Z3926 u114 114),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1354,(R u70 Z1946 70),Z2632⟩,⟨⟨(R u1 Z798 1),Z4003,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1478 u125 125),Z2156,(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2895 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z4029,Z854,Z854⟩,Z1502,(R Z2217 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u120 Z3310 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4121,Z1057,Z1057⟩,Z1627,Z2357⟩,⟨⟨Z521,Z3689,Z521,Z521⟩,(R u121 Z1252 121),Z1812,Z2476⟩,⟨⟨(R u70 Z676 70),Z3953,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1394,(R u71 Z2003 71),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z925 84),Z4064,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1526,(R Z2271 u100 100)⟩,⟨⟨(R u65 Z405 65),Z3378,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4142,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1661 u161 161),Z2377⟩,⟨⟨Z566,Z3896,Z566,Z566⟩,Z1286,Z1881,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z726 71),Z3969,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u84 Z1415 84),(R u57 Z2076 57),Z2739⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3097,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z987 84),Z4082,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u63 Z1547 63),Z2304⟩,⟨⟨Z448,Z3445,Z448,Z448⟩,(R u71 Z1148 71),Z1707,(R u63 Z2401 63)⟩,⟨⟨(R Z601 u5 5),Z3914,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1319 u122 122),(R u6 Z1918 6),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z775,(R Z3991 u100 100),Z775,Z775⟩,(R (R Z1454 u61 61) u157 157),Z2117,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3205 u122 122) u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,(R Z4102 u100 100),Z1022,Z1022⟩,(R Z1586 u127 127),Z2333⟩,⟨⟨Z481,Z3557,Z481,Z481⟩,(R u120 Z1204 120),Z1760,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3930,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,(R u70 Z1951 70),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z806 1),Z4009,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1482,(R Z2166 u122 122),(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2899 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z872 84),Z4050,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1511,(R Z2222 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3319,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4126,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,Z2361⟩,⟨⟨Z526,Z3703,Z526,Z526⟩,(R u121 Z1260 121),(R (R Z1821 u44 44) u164 164),Z2482⟩,⟨⟨Z686,Z3957,Z686,Z686⟩,(R u84 Z1403 84),Z2016,Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z931 84),Z4068,(R u84 Z931 84),(R u84 Z931 84)⟩,Z1531,Z2276⟩,⟨⟨(R u65 Z412 65),Z3385,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,(R Z4148 u114 114),Z1110,Z1110⟩,(R u65 Z1679 65),Z2381⟩,⟨⟨Z571,Z3900,Z571,Z571⟩,(R (R Z1294 u58 58) u154 154),Z1889,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z732 71),Z3975,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u84 Z1419 84),(R u57 Z2083 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3101 u122 122) u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z995 84),Z4087,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u63 Z1553 63),Z2313⟩,⟨⟨Z454,Z3491,Z454,Z454⟩,(R u71 Z1155 71),Z1718,Z2413⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,Z1330,(R u6 Z1924 6),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z784,Z3995,Z784,Z784⟩,Z1460,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3209 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,(R (R Z4106 u100 100) u114 114),Z1032,Z1032⟩,(R (R Z1610 u64 64) u160 160),Z2337⟩,⟨⟨Z495,Z3586,Z495,Z495⟩,(R u57 Z1223 57),Z1784,Z2463⟩,⟨⟨(R u6 Z644 6),Z3936,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1373 u123 123),(R u7 Z1965 7),(R Z2645 u123 123)⟩,⟨⟨(R Z814 u145 145),Z4016,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1486,Z2170,(R u120 Z2839 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456281 ok2456281)
