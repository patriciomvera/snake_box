import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 141304358756543) (lf 548871) (lf 548871)) (node (lf 6912548903) (lf 12885426183) (lf 6912548903) (lf 6912548903)) (lf 8523358271) (lf 69825498701911)) (node (node (lf 1433759) (lf 3178785) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 10201137176) (lf 4094009387) (lf 4094009387)) (lf 55531042086981) (lf 130857454854310)) (node (node (lf 88520954929301) (lf 3293515) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 138551351017536) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027432139) (lf 130307900350669)) (node (node (lf 12819095707) (lf 3391869) (lf 12819095707) (lf 12819095707)) (node (lf 1531963) (lf 139654083887216) (lf 1531963) (lf 1531963)) (lf 14295793812) (lf 1657386792661942320))) (node (node (node (lf 565253) (lf 141303956250817) (lf 565253) (lf 565253)) (node (lf 31339370061861) (lf 15704342535) (lf 31339370061861) (lf 31339370061861)) (lf 140200551866543) (lf 1144036915261587614)) (node (node (lf 5570207763) (lf 3195179) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 116559507521576) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 1080992019110461608)) (node (node (lf 102814874558611) (lf 3342687) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608667668) (lf 125358553464916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5302214727) (lf 9298240007367613317292)) (node (node (lf 106113677893785) (lf 1187845) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 5839167561) (lf 8892402629997261095088))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 12482723857) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744829) (lf 6913024067)) (node (node (lf 46732801187861) (lf 3424567) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 14631206964) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 131407546245291)) (node (node (lf 4093911069) (lf 3359083) (lf 4093911069) (lf 4093911069)) (node (lf 3825639465) (lf 1785952) (lf 3825639465) (lf 3825639465)) (lf 8781650092566125297862) (lf 69826438291535)) (node (node (lf 1400995) (lf 14228168788) (lf 1400995) (lf 1400995)) (lf 68723570810925) (lf 6510157849) (lf 8389615723))) (node (node (node (lf 1679533) (lf 3244303) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 15435874321) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 129757943210148)) (node (node (lf 1677910035) (lf 3440961) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446953) (lf 126456320278586) (lf 62126769446953) (lf 62126769446953)) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 1302559) (lf 3359091) (lf 1302559) (lf 1302559)) (node (lf 66524816023593) (lf 128658162139236) (lf 66524816023593) (lf 66524816023593)) (lf 5839151123) (lf 140203773485263)) (node (node (lf 99517413499043) (lf 16644087928) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472877) (lf 68725987057741) (lf 139104127525053)))) (node (node (node (node (lf 1597573) (lf 140754602934462) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 14227767303) (lf 96218610196643) (lf 96218610196643)) (lf 4228341791) (lf 12913153249393488019486)) (node (node (lf 1187857) (lf 3195173) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 10201333784) (lf 7315267629) (lf 7315267629)) (lf 125907840311491) (lf 130857387475110)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532085) (lf 1785928) (lf 1532085) (lf 1532085)) (lf 14027432133) (lf 139104396091621)) (node (node (lf 14966841503) (lf 3506557) (lf 14966841503) (lf 14966841503)) (lf 11585104751533025091610) (lf 6376054855) (lf 141303419363561))) (node (node (node (lf 1613957) (lf 1157564758855909568) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145800) (lf 16643981319) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1144019871287689374) (lf 6510338129)) (node (node (lf 10134659219) (lf 3326251) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 125355600674856) (lf 3288719403) (lf 3288719403)) (lf 127007486173379) (lf 1925227)) (node (node (lf 120407194820755) (lf 3490145) (lf 120407194820755) (lf 120407194820755)) (node (lf 12148056213) (lf 136353669906516) (lf 12148056213) (lf 12148056213)) (lf 7449862223) (lf 62129856929871)) (node (node (lf 1335331) (lf 10201636888) (lf 1335331) (lf 1335331)) (lf 35738222026781) (lf 8120967255) (lf 1007715))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 589841) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 59930162520101)) (node (node (lf 117108257235091) (lf 3391803) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (lf 43435877294147) (lf 130857723322538)) (node (node (lf 6241624093) (lf 3309933) (lf 6241624093) (lf 6241624093)) (node (lf 4362543129) (lf 16107913328) (lf 4362543129) (lf 4362543129)) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 55528088969251) (lf 1785989) (lf 55528088969251) (lf 55528088969251)) (lf 95509714816837451367415836) (lf 122610379350171) (lf 8255266875))) (node (node (node (lf 647185) (lf 3178773) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 16107044881) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 1892455)) (node (node (lf 5838725143) (lf 3178821) (lf 5838725143) (lf 5838725143)) (node (lf 91882494649641645356941328) (lf 138550948364346) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 1053962173398221003) (lf 68727060930637)) (node (node (lf 6375612447) (lf 3539315) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184565) (lf 139653278580836) (lf 136902151184565) (lf 136902151184565)) (lf 5704933445) (lf 9372026984762366017742)) (node (node (lf 125905692598437) (lf 17046741118) (lf 125905692598437) (lf 125905692598437)) (lf 7084401006900703232156) (lf 12839366271999003951132) (lf 139104060407996)))) (node (node (node (node (lf 1335443) (lf 141304359002353) (lf 1335443) (lf 1335443)) (node (lf 783718705347707014) (lf 1785863) (lf 783718705347707014) (lf 783718705347707014)) (lf 8523341871) (lf 140202699612367)) (node (node (lf 663569) (lf 3211559) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 131951596797976) (lf 11879686315) (lf 11879686315)) (lf 1026932878448541828) (lf 136905372803303)) (node (node (lf 828750302635278472) (lf 3227987) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1532051) (lf 15704342600) (lf 1532051) (lf 1532051)) (lf 15906480325) (lf 139104396091565)) (node (node (lf 35736342749209) (lf 3408255) (lf 35736342749209) (lf 35736342749209)) (lf 105016045559963) (lf 47834326425623) (lf 141303419347177))) (node (node (node (lf 319495) (lf 3195139) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 17046683655) (lf 128104447402149) (lf 128104447402149)) (lf 1581121) (lf 53332555735073)) (node (node (lf 1237139) (lf 3309873) (lf 1237139) (lf 1237139)) (node (lf 3154468903) (lf 136350717116456) (lf 3154468903) (lf 3154468903)) (lf 1035941177349128326) (lf 61030076801067)) (node (node (lf 981871590655615122) (lf 3424613) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1396149973103722518) (lf 14362083414) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14966989007) (lf 62129856897071)) (node (node (lf 2886000675) (lf 12080685108) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 8120885273) (lf 25233924152))) (node (node (node (lf 630829) (lf 3178765) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 14362001425) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 1603336999258325028)) (node (node (lf 117108525703317) (lf 3195197) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113813212455107) (lf 1941613)) (node (node (lf 14832345243) (lf 3285391) (lf 14832345243) (lf 14832345243)) (node (lf 8120639513) (lf 15301640288) (lf 8120639513) (lf 8120639513)) (lf 132505178595533) (lf 140203907735783)) (node (node (lf 55528894308389) (lf 15301910628) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 999920078253801626) (lf 1711436586065690716))) (node (node (node (lf 647215) (lf 3293461) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 16912449553) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 1612345298024710182)) (node (node (lf 711652314142883974) (lf 3211591) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 117660629778496) (lf 106114751783081) (lf 106114751783081)) (lf 6241755211) (lf 110016382146554406048989228)) (node (node (lf 4228112407) (lf 3424633) (lf 4228112407) (lf 4228112407)) (node (lf 106115288604825) (lf 138553901154406) (lf 106115288604825) (lf 106115288604825)) (lf 46734814781461) (lf 9372026984762097385646)) (node (node (lf 8412490009117514285188) (lf 10200743943) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298010295745849426076) (lf 139103053766861) (lf 69826438225983)))) (node (node (node (node (lf 1089541) (lf 141304358904001) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 15301640199) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 1144036915530088654)) (node (node (lf 1712273) (lf 3424553) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 98967321215016) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 132506789388457)) (node (node (lf 32437673615379) (lf 3277149) (lf 32437673615379) (lf 32437673615379)) (node (lf 1387141674337476644) (lf 17046683720) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 5436465227) (lf 9298240007368016167084)) (node (node (lf 87045020344130017658339344) (lf 3539327) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12819325099) (lf 14430027926) (lf 141303419314353))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 128104447402121) (lf 11274616849) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238511067168) (lf 7181475939)) (node (node (lf 29139004465171) (lf 3473717) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 105565196386356) (lf 7449468967) (lf 7449468967)) (lf 4899528773) (lf 109412288176133265261412394)) (node (node (lf 1946378261) (lf 3408231) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973103722518) (lf 131955757547606) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 16040714443) (lf 61030076833871)) (node (node (lf 11476967587) (lf 12885991488) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 8120868937) (lf 17181909176))) (node (node (node (lf 1679505) (lf 3293453) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 786449) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933327044768) (lf 130307766132901)) (node (node (lf 7822122132367603810436) (lf 3309887) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446959) (lf 117660227125306) (lf 62126769446959) (lf 62126769446959)) (lf 129206375243971) (lf 68726792478821)) (node (node (lf 12684861589) (lf 3441009) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 16643981408) (lf 31339638497305) (lf 31339638497305)) (lf 5839167571) (lf 140203907735727)) (node (node (lf 88255274414894044026257412) (lf 15704563818) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100906021021) (lf 122060489179290) (lf 1711436585126035516))) (node (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 92369177608216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530505150531) (lf 131407277777063)) (node (node (lf 18143619768341) (lf 3162443) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833321) (lf 126456722931776) (lf 132503030833321) (lf 132503030833321)) (lf 7315529805) (lf 139104396091627)) (node (node (lf 10805829783) (lf 3539321) (lf 10805829783) (lf 10805829783)) (node (lf 864792845361676440) (lf 138554169589866) (lf 864792845361676440) (lf 864792845361676440)) (lf 12544200348022960848916) (lf 1657386792662171728)) (node (node (lf 2751782947) (lf 12080021511) (lf 2751782947) (lf 2751782947)) (lf 35738356244511) (lf 995415378645057692) (lf 1720444884026638398))))) (node (node (node (node (node (lf 286739) (lf 140203773386943) (lf 286739) (lf 286739)) (node (lf 6912532515) (lf 12886007872) (lf 6912532515) (lf 6912532515)) (lf 69823350956079) (lf 69825498701903)) (node (node (lf 1695903) (lf 3277089) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 116558433779736) (lf 7315234859) (lf 7315234859)) (lf 97926090784102505085681668) (lf 1071984270166769830)) (node (node (lf 101715094462613) (lf 3342667) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497320592) (lf 139650862661696) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13758980293) (lf 130307900350637)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (node (lf 34638710399019) (lf 138555109113976) (lf 34638710399019) (lf 34638710399019)) (lf 120960574849172) (lf 1657386792527724592))) (node (node (node (lf 1122437) (lf 1157564759124410608) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145828) (lf 15704580202) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200551866527) (lf 6510338141)) (node (node (lf 1812127763) (lf 3244331) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 117659019165736) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 1117020816129425576)) (node (node (lf 120407060603027) (lf 3375457) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416622757) (lf 126458065109076) (lf 12416622757) (lf 12416622757)) (lf 6375989323) (lf 1957999)) (node (node (lf 725166411895472272) (lf 1089553) (lf 725166411895472272) (lf 725166411895472272)) (lf 1548349) (lf 8120885333) (lf 9445818464107209818288))) (node (node (node (lf 684626317392527492) (lf 3449251) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128105521225897) (lf 12483436602) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 3473719) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 12080382004) (lf 16040468655) (lf 16040468655)) (lf 4899512329) (lf 130307900137643)) (node (node (lf 6241394717) (lf 3391851) (lf 6241394717) (lf 6241394717)) (node (lf 3825639449) (lf 15302606948) (lf 3825639449) (lf 3825639449)) (lf 1712209) (lf 69826438291503)) (node (node (lf 1351717) (lf 14362001413) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 8120967193) (lf 8389615675))) (node (node (node (lf 918828892453732484) (lf 3260687) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 15436226662) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 127558718357668)) (node (node (lf 2080579607) (lf 3473729) (lf 2080579607) (lf 2080579607)) (node (lf 91880723694654925561987088) (lf 128655343566906) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 129207314768067) (lf 68727060930661)) (node (node (lf 2214846491) (lf 3391859) (lf 2214846491) (lf 2214846491)) (node (lf 66524279021593) (lf 131956697071716) (lf 66524279021593) (lf 66524279021593)) (lf 12470386349580669698066) (lf 140203773485231)) (node (node (lf 125905692565667) (lf 16912449541) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472861) (lf 68725987057693) (lf 140754468831452)))) (node (node (node (node (lf 1204359) (lf 1153061708313116862) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 14228185172) (lf 127004935774371) (lf 127004935774371)) (lf 8523341883) (lf 122610245099727)) (node (node (lf 139273) (lf 3227941) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 132506789404901)) (node (node (lf 720660063086346376) (lf 3342673) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482915) (lf 786504) (lf 1482915) (lf 1482915)) (lf 14832771277) (lf 132507057823949)) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11585104750433446215706) (lf 6376054807) (lf 132507192074417))) (node (node (node (lf 1105927) (lf 1157563659344281792) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218129416) (lf 16644104312) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9371810785588751483038) (lf 6510338081)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 126455112319016) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 61030211084331)) (node (node (lf 120409073901723) (lf 3514795) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 138552693194836) (lf 103915996881045) (lf 103915996881045)) (lf 100949364644900102929465414) (lf 62129856929839)) (node (node (lf 2617548835) (lf 11274616837) (lf 2617548835) (lf 2617548835)) (lf 68723839311931) (lf 6510272537) (lf 811091))) (node (node (node (lf 630801) (lf 3178761) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 1187912) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 55531981545509)) (node (node (lf 117108525670547) (lf 3440955) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 58829040083011) (lf 1071986469458493610)) (node (node (lf 10805813403) (lf 3342701) (lf 10805813403) (lf 10805813403)) (node (lf 8120705081) (lf 16644784248) (lf 8120705081) (lf 8120705081)) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 55528894275619) (lf 786437) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187757) (lf 121510733373595) (lf 2072701))) (node (node (node (lf 253959) (lf 3195157) (lf 253959) (lf 253959)) (node (lf 102816082649251) (lf 16107315312) (lf 102816082649251) (lf 102816082649251)) (lf 5570650179) (lf 61029808365607)) (node (node (lf 84023517438318590189256710) (lf 3195205) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526761) (lf 139650460008506) (lf 97318524526761) (lf 97318524526761)) (lf 1679437) (lf 68727060930605)) (node (node (lf 2080595991) (lf 3252619) (lf 2080595991) (lf 2080595991)) (node (lf 101716973658265) (lf 128658296356966) (lf 101716973658265) (lf 101716973658265)) (lf 5704933397) (lf 9372026984762366017710)) (node (node (lf 125906229469349) (lf 1187847) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697964) (lf 121510733455565) (lf 1153060608667254972)))) (node (node (node (node (lf 1597587) (lf 141304359002305) (lf 1597587) (lf 1597587)) (node (lf 1035920284480454790) (lf 1785991) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8523341855) (lf 140202699612319)) (node (node (lf 1187977) (lf 3227943) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 136349643374616) (lf 11611234469) (lf 11611234469)) (lf 1026937276495052932) (lf 132506789404841)) (node (node (lf 828750302635262088) (lf 3277139) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 102266662305938) (lf 16107044936) (lf 102266662305938) (lf 102266662305938)) (lf 15906611405) (lf 139104127590605)) (node (node (lf 53330676293663) (lf 3441023) (lf 53330676293663) (lf 53330676293663)) (lf 12685107371) (lf 122609976533143) (lf 132507057856721))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 101716705222823) (lf 17046757502) (lf 101716705222823) (lf 101716705222823)) (lf 35738356260913) (lf 6510223393)) (node (node (lf 1269907) (lf 3375413) (lf 1269907) (lf 1269907)) (node (lf 4228243499) (lf 138549740404776) (lf 4228243499) (lf 4228243499)) (lf 1035945575395639430) (lf 109412288176133265261609034)) (node (node (lf 981886983952621714) (lf 3457381) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 170428463513638) (lf 125358687682646) (lf 170428463513638) (lf 170428463513638)) (lf 16040730831) (lf 69826572574799)) (node (node (lf 6644129827) (lf 12482723845) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 6510256201) (lf 141303956185273))) (node (node (node (lf 9887797121271134814212) (lf 3195149) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 14362484822) (lf 1400875) (lf 1400875)) (lf 9445602264933595545776) (lf 13134568224772871192612)) (node (node (lf 117110136316053) (lf 3277117) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 105565599039546) (lf 1450033) (lf 1450033)) (lf 120410416455883) (lf 62129722712165)) (node (node (lf 10805813397) (lf 3309935) (lf 10805813397) (lf 10805813397)) (node (lf 35737953542185) (lf 15435874400) (lf 35737953542185) (lf 35737953542185)) (lf 114912791199888) (lf 132507192058063)) (node (node (lf 55528894341157) (lf 15435874309) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 122060556427418) (lf 1711436586065690684))) (node (node (node (lf 9961593105864873607174) (lf 3211543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 16912621692) (lf 837765199746654370) (lf 837765199746654370)) (lf 111063963566275) (lf 1612349146650951718)) (node (node (lf 963853893275631750) (lf 3227975) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030849705) (lf 14631305280) (lf 132503030849705) (lf 132503030849705)) (lf 7315497035) (lf 110016824881924623630434348)) (node (node (lf 6375596055) (lf 3449251) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184553) (lf 139653412798566) (lf 136902151184553) (lf 136902151184553)) (lf 6241820741) (lf 9372022478413690945710)) (node (node (lf 8412526037914533249156) (lf 10201653272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808193998979228) (lf 139103053766813) (lf 1720444884832075870)))) (node (node (node (node (lf 73733) (lf 141304224751857) (lf 73733) (lf 73733)) (node (lf 31338833174565) (lf 15301927012) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117051) (lf 1004422578034032798)) (node (node (lf 1204243) (lf 3457321) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 136904835899561)) (node (node (lf 1270031589472165906) (lf 3342685) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1387141674337476628) (lf 117661971955796) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 5436465223) (lf 8855504637150434525356)) (node (node (lf 87046200935750735069642768) (lf 1105925) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12819325083) (lf 122060220711062) (lf 132506789224625))) (node (node (node (lf 1630343) (lf 3293443) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 11275477032) (lf 97318121808009) (lf 97318121808009)) (lf 11806208974138999439392) (lf 6778806339)) (node (node (lf 46732801122323) (lf 3522869) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 12080185396) (lf 7449600047) (lf 7449600047)) (lf 40136939708425) (lf 109412288167125515646877738)) (node (node (lf 4093878299) (lf 3424615) (lf 4093878299) (lf 4093878299)) (node (lf 170428463366166) (lf 136353804124246) (lf 170428463366166) (lf 170428463366166)) (lf 14966972615) (lf 61030076833839)) (node (node (lf 1351843) (lf 589829) (lf 1351843) (lf 1351843)) (lf 68723839311925) (lf 5704851481) (lf 16712007864))) (node (node (node (lf 1417349) (lf 3326221) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 1187936) (lf 58827831861283) (lf 58827831861283)) (lf 9445602263833815416992) (lf 128108474179749)) (node (node (lf 7822230218758660702340) (lf 3350935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416605737) (lf 14631256122) (lf 35737416605737) (lf 35737416605737)) (lf 129207314784459) (lf 59930565189709)) (node (node (lf 14832345237) (lf 3457393) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119913) (lf 16912449632) (lf 66524279119913) (lf 66524279119913)) (lf 5704933443) (lf 140203773485287)) (node (node (lf 95119098552483) (lf 16107044869) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138605) (lf 1810525) (lf 141304224653533))) (node (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 98966247473176) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 128108608413863)) (node (node (lf 1677910037) (lf 3195211) (lf 1677910037) (lf 1677910037)) (node (lf 132504104607917) (lf 128655746220096) (lf 132504104607917) (lf 132504104607917)) (lf 6241755205) (lf 132507057873101)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (node (lf 1116998273120764072) (lf 139653681234026) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 121510330671253) (lf 1657386792662171696)) (node (node (lf 56627600613411) (lf 12080701492) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956091) (lf 1135028616763637916) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 548899) (lf 140754603065566) (lf 548899) (lf 548899)) (node (lf 6912598055) (lf 589831) (lf 6912598055) (lf 6912598055)) (lf 69823350956063) (lf 69825498701855)) (node (node (lf 1695919) (lf 3359011) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 117657945423896) (lf 3288703013) (lf 3288703013)) (lf 97926681079912863791333380) (lf 127558852591782)) (node (node (lf 88520954929289) (lf 3391821) (lf 88520954929289) (lf 88520954929289)) (node (lf 8855301943827497287824) (lf 14227767368) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14832738507) (lf 139104127639757)) (node (node (lf 12819095703) (lf 3441021) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455803985946) (lf 139654620758136) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 120960574849172) (lf 132507192107241))) (node (node (node (lf 1220741) (lf 1157564759124410560) (lf 1220741) (lf 1220741)) (node (lf 10920688686960707141640) (lf 16107044871) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 864796144299262110) (lf 53332690051153)) (node (node (lf 5570224147) (lf 3260715) (lf 5570224147) (lf 5570224147)) (node (lf 8707709976289488486564) (lf 14631108648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98530627489893313900199942) (lf 1117024664621465768)) (node (node (lf 120409073885339) (lf 3408225) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622741) (lf 128657088397396) (lf 12416622741) (lf 12416622741)) (lf 6375989319) (lf 62129856929895)) (node (node (lf 864779649745649808) (lf 1187973) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026805) (lf 5839167513) (lf 9445818464106941382832))) (node (node (node (lf 756683911430455428) (lf 3482023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104984289417) (lf 12885426193) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744825) (lf 7181459523)) (node (node (lf 86321931657363) (lf 3522871) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 12101424440460528091144) (lf 131407411765419)) (node (node (lf 4093878293) (lf 3441003) (lf 4093878293) (lf 4093878293)) (node (lf 8120639541) (lf 15436824678) (lf 8120639541) (lf 8120639541)) (lf 62127843434569) (lf 110620845065368920025317422)) (node (node (lf 24741763391523) (lf 14362386518) (lf 24741763391523) (lf 24741763391523)) (lf 95507501207548606221221916) (lf 8120770585) (lf 8523833451))) (node (node (node (lf 253969) (lf 3293455) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 15704342545) (lf 102815948431523) (lf 102815948431523)) (lf 6644342851) (lf 129757741613220)) (node (node (lf 5838675991) (lf 3522881) (lf 5838675991) (lf 5838675991)) (node (lf 91882494582086001678942224) (lf 131953878499386) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 981897982156300482) (lf 62129722662989)) (node (node (lf 2214846487) (lf 3424627) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703145) (lf 136354743648356) (lf 106115288703145) (lf 106115288703145)) (lf 1744981) (lf 140203773452495)) (node (node (lf 125906229436579) (lf 16912523388) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 68725718556749) (lf 140754468831420)))) (node (node (node (node (lf 1335431) (lf 140203706269886) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 14362001415) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705583) (lf 140202699612375)) (node (node (lf 270353) (lf 3309861) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 126454038577176) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 136904835916005)) (node (node (lf 828750302635278484) (lf 3162451) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482899) (lf 15301640264) (lf 1482899) (lf 1482899)) (lf 15906513101) (lf 132507057823917)) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (lf 11585104751532957843482) (lf 52232641470535) (lf 141303419363537))) (node (node (node (lf 73735) (lf 3162371) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 16912449543) (lf 97318121824421) (lf 97318121824421)) (lf 1144019871287591070) (lf 6510321745)) (node (node (lf 1220755) (lf 3211569) (lf 1220755) (lf 1220755)) (node (lf 4228259887) (lf 128654135607336) (lf 4228259887) (lf 4228259887)) (lf 127008023109831) (lf 59930565173291)) (node (node (lf 120409073868947) (lf 3375461) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 139652204838996) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 69826572574823)) (node (node (lf 2885984291) (lf 11275378728) (lf 2885984291) (lf 2885984291)) (lf 33539064504365) (lf 8120885321) (lf 203417839222866))) (node (node (node (lf 368669) (lf 3227913) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 14227767313) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728417) (lf 1603340847750594628)) (node (node (lf 117110136283283) (lf 3522875) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 58829174300739) (lf 129758144315562)) (node (node (lf 10537361557) (lf 3162479) (lf 10537361557) (lf 10537361557)) (node (lf 3825541145) (lf 16913219708) (lf 3825541145) (lf 3825541145)) (lf 62128917192777) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 1089632) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187741) (lf 122610245001371) (lf 68727732019261))) (node (node (node (lf 385055) (lf 3227925) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 16643981329) (lf 129204361715875) (lf 129204361715875)) (lf 13356277955) (lf 1612349146651181126)) (node (node (lf 118207768879251) (lf 3227973) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783085) (lf 12885491776) (lf 106114751783085) (lf 106114751783085)) (lf 5436448843) (lf 68726792429645)) (node (node (lf 4228112411) (lf 3375481) (lf 4228112411) (lf 4228112411)) (node (lf 136901614280873) (lf 131956831289446) (lf 136901614280873) (lf 136901614280873)) (lf 51132995625029) (lf 8855513644349823500462)) (node (node (lf 125906229502117) (lf 1105937) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697948) (lf 139103053766869) (lf 2089087)))) (node (node (node (node (lf 1597603) (lf 141304358969585) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 786439) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 96114251527134608856825886) (lf 140202699579599)) (node (node (lf 1319057) (lf 3375401) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 138548666662936) (lf 12684992683) (lf 12684992683)) (lf 8412670172895966150788) (lf 136904835915945)) (node (node (lf 1269787) (lf 3342675) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 16643981384) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 139104127590573)) (node (node (lf 53330676293661) (lf 3473791) (lf 53330676293661) (lf 53330676293661)) (lf 12685107355) (lf 14899929286) (lf 132507057856689))) (node (node (node (lf 1122439) (lf 3227907) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 10200743953) (lf 128104984289447) (lf 128104984289447)) (lf 11806208975238779568176) (lf 12986944728738600452128)) (node (node (lf 1220629) (lf 3391797) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 139649252048936) (lf 7449468971) (lf 7449468971)) (lf 1035945575865442438) (lf 109412288176133265261609002)) (node (node (lf 1286173) (lf 3539301) (lf 1286173) (lf 1286173)) (node (lf 170428463513622) (lf 126458199326806) (lf 170428463513622) (lf 170428463513622)) (lf 13893198023) (lf 69826572574767)) (node (node (lf 10699552938607316860963) (lf 12483338298) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 68723570860061) (lf 8120967253) (lf 17181909224))) (node (node (node (lf 1286289) (lf 3244301) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 1785873) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545760) (lf 1603340847750348836)) (node (node (lf 117110136348821) (lf 3309885) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 12482838586) (lf 35737416622121) (lf 35737416622121)) (lf 129206509478091) (lf 68727060930667)) (node (node (lf 12684894365) (lf 3375473) (lf 12684894365) (lf 12684894365)) (node (lf 35737953542169) (lf 15704342624) (lf 35737953542169) (lf 35737953542169)) (lf 131955422773392) (lf 132507192058031)) (node (node (lf 88253503491431971867082756) (lf 15436128358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021045) (lf 999920078253801626) (lf 1711436586065559612))) (node (node (node (lf 1302673) (lf 3227927) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 17046683665) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 13208364209366475784230)) (node (node (lf 963857191810515078) (lf 3342663) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607919) (lf 12885688384) (lf 132504104607919) (lf 132504104607919)) (lf 5436448837) (lf 110016824881924623227781164)) (node (node (lf 6375858207) (lf 3473785) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184537) (lf 131957099724906) (lf 136902151184537) (lf 136902151184537)) (lf 6241820693) (lf 1974385)) (node (node (lf 8412526040113556504708) (lf 11274616839) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564735) (lf 139103053717709) (lf 1720444884832075838)))) (node (node (node (node (lf 172037) (lf 141304224751809) (lf 172037) (lf 172037)) (node (lf 22542605918217) (lf 15435874311) (lf 22542605918217) (lf 22542605918217)) (lf 140200686117039) (lf 1144036915530088606)) (node (node (lf 1543675923) (lf 3522857) (lf 1543675923) (lf 1543675923)) (node (lf 15906250925) (lf 105564391079976) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 136905372803241)) (node (node (lf 102815008792731) (lf 3277151) (lf 102815008792731) (lf 102815008792731)) (node (lf 1387139475112755220) (lf 14631469140) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 6376005711) (lf 9298240007368015970476)) (node (node (lf 106113677910173) (lf 1089543) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 122060220711062) (lf 9445818464107210014928))) (node (node (node (lf 40134926082057) (lf 3326211) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 12080021521) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421881) (lf 6778806307)) (node (node (lf 29139004497941) (lf 3359031) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 5436416071) (lf 109412288176132714901618730)) (node (node (lf 6241361947) (lf 3457383) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 138552827412566) (lf 1515577) (lf 1515577)) (lf 16040714439) (lf 69826438324303)) (node (node (lf 11476983971) (lf 1089608) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 8120868889) (lf 140754200363192))) (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (node (lf 10994520702001000833058) (lf 15301640209) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 130307497435301)) (node (node (lf 7822230220957683957892) (lf 3375425) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 12483035194) (lf 62125695672361) (lf 62125695672361)) (lf 120410416439491) (lf 59930565189677)) (node (node (lf 14832607389) (lf 3482023) (lf 14832607389) (lf 14832607389)) (node (lf 66524279119897) (lf 17046683744) (lf 66524279119897) (lf 66524279119897)) (lf 5704933395) (lf 131407411994831)) (node (node (lf 99517145063587) (lf 16107217008) (lf 99517145063587) (lf 99517145063587)) (lf 106115557138589) (lf 53332555767885) (lf 141304224653501))) (node (node (node (lf 1433735) (lf 3244315) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 102264782405656) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 131407143297191)) (node (node (lf 2214797335) (lf 3244363) (lf 2214797335) (lf 2214797335)) (node (lf 132504104607913) (lf 131954281152576) (lf 132504104607913) (lf 132504104607913)) (lf 7315628109) (lf 132507057873069)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (node (lf 1116998273120764056) (lf 136355548954736) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 14765695172) (lf 13577312605488510795824)) (node (node (lf 3154452519) (lf 12482723847) (lf 3154452519) (lf 3154452519)) (lf 4362592303) (lf 1135028616360984732) (lf 141304358887647))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140754603065534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 1105992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228341807) (lf 69825364418639)) (node (node (lf 927837191354318982) (lf 3178789) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 14630977560) (lf 4094042157) (lf 4094042157)) (lf 117111747289283) (lf 1071984270166769830)) (node (node (lf 88520954912905) (lf 3490127) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827363070096) (lf 14362001480) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15906480331) (lf 139104127639725)) (node (node (lf 14966579351) (lf 3473789) (lf 14966579351) (lf 14966579351)) (node (lf 11585104751533025091626) (lf 139654889193596) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1761367) (lf 141303419363565))) (node (node (node (lf 1351813) (lf 1157564759124345024) (lf 1351813) (lf 1351813)) (node (lf 10920724715757726105608) (lf 16107233392) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1144019871287689390) (lf 53332690051105)) (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 1433647) (lf 11275075624) (lf 1433647) (lf 1433647)) (lf 118211393151171) (lf 1117024664621449384)) (node (node (lf 102815008776339) (lf 3473761) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058197) (lf 131955623329876) (lf 12685058197) (lf 12685058197)) (lf 7449731143) (lf 69826572574827)) (node (node (lf 864779649745617040) (lf 10200743941) (lf 864779649745617040) (lf 864779649745617040)) (lf 35738222026797) (lf 6510272585) (lf 9445818463007429755056))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 12886089792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 1876069)) (node (node (lf 99516071190675) (lf 3359035) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 126455917625396) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 130857723322570)) (node (node (lf 6241361941) (lf 3457387) (lf 6241361941) (lf 6241361941)) (node (lf 4362543145) (lf 15705260138) (lf 4362543145) (lf 4362543145)) (lf 62128917192783) (lf 110621361578709332567638062)) (node (node (lf 29139809902627) (lf 1785861) (lf 29139809902627) (lf 29139809902627)) (lf 95509714830349899919622172) (lf 122610379350219) (lf 8523833403))) (node (node (node (lf 385041) (lf 3326223) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 15704662122) (lf 129204227498147) (lf 129204227498147)) (lf 5033746499) (lf 1062977070777794724)) (node (node (lf 5838659603) (lf 3547567) (lf 5838659603) (lf 5838659603)) (node (lf 91882494649641645491191824) (lf 136351925076026) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1053955576194228418) (lf 62129722662957)) (node (node (lf 4228128799) (lf 3473779) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 138553766936676) (lf 106115288703129) (lf 106115288703129)) (lf 6241820755) (lf 140203773452463)) (node (node (lf 99517413531813) (lf 17046683653) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 68725718556701) (lf 140754468700348)))) (node (node (node (node (lf 1597575) (lf 141304359002361) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 14362402902) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 122610245099679)) (node (node (lf 401425) (lf 3162407) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 128653061865496) (lf 7315365933) (lf 7315365933)) (lf 954875284410613892) (lf 128108608659625)) (node (node (lf 828746454143238280) (lf 3195219) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1532067) (lf 15435874376) (lf 1532067) (lf 1532067)) (lf 14832738501) (lf 139104396091597)) (node (node (lf 53328528793629) (lf 3383707) (lf 53328528793629) (lf 53328528793629)) (lf 12819341499) (lf 52232641470487) (lf 141303419363505))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 101716168335525) (lf 16912539772) (lf 101716168335525) (lf 101716168335525)) (lf 1144019321196232862) (lf 6510321697)) (node (node (lf 10403111059) (lf 3260721) (lf 10403111059) (lf 10403111059)) (node (lf 7449485359) (lf 131952670539816) (lf 7449485359) (lf 7449485359)) (lf 963883583311200390) (lf 59930564976683)) (node (node (lf 837756402579759250) (lf 3391845) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228325415) (lf 14631485526) (lf 4228325415) (lf 4228325415)) (lf 14027448519) (lf 62129856897103)) (node (node (lf 6644080675) (lf 12080021509) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 5839069209) (lf 2039929))) (node (node (node (lf 630813) (lf 3293449) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 14228267092) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197630113) (lf 1603340847750594596)) (node (node (lf 99516339658901) (lf 3178813) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 1486230763086635074) (lf 130857655943338)) (node (node (lf 12684861595) (lf 3211631) (lf 12684861595) (lf 12684861595)) (node (lf 8120639529) (lf 17047437438) (lf 8120639529) (lf 8120639529)) (lf 101553310987325458780586000) (lf 132507192090799)) (node (node (lf 55528357437477) (lf 15301640197) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472891) (lf 122060556427466) (lf 68726792364093))) (node (node (node (lf 647199) (lf 3277077) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 16644186232) (lf 129205167055019) (lf 129205167055019)) (lf 13624713411) (lf 1612349146651181094)) (node (node (lf 118208171548823) (lf 3293509) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849709) (lf 116561118134336) (lf 132503030849709) (lf 132503030849709)) (lf 5167996997) (lf 68726792429613)) (node (node (lf 6375596059) (lf 3408249) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280857) (lf 136354877866086) (lf 136901614280857) (lf 136901614280857)) (lf 51132995624981) (lf 9372026984762365821102)) (node (node (lf 6641602578041397330052) (lf 1187975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808194401632412) (lf 121510733455517) (lf 69827243532351)))) (node (node (node (node (lf 873787397950718084) (lf 141304358969537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 1106016) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 140202699579551)) (node (node (lf 1450129) (lf 3408169) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 139648178307096) (lf 15906218155) (lf 15906218155)) (lf 1026937276964839556) (lf 136905372803301)) (node (node (lf 32437673631771) (lf 3424597) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538930286629) (lf 16912449608) (lf 33538930286629) (lf 33538930286629)) (lf 1695823) (lf 9298240007368016167116)) (node (node (lf 53330676293657) (lf 3506559) (lf 53330676293657) (lf 53330676293657)) (lf 103916399583387) (lf 14899929238) (lf 141303419314385))) (node (node (node (lf 1237127) (lf 3260675) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 10201735192) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568160) (lf 6913040483)) (node (node (lf 29138736029715) (lf 3424565) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 44535120453701) (lf 109411845445267746617638954)) (node (node (lf 2214830107) (lf 3359079) (lf 2214830107) (lf 2214830107)) (node (lf 170428060712982) (lf 128657222615126) (lf 170428060712982) (lf 170428060712982)) (lf 14966972619) (lf 69826438324327)) (node (node (lf 11208532131) (lf 12885426181) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 6510256153) (lf 140754200363192))) (node (node (node (lf 1417361) (lf 3260685) (lf 1417361) (lf 1417361)) (node (lf 58827026554915) (lf 1786001) (lf 58827026554915) (lf 58827026554915)) (lf 9445602264933595480224) (lf 130307766132933)) (node (node (lf 6641530511650192507012) (lf 3277119) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 116560715481146) (lf 62125695688745) (lf 62125695688745)) (lf 120410282221763) (lf 62129722712141)) (node (node (lf 14832378013) (lf 3408241) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023605) (lf 16107044960) (lf 66524816023605) (lf 66524816023605)) (lf 131955422757008) (lf 140203907735759)) (node (node (lf 88255274378863047984037892) (lf 15704342533) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021037) (lf 120960977551514) (lf 14020088513050138345532))) (node (node (node (lf 1433745) (lf 3277079) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 17046839422) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55530236715075) (lf 131407277777095)) (node (node (lf 1253401) (lf 3424585) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 125357211287616) (lf 106114751766697) (lf 106114751766697)) (lf 6241787981) (lf 132507057873125)) (node (node (lf 10805829787) (lf 3506553) (lf 10805829787) (lf 10805829787)) (node (lf 136901614182553) (lf 136355146301546) (lf 136901614182553) (lf 136901614182553)) (lf 5704818709) (lf 62129856946225)) (node (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 139103053717661) (lf 1720444884831944766)))) (node (node (node (node (lf 303109) (lf 141304224686273) (lf 303109) (lf 303109)) (node (lf 31339370061863) (lf 15436144742) (lf 31339370061863) (lf 31339370061863)) (lf 140200686117023) (lf 1144036915530023070)) (node (node (lf 1812111379) (lf 3162411) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 11274879016) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 1117024664621465828)) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387141674136010772) (lf 14227865684) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 7449747535) (lf 9298226494919463764140)) (node (node (lf 106113677910169) (lf 1106053) (lf 106113677910169) (lf 106113677910169)) (lf 12550758555) (lf 6510272597) (lf 9445818464107210014896))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 12080783412) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421873) (lf 7181492323)) (node (node (lf 46732801155093) (lf 3408183) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 5436416069) (lf 131407546245323)) (node (node (lf 2214830101) (lf 3539303) (lf 2214830101) (lf 2214830101)) (node (lf 4362543157) (lf 139652339056726) (lf 4362543157) (lf 4362543157)) (lf 16040845519) (lf 69826438324271)) (node (node (lf 1368227) (lf 14227767301) (lf 1368227) (lf 1368227)) (lf 68723839311901) (lf 8120967241) (lf 8523849851))) (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (node (lf 10994736874783114616866) (lf 15302008932) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 129757943210180)) (node (node (lf 1237015) (lf 3408193) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 125356808634426) (lf 62126769446957) (lf 62126769446957)) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 8117414157133615939732) (lf 3539313) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953443865) (lf 126459138850916) (lf 35737953443865) (lf 35737953443865)) (lf 5839151171) (lf 131407411994799)) (node (node (lf 125905424130211) (lf 16643981317) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472885) (lf 68725987057749) (lf 141304224522429))) (node (node (node (lf 1695879) (lf 3277083) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 105563317338136) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 130857454854342)) (node (node (lf 1677910025) (lf 3260747) (lf 1677910025) (lf 1677910025)) (node (lf 7084346957107568115856) (lf 136352327729216) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 100344827939109294114947140) (lf 139104127639781)) (node (node (lf 10671579287) (lf 3375485) (lf 10671579287) (lf 10671579287)) (node (lf 1116994424494424216) (lf 138554572243056) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14765695124) (lf 13577312605488510795824)) (node (node (lf 56628003282983) (lf 12483354682) (lf 56628003282983) (lf 56628003282983)) (lf 4362592287) (lf 1826911) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x25d2449c96b1125310e1c388c79092231a620c01f003a0c7261fc4990b3120ce039883310bd30f634687b498771bfc3f24833906621ec08d4c3992e6264a61bc36910421eda479c96b11e530d643f88a592a22292619c3b1063130c61a08201063a19c44598c2f931e24da616c50f00c530ae23f8650985318dc3274c278dd21bac0294c0f8a0a303a612c98d1326212442188b311ba230418d843701f20cd2474c8f912f623a2611c6630cc2144438680629843198c3308511091d2f6629e8bd8983f09c43674c1d8c721b4c35a4c1b84161a543424c198e921b3a603c6390db21aca602c6390db22ec43598beb92fe25064c7894097b30b3c0434bc7902a2012135cbd916aa1f045a08b5b180a2fac1358bc7180a174c5a04beb978e301c6028bd916aa1f145ae87c116b62d0452d8a17139a0f641eb806317d617542698c0910192fae5ec8b55178e301c3e28b5d072220325e3cbc7072a2f645aa8b41178e30143e08b5b04d709ac3f44bc797b22d543e08b5b0f8a2d744e68a5b168230146038a1717d61084403880f10262bd43068b59173225bc42088b50bae30643f483a307b20f541eb8ac300c60d5c2818bc69833131c5ec8b550f822d6c3e28b5d10222d5c407881315ea2d045ac8b9912da21244a08a1714b62fac2108611180e1ea436887dd0a0e0e842738253058a11c435b8689182f1c945a94c07980a2f645aa87c516ba1f045ad8b4114b6273460387fd0fce0f641eb80630fc6141c60ac3950bad304e1118c11926e263c44a4c07980a2d046068c06981f141c3f14c0d872a174a603cc0517b22d543e08b5b16821fa413585d2980b2f645aa87c516ba1f045ad8b4114b6285c4e685f10be6018c1eb8c05181230344048c07101930365f585c9181709841d04c09884610840434c0797b22d545a087c116b61f145ae880f16b20c24561881315ea0cfc3d8896d109225044088b570fb60c4450b89cd061e005c2f88a5b0be6018c1eb87a90e461ffc3fe8c07074217641298293098e11bc35b86650da62d42603c72317b22d545a087c116b61f145ae880f16b20c24561881315ea0cfc3d8896f108224bc4b68849126e1f6c6028311142e273418780170be2296c2f9806307ae1ea41cf85cb0256021c1618767054a2d4c0e1866d0cde12641008473154e11d40f4865116a130161888a17139a0c3c00b8bd916aa2d043e08b5b0bda1f145ae861109ba17641cd880d101214f44078bec98071d5c4088804980324bc4c1896e97ff1ec45ac4bfd951202fc5614bfb91862fe64ae893c97ef080c1028bab9756001a5fac1c30cc92fce211861710192f8e1c987e897b702d418e4bd997b22f6c1388a17139a2d042718be297e304b42e94933908a24ca5f7c0e506692f86100833297b32f6c137826914b6285c4e68be117b22d743df8b5b168204ac09280871776018c36385f10a7e173a5eccbe117b609bc1348a5b142e27345a0812b024a2fac5ec80630b9e144c3634be197c217645a04bed8b2a2e3a5f0cbdb04de09a45a08a5b142e27342eb8beb16ba1efc5ad8be10be6018a5f5c6130c22021a5f4c6650cbe1a6c0f74bcb800e074c5e54be18be2175a5eec5f100c52f6e50b8a5b17ba2d745ed8bd90d9e27345f08be497b72f745ae8bdb142e27341878311002e2f845a086130bb12f9e1ec8bba97bb2f6c52d8a17139a1efc5ad8b4117ba138c5f2c30f17c70c4400b4bdd8d9a2eec2f985d697b72f744e68a17061e005c5a08a5b142e27340958125179e138c5dd86cf16b61efc5ed4be189c62d025efc4db00c52f760968b4097b72d745ecc7630ec2021a5ebc85f17ab014c5e9c83310a52f46392866e905b20b40034bcf89c61b325e6c0071797014c416897b10a12f1e18d80b50b062e3a5e2c33312da2f064c788bc84d71f145ae812d0256296c50b89cd04d6021c30885cf09ba2f025dfc80f100909ae1358b1f0f8a2d743d4812507021b4452d89cd14b20a9c2108bc5098e141c2e6806304f61c543888b5116ae1f9c4068813101e1c8c3b38af516b22d4c1a587b112da25bc4b888491082210c49b8941125e2564337866d0d6e193c326877903560974240847f0a362efa5e2c7c516ba09ac2e7860d0fce203c5c74bbd901e201a135c7c516ba0494096812b0d52296c50b89cd177a021c3f384211026203c57a8b59178a173c3fe8b9912da25bc4248841126e24bc5e3826104d6018c5e48016978f296c50b89cd061e0c2400b8ac3178e018c5e4c4870af92f1e3d486d10e2a0a745a882d10c9e19340fb81d108ea2a9c239820d093219c45a94bc58a0e139c237857c978724dc3364bbd942e27345de84e10a6e13745aa85d30f922b740968bc1861e005a5dfc8a90a9e20fc4854bbd94b627342eb85cf0c2214fc5ae87c70f8a1efc56e8b5516b604945dd87e9072e1b2a5ddc7070e0a018a5dcc4e1176f18442e74bb588161fd25d9c6e317630eec3e94baf88fe2c2a5d6c4dd08e52eae039883112fa217a5d4c833174f217c0394ba58fa22e8e4218984974311bc3634b9f84161a125cec0cd0b012e6e245858097330d2c3d84b9781a616025cacb95166216fc5834b958b5216b45854b93868a0d2c55c4b91966616a45a84b8f97162e3458d85a9163d2e362da85a316612e2e5948b3b0b3e2d625c4c02501560534097807500c5) (ReplayFast.packedGroup 6 0x290c3408c1f042138065358a7714e61efc3dd8e230fa225fc424898d0fee38042058e1c9c4729ac03c80770da21b8c36a8a5f14ce1a34710c7710d8d387e53b87bf148e34144c6884912fe1f541dd83ab147e38761848a429c370fd41d184509c330254049833d068a0d4451f8a371c2f034c0894e159a1e1f52709c7d11c23343c3f94e0f8b8628da706c9710f61382e3ea8c9b99362612704ca6f1c0f296c702c5bf1495380e51b8dff9bfe296a700ca730f7e025c04a805700aa1fcc3fb8db50e460fd453384510d9e0e4c1f84dff8b82292a6fecc75124937ee6f3807900ea17b430f4df98e4a18fc3364df780ea27bc02c89a501e2004c05484910b0130fe06f8c3e9b6f12646db4def816a37ba6f8c3f51be21dea6fac0df0b3137ce45e8937066619bc1fa8df18e46201a6f7c4750b0137b60e88c289a0f341c45e4de19bc2296a6f5c099012e206c6f4c6910f49379e6f38a5a9b6b1f146da4de79bc2293a6f2c68d0ee1378e368864c9bc316cc5254ddf817e0c726eec2010cdd376e2008d051bb30ccc6ebc9931bab25cc4604dd3932637464b9893a9b9f074418c8c571855373639386c714cd372e02c80550bf9372602b89a5037607ba6e3c3a30fa9371617082289b87293c2cf8a5a9b830dbc0894dbf8f7210f403b807507aa10926dec2e10ef536ee39187a09b730e8c18c4db78e4619b26dac7270fe536ce2f685ce9b630e8c3f44daf86da1eda6d6cc010c9d36ae31c864e9b53139c2ec4da790221f926d2c8110fc5239621b8847908e23926d1c98d109224b43274da18e6e19b26cfc985108624c43274d9d8c021fca6cdc2190ef52e8e5d189309b3315343bc4d978a9a1e0a6cac3f50816115c1e78a429b271cdc3374d918666086421a4d8f88fa19326c6c55f1059362e2ff85ce9b1303946c3c3f70669361636887e89b0708043384d8186160c3400b4d7f8c721b6c240864c9afb1f0436c87d29af7206c3f14d79901e1f8a6bbc40118730ccc61c88c09aeb18e46b9c6d30c9920c64be88309ae3065c21d4bd797ae01ca5e1c49f0a9a1de44aa898f178535be35e86b509e6133a6b6c7c50e6e346a6b5c19307fe10e26b4c5ed14ad359e05e831a9acb0e9421b4d6383ee19ba6b0c3571abf0e9418c4d5d8c1a295a5d2c5ff0ba52146428805292e32e944b84ba988fe1932417cba910a520b6417882c9ab70eec3ea4d59817e0c6a6abc64d174a24c26aac0730e8a219448f89529aa7315c32748f992f623e21f6c46f0a0612521f5c3ed00ba0faa63cc81f1aa231843878c789aa31f9c3f285f719ad353e3df87d512fe21244c68bb49a9b02c40784c6187c631826a5c50d0a12197a6a4c755041e1a026a3cc0f09c934ae2568d2a9a8b143c2474d43802a12ac33f86850eaa08426a0c50f092934fe3aa87a49a7b00dc01d859d141d34e669a87130e2a34e269dcd350e221c3c69ccbdd00c634de1f187e69a6b1f8c3f283e117b934ce0bc818508ad2f762f98bdc9a6325d43d84d2f81a60432658c1570a2632c2696c2f704a134ae3a9867e9a5322d44208d2792de1ec2692c7231965348e0fb86889a43102c6654d1f93ae1b644e74d1d853e018a68dc4010fe934663f387e50be62eea68bc36f0f6d345619e87b89a27343c3e84d11867a1eea687cc5112fd34363968c629a171d2c5e34d098c023412683c98f1259341620087f69a070dbc3dc4d0186de1eea67fc2e1045533f6617892c99f71a7441348d790c6254446b48d192fa234248ec3e707ca247267cc63f19ef127c3364cf58bda1fa2679c1eb0d321bdc3304cf187560e2228fc51d0a3d31a61b28c68923b1c3c031486786ca0bf4228483f80e620fc433483990c620e448e860899df0ec41c44ced93a633644e74ceb88da12c2674c3d50fd1339e385806299cb0f7c3f3489d908e2272671c7410fe522664b9889899c31fdc66fcc511259337666a87d499b7180c3fc4cd98042007c6234cd78e1e32c266acba3116d334e3968cd18c6e19b2667c6370ce1333631b872d0cdd332e30087f6999324bc44b4cc78c2a33163b2880499871fcc628892298cb201c632880899830b2c0434cbf8d221ed265ec4990cd932ee65a88de8a3f147c3f94cb9919e0f1a65bc3690f71317e62f87b0996b260c45a4cb399461fca497c983125d32c63888062995f2f0444a4cad86e61eea62ac7b10e5a315261ccc390fe919d639b8674995722f44c788dc9953210c4b84ca7915621e64bd8878994b1fd4651c98d1943212464fc96d0f6132764708c9b908625c43d84c998fee14a43fa4c9787461f9a43dc97d10f532563718c28992722cc424898d0fed324617e845891370cac3324845913610d442288e2991f25d4646cbf90cdd322e1d587d4991322e41138c87908a226a642c60b190713842ec4c818e2a018a63fc69518fb0dcc3db4c7b90f625f44394c798bea1f8a63bc96f18eb260c4c04c7398a222ca636c8bd109231b2638c3690f6d31be5e088b2988b311444d4c6d912a089a635c60f0b3931a617e845a98cf1c8c34048bb908e22ea632c6170eb2021a631c849131a1fd2630c3e100c5317e4b78c5d930622d418e4c5b903a1ee262cc36d0f75315e49988b898ab1fd4629c96d18a3263c4c64c4f985e25b2626c97112e62562625c60d0b39312624e866c988f18dc3284c4592ba)) (q (ReplayFast.packedGroup 6 0x1e943878552887f20546df8807100a185430b843f0c1a1a4434b869d0f263b1a764c03700761662763c3a3084a0b043d186d10fc21be475a857f1d8b2d0c4cfcebb154a0d0475c8b231b9e2c3a3c9c7930aa6142c3f1443f883a0f841f1843f010e267c66b80630fc63b0e28587a29b7f20542c38097013221047288da50fce297c36883a31d86201c6f587a514c61a7451d8dbf147e0d0475c4dbf8b0e21046df87e69d8720543c287b49d830cfc75c4ebf810e302430b88089d73074475c8dec9d7b28ac0434e6f9cde167275dc6370c722daa42ec97b10b93ae662b83189d6f11bc2734cfd8cda33f43264eb5804a056466b491d9b4a1f9c48e8eb119ae3ace01280290b053ac60ac857e923b2af44e0891c9d5f2034402841b105525364bd894c9d5b20543da4eab8f821b643e84ea98f7e3672753c7bf0fa13a962a686d11d470b843c1491792e6245a74fc75b100938c65258e311081370e4208a570bda370a74bcd9f0fa1372e4b9893091833a244ca484194ae21042f68de6908329cc5298e0714de327c02b80550bb6165c06f8dcb1d2e28fc4208a4307e21f0c6fb898512e6230474f8a771d460fd41fb8809102e291a751ce8d066a291c19e8ea1902e1ee274fca431bee26144b988c10f86025c04a807700ea1fb4205842f1d1a0cd4523833d08a121062ed8a57193e294c2cb80df0b2a025c04a89a513de2f94238846d0bb216041ca839b1c5621042288a77148e1efc74ec4011d193a6e4108cbe9d330de43dd4e979b96381c5378c9f14a6165c03a89ef1c2e353274ac821196d3a366ad833f1d193a4e34b87ba9d231efc3718cd31d1f38bc3e848f792e623da650c63f0e6e377245ecca111793a364c28e8b9baa0cd2462c8e711893a265fc866c9d0f12642ca4e858f8a1fd2420cc9f10822022741c07500aa3a06059812e9cff1bfc71d4e7d802612ac078859c9cf718dc3718ba89cf31c8c3644d81934a27bc6c04e7786e2114273ac5b9149539ce0e8831c9ce320443a888049cdf12c4736c0131cd700541894e698132025c39187370f461be45334e679ca6238a732c099012e1c8c3d18deb0df2298c39b8a669b2b025c04a8d949cc7334c6e987f69b9b1c8c6e64e619ba61fca72fc099012e1b4436c87a10e92299a72ec20b0d01396e34686809cb312ac2ca4e578e4e388c6da4e55932a1e04729c95d12b539463848099012e206c727c6970f4d39360f5868f0cc5392e1fd87f49c93127c6684e478da636aa722c68f0cbd218643080729c871a2c32f4929925624a271fc07513de034c06680f09c731f0436a87d09c6f004c0968da8908715345254841993e01e403b805900ae015471b8841101e205440b8a7314d6203452385fb0bfa38fc38e876d14ce1b542ed807713de015c4d28be5061e0c2413a8a3f067e0e841dd85cb0fb2261442188b712620c6c05a8e3914be18e42c084750c9938fe5398c9f0bb627bc02c8057134a2f941848e3b147e0cfc36887210776122c3ec8e3d930a32f642188b71c820c6a420ca6f1082204440c8cbd14e538d63a5880c997b291c64f85db0612203451f8b93077638d245ac1c104e921265f586b4908329bc1848a3f068a0c4418789ef134a2f9464f880d0e4638dc03b807500b2015c02a8a5b197a1f6c71e85f902620e8413a875b042a1ec44b6896f1092210449b88b51c7e122c33281c3063a390605a85809c7f298c04b809300ae269452f81f50c6e19bc1008a3b0d3e092a71ec5ed0b6a293a71dc4e3179e0e7c2ec4cbd861228fc1a289ef134a2f943918c9f0bb6016402b805514e617f42fd8e3b0eb6138c53185d90f620e7c4b6896f179e212442086d10e4224dc4c0848b0fa211cc3d48cbc9c7729cc1848a3f068a0c3c4f789a517ca29ac2ed807900ee016402b8a670eda1c7413a87c1074225c42e58a5f1c73122c32f867708e538de64f85db00f201dc4f7805900ae01544d287df14e62f941878309072a203451f83f31032205c5358a6f0bf60d142ec84e308de299c3b6871d0f8225c452f86650cbe1a3c0f74e358e96299c3e08e0a9c2f0254049836f1c2d38ce3d48670993f327c5298a4b1c63169c52d4e298da219826fdca3701a60d9c0894df78f860ec43ea4c8b8f86322a6e4c201066d3576533874b0f45327e6e48df7193e1ee45374c9f9b9235746fd8a7314ee379c2ff85db1c32327a6fbcdc91aba37ec5398a771bce17fc2ed833d1bee327c53749718f621b8c4b84c9f8f7e025c04a8c9f109226343fb8d0507ea291c22b83a31c1537de3df87b51bee166424c8e2914be1a5c346869b14d6298c51d872d04021fcc6e986729c531efc7188d051c52291c1b48a3e9c6326344c98849108625fc49d87d10dc629ac34e86911476298c716c6371b0537de3da833d0f7e037c7168df706ea340c5238a3f1a0a0eec70a4e2f985e25fa716c6970d1a1a6c5358a6314761cb410087f31326210c46083369c5701d44f78103015203c2714c33d0f7e025c04a87f71a0a0fd4523845706e60e8c51d8e278faa0744712c98b11760c626e4cd5d1bf617fc2ed807900ea187c2e38e071b9229ba711c7791c3f2634700c98f12a9372653b8a730f7e387c4108a6b1c021ecc1b983691c462634424897f0fa21b443718a5f1b921982711c07713de1fcc3fb8db50e461cb42058a6714c6) (ReplayFast.packedGroup 6 0xb92174c08f05d106660468198833702340cd40c3803a030a5dac7c717690b8e04782e283b3007c0ec41d5803e07520ebc01f03ad081e0188206894b00cc252448580421212241c0210905153e048854e807f006c01f4f538f7e2ec278bc7bf0fe9301e3e08c069a9b207478b4d45812e3d4a4cfc099133d33ae01d8cea9a8300a46a24bd9805235022abc0371a99155604c8554895f00ec25744b3807612ca25ac03b096912c601d84b0892700a42494045806a01122a9c0990aad035e04c8552804b009406b40db804a036a06cc02501b1037601280dc8603025c18042ff812e0bfa182c09706090c1e04b8306834f02540d34041806a0102021c0350085068e04a81a2892f00ec5ec40f1806e03c2079c03701e5084601c821081eb00dc07a448f8052123a181c0970605069604a81a4842700e410942158072085224ac02909291246014849083eb00a424b4027804e07d20f8c02703e107ce01381f283df009c0f74efd812a3bf2789c0251e253ade2818eb687db00a41f64f5385220c0a7a8c19706aa10da7a7c15d0bfa01841f94cb1903e32c27a6c4e10d993be64108ef89e97169c582450d8a1a2c7a796c4ad0d111436286893a9e07387c3fa4eeb8df21f92658c3cf1962116a4c0c4e10d8d25760d0845a92b71e7c29987a68a1b143477544b7896e1de2286cb1f0a1a24ee79f8b2891df13843ae86c68a1b143422288ef12631a543dd48ef9e5a2c8c286844508362cb41fa8431042e29344df8821103a2c9c5958b1f0e5a1efc3fa8993132226544b9898312ba24c449d898112b623bc7814f4986862fba477c7bf0e5a333431b86e31852334c10287790c9a1f4c145854d11dd251e4ae89469e8f07a41284f45863222de4b988b69e7707a433049439306250a42fc14b08a9214e3df8f3d0e7a01cc42f897d10a63cec37086df00a53d0e38086c70a06197a658c7e519621f9a7a0c6fb0dfa018a613cbbb0fc920be3df87330e6a309c79b882f1e75217642e8072984f1efc79b8f3d184d3cfe2df8b049e7b178c1e187d49e771f4c3e883c3078217840294f3985760ae41994f3788263cd630287f6984f20bc6134f33817a0f0c18d4f3188222f5a797c147063520e641c807290b3014c48f88588a1b1434796cef316513cae3e08f298daa1f4a779cb050b7e2c7a711c54d1c463aa2493c95b12ba249a286c50d1de62c6a286c50d1dd70dcc3dc498d9dd61de2286c50d06e62c1440b8821103a2cb45938b2b163e15344c687bb0d2a2c8a793cdb51a1e38e2792c0df066d26364c68f0396422f9634d87ba931b1efc371877912b225544b9898f1276263466984991e0514361b98a4f13821c8c5f28f25164e1a7417e879f08a61e941e683cb0a1a018a792c723100e2cb43968c7f16452f963918a0b1382205c4108b2d164e1cb459186950cfe12ac5f24f238f7e1f4a477c45f11dd20c6418800691df1dec3bc82e309ea22c4241891f11dd3c8633980df1e3f12642cd4bd385c6014c5e988ac9e3b014c241885511db25ac4764f1b855a0aac1994f19816a0c6a475c97d11d53c5e1e787e49e2b1b4c5924f138156053406e4f119c3e1dea787cc6f066d3c364c189810fa53c2e3ad880c9e13080c321866e91af1cbc398807311ae1052783c5070e393c1639b87f29e071fcc780c5ff0b293bfe306880c9dfb05dc0a581a29df72c6c2d88a829df31a743db4ef78d361eda77ac6e31dd938063bc89379c0224da779cb050b4e2c7a778c5ab163d3bbe54185c3163d3bb63bd8eeb8fa63ba663a89569dcf1b443c14ce78da21b2238cc70d19cd1c5e38b80610e313b963e08c1c9dc7193c32a863b09053b864b9893b0cdd3b7e36986391b4636d276ec40b07113b6e02f805d0e353b662f687e71d93174c2e782a3029e303c0314429830a06242cb4427885202042134ec79c462ed26f9caa716ae2d7456e82e107f610d26dfc4af0a5e14f43d04d518bee17d40314d3d80be01841f44c658a9a1c9436a877898431ec4627867098132b8c1d58afa980730840148662933f14342a9443f9812284c21f4963868e24f61fb8332923b1a746d7443f980636fc40a8c65180620546df8d3d0eb20b04763869d18123afc5a288151b7e300c6048d3d0eb20b047638ec9087e2a923c9c9630f5910fe40a8d1504023afc69e82c10eb220546df8c031d8e1e4c3d186f91d761b4404083f5181210fc1998df31186263c4ae892d127a19c44cf891d0fc23b544e086d119ae057424c87e71aa2056c55e8b05097219540e1832d06de35342cc499f933e1932764c697168534f66df8c031a7a021a737c1df0cc134f630b8ece9813300c6df88150b0e183440488051a1634f43ac8087030206142e985d90b3a17c4764443f9d7e300c40a8dbf0b0e0c5421f860d1012201469e8c090eb2021c0c28e6e9d7f205465f4cc18072330221fcc03102a36fc21f8ebf1daf1d64762c421100d3afe5098ebe98071854601499f88fe2c2221fc815087e369c38486f90da236fc65f87b50d3a1e1440288070c1a185430b8ed51d9a10744cf8ec49dab3544768c025005216024cfc99f15b60e945794ec595be2bdc1d28ec49d9311c4273443f902a36fc21f87570eb23b247684ed38d2e1ed2768c0870c2e2024767c1850b2d3b3650980869d971a5c333443f902a10fc3da4ec78f3e))) (q (q (ReplayFast.packedGroup 6 0x2be47fb8b6aa02b1a3433f500da0022d34560900d169d404e58c82e11b2d40367e88feb201a2cec551835b1946402e52989c50fee1fcc1fd872315e23fdc59b8db50e6e2ce48058b34a02340145ac500f891611ca806cb410b522d2a805c7090d16197c3ce867f091a402629780d6a0032d0c8008fe0a00f103c2068bd6a00b0d6c3d8500393c229bc7fb8b76a0033f4459785651fd62d3c4e38a1113922a9452b8ac1169a3f7c0e88af31fee2d1c31c8f8d132622dc6ea89070abe1584205834106660cd418c831d03f203941d78fff818620dc4374ffd8d221eda7fdc8351146097a7fccdb5155d3fde7f485f70bea3fd65dd8c610fc93b3652b8ecc9fe70e947f8c2e113353fbe46283329fdb0dd43dc4feb8f8e2d3a7f0cfe116393fa63f187e707c62eea7f3c87510c13f967c6879313213f8e0cc883d11053f865a0859f165d23f641a88fc991b08046464fdf87f6324c4fb4fdd90f62e9a7edcfdb06c20d5c54c4fdb953a0d6c55c4fd98f623f5e1a78345153127de1d289f69fab1f1c56d4fd38f8e3e427e8cb4f16823f3e3008b2e9f9b098c3654fcb8b0211b42cc4fc98c2a185c0074fc787ee0eac21a4fc58a96151c5eb4fc395c62bec1fb83889f830d441a78a789f7f2a9c2df8a9e86c70d8c01e822a9f7b05f40d14fbb8e32018c24686649f73083c3444fb784e23d043644fb59e821b1a7d9c0850a6e3ec636789e504e53ebe3e187c115c53eb629d853708e53eae03d807f0c353ea601d80370b313e9e5488a8d18ca2a022aac5310aa93e965488ea314f13e8e3e08b469b2718fc6c94f919f1a3e427cccf991f432dec36c8b689f3f2dec5c08b731f3b1c943594f9b830604ba7cccb7b1ee22da27cbcebb1f2b1b643264f9396f62da458183ab1af93e466828ad29f1f25844898f718c7219327b6cf7116ea1b645b140098012280c7b64f8d88161fda7c5cadd15aa3e262e08a7c9f0f2a5c5ae8f858b822c62716cb69156a38b45b946198c3214fc30f8081030e1dc433b85989f0714fc3b8861d8102188230cc61d010618627c0c07f00f618827bfc7890f221b1a7bec7c30f7e2baa7bccf791ef73dec2df85c515113dee58585c315013de65ac8a930b822c526a2c5b11a893dde0c380f4982f305c5aa4f75865a0c2c0f84045812601127b9c347069229e27b8c6d50dc62d827b7c12f0bad3db624584e30b061b1c4f285d70e022e227b5cb510b862a2a7b1cf631ed31b8c5a14f5d81ca2a1a2d8cf5d166216c45444f67802a070427286ce9ecb3d847b18ada993f16040ad857c9407327c2f58a029ec71f4c1d88ac09ec31f0c56d4f5f85221b227aec5a90b862a127adc9690b5225f27acc46f090e287a7abc7c31bee1f443718ac49a8b2d6459d85ab152528ce5618abf0b522b32517c3b10f861b8c5078cd50fa528ae2eb8a1f144f017c0974a23807600e43444a1f8d8e27943904a1b934a199250bc6c9142719844d2c1c11349283e0e88c3294171c84503c5110a261612501c5c70bde279403149ff89c6136c2e389fb892215f24fbc35303a20c624f9c3f7068e10d24f7c48b13db138c23949e58d8e0a5c36749b5832e0d7c21d49a5852607ba4cdc3f7068e0804199898f995610d24c1c1cf1851249e31a89270f05005e4ee801692fb27144c7497b9382260a4b9c9b912f925ae4f2897a92d327344b9496793c225aa4b2c9e912d125864ec896692a326f44b2492b9362258248fc9a912a124564ea892a9227274448f4911935a2452487c9b5122524364e4891091b72694487403593462432011c023006900ae4ce802a8033006446d4087857a3512022c0230089010601180408087008c021403f811600b401f400f801e021a006c00d010d002e0058086802f289c00b498f941e005a4c1ca0b002d25f6501801692f728bc00b4973942e005a4b5ca2b002d25a6519801692cf288c00b4965940e005a4b0c9fb002d25464f980169257287c00b491f9436005a48ac9f7002d244e4ff80169223284c00b490f93de005a486c9ed002d01f603e801680f701ec00b403b8076005a01cc039002d00d601a8016805700ac00b48db9336005a03fc07f002d00de01b801680a7236c029400791b6001a454c8db115101ce48f80729077247c41d4901923e2402427c91f109d21c648f887090af254442b483d92a220f241bc951106d23fe4a888fe915f2544457485b92d6216a41ac96b1069222e4b5888a90eb25ac43a486d92d621b2426c96b109922164be888491f725f447d48a192fa2282444c97d111121ae4be886a90cb25ec432489f92f6227a447c97b111d241e4b9890c8f27260c3c944ff930613fa464c9831191239e4c78906836b263c0da48cd91ce2332295c92b0a551eb64b487ac921b25943d6490792c21eb2482c9670f59158e4898562910b243c2b14865921a158a431c9150ac5216e48885628a57241c29544ff920a13fa0dac885036901ce432807290af218c039405390b6014a42ac85500a520f642b8052800f20f4003483b9076001a41bc837000d20d641a8006984b0d0c61248d78e5a235a74bc6e31d2d33f631b8cfc9a87003c6a14bf780622fda6dfc03b1b7d39f60078e7c9a77207c69d4c058f823012610c637184134863e38d209eab1c9467c46758c7e19d263ec69b18f903ae01780ea85cf023c17342e5811e) (ReplayFast.packedGroup 6 0x3f6c1f18c61181e14442eb90830b053fe62f68eb314763b242ff87f707f62a747fb8d3b1ff22ab2813c8b706363f7e05a857e992727146498b2b15662e1c1a08fdf0bfe18143018601167a1ed42cb80df204e416c5b386970d1a2dfc8338b70a0b70d044f18a71145a074482d8b011fda2a542058bb5066a22fc65a9051063a18ec31e8637016e20c45b88ba70d221cd45bf50279326375480f4fdf95663f7c8138b66a0b32dfc3968b70a047266442389911192264c45b83fb074a408a813c7b50d1a409c5b84fdf95663f7c82c50938b822c5a649c381192629dc848d0851659324e6498a4f13822a845268a09204a17fc30286030c022c6c76485f117ba34548488b211a721c5457783fb074a425c84987f511c2237c45b88c906360e241c3809f0272426615a8832a12f0e944c98991133222dc4648847212b0c6c1c484351ea210dc04f813705aa030c4368860a123293c4e090250bfe180458d8ec917ba17cc2f8909111c2264c8498bbb19ae2c9483d8b26a127270452787e50746318414d8aef07f610d43fa82e10e462c9c3d190090b293b263f38ec90fc542460e889c1149e372c45b831907461f943f386d10be62eec846cdab164940964e08a4f211a2c8469c8aef07f60e941a990250fed423e04f9020a11b270452781d11fbe2bbc69d8b271dbe2c947facfe90be217cc7fa4c93870217b43f387e30546421402c857f19262e245d2508b829e05642eb8583211314dc75b5087a0f20e22842c5ed0fce1f8c1518eb31db242040ac8063181e175c841c0ab1f3542062f6857e99270a8c1d18eb30afe15f43dc80b502b2144419e83e900c60c6c6ca8c92a0ff16cc55d49c5938a2d0283ec7490cfd41ee3938bb49fe71ed43dc868d0d2e0dd45a98b571fe62bd283cc8cd133141de0e88d15063a27dc05f907595ea3fb454450738d1a1a5c838cb530e5a2d5a81ec7b50f721a3434b837516e640f45c0506f96e60b843488b80938b2714831506d86b640fa835c31d0f5615c432850698b6e2a1a833c72d1769419662b831ca0c7417c58e50618ab61574416505f8b662c2280bc7b50f723f841ba8a8b0d1a409c5464fe1a04e295e57b868d15f127862d98a9e938b27145a049c98bfe037c2cb49c595822d3c7f089c513c22a9480b8b4306b61ec44b78cb513ee272452b8b4d168e3fdc5795017a02e2d0a82ec2190665405e80b85ff1392295c5a68b4b168e1ee42cb8ff7067a037c579905b87f627dc4598bc10669405e7f58fdf204e405c5c1905996023fb458b90418b822a5280bcfeb1fbe41047f58fdf202e07443da8cbf0f7241644c88f8ca0b30cf465a831d016a15fc2c085f5092200542368fcb0b2a061c30c861f0d12021410849e193c22a9272bc6d30a9a395a82acfd70f62314c7c649e1969e3f844e28b4d20aa27842ff8b43169618e40e885950f72126419e90511272255c6d08b45197e2c245a486d320af1534393877893c327844c88feb1f1931e65308a1d17ad27867f590551686074476f8fdf20ae0cf43dc89e114de2bfc63c8b7ca0af074431c9050a0ab15942c38feb06b62d0c4e38a550c7207443d8896f125e32d43c9864f0ca20c6418e80a10db61b7423183af10ca2142829c1d120a324bc65a86511bde0c727f0cb411fc22d2c2df8b08a09f3b4463c504d8cc6197c15081eea0971c9c5a450499a96035a823c2e1086941163d8904386b63efa820d00315fd40fe1d6903b839a0c627f0c9c5169a1ed434686970f723b447f085ff0b2a126481d8b5d14ee2ad45c08b731632351c2a68b7b0c7e1c943368c2f12aa3e1c3c0837505c22c0a81dca5716922d143968d47168e18fc336901997f226545da4d478dfe351c6a887e29fc31ed434686971da23fac80c8ad115322b0c51f8acb158e2aec7f0872d0a9a264c4ca8dd11ca61e041708ab91fee328456450198f6a1a347f5901920762d7280cc7b50d1a1a5c3dc9019156a2e045b98b190b822a5c1ba903d9fe62c0a80cc7b9067a1ed434686971da23fac7f08993132226544cc88b71ba2232472988472032310452b8d511a8e40f481f8737203a18fc6c9866d006212642ca8599030e187c28b904107f60e9418d8319070e0e2421a81ab055210dc04780a108d2058c5d55041a04e2a7454f8fed0b8229e281fd027155940f6346869720562db4555903516d617043938a8d0f020dd41708af8a0772a9c8138b52a0732dd42a68b109a8f1c543f2829f052a199436486cd091614e46a3503791f2214281ac68d0d2e40ac2a68b6ca0331ee419e87b50afe15f405a865706360e8c3f54fe18fee1fcc1fd90191b6a1cdc5b649c5938a3f826c8cd910631403637f87e30fca197c287900182ba17e27a5cf4b163e16845854f4b8b3e3d2a4e2d001201a27145a6503399963d44818c8471331409e7c6840b068208046ec49c5969e2b044e28b40a0171a5c33049c59fa23fac8178aa32016264c4cc8dd1108e271457883fb074a0d4c21a82e1204d271652989c51fee2cdc3da868d19422cd2817c5a7161140b61708353086940ae3468b0ea0530dd43de50279da62ce2812c9931322266445b88c9108e408e18d83891ea210dc09b809f02c6408608d80c310da21f280fc40b0669407631f87370f2626443f9501b8a7a12ba80cd0170e5a2dd457e8a6b13ba3fda80bc9d514c6)) (q (ReplayFast.packedGroup 6 0x42c417090b300b542d63f2829b0fc617cc71883a3039a071c0e8872307023fa418d80bb017e42c4859805b05c21c9c39a843511be23241c48387186b046c61a825e80b7016c5488edf167142ce34b879ea163016c5998edf151542be1c08f90a14f16dc53f4ed98dfe1c2457d8db515f9346657b8a570d2e1cb457e406b83a23b6468c840f0c0a01aa76cced91ccb27648538a5f1cca1bfc535872714cd27664e886ff0e12276439389dca14f42b469c8d3b21472eec7f0cb630e4e2d8276cc993116e429268ccd190bfe180c3008ed89a332664423899303a2346457b8fe10dfe1c2480bcafb0e4e2bf27f0c1d115ee070c7f086609b2b01c480b86051b2a2ed44c989951b9622dc7298c411fd240fc18c83a3074a1f9c3f28e310be6364485790a7214542be4c988b706320e8c3f286d11b9642ae855831c9b2b2ed403881cd03a2007c80b86010c0618142ff89931322265445b88c91ca63fa476c90a5214e42b48518e310fce0e8c2e981151b2a0e22856c5f31a6d429e368899d13462744384909113b942963f287e307460f84718831b17ba02fc7f689a89db3264c45b8fe9132223246e581cd038e007c76c840d07f626e45238a45140221845d38ec91b221f941d1831b0176425c13e88349db3264c45b8fe91b9607448528ed91372291c6c88ec89db3266442383a5086e10d404682e11db228643848a24a14b264c45b8fe9132223246ea87e507460c6c1c480bb017e046c43e887501d60cd280bc0710fe6264c4cc8dcb116e211c81f90a7081e22bc8528319063a0e8c05f87e50da242ac80b50a5881e1fcc4c989911192375403590a5215a1f9a852c1d11c6217748528d388bbb16cc586406b838e07444cc8847115e01ac0328993116e40fc7f48c41132e24a44c888c91b96291c57b90af1b221bfc38487e715f62bf41d1827d06360e2405d8163106a21542ee854b0c6942be4c888c9132637543f290ad87460e24854c16b0669429e03887f3132626644238d19116e429c1d183190636074405f9016a14f01c43f989931332211c68c88b71fd231046e587e70fca38c42f98d9121520c7436889931b96429c855c5770ca942a64c988b71fd231040e890a7932a394c85190a58b6626f2851c6d119ae34e450c8a5d16c642463bd877905ae3f126c8c6d10be626e45ee8bbb0e2a2bec57b863903a2193a68cc8b71baa0fec1d28d9084fb156c322890680e3345451d89ad04fa17fc3008aa31d922f742f985f1070201c439187f11a322a741d28edf14f2422e05f8f51204b32ec18d4edf8b2e165407780ed025e176429a847109ce3ea46bfcbbb09ff099c3644071976a26b451d8a39135627d413e86050bfe3b245ee827b00e22a7469c8aa90be231843f28707155a18e436889931b9622dc3278fe91afd01c61fd80710fe909f613e8d19153a0fec3fb8d151332211c4c888c9132622dc1d283fb13ea26ac51c8319115e13fc0384d19935a28ec69d8aaf0e4e422a325c3fb00e21fda13ec7f31326264445b88c904fa0eb427f8d15063109f668a827d081e1fcc4cc8847115e2a7451d89ad1a762abc69c8aa90fe6264c45b8fe9132a394c32583191dbe0e8c68c8aac915f0e940c9843684fb1fcc4ca8e53132223244d68a3b204a09ec1d68bdd0fc609f4205838684fb1b4413e82550ef62ab437c8aae89ff0eb44d68a3b03a609fc55483871a720fec54e44c981ca29e2038c993116e3fa44cc8847132223241fd83a51db210d41c4838706320c6c038809f035a046c43e887f111620d4457883d03ae11ec17285dd09921b942a584fea04b3454812508b9fea2ab2812c7f3132622dc4d68a3b1fd235fc18c83a3074a1f9c3f28a9d0be62eec66b8d39155a2abc76f8aa89fd30ebc7eec0c1063535fe4ca8e53132223244c988b71b9627d44d58a390c962a741fd83a51db20c6c1c4838700e202ec0d6811b10fa21fc44588a5107a075c6bf825e8c97245c4fa89ad135628ec51c8d391a762aa455781cb204a214442a9061120e18ec31c864b106a2ab405d8fe90bb615e276cc999108e26444648993116e0fec1d28389070e0c6c21a809f02360aa47ee4c93938a0e0464987c714ee42445c34c93938a324c76c908aa143003c0058038a13f0c6c09c8388a13700f411444f38d6a13cc35e508ba1162e0a84bc87b1142097c1c59095813e046a846c6f72005422e2df8b16a0b71c0c33250038d16198276cc3811db227a453b8ab5165a2e142f6835b0fce1f8c76483a30546427c5b48d390dfe422c1f44ed99db2400c59450258dca152c3bc500395420d6c5048a4d1382293c81285ff0c0a180c3d88ec912de25e45ee892f196a23244238ff915de0f8469c87e516421b4438381d121193fe61fd83a521293b662f68eb31ff23b641ad835314de2bfc8018ec91a7234ec2ff8b6516fa074476f4ed99ff217b43f387e305460e8c759838120b6425c2ff8ed90ba6173c02c807914de2e2484f858314be1bfc75b50979ff217b43f383a30fc63acc1c090972136427c8508d390dfe1c245338db514d542862f68eb314be3fdc69d8b611b6a2d8a84fc1d1213b34a418c509b8bda3acc53790031a7636d45be50978bda1f9c3f182a31d620fa2841c1d10ca9416e2f687e70746409e81389929ff317b43f383a30fc63acc1c08a3b15623b247fc8993204e) (q (ReplayFast.packedGroup 6 0x18141d890e5130a25fc45b88c718a20c6c1c483870fea02dc84c50e58c0618141d88df70fa617846218bd510b22e9c4a490e50fea264c4c888b7119243141c450e587621cfc15a8735070e1bc446588b7141d438e52689bf16520d6c3d883b112de25b463a8cb5119231446fb8f3d07121fdc2f086052189438605a831ea1bf136c24850dd8e6e2dba86dcfdf063d425e0e6831e8997103420783b10c061fc44308ba7106a2f5484b84cb0dbe191435950d98d5a097a86bc4db01ad43562bf8b28a1a729b42df8a48a19b071c5e650cb891615f2862d03f063620f404f887f023540f600180050ac53fce0148ff316ba2ad481e8d1986b60d4c1ac8d19170940f62ef8df7130a22dc1d885b50636283c5c280bf16d240f454b4ff380520e047be840b218a2a9c86390cb21a20ec47f987f71326264445b8c75063615d46fb4ff3876205bc1c488cb116e0c6c5078ff2a197431c55390cd21a229644e583b11c52432c3fa4e2987621cd43a182b516ae2d4c1c386911196233445b898b0632283c3e981c31c522d42866d0c7154e29644e58a15219a43461a9835920e9433e4c2897f116e241c4638389070e06cc358825f009a073408d80bb063d43361d890c91932432e4c98991116e31d44648fe9207e37dc1c485e5217e21e442850c98762215c42e887f219237dc3e985e50bce2144621d03f0506310c45950c9930a25fc45b88c7217e0e22863caa707622d641ad8bff12de25b463a88c918a21f4c1c387f50da21aac12987230d922d52862c3b10bbe37dc4bf88c718a20e241c387f50fee18142d98a9f130a0ec41a082b5116e0c6481f831b217e071c2b5887f120e2294861c6b104bd4306060831e80b7180c302805b0bbe37dc4c288b7076216d45148a6d174e21ec1a090bf9fd20c6c05d811aa17b2fe4482506d8c6e373a4e2c35b076225bc4b68c75196a23246fb87d320da0c647f4831b09fa071c05d856f10a2215441a88e710f2227c322811b04be0e2a014c381138a00a451f8acf217a421455e50bda0fe2b0a85dc639159142e6565872d158d42de5648727159542d63f387e50e2a2f7276fc63d0c7620c2014c9c5070200a45ad8a5b1dbe421458f4edf96ba2a9c52c8a151dbe2bd41d28353216a18244fb831b1fe72d4405f8ff31511248660b8b568c130d4c1d283fb0f8e22cc65a88c718a2237c1c483870fea1fdc21b816f056a14a409b885d107e2204490819b0b4a182285acb5920ef16e45854edf94b6273469c8b5103a23b7c69a8ff50da22d5431c864f126a22ec83b4edf8f8e2d641ad87b112da314420587f514b6273469d8ff519272d5c3938b548053324c0148b871dbe42c62db8a94a15f156c2ae8830a15740542558c02a14b1f1c34b868d16fe2dc4851c72d2117080461c506f837a09ca76fcab306821f1c55985b517063b7c58083fb074a3f9c4fb8b670f6a1a5c3468b7f1fe22dc27f3c8b3196a31446658ec916793b7e2da8fed17053b2645f8991066a27243fb49d5912e088a014cc93138a00a43e389d51ccb16dc54b49d58f8e1f245bd8ab514ee27a42da8b851fea2c0c1a989e914ee3fd458183f71cc900a60148ab50b6a2e144ea835306b234665818fed152d275655a85b5170a34647648a9713aa2c0c76cc3a521153b2668c8ab50b6a2e147f68b031ccb0e9481e87b516d227dc4598cb51782237c19989f3040241ba6cac559167d346655a85b5170a27544eec3f71605275653b89e91a7242b47f68d3516d22a5c3688bbb03a202fc5bd831d0c72354a014c02913a316d44d149a98116023c11549a38b662c524cec2af0572088a232c4650f2521de03880a3071101c619a8f391fce03aa035c87d10fe20d4452827d04bd016e2da8ab0805301c41a0807107023654014806b13a217fc30286030c021fc443b805b1c623a0c2e9405b8702016c3f383a3063222cc46389dc80b7016c7f685b71351016e8568d3b0b6e2eec5ee85f10e46016c3938b370be22f745dd8edf151d21de3f287e3214a0e8c1f08e3111662f745e088c7133a268c1c48387056a215c43b8335014616dc07549d193a239944e88f8d0da2264c6e588b7215527463f283a3063222cc6288f8c80d701c46ca802907023b2403585ff0c021fc468c89d1119623844ea87e7074627761c489d9822a174a315c62b086d27564ec86d10e460e042f885f313720e9421a8eb905c227544ee8ed917b9275666b8cbf13a934661c08ec90e461f943f183a31a7a17cc18c83e9116632d414d8295118e237c1c481151a321c8c76c8afd0e4e1b2457d4ed99ea210d4170805a9a331e8c06b852d0bb101ae1c08ec900e200a403589d113261fdc1fd89b90be6346476c8af69a331f9c1d18319117224cc03889d113261fdc1fd8d189b2311fc32a4d198da2195423f8aec937326e466b8bbb202d27466e588b706320e8c1d28d910fcd01ae1c087e507460c644598c511f2100a60e181d100d639943f287e307c238c45ee802913a2199c765868d13ba1cb44ea406b80d607441c090af0bfe3b2430289d91a313b2602a80571c620fa43f349d993b2428c38a8bdd1d91428e4ec8ec90be6335c8514d1983a2070c1c087e50fc634f42f983e921622bdc68c8660a1671cb457c50b18fca0a6c3f185f31c620e8c3f886010bfe07443918381216a32d446f8f51086a) (ReplayFast.packedGroup 6 0x1ec6bf8eb6a1c73e6c2eb50978002016c40e9097218f170457650978bda15943e39143225e1fdc08a8ba4875b0eb484b50a9967a169c58b50118a6a139a694d13d0bad28ae5158bffa26e173a4e8cb29123727445ac47cf8dee197a02dc91b15621f3c1a0805a938b21b4061405b96b20ec43e389c508162ca42ef8df712fe231c6288389070e1fd402d87f6938b2d646948ab092371f3c3e39011142a272c52c8aa706b6246c58f8bff218e103c20689c4923715941ad87c71235016e15a805aa023410c7df87cf0b6a1f1c808840b21c540463e78d298f8e102c84f85650f8e102c85447cf9a52264c65487cf20222a9a892c66520ab269436647cf9a5241543e7900593462ca23e7c993195240143e750558f8e0e0482a912d1a52264c65491471a52264c82a85ff116e0e048938fd7224a2a9282ad055228a2d2a8a7c89f04bd453634587090cc1452e5bb863916c939ce05a8e72a2930e947a85147a00a2aca8a2d055154a449e8938d28a0ab34a44c98ca920aa2acc8028b82a0ab1594694899311ee375445b80010bda4154558914315fe207c5be840b06820cd419980df162a15342d38b3b0b3215fc2be8499016a11d4262821d0639450e3e38353204541563e39054a24f264c65490049a5313348938aa716b20d6c7c685ff1a523f4420588bd8b2e037c45e83349a5317fc553835b1a522d6a8a0c5490dae1de289fc5d3227b44c42bf513b874636127c6c7c71f19449e3e391271f1944e689885d6a26f060c2eb5135833244ce42b8882a263053405580249a530e046945127899a1f1c1c09127225b2ac45c1840b225944be1d28f510712232446f512d9696180459d85ff0682449465a8ec8a25715343bc878105120b8a893c4cd0b7e449c58b51298816442a893c5bf0bfe0e048938aa51fae34a66949124a24f0d6c3d885ff070225bc65a8b09224b17b4759857d0afe174c2e780b5029a02ac097846f0a060c6c04180750746139c5dd87e8899b13345ac9077163d426618d8389070e02ec0b79098a24716dc58e511b8dfe1fa2797c3af1e5d444e27e8bd49acf228412f4cf18dfe199250bc3af1acd24ee01483868f9f16d455044cd93a224ea014c2530d9100060008ac1000200a41c08f7d15a228f44fc89af15862a648898a17132626446ea8c751192250c88d85e10bc6102c8908bd510a221e444f8cf1069a0cd419980e301c2441c0fc81fd07120e344168ba70f9e097c322873d099a1aca678c40b19e244861d987d305060e1a678ca7b0816178c2f08a3d135e214443c87b9067a0dd419a8ab9220e33c288fc40f081a2e9a88dcc75223544762d58abea2371ed43dc833d08160ccc1008ac7197e1a347ab8aca942f000401483811efa2b448898ac3142e188c7c651198dde260a88bc3fb2209285e561840b1f1a2ed46908a17157e31d468a8ec8a22b170c53d511380024446566910f958644362df8abaa21708045e2cbc50f61285e3ea87d107660ed450b51098a02035a882c3ab032e10da86bca3f0016003c006892a942f2b0c3008abf0c0618143688a3d13f226bc39190d7174e2f5437686e90dbe2b145658ac90d2e285a86bc7230e861cfc39a8ac715922b2c34886c70f3a34ac86b50f98b522cfa7f9c5df163934662da8b4a8003000455a8d191fe6000453a89e716ba00a41d883811efa43e484f9105116622ec5e088c713160e241c38df70fa60a0c2f0883d10fe0cd4883c16b0146046a882cb2d07023df484f83b1063644144c2897f1baa231c1c48f85013e030c4348879066a05ac08d51058762440e18d80b5220337dc87fc5db0afd43e60008b5d18862e1487c90fd9f0a2a5a87dc2ad045143e61fb8fed160541d62d38b3e988716fc58c40019fe60e040148f7d00022a9c205883306b60d4c1ac907516b120ce52c89cb142a0ec448d8b59188626144bf88b7118e314418d83890fea1fdc64c8139013e38a40b7883298870ec46fb87d309fa310c87b813d028e0e2418d88b7119543de2f4883d1231246e64d83b114b2272c6fb87d3123643ce0a390ef9a520c6a48dc4fd0bd2246c0298d29207d00067f9802907023df4205800121e643ba87ac00d122143ce19e8fd70f722ac2877c9ab14720ec484f90ef0fee264c4c888b718ea232418c831b1bee0e241c3827f035a027c2f0885510b220f444588a710fe075c08d8d7d21e301b412f50efa13e27d451c83b10c0a180c876898512fe22dc4638c5106360e241c387f5013e4262000c3811efa0d0400050d3863e027c061485b801a259a000d0eb0762427c8549027130a25fc45b88c718a2310418c903f0636283c1c4838719961fd43fb81c7013e0ad4302811b10fa21fc43688a50186097c39b86b1120e216c00090e714ba30f45305027876237dc2ed90ed204e1fda84fc3b1213d42a61d890ef076237dc2f090d321da1fdc4c98991116e37544648c41071242a486250ef930a25fc45b88c718a2310418c903f06360e241c38ccb0fea1fdc0e3809f056a181408d887d10fe21b445280c304be1ac4483885b0002439c2e18a6ca1db188c6fb50eb868243961d890e5213f3cf44c2897f116e231c84f50e5949a26fc1d890e50fee264c4c888b71baa31d446483351bee0e240b585e1218943965048a4d137e18048728b1b21d331d47644f339e7a335479950e78c06))))) (q (q (q (ReplayFast.packedGroup 6 0x237445b88c918a240fc18c8389070e1fdc64c87f5038e05bc15a8ba70e4e359a035c3ad00d6278455041a98b6e29e2035c3ad00d60ec43e5805b0f8e00041c0840b03522abc41083eb153a20bc3fb8ccb0bfe2a8c2cb80df067e0cd47468bc10c4e237421b482f90422a745528565135a28ec1d887c71326264481188b718ea232419e83551bee1f4c1c4838714f2176c368811504a615fc2be87bb016a03443cc831f03860a9403185030bad06a63e389f5135628e479987f7199632643fa85ff0c0a2a8c39a872d0b2a165c4308aab0956037c44980b1122206a4103833b105e31d445f4f33935628e41d88993132222dc63a88c91bee3cf43e98389070e44842ed85e10daa1b8c42a883d10b2222c43f88a71e66046c001809f03ae0c7a799c06d04be15fc0d690e09183153454f43ad80d60ec402d87c700020eb420588c110423ccc2ef8df7130a25fc4c58dd5118e314442383890fee32643fa816f2182229404789f314893cce3e38aef06a64392460c7c707623ccc46086050c06180485285df1bee26144bf8c751baa31443fa90c1114a29441a08ec8a18300bc018833a914b25fc4638387056a0e244c288b7114a01cc42b8ba7114e21fc867855d215e046c0e390c0a14b1f1c87548c187621f1c3fb89931322265c45b8c75119224a44528df71e7a1f4c1c48387224223042f085df1fe61b441298855164e21b436a86e3164a2c845e786cd09b6409c0e190d2a04f123c3324f338f8e0ec485287f71e66177c84f8cd599aa37da799c359204e1f1c79989bf1412439a852c359204e3ccc1d88993132222dc63a88c9114a427c619903f1bee1f4c1c48387164e071c2f086d510b2431445390f0a13f0d646ac508f99aa0c6a813c5b7149931ee50485b31409230652685df21490eb603583b10f96016c3e380010aca0eb441388c10c0a102c63d8341213e409c4c2897f116e231c18d908f071131ee3e38359204e1f1c1ac8f33076226144c588b7108e22948828a451402439a460c56507621f1c20587f7132626448a188b718ea37dc2ed90270afe0cf405a831f03a21eec34b8af689971d0424e88c119c50eb602d806b00020eb4300860507621f1c265840b068243b484f898512fe22dc6ea88c706360cd41c4809f01d631ec883512d85ba1bac3bd48a5803a007c18f464b8dd21de2265c60510420ec43e383591e66192c26590ed130a25fc45b88c7063630cc81f8389070e02dc0e3811b10fe229462887f50e6a1c9c12f44cb86b21f1c79983b10c4637dc4c2898712fe22dc7298947118e310418d8c33207e02dc0e384cb224f170450244cb8fe2103430287c71292132c881c08f0f014296048808d0c693f1658485a7165d18b62d58b2e875b016c000882100d60ec43e390a51f1a264c4c88995116e374463a88c91ca637dc79e87d30bb617841d687c707621f4c37586d50da237dc2f085db1e7a102c81383870afe02d418f82210bb615fc05a831f038e007c7e2862d0f013f1612987230e6a097c45388590d9229924a4c0911f890eb64ed8a6915220dd42bf80b5075a0c6c18f8859043607444a48b630de2364c3dd868d16d942fe2d38a48a157169c58650a580d60ec41ac8f8d1326264445b8c752205426605a90fe93731a343dd464b8b822c4a035c05b0f8e00040358ab3147227d440e8a9d07f60e944dc8aa10c9617fc30186011546165c06f833f1d920cd465a88c9118a3fa484c89990fe93b661aa8ed88c97207454e89f5135628e419f864aa12f043c08881530349192e1d287c707f61fdc4c888c9070e26644238993116e0c64457827f0c9526e60358ab3070226e42ff8601154a2a8c2f685970ba615fc0bf80af2262034409749b980d6000402d8ab3103a2a741fd87c70fee1f1c2b2833f204501ae02d8001137201ac16a8b2a9fcf1534396877885ab16cc58b406b903a206c7f3899313222664464884700d639cc816406b916e1f1c5938a2513b62bf41fd83a506a622bc21a831b06320e241c3903f05aa027c0e3806b217d3f9e3e38fe7212e181481683fb074a0d4c17087f5086a1cd439388e111be22dc464903f06360c641c48387013e04e40e38c34a12f1f1c3fb83fb205b2bbc7fcc5b315d93f9e3e38b27144a29a457e83fb074a0d4c3fb8ccb0fea326459c8ec9196a23247f490989d6715343c04d858d1a42aa6bfc6c70fb6173a4dcc9b9169a016c000881b1b0a26644238b491afe39ce1fd8db1874a40b26c2c00100b6206c3e38b491b0a0fec1d2835305c21fdc21a85ff1fa223842cb8dd501be0cd26c2c00100b635fe40e8af297130fec3fb49b980b61594000840b13722e244c99143116e37545809093152a0dd41a0833501be1eec02290a5021e39cc5b34b8993c629c451685650f8e1fdc66587f5193217fc3028b3d0b2e037c8498a9506820cd47648fe71782232481f88dd1ff22c04410837516fe1eec39a8727214a2e9c5b388a103a2414418e863d1dbe097c04f838c9373102c02d85650f8e000440e881b0bda26e43fa8993132a450c45b8dd51ca62bf42bf80b506820ccc18e831b04320e8c6c2877a937317b4000805b103a15943e383810e46425c5c48993228622dc5238a7f068215fc05a80d1063626e46d84b898bda3acc3fb85ff0b9e174c2bf857d0a0611bc89880d101922e2409780570106) (ReplayFast.packedGroup 6 0x193466c87d10fa61fd4145847d029245b48b2cbd522c945b639686e3056e0ab4666916b926e1dea8b4c8171fd9459e0bf80f0a2cb14948b1c175174d458605b831aa2bf0eec1aa8f4497a318fc5e8515d801a003c01b515b8e921a028acc5990a7633aa8abc53d19d5455623a857c9c871234721515385f61e8a8a8cfdf0639451e0d6827f04bd45168728986835f06bc0eb4c6398c625fa899c7c71196264c89951438dc61e0a89bc6e30ef144ce1c386ab0fe944be43c9106a20723344c54d5986aa3562686cd0d168943fe23684909c8f074472350fd8fe636d43968b6aa1e335d4876ccdf1b6943ae2d18aa0a1cf24cc48250e59ca61de2870c1d1044d437e0489102a1b31f1c20690d38e6a1fd2640c7131901433e23f8d74a19326a40e88a5ca18b1714547504792ae1de2673c84b007d310e115822705560b9a5efc63f0f2526c624086e5210517461ad835315fd0c1e2d18aee843f0e94823421d93ee2d0a10dcfdb0f6100061c08001043a2b4454c8ac30f8e0c1c621821f10422ae41fd821b0bfe18045608abf0ba2322c63a89b08ba3176c2ef8abd0afe165c2be8595015244fc07780d1020604bc6bf85d10a6a33aa4d8c3471d91086e4108ab907f60eac3e38ac315321fdc4c989911332372c6e88c75108e322c3e985db0bbe1b4455e8ac105ae15f423a89b119ce35fc56387bb0d2e086c56249b194f6176c2bf80d1019215f41fd8a3f13622b0c3918ce71afe2b1c39b8ac9174224ac36486c704ce2f7a6bfc6910f75339e19e8a2b8c5e10da16bc35f222d086e31b8c470cde086410d8434843f0c1c10e8ad10f8e28f44fc89af15862a645658a2b0bfe18143018601157e2aec2a6840b05ae21748608985130e25fc63a8dd51ca631443fa87230e4e1cb45648ac70b8229ec76485950b2e12ac25680df01de03b419d90d71256087c1368ce70f050b5e39a82d71afd430683990a510a2178437487d0a14b178c1da87d49457000418387cb104e08745658c4315a21f1c5618a991576153485287f7132626546ea8dd11ca628ac3bc86e3158a170453d83750b4e2afc3dd868d158e080433984990b323d8e06f833a94571f1c56587f7132231d45618abb0f960e0439187270e5a2b2456385c114f60dd42d98abd0f761a347ab8f630bb615fc2be80c91eb2437c51550a5843a102c5685073876640fe37587d29b3733343718d9b18510c1e10e8ad10f8e2b0c54c800107022b3c621881d10362ae456583fb05c240fc2ff860115822aec2a683071aff39543fa430790362b2c55f881d15a21c8c3938ac91afe138427185c114f6109c2cb80b101de24ac86b81c1037e0b44364829d060d40fe54c8ab915860d1c81f505d8b4e2afa81fc3fb0f8e1fdc4cc8847132a394c54c82e1147a27e44d7843508720ea41d38193157615346cb87810da21c8c39a87270e5a1ccc5648ac7174e1b245ea89a50dca2b14811c68d0cc13fa61af819708713e4e2da8abc9e67190c0fd866e9c5315f46fec46f1acf140c2484c43843a44424f4c5d3075b44c42c1421d8002016c10e83ac91ef11fc58c421d956a0d0410e48338b662d72262cdfd0c69087655a8609170a0ec41c08f7d16ba08745b48a2f03a2283c5c088b911762084499898b1bee1f4c7c986d121fa2d742ef8b2d0bb627a487f857d019211d46238b730e922e8436481c11445087655a8609170a0ec41c08f7d14ee2d744f4821d116622ec5e0898b1bee1f4c2ed8b4f0bbe1b445968b190b4e15fc2e08b3f0afa2a5c245848d019203444b2806303c6198434b868d17022dcc36a8b7b04ce1b3427084b104023c942cc421d96ba359c1d8831b016a30cc55a8b5d163220cc2ff86290c46169c2c08df7167e11d44c285971baa23dc2ca80df09320cdc10e84c490672ad461983b1063602d40228833160643fc6fb8985131637544238c4307ee4172419c609170a0ec418d80b516322d744108b810a9a170487f8a971bee0dd40898989031a24a431a43ad80b62d740008b87075a20ca6f9c5ed0af90eb61d68d67965a16cc58c43ad956a2074581881b17020b841d283ad196a237c4f943ad956a20745818353074a0eb418d4c4393e62ad25edc1150715284e05a858293c30274075483380b620cc5c248a583862f6a419c05b0c13310c5ae43ad816a42045a7406b81a215fa02dc0010f8e016c0358a151396296455383ad16b60ec4452882115ea0fec1a98833163e27843fb8c990fea38a46f98609130a25fc4c588b7118e211c7f48389086e05bc0cdd133033518263e38a5906a60ec450a87d30da218244fb8c3316a2070c80549e186a60ec44c98991133222dc63a88c9108e3fa46fb8389086e17940b190c490670d4c1fd8832914b01ac000805b075a2d6c1d88aa714b228543e38b570816278458f8d670fee32643fa8a1312fe231c1c4816f1149284e3938b550e460ec43e387d30da21b8c5a886c920e6284a6f9c3b106b2427c45988c7071205bc8644d67963e0ec452c89cb1326264445b8c75119237dc3e98389070e44842f285e70da21b543718253168220f442c8b5516a221fc4538bcf0d9a136c81381c3063e02ec2b7811b120e01b40d9c1b321b127861a088338aca1f1c41949ad916e0c6a417c5bb16150eb65538a59142a1f1c1c0881d10362bd45ab83fb074a0d4c6f988e111be)) (q (ReplayFast.packedGroup 6 0xac22d88db24f2309c938807b0fca3204289871b05420cb40d180d3196e3ea45c7402b937a0f7c46d9279184e258493b83f524e2005c015803500320cf41b4836506ce259c488891f0fca1b44640926f1226259420d890f0f9218e43d8896f12ea25b449787931ca62f04327864d08c60ccc19a8219039207f407180a50ef620d43948860a4f70f7c0ab87e6a4ef0f7c229845706ce49dc93cd0ad121949de4de807b034549d60a98456a4e7055c0d15271937a236c69d890ca3c70d1484e51638a3a458a8f0c9bd24de499c03d8309121e102c8f1812f23c2141c2eb890ca3c726f493783e70fce0c24487840b0fda499c4b086d1007201f4011807f24e2005c3b78edb0e4e288c74289151326265431f8c8f1952394c48887b10ef607ac8f15271937a00e43c8881f0f0e1a044b989150696328c6b6526fa4ce144c184890f081649bc8f0c9bd0fda258401c807d004601fc46d8c8119ae018c48980170ede0a8414e86390e4e288c74289151326323c654891123c21ec2937c5f3121949b6391872d14462452935c54d1d8d499e4de870711b62eec1f39267064a49ac3f38bdd121949ae4de87db12d23ea42bf897d0b3e25ea933c9bd11b62eec4b49267019e035448f92698b6e25ea933c9bd006e008c7d4810f24cb25444be85af123d498e4de8fa91eb549860d88206979b0eec3ec454f890211ec2a746838e921a0a4c1cc2913062f3292fc1ff133a19ba92ec1cf179b07245e64cd599aa30ca92dc75f239549663ad8806a4af1f4c3d4864ea4ab183c2cb525389621672928c74b100d493e22f8016a49b115422887991045492e39b8e84a49311dc31d8650a48f0b4c21a52458b9e490e29f86c6a4831d84308880c82d3059c0b487f6a47f20343c48808a47b24dc3c0523b85c20eec7765239886a48de3e9923598ea237a919c7c30fa548c63e087d4a45b0adc916522f83560c62916c2ab086948ae2ae8792a45302745e652278b6e247a5efc7c117bd489640d8cbea4470b84759503b876e40ea910c3b70632487e1428434a43b177c6fb521b8d261a0290cc88b03ad485e292866ca42b237c63a8d5aa427224c103521184de1b3a907c2cf085948361dd8401067e264c4cc920b916e3754423831906660864904c3bb086903a619f83ff01d20cd27eec3b91fb9359619f83f71ac9481e3938e84a40b044c0bcc17901e947268e487f6a4071ee43da869b06f1480637187d8a3ff074474b51fda11e1f4a8fdc2110d1147e639e885ca3ef207c3f251f588260cd40b987f6a3e71bb484184fb0fa140fe1e0903ea3e3104c0718334a3df0f1c41e88d2a3db17943e851eb88c2133a8f4c8c5066d0f1641e88d3078943063e190c0a3cf0dd40844c8f84020d3c64787b0a3cb173c48651e385a6478619e8246915f0b0c18043f987f222ba8efc7c7081e3cd266dc73319b5477678d87808c0f1ccc30387f8828310e40a08434a3b71ccc30187f2a3b3072c85751d7872609ca8eac2d91e721dea8e9c72305a1474610691cf85e20b428e6c4111e721fd28e5c26f0d91472664c8838a38f10041994e4b8f8e392a8e2c7bf1ab5470e0e88dad9b5a1ec28e0c18903060e828dfc185021146f643d9106a377418444381d4a37319fc8dbc6850eaa08428dac0ef034946ce31d863d105946c61268251057e0c0a8d7c2e1040245ac33751ad86ee1ee2768c2e1044527362ab8083096127063df872d1dd926f64de8ed1138216cc4e64e33840238ca4f9c2e113e546ae0e891a985c2469e7a288e108694696089810f02f206928d1c5ed1219468640b8972a33f106c40b8808a33b1b8c00b519b91ce25fa8ccc1a502ee464c2e951978eba3ec28cac5370bad464e0be81a4a323074c6d5518f8e061c04031518d80be017438f44a18942128c5d5518b87ca0f9c0314c2d8fca1f8c1f283e7185934763f287e30cc2057468e518987ae0f646a880630a221f8a8c3d0850bda1f9c3f183d707b214440315185824a175a8c1c5af152d46064c2917f9b9619328bec9390cdd235e31b8ded1d72080449683bb185e2f043378337066605c446b517b87563fc28bcc779189a1ec28bbc2b1036209728bac1eb0cc145ce1dd835322df07447a25155a2aa19328b6c0ad061e00ea8b2c6390e4e1934873cdbd1d2324bc4ab4d9b89ee43da66cc4ef09052f2e873864c92171f0c478c26b15b9162652d800d001625a22a7c1cb179513d61e086ef0fa512de31e879288bf1efc37186370e5a33643f9845f0cda33f474889391ba2008427d892f18ea256461487d321be1de40a4828b00a6147c312890b097e153a22fc72d0f7e33643f986370dc612dc29284f512b2255c6e58c750c9a1f4422f8d9b11e216242524d9b89f623ac2b98482921300cc8b244f58f7e1cb466c87f30a4a12dc01987f522da05d431b86e321be1de442e883f121223d427a864d1266261c3e884f70c4a153a27ac52508be13d425286010a9d336639686370f7e1b8c4c98991132a372c6e88c751ca630a43268cd9199a366c3e887d321be1dec14581ab09f60aac0a48bd510b222b444682e31ea6075225bc72d0c6e1efc371916f0fe6264c4ca8dcb1ca612dc326516f8e5a18dc371916f21be25646e584b90c9945be39686e322de45c625e8778a2df00cc39686370f7e1b8c4ac895712aa372c63a8c511852) (ReplayFast.packedGroup 6 0x3a9c751863108713c0e7818dbca64b01d403b807914e63b344528a3b263a28fc4d087bf08024c2c36384e31b012686539864700ae0164390871f114a28ec52d84010f7e4c2c03a807700f23b3432380591c62292c2d98a4f134227ea98ec34703a20eec7128f529d0734142ff8e82a6171c8c3a487f514c6264c770c63704023b824d0ce3100aa004c27185cf0d9e175c1cf8f9a914b191c04c8097012601dc02b8059261629ac98e8723134229bc34e87a50f42206c368871f14e6229451f836d049e4c949468214914b100445289851ea54c9604b809304a206dc12749a194b616a452d930b14d64c74391834b0f6225b46288bc112de24bc20089eb01122684420932514c618dc3a087430e6e299c525932b14e61efc6c78f371a0a217431583bd077e2142995c07500ee01e476686f90d8e1b2427193290ba617fc68287c7148609c418888daa65301d402a9329002209c4097532980ee015c46d812d04e54c9e23884b0a64b1a4c34081f7238d4c7698e8a6f06964c8e651840100ee01d403c8f170ff23a1453985ff14ce3b346e192ff8b9e174c27192fea63b4c2c53584011c624c7474287f514ce1efc539881b26431be43f1531da61629ac34e84011326229462c8a3e914b375445b8e31012e024c19f9287263a07dc527824b114a15fa98ecdd5116e025c049833f250e07dc125824f03860ddc6ef8a36a6174c2c7044e759cea29ba985c77514b610c43f68647012e0254049807700ae01e4718931d149e4c8451b837702264c2c6818c59104e1a545258a630ee21cb431b92df0da21b4c53386c90fd20cac1ea906f048d4c86323931d149e16dc52d531f8e6a1e0298eca5b1496468c71fce31012e024c03b805700b215f42bf8491002a11b42cc8e2b1c7e1eec013931b8d2a4c6610a8246a62f050c21b5315816a0c6c0698a3e9eb3122c7ac53138ee21b22988c3bf261f179c3ea530da41a3412985c09501260154089811101520372616c2d918594c2632f8665047e1a926f4c099012e1d446f453078d1a1eda982c73508223c5a981c7431e2d33fe01e835f19fd3a0e2e983091d054c063df87f2a5ff02cc741830f11b54bf63e183ab0fa5147628e85290ef14bee2008beea5f3138c2e74df19be210d297bc28908691dde36887770fd20e8c21a52f589621652979c6d90c9d4bc69668a6ea5df16fc53752ed87760c6a6abc6e31aad4b2e2ff92caa5d72fe44ca8ea8a5d348d421b52e78bbe38e2972c5b314b54b8e09685d6a5c331942ef895718ea38e296fc54d08fe1de4748864ca5bb374c3fa4d5d8132025c36886d91ab94b6e2be92d98b66293a96bc36d0d414b5622c841b07e14b4e0df8210a5a302540498075259f044c08880a901e94b362df8a5aa597173c76652c981a615fa963c4710d8d4b16539845f14d54b0e38084890d8e14f423952c185fa1e7a945c68f25154afe1f18bbaa57b07446a989f6a5771b4c3594d679742359a95ccaeb19422b8a95bc01301b14ad613886cc87a70f441e98062a56710843b1880ca5630ab486952af8d2a3162956c7d10faa1ba41da8850a55704940af52a9859e10bc041876ea54f144c0ae8062a54b0f5c3f252a38fce1f8c1ec8cd6a5432eec1f387e6a53f1a4c94ec20d0d01363e3768d8ea537185c94cc41f10114a5e40992958ece10744035293830e03c2948c81f05fa1e9a315c62b0c461f52315c98b108e18aa947c30b061a49b2157c7f5193205a41578ba6a51b0c341858a2306123ec4283846f08e219fc34482111c9a4a2e34987209aeb008400f86548de3014c4a586f098031ec46008d749a47102c5da83330e46348a8cad1950ba54a2651b800d001e002c48f5287867e0cca942c15900494a0e3928ac8a5032ce456c8db115e149fe93c8333066a08040728a8ca4fb2a645638acb15723fc455b527997c22cd28f2c5d71d9930b616f8bd6937b26f46165187937a461a8c4c9bd2311462e4de918aa2bb26f48ae4c81937a32028c7c9bd231d309e4de8c269fef26f47fb4d1d937a34728b6c9bd22d942d64de90b49feb26f47fa4d35937a34d2850c9bd21413eee4de8fba9a8f26f46a34fb7937a3eda03ec9bd00f93e064de8f809f6b26f47da4a03937a280a03dc9bd00f500de4de803680ff26f403f4039937a00e201dc9bd0075288e4de8a22996326f46584d51937a354238cc9bd0e313d064de8f4099af26f466b4d39937a34e2630c9bd18c134ee4de8d3a97bb26f45ee4c23937a308a5f4c9bd17d1018e4de8062977726f45dd4be7937a2f9a8d1c5a714a53ea60ae81510741235e1a088d69e3b31d43c987d11e7a118c2f085df1e3924367d491a3121a15f47d5c51109213ea64de91a3121a01fc37f871309ce47944de807f121a1bfc38984e711b632048d18fa90afe05342eb8faaa4db26f47d4490da34649b448652778a0613928ebc29523ad49b64de807b0fd249b43f19271101e49ba938c9bd00f601fc7d48620a4df498c4b3526d8ba630340e4c14f025d038e13c82a4805700ac40e896712d20f7c0e480e2a4cf0a4c13951e1937a49b20e4c02b1026259440e91e112cd038e3f4890d0bda16d44bd402b937a49c41ef807d0056038c1b28301053a1f92071c9bd005649c41ef807d11b633943f29267053a144c18080630e36056c0f5832c80570f7c3f389bd07be))) (q (q (ReplayFast.packedGroup 6 0x6ec0f788db06e60c441f889fa94c740549658a62a64b296c0448a5f25b6122c96c4e4f8112297c04c80971c9d37a697891691bd228da991c817196d4c7e958931e934301dc03c87710d92268436352cb8c7e29ac392807700ea01e453b87c50ef2255c4aa894318a21acc6da84c725954c7640787b4a63715343928e011ea94b6e52d92db23454c563008db4a5ff022452f86d10dfe4bfa985c08914be1b4438492fea5cb1c943bc4c89807a32246ef52db94b6161c42092da949f4b9452752ff812629ca96ac697186d4b463df8d089cbf1f0c1d891fc9c0f02fc1a1831a9bcf0eac4f940939bce296c7038a6f1496024c72f92c58112297c92bc69b1bfd40a61dd8401184a3412741c60319c52e7e2578b9e9ceb3a9c704c5db0af938161d887d29bff0ddc3dd4a539c62296c2ff860114a615fc3dd8e2b0b2d357620092868127296c0498e0514dd290e0fb8c66864f47a449f409394b6292c51d8e5f1c62022452f807700ea01e470b90d7012629ac34b8ead14ee22945238f5307760d4c1938984914b2084814409380f201dc03a8e1721ae022452f8a4b1c62296c04a80930a9a2294523916906ea29dc08880df0f761a34531872d0ef225646ea83411b9122961dd83531d462564193c8b7258902267048e31011229dc4528e75064e290c36887e914e61b8c6ae881514d5290e452830b1cea0ca496a8a3b0612290c0448a771c1237fc51b8d03101e205440b8a7314d6291c1d592fd246a27ca73acdff146e3824452836f1ce922960448a771c1237fc51b8e83101e22947f68a46914b3a0c7048e31011229dc40787e707461f8c368807900ee01d486b864700ae015402c8431067e0fa4187838f004e4b5451d8eb914c6229492c871a9d0738240448a7714e63a0c40a881714d6291c37192569d0729cc7048dff146e022453b8d5d24ae291c1ba8e82a4af01e403b807521ae191c02b833f07764b44521830f004e4b5451d81d1063222e445b8933130a495a96ace091bfe28dc04b809300ee0ddc98d8250a5a30eec19f8e091bfe28dc04b809300ee4bf44c288b713ee0c6451d81c306ee09441238695037e0852962d3150afd454613886c8a2771ea43264d31926634c2741c097012a015c02a92d508b539d604a8093022535760448a770dc6357453548d78dc6235a71fc43708760ab41724e1b8e96206470cc41b100d383e1b687b89bf7204c6724deb88fe177c6ab4de98b82296a452c8151bd118f631e81ab0c9d02264528a6f14b602247074de18e863c5c15b88d0811337ac4b68bc112de32d403c807700ea378486b88a514de02245238a5b0b6a38c45278e191bf60dc451d81d122a137ee04b80950126044408980df262a386c19a4deb914a29bc52d85b50f6238645274de1914a29bc0448a471bc2293c52d80950126170c6fd4de1914a39d24fdc42f08a122966f08a4f1c620224523864700aa01646f589fb0afe39a440e8e8314e600944528e3f0b0e0dd49684e3f80f201dc03a90d70c8e38c4529857f0afa02d423a8e3f147607448418f0386824192741ca4b14b637845278e171cbf170451b4c6d98da0cda6f5cde1149e0224523864714c637ac72f4e699fda32dc01249fb802627ea72fce3100aa01642bf857d1fda32dc2488e1d802600926f5c089148e207441092c49b873fb40784c979ba61fe25f1ce150fe92f1634e87ba947f177c75349a180ee01d403c85ff1d9a26842e949eb850e0b924d0c4e32651234631b866e914b1b8c53586911cbd210e1b087b08113229451d834713420f245318089264629ba318c6e710a10f261a38637040219bc0e7c93f118a471a044c631244a29ac4d088a51476296c170808911c6394c42187808113229451d82e1134218c46e187cb068e100452d89eb0112050421c843503260e8c3f486d10ef63c0c4ac89550f521f1c6e58dd518a2193c8e38cdb039e07440fe83c911a22e9a4d0c631114a28ec1a389a1132632a43d88a6f178a28fc5314bc58e5a29ac40d8e68947f18c452d88a514760d1c4d0899319521ec45378999108e265472987231b8610046f58a6b05c21ddc64b49a18c62370c03b807500f23b344d087a90c72341453385ff25fd26864d08a630c621c8c6e18bc51bd629ac3938a6717c628fc3e38e1c97c718c46e188a5147601dc3f6807500f2435c00081d114863a0c5f186c89d0728ec6f58a6b05c2296c368864f125e255c64bcd9714952f163188dc3114a28ec1a3840108621fb453787b112f2211c5e28a6b10520b8464b8434978b229451d83470c62370c03b807500f22f1486b81d1238644ec8f14bc5947e1f1c3e28a4314ce0f5437c87e8947f01d403b80791d063b324d0c631114a28ec1a384010e5a08045358e6910362f145374631914a28ec1a3840114b610c43f68099012e01dc03a807914e61efc4d086310dc61b645358a6726161e843d188251c621a445318201147e264c6848d051d9a294c2ff85cf264e165251fcdd5238d18c64d08a730f7e229451d840108624c7451f863114ce373453593250fea264463a87d307563872992c7ed0132025c39187370f421e8c5318691104937363938f028c6301d403b807914b629cc76689a10f7e229451d834708024c945358e311e061c8c6e686c909c64ca43188ba51a0918c61708991132a266463a8e53108e) (ReplayFast.packedGroup 6 0x3401d8686a71b01542f785eb00c54e2e069938982ae15fa9c3c855022e2182979c63925e54e1614f8026a7070d548b0485b80aa003c42d4ebd80aa18443098ebca70301546a8871ca6ff2e042008afca6fb2f0419b537b84022d4a9bcc2e1045222644708de6a29f0d2c8a787b0a6ef37e45fd833487a701541e9537585460a841965373a22e4dc691a92fca6df033c1b38f74a6db177c755536b80aa2eec36450f580aa003c87a53698bbe2a9a9b3c6d5228a38e29b2c53926c7176462585cf24bf054492e4cb9815203c2219c341040218dc0e88651125a24d46178bc1113a22ec468867106660cdc92f822306320c742938171050e10cc0a2885d19714d86342867f26bf0b34108535d8ff24d6e6e988d0992f1cb464b8ccca6b317ac2eb535788021fe29aacb4f0f7e2d329a5cb7f0f7e2e0268cc3091a324a849a58adaa6a71b3436382c904e54d362db8a7c9fd70154006800b001e243a68cc05525424d2c9a683e51aa22c745a08d1900aa4a849a58feb269a05743f083df231614149a88b4915e60e8c363875b168a3fc47078aa4a6a301543a58fb4a69f0b1c139534d80aa4a849a58c27168217dc58e85b516961ee41b79068a69701542f885f32316309a950c05525421f8a7fac055103a3fd277cc3731df14d2629a847109c94d1e00a84df04e94d1634a8680a6870c44187892aa6831d9c406525d82fe497299dc1892675246634586808bd318e46be86d91d561cfc3278d8f02920a2c41e8bd512322e9c30285e8a67f43c4564533d8e6e2b2299dc1810ba5223e4478886a673080410181d4a66f18fc359483b83aa20ec446514f92f2211c4b68bc112de232463a87c30756322c97e8a6706660e241c384fd027a1b54428922d0362453a99ac757100914b62969108a66726445da533188160cea709c7bf1c254cbe0008ab6a65b1efc7538d0f1a094cae22f8acaa6530a4417f532783262522992ce4b1a1e4bf2985c47f19f94bfe3e08e111d554bee39b8cfca5e34bf4977cd0f14ed4b6e39b83c8a5b31efc6824f958c723e52966c49f19f94b2e28284e69b0f0cfc6c3519ba3361f42962cadf03a22a6a961cab9156e0eac93e52bb830a109294fc5d90b9e0544097528380ba17f2933cae50dc62b7a92ec0af025d407602a8809203a20128f2cab914f62adc8ebc34907ee44127b4cf691691457602a800b22b9470e31b864ca3572d4c2db8a8ca3472b2c9418ac6a3233fcc5a0516787da17642e781510a1e17f210fc9f71976087a8b2c41f08462c041d28ae8a2c7185489ac761100944863b18806a14b0b3c3b650a180aa0034007800b12d541ce9708b60a0df1b443638f6ca0770b04127501d830a125a760cb3315e22ce455183bb0dc63b027e9c2cd00ed3ece2db8a8480ef015403b4f979fe61f4276ec3151c2d394610b8e029c9f1b4c8b2405b862a016a721c34925f538c63548f969c571b748c8476b80aa053403147698ed202143b54e17842e0002702c3532355380e3f680009bd3007c92e454f803e153a250c0330941368618a80009b031f0c890405b8fda016a6bcc7c52039134626892c29ad30d6c8e14cd9811a44d263cc9d318f133061c08fd2971318e495d4a778f8e2e22539c353207529be3e190a494d71c2c7214a678f8641ca531c53f1f65297e31f8da094b71f0c7024a538eaa4a7a527c09122c5292e3e38edc948f1d6c3444a3b88c233620d9c283036528de162906e934314d499348db8382475a0dcc1b924cd02660579166812b0154006800b001e2452049c055001a002c007897281130154005800f001a288a03cc055198101de00690a080ab01545254075879e1f9a02cc40b066501569668a6f00aa4c2c0448a5f0d2e19840e1805914e60254523807700ea01e40498993116e026486b88418776025a04cca5b25b24b345378e171c05025e19f83188127016453992cd14de01549858e4f102a29dc3df80970132022452f86970f421c8c04a8d1b148d016602a808914be296c72892ee80af1004100928680ab016404a8a530126293c6b487e310521fa40448a5f25b6122c04a8a5b00ae01542e0857f146e032470b88db061e0fa2049c08914be293c02c8a7714a6296c04a8a4714d601dc03a807914e6209c3df809314ce16fc2e085a714de28dc4208c3d1c2e4b1420089a121ae28ec90687f680b3294c96d807700ea015c03c805914c6299c7188d79091e005423786cd04e60e7c8f24d798112297c96d848b14a64b345378a6314ce35e403c8ceb14b6468c718807900b215fc2cc8595015a38ac30688db0f721ff47b34d79a5b601dc02b875b17423602531ca6b14a6024c53992f11c6235e2529ca5b25de4bfc533805700b21c743688a5b14d6153496d808914be01dc03c8e311bd2203c3b78a6300ae016497f871d1bd2203c53b8a6b0112297c96d92ff14ce1f1432b86d114b602545238a531a0a2654729905694c7123c2368a629bd3022452f92db0cae1ed204ad2db0112297c02b805925e2025498592ff0cae1c7440e87b4812b4bc40448a5f0132025c04a869710421e9a04ad2f11c6229ac04a8a67012627ec53940938daa024a04ad3251bd201dc02b8079012a1dc46c0c6c90382236c1888272812b4c946f4808914be4bc434686611c6202544fdc81d0fc5025604b809500ee01d402b80551b02)) (q (ReplayFast.packedGroup 6 0x448ca94cd825e05342bf54cb926e3192a64cac7157e2b247aa8abaa97f06fc3445471802a51c432d94bf09a6409aa63c10f0222054c06e54c58c7e19baa61cb5315c22be45639149151953065728afd15962d5c76c8a90a6f74dec55354bf861e02140418bb7085d52f600094bb95aa2b64a5cc5af14f952de5928e61164552d663087e8a96719343e89459a8b22c82a58c7e908821f8aa57cab516f62e1c5b48b3f16e62a5c718820101ca0d349be892ca95b372c6e894a9295751b4a5354a996c22ccc5af8b0d093e297aa53c6511c622b240e88aaca94b2c6459f85a716b9528e5bb8b651f2a2e0aa50c7bf0f8a2de2222c44508861e8aa4fcb7716ca2dbc5c1924b19be38c2a4ed49b1e2d437686e8b76a9372d8439b8b5ea9332e14a4bd43b1659525659e85a916b5524e1008e60a92351ec58b548fa8da3db4a3592fb291643f44c98dcb1ba219345b0948d96662d7c7aa8b0ca9172d7458c8b7b16e63e647488c64a5f73db45c08b6d16ea2d8c59c947325f552265b38a2d14e22dc45598433159d521e5c38b3d0c022d6aa42d48308be5176a2e8b32a9072d4c3008b34a90329d45188ab516d22dcc46b8ad0a8ff2e0459c860116ad460e8c18b3ea8fb2dcc57c8b53166a2aac5b58a8d262a40c49d2547b967a169c5ad547997022db47308b74a8ef2c5c59e85af152951d67d38a8ea8e72db424f8b12a307460c58c5471802a124aa37c7c51cc151b675d8b610c7e2d7aa35c7bf0f822deaa34cb3b0c022d6287ccb5d21f22e12a33c7f728cb337c326546396722df42d48b56a8c31fa43f183cf1051517e2db8a8aa8bb18045a8545b8c162e3aa2cc5df16a1515e5bf8b8716f243c45b3545596422cb459290f1164d514e7238aa09f673ecca298ef19de22a0aa29c59f0b4a2a227d9cb311f662c6aa28c3572215513e5668acb15922b145c98c00a89b1424247544b80fe216c01d80370b3216b44be5449861244c2a23c7bf0ef61de43e98ea70a92052414390f6a49f493c489544580c6136c7da544382fe02bc07a544182262f94022543f83a20d4c113543d91a2313c3d8543b8b6a2d72a1cc40708122e9aa1bc1eb06ca0cb2a1ac943127150ce0ff94318e7619ba9f7c00d27dd50be1f287110fc950b68ca8eb70bad50ae2f690850fc61bfc640814f02b250a68ca85d71d6e160aa13c74d0e9e4572a12c7a30f3a0af4148869905fd508e1ab8c9b17655086185830d00754d9e2a69366a7f3082c9fc541f8cfe1a243478210a83b1a3c0ef8c02a8372e5c069857f0a1e35448c5941983ce0cb2a0bc0ef22b94c9e9938438a82b1a3c34054138c2e185403b54118daa48ea873ce470da6439aa07d2351b6150361d88a5b2817440c1c4540987623ca2a03c043048d50162c08c9f0049486e3a8921aa807138c3635401895600ea9ffd3f7006d4ff62de85b915014fee1dd8436a7f31a3c34253f789561a229fac2fb1f7a115a9f9c3a515d54fc616087a2a7df002c0078964a7db1d7c3ae915ca7d71d4c3aa915ca7d31e943ce829d05fd4f9e4458854a7cb138c9a953e387561b549f0c2e11dd94f7e25584ad001600ea9eec00f001600344be53db905620229eccc8b07124f5e2ed89d8a7ab056c06c53d3849e093414c8302a7a312342be53cf961a2c5c6be8b10a79b31dc64553cb905620129e4c045021d223e3a782f30f410ac60d582b104fe223a661ccc30c694f1e0df81bb04954f16186830b12c94f0e15f8300a783144c40e93c108ae114c0ab837500c60a5c77e83a0a783144c14e80631f520af418783010df209d29dfc37308a6115417b815700c547e639f91f8a5231a4c94853bd8b6a2d429ddc7990f220a921edc3dd07b6018a9dcc57f0afa05642888062a76f174c2e781252453136c0314219877648b421a831924420864447c207111e075a335c7bf080219ac3209228a2270eec3df88e1130a264c90484371ea6356c14482af0286444a9dac34506122b1a65dccbb06314ece1a8834b14fd4ec63e48adaa75f3b5438793ad8fca1f8c2fa918aa4530eec19f87f5132626444cc88b71baa31d44238333066a356c5d89221063648bc0a384fd24514eae7238c57141d4ea66cb8ee925f9398639b8e611b254e9e40e8ff6a74b0b847f453a38fce1f8c387c70f2315406e340901b0d09453e1fb914ea74309b4006539f8ece201a9cec3cd0796018a9cdc7e927330f649cbc3d700c54e563f387e307b232029c9c811231d212631c8d7d0db221226aac7f51932355297bc28f25ed487e145921ea69f0e749a752bf8e9a1d3c00552a78d8e1b34164874d21e9015602a92bea5470154953518f80aa4a8a4dec0551379461e02a9186a31301548c4518b80aa462a640c055190142d602a918e984f01546134ff780aa3fda68ec0551a39421602a90b4a09f01548424d3580aa34d27ddc0551f75351e02a8d469f6f01547db4fb580aa3ed2006c0550019002e02a800a801f01540074fc980aa3f22658c0551961354602a8d508e33015438c4f4180aa3d0275ac0551d693b5602a8ed499af015466b4d3b80aa413a69cc0551a71318602a8c609847015469d4bdd80aa2f725f3c0551845010602a804080870154021449780aa125a031c05500c52eee02a8bba8abb01545f3455b8ab615745fb539183a630a41478318a71f015403b800b001e) (q (ReplayFast.packedGroup 6 0xfb499d9529001655348ca55299ede3bc499d8dfd0bae04bc02e93529eb7002c7ad54e9aa9a174a6b3cef1059e359cab754e796ca2e145c1952916dd1256a738993092a53f43fb449595d62e1c3e18494a9cf372c65486510f620d44545449596d25594a74865087db0fb4a73956f092a298c2e7449587da1252adcc06126a555be16786c69de355bc77855b792ca258400b8911122a56d6a9f95b39ba6492a8b5c2e10e4a1b548b5558197e255b42e754f5801614dc97154b1a45e0862778cef129625604aae94f4aa1b2b9c5bb8b8316fa5434566553b970a55943d855218e4e5022a7ad53b1de2548432d94f50d2e1a3434d957d2b0210bc0428eb706d256842208cb6ab6356ac3fb89931322374463a95972b5a56be5bc8b7119422acaad6c7d50bbe2c947948b26ab572dec5c38b2d16322e045b992e116b956a6a99896f12da31d462887f72a3f2bac5c38ad129e2296aa7ad53b2a6654847b783f52ae217fca8f94f52b3e569ea9991112ad61fdc4c98ca92b4a562e5948b772b162e0aad2c3450f61567e2ff868f299e3f644b6800118a21fdc57554f58bfe54cc34c868b29e9547e7b795211de254ecac0842f010a3adc16582cf2b3e547c32d86a506ca56841ed84892b470c3403e551faa76560421780851d6e0b3c77895210cb6547cad0954f0889568619694e30bad567e344846d095e0c34a00559d96fa2d6436a9056a5732b8495c8a9aab371dbc0445591ab222ba285bd0b715a15666281846f091d50264b7896d18ea31443fa8aeb16f62e04a048ad0aa773bc4ac08f6f2aba1074a9d5279a4f22a8aacbcb5716a62d54a9f8aa6aa775604ab886110c1a003c005953a9de33bc4213559587122b9aac9c2a500c5564602d8aceab1f2b6402d8abeab1b549c5c1558b962a2d645b792e116f9562675b85ceab0f374c52f557395c61b5457254f196f61b545c04ef1ab0254847b78ef1091650b4059936980fa1092778d5812a42196c7b783f52ae6200430888030c1a1f8c75b80792ab254cc34494f10d2e1a6c2eb80b3022a538c7cd814f06260cb419e836f28ee3bc49b494baa97352e456a4ef19de22c6a9b4d36915da2bec57c958595fa4b8457a536987560e2446588cd1baa262c645927f26d153c6a789572ab072bc45768af91eaa2bf2ac0c0831d6e539aabfc3a5071155f6a6995792af6016c56b8ae315aa2b8457292e115b955ee5658ac715762b0c56492e1157955e60008aeaaaef2bec9258af8aaeb021421255739ede55c62e985cf016655b2a90d5212adf0e6ca165467a8d617fc30593ef001e519aab6ceb708de01fa99fd33f1589522e5c3948b170155ae5ae8b190b7e2e12962d2c5156d55a65868b6116a2415c5b15567aa9a175299ed33d158d55961a28ad0a8cf428448989610c721b64a3355638b7e2d42ab0c60b001e002c936555f95ca397c565555d8afe538ca16555b95be2bdc5b48aa916a22a2ca84d50914ed556623684aeaaaf2de4aaac73716e1554e5868b330b5e2a2aaa8cf6d16ea2b945b18afd2a5e4bcaaa7c50901ad5486a90942d03025536a71857eaa9731443fb826b2a931f14aa3cb110b4e2cdaaa2c69523f5550e0058016aa8316cc5985521aa420fb41cd85d6aa7f08045e8553d97260cfc57f54a3a8d653a4a9187f7132632a43d894a2aa430fb4a739520892b12542eb553b92f625f42cf8588944f16d456e4495801e002c5138494aa732da45968b7b16322e1c5c08b5d0c7237aaa9bc1c90fd154d6a9a87c70f8a2b8aa9acaeb0f922deaa90c3ed2a42175aa71c0ab29c554ce7d78ae90f922de2a59d46d2a5a1fdc4c989911b9631d46b98f6d296535ce5b38b791ae62dfaa98cf6d0fa554be5d192fcaa5b2cb4a95c833163154a622f8b7caa4f2cac2da8b5aaa4b2c442dc8b24aa473e645c35521892607d40098a26aa3f0b0416783db088252ae28487a287df017c03083ee9edf0c3c7b75465a8da51aca55869d2a3e2d9c5c38b7916fe1fdc3699464aa3f3db4a8d87f7132626446e58c750c9a1f4ca8ecaf707762b12a8dcb6915a22e045818f9917462ecaa55d46b291254643fb95031326372ca55551996d22b4455a8b7316063e841a083bb1d71545e1a58ca2a8e32d945c28b770fee337c9794f6fa8e24cec7b7800caa2b2b4c91d8a9aaa270b8457b5511904e1ee2a87c5c3152d543636a8a5aaa1340c416b54cd963216b459f526b9eda54245b34ce199c2195456f8b6316c22d44586872724d53dbea7b80811ede0044a66942c9edf0c3c7b7550b8842108c006550996f21b4c5bf5507967616945495505970a2da45bd8b0317020d2c600550395522d7c5b0924b2a03374c65054ed96da2dac7278af8a8d751aca7654ff80023f6457354fd9efa1f1c57454fb8fee1fd4a3f872d290553e65738ad70b7a29f2a7bc2cf058e1b22a7ad4f30fee264c6548fd91562394457354f3956a2e14568835b156a2dcc8858b84a9e318345c754ef919233baa76d4a1170d53aea4f8b84a9d324b44998c5112ea1fdc3d88b849edf0054247805f0a063dbca73c189030217527b7c0111edd5396a69800115d62b7c570845f15c9538e0a6812ea9c31a6ca6fc00129bb2b54a6dcad90b4e2b72a6ccabf29af2b0ca6ac5a71575534e0008ae8a9a32e5458a8b3b0b4e2d62a67c00115cd51c6a38830f0106) (ReplayFast.packedGroup 6 0x4b0c5675607abd24c8c21256058b8e200c363560395ce37dc56655c1865a0c3406c55a9888a5342ad3c3131d02320c00554f591de1a3c3ad955925a61a226f2c34f2215111607194f707da10f46a0938d0b2e06140588f4d006d10f600984e329e9038e215865b07da143c6f280e308da122c21e84452b4e56a269cc81d1a71569e0c495c12b4d57de00095f395ba577e2d98ad4ab4f1a6c34686970bfa056c0ae957d065a0da42134445a9a210f42158de503120fb432d850f088a57dc5ee4ca58b662d62222cde5087a577c21580e3091617fc1fa8445194a1a64ad3444587da10ac071848b0a1e37942fe815d02b60624305800f059e553caef843d0cb60cb42138365088a1a92aefc43d01c611b46f284432b530624aef44438312182c03c800f059e1a2221ec42b01c6122c00a80131bca0fb432d850f0c1a200418989bd0bfa056c0ae832d171e0dbc7d940e39bca06241f6842b2bea15ec071843d0d1a577c0c4860b096216642ab842706ea3fb42249440887b038c21e83ed2bea17b4a99938d0af610ac6f281890bfe196c28785db07ea110c3528427085e57ec17b82c72c0256a4152953b07461fdc4c88c750faa575e58b959f8b7e2d6a221c18907ea1a64652830d061601f4217443da9a210ac34580e307da57d42f695331bca06241fa860b00f2566c16786892842567a071c3ed2bea4e342bd85ef085637940c4865b0c1a200430894d10d361ee402295d7083a10f4221800d01c5575e0c491932bae1092ab9d5f32ae61f42afbc427085e34e46308447058e0a92ae7cb2b0ab22cf26f2c3ed2b9e3792a90cb252a422cb2af9cdf72ba72b2c71c8ac8a99b533ca6695d32b1e016c55e85a11575574e56b8ad50b422b62ae5c5a1167954869258b229bcb10ac1f695f52b963794a90868d0d3655bcaf984b10b2a5382a90d5212ade12c4ae6556f8106574aa90c5ed2a660fd434792a92ade0004a7f8ae315d22b94a908aeaaadf0c341858a229bcb572c1f695f50bda10ac1fa86990d161a5c652830d1bca0c2cab74ca5aa6600045718ae115ce2a6c5758ab70e6e0d6c65255cd8b2a5342ae5c3ed2bea17bcae495cd2b9657dc2ca94d11d02176475b8539010a201440b8424ac032ddc5c18b59162a2dbc5be950d2bff3ba463254c9a9922b2aafecb79162e2cf45b88f5516fd57ee1ed9436ab9757241f6938d0bda10ac32d868d2bf61074ae58cc5088e110415281c104f157ee41584252bf30b3c40255cd87da10acafa865b2b9a553c2998797100957369c685ed0bde57e420e95cd2b9557e6ae48425010a0b1c1608eb7054a17641f5830d025d57de4d08e810bb157d66a083ecabe70fd4186830b2b6d57c656b8b2d00b62af22dec5bd0b462a12ae8c8131a71541ea838b28aadf55b42ec442b87da10acae881890b8e55bca4a8ba12bdf14fc0074f4d84ce3d3400655ed874a576aaf5d103070d57a6186830b00f5579e1d883ab1571579656f8c8b15ed578e6ea8ca90f622ac45f08b6e972343fc2ca442b972257440c4842b2bbf574c310442b885657440c483ed172257149c6857b0a1e43fc30580790b32457416795df084e43fc248868900260054350831306e6079caf0c3db0659577eae8860b03120fb428790ff2b8a10ac2cc915d059e553c5c8938d2bba109a215d5d10bfe2e441f695c50bda54cc2ed83f508ea125421594d0892b49aca2b87d1130a25fc6e58c510fee548a215c47507ea2e441f695c50bda57442ff850f0312182c03c93eb29460cf4a75946d2a9e10ac9c6857b09221a8c00782cf058e454c22084492776070c0f38241022612529f5d0ff0b324fac344442b885620949f8c2cf27e156e62878dfd2b7212427b7cf6f292157764109152aba7021421752d78b3649742ec4b9187da57142f695330a1e176c23a95d103122004401860d0c22556403c954f2ba62e4496b800f09214b5e3dc82c10f46124400980150d124b5c18955db95d22c045b88b7f1fe22acaaecd26b2a661f44778898511be372c3268adf15ee2d8c6f38aa8abaf576418680b12bad576603e80f50616575e0858378972318443068803100206245c895d59d7a3d6e007800d1eb52e4616087a31721574e344946caba30fb4a4a95cf802611bca7a549587da143c2484b91a4d6571c5c8864d1266261c3e894949de349ac77855cd90321d5c8a955cbab923adc00594f4ab93020c0c08eb70bb1571e5b28b831aae2df2ae2c3ed2b87143c0fa55c18b32155c21395bf903a3fb2aded18b062553b655594ed16bd56e600994f59bca17627b7d46d1edd52765958b3d0b462e0a7b7c7d1130a25fc6e58c512a461934a4e4ef1925e31d43e88d729bcb05440c0812e87db3dbc77883ed2b7a53dc6f2848b267656fcadc94f500fe2544a9486970d1a1dc4ae055bfab8656e61cd85d29bcb56fc0c483ed1de256f4a7b94f52b8a3dbcacc95b90a7e003c4a88de52a5157161f68ef12b7e570e40195c187321b22adfcef12b7a196c97c85cf09b6409aadec3ed1de237f42eb839d0d9956eea408b80ab731b2c1ce85d687db4cec77894f707da10baa94c00b28950fb6a94933b1de20fb4a7b8f6f091653a4531800b12a218344be85a70b11379634b8de4aa533bc4a7b8f6f2a520624531800f1acd54a67788f6f25f2359eacc95b9091d0fb66b38f6f1de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a963bd9513aa262aa2b51c0891f72288ab50c0a9006d5a7e1fb8aeead3b177c5a9569b825e4e8429f85d4acc35a6426d96670d92098cb3056998d8e0b243665697976a2b7ab4ad6930e5a3e3457256939f1a2b82b48cb930f61493e005924ead1f53f4659524fa1420254006924f27dd5a360428272ad171d8c7e6568981021dc4b2d565d8b9e13842bf94e92cba5a1e0408770ad0b1f643ea87c324cd5a0e5728df715955a063b182630d9159fe094807aacfb1b8c52d567b9e1623bc92c86130ffa291c36482c5011159e640696730b9d59de22f8afca89f54f4a27567594b62b0aa4ad495285a594c2bf56738a723adab38d495285a15fc30994e2acdf1004569566d976a102caf1d5e3132559ae1d8838aacd31664054926c9f8315fcb2f84e12cce5984131800b27de02547f5891112ce00049648fc12251599e9d086c8accb099c3665663acbe15fab2dc11f0252596c0314d9d96062bc457a94fd1b3959860318273019601f2b2fc5cf2ca6175ab2ec5d329d21dac055965b89fe01eab2cc60d29a1595e59b8b552c6a332ab2ad42d2102594e0c194e28ff7374c3fd565195ce2d945bb8b830db23e34b27ccdf1ee15936a5187b12c8225bc4978f94ac9758e46fe84910926017c9ac964981663e6ab23cb59152616dc594564580022b9cb21cad50b7e2b72b20c40b15d13e562058f9482f3044c1868179021d548e5b48b7b170e548c5d18eaaac7f2ba45b88b792c7b1cdc5da4f9595be3e54571563b842609dc16856399bfa124428785ceac6f2ba41fd8b00ac6b2b8c1fd8afaac530744567562585ea1e8aaeac6110c265752b11c00b025d57be77e8456a92b173ca7480831d6d3dbe1fb8af68a6757943ea8eab1811111e5748b5b16022b3c8a48a9487db479456140e387da143c0718447292a11bcaf795c90a66196c24586970d1a1a6cb188f6f00ba588c2168d4d0bf957165898b390b5e2a42adad5b50e5a1c9c5b555b596da1cdc5ba51e7a99238bcae94f6f808a004c2ed83f517ba018ca35812502b6055c2ec83092b5617fc3fb89931322374463a95972b5e574c6ad902d082e003c30580f523ce3eca299c0e3292a57bcae4846d08de005422383ed0bb60fd423a95c50bda4e34299926b2c6251acada800f2c1e3dbcaa2853f2c5156d616782cb082e1a2441386a12b6a56de11f87b8ab6b105c1c083f5061258d4a3283910bfe1762299c0e3088e1a749f583ed2b8a4e340718447292a57bcae4846f08da14ccada842d05f60e3aadac69d05824fac1c7453388425894a338bc70a66003aa4ac44701c60fb4287879b2b6e525432d868d0d36409c9c695b51e9956de1f6850f088e1e6c07183f5292a196c346869b204e4e34ada95b6ac3f2a8cb09c5a7153d56de188830f2b6d5696a368985130e372c4a3864d16c22d8c5af87c11f394fae18496128f371a5c248444781c60fb4287961f08de11b4af795c927d6196cad28bdd07ae4214b1a800f0f36154cb1b8829088e0a941ce96150bb158dea3387ff0a811e6eb0f80e32bde57249f5865b07da56945ee83d72c6a003c236846f2c2a1e6aad2d61f27d6122c07195ef2b9211bc1f6850f2b4958d616382c1054958ce2d08b3aac63519cb1456278daa2bf2ad2c3f50bfa04942ec83090bfe519ca35956b222227443fb8993195256923cdc5d9073a0e44152879b2c4d58b600796158c1653429f5d61f08da4fac34f961529a157be23786cd29ee2e841ce85d9031257bab0ac4430b29571e5b28b770c72571aa75c64d126624bc4c389570ef62dfc7558b74a8cf1084308800ea7d7587c23780e307da57149c6962b2c3e57141f6938d08da11bc00a801301c611d4ae4962d27d61a8c17c961529a24e341e5841707ea17b4a75946d28d60c24a3385d9073a0a940e186092c62264c3fa949b267a194449989752b4958c66e58ca90ca21ec4b17c345158958561f695c52c3e11b42f695c92c5a58529f5c3ed2b8a17b4071961f08da5724b1680150a1e1a4cb0a841704224faca685615904a5854216562dab4e5342b15c2690d9958a61cd85d8ac4f4eec15293f10f16150400756258842108c00786110eae1502b11c2c1071d588634c8490ac3f038cb0ed61929a1586e59b860116a957260c495c8ac330c44187926c892b51ac24a561796d6442c5565615810a553c9f85613861e07cab08c1850312166ab07c5950c1655860069560ac1b38bc7aa560b8c1a569c24b8804ac0b2cf45678f49152956d620d8421060a0e3aad3c60d0b293d36a7b82690d921b342708770888b2e145bb8ab116de56d45be442b97ba0f5c84243998e4a48ea1c7c399071e0a92071c3ed0856038ca7b84452b4e3d3434d842f085257a4a6f55f595aa576e2d38ad8ab4f005421e8a630312003a7a6c3ed088a038ca7b95f5271a569c0c48a031e9a14fcab08620ab1f563c59f55a98b8e1b1c29f8770ab4f1114071842b29ee0fb46a0857b2ade10bc0c2817b2b4e1a3c258859b29a1569e022810b1ef13aa67548ad8a2cb00047f5444581c610aca7b865b07da143c2ed9605088a10f4ad486970d1a1a6c81380450bde15ec2f6938d2c0e459420f8f4d2b4d45961fa842525760fac182817b054a042c12992c32c1657ac8b295daac172b745728a9b15a629f41a0927f2c1332ac9d255eb8f86579caf58df6a587) (ReplayFast.packedGroup 6 0x1ec41b0844aa9f3038c87594d092c708044b153c98faa579c55b8d5b15a543aead38eff0a7a12c2843d5e72d822ada6c5c7d50f521f0c56a8ae119ee2b622d1c7d50fa2302436a8ae519162bf2225d0eb15450df6b25950706fa1f8c3f4844b0b461a2c3478829296a0f7c28194cf2a6a55e400096db2dae2a6c55b872706b6362c6595005a062392a2d1d507089654d4b25837d0fd20e8c2d18ae716ee2dbc5c2873716b24014246942d18c204548438afe989f16cc59445a3aa0e112cb25837d0fc61fa42d1848d285a462c630814f24ba20a434c8fdb189d421e1fd90871c95313eabc953500021ec45718ad515c225d439b863f17f232cc52f8cf70bfe12642ce8ad88b4756642eb8bff2da1112e2d188ef2c961a3c345950706fa1f8c3f48829296a0f7c1f083e30896140c24693532d6a0004008952901ba4f24a7c45a3ac96541c1be87e30fd2313c34c969b091a168a7ddc7c714ee42cc3f94c4f8fc61fa432d86a50f123dfc3649599052a3eec0ac90808b47318441443ef8b462b621bed5072c960df41f7868b0d32578cab58c4f2ddd4446ad78dd32c7d313e8888001189e3f62b78c0e5203d578eb2583ef0d321a2c1be95072932578cb77cae716ee2ac45b787372033406465055e3a9325664a998d8b1e7f3cfc5708aab2d26102c1a795e29e7f5bb4730937b0b6a3cfab76cae322522ab2b75cae316f22d5457d8aad05ae2a3ab56cad507f62bb2aaecb230b6a2d4a7e0c7f72c6a1cdcb3043ef9f820df4a83964b2aba0fbaacec53b096144469648f7887df196cacc848f07de5674347956b2b1656d4b5691110b9e17fc1a2968ead5b5664a9983652d5a56842ff83a31a46264463a95272a4a56b47948b56add3296c563559daad65ab42ff8d23132626546548e532dce2ddc58a959d17055b9e3d896e3869e3efaab8c6d50ef50fbeacc95330cb60fbc315956b0d1e56d4ac5957117261ec44b68c512dc32ed4b3787f48c575664a9996e1293255c4a698001222218ac54d920d15a555c6ad0833d0f6225b46288f910bfe0c2cab84d239f1a348c57156e195ce2ddc5588b83170a2df457f87271c9640c46f356d394ea279c5758b812da62e1a222cae708161112183c30715e15b6e572805b15955b5e571805b15915b3e0578036ad5f000456e4c4f989e4ae24eec9dd15d55a265748add0bbe2b5ab30cae107f62be27e0c37d1f8159165718ad515c25b3c5725529830e54a2a34d4691709564e0bf859caa5305fc2ea4d959b2a2cb295fd6950fe53f060418eb717fd289e0008a269a4736d4572437daa0e592c1be868b0d32348c2469529248a4afc7e086c8a57f1d3c95f800d012a3fac9f790f52252259aa94d64b1a464914246950706fa1a2c34c865b01c6553ca9495932cb65912ac9cbff248a12c4391878b0f1259140bf81772b2611641ed833d000216645738add15d62b64300968eaa532ffc4128ea90f1654a4b22c5d30c1e5342a94c1292b2601ec18583eaa9ff54a44a84ea9a84a1b226b3cd9d1c962ba47548adc9a470df4acc8d670d8e1b343a68bff27410df6a83964b06fa23bcb6d96450d1e23bcb4494ff299e25b47eb8c511782348cb3080889a471d7c33b8feb1a464fbab44c30d06164f14a1096a3121e259c4888723069e328c5da5645ac96541c1be868f2bd25912b2ec0012c8518ae7be8fdb0002290456e8ab715d62b4cb6b83bb080218aaac9d65b023e1b14ac9437daa0e5974b25865b01c61a94b4d848d248a0df4b4488232d5e090ab5ec14b1d015abeaa685d30afe054c0318fbd05ee0dc42294243a49a090c22b5689a48a0204b4487711046174c364817d038209cc17b845686fb5b8425896e30c425abc1be80b10b310df618996bd038206fcb3382c3054a0df4b72c06b00c55b8ea7496e1ab125342922c4e124895b7e13196dd85da0a92894c34f2251490e2709242a16742cc57e56d5ad12538ab2ed5072c965b54b2e868f11de5b6c24683db2c895b6eacc8bff2d695976b6a95072c96038c352969b091a0f6c411965d29a23de42bf860b06e2056425883f1053616640808458adb30d14877569bab32123c6b386c70d9a5a6402f80112d36020c3b856d79efa3e444f38aeb2da62e02b57c30b061a57a4b5756d587d60c2c18695e900fe5abab69d14f16055abe03e96bcab13020cb44860f0ba5541eb5787e92a0e5624b6696d1829e3a02b67cf5515b15b362e985d70c223adaa83d6592a0d5b2e1c396c982da046aa83cbb92d5e1fa407185d31e16053c92e96c29df72d4c67b8b0a86fb010c1be824685131e0414487788b7b541c2de8efaad8b0e2c1c482b304bd59ae3e1966aad5f5abc30985d301c656240bf8f0b01065b0e2588c4b29a1562630980832b115a0600581232d02018ab60c3bb15a55986b30857ead7b216c0068feb2142024c00b8019006a453ab57d6c12d5e5af4b25848d01c65b0c41596592d895b1e62089aead8b2ee42e9880d1e16538c05987630d4a0034afd8312ad87596440456c1ad7a1d2c07196bf9dfe5342b5ed55d2d5d217e0a7885ead771ff422b56b995b22bc41fb9278ad5f5abc5c7527582b249d2b5bcae715622dbc5be917b15fd5ad6acc8d672d320032b59c45308ae0dc477e56b19d6e59cc308880aad5f1834b56d5990b9d5aae9f381d4ad530fdc57e56a78caa)) (q (ReplayFast.packedGroup 6 0x5d1eada8e10ab0b1a5c32383bb14ae2bb4ac28aeeae8b1a34249574384620b42b14d62915655d0600b891112c225cc39190e6ae7f01f403f807b2b355cf62008af8ae772c3c6b68aecac035804593573992861ad2b9bc3bb1e515cd61848242ae671704547550395ee1004a81573195ee1b6457d572f8b5a4f72b96c5df16494ef69de8b20ae5738c45d18d7cae5354945bb57279bc22f5ab92cb3515462bc496d8b36ae432c8c5508aef25b62c92b87caff0802527ab7cce2f1e515bde3df8cb2add71d2ca2256d7a56a01fcb6ac6c72d321dc2af0c0012dae5b6c56f8a9b156e2b4c39390e68c3b021430e4bd997b2359cb2b8f910e6e520a121d6f904865c3aa47c10108a15216a45949125f65214a47558f80fa01fc03d924ea9bf2dc45b38b7f15662c0493ec72d0791499622f8ade97b344444c989991b96374442392b92dd638c422649fb97b22e1a227cdfd2cbd1136205950284871b1412186470d2e1a3434d8045089a5bdc2f6942b0fd212344fd87b30746462c2bf971d02b202b492280632332243401296d5022213fc2e980df24fa113c39185ff24ca2a6c5708ad304024d5c2008dd7250d49965da89931baa4cc46c38a570402361c54e444f95d62dcc5c08ab51fe22c0a226c2430d36011434686970cb61b14b7b848d24ca176c2bd938d2b1e5784abc94df1bb25c841ba8fed0226043c226844f01da0a94936826700025b5cb6d92b92e4738bc71c4dd995d22dc45bf8ab3159e5904100872d176a0d046ec5721adf63e2a7c4cf8915b95bee02d8acb158e2a6453d82010e5a0d34b34c40b1bb22ed2af0c6970d361a34961957929fa016c54d8ae915c22b94569872d241a346aac7d6fb06d25782ac4d53329222f64ada8d67132231d42d15265adee1234121869b0d1a1a5c36280e324ca563ca4a857f248a5b542e985ff016a12c4a6f95890b3259a4b0780df19720404b3382c306ea1c8c22883a32e422dc45598b872c820804a7e87f31bae0ceab90cf7d2af21fcc4c988b700022a6c55b83410635592e6ee8a98ab1f4994b7b848d04861a6c34686970cb61b14ac795332c965c7e8888b86ac972f64b25805b2bce2b2c5638a991fe22ae2b8ed65f285a3adcb8dc08329c5592e54d8ae115d62b9455b8ad315c61cb4a08558fa48a12c4ac7857f2b121664413855702061ee2ac7d24507d615fcb6a85d30bfe02b418981c10d921dc416182a500c60344ac78b7115662e1c5808201068e53f46ed558f9efa563c5ec8f9113263754a5c805b158e2a644b18ab8a4cb5bdc24682430cb6592c1b4830d07b60cb4069928f06164992b8cc4b10b315c5e57d8b6b1fe22ab2710d699248a3882b25c2430d2e1a3434d96fa97b32bac5b98b81156a45ec58146c584862f64362868d2c952f66121880f209e1f8c3f2850f17b22f7414f90268d8b5be4362970f9bfa12442879662ad632d7c5558af913ee2b1a815caa922f62bda362c2432df2038c362881722d220243069477205652eab09cb0b166216bc544502b902e32dc071880710121844306861322d21a6c34b96130bb64e342e3970f20565ac4b8acb132e272d5c2d38b38a05740ac5a997118b4e2cd2b87d6992cca002c18956b1ad6237dc4c28dd12b2e5c0cb86c5a72e1717045425703962254fc54f56b195762afc2d78a7aac2715fcb2f80ad2d620c4c940c76300191b1612196f90d361a5c32d80e32df60facb0985db0bde15ec9c690eb0d8a53749409702ae0f2614b4ecdd512c54a06b4e90eb07d64b0c6fb89851316375442380452e0e0c4c05980b10bb2464c9405707808a00440e082a5060a020407a81a52503042cb83970b25022a8ab85c5a71e922a02362c5c7101a59cc3b186c5060a0a92b09c2432df21a5c34d80e32df6584ab83d70729755c261fb8af8ae0f0fdcb82caed15e216bc53f5613a1d615fca6e96132e0757b45675613816a579cb098b6d155e2bf4565835306365c064598bc112c5584eaf380b52c262aac57c8ac706a60c6c65a88df13e55bfe005800d0625584eaf3969d2c262a8c7f88af0ac27584c7f896fd8b4e2bb2b4ecb532d3a2d5ab7dc30d06162444487801712e624548bd896aadf3124cb7bcd412b32196c81396f580be0df2aa0cf4b160e550458d56b5a9f22c8aaf6d5ed16015a765ad8aa715ea579c7f8560196fe177c5ab54f9ad3a2dc21bec5d717fe3a02121c37d048617b46a04a27944e57c2121d64b04861a3ca7c96012d695bce4238db0ac0353e4b2582430d1e5974186830b24c553e612180e329a2569c33b8efe848753e4b2582430d325804b5acae700020c34b4dc30b12cd4bbe9778c8aac035344947965c9a673df43ea4243a9f20df4287964b01c634cc6a085ef0af64e34a6888230d4a2dbc5c28b7d0e5a2e0c57385db2a522bfc17b95fb0486580414a86cd0b8e578e4d08594aa53322c6878e4a9a6753e41be850f0bb6592c32d80e31a821a942f7857b271a208ca68952905ee57ec12183a32bae1a9417b8f7d0faa26144bf8dd5195231443d88f79067a1164a9d96431a6617fc95f4d338b2e037c082824703ee4cc2121c24308a60dc40d18fbd010634cc9295529a51e5a444b7896d18ea31449e68ae9170e2dc45bf8b012a0f1cb472553cd9efa1f54af38aeb156e471456945bd86ce16f2225d3cd08950fbe1f78ad68897) (ReplayFast.packedGroup 6 0x373e13096dc982b246c34f801908de303448d87690bae04945ff80e309121a94b0a8063001e0bac1ca9742923700642378c0d17fe175c922891b08de305248dc91b0d261a2c3cc81250612373aa49c2c50d1151c62008afe9b9f51ac2ff84752c5a13ac24394992926277c5148a6d159a2e0c5bb8b65162a2ca455881d10c720d0497994711b9e24b420983c10786314442891f90fe5524e7ec896f125e524ca9286391ee25a8c3285493961a524c590562d802a07cc03182a504c258b248dc125072a0c2448d50778b6a41daba2cb0d292716cc5a8491ba9261e643c480e308ea5d14b0a800f2e86018c243949912362092bb3d33d0e6e2dc41dd8af8aaab5cacaaa491ba8d617fc286891b2ece58bc1a28ac9267a2b0c56786d90bbe384abb3c7b1196625bca4d892f2aae38c4a925765958a2b3cb958ac8ae870984ba182a4ae8b524c35154aba8b6003aa49c65b09125854031800f04c24eea922c3092489512e1a5834f15394916a25801908de2ffc2eb8125248a1a4c1ca801503e611b4a5580630a12524cb9ac7550f465c3e15f8688add70844baa54aba9260bbca5582a4a927003c9699754a8970c2400c846f0bae2ffc606924528d617fc23a86a32ad6512c1d1975d2c2a003caa782f30f461c8c3f9899118ea524c24395272a4a1f54b959458a9270e8c23a939d2945512e23a92452ad61a8ca3581250bfe038ca4980630a12585400782f30f461c8cb59944aa92717fc17c96eb001e0984a4982a4add714c429f87a2a9475d84bae946b17261ec4a518cb312da5cf439b8c512cf3341457d54ab84c20b24a558062a92708c411f82d108a61c8ca25d70f172632ca922c1250cb612240319615001e09841778395054930365ff92452d32003a249c2f1041100661218019181a006424982432112305272acb7b16aa40e45ba95b51caa1fcaa23d07516314d0e5998b0d0b4e2d42934cb5324a32cd48d0c5a7161d3e3e5888d73966e169c5aa4397902a3b5a01ad46b28da5d84ada87f3132626446e58c752a6235ca00cc493072e090cb9a80e30fd200641879580803311d484492e30bae049400c86110c1a0c3c4b0892b12d625a44be87c1006a005c36a91a112263e3c31c8d571266177c4c3897b176225cc8b480250afd46864b080170daa1f0403e868d0d3624543b689110e4a201c91d91a0806b1a5c34888151226254448a88070db2127c3918cfc803349a4187946b21124b8c2ff847512c2006401a896b002e259439386d524a2563c7c79745126624bc4a88565130e255c82b9446a4a34b8c4b2868d0d364942934d46b211217fc1879268a6272d545ae937b1cc149a6348869d25c625844b29251922a524c48844938486124c9288c0c89270e5c121973501c60c3c249925117e2173c2e993b7006e01f403d802300fe00ec09282690d921674980919f101225a48cc87b3259e009448f857f24d14c063b8868d1bf94946121830f24a21834953c31112d225f4937c5a712a14946121830f248a0c44936807b0c41124e121830f0fd2124a46dc81524a1124e1cb8697048637f497189130d3a2444348891508ea5cd449581d1188e24b4628896b00fe01f4b1c85ff17fe1e6c030805f26010e5e24988db0d3e090c9379765061e17fcb9a9313254e588428192e30bae259c4958397068a1b2c391874b0f1225943f18cb30f7e25aa989d7650bfe49bc1219735061e4a9cb10805f00c2140c9718bff0fd2259c495807d12d601fc1a287b112da3144980d6eb288a4fbc3919300a54f124c35188dbaeca49bc24997350486236c34c92a72cb20c3c922839386220e4c03e9312a54f446c187965923c317fc188934312ce005c4b2896b068a478246dd76524de090cb9a80e311b6446cbb3830f2cb217fc95385cd07420c44137807b28962542953d2e317fe1b1c9538967125625944b587232cf1236ebb2926f04865cd4bb388db2ed2140c18793990bfe3496188839312ce25944b58fd70d921efc6924eb19d62018abb4c5d7072e1b3246dd24504861d2c30983110d92599c03e88daaecf124c352576584862fc4187803b12ce00dc2ce8b9484130824168576395561cdc556576196d22decb958b86aebf56d43f956258eb22064b12575d96ee2e0cb958b64a4df090c187926eaea3173c2e98503024a018aaeac40115f549be24982432e6a56042ff908925c6259c495891512c20d14aea89650e6e34c63e28cb2892734c49378243092637f424893592def0e7c36656798f7e53d61ad8cb2a4df090c1878d310486496ca7a868b28c234c4121925b29ea1a3c345973524de17fc1888967002e25944b58fd723c34784b7b526f84862fc493754f581c61d6c77f94f49a635d4412196791bfa5cd434992e3061e34c2b51c6d92c5134c623a89671256244c4b089110c7207441ad8d310ca159e6ba8824301c650b4095812d2cf20c3cb51575b95da513c9bf8aff15ea2bec2a6872722f15d666da87271e215d5629d853f0d115a8e23a95810bfe5d52b3cd6790c1a1844aac95d5001a1d9cb5155d58c1a01f4aea5757841e0032baac913002e25848788964aea3090cb9a868b0d1e5d44a16575387ae1fa2ba8c12d072a0c3c3f4896712a2288c00b896112d625a47eb87230daa5d3e2a69178ae9b0c3cb9f574b8e4e32caba4ca7514622da455a843315a1))) (q (q (ReplayFast.packedGroup 6 0x4fd62ff85db07020c24a918f6f10424e747f693f49eff006413b86970a1e07d42f6938d0af61a74022879b0d22171c2ff85db01c62e845e792431efe1c8c3c58269052a0a4c310818702fa042c22b94bd065a0cf4a5294a39ace264c6ea96b92926169ca2b549395aa2a7c587896315d9515e5ad8add25de2bd213bc27709994f3e16494929e7f2c4c2dc8b2698171844309939f001d12561eb8c0a84ef09dc01a846d003217fc2ed8475091617b479f9533279e571ca6895a72ad612542059642a79f3cfc00c85ed271a15ec01a848b04ee11b400a80130bfe143c2ed847529a2569c189956b2ca2593419e93cf0d265b8a9e7d5330d46079c19683a307b63f044c88c750a66567c9e74f9b959a2e0c57383b12eb93cfe00c85ed006a122c9c6827708da17242ff850f0bb6038c23a83091e7e49aca6895a728b655aca2b849504c24cb41d0939d2eb53cfe07180190b924e34184850f0bda00d4245827708da17fc23a94d12b4e516c13083a107464e74a5188251e7d0bbe8b9898484ef00d400c85c72d32516ca684035ac3a090a00cc019002611bc0e480350b9d07263f485d717fe0e540e44035803211bc6068013006a09dc17796cd1f36017cb3881f485df1834245954084ef00d417785ff003211bc6068277294e0204a4a951b2dea07d29cbd26b272e2dfaa8dc46f0cb61a3434d84892966546ca9bd5ab2a6644446918993132a374472995972572102cad88c0907562bf457c8c6515d9546e1b483db2b4152ce346869b2af9529ea4a954128b7182c307800ea8ab183cb074e558a7e1dba01ac01908de175c0928bff05de09dc07180350c2218340078e552a81513e184957a9cd32cac8588b5a9cab11b4245848700c60e541cf931305d65d0c15287fd2b6d08deac18afa806b08dc00c846f0bae049417785ff181a09dc07184751cd200d472a944f0d2a51aca9c926b29664dfcb9e939708be529aa27c5ff28d611d4a9c946b061245fe9e192449cab51ac00a868d0d361da4ad5821306120e7c168924505a6264c4c88e551ba231d4ad795972af65614ad64e6988de2ffc007853f0c165504236801508ea122ca274237803211bc2eb812517fe0bbc13b80e322fe18443068817001e4e7c7349541102e201c164848722d21a849ce8efd046d45fe00c846f0bae04945ff82ef0bfe303413b847528d65154a2d8e6924d6546c34a95ab28da526487e9397132645fca53551b9cd249aca358475061254e4a4c951b272f2de458b8b2b16ce4e5c5ad551ba94e438c496893318a2261c6da8ea729575cb45aa54a796c251643938e12a9332c4c59394658b662d5aa2dc00f0c165502a2ac01908de175c0928bff05de17fc606827708da00540718475091600d4007853f0c16513eaa29484a78749ac4c989911b9631d48718b6727862d8a871d0e31ee22b229e1cb61158a5cdc57b403588da11d4245848700c64c4c34a82eb0ed25d0c1d18034a6270984350839527d60a94161970ea1c73dc48418aac9cd3196c2448dcfa73a373c03142ef803211bc1778277002639a283bc6110c26201c3ac800e97b354cc315cbd90c551fee31595330ff652b44c98fc09cd31a5cb3181f500be438a6bdcae32e562b7a177c2771af609dc34b82ef003211bc5ff944f181a1a4434e85ff08ea54b473483812a065c84184950328d651b4a3294892e7a529c989892d1266177c62889871d5659e2734c277003211bc1778bff08da004c41095411b861662177c01908de175c092848700c609dc5ff944f181a1a4434e869708da004c23a857f05de39a483b93c2a89f18441cb800ea7872e1ca5792c92a310bbeb0782ef04c20e549f582a4a0ef0e04348869d0d2e17fc1848f6faa065284a4494ad13261fccb3c97672aa939a64108e688ff72de458b8b71167a58dc39b87fb19f10f4e3f987372cf109de00c846f0b9e0064237801307a609dc2eb8bff2a6d3cfe236860b0c1e553cb9a800e9de741dc7794237846e0bc4b5d4277acb209da457cf6f15bd09de071801907a611bc60685d700263e6c13b805f292a07d2315caeb170e5d841d58b0284ef0054009846f0bae3e6c02e827702962ffc0e4846d0cb6122c79f944f0d1e18ac2eb814b00ba208c22b88af27861a22a27c5ff0ed21a94b0a800f046e56acac595b52d1e0cf4ad08b92846f0bc4228823705a13cfe2458015002611bc2eb8f9b00ba09dc0a58bff039217fc34586992c2a003ca2794992a663cfc5738b8316522bfc5ac85df25dd3f067e087f2a89f1a6434582f508ae1e2410982d0a72f18e439392de87a70f4c00c846f0bae0e543f450ed957a07445504c158fd2121c9cb491b8f6225b462887c519661fdc39b973c87a7596400c846f181a175c0928bff0bfe11d448d8c15295649ac1e99455289e541483b90eca89f0e5409294ab07a6516c00780e30d4e0bc4b5143d3824a52ac24384750bfe515c935946b289e0e8c1e9939d0fa6546c4bf8c512489513e092848700c652ac353847524d651ac07196b32a0a17fca2790ed96ee2d945be90ed1ee1513e2ff9615001e083413082eb05a21c8c6598309289d5ace17b96a390465acaa55c65b09161a3c2448063061252642ff94ab17062ddc5948b7d0daa1c9c70985df16b152aea3585ff1fb225b46289245295658b61e58dcea48b1fdcb3c8db526fd) (ReplayFast.packedGroup 6 0x52745c583091fb225bc63a95251c72518a121c2430c56570c00c4d9d95fe0eec5664d579c5e5312670c1510bb12e4620589dc8f372b8c5758ae11ada2b4a362caa3166a2cdc225c20129890fbe5c28ae72a522bfa183c3ef08960c1a32dcb1f0a9a2c12315c65b048609dc00c850f204e11b42ca95408aa71f543e895d309660eecb13454184022a82259cb7b1592471457d424384ee006428785db01c611d42f7857b271a17b45c88243101248fc40687b3102e1c8c25990ff0b2a1504362801308de1764350811524ba04bc041808102ee1db40868bcf0086094c14a829105260cb412381f7292218ac3cd8b6d15f22b1c57083bb0aa648023cdc63711a224e44978c750c9a5a143e693c88c572b1456f95e50aa7440cb354541972209dc00c850f096643fc2ca824301c620343918809102e48fc2f6938d0bb60c2423a8dfd0bb25bdc1ca839f24d6150416982a5038618ac2a98b3d162e2dc49668b668aa7479c3e085528c572d845888b6b259a2cda2a9d26b28da3bc43e88939130a08dc45b88408a8349aca3694eb161a2ccc5a88b6316be33dc49b8d968967090c071848b21d641da121c2770032143c25990ff0b2a18ac2f685ef0bb611d42a08243002611bc2ec812f01065b54a36946b29224bec6ab93428a8309dc00c850f096643fc2ca862b0bda038c23a9485271a4fd41348bce89670064315938d04ee143c071848b0aa6090c1c98ce1025a172c095854109661e2e187807c8a830c3c7bb44b38ed212cc2a0800d0b1249bc9ee462b972209dc00c850f0d2e43fc2ca879b00261a740228dfd0bda4e342bd85ef0bb6038c23a85d90f1651ac6ce925d025e020c04081772a9e1dcc08595dd0c55367602283810256510c6ce81a502160c24a5795032e4a5224a568f6f130a18047558b549b3b208417d939d08ae114c1ba8efc8f172e4434b8dfd04ee176408a80190a1e43fc2ca869d008a1e6c2f6938d0af617bc2ed80e317422f3cb4c962b0e461d343c58253052a0a4c007925d02ee3dfc0859457065a0cf46ce8b5b167a2e1c30094a29b3b51e46b38993132237546e896b92926367463a8e492bc936765558b732e7a49fa6b3cd671b823672a3ccf7d1a6625fc62888c71ace0e2c5755457a9a655e47be93c91a1e359aa2ac74b1741513e9be897ea7eb4e341c9d62b04d2172c270830f07260e825c8c01904ee143ca68803517214de658885bf16a946065808b711ada2de28bfc6d915ed00d624580349eef00ec01b859a9b830eac5754ce18bb20c3c188956c97b31a340fa47fb852a1b3213bcce117b2183c305860d04ee1fec00c85c90b8e17fc28780e303ea123c32d868d0d36003cb6a8dc117ba34d424a95351b863ddc7cacb73156a2dec5818aeb2a7e2fec4b14f77aa6a49144c98dd51ba2524cacb85b315422c8c10094b69b872abc5b6820128f1370634d868d0bfa056c0ae8dc129660cb41b495369b8305740ab946b2b56176c7d482bd1efe5d7c4c989911ba231d4ad79597289e356c8164ce1803217b49c6827717b2183c30687fb0b92171c2ff850f0bb6038c23a8f7721fe1244a2a859900260054b4c8dc10d2a4f3c6e1882722de209c17693cf28d6548c67083db0625338693585ff054a070c67096411d4e2e8c7ca516fa73a0e826e1d46b0f72370c078836f22fe548a6e0d48b28da51ac2ff8dc09eef182c13b868d091633ac12194551a5f0c3c188807c97b309dc00c850f17b234bc5ee880f0fca0f5c3628013002a56f2697d54117b21844aac861301c609dc3fd80190b92143c2ed84750bde15ec8b78d2f0d2a59ec248804524d6004c0078c0b0ece205c344919303ee0b147bb810b230254cc9bc949127ea168c7b8898b155a2dd45718afb108e379a9bccadf15522d9c5868b6315ee2a2c1a3803d26f14fd649989870fa252428c0d26b06120e841d1918121c64d0a8c0c933130e1f64a484d2f8ff62f648b78019271a15ec2f782770c26184407185c90b8e143c2ed847527ea1b140098015001e1a84b45831306da079c750832d1eee464c1d18d2f23014fd6b1583111eee11d424886a1001e09841d083a3273a464c8c092a786ee04328c0d26b28da51dcaa991810fb145be245907784860c3c9534dcfabc255e269ac81d1a692f6600c8bd90bda55026bdd5f72be12f6600c850f1af607d430e80190a1e35ec87f87fb04ee2f6400a8dcf20ee3954aa2507780324e345ec82771b9e1a54022857b1af61fec2ff85db01c62e845e792430e4609a414a82910c42061c0be810b1efe3e06a528d67132231d4a7e94571f0242a27c1c5a716793e06aad87d124ce1b8c9778afc9eff115c3d984509b9f00649c68d7b0ff617fc2ed84751f06373ca48948b1f1e56d497f93429b9f00642e38ba10d9609a41214dc1aebe3bc44c84d7baa82122c5ecc243061e0c447c047fb84ee00642e485c70a1e176c07184750d2e1a74348879b21fe07d40228013002a17bc2bd938d0bda2f643fd860f2c1e3f2cb4c8d7b06263a5407891931b8135eea35838104c20c249f594890742373ca8c83a32a061f54b959765130a2ab41a0916e97b3205483b47fb803209dc34b850f03ea17b49c6857b0bde1e6c00a80130d3a011434885ff01c611d430e8f7f27ea09e43fd8f771d2a464c0858bd88ff71fec0f9800105f60a94a6983a31af5)) (q (ReplayFast.packedGroup 6 0x3bf677e8bb690b7025442d8de521e94b8eb2c923e8ba3184499a42778462006433285d1061209da1c9c5af251109de34c94510d32078c1c9831107ea2004210842304ee4936007839b248713742ec45d180321994184869928a21a64118829903c638bc188839307ea10842118277001e1d5c26e87a30a5e403a1c9c0e30b9248fa118c01904621744332823f08563d6ca59839317ba446c1ec806309b64b8cb6b4393853e3d341c9911a9eb71a643c489a50d9110ae21587e28ba317441188f5b28c217b44e84f5b8ba208c450d946092373f6c48d95d52c2d1746ab582310032199411f8c230d323d6c5b78b7715622bfc56685d1039f08040e78ca09eb70c3c7ad51e198a2552ca41924b2c353d6e34c82310032199411f81ef053e1fa450dc5ed1de508fe67481ed17b908c600c8a1b04620c3c7ad823f29660c444b24f5ba9664faa11fc3090462286c11f92432daa138c18791e0847f08c450d80191eb608fc3df94b306220c3c4b54f5b943608c400c94b306225b5c27086651eb6077c7ec4f5b80f63d6a11fc231143600644b68c510cca52cc188823f12d65b5c5b88b7f04e2078c26d872d276e018c3fa83f51f5108fe00c8a1b046219944b68c5112de31d4a5983112dae08fc26d84e104e2078c36493b700c61dc4a7b8fa8847f0064a59892b00fe01f4b6b8915002e1dc426d872d0d921fd413489a507ea4edc031823f0bb605740ab8d5b249a25caa59c4e308e61b1c7cfc53d2da908c650d838128d608c45c28b8717a20c245684bd196f62dcc5c087250c7e53c44f38a75295e31d44a18e391e525cdc81f8f9f0d6a05242788859114e22c48bb8bd117f237444ba89590f621dec1ad82a905c552be49c89570cda1de425e8b18a95b2dcc5bd863f29e22e0463a89431c72515c7cf4d139a261fd2118c3090461529e9c68582a5072d542d48b3684634a0c50d95b528d60064a53823107ea1fd44c88c75128652b45b78b7d17062ddc31f86d51c72515c35954ada8c619940ef92f517e2174c2e781250256018c26b84d31eb73ddc03e8f5aa94f51ac2ff975f132a394ca428ef30afa1994a4ec1e9271952165b78b1516fa51e65c18b7727eb31945ac4231a506286c00c830f06224c2433281e9047a08c49fa8967293a528a9fad46b28f2174c2ec938d0a0a208c0318fa902ba094c22993f52b1951e6188830f0ed20494095839f00c60b44a3c9484a947174c2e7812509ae018aa4ed38d2b15522e2ed87d0a90b254403f92532e5d51e626b800f08e6129ca68546383d21992a2bc5db098e173a9fad5b517261ec44b7896d128631443fa937f2baa5cf431f86d50d694a0e50d86a49cc34e342be4d258032199250dc0190d32398450d830923ce472c9f7812b25060c3c692528387ea53ca50dce612396479c34c80192506286c989812b061e0c240c48d258cca038e4d280e303dd286e9418e610d32006418491cb23ce286c2ff8bcf0d921c8c9fa91c1061e34929fac5ff001a428400590d70f7e53d448852839cc21a6400c9283061219944d28bcf27ea514618781eea7eb078c9f5c31112cd4c4e005885aa5070c2494152fba76e4bd69c68ef2a50739845ca86990032286c8f38bcf25e9472e3a791caa4df0fd41d05253801e457492951e789c21d343634e61aad63984a6850778e862172730c4cd003239847c0cb971ef139862c3946b0d323e045148a6d16de2ac458a8b77159a2d6431f8341040232847308939127e180c3028793118a0cdc19980a50822218443a85c101d53e0634c8f811f872c3c2df8b529f033f644ba8bf91f7e32849bc4f6f90ba22ac1734f31868208046508e61127224fc301860518ea231479e8a3f06661b7c3708f309dfb137403f4ef189ba003a717c061250537065538ca116a9359e7ed821b12da32a4628862a98d720d44514beda2a6018a315d5770fea4cf4315924b14c228744e9911316e118ae5328a2113ae444c5bc45bd96e22acc5c18b0128a22b3a2d1cb6f15622ddc57f8acd241a492a13bc91512ce379448840e3853e0e8201acb6f14be2dda00cc0190a1e090c01a868d09220054009827717b217b49c685ef0d2a37f434885db01c611d42ec81150b7a04bc0408bed1e1620244068279102e1c8c182926b0b462de45598b7f16ce2c04170862a8b4754cc93585a32bb226144c3897f1b96394c4638c6b03860a941d18fc30c725a945b14c6bad4e55425f6c243006a1a5402280190a1e2f642f7868d1bfa09dc2ec85bd24ba15ec2488013025e05dc08580810106045400a90ff0b2a17b49c686910bb6038c5f68ba1179e1c8c129829505223dfc7c0947f290e3df4a3c8d67132231d43e886e32bc92fb6348876f2a8916f612180350032143c5ec868d1bfa09dc2ec8491002a17b49c690ff0d2a1a442ed84752dee4c4c18493eb072a0e7c9359545060e0a94391876505a651aca9185bd0fa22de45b3862b8c7253aa2dec985130e372c72990e32ad100d6071824304ee00d440686772b990c1e007812b0bb100d600c80350bda09dc287848f08da2fb201ac2770032143c01a90ff2b9900d601a82430d161a3c13b80190a1e176c0719599091e004c00a846d0bb20544031862b24ba04bc041808102ee31aca4e8dc1179e0a54148830708a216f4a664307860e2e2a6e0c76f283d18ae031962b0b2a) (q (ReplayFast.packedGroup 6 0x15241698a6725fa3c8c42c8aff074622c41b2943705c6033c153830b00864c6287ccb1515ce2dbc3968bb5132a394ca3c50e595ce2e0c5be8a6d13be5434566960314ce1aa452d8cef03b213f4368813d04a61b24366885909c2229c3b882a704bd41660da86a49237033c19644bd8a3a14944ac8dd114bd0b9e173837f036a3cc435281eb097a416c33290b518c616e4a9381eb20b6199485a8c630e021b4482c87b125ea0cf41a583511236264463a8f2307460cb406793fd1505416638086d112de25b463a8c511d4e4bf42ed891b976a5a5485985ff123657ea2dccad50b722b5a25ec4bd0da219922e2c00710c512f6a7e85c52b6a41645b88b79162e2dfcb1f8ec71326374425e8a5ea0b31714ada8bb5132231d475385db17eb15f477945c595aa16e42e28ad7172e29f2204ccb518ea296c61986d117e90b9e0da82e706fe4394a7e909d081625b462887f5217241644b78c7519520ec452d86d1081143961bf8ad50b5a2b640da837f156e0d143d8896f196a53f45708ae50e5a32cc2ff86a505ce3cc48728ad721f2199482d8701271a16f487dc76b0b0543e60e181e9063a4e3450950e58b0e0dfc57081b515ca1cb4a7e8ab7068a1ec44b68c51178247d4574930512ea394c4b78c75196629044fe82e721ca1b4428e8a3f107143960da83450f6225bc65a86a506fe3cc4a5993090cca070c0ef8241063a377c48780b514fa03b408742e786fe06d417343ad8b7a4e341d642e785ce4274ada896d18a22ed284ec7b121372f44822c5bf1dbb0d145614bd1868a2aea2a2c34515790b9eada94fd13fa29045748ad515ca2b8c55b85ad0daa0d143d89179196650242a685450826104441c41b586fe3cc40da86f705ce2f4433281ed03ca4d4c27193c497a32e1c57586990dee3cc456883b10cca2e1455a8ad106b6070c84e42e7836a1bdc1bf8f3105ce19940f681e526a6138c5e88e79861a259a5e8cf3105ce06d437b866503da0dfc0f2869926a6138c5e88e7922520c344884e79861a2452631c0d5294d2f46186890e85cf0dfc34c82e7299d10264658993070e1fd4203c2531cf10b9e1bf86992cb907661d88386838b07fc87d41b586fe1a643ba81d915d62dcc5bd863f16322ad45c38b851462279c53a90f90b0e0d3c100910b0f62102420383f712de25d44b68bdf190e2fe45e094c51b060cdc39c849b014a50e40398861106222c443a825b036a071407582e7213507661bf869922222f441bf86990eea191c0ec491b8ed6174a1b1c8fb223d0766b7796e7062a54cc4b7897512da32a463a88c917f231445e092b91dba41145308a1d161e2dac1a7840b23ea2ed41998d8123f207e444381d906c644cc791436396d625b46288bb5143a298476e834f178247d48fc88ab0e7e25bc4648c75081636044e98975190e0eac1da82e718c621441b1891b0bca2a342ed92c91645411665096ec9e63195c1214edd955658f45564c6394c228744e98b6b0dbe47d45da91f910a12f461bf86992af2533c99790452a6600044ba8bf915aa2b8454d8ae306b61cdc52f8cb319f212642ff859515b11c366508a988aa72aac5638edd15c10dfe18482310aa642d4381870106fe195c09286d10e1a2dbc5be8b8517062c54566872d17a2318c9ce93b70bae1b0c270916f2382105c9894c63970a1efc57f8d6718c63d4a5e8c5db1d4e2d644c3854d21c91c36092870d273a4bd49db85d70d861384271916f0622470420b830f29fd1c363688b930e1a2f442be949697a31b445c9870d0f6225b46288b8d0bfe4eda5c6cb8d26961efc5b88b010e5a4d5a5c6c7f70fe64dfc396973c8e1b1ec44b78c750bb61c345c38b03179a2b42386c7b112de31d47538b71162e2dfc5ad872d2e9d154e18485528c5756d43fa455386fe154c38682310cae1b44315470d8bfe2df45c28b771b6a265472994848c5717fca35862b170e2b3cada8345196518aea3583810e1a3bcc315857c8aa70dfc11885530e3a141c28985ce8aa70dfc11886570aa62dbc5be8b8316ee2c54ac5857d0bb638e4aff8b588f2b394c632455384620dfca3586570da2154c2be956b2b6a18ac58b8acf16fe2d6c1a2974e8c5756d42ed87d1130a25fc6e88ca918a21ec43fa9379276a0cbc6c945538aa60dfc352850d00ba01842fe8b8d0b47578c2e7455384620dfca3586d10702168c2a985ff0c5651ac5c987b112da31449228b870e1b2f445684553a8d6168c2a9862b96fa2e0c5bb8d9d1e51154e5c985530f622e1c62991808aa751ac2d185530bb6173c2638b930f6225bc4b68ca9128652b462895b50c56575499b973c8b4726144bf8ca918a254ecada87f52d22359a1bfc2310da21bdc34c870d0e161c643c887950b463cc4184939d024a0dfc0c48417099a4e342eb9195001e139a798d39d061204942de85d306fe0fd4a3585db02ae116c19e94f312361ec44ef8a2914da2dbc5c18b7715622b345948f3116b1246e4b7897518ea2fe43e895ae86ff114c22b81a106fd168ea5b83090bfe1b44a3585a31ace3f6c3d8891b12de2e1c5818ad118ea2ec26b3d471170916f69c685d28b4751aca7985bd1ace168aa5bc1250ba604942f78b8f2bc617629f5c85b162d4b8e3e08e8c90b72c142ef8b0a84ef0c2400c866504ee1a64a2886990462078c1888efd25c60fd4210842310b5) (ReplayFast.packedGroup 6 0x180c3028a6f2632214483b87f494c30c44a9d8966935f52dc2ec471f8232547caeb8ef3135e046453092d7271a15f412185110e3d4b5e08c946d0bfe018402e905904863eac87f8de31bfa1b4400a8933130e3a9c2ed958125ae534282ccf8121392986a35946d12de24bc6f18a6112de17a44b78c7515c64164862c6ef07663c8a82cc96d18a225d45fc896f18ea299451089d716d62b8c8c08de120b2180c3028a6f17ad29864b68c5112ea2fe44b78c750bd2299451089d716d646046f08a61271a431456484f528e143162c180d3218929864b785e90612558a2f4cc75125e15942ff86d905ce35d439b873d14c228742f48b0eaac709ec4b68c5112ea2fe44b78c7514ca28844eb8b6b159246046f09471a0b2180c3029470a18b4314588505996a62d544e58a5920b126be4d78f410dfa17fc08c8ef3271a16f42e79555829a55466fe8582935f26bc00c85ff1de643ee9c685bd0b9e136c87d554f89ea2142931d1e724c600329f2c01527c9546623f8aeea4c71d3cb3349af8232547c4d795d69a67138c2398db71f6926be77980190afa498c779827b29fa176c97d909d12de25d44b68c7517f231446998ea70dda552c30186052a3237dc1da8ac7147a26bc4fc9726aa3326cca8c554b95ba37dc5615519956e27f4520951915c14bee00c8f809b8f079c6e3953b00fa4beaa9dc1db04ce0a92a9bc4e313c954965708c8b15f1548e56a8c8b15d94bee487807b00fe008c01c8c8b048e0d9404952638bfe498c37e92faaa3f558c586551b89b64ad2931c30f0bfe53fc1889262aa333cf4b9354ff89c6479c8e5830687a30f4417c826903ce0a92a7acc2315fd15de65a8577063953ce5b78b770e6e1efc53689df206e1fcc6e9803489031b643df8637194224e44978c75245638c42408eab08f6179c4c15403861e500c4b354eb8e82128c33654cd8b3e2ceaa5ec41708324c4aa5bd2b5025a259aa57c1190d454ede9c693b6a95b03542bf548598c6018aa3cc03f045551c679e8bd6a813502457a543394b2170c51a54098b8629fa9f0c08d011e10e29e2c00115bd43d600590f4a76b146c3365337a3161fa298cca6f200d4c5e2da8af497db3d045f648f18f8e23c24cec99d1e2e0ab415b8222877b1bbc1de8f22a61f29342da8a58a6131efc3018605174e2f542f183bf0fa907fe0ff874311a14bd627e864ca4df25e4423896f18ea0efc98b87d4a30331d449786ed238613ec7534671806600c4338517189b61452899c3c3261d378e23a8de30485120624086ed0c9944a66548842a2172e5c54650f98a4647aa81bc7c50fe626444a18c751326372c97f92f31c6235f460384fb05160524290903723d541664b7897512da24bc63a8bf918a24bcc7188eab1afa297c6f0924b051613ec0a489088b1b14942c6846909493f6e1dc84369e031e445fac0190af9286e24c8f00888b074497942e7928631d47559457180d08c6066858282330464ab541b597ea3f6a08cc1b51e620b9c11881190dfe19942228b6f16fa1cb487c8ae71562286c82c800094372b9c5be8aff1436392c1fd8bf513325bcc56644459e6206d408c86ff0cca0b9c118844521f3077c0f4935317ba136c794c7e3296a20a2222cf31036a046437f866505ce08c42228f2920b30f7c7edc1ed17ba446a794c6ff134a1b3426d94b50bda289a222c6ff14360a7c5ee844497eb0a7c37f81e52316136c9a9444590521f8a1eccdf31de50ebe5ba8b5520721de208cc2e72b6a08c4a9a8f3107b22dbc5be8ae7088a2ddc20582170c7e2ed458a8993132226546ea8dd11192394c01a866f1e12450424d849d02320ebc3688ec70a9a2d621d7c1eb0cc904661028ae714da28a44ef8acd02d62d642a6878105120b8c45588ad10ba20b45ea8119075e56520b5d57f1b0e05ac0518bf6974b196c3bc4a1b90524212204cbb515c90f660da8a1b1e622fd2118c309036a08c464083d90be6049417386ff0da256d42048b6f16fa2c545bb87c50c7e2d642a6877912ae25544a18c510d6a1fd4129926e881356d420487c516ea2c44564834522f21534135440988121e6e4c98ca9213910265d2975e86ff251c4ca42e7836a3cc4384823105ce0dfc33281ed03ca2f749a9911b09b6462a1bfc37f036a1c241188c230d322dbc5738ab115fe2ddc1fd924b2d3a264a1bfc1b50e1208c4611869906fe3f0cb768737289659b21bfd2b91ba61e6a173c1b50e1208c461186991e620b9ca9a8001136627f45208ae715c22adc54d8ad515c62b747ed821b0e6e18fc4b7897512da32cc65a8bf90c0a180c52f8f3328662e9c24d88310cca070c47380a106390b9e38486651eb61f8c842829f17b906d60da82e7170e0dfc5758b851e625b4c82c8f29081207ac3328701216a4f14afd84e302b6597a204cb8515a25594a9d840912dd3ca658c96d3170e2bac3e18b8116e62deca7887250c7e43e40f5836522521acc2638f29130a261c6e88e5322153ca67948e390746176cb2f832ca2531c944a289431ba2255c885d1711bf143e65bd863f17021c945c394f12a3e31d4a5745e58bce179442850e58bb2054485a454987564f82173c2e716de06d45be872d06fe2b9c5c18a6d13be53f4798840b176a264c4c889951ba231d44648e531e12416410b8b1521ca07ac87c86650da242d4763877b026a))))) (q (q (q (ReplayFast.packedGroup 6 0x48fc0b08979108e25b45e0896f11920fd421a8437070a3c6c0ca811b194e0b92aa5c0352bb220442c485db213a25bc63a95c10b7e552a6afd09d12de31d46af84e10bb2538c2c04d5f8016003c4b947cd9de64e342ed85892bb200d484e896f196a20441f595e303862e4c3e68b0115d2357c56747cd98ea24bca9295e5279230a43e187cd23c62adaaf1c26327755786b2d92b3a9c6160a2c4c0351de659643a593b7256653fc13486cb1c6a1384211858924a616a49ee55ddabba184406b535180be4d42aeec74b100930362718c0cabb33bccaec8f410bde52b2aecd2fb1de5318e02e8c6292e725cc4b5552386d6576408753eb962e4faca9155d984820cb2ae6c60d1009571e20f8613101525ce4878c8b12e55706a918b16ab6f2cc459e8ad9220a2bc2ad8c241022556860768036ab3f464c967535189b64d42acacaf519162b72ac6c801269e1762ac3c5ed17e923465fc8e530e622344155877a8a9f02ec2a755858bda1f9c3f183d5231614442839583acbe160aabec901116155de5dd85f30aba1f9a9fec57f0afa44c4a164eefa7fa3bba88ad115158555a62f893990fc9543e5ee87db05ee114aa83c2c5037a0852a7ac7c70f2553ce6e88d92a9df17c43f154af89c601f2a4fc29f0536091aa42cbbb0fd151c62da8b26810f1c1c04382eb26d61b3429c8770a8532404446540386ca0f7c2f68bdd0be6079cae0531993ca4eda96bd37527194b3622f8b5682330d1419a4035806a046434f51d98dd21784753510994fa29fca838a90a0d729f453f8c8b15294116593845f165540de59c845f167900d601a956a9f9b02840614f9b8f4644243654f05903e1fac22d81a119ad0996964950e83c309940f093ba9d6b0af43d14dc78ca2315c04b44cd8f8a18dc0e883411942133449c4cbd8bda3b5499087e319ae3ad40a79428994b003c2c44a619e821d3c7e6471fa73a105c22b44cd925e32d4835879287a30d940f38246806b00d41e884cd0bda298438f8bd1acaa15f2530c035099a17b408c85cf1bfa37ca3cdc89f22ed1c7e2f68f01231d0f663e28f0487a300d437c80190e3e0f6458a83d117a21e6c4c988b714c22b346528b291a761fa42c183a3016a54f418d4a618df2006499b92a10f2e45c23cdc79b14c12f462f692d68f371be400c88390f361be441c939a87a30f6401a83d113a129865738a7729e920e65ee85c72c551e6e26d85150f2e1f8a38fc3d9006a2c542ff83d125ad17a6497879323b219421ecc0350df200641ec43d18df200642f685d30b9e1fa497c87e30b06136c3c4876b2cb60f5ca714231960e1804585420994b220e201ac119006a08241188b6529e62e0a118c1192a3e575c7e18035041251ac12182311326372c6e893791c6212e452f4363828638fa121c9bb14922c4439b87f3206e561a118c7f30e6e4de2104d4d104860d8c5738b59295e2c5401a8b830f7e2dbc08c8b650c6e132c5368a2913be13342b286a90b0e0f447c689931322372c6e88c75119208246f18d8f218a29bc42c883d114e17a4566858304620354699969a8bd321fc67781d9120e029c08d856300da001412f4209925e31d46c7820887a32b9c3df85db271a17bc37e82f900323e344c989911ba231d46999603061a371a1b1c4cd04862dbc08c8b650c6e0d8c4c98dd11b96378c38f8311061e259a1b1c24317061efc26680350fe61c8c188830f2806259c37e8f4109c64e348c242438232547c266836304860f444c989911b9631d42df8b5b16a618dc6f185e91c12552a1e8c243006a3e34b21424386c6090c1e88993195241143d843d186c60f44acf471f89c634cc09285ef0bad0f461b184cd006a1efc3f98723061e16fca68831112d2138c36789e504de516c9db4243899a52bc08c83d1271a15f41218dfd230a3d021b1c4cd006a0d8c38f879b1f1a2b5238fcad5161e18dc2f489931f1917a66e58de31f010d8e58b87bf161e00d41848abb161617a44b7896d18ea460462884f51e7a0d8a2f4cbd10f610d8e4dd8a4910a22c5c3df8a0519c61fcc3fb874308262172136c1cb2d8908268629318806b046438f8a2914da2dbc5b28b15170618dc3df820916ee1b6439b826d1652298456685e915ce3e6c52d847d08ee26144c3897f1ba2251c62880350d661fd42928363099d17a63df8b7720ee2dbc39b8637162a29b451489df070217a449c8991006a364c3fa8525056e05d4039885d114e32f283bce2b174613d265ec6d922ee212435a83c3128a21446e58d8e94c32dbc39b8b830bfe0c24573840785ce4cca136cb6f16ee1cdc5b28b830db229b4514847f0b664c2ca4f8e31259a14940ba892d107230bc15b8d9284131c7c5c187bf0bfe52bca389485159a29845738407271a16f497c85cf022a136c2708063023e048c98989670e9e0bcc136820924c60fd4368940c880f2b9c5668b6f04f61bf45ac8cbd0c4625fc46383b10f7e102c6a7840703b132f63018acd15ce1efc5368a2913be17fcb0185db0bc2174c98c9077022a53bc4c84a61959a2e0c5368a2913be17fc9db86fd05f20064a7f8a6107460f2c57f8d672a7a32f48895485a8e217fc08c9569271a4be42e7963909b65212ab4d4710dfa4beaab1c5e10dda3a9a2cdd25d1342166aa5bc8d1056e1fd2a38c71f13a14b5e6528b2887a31bf41e850778f7e) (ReplayFast.packedGroup 6 0x3cc44b985ef1d0217649a8c9a12b4d4ce626980350a7a14e49b18b94a5670a4c5e74f01a566494c7178f00a63309dc79881b10d4a43ec77952b3806a494c6af90eb21cb138c97c90e527c943ee87d926383d2416a921c7251e6200d477f8d5f0f2e17bc9c681e90cca1b443bc89571d02250c2ec84c71f39134eaeb84d31de54166b33968100f909ce04284e1233a1b3c0e0827289a700d40d893cb20b209dc01a8f3109a620327cec63f1f3948fe2f7938d216a416c14986c889a71e5c20f841d0bde17ac2698da890173bfc4058596a33b13844f244d3a16a134a82cc1b104ee3cc40418973271a176c35281e920b654cc33286d10fa226146549058a2a7454c404517189c2287a8a9c2cf1abe165c24b936522b942760bd818502213e06af287d10faa499c37183ab15f93d6eabe82e29e03174c0bf859698ef505c2cb4b8f801600348ce8912935f0d940ee832c90230bdc228480b883a357c8ae46ab98ea250c3e98c090d661c9457292fd15f910ae3e1940c84ef1a7c0d8c0352cb200d40d886ab085609da355c0352cb21aaa3c4c96316dd1aae4d789d1006a1aac4088cbc8d5726bc5b7803503623cc45c78b770c7e2b9c58a8699156231dc3558f1b1676127c7548aff0f124c4c20f923e8f131d6420e880a8d5726bc01a8b6f03623cc45c78b770c7e2b9c58a8699156220643558f0115fd1aae4d78ae7170600d440c8aff07561e245b781b11e622e3c5bb863f0f921a645588eff07ea1e5c2ed8963117e230c63a88c917f21f5c1c386ab1bb931de01a85d1006a1d5c0428083135e2dbc0d88f31171e2ddc31f8ae7162a1a64558881915fe31dc780cb3b1dfb127c754c96317f6360a71ace81248531de2128efe971f1d2c37b8b8f0cca202c63b8f5a935f06c401a89af085638d4754442b8e1210aa754c1b1135e00d413bcea904ee1e144024ea98f2209da73cc31100f510ae408842a935f00d44d78e358c1a2e52699c74b0dee4d44aee86c92cce3aa48a9962504e5338659194f92a4926be0d88f31006a26bc3848da51b4e2f7414f8664935f00d44d7923e98ef07b47304c6b8a0a17625fbc54106652e7654c8201158d2e3e3a586f709a526be01a89af1e362e524d7c9af1de507663e181d8935f1e243c881b11e62134ca9995d703623cc43cb85db1f0200d440c909d18ee4f223cbc5d30b060604a7144d3a9ee076e36481b90cc906c601a81b12566076a1c2cbdd0e224a920edc0352cb206c401a81db083648fa0edc035247e0e1401a81b10842108c98981db0ba10e46270879919c22ee20f0c4e12631076e3c88035070a06c4210842326260fd45c18b6516de1e5c5bb8b8f1676108421193130f221e5c5bb86d90a2e0fd44d78bf10ba6173c77e812507220e742698063277607840ed8acd1b3a2ac4a9e8eb8935f1b643e086370bb63aac8cd89851316157c45b8dd5108e26ba5c7c7c10a2e2dbc58a85a30bb63aac4c2898b1b9622dc6ea88471c6211dc4d7c30915fe29b44ef8acd1b3a54f47469287086e0c6c04e816517ed1e5e27094ff135d06c60d8803510223c6c65e8b8e8d47107c20e86a283630e1401a81b110321e5c1c281b1006a107c20e9313103217423cccf4123cd06c61c289d1006a06c48b84797a47e3af439dc759100d1a8e2e89312836300d43c496bf03620e145c18b6515ce2bfc1d58d7d130a372c4c5884712fe231c6e88dd518ea5cac23a8b5916de1a8c59d8b8325e611d458a849f19f211f423b8ccf0e761ce42be83f515ce2e0c1d587c314da28a44ef938d04f605ac1c4933911164e1a351c03510020fd457f8b8315ce552c5668b9715260ae61a49104836306c415c402987561f0c63a88c925fa0e1c3688028857345c401a41b1806a0e145bb874b16de2d949c98939036218344008ebd16761e6458a849f199e07dc1688263271a3c020d8c035070a2ddc71a838517062bfc5bb8791006a2d949c98d33127200643cb874b16de1a8c5bb843d271a13fc4b38b3b003218dc58a849f1c92333c15c8b9d15ce2b341fa8b770f8628a44ef85db271a10f4b0195eb04f613fc4b389850362026c483825f0abe31aa699c939003200d43a5838515ce2dbc5b286371dfe357c931954b159a318c6998e78aa9722fc2cb80df1b0d4e4e5738b8315fe31d464585db1e010e1601a8385103245c297dc00d001e244a959d39317ba1c441eb8da6870b00d48b880352cb20e12919c0f10b2d22f6a558b78870b1e241c294d1006a3bfc1fa8309172622f26d4d623001e36a21c2c035070a45c6a688f1b8c1a48fcb058d5f8c1a3b3a653d5330a665a24a2c94ab0db24bf4577936d15e92fb6554896315ed0e1677983850f224bea1c2c03510221e4400c8385213a25bc63a8bed0afa549ca9985332d1251643e686d915922d5490e8b2497db31d4a9985db0a662d6c2df95c08b130dc422c4385870a00d43a587910b111f36af39232870b0e1477980190f9a15f24b9d2b30ba51f3601a881926a21d2c2f795dd17d90e1601a83850e961626ae694d0870b00d4b2c85890f2e3bcc00c80350e960e14351d2f90ba645c4af043858b12576401a909d12ea2fe44b78cb518ea1a8c10b881107d63bcc00c874b0eea176c2f7938d04f613fc3e68d5f2a962dc45b38b0115d22b3c5ad8637074a0d5c6b08d33038625cc9dd809b04a6)) (q (ReplayFast.packedGroup 6 0x370aa45c451104d51960a88e80a47b1534170923d0ce54fd6553917b15e94f6e0069542a7974eec57153658cb63b1a97dcb75155e540420441db8cca52cc0f681e526a61384ad1877103b54996ad5845f208a519458951e984621a827c1c6e308be2cb458c8f83160545168a287d0889b1134575510b80164bea7c1d52f1cf5120640b8809100a107420f87611fd511369328ae4846309cc34e8045089a342c1188ae115562dcc2408d73290600040bc969308162a344c9834d1baa49fa240c23116462c3c2d98b52846311341398d0b0d3a011434b8231163212046b98b3f093e55e459f8ab502f238b41008a97127e0d3407291e8890309cc2268d0b2a5a08c6139869d0d2e08c45748b171ae62cf424f8b5b16ce18dc2408ab2846311341398d0b0d3a011434b87851ae6442c1188adf28ba00040bc955a84631a74a6e8045000205e49b28f83153e2bb458582312a122a029b2cb3115462bc454282d726a332ac4b14f839f0629e42d58aa69f07127c31b85af1f0505e6069836f02f1442e1398d730d2e20848858b5116663fb42d58a8aa21709cc4108d730d3a442c54f8b0b15aa2c1c7f68a8108160804072834d1a424c4e6eb8338a217442ca6d525fa0a224e2885c27310421a747f6910b2e162cc2885d10b248716bc53c510b8c6e16bc24f848115113e0e7548a7e8f0b35ccaa044819a42374c6c1444d84e61a7434b946d0f0a12044108791003211345708aab16be2d4c5b98b6b161e2dc457c86d907564af497e972b158e262c23f884716460b5c885444d84e6120441087850d2e51b42268ae9170e2de458b95571602392c4c98dd114be33dc24c85951679260e2e08a9689031e1413986970d3a12045708aab16be2d4c5b98b6b16e21b643dc833d13062b1c1d881d11c4a296a4c1c33d06d2340c57c9373151912063c28273089a2ba45bc8b1716b63e0c5c385970b2a1ee406f8499067a297c49f88c5203d11363c282730d2e51b4a99869d089a12045bd8fa11ae62cfc5ae8aeb1632127c53a8a3113ce2ad4716924312722fe423e8477120a24bc63a856114de260a780ccf71d0f0b9c49c4d739e02165a240c2730d2e1a743c28481089a51b4a998e87048635cc13995330d2e1a743c28481089a51b4743925f048708c4121525f84e61a5c34e878509021134a368e870e6e0b9c49c8e490d893a1ea99859509323a1c57180011d2a497a743c6d90e6e297c67e893908ea31d4a45857c889b2da42268ade890309cc34b848116be2d4c5b58b23161e2dc436c847f26da2e8c7b8448189022cac58b88338b662d6a240c2730d2e1e1434e93132e8a09cc34b869d0f0a4c4c4198a9f137628145248b1109022c62419c2730d2e1a743c29541262620cc74385b316a93a1e36c87371d0e4c2a419c78510654c4e5928b2115422cb45f582e712723282931c9851e45497e5718aad1d522bea921c6d91c6233f44968737185e38b287dc01301e142f62058ad69e0316544d089669dfb4cf45684c4f96221cdc58c4beda9362da25f5cb250e6e2cb23c2c2730d3a1a5c40a88091e36174440287230eb21e1400c8c4f0f2e176c2f585ef1b52107c0c085d9098e2fac77e8ad9167a2fb43624beb95c22d7c5b58b7115f21b646038beb25f93bf6a3695331abe2e2c4c28532971737546e88b8a9abf2ba458b8ab31dfa2c025f6c939127e250c46295c1180e2fb2627c273102a3c6caa04b8b99ee524a405c71329dd1b0e99c95c689a70d045664277a17a360a139c1b109a609dc1398b7d15ce2dbc5bb87c910161b0c58a8b8b2b162d642a6924326724d925c5cb8316de1c9459d8cf91ba225649fa49678b9e497c2ec480b89a609cc13b8f3103622d6458a880b267255cc627480b836209dc9a894d08d8706c4352427384ee3cc42698ae703622df45b7803504e61bfcae8866515fe06d456683a50d863fc455846c38dfe199493181df17ba4d4c26d941684e706c4352803504e6173c26d85d317724be45c584d304ee3cc436187632626047c93180628d87136cb0190b50d86047c091931312ce1074249427383621a9401a84d304e61d843b182771e6243ec58a8b292c663cc487d8f0084e7134c13b8f31247e2ca45c58035162a58cc139880a971700d40d884d304ee3cc45c193cb0ec21d8c9899617171606c401a8d5f27b5585e87d96b6a79706c49e5454f8182153ab0ac94112a9580eb2d9059262557fe20e841f2625502e3e183ab25fa0fdca0553cba79600d2afbc2d90e623bd2af5cbdd0fb657960f68664abc736f455c557595ca2a6c6de8ad2a6332bbc55c8ddf14fd134e26981b1263209dc7989575267255cc77955e18a72139aaeec58318c6320444dc89b0fd157665b68afd12c62abaae0cb6b15f6258c556557d802a58ec778557589a606c413b935117292fbe59b8bef151d518e5aa8197151d4d4601a946326a2173aa31c0350d4a20143ed8bdd1e62518aab9c5ed12e5552e1a58afaaa4b2cd43928b38a9f3020caba4e35810638d2a0bd11b0ba60a7c61ac14f00c5058e21a84370552058c61a52f589b61b1a27dc4fb25e950365628637158d4f5e57e83a515954eee6049716a72731d4464957327ae33ba9c3c53d0a7211cc03f5339810602043b649818ec22602242c6410909134e77984d303624c6499c876d010209dc5ca9365806a) (ReplayFast.packedGroup 6 0x15348a2568192c62acab3dc963154d59c67328b5cacdb3564544565d86d21eea6c6c5611b195956287865eaca30004b26ca7d15ae16dc56e5645917e3d22b1fc201068e0ccab1ec6f70cbe1984acc9054abdb0fecaf6563b934a2f3ab19d5eb069229eab13c6f70cbe1984acc81ed03ca4d4ab12c1e51805588eacc9227ad3206e43664969a44e25a2b0ed4f91019586e1fb8a7eac2f06ec3305603ad3e2bbc54183492c05581e40a880900421edc68595c9285f0c8c3314e6b8ba6176428284e7285e39aab01cb1f16362bbc5419105a20a57f66558d88abdb0eacac54d8986923622af5c33f068629faaf1d351274957464c5884723ad571e9fa8b5685732bbcb4f82b88b4b2bc42d28a7e9c7b118c71e55b99642301c59252cd96b62d445a992cd16b956961b4837329c941168228b2085af0b5c56b55a3920e444aac5c355017e26b64d69112ab130cfc764555b9cca2cb2aa1d4f51321545680f8ab485af2cac596969f15422a0c5778bf719560b5a96dcb5116ba2a9c57a92db16a953865a88b1f16ba2b0c55384cd16a9535ea6b94e10bf9535e28994d6a9c305740ab845aa9af142c3d354cb8f6a008601087850bda15fc2e9857d029a00645dd971ca9932b6458d8b3115e23b6454254c796662afc5788aa321ce2cdaa60cac50da62b22a4fd5e31531513ea608b26a85f004caf085d8a7c71bfc0ed5393abd64cee842880b23154bee1d28c24a4032c9c9bf94c0a14b2bdc56f8ac516d22c845a88a8b07f63b626c5cb19165a4b7c5ae4cf995da2bc42d38af4992b34d440e8369215a33945ee8d0301b303649ba48cdab6a4bea387cb5116ba2a9c93e8af48d87206ca178bdd2745128e38787e6804300845a98b0f1ae65c4206cc0ad01b1120659182738b662c3a010cd732922008413984a31e621e141188c951ae61a6c99d9533268633e424093cb24021b543929514890309cc6b988170d862024402897307ea1c8c85285db0a72176408a88cd15b22b5424f8480919b0ec467788cb119a37444c58d8a99f335cc9a1827315ca2ce45898ea916ea205c67c534395962b0c55d94c929962b2299dc4a300423cc43c2857d0b024e34056905b03c60c4a900cd7324020ec499d9343153e2a8c55696f91ea94d0e1d88d730afa16042ed80b52792261445b8dd106360d4c11b533b87622abc57e83530afa16042ed80b5211e4f2267cc809100a0fd43919393127233e2900cacb2346480293cc6c517f649e2900cab715322b249f18ab8931f263c9434ffba2ba002ca634d638402513a64acd7304e6128c01094e0894735cca4893432ab609cc3c2954304621a842b280210c6e1b8c2518ad91386283455f87c307621f4c6b1898515e2372c483940b192a193423180a71c7b072c2e244a38dc6128c56a8ab715ba127c2a6848115a60cfc71e87232b1138f61dd880d1ff6176cadc8e3d24013fee99d94e88903205c8b48481101229f457183f501ca0d0c9bb44a38f861b8c31b8d630f9a26144c3897f1b9637546e889071ca623444638d750ce2157c2b08ffb1c9219b433790df15762bb4251816b87ee05aa7fdc9851b9632543718d7512fe231c3918725101a0fd4a6b81d90396074c7fd4d63902e45a41b98809100a010c20f872329d249cc2ed938d1eae0bdc4c2845b1ba2358ca4f55899c023922aadc2312e29550ea48823126865c5422f94a4aa5f57b457447958f2a56acb00939708be51626f5c63708be2cb458c8deb16b9542623f8bcaa9df0d045175265adb62e023cad26b2b564e5c7539265130e2d8c5868b510f2a2d82a4dc2cb042950d65bf872d170d47a65b1872d16d13c06041968690772ba45958b8716b62a545808acf2c6e3b62121c5130e4100863c280211e6215f412180211e621e141398231271a07b482d883b0f660da4a77483b8f0a4e340108f3104e607b482d95330bd6090c6b9830b18c61a6c118883b1d420334a848e350cca12d4368900f098e3aa478093cb16f13c0631f8f9d0e4a25145c5cdd117161b12754cae516722dd4557947315fa18fc754424384e61e140108f3118c61a6c1188d7304863c041b48e092b113c0601087851e6215f4139878500420c2c1188f3118c635cc121869b2a66526ca6d971f0bd64e340f6883b019a542471a8665096a1b4480784c71e023e744a289431ba2255cacb8c652e053c065bd8b11166e388c5aa483b83da4dd433242439e6242d40ed40218f0a09cc11891e906da550c2be82310f0a47a4121827306da550c780926b2a660c346318d73042e0c542ed85eb271a09ec7508b970616542422e8e35096a11cc263883b00422dfc5bc95fd286a3e7241dcb63161a2ccc5458af716c222bc24f80e50d570d249bb4021a8da1f448cd86ab130a25fcad289391b96231c01096450ce208dc61483ab07ee502c1c380a7035a20eaa84c07b00fe01f46d44f0184e60c2c6b9823118c60c34a84807b12d601fc03e8017121e25444b48973171e1f0c2a685db228a1c8cb03880c848747a43c282312a5e54cc6b9946d26863e3ca48955b2b6a090c7809036aab72e0458c8b3f29b63c02a97c27306da08c4a9795439bfa58e400c85cf090e1c842bd9374aa5f35cc1188c632a120c34185958eaa1327b471a84b4a9df202440294f9214940ae8158adea9bb5a5c5b454dbab6a1c945bd549ba8fe))) (q (q (ReplayFast.packedGroup 6 0x57fc97c95bb0bfe5f22732d2031e9a1f2cbe58e652fa30c3cbe657cf8586093a732c7cb259a56a436895ff25f217fcbe48e64af9b0c44ac757cba4061f2c41391acaf931f2c51f897f18a22e32a6fc51103e9480e7a695412406537c41c9576a4073d34aa092032f8e42c496657c7af8e55deabb9568af8f20e4aa05203a4062c5c2d992cca40746b441cc30f062249b4271883917761f6c8c24839981a20e471d4f4d9e9a209caa097c724060c4418780450f6a49b479884e308e652ccbdd90b502ae04940ad85d90b26042abe3cf4d104e3bdc90157bb9c425eec2eb4f4d89a21bfc9cc8f4d0fd15e8ebd1962aaf8b116c20c9272af87423c3ea57c18836205c1e780750be24efe9df87e0af7f1504a3757bd89c2175abddc1252169239620087bf1e6e34145d3930917aa262c0ca83bf11c95ee640a891caf6f48d44da4eed96be2bdc5548b6716c20b843e087251dd941ce5b18b5f16a22d9c8398b0caf6b2bbc5908b27165a2c946e68aa08e1f2d4c3878b56af67540c5b457b1ab6a1fe2bd7c36d17895e563f987bf2f2a2c02822d0451645537ea6f8b86ab53138c71094b32d3256a48b357ad80be017438e57aba6362bb2bd4c05d03da2f9ab6bd53f126e36f2268c70109b65a64b6a8e212b5213442ec812d2dad08fe37f823f2f4f199400c8660ab1b0e5c40a85d12f1a4f724c0c78b2f4a108c9ee8611130213843b088050e065632bd2c78b24825dfc9ee4f4d97ba09a4b158f4d2f47172c1d057a18f164904bbf8094af3f0edc4a4579d8e465cbcbc3979f170256d437f979caf3f5e1c39186470e4a1cb4a3397672f3b1b1c364959904d209c45f45783872e20542e8977b2f06024aac6cc1f2b1a1b3abcdc78b24825dfc04942d987fa0b6421c57978a9a5e5abccd691231d5e5e6168780af2b2e1ca4393569097212c428803f039a08aabc9c6d10daa2d543c589812efe3292bc8ca91072e20542e8978d25115d9634b87ceab470cfcbb295a2af1f2b2c1cb88150ba2435cbc6c6132f17108c40457898ef6399c21d5787901e202e842880b27315e16374854b0bc21de47748bccaf07184c4045569aad21f8abc0d77f22161e2e188878aaeff0c3cbbec0810c265de473c577b8842108c049577989c60c1a3c5c76304de1e2c5dbc4e30d9d0e76308924109c21d845db85d91c5e090c1ce86caabff38bc12140e99ba2375407489070abe158425088350cda1cbc430438590360e148c755a38f7e100419f95a29b2b51ac5968b5d1b2a2e1c7d085df233540de81b8b32a08b41145964fe58f861f1c5c34ebdacee2bda39dc7c71fc91a8e40c86a30ba23af4aff873a8d4720643518808aeef07ac1858da4aeeb1bfc0da96d31e6219926d2c251049a0afc10a44a389463692bb9c6d5206a4512b13c6972c4d5dc61b68be4915f205448e97210c6e51b45b38aa915ee22bc3a589632edf00a445f576daa7e2a72bb5d1d71509357e6af8b3caecf2da437f8b7aaecb19ac8e3576196aa5d762d98b10aeb7264453b5121883a4482b68d6d10bad5d3e20e9700ae6b002c0079734ae03205439d5543ae0227da7ddd5431f755d362b7831aae8b1c94b4d57379fe22a7a4a8c00b001e00344a85735801a25ea7ffc33f012e0c6c0e58ffeae5f206c769572d8d3a5a3a77bc3771ded267e3cf899f0f495c8634b8eacae3b214442a882d111602ec18d831f06a6075a78ec01f1e39562e1dd958a90a71cfc42952ad94ce4ab2a7dc7ed29f537363698dccabbb4e4caee571786225d325e8c5ed17a11f863f08d4ca6df0f749b757118e0e58aa221c4ab0885506e1b5941aa8cf1dd4a335381a5464e026a3d42b1a8d56f63ad95cd24b2331c402861700f21a2404482c70d9e53dc2839348a123437c8485495a92a15f2a9cd3992b794ab63e192ac9a67479c69952458fda4912335c0310cd50abe04782ae9b9b1f146e64ee39aea3b8a9a1c6692685263e19f898e8a931f0c2a44fafa8d654e2299cfaf0a6558c6211963099130d646444ec78f8e3b1a83cc7c720f1082650a8208aa1f4a8ca874f6f811e3dba0e7c353039d46ee00f91baa7831f04b9b53018a724c02927c00f249d1f863f093c0a6fb08049be536f80ba4dba728c3151ca12e3e0078b8ea0ef1f0483b43918c220e42b87c57b2e39507600a941c90931f0442456f9802a4d829b1c60d26c540366a3900ca9b717bc0354a6180ba29821e8c2f707a1519e33494da887b10f497c4cef8f8633ba9dcc18928cd4e0615193b8a4f7144c9c04449889249ea5c8c381172158ce2189632a1f313bc87c553d862a54f29a3c085268d47ae27791eaa9fb1fb4a7e56bd82ee5af293bc46f24ed4a8e15192a2adeb0234047843aade71bfc33056ef88061d0c3fc56ed8c020f628f3c6f723cd5b9e04f96c4ad5b5ab45858aed15763b6454056dd8dfe197cb118660ada71bfc0da8660ad7f2d7c59196bb96a65ade5b68b6b2d362c3a83cc3fb1c9641e4abf56b3a14e2bd2b53c5070e355a9657a8afb2d362bb2b51caef157a0cfc5fb569f952e2b4476c8b02919b2e044668b6cad3b16dc548569b8da64b7ab48c5f10be62f7466b87e50536256aa70d4e116a5256e3d3895b01ad5a3e40d87b4a993532455f5117991648d488b42d785ae2c7ab45c5970dee198405881bb1eed59c6b388b2c9e0f197c7838472ad0f) (ReplayFast.packedGroup 6 0x269c51a89f1151e2a04b0d8ddb074a48847ee9141040609f4b8e427382d602643c285ff2a820e3c1398add16a62c7c4e58a5915ea2d445ab8b5d15122c2c3e38cc107f618dc1a48ec909961e4c4c98c970ab637548f8427381320e3c354816b0f0a085caa085ff0b0e1714aad827315061704582427384e640b418a85b70e5a29f488489f115162a04b0d85e88dbb2bac4ee969f16591206b5b8af8871f1a6cb6e416b81321e1410b85ff2a82161c1bb87bb17ca1204a9a9203191256d44c995611b963744a9c84990b32037c0b583150dba0e3c373cb5116ae2c2c8678b548dbb2c845938b2515ae1b4c9b2438fab6a32244c98dd11e1251b43388dcb132254d41c78b6316262dd423f8c2b0f263dc436e91ba871f56d464489931ba23c24a3686711b962644a9a95df2eba17744a186d3183a30a412a91bb0f2505ae64489931baa56d4ab0946d02d61b9c175838f080208e456146e7a17a2bbc11c8abc871f0bac2008239071d120610b85870d52171418a830b2a5a120456e8b53163e285457a8b5116ae2c2c66083fb0c6e325c23f89930e76080c6e586510c9a1b9c8dd448189022b4c5778af914022bf457690b315ee330420585e988fe15349ae8ec70c6e264c10186e70e76372c8dd8650890312042f490bd16422c9c32d8ad70e5a3b1c3e386d11cc6006424c859913da03b44bd45e98bd240b62d98b128bd3577c3e38cc107f6264c6e585dd0c6e398c24c859901da00dc6f189ec8b8b54b40b5c5c515ba2d4c4e58a5915ea2d444788b5716162b0c66083fb0c6e325c73189931322132c24d8dd5119205aa2e2d02d0bd22c8c4df8a09217a2c845938abd15ae18dc64b872d0f8e3eec10190791cc611a405385c48bd309cc90f8ae516c65aa49eb8a69144a276c5898acb0f8e330431b833f08fe132c4c98991133217a46ea8847250e0fe49168ba6a43f577c66089931322266445b8dd51ba22324423907f07f61f1c39683a520f20e1c6b28d87012e3c2419f81950146487c0b1570380025b5e56a9223153501de03b93d2ad7f5d8459256bb80022b4ab5bd661151a2b1c76c8ae0ad4b51acb6b8dc2ad3b2c8c57795bb964a2a840e78abcab672de45678b71039e2aca732caf516ae2d6c5aa93c11585036e13a83a08133036c73280990f294b2e2ec92cb0ba5026673280db28d6209c3da869b2b5602642ff8c89132626446e88c752b5e565cbe483092af60eecad64099aa821ed479885950b2e168c4d08e2f0bb2049404c80631a06144c1878be8ab632de45678b0116fe439c5594795a08a51b47d790730f2a56d4b5d40db8622036aab0d46d2d7d480eadd8b2c81bb56d457b84011739036e73280db2a82037490185ff0c1e03c42cc8499235759c464489931ba246ac5918b2119a62c9a8d5d5b528da55848d58cd32d3a2d5aab0c66d16bd54e6a36866d2d7d480e2cb9203013203c42ec85d301064b2aa90ce1f244553065918b2d174a2c925f5c60b0c1e55825d2d5b314bd2e765af8b6114be374c74240dd81b6399406e8b2315de2c845938b2d164a2fac36984012a4226547298ba481bb399406d954101ba2e728cccb6b07922ab2745c33f068e2a625cec70f2f6651b435095bb0f7656d419e836f05d610045ce85ff1912264c6ea8dd12d6e592c3368c3f04712e7620085950b2e126406f8e8b04722e7419c4e8bab6a230c6ea8bf9132633447428b6a81bb0c2473280db2b761da406e438f95962aecba28ac485d72bf4b528af6848b53045654239867e0cd206ed5b52a820ddc3dd91ad28da0c3c9368e8b0bfe183ca2d8c89132226544a18e5305d61b4476d87db2a720ebc06e9199098e1f1435a81130bae094c122823907360b42175c377039217cc5ee85c901ba069424a82eb2b620e3aaddd46d16e62da45ae8b8116325d145bd5539ab6a32244c889951286394c1d787c50d653a2e187926d0b2a165c2d18471094e03bc8ae85f117ba54e43ed85d905d60e6cba1466783d2199a644d7b12e7a5ec41ec95d484c314d42ec40db86123994aa0826116462bbc55e8b2d164a2fac200833f0f8a30e406d854084c356ecaa08311061e0c24732926d2f8e17fca2d8e8b0be62f742e48c81092a09841fa82c1071e070cb818ad116e62ad458c8a9704023222b81d7b113263744acb97c92f965b5e2d99703161d0986aa08e652b760c2418783112f8e17fc1308e8b86220c3c93683090c8e07243688c81024a175c238859901be3a2c5b98b0317022ad4bb3979d2dad5f4649b953e9d1756d4be48e8b2f972db45658aaf039e2dd2be4caf9153a2bec8c9c20128dd3a2e9ab8401132626546ea8e53066a36f419f8a9884c356ec022954106220c3c93683092f8e516c2ff8e650be217cc5ee95390b9203748c982610742510408583f5067a037c745826b16ae2d7460b937b18713a2e1848e8b2f622dcc5818b81156a2c64bce83352446394c4614e8b9d16264a0e4c1c90fd2135c9cc57c7a4da16542cb920308da11c4077904d0b9e17642f885f32a723c4c0d290850f665102addd5410612036a955c5f317ba320479d40db8d360c441878be50f6a49b41bb80db2406183c0d380f10b3211b432f8c810fba1f6c95552038b2a165c2388f4d81321762732c3091e9a3994be390449ccb3d3490187cb2fa239947a692030f964b341c095a90da2)) (q (ReplayFast.packedGroup 6 0x26477c860f0c1617fc14d850d061e3c4c6c5d2cd249e09bc188958f09c62f3c36786d10e46362c5b98b712d6a384a6c5cff90bbe384c5c08b690c6e362a7fccb6716fe2c5c31b92de9e2737d404c42d7aa8202641b9829b0b460b5c6fa879510420bf434e94d69beb0dcc5f247e1a466020c040812b00f60c1c13a850522dd0b5eaa0809905360dcc2d18e2f061e0b5c3f0804317ee1a746fa4bf7aa82459c2d195ff29665f323f0d541061e026414d8c7d10420c442d184d10d8717f409285d90b2e138c01b42d7aa820c3c04c829b06e617145f2859722ce03b401b85a32bfe52ca14dc373103a34d41e780751fda2f74a8782f72f8906a640e87e100e902660d487850bfe026414d86c305ae2fda670cdd71f212fdea9694fd1f22264c4c88dd518ea524c5fb8ce116e12fdea7e8f911326375473485b3217a2bbc550834717ed39a656e967b15e930a6574968116010b5e04c97af053755040d487850c1617fc04c82d72e5e206c6148e690be217cc5ee969101ae335c34e87e505361e8c3919579000214545704e698fce1f8c69e8cd7029e175c64bce6d09cd0b5e16b85c529a655e40008f7d265e5aec54d920d1f21171634e8dfe85af59c441d94fd05ae3e444c8899918ea211c9e685df0b8930a6aa081a90f0a183c305809910365a3c990869d17ba171c5309164937f343c7c1470d8bbe325a02bcb71159e2c0402b8ab28aab138ca2d874f242106a6184952d01320e142aa81a90e1a0b5cb4e8555214e10044df8ac715323bf456482011d0a374c6c949bf8b6e2a3453c81cf151d20be2a0882f15111c360d485552a8226fc38695bb164526fe57c8a9d15f62ae439b863f068208046ee97c9127e17fc4628f250b2d1c362aa8099070a06a4aa089bf28d61c345a98ac316aa18fc7a6470d8aaa02641c281a9137e51ac2ef8c290bfe1da44c989911ba231d425991c50e1a2b1a614c55501320e140d49541137e177ca3580450b4616542cb8e2f1342037c07785d9024a3c4c0d280630226144c287833d1cd251b46148f4d12fe2b1c9be8a989cd31a5c32f49bfab662c020d4c5550132550421390b11ff239a40d489bf149a28245778b2115062af4876827d0802457c88941a9aa82109c85882d71cd2429c7b9945f20fe16dc1dd81a9151a41b45404ff9813242c4aa084270aaa01141c091090f7e44442ff860b0c1e46ac7fd833d1ff22bbc550930d15793fee3dd87b91ff61e448e551ab8f7e2bd4553930d15853fe67fc85df0f7e1004682932d132626444cc8dcb1ba231d442391c526224f844fc8ac715322b14a068abb0dda48ac6c18c2b093637a28a0c1d107763892888d5410b4616542cb8e2f134203bca1385d9024a5112884cb2b16ce2c5c23f9488a163206cabb502d8db22b227cad0b116551556a9680990d3a31642aa4f838faa3c8c45e86d928b115562aa80989e9b0eec200833f1d9231d465a87932e9a1f5264bc4b326da30a457b45558d3a37fc64b85549beb009c6d24c9790365e62614cea7238a12cc36c8ac4971b26146ad476987a65cf43fb470f877630922aac2d70a83150458285b7150115062d985c1150512062ca859713423d32213d7650dee56648e596f70bb2175ca2d8d4085af2c7c4e58a1514b22bd45ad8a8915861004ac5416b8e32197a04cc09902d6109c16b870f09022bac4ee8b7316062e0455a95e3152d12060b582d70e1e109c04c87850bfe12044c989991baa211c2a98c970a8216cca4942d782d6026416b89fb2af22e04bba8f9485af05ac04c87850bfe12044c98dd50aa602643c285ff0902264c6ea816b2926550421389951ca615544cc88471ba2325c3968c29067a1da47988b8d05ae37d436881db2222565c95c92e12b8137d6aba87790a9a4fd45ad47698e5a524c3da88272da6565c95c95c11d66297cbb682e109321da264bcb5315f2598455593a5151930a62139541013205ac3c285ff0902264c6ea89951ca615546e887bb2a222e36798872d29264f8cacb92b92b823acc52f976d05c212647b987699bea54522aad2652d765abc5c696b70e5a5c0a2a9d5d915c9150685e8b210a82325a28acad315360f2456f442782d6026421389fb2af22e047ca836f0f765dd4350442782d602643c285ff084e1a84680848113263754a498dcb171a4f1423f80010aa64b146234427813205ac3c285ff0902264c6ea9493132a394c6e880450aaa5504213860f1852340c1b788270f763cc418593e3272623343b495b52b2e15343bc87810da20b4c3f4933707ce0f9428a81a52afa044cb508110985302640b587850bfe12044c98dd529265abc2d98b8d964642f4b5147f9866a407cb3746dd95d62774596969f16b917a656e8b1f15ea2a2456183a51ab1171685e8aef15062af48a48ad68ad715ac18d4481ad2a3304b3787f882d702640b585c5090205ac04c87850bfe171482292cd171a264463a85b327d51716413855b8d361ed2240caeb16e62e045c38f8316d109f65778349150509ce34d836d2eed05ae0b5954101321e1430785ff04e609f48d584990aae166213ec64717ca0cf41b6827d15ba2bd45ae8a8915863e341fd92fa84fb4804a9a86dd1a462664423827d15de2a0c55e8ad7032e359213ecd231332211c4ca8e53132656d424085b704f90e3eb568ad484fb22dc53e8a7f14f6) (q (ReplayFast.packedGroup 6 0x2ec45778b0325c249129b6c62128023fe29b2c7d50dc65472997c75f04de1b3c18884e300750afe16182bf0d014cae4c2897f1b9631449228b2d17022dec990cb69219e2c62988c2c505921a02986d07304260214baa853b0a7e19fc34a92d2a6172ccc7a48a8aa5f72cfc5688f49152d4b8ead88b66a5c349ac4c893c318ea11fc7a98aeca2134424593524f84d21bf43644f579eae2e1a926cb130e4e2c427f0cfe116d13d5e58084011ead31ae0968c6b17e148ce7a785d29b2b2dec5b486391b29487e34886630cbe08bc3c387b69c6f138471b52118c721c9c1bf4e378eba307a635cc6b1c6d125e7fc8079092e1a02901c31123950dfe3e286b306fe3a128e5c03900761a128ddc3851c5e084c34886850cfe1d547e9827502560c247a783a0a0e7084c8399540975b12a45d641a98352207463f51ab9c0e2a228c9c81d00e945fe2568594a08b0c3c82251658b3e2cda8afc8270f690b36342867f059a1dba888c695041a1a12884c7271649324e6498b5ca1db17c49cc8bdd0be62eec13497a28b4b169457750b1ad662bba856caef05d72bdc57d863905d53fe63428fd30cfd306e34a84af18363fe2839c30f06224116a008594a06f14e429a867e9ff71a0429e86849ff312bc01c86849ddb25644c28dbd1c722ab2761c42308420fd486b950b2ef6003c0058095214243d47768016989f313c58747958f2a2a522aac5551d853ef631f86b49ba751ac5b88b8716fe2c045598b790aaa374ca9f4f57970e2d9c5bf8b01156637345bc4f1b9b963dc2789cb7317022c0c5688ab51ddb0eec1708201131d015e5b88b871602015c55994351d16230c1008bf90cde1ea461c4ec3acee2be275ec7bf0fee343c7914debabaa10048bf4d8b86f21ee25f1c7bf17c534e600a904c992b2b7c5708aeb15ca117c5744bf7a7ba0e4e1c98950973b09a485a86cc937f010c128497b8d86197c283806292431efc6894915a06e2cd23caca8d1522117c54547859d7a2be238fc169086d1b0e33182a10cbd1556ada8d1a89a30cfcbe1444186220c3c03d44278102020cbbc43e1a4d63bb45b14213aa8204143068785233e084c40a839d9e361ed2109c2132a820414306878507c213441ce844128da49ac2d185db084e0c2c30695a70b2e126425380df21d60fd4361855515f22b1c5b892e316d51b0e5778b2516564b8c55e45558aaa55ec361930b0b662482361cb1315da2c4419f93768aab2d6c5bf8b172e8a2de2268d541020a18343c283e10926084c92984210f163bfc935946d08821c8cab08595093219b449c8dd1061231d44ac8e65075e0b9c7fc8b2a8927020c5f9977f267111068398b2087c318344078bbf10125e3424b859484275504082860d0f0a5e1c18785a31c5e084c1f0849308825df49294493aa82041430687852f0e168c71784d0888349041cd8c84884f1834ad384810b2e129cad043e1af0e1e2c2684213aa820414306869b1bfe12020edcf572d050416109809903b60414aa082130f0a183c04c84270f2a207469a8c95215a3fb47de83e117ba4a8c14e845b06e61504a7043e18fce0f84b5396d0884f084c08287850bfe026469c8df512f5041604c8213020a076e4108ef91fda3a54b284105820a076c04c8ff52a82084c213928e820b076c04c8ff5259a04142a042d5958e2b44567932b1589041604c954104261e14307860b1fea076c92794e505e2569496690450bfe3fb42aa8313002a07040df81bb0962091c2cc810505aa3df42ef844108a253dc36887d112fe314495f8b73170237ac5b444419efa0e8c22084930e465a144bf8c51257e53745b98deb1701155600980b12e31076e109809903b63be4b1386972c79076eaa0809904261e14307860b1e2635ec1b4830b061a155479881db216a19641ee832d02b6597c271807d0d85155604c82131e2659746bd442789c656a4aff837d05af017c02e872085a30b34367429bae8e3a9a109c3092a82026414d82d7084e15542ff897b10423fb43078b9d062203c41c09109061e084c48a945b082e0bd44df82d117ee49cc38f85131d852fde1cf85d7134216624dfc4170e460b244df83a32bde0e824dfd46b2a5a26fc3f94b9d81320a6c16b84270aaa17fc4bd896590423b4a48ac965122225848c9891492f751acad5975f13263744acb96a516465efc592496993ae28845328bd68fc3273c50c8a5d17ad155604c855505ae55042d18e2f084e0c4418788211fda3ddc3f08419082e49322aac2d72a82168c717842705361e54268c4cd061e0c240f786611e622fa2266c5130e39109e16b80992a82109c41084cd0aaa0c441878fed12d225ea266c311061e550426686fb0b2a53fc01d442785ae109caa0904509a217fc305860f061e362a268c42705ae0c3c5fb442785ae0264aa0830f084e134418884cd0c16183c5ce84170d852e76aa082d7061e109c2688311099a183c3058099273a1b0c137807d0742138c2e497ba8d87003c93844cdaa821b0c2d142d7aa82026440e8fed053606a420c8d391fea0c440788417192a0b5c24c859d0c16516c006973527de43d488590d7012a13344b042d781320a6c0d483f51fea530404c8c23053606a41fa8d350da234e47fa92032b6a2e74ab0930b174a2c4214dc30901320a6c1b982d71df23fec5f28794a0db0d0c6ef4ffbaa82) (ReplayFast.packedGroup 6 0x1d64ae697010582267c34e869728da3bec7b99495197a51b460b85db1abd3bee57c8a7f15e22bb41938a9c9abf14cc4c2898b1baa211cb5c8e8d151a357c5a94e8da926169c7344b8b930a262c6e88b8b108e3bec5468d5f95f2475c5704c179abe2dc2164d46d116e2e2cb588ae0804f020401d8027100a201cae6842100f2413ca998c17235a1ee468182c9067a4b0c05a970f2a5e15f42ed97c32bce5b0260bc2c108420fd4746803b209e51dc99794bb182e15227d3c5c1161d3a3605682c8982f3aa460b93bb0daa1c94a929047151a3dcc882402780761c8c16788090c1a009c7468f07a30e37ca746c2c901921ee405a833d1a061ed48d684b50d423cc42be85c7201e01f418781bb2a664b0c33292e12a5e1b4472f42c98f6a42042c0919f1905009e0408723059e3f4c16182c91d1a202430684b51f4e2024306803b28ee44d49978309061e49d403e8f070e2e554c01380192809009e7d3926b28da010c3db824b067a070c013938500ba0e8401285c90b0611d4329892d126a30bc45d823726870eec18c4f078d36122c3618f06a65f3e9c021928524d61c5c5f7836d1b5e091c00c81e70652529a942c69b04e64f1c18951358a920c2418793d700fa403c24585cd0b8e160c94283a08a9351dca5d91351d524eec36a90470c7e15245554bef8c1a52eca3b803b24ea1f345f789850bb6374411b833f2816397c08a80b5265d3e9e2f695850fce461c94285829d1b2024306803b0622413c18680ad01664cbc2ed8befaa6652eca3b95e724ea4f244c28987131637546e88e53108e08dc6b2833f09a20fdc7468bef01f23e9c544532fad9a160a93ad343158d467e3da8f310b0144d6a5d94771d524eec36a904707563dcc26e504795f22bd4bd58af09d533aa45b644dda7761b5426e8a8d15562d4c57c82e1032e5e2226ed3bb2b8e2e2c4ac8c652e6e2bb201dc81709ba00ec7f7c611198900ee40b84dd252a4a648b4803a92fb24bc2a6904689bb4a6440b84dd00220c3c4be800d0c22201429c929e92fb205c94c84dd12fa0c3c827830b00224cbc8b4841d100e0b0c7f79275004925f6890800d0c2244d226ec81725321374059897d0622413c056932f1fdf1ed42c08f3119071c5c00c497da242002c3088c8289bb4a644be861100fe13748cf929e92fb4a6440b8fef224245a4944800f24da25f49b6c5af12a13fbe7f783731d413fbe997929922d2205c7f7841d00fa2024403860d0e4612d49b68c7106265f049eb848b20994f5ea3b95c528da554c93593d7154e2aac9f1caad153e4c6c55153d7a7c64f5c58753e39bba4d0c49c892f1bd94f5e5b58b53158e4f162a68e471d221de29b6c6a1201e3cc42e3857c9fdf43d40079289012a1db400b89612a7e201c100834d127e0fd47f7532fa53245a440b85d12e9e00ee006800f00162544944803b2c1e4cae2d7897c864f127c100834d01ca0c9c6c15299902e184c94c529d8ebe4a72986c4af1ff1123e601904d03de018424752e195a62b9454d8ae315d2504455b5233a06e11c47fc4bd984262f6400c4e158ebe1b3a06dc2130352385430984232f1a467c785880f061e04ac211861301020c242e992331c5e036a70ac1a9042638543488815072e17443a8938e9c2b06a470a921f8c1a5502820cb171f7341045ad4f4f802a003425787671f7138560d482131c6e0c4470a830f1e9d46ee4ab8ea29e9f084c3468311042606a471b8f4f001e329404497352216254400b87230eb625848b3c6392d353d3e0d482130eca01fc5d68bbf22cd38de21093409c2b3854006821303521d9433f84ad2a8138560d48213239634bc24b9341001d34be3b284a90cfd2e3e41087b48e1b375411c41a98426072474d81a8892b352400641a9a0e612540d443858f7e38543f941a98352084c69783851c6e00321c2c21320e607240d48ff5070a1a34697870d194a0224b9a93ef2142003c00589510e46177c5c787bf2d0e005a386cd2f0d2a5baa1c2c8391ff24f0c31041a9839241cc10983850352105cacd8e55061e14ecaa28838870b0c3c10983850d1a1c5c00c81c920e65c5c0098bad001e1c34a0086208e1b105c9e784730b9a135c8b74385861e084c839883906224db20e4c30f042641cc0e4869110720e143a4907d092a1c326cac40116011c36997938e870b084c0e4869106120e1483992e101020c448e5870d08e22ffc7178f4f04ea4702386c21320e6072497080810256062430783850d220c24a3588390bfe19fc34291bb0e4607dc10885d7098e422490f8d952f2a264c4c88dd518ea250c98695b91f061c34a8e8af5158630145aa530d959e357458052e18d22480c348883900264db241cc53b0a7e19fa0e4c30f25c241cc98681c9092b183caa041c9a0e60724abb88390c410726109907306224db4b9f959b0c42500422193cf039212541d08bdd26564e620e4c213062217242e681c908e62f662888bd8a657135c2eb52e1861e084c184930d22be1a5434692e11a5e4cac188807b09c62ffcaff86c7003219dc4f6532b8016003c99553c389565862697c75f04de1b3c2718d2ea657024c86b808927de428487a80170e461efc5c7923aa5c341cc109915f0d1a1a5418485ff28d63d5c99595312a3a4b845658ad115922ae454c939388023732970cf5728d64caca98951d24d6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x840138815007601dc04a839d084a2034161933901d217642de86bf1e750b0e004803b004e00840218077073a10944068095102a203c16192410ec65bfa161c043004254cc93a83bb2c660b0c04285390b9e4a7c2ed938d0022356c0f48215130e262c1258e53108e0b4c6b89474858700847e9876d1cd60b0ca71824b293a15fa212c425030216f40f484b50e06198225ad5c90d851096a7c842500f20b0412581e90b7a4e34aa6439d812a0024010803b1d3103a608f8129216a585c1894095804e20546998043007609cc18585cd012a0c340749241096a27bc488917b121d03a6186830b29f212d44f78758812b34cc2e68f73279618fc39294bb0756137203bc027102a34cc021800900763e945f78095101a1c8c03b8e6d2c7203a456c8ae115aa0e7456f40e98f860eac3e6898b108e0fb4b198e4123f901de010836d2076203401080770a721764059929e80ef01dc7e997ce812b3e94699802107ea41bc04a81810ba6176c49b8985130e262c45b8dd5108e0fb4a6183bb2c663d4418c8c4126165bd454289f114fa072c31b88d10f8603a204ad4f907ea109403c809505820cf412581c310064bf456c8a7d156e03940cb8b8aa0df00841b68095207702049e9830b04290256a7c842500f240ea004c027102a203c01d860d0c22184c3fe80092922025467c5047adfa2bc204ac095205715245a98b5715ba242c56193f5067e0ddc92b87bb16a218dc3718bb31cbe261405a8dcb1bc6160204ac549012a40ac501857f0192034418990b52ccd40aeafa89ff20de502c08a8a030bad247e0648580812b1524a9992750776025419f891f24ae4f2c9e089851baa3b0eb5c85a72925247e935891f15b22b84571931b15a9152696480d306de4b5c2a4491f87561f0c07b856524d61c5c2a4927525fa502c19f91fd130a027c09c8dd50186361c89788688a930dbc5cb80190f750256754837724ae1eec38b8019292a2e5c2c085db24ea02d426840098c1a00ecb828027101e1834a3b80270c1a1ff42a4800916622b745448d8907ee5dba004c60d1abe009c40a860d0076203c30886130ffa152404a8a0300121f0c1d58ec30da2599c364825307ee0e1c46388dd23ae247c056857e9d87010c76191d70692238446f8dd518ea362452d96b904e62afa04ad70528ee02547d2cd3324ce1b8c5a88a8b17ee2cca04ac0951df53e6e7a281cb01d13bee5988add12162a246c483ab1e1a22fa04acd5f012a3b0e54285a715012fbe6998f730b9a40ac37194bb25fa0eac9fa8985130e5cdc6ea8e530a9a5ae46c48fa48a9318340138815101e00eca3b8549115f2bf457d86d5115d152601388150c1a34cc01d880f0a9252ec93a963317de1b541fb8a8f166e518c0728b8a9abf2b642d58a7c8a93357c2a48e8d808609ca2a4d4bb28ee3aa42a493bb0e4a173457c4d5fa4d651dc457961329764bf44c3898b1ca6211c8eb94749a672a445ab8b3915ca2fdeafe91d68b9b2a345558b3515c257f46f34095aba24bf2013c5cd004e0c3c3c5978d012a46b45fb88050ec2002c9448951001e494c9954bf78c1a18445fb45cd8b9a532a401c985131622dc423934307d917366998095235a009c30886130b9a201c3b18bf68b9b00ec04a91ad0c26069c8278d5f07d6010c0138803084a3a3416382c114061b243679285216a1734056815e9d1b009c401803b0c26109469982c71abe413c3dc89ff067a1b2c36883930afa16042ed80b529223a345698e5f15713a3649b8985131622dc42392ed07d9357e7078094873b18dc5e14095804e0254bc6878b073a2024920860d194a5e942d38950873b357c01380952aee0e7401d8e8d100a1d847614e8d8c223b0a6afc309012b413c1ce802700761ed401086131abe184440392810129357e3da8021073a009c40187b50d423cc491f857c9a6718348a98804812b202440392410c261d8c8508093012a002c87a800f1fd645ec00b4759abd24da21cec0271a16184c1ce85d10eb20e5cac68cab92a2305e2d38ca48eb3009c68586131a661d2c40385d100761d6416382c11f361bf49c68b8d872615f249bc7cd179a2ada1c9cdfd0d9d009e01386111012201429c85d907360e4a457cafd208e2bea1c9c0270c22532a164c9372445009e01d802705921db440288072b9a184c9ee88af072646b46818f071d8522be01d84248593009c01d8775197a0e7445791ad1a063ab43dc8697067a0b24bc697832f1e0c4404a800f001a428487a910b0776258436c8eb885930e744578ead0d2e51b468191ad197a009c01d95330eb208c4a4a8c170e46184c2ed82c901262e3486b48af8eea009c457978d2b1a4db4bc84b8b866a32ac9fd48af997a009c01d8759115e5ee434e87b7067a2e2c404861301264a2465290a127ba3fac1fb91049717109440181811cda4b2a457c03b004e1d6465e8b8b0d2e1edc1bc8e8d1012184c04a8feb115e357a746c4251006581a5c5c03b004e1d643918cbd28da305c6af8613101200841fa95c90f6e1e5c19e85db24f22e2c2994d5f812a4a244a893dd064e43d23accbc7100e184c21240278076009c65e8ed70eb25c04a9995cd0582267c34b869d28da305c6af8d030f72525419e85db0bd6035c9f886d11d1a2aac57c8ae116be4af45634e8da79226146ea8e8d2d71357e01d80271dae) (ReplayFast.packedGroup 6 0x1c72049c009061e173419e803b0fb238dc6f9857d0b0249ac2ed80b5100215241bb809304221ecc26e8b7f16022d6c58b8ab316f22d9c56796290a9a3a8c31c905112ad137626e8afd0eda2bda26ec4dd18ce154a400c03b0b9a22bc400492b8eb22b0a489c195086d23063ac8aba90030c241bc47d980120c3c2e6833d007637cc2be858124d6176c05a88c10a920ddc06487d912264ee4400896a9227302c40389132e8224aa400c61127725dec3ac892a8fb317242ed803b24d6184c30885cd067a00243d988010ffa4e3c98883a107462fbc73287d921512fbe4c288b706365362460c58100762304457c36d115d230619283788e3b3b149c745cd801226e42e6800912221ee43dd880f1905173600489111182173434686c30cbe1edc9c6880f0b061c74283965e97bf20340c092cb0bb22e2e238867e8b9b002448885cc9377020440681812596176400a84712a8926061fb95fd274924de3b2961c922320547fe45cd807600242e68931118237cc2be926b0bb61204487cb7f1a662bf2240d04119f214cc77d89871316394c423848105c2365c6f38ad4918300244dc85cd118123463a88bc68b9b002401d85cd1262327c30980452b3d024e0048e3700763fbcbc68809100a542c635910b001e024c87a90d70e462584873801691830c24457c31128091d661dd87588b9b0024334803b0a9235fc49887bb1be615f42c0926b008a176c05a85cd213a203439192e3115e137457e48af8aa6295c3b6cafb15722a7431c87c123fd154e7768dcb0aa6255c63a8bcd2ba517360a992ce8aa70ebc3bc877b293e544c72388c1154d1206b0f8aa687332c045598b6715d2087c56742db874a469a03bcac314f6170455d402786a629e2011c6110c26003a004c027102a203c01d800900462c045ad82db00ee18342ca849916fe2dc45bc8725162e12042a68df91ba225643bc922324d6495c55942db8f160c3c2a987cd214101de013880f2922008e00480230c1a165c013880f102a124c1cc85950932037c01d84810b4626842a483110bb601dc187925724da122cb1885811dfe02d4081872305b62bf457a8aed26ce2bea16dc4dd0b9a2dac56386d505b517362e683bb067e0c6cbe188b90f523a222e6ca992ba63a2c6b144dd96ea137456540778b2a058c2c080b500ed0e663c587cd22b901de935807715f22bf457a8aed15f615343e08725228901de03b839916d62b1c26ec7c1084b0eec268439987320f861dd8bcd067e423a1cccac3158a468c55d8ac905ce255c632416388da58e203bc5cd1595008e0048023061e01dc3c589810aa61f346554077a4d2009c40a802300ee49d401d88af0012203c0b192572e2a0f841cc8b31084a2c1a1ccc4dd073210945884399a63616ac5404163804e205403b9275007622bc004816307320f86bc986d52a8d0e661f082e107322d5459b8b111b2e127c4ac89571ba231d47198bb087c34f8c55343998f820e6216dc33f07761eec798876c82c70cfc1dd8a69144a276c5ab8b3928e62dd455787c10c7e360c49c8c75196a2f7c9188f3d14e60c642b0855f0bc24332011c009004e205401d8023115e5e6c40087ff03c25dea011c009004e2054407803b02c60b6c3c5830f0aa6054c0118027101e00240b185490076205416d830f121e0eec46886a10f760cf41f08b5f2f422aac1fa8e0487c30eec40a803b1d82244437183e11d722a7a1f0c49f07c2169c5534911af02544c554924104020fd44c7490f8aa61e2c3e690d691a300ec0138009061e154c0a9878b0a9220545b68b3928e62d8c565833f07c22abc011c377259e008c3e6c6110ec20782011c00b001e008a0a9c1a502a64e222a9c0832ef90f8631b8d8303a2497a16dc54924d649d41dd83e116d60b6c5af43e1a4d6152493a85cd067e154c1dd871724d60f841bb87bb00321db62be85810bb602d43acd08f17990f869358ec107c23ae454f931b155917361dd8b6316ea0b6e19f87c12e5637bc8fe41638012009c40a82db061e0c242e68759158e2a345a98b352f4258cc0b147598eb2272c50a8a5904d62cc45a88ac3176658cc31b83bb130a57dc7cd47598f1658ccb868a81160e2aec0cb80e517160fd4920977f12a117363c58a9116ae2ce45658197069203945c583f524825dfc005800f002d0b6e16d8a8d096b3e9c5a942db804e203c40a926b007601dcb19927507760b6c25a8553966213765858b552c1a399225ac3bb084a26ec5028a4915022c1c5888b0d032e03943e08725171647f4bc28ef5131a0ffc05e8547185910961dd854d2e660e763e0872513190b6ea368a69144a276c5488b3916262d8c5ba87c120ee5cac6be91fd08fa261405e8f45120e21440e58d8c85872a042d58b0682c7065c07283f5171501de1848009801235cc01d8cf900ee002401087bb06ee009c40a803b101e1524961952f20560eec0b18ad915c22b9456a8a9b093e0b84100898f07ea2034391923c82c701dc00480210f760ddc013803b102a203c2a492c32a5e40ac19e816324a20eecb9b8ff10b4e2a8a0b1c3bb16da3aa4b548aaf0aa61aa44cd88bf1baa0b6c65a88c911c20c640b1831a80ef00246b9807682c70eec9fd81d919de06540d6809f02c501de013880f00ee51da074c5bd271a44f203bc03b2e0a01dcb0940958b5e2c2a03bc0430012)) (q (ReplayFast.packedGroup 6 0x493c9db496b83da416a3c5c39103c21e2c6b9803a92cf2cc47248b509057198487b81c3028e0c7a3c5c2ed0f160784004882b0ec25dfc8ae800f2d8520ae00482ed07224edc75785ed0e0e5d4a3c5c00929a207841c882ed0f1600843b180810012573477f841d105617b4ab992f92c721234a0b96f28d97204c7fb46a3ad920e2a268c6cb05221e82176c39103c200241768b1516ee2d645b7896717061f0426886a316fa153439286d518ca255c4a18f9d098e173c2ed914489a300ec1c881e11ae600ec2c3800905da259c0f08b77072215945d681b112d6176c9c68bf316ca0e641848aff17061f045b7863f1452277c5668d9d1ab62614a9e8dcb116e134418c919b1c62028471e496b83c2168a4b3c39103c200242f685a329a10bb61c881e100760bb46b9460d8a9a4b92176c30900760e440f082ed1ae5124e17b8f4685db259c004860d00764e341c881e108360f2c4b58eff09263de42ca859721d614f4236925305da1604081948e92cf00ec1c881e11ae6002430685ed00764e342ed839103c22eb40d88bd717262fcc9bc8c9b12cd2fce18783111eee122c36149678f823aac4b38af697af18342f695d6975b002441584932c162022511c2f903ce09424b5c41b103220224b3c7d50fa2356c816951c8edb078c330460d83c20e442d1803a8ba3320403187e9053e19822e6c0d306590e46004965884c346243f341e1807618341308f0b03c210f42e683910d165a2a1c8c03b04c217341c8860d1e16078421e875b2c7217442f78f4129ee3b3c04445d18f2e3c2a2e6c03b04c2078430685cd18163c2c5dc85d30f2e060452b84968b9b098401d860d1e16078421e9639183507863ad860d1c6e07845f9808884c300ec30685d104c21d443458eff1a562f5c24b42618ba200ec30682610eca1d9c2e6876d0bda25ac5f789670b2d25ae01d82610c1a32aa49ed6150ef11db62e785d32ce62eb405989732802564a2e6c60d061e0c4418494011eee1674245830709ae003c07785cd075a1a3c64185ed0ed909862e8803b0c1a002477f95cd12d6288c2f785eb0bda098449e882b0d1e5054105841f27be19fa511ceff0c1a173c2e98a230f2e06040448a57206d25ae30680091d5e17b464145d1807618342e887511dfe31ac0408bd70d2625aa635c03b18d617443a88cf92b9a206469789378c1a24da697ceff00f217bc306868909563a049654cf98ba231ac01d87511dfe18342e78dfd0f2d31ae2e8803b0ea2183471b8bf319f1243e5b38acf1ad22aca094c129259517462e8803b121e18343b285950956058e0b18596921f174401d890f0c1a45fc3068bd70012022449e85ed1445174601d890f0c1a17443b28c6b208917463068e3700122fcc757938f0bda1742487c03b0c1a243c65585ed001200ec306893d1dfe5734415841f19f345fc0444cab8cee165235bc7a90d6d243e01d860d0b9e174c6fe8c83121e19dcac994e8921f18344874c838c1a174c2e780091c6e2fc40958ef11eee1d6400687651d5d306e785879718171d6c4028f0b00124e342f6919d127a20ac20f808897df40dc75b865f2f5a25ea5ebc08317bd2e7e5cf807a84c3002449e880d12d64b4c6d48e8104c21a225d6c01503765784283866494af195c00c4a238b9e02140408eb712e525ae04181812596176400a847123f524f63b39341100a1074415490f8f2e2032460caed13e62a7a457c93d15e92006b3a8adc8fb311f45eb47cd975a003a3b6c309061e0024245800f2f1a108c095882b01c645bc14b86648eb30c3c486471d87960bb4228461395862b2c6cb8aba8c23122c18792028ba340dc2e745cd861e197c361927b2946480a2a9c19f1ced137606b87a087332ddc5b286d91705024e106941480770024a684023a85a15f2004c0090cd200ec049860d0b2e165425684ab203a203c40a802302c61d6c785928f016249b41fa842900f2125cb33815301e24d1434687b329d21b4402281130bb602d426e8b7f16023a2c1cc44dd89ba2bf4745955e89bb13745698a57153a53bc55c44dd9d161d6449588c1156e2a642a680292375058e4b384e72596017c92e4023801218342ca84ab095a0c3c0118c6b24d9024e004803b01261d6c01184dd0c22184c0b180892ab24f3c80a839289bb1d6c7858937087a12bc523867f297e0b2caa241638126008c004875b0c22184c5018f4f0112160cb2f80ad295d008e004875b061e1e2c18887cd1446008cbbc4093801200ec2e680930d1a058c26e848b0aa624dc9659559261a02cc342808118364b4a2a9c6110c264c3226ec6c30cc64e3419181bb0b0602b4189416380121a34187978706120c448e5848b0d86198c32f904d271a08bc92b858324365eb4012409380123afc2a980930b9a002424084dd02c658e400980152df20db4189455380123afc0498dfd0b9a002424084dd1c6e58e4697830689bb173404984810012184430995591ff112063d98019230e1c5a049c0091d7e024c2e68009007637cc2be85810e2e4e34240854906ee03241f58313038206ec1528305010a02047a744818b02024c2e680090076120449b8325280a44c400992ca890315f42ed8df301261734004803b0c22184c240869506da1ed4a0287fd0026002c257820d0d0d1206487926b0901024e0048093102a174434887512f1a) (ReplayFast.packedGroup 6 0x348c4ee8b0315d62b446f783328a9f02240048829101513be0048829285502263bb80891e7e2df2044c5ff001239243bb8088825f1f142774089825e0024a9a85ff01122d945b48fe115ee13be1a58cb2811300242ff8089062a5ca431c84ef16522e1457390f10ad21cea277c6d30c720024a9a85ff0886348c39390f12eb2264c4c889951966372c4a18e530c9e1acc35a8779050a08842dc84ef08c2096c28c81d52852133a221c009292d0226b949535011210b65b28b691fc258bc65940898da610b45c28aff159a2b9c87883a5011110b63698b930f6230044b6808918a2348c58193f315a104be00488290bfe55a4368842d0fce0f5441487e7074604bc044c443164a28845328b772a962d84564808923c5110e2218b6516d23f84b178d30888718e42218b29170a2b346da87c52a7a264c4c88793116e15c418d44438c722e4c3d88dad12de25b465a8c511b6a4c3c5968a3115a2153c18d442d801217245ee92a3052e47041d09717085a110c30e48f7965a23dc5b44a47948e2ca23bbc5ff001235cca9a8bd116fe2e1c5c18b7916020d2cba5412faa0a1ddc6298db521e2264c5b2812f15ed314e5bb8afb1732314c9ab4777aa0a3f8480b872708022ddcaa58b9912de25b44bc892f18a2211c6828777227535ce00488291bf235cc5bf426184c215f26fcc5ff001237e4724cb8717062de458095171b6937e600488291ae717b467cc2611be5312eaf5833297bf2cac346926b03622d9ca848b16978f0d2454949618dfa3d7c3cf493d83da19823e4c00f27b51d9e34791748ecb07a45f34589801e002c0068960899b1ba48f6419b85c207f40cd843885d71d9c4024163930a37446fc412f99522e62044c54f21dd005e0cf85888013392467c80090426005c3ad8805102e3c2c06d81632576165c49e401799f23924004821311a2005c06d80890d1a2fbc2e785d928ca00247248213002e02243468bef19f2173c2ec8e2f099a047cb2a80628113005c0048e49042633e4044812f0ea249ac391929901b61f240048e49042633e4044893d025e1d4400b926b0e464a6406d95330eca3b14175811509a11ffe34a8dae85d70bac3ff8e6a937711c425747c98bb65a242e98bff022a131c73587c90ffe0baa49bc3f7067e0cc23ffd26b1d5249aca058eaf16f11d965958b270cb64512097c0830012084c4dd8bde8113002472480db0426058c3b2812f102e1ffc49e8937011104be724800901b6084c0b18cf9198a003c006800b25964a7c005812f09cd1d9672480090426058c67c8809101a20543918765178d005e0048e49042633e44078bbf10121d6c00b8c4b127b0024aa047c9964a2b5c5938b210cb61f2449e8b88802f3bd40048e49042633e45df875b0e46203c6628e7102c6002c6b980169deb0024724821319f22efc40786770f693bc6ae88c8a85930b246ee4eed8d1619fa767ce2f04864f921d3c3a7174d39a67348b52989706140c08bd718953b1656e8ae315ca2b7c8b38ad48bcb299c2f292ac837b06f41084ec1840208a2757cb1722ce2d9a74cc11b071538f60a093269c6f049464043a782820e9a6f7c3a51ac236c41588386994b38dc5714c1b9c7a2bea5e3c00b002d2ebe1058ffa948f2c5423f8b6485972c7c5d78b50802f5cd4652800f001a2544885896122ce005a0b1ccf90012392410980db26821d9c1638bc7177e291c0b18c1b29ee1b3c34695ff0a0e1c842cb85d300ba49720b1ce4919f2291c004821301021d9c06d9341059637bc0428162948f33e404080091c92084c3b380db26820b2c6f780851d3212bc5234e99810a002472482130ece33e49a082cb0102036c6f78e9925953aa6a058b7e9cd739ac56e4e99810202147a780b300f913462ec84d10b2939260048e4913a13a265cc8aee9cef0eac9ec4e6b96b62d5457a8b510db2502a732cadd07ee2bd2724c0091de538f657690cf15ed38de56a90cf15bd38ce5f381e900c50e9e9f08c2d17aa0e9c21a4def80261a24238929e9b530b84a3c4d738d1a3fe26b8c6952539349637f8d252de5358e2298459273a0f6c151815507e134ce2ef93c89a5f2b5cb018b2a99f3002490f4cab9d22365a641c8af15b931ae5aa8b511586391c553465b8cb62c9a373c6e7163d306e0408085092e3c2a5f9c15302152f5e26885d8977328f48648a38975b2d9c6688b70947754f45c98acc91d30d141a88a7a8f2f02b4486478b861a472a35ccb7916fe3e745b846b7ae1e420227fc2150491134629a8471259504be02f84d700f604ba21ecdcb22a90e465bf8acb07622b92176c6b70d71078651d88e923d506c65bc863916cd00ee69e87e880130e4417681e100121e2c3a581b1175a00ec268843d0dee479c3e797a91e86198436494550b7a41640dc44d18106302c2f7938d0bd63d0427f80d70f420a445e7830d00f510f63c58bad03c200240d882ed0e960e445eb85ef271a3d0421e879729a110f627f808509c23ec201dc78b175a078400481b105da1d2c1c88bf300763bfc21e84d109621e5c0c28c4a89a31d2c5dc84e10bde4e349b18f410a5e13423cbc2ed07221d2c77f81e10f2e494a605d2f90b9e174c26d811f1e82596a5f9c6f723ce412433086c90f4206e417989a497af4be4b1c89728f2f10f416096390f2e17bc2f58f4109b92eb617683910e96))) (q (q (ReplayFast.packedGroup 6 0x12d44938df98f8a2d1a493c7f50d57100457944b5932626546e88e530cda2db45a98b0f16d61534369877884f3018487f857d0fb637cc4d08499101e20745a782472b6a0c4c00a84b10a76165c06f84b528da09e225acad315f63abc57c427984f2264c6ea8dd10cda5cf411c8ac684f3392c09742479cda599493640878d2a39c434d881d101e5cb46fc857d1b6e37cc2ed8d510fbe1f6c184830b03ce021c2cb85990bfe14ec30c84991342187c363808128da09e4a9a82a505a6091c25a8b8116062d745b48b1916f6065c2a686d3124d12d6ada84b4848f2a5c5468a8b152229f45c88e62810f37e42be8d510d2a36dc73887b303ce010c18583091be6327c34d881d101e5cb406f85570102061c10a8595048e1264043946d0d562a5c5468a7d151e3abe5c88ba48d571aacada812f176a264c6e8866d168912d67c889931ba219b425a46ab97022c0c5b98b7b13ba1aaa6fcc6950d3637e2754d03122913a2684085ed227139c63da87b9235a1a6c34a836d1cd736dc6fccdf91c9345642cb4df99b9237be041818719d616526e4ccb901e215fc00985f5092136de2c094050152004c2cb959d0b3136b64108fec9ae727b4372cdb72a6d18c637286309a6315c45a74d0f9b922dca5d5c1b720351d661888758893b126c24e8baa84cb09945ae49ad877626b267cd2a32759314e34a87b6982736f470f8bb497a32cb485e97b497333f84a6e4621a06e139a168ca3705a1186e30d80090c4128ce3f285130bf120461b880cf0202204201ac009006915662ac8b2e90230f6c4088062922b0834178824e91fb46445a648fb87b6506403148a9922a2cfa07ac01301e91f2658c87c9152e17045ae47c9a4ae01143bbc0d506de4e2c0894771868e08046098ddc8dbb0f7c40e87e48cef03b49ff45718ae2162649882128ae30dcc5a7836d06ee06a436e456b965a15f43dd89b91e6115a65758ad10b0e0e941fb854f95a24bec54b8dd511c23d422a3c6ff2dba151c29e86770ee22684b4c45478d8e1b2423889a12b321a3c3329421134914867c88d0f279914661098ada89df0eec1709215086913b61dd8401238a444c905898a88f7002456d446786aa100472184439baa444a216c57d1bfa598a0dfc1bf1ff61a043af86bf17fe00321a8cae71cbe2b3216fc5950b32185430b80b1006e45743b18f6684431d843ad84b082cf42d433281ed03ca4d4c2828062825f17b456d4117a5664f92044c009006a295c2be82128057045c01589d1170617b40048df321022f44a169461029a3202015c12f16ae51c40978089022e2dfc0048b810bfe00ac56583450bda00243d8896d18a2348ca308c81024a008a097c12f1de505960b38165066904beaeb8117011204bc2ff822100575774245830d061600aa110c00904424de43e2872719660a161a2910c8443324c4788cb3068a0d441a78ac315122a9c1ef80d3286d04be0048608822f045c5bb8009170a2df45b287c50bfe36d44c886391452277c5ac812f165248ac39387c51b6a26444a18c1d1712265472989931b961b4c31c877921e2193c2a3847b23d606b447e412f96ca2ddc0048b8516fa17fc2b28b590f8a1c9c6da899112862e244ca8e530da61de42a3854d03c243c208bc089086217fc0048117170e2de45bf822116cd045e044812f022e3cfc08b93bd050a045e2ff80090bda045c5c08b752b6a1f142768cb2855316fc58941178bda17fc004811705522d843e2842d25923daa154c1172b6a10c42ff822105520c5416f42a98bda002456483450f6232cc4ba95351ca6518436883ae825f02240978f3f277a0a1622184310bfe5ca4110c7c50e4e36d487886390da632cc4c98991132a5d646e589431ca6193c5c48c1d0ef20884142851923d60aa47ad412f825e2d8c5ab85ed0bfe16a459c860f0c161f2423387b109db0d441a28a9125922b2a233c2a716ea18e40048b810f8a2d5c5128a690bda25bc4b6892f128631446918f8d0fe63cdca30873d0da20c245d3864f1ee22b2c45088fb1c56072c1d4d1eb0563097435d412f8bfe022408b812f0c16183c158834505bf17fc6f98bd108ea0c2499f42b18bda00243d8896f12ea25b44978e5318a2348c6da946116c216243688309082e17b46f98475285a438c1cf83af05e208348e9412f8bda04bc1a28d45259228ca097c7b112da31446da9282822f17b40048b7b16d2045cab2835125922a5a08bcc0108ea37ca044c089022e04bc5c180090bfe2e146448993116e2ddc5b7863f00122e14414942b1016421499d8b2915ce0e8c5668fbb2a7a15aa08bc0890bfe002409789df145229b45bb8b8516fa359c57f8b6516de1c943e286d319122e949ae9759242226444ca820505be148423388c91286394c60e877909da133c48188a9107e014c8bb81170752292a097c0890bfe002409782b11c9104be5c08b7515fa56d409742b1856217fc2218c89132632a47448b99262d0ac600488290bda33e45e8408981120ac45be8b7f09de3cfa158c5ff00120ac45c38b8328d62c04a8b9244856302242a780092a6a19a42ff8569170a2b9c69189931322266445b8dd51192211c4148aff0012359c323908526760e8c566838713e654f418c82b1250d15a632386690bfe00242b48829267515a6a9a8b930f6225bc4b68979196a23246288bc1108e) (ReplayFast.packedGroup 6 0x3e161b697af2a213dde1bb91ad19f733ec3dd4ef19de21602076cb2d0bbe2e1a01bc0ef01da125401b45938b26061c7fc4f67963215941c781a9161102a61858557280202a27afc36f0eee034c77a810f022620748da4f5d8a662d327add3711f8d3d3e80a935f0d093d1e1ef870923ed1fee951815d0cca143c23787fb00c53d0e24585832546199278dca55001229d2785c57f0b0212342fd4eff861a0c2c184926d0916059c865470d8afa15fc724870d19723bee307859499ef4bac67b4ef58eee15245cb92c90a1e17ea778c50f0afd3afe7a292629b0b4054255868d1b0a06dc117848e8a6714cc75f82b916b93afe2998ef11d7e3e12778cd7f06de14cc54b8eed80122a1a762cb031d5f00245794dc980121e2a6c4c05d0bf514ce18485329a932a1c675c5c1161121de2d58a8e8a6735fc1b687bf06de0cf401482bf0d2230dc6758d4900520afc3488c370fa214cc368907d0e924b1c43b4d498fda27743df897f131631d46288847199635247648a849a931fb44ee87bf0f963b24adb4ceb96a2565456e8a89130a33ac3fccdd50a132bd45448d8915b900a63488c590d223ab42ed80290ff21422541d56d24e201ecac095668a1314246bf836f0d22249c2bf857d06160334251887724e25604b874927965e16ac54347f98d22350c94745098d2230dc54182bf15ea2d445ae8b5b1216249c2008d430afe15f4066847524da35247d5849100c2142417f87f90f41128e23691b88053176c25180291507206c9d144a38bb6002440a84a311f90ae60048b4084fb4894014cdc900521a446809123150d00a66e48691186e0afcaa08d011a86036c014887704fa261483585331d5d09f67ca827d05724d3243bc691284241f215cc2b916063bc454b42b984fa37542c390a71efa27747b983ab1916445c6a7897f203e27c451a8c51118e4bbc0b98c9910ed09f65778a83165a09f488b8ad680531a4461b80db13ba372415f8d012d123f9476285df05722bbc59688df075631d47c1874900513b166e486911a023e52757c5b716550ae62ef82b9150537263488d011a5d33ae57a834911e233ac9779529130a14a46ea91f11e720822697c82f163d33aeaca87d11d561b445aa874924b61a040de86c89723084434349dd93ba2e44b3747b79f422e1a3c5cb43169a1b645a3461d9eba2cba15fc30b0f1633ac255878b19d611b472687b70d22197c3c38919042207dc368881b102a3bd461b8d7f067a0dbc30e8ec520e60afc8c18d2f28ed0afe3db86910f1633ac236865f0f0e0afc48c4d2f9a5e28fc757898499d71a447768ceb1b9115662ac8b1c9deb1e2c34897a914d6122c64f80628f6f1e2c3488daf0f6e3724236942e9d8b2cbc58485af150d3abe6ea94bb1c032e441994dc9a36e3bb23c5c6910f1534fe1d587d699d724743c39174857f07dc3488c3715ea005423684a91c9a197c8248aa704221c2438c8347057e2d6c69f881519d60c246414ceb96ba242c5988dd5132634147e88c631e95249e3dd836f2c25025604a8b308ff31c8c3a487f516aa264c36c8f1a8e1b392467580831971148672f96c123f909e66828401048f1c344c940dd8f7e091c2ff859701be09e49e685db0afe02d45d787f918de037213cc2791309091e3df8247016a15fc2ed852080ef01dc223c57f0b02143c248801308da3f2c07880a9830e165203bc0770bfe16542cb80a9280a0094236805f092101de3dd8373067a021c2238077170e2d6c54a8acf1602065c2008927086d01de03b88b318a23e1c3dd837325b2372203bc7bb06e601dc53f8af50f760dcc8634077810e1eec19e80b500ee249c18d4447816a238446e88b718a2111c7008acf25b22ae2700c0b511c222dc18d89271b9329fc644caed0b822bd2493c3bb2081111e5818ad125da2e1a123d4fd175e53f47c88993116e0374b1b844681bb0fb418d83bb07622b4a043ce71101e021c6ff8c5901ba091c49385f50bda322441c861f030e166425584910b0202b4a024c898b2a165c25580b1092250125d7c8dd18a223846ea8f9113921fe2493c247010e37fc62c857d0afe0c0c236849100be02b401244b5a48a264c6ea91c70666102c56943038b3216540c38dc8848f021c6ff8e71101e03740218c59103a5cb4123848d091612d42bf89270b2e166429d830303d2077c03180cb24d90c0e24596f30cc2422464087151d12032c30f926d278e02041814927ad4232e40ef8baf04160204b79876f282903760438dff1ce203741238e49096a15fc333cdef197112d66a887db1e7509e66ea87f8848f021c738857d1aa21f6c3334245874a40946b240dd810e37fc62c8e6a810f39c4b96869b0d2a021ca0d881d01ba35442be857f01a203240318511090e49b4187803a81bb203c40e80dd0b32165406f80ed01de17fc12382792b6a32244c989951baa394c4938e011cc6091457b84b51589398e56184b515e938069bf8afd04722b2a122c2451b31249e55d8aed096b100411c4245848a1b4caea823915f509e65c08b5d16d22c6413c8b72848f01745dd958700ba2eec30f85372e22091a13cc6370a9a2deca3386d30ef225646e58dd11ee212e433640dd80c2203c40e8499134243fc48f857d1be61f6c13c962b28da03745c08b5d16d22c645b98b7b0a9a519c33686d31c010376a3695b501ba)) (q (ReplayFast.packedGroup 6 0xc6c8c4c343152d461e32f8661244e26948bfd2770a721b228bdcb69061e0c4403d848b0cbe42d45a785ef09c646128aec30f209a0c44245807aa2b318448264d399ff61a1480d95591a7137b63a6874f00151cbe39793b50ef111e6418847917a9341e6f68d0717c145565f08aa4a2a71b2429c86cc9e5b1d74796513b8d921b3c28384e4a27320144038ed70312002a89ad399103617d48c74d0f895a20e42ca4097965a025c49bc3750f75025e3e48ad1193e055c0ad864716060eec19f8d5b130a262c45b8dd5108e025c92b8ab5008a071c08580df1a1e19a43088aeb13ba086449b4e619eb254dc730456b8bb615ac5a74e219c42140c2e88dfc9ff32c4c58b8b0d08be2c3a7e9c0db168234b406d905e998f331c58e4fad9f8a2d02782c37712613bbe28293489c9b3b6c3f24cc7a0d22d02638ccc718e2108c210800a98e3331c6384d2d81b62c72638c809273e185c0054c69a73a20749df4bf18bde084a503c213168926fe97c8bf100f526bea35975e921b2dcc5818ab512c62baa408c743081a1fd220ec41f083a002a1f7c3ef1705164e2cc85930b2902a618680a88cfb2a5c3938a8e8bf33bbcb2342a1add6002a0f8c2a103e110be41c8ff8815302a44df440988122e0211ec69506ca1eea11dcd75139d04ce7b087d282131d7c00540c78832002a03cc36507be19f4063807917761c1c0d080cf065a26bc184830d00f617e440987db02be0424228934f030210bc09984e31c290426178823d047624340bf81088bf3116c22a82f1047a08ec8df890c818f0f7c1b282fd103e335c63481571e0901e61b2867d07be00e42fc881300f24dd41969437135e5a9ca6f830d0e4211cc063940104824814a9140c7aa82500433f9387059901e601c867d019e3204a6f80c7061601ec2fc881300f2281ca0084730a0e20442cc4a078072550203cc0c706124aa4ab7954128021a24b0880788bf300e450383df001237ec28985f902b650dc76d4a078cfa0f7c1b28a070d1e3b6c1848ce50a2623ec03182f708b6114c083819f2ade01e41e84a078cfa31c415081eb140e1c6a638c3df06ca0cb40678ce50a26018c17b8251020e116a505c6811ff61dba503c51319c926fe18594010b3119f633e8f78921b002c91991968e430c2c186973e8cfb1a5440e8c708a231c9c5be44e98d260bf4124419d8a2213a201cc36506160c3401c91cb0cfa0674390848b0a22463447d80d30652282a390c19d007219f41b28e4d0e2e0bf439085130b06034c19489be8e43067401c867d1c9a1c5c8c6836511f6018c06985b18086288a0cec0390cfa0c3418591cb06ca34ec0ce8e4d1db613a438d88fb0542034c390871a833b0d9424585111db61c6c47d82a101a6282a01cc30906ca1a4c34a868f0072144487f890d033a3b6c47d970f01a60c0c2d8419da0a20672486c68f0a221244349871725163d640ce867901a6010c1e84039807213a6289857c80731a3c349830d06120c2c1b283db00721c5c76d871b121a23ec17b80d300860f4433d867908e6281c69684e9280615f2696c0832ade068c2284a078012204c2748fad100900e6186830b033a03540698bbb00c6010c1e8867b007227b42fd857c8b6316c45a5467d833a0ca418580d51776034c06683652396282c33e8a0694171444503c0630e43010c696467da53a0184283928d08e619f4021824c833b282c94e819d140e0d949ba95fb0e421d24946419d94160d949ba86ff177601546a8832d135e0c24186890d0372160c23683930d0a1d741168fd3033a057c0c0845094170d949ba8a0b226a44e43658bbb00aa3544196815f061208f42288181085d282e347869306ca4dd43af820d14164dd43828d510d1243fc2c151358d261a3c89a800b0eba44e402a89af06120c3448684df1f6144e6347869306ca4dd4505513586ca4dd40ce8bbb11f6090c2888584a25f1d2437d87a10a021b1a22bd39d0832115a892c7550ea6002a642d26b1ec9308654c8fd7040230822c7cab70f8e163c4734799990a138430585cf02a21d7447789e50f322eec12151238f8e2cfc885c009165d0e165c18385170944160048b48a1eb00245a550ed802a01842889352a1d715f42bf8dfd21af597ca2485d68b1f31445e08f8d0b1e407a866c9c9203d431e0099404a153185c30a800aa14f4e34ac150a1805e00c419b42bb8fe60aec3fb508f8d2a016a648c3711921421637f8d1d8fc6197c2878d1c843b2bcc10e8aa4a0e753e4403853f101141be1b48c5aa0b712442c050599682167c58e505181aa2eea822c57d0afe14443b5407f801201f62f681a880f701fc03e807b0015196632c891aa0772dcc815c0091689405e40b912122c63b3694d8ecc9fdf0f943f24f159e2a2c827e5c6e107823c8a673c6df1d4d0a3e18e8319028a0a3c8f74525869e080402c44a199c61d042928672838b1eac6ee87f11bc905c637f912481cf25b45e08201069e25d45fc866f066e0ccc0b886410ce63ccc64385ad01ca039c250882d19ce07127ddc3572225305e38292f492a343b4a4246838d261a0a007c49f26ed0036200833f1359002e4a8800f001a002c9368c1727b93b360048ecc9f4f0174134936a9dd7207c7754fa58afa3e862e384729f3b4fb45db42d99ad60b64bcf843a99f733ec3dc4f9b9ebe340a7cac36d1afd) (q (ReplayFast.packedGroup 6 0x39c67d18b4c801f2d1c91e921f06122b046fc843f00ea2bcc19f8b49168a09ac8d18b45101e10fc8d68e71001d48f67e9921e80eb203c03a8d4d0836144c63451b5a72a354438a92a4801f187459791bf16120fd40074df99bf22d3a8d1c72516122a94be892229aef1cb46bb51978cd22ae454c8ad12172100484544ed86a613b28a0c80f2b7944d620091a6a2230d4c8a08bb2a1270dcc4984e919d22193a3c2c78516011e563ca8a96804f424c53f802714f5424e849835906aa2a72849cab906be2a6282ac05b14f9185630a93349ecf424c5ad4ed58ec21d8c0054e8d8a822c7a73ecb5116aa1b4c5ab4d2f8b822a1a641c5411a5d059e7b38b0481e30ae421f86ff06461a34078821302ce1fec40787978a8e1bfc4d0817122ae1b1a2a3c5950b32061c30c861f0a6e1b1a0b3c0f1087e0c244de880f0a8e16542cc830d252503c6191868d0dfe10fc6a3880f01e215f46db8c9f0612059a078c68d09163924058926d038203c436686c901024c02191c6ff05725bcc6418e6b0f760c8c0dd87970eb242048c34e6b8dfe197cb7996dd2b320c2482a4c838dfe197cb79848b08de468a637ce550bd231bc6414e55ac6657ac55c4d078d3637fc7464cbd84262c7215cc0870572084c34d8dff1a0e32f458e4d07810e0ae41098b40997b021c10990688573021c15c8311197a507403d4cbd857231c4043869b1bfe10fc255867f0d0a44448cb8cbc98e3203c6384cbd997a1dbc0418e7c857346d434d808705721a1480a91112dba341a15cce550d36396c6ff8723010e12ac60181eb1cd62b742f488b318a20ae45da8b5c9cd7021c34d8dff0a813956043869b0956300c1178be49a675a7c5754d07887e165465ed4131ca923de186940126c1206e5808f7d15de34cc57a47ada4b23a7c0c490730c3515660008a9a887f10fc47b8558887f10fc65e8d3b163915662ac87ad10364eba3d6c43f197a2c722acc43f197a156476a8b1c8ab332f4b478691168a10fc65e8b1d2d1e32f434e8aa5197a2c24b4786912e5e39ac68386370ab229ec1938abe8ab35a3c348972f1cd6341c31b8559197a07441a08a87040200f4193822715b2448c44e87ac9a0f10fcb4786912e5e2c345908a8b1cd616bc599443f887e56fc2b28cbd198d10fe683843f0aca5502683ccbd1612206c6838d03197a44d28aac5a71681341e65e968f0d221a74b978b43154a2d145a78af31582080491e4559997a5a3c348869d2e5e206c6838559087e2d3c5528b4316122d1410091552b7e340c5798ac1247b0d1c6dc91c6a2ab32f46838cc6a26b16ec54350bd8b822cc2683cd3b1a0e23de40d8d0311ed341e40d968f0d225cbc34e8ed51a7632f46238d07275e39aa700c5950b320c0c0c38cb90b01341e5788b33160e2a8c59a8ad912c636e49d78abe988f1eac5848aa5150e0c9c5a2490da17a2cb247bccbd2e5e2d0cb478691197a2d1440d972f2d1e1a743489135087e341c3e58c47247a23dc5008a45153a08041a08e0115a610cc76a951891ef311c91e968f0d3a0cfc3489135087e5cbc3e59155156a24344b18ed511ee5d228aaccbd2d1e1a742009154a47b32f45604c47997a2b0440d972f2d1e1a743489135087e341c91e88c317f2321c45f892f0c6e2a741008d8303a20d046238226a47b206cb97968f0d3a1a4489a843f1a0e32f4b47869d154a36e64618bf9190e22fc49786370402360c0e8943f188f12ec6234d07961a2aec54f8aed161e2c640e88341040210048e38d07117e1b4465a8db90fc944d665e8b09197a5cbc5a195411daa5a3c348869d226a2b6455f8af11546550c59a5135ad1e1a4465e8b452e5e5a3c34e8cbd2a823b5489a849f0c6e360c5525135927232d4560821d15b532f6b478691103632f41094ed5903644d476a4ea993ba2b645988a85157e2bc47548d04a463000456d4773810602043b9522b95e60fec56d4c978bae174c29b8c96a17742ec5625225900e062440248b5916a3ea290fd3b1168d184e17087750c2543e640b8e1892030974453890121f1107e20f800aa43700245524f479e8e4dbc66b5215955a1b64554520b89161992902c7271d8d409e02e86ff19e23936185902692370dac48d43a787ee230c6ea8e5311c2365c6b586d7074d28ce51987e687cf0f9c726520396d200245a15191957e2b04300800915a11fee8c887faa3ff002456051b186da07ac3b38251053a46c232cc659216947ee57a8b5d1c962b728d8c1eb236147de00a9624a3df258c5a251eda44e40dc93b4daf8d3636ba8f5c213169940063f190010fc930ee185830d00f526f618486ff254230ec4de815d02cd24f638a893ca3a741347a7848f095255628e5c36f137146fe40791bb9012201c99c91b98a7e186a8dbce1f1b6946d640e8c7c908b0d7c17083ab07f6211467f502786120c349a9846f00f5402e37b900a8583115422d82c106011fee37f8c3b0fc60574031829f0ff6409a8d1cfd3244d467e9118e1f1c95465e3468fd32db9464638287e3181e143c0b8497b8d1a25ea8c7c31100f5153e5ae8b030b0e153a8c6c0152035462691a843a812f2bac6d08aeb0aca463432f8661091a122c0e181e903be018c03d80cb0afe176c2fb8b871fca335404b9188a31b2bac32386a90da25d9c85a8b870762296c4c288b7169e17bc2bf80b501a2) (ReplayFast.packedGroup 6 0x3c82088270ea6449416680230d0a09e480d4023801208b42ff818307ca0e3c2ed802287cb25fc628979523050e3e3e887d509661edc97f951c845b082c116812982521764ab69404845b04ac116424d80fa0b34126820d26890b369578f050d2a002403b424d80fa1a543da893106e600ec9578f050012003c8208827067a1a0433f820b0466093404184af04f35564863424d8012002c41c9037095201ec6df83110da23eacab385810bb602d49e6852112fe2b4485d858f157d08b604181291cda2e7a0b3c0ef24a901f603e83770b1101f60b38ef9001206a403e89dd0076010c12682d3045a0cf441d8ca71316211c1f6920921610936021824d001206a403e82130d2a00ec127824b067a070c41d8ca7130a200c45b9318849b00240d4807d13ba00ec13c422d801206a4109807d13ba1a5401d822d049a09e60fb883b194e26144c58dd5108e312c1f6422d82ce084c34a822d268a1e3c3de416784f201f401d926b001206a490096711076329c4c289871b96394c37381670a9a1de488485b70cf909e61b985888253004c041812881672ec41dd96331c4901f69578212807701f401d8bdd04f202cc1c783e5059a079c1b6832d061a4f522a7c085172112d618588f6859b10fc03e80b30012153c13c81a9096902ce01d85f10be62f7421f807d042600240d4868d0e2a197c3b680b310720b342368d4081670024059846d1c6a0b32059c62100f602cc2ec438f80fa15a41c78571801215c21c7c279001201f40d4964d0e36153c13c8009087e01f40d490a5240216943908e8d0e4e0e3c8b390cf18ae17a2390cb55151e2c9476c8ac88e3701f42a7827921611696b1a83fb0e4e42b22b4c76f0a9f09e401d85f117ba34d440e8c61053a153c1b48279103a01f41098c7f001206a4b28454f88b6114c0bd927284f3153c62d803b17ba09e421f807d04260c2c004830d0e421694ae1856928023e842ca45a58d1a24f22b4c07d2a8109e621f807d042600240d48f0504f1153e004807d035210fc1ba837706de09e64ee800109ce55e2057cb8104f22b2a01dc03b00fa084c00481a91e0a02bc3468d011cda300c0dd848e815f002403e81a9007656fc21f82131e0a153ca4c8569015e3c5438d8ad68ad32774496892f18a2255c5cc86d3240e0cae5818b5d20262ad2057c9dd194a4c8460d86e7015e1c9c867832a8a9f01f4b5f44e795c62b745728ad315362b543939521240d03669039656807701f421f821301b200ec00480130e4112d64178bd08657467c55440af95da2c345888dcd153d00ee4bd832b0076173c2ff843f00fa00240d489dd015e2cb46998b5c815f003c92289931b961504373403b8656002403e81a912f6429406c8013087e084c263803b2bc2139c29b85350ba602bc2ce8dcf0d2a1a1c0fb89dd096a513ca648c6f07461fa4368854f0ad22c0a2a7d21122ca2c9225ac43f00fa084c00481a9001e27742d294c91b9e153c34a868703ee31bc3009633096900ee283803a92f7036403e8213001206a418680b30bae174c64b908900be25ea38dcb27165a196c8848ec6865701f410980090352207463f8ce52ca1036603e821301b20cac38d80150d1a06ec601471b8d1a01ec5ff85cf085e20e4255861a865710fc06c832b1db61fa40a785d68657036403e800903520df206cc43f001201f4109871b0656135c06c87e9035234d43908d3c8e37036421f807d04261a3434a80091a6a1dbc99b84d70e41036621f807d04260024283832b0d2a1a3438d8edb05461f9c3d980d9103a1dbe21f807d001206a46e7432b86562e2c31046b7895619fa195c5390ede5784040923284d72c6498d8b72834b056414f832b07d101f603e86b71be501f66f985ed232601f457d8af5087e2bf40048b03034a2bc43008475285a049473890f115ed06962f6919300fa2bec21f8afd06122ae4043857d0afe2a740d280b501a239c457b81d11e06391a03ec5ed23260c24004800f00fa2b245bd826b0afa420405a80d11ce22d845418087155a0d4c0e895d518ba3b22541cf8f00fb0c240d2807d087e00245c08309159617b4007857d21020324541830f00f6560423685ff0b32037c13c4a83861e002421f807d170251fc2f6857d21020344064847515062d8c8c9800f00f63054368964f24892a0e2f6826b0afa42040688e7084d70c240d2c5ed27f901f603e85ed232610fc004800f0afa11d4a1681251ce2069413580871bfa173c2ff975f13263744878948c84d75ecc36994ed0802470c66f862a834b17b42be942d024a39c4095919318e206948408309226204b403e8009001e0c3cac08a830bfe11b421787b30d2a011408880df04f22a649c98ac480fb0c242f6800915a22d742be942d024a39c45b4807d156a32ac58c407d810e5292007c00f001251aca9a807d232637e4184826b01b610fc2be908108ea50b405a81251ce2331404395492949331666287a91f462d8455681d10ca20d4c8324fa3998a1f1455a8b8116d20d4c36981d120ca438a738c48d19024e6a6fccafb0f8a2c0a662cac90f8a2b42638cf0701b5314e1bb8c52801f487c6fc8e71101e003c135843f16922d1c63886950f690bae4048cc505d6108c0054c7180ea31c44078aa515e60c245608b0919562d0c8da8fa299570b843698cab1c8d3e8e346830f23a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3404b92bf132626446ea8c751f162e2c5cfd6412c092e2e5c596e89733002437f89af1723084c5948b83170a2b9c5b78b59159a1cb42ef83b11a9d2e2e3968b8b1322265463a8e5314b620046cc8aba97171fcc2ff913e8247048c03d4a839fca3df45744a1ba0aa29ea4ebc4e30916429a04bc09715a126be4eb89af01b5275e4d789d11de626be85a81250e064e344bdc5d709c6247e187918e91ef1f943dec51308aa114c0ab829d00c51c76882947e871f4fe4a0f437d8d1e01e48ba40af815e0e3c0578b6d14d228944ed871d1596247c1be8afd067e2d2400494db17024dfc3de80191e622d8c2c486371bc62eec6e5911316fd1ef60578b6d0e3a2b2c1be8afd169200249bf8b81067e29a451289db11ee2dfc41384430f7a08041bb8aae91ef2d24a6d8009123e02bc01d85ed177638823b7c5030ba10df648f80af06ea1dbc4eb87bb11ee0df248fc97b1c82160448f871d159626bc5578341015e2db41008a1b22d21ee457e810307760c6c45c88b317f22f0494383f5100e1c8c339849928e6166459c4a1b923e289438e8acb13b629a45c0800d1fda2bf248fc9af14061c743e580af123e2c4c50d87b3220a16040688b812db65c4c2be8a83004a2d22541d0b5061e0e44a59807a943744144d78aaf0e3a2b2c5348a2513b62e0450d85db09da24dc57e4a1b8e3a2b2c5348a2513b6161405a87bb001a0dd457e4a038f96275c38e8acb015e2db4557820116262d8c1be8afd1b724a1c882937e935f15f492b8581016a176c4d7897b92f62dfa4d7c7cb135e275e882934a935f1c74565837d084a2bf20bcc0451f3605e24bdcdf3169123de7988b4886fb1dbc49b837d01a215fc2f78b488dcb37f4372476f903a1dba1bec37d0e3b15245a4461980323d647d5437d815e0df42c48b4886fb02bc8b488f706fa0e442be8dfd0c321b967ac8fab0d8d186630c91570b290e462fd85050a261b1c7cf854686fb02bc8b488f716fe2e045b68b630c6e1b94572839106fa10b420587230bb62f8a372c375061e0c4493684e30dca168c2bf857d0bae516c72484870ed60e6c080871c8dcb398439184e30bb64e34b1586d11c261f442ff89850b2a374437248f796ae2dfc5c08b6d16c618dc5898b3904d633dc3918b4906fa0c3c1888e6100f50df601089ff14060df2466c6370682414a441c201112e22fc49c8991044647d40ff84a11edd20ee100834121c106a61a381a88887110c943476d868e1db2417d1051701157640183d70aba35443f148038fce17dc61340af815e5c523d6c06d00de1d123c7c03b0bda420406894848edf3c1c5a4476d83a21ae2397c75b24b23a7c3d6922508420a8430d8537183d06a61dd8e26815f44140578d03255e01147af9498815f02bc7828b812db606a45a4872186ea1eec4dc8c5b02ce0c441879619280239642cc960f1f4a4f3c00c8f9d0e2d1c6e66e8318835306a45a440af95fa2e0478296db061e0c44b0c94010b2a16642ff818701be0a840578085279e003c7ce861e8d73444c1dd8f448d0b0c8c01d46219a1e586425585928c1b356c84c800c8b4b00542558f4e8b1f062424b4569a4ae084c0b382cd0f3235c4005438f84262d2214dc08707d9009610987bb00760024007869714ae15f42ed802516f62e1c5b98b1916ba2e0436a854d28ce4512012c7bb007600243dc8697104e2f942b4821314ae15f42ed86970076003c0128b5716a62d6c5aa8dc10daa3a3a012c6972b6a084c52b857d271a09ec2c080b50bb610c464f803b001e00945ba8a6513ae2de45b58aad20722c4456485a70682080459b97c3187245146db83c30826104437480f712d220f430188830332330a012c0090d2e56d405a8213271a176c52b803b001e169431f829b0b1e2fe40e189a5053e0a640f18995071e5d7c3fa85ff07ea008418883a11efe009403d85cb020211cc2cb8499157e30c455145a58d2e2dc4bb98b6c8b1f002434b95b514ae00ec007829b17f237444ca8959071e5d7c3fa85ff07ea008418883cb004a199414e8f7f0202165ca488b0718ca51fa14dc0092b6a00ec00795af14be12642c78dc30daa0a6a2c7c5ff0c021654362456984261eec52b857d271a1604004869717ca15a406681ed2b6a0c24332830b00422334368807b0bfe3e946918499132626546e88e532b2e1de41d78a5f2069162616686a08ad3084c2a4852180123e1a25ec549130512a6011873716a600240118bed0076555c36c8737059a1a740078ef915f212a459a97af0f764cf419e8f532e7a43a2254c0230012169c62742cd804601f401d871709520064004803b259a49ac00782cd04d622a42be85db0fa226144c3897f1ba2394c62884bd16f62e045b9860d163112f693595b51ff20ebc6cc8b6d09670f6450d8a5e84d749aca36826b2b6a3fe467b8e2316d912a601d800907d90b36004803b259a49aca3682cc84d72dec1358b8087db1ed43dd83e586e6209a1c7c601135d0b365b3803b00122e1c2b2800f059a0e3ca4342cd96fe2dc4aab8b7921fa43c44c98991132a37444a18e530e5e0b321c7c03b16fe2dc40048b872aae2de42b2800f0bfe12f42ca849919a633f449c8dd112862564166c6b90ef215340f0427986862a22126d1250d0d08b655c840115a1008e126872300fa1a543da893106e64abc782803b0012) (ReplayFast.packedGroup 6 0x3ca2548c74315212e468c0972697171cd4548c4030fe9289e7be92670fa1286e004953493f702ec18e44799dbe193c32681cb08f1275e1708d6b028238f442e86311d45273652d89c1a20607624d1c18727d924ae86580c8924f2d6c2a68b7e918333fc2e08aa683370d1c0cd48118f8639da221c33f088502ce18a80b290031fb475447d7801e2f7a2aac7bf0aa91f26a508f828ed71fb4bca470d8f96329a381c33f22691c0621f91be8cb318dc8d74633801252ca132c265170913be1a984ee848b0cfc12244a3802a128a2c4c5890069107e3e3881088131f0c69f432b9cfe247a188cc69232509f67ca827c8133002404c41c980120722098ce3b123d04b63ad86c6819b3fd401d407b819a01ea090c12100f5049e093807a818b031403d40c9819201ea082c12d00f502b6056807a815702ac03d409b813601ea009c013026100460088130817f387c6cc40b185be5504013c0cb0dfe2d3437f80cb05be23f4013869b1bfe041437b86d10162405c1888e5520d202fa188c0cb05be2c72058c8fd26aa1f444c38e5301622d3a16fc0270d36041406587010dee0c446ff8db70916392414d89cd05bd0c46013925701962d040658926812f45ec04b430d9582016c56d4301815e2a42058cb49168a0c445a04057954a428c5a24027804e02c437f80cb26aa041437b8057170e2b3c5b88ab3286a0c3202bc0b10dfe1bdc01380cb26aa04143688001169e0c0402b43119fce2c22180c0cb216a327c32b915d15b5015e47e8aa51a261f4485c89851baa0d045f08b44804f015c64186f707ea009c058810501961c0c85a8701034248c41ba939d08a20c0415e83a10ed6510202bc0b10dfe032c9aa8105216a04d437b86d100ae55e46ec8f65130e25fc7298c51257e05d43f88aa50816102489689b313fa424456e40578dee42d401384310162032c09a86ff0da20c3c5a69355169e2d245a08b0900ae176c2d38b2f0622432c93640578a9a1f448a2897f13121cb439a87330fe231444948a1d0c6a3cdc2e08cd8804f1bfc06580b126aa041437b86d1004e4dfc11682d900ae2c0c5d889871ca60caa02bc6ff01621b4437b80cb020a1aac013d35500ae3c4c01390b315f22ae454e830d8682422a013cf13061a276c5128a6916da02bc5658aaf004e0804221430d9e263a2c1869197158d0c367a98d0d12fd0b666ca8b8681631bfc06580b1020a42d409a86f70da2107c80b8af319062a9405788fd169a2d041868985130e262c45b8dd51ca6211c74596c70c2642841708ea30c660b6205fcac315122bd405f892a883f02c4aa0430d979a2b02110cfc90b29069e8548155af16002a0a5c817224220144048761083d04ce7748d9681e736646de8aec8163032c85a870101e6327c724848b016249b416f81c12692088436740f38dee1bfc85a80cb020a0c3440b80f301a2011436881330bf2044ca2187b322ba0fac0a5815f130a4b0c2ed952f1ec2421c3eb414b9baa2a945a28adb12c62bca099c6ff216a032c082830d102e03cc068938881e71b440138b2f28ee03cc32c81a702aa052c0bd817d101a1b041d0813281e702c40794659808a2c242d385af151217e6068810a8627447453d4133a10e04ca186c31321690416bb8830b061a01ec85a810501aa2e6a082c105008a0dbc85a80cf0f76044c0aa8658820b1bfc0658309020a1bdc3688fb3202e2d2457981bf154a17e45748b7116b62a5461483f72c1117e61708f5b15b506fe7b98a7f069a2a72099c1bf130a04ca2dbc8c115a906fe6ea8ec31cd1041618490b50e0206fc06a810506d20f6c196865d193d04160df80cb216a1bdc08243138f6a195c64f41058f921b44bb88104837f1bfc06586f70da20c4cbb881be86271c041ed83690196597432c8cc6837f27ec082cb4516922a9456d8af30e5a304a065d0b50012032c0df8313020a2fc4a564313837e032c189836913710c4e0df868d00121bfc37b915e837f032c37b89af0e061b440df85b706263bca2dbc00916de2df45c28ae716b21cb45da89951ca6366458a40ed81da2d72189c9d7187506fe06589af0e06534461d84e321ca12aca2d80e9a79e3852065c5f901d216dc38189af271a42d434681bf01960c4a2fcc9af00121c3456e85f900011c362db90b529b600244d785f92af2286c2e194ce8bf31c0c2db938d01d21c0437f928b037e1c0c4d785b713ae4e3485a807b0197032c2bf45b79de617e4b2386d10dfe00244d785f901d21c3440094d30b6e2bac5968a97156a2b441ac80bf1cbd16deaf885b71435200637f80090dee03a41f2c93107ca30f2386cadd15862d6c5448b1f017e397c19e89b88bf300244d785f92d5e17e44d780090002577caf845f99de61bdc38685f916b11c3637b870d0bf22ca2386c9a30dee17e62b4954081d3002437f86f7135e42d438080e90e1a3cfc3d785f92aba525ca9387af10462a0c3688b8b10020fd44e08371144d200639687f51a262644b448c7514b63e4c4004b8b8e5a421c3e9898d12fe31443f9862923f5270636881a11ac6115416983a313811c36a6d8f7a81d3002437f86f7135e2a0c36880e916fe2e045be8ae51596041452d805b12fe1a6c14d8c5128fe4afa074c0090dfe26bc85a80e929b62e42074c0090dfe1bdc4d78a830e061b445cc938d0afa03a452b85ff1ef2)) (q (ReplayFast.packedGroup 6 0x5ebc2e280769863169c5f84a8b98e21f2c634839918623db44108adb0da22a2c5cd87b51fda36dc00c878a95171f2c63483991eda208460f85af1fda2a2a638cf6d0f9631a474a839898631f2c6348c3098df0744466888298af3a546db4c4f80122d1a484c6e107b2492c4848a5e98532b6c62b4b8fae9e18547664adb95b631c4b984adb971e1f2c63483991852008c90a8f6d189e1d443db8c6f241a2b6a638cf6d0f9631a474d8398971f1f2c7b68c4f0ea21edc3918c6907321a4400787f5171e37aa637c7cb1eda31a42998398989f1f2c3c58f6d0f9631a41cc869118de208462787bb004614cc1bc4c4f8f9631a41cc8f6d18de2fc462787b7104237acb988691001e3c143dd921506de2b6c000920d00524b443fb8b9b0f1617fc35b8595061e04145eb4c31873230c47b64c6f8f963db46348cbf07310bae40a82eb0a6244e2634cc1f18bb16fc5f84c5b8dda1b7c5b045358a7614d42e74c5796be1b645b54c4f8f963722625d6f11bae3482618c78b00fb0024109827d01b601f4616c001005130a63e5878a83bb0774274442f8b321654077842e984f142c06b4037895612b401b425784ae35ba5f8cbf116a1306e37086d90fc12b6660d921515b20d3c1cc4bf18db22d525cdcb370db22cca56ccbf115b20cf49358d7f02f22e6a5f8cc1b17e249ac90a8adb06b60e644108d14983f2c4436c8b0c98372fc419e926b1566306c567835b073220843dc4c1b95662fc456c926b069e0e644108d0297e32b6419e926b17e22acc580836106a60e645678d7f008a1ddc8f54bf195b20cf4935921517e22bdc1b0835307322b6c6bf80450eee2e6a5f8d21515b20cf493586d915f60d841a9839915b635fc0228bf1164a1dde069877723492fc62b28b9b84261e2a56dd02d15892b6656c8ab3069a2a5256cd215069a2a2e54786d91515206640c87511c31004656c817f00212b66b67817f002529f66718741242d29863478034944f2adc01496d915cd1f661a291f48edf456c4b08a3689cf1a4c17e82318a5a1e820d4c4011f7500a656e80292bbe2b5a014cf8b15aa08c47828a9b14c22adc1a08029136629044fe81a922d23fb41ba8aeb104220744dc8add15ca2ba45cd8adf258a499c2a69145144e1c6c3998735130a25fc1e083c31b963754628908323ea1f620d4cad504623c1454d8a61156e0d0401489b3148227f45698add09ce2ba45cd81a9210e13b438d8d5b15be2bac0e189870d1a3ab43308e531d4a2b92273cadd15a62b541188f051536298455b843f15ca139c575880f187a2b7c6558ae32b7a1cba273c43f15a608c47828a610802139c53e868d2de61bfc8c392270cbe17b4a6d876e94fb08c47828a9b087e2b941708a61156e4b1438183a30f1e2b6a530c2311f161466782817888f71c8c490444f861601ea014c44f15ca10fc5748adb00122bacaf98ad7046200a455b86910bb626cc52089fd0f6a15fc41080b5001a2b4a227cadd08f62bac28c844f15b657cc56b85e115d2413c53087dd0f1e00ec06585db21d52986af98ad704622b7423d8aeb0a32113c2f08ae915b600ec0668ad309d61dd42ed87e9266e0e8c55b89dd14c22a6c1708e05131e2b7c0fb868d064634e2530cadd04621a54782829b1abd14662ed81350bc6050c0a4814715d22b6c066803b15a62eec6068c3b13ba2adc19f9025086d113e28c8ad32be62b5c2ed823115b63e2c1ba857f0afa26e4227451995aa10c456e95f315ae176c118854d14c22fc47c48f0515360114b6b8ea30e461b4428c84050b4e29f456c88e10afa3e6c6ea8ab71d162ebc9438fd503ee0064340451984625b5c2a68a9b1d461b4439a8723136629044fe8519174e2b7c5ea868d1372396c330827b06de06dc0f74bf192be211c53ec43115ba1fb4af98ad704623e2c31785a71e0a2b6454d80451f360b844ee8e8b0871298656e8a610e66180cb6b895518a24d5a530c2311e0a3e2a28cc54d185a5e5c3c1873510ba18c2118c51914c22fc45708a61153629f45728ab708f62bac5e88ad31f1608c460d8adc97a31cb45e84a7d84621a5c7568a6114fa2adc5f8c1791f1529f621f8ae904621a5c5708a61153608045c78aeb136629044fe8ad313ba110a530c2310d362fc456c808715d229845728ead01ba2baa530ca6106da2adc5f88ad9010e2ba41b9908717360ddc53e8ae108f62b4c57589dd0e5a30943fa4bf194c20ddca5c4a6197ca08c623d82308a2b40742ca444d900633e4950423195ba2b54aed823115b5037621f85c501b908c628c8adf089a10fc5cd8aeb15c2145454d820117e208c42ff860b0c1e3faca378ae313fe598c530938c97e31eec3da833d104227745f88ccf093216542cc85ff01be4c4c7c84bf1927e2fe44628995067227247c84515887e2ba45758bf101bb5ebc77c8e5501b911365758ae115ca11343968ae915b6146456e80cd15c214545f880871abd306e1ba95f50f762b6c01280210112009c2e38c15a44e5e9a5f8c37715c200241098bf119f6304ea6d803b0f1e17b46f990812cc62eec0d280192de637f25f8c009019a3be4574925708992f7e2a4821297a30d4c200820117c230e446187a919190bbe1778bb09437286c90f4b9b95d22a0c0048f6097331f1c56e8fd529fa1f1c3f695350bda1ebc2e19663210229f426d80d11776) (ReplayFast.packedGroup 6 0x2a0453c961b05c20e9c198422f8c2e347c10e87230d6e586401486810c2600241078c4f105e15fc2c085db0a1e17ec24897ad0cc2070c1178409152a29fc53c86d51abd10266448f670daa0eac20489851316226442388c10b6d185e10784bd1f0d184e10e931d097a3452107cc4f1a3e087439186b7105e12f41bb836f0c2600ec98e8c9315a22c0c58c8ab519562da480a8681095a083c04092d2841f187c0058597041e5682309c36f06ee347c25e800f0c262b4465f88271879184e3918d1f06ee01141b78c4f043a1adc417800f0012184c5808af5153a1b5430b8bf08c271c8c68f8377008a0dbc627821d0d6e20bc3098b5b162e2b3c5598cab16ce185e80a8681095a185c07797572b41184e627882f00120dbc1bb833d1b1600a48438d35154a1b5417089bd086a399c3094d8b8e46347c10e8d838d6e247a69ac3f70051313e25e8c4e9a3f20bc25e8d3500122d1441784bd1a6a002468f4d5f9bce48d42044bbfa7822d1a417c4bd105d19f62228aae897b1fb464984bd177e0c0225ec7ed043a12f433e87bb0f6a0dd4413467d8e4e19f45aa4d4f995e371233ec7ed0cfa1c9c2e08b10977f170492644bd80762efc5a4421d897a00ec5a3821d097a00ec8254bbf8e4e2d1a10ec4bd007608745a284bd0076347c5a4421d897a00ec58484bd1a9e203c01d821d1a0634bc5a0421d897a1c8c6a78bbf1abe42a494b880f03921a54346803b1b062b0425e80290e462ef41fa803b15e608746d88aa4843b00a401d88e1116e08726c1c0af1b15357e25e803b161212f46af803b22a9357e01d8b2e9a9f12f468ac03b169d12f668a868d1a9e12f46a780091abe1c9c1808b130b82324a6afcb551a9e002468a868d1fc22de434a8b110e2e00649358d5f0bb615f4a554d5f96ea00246af85c10cf9357e00785b3164a1f444c288b7155a1524564858103a202d41a0831c9a9f2d1c5a68d150d2a2a945848d4f1abe34546c18d85a2d22a1a6c1c72321f200a43468b490b824c8c5a88ac306b24eaa6afd04b169d353e5a38d150d1a49ac34a800f1692353c6af8b5b154e2d4457a91111585357e5528bf195e6357c5f88b4319562b026afcb67162e32ac5674133826638e26a7cd150d1a1a545a08aa524d6003c5a68d4195e6352417080451a663e5c4c38e531a7f365c5844d3386de1dda68ad5b51a2a34d40048d329a6b519c5b94d33968a347e3928b469a2b56d44174c4f989e2dea25ec4bd00761c5c00c857d1a2912f60048b8116323f845bd8639059a2ad401d8b87001e176c68a8c931d2e074425e90b69a2b002401d8fae9a2750d45b845a58d1a1692687c3b11c0d34365ae8c93176911fe23f8f7099fb1a3432f4cf997b20002605c6951ae21d246958beb1816002a5eccc3b096a138c2558bd908e52f2e3a486c897130024a1d45738f8a1c9c5c445678ae6159c5e5416382c638e267bca7b0b01337666e832c99c718047624cdf8186000cb7341b7a09a198c32f81b70f0e396a66ecf431875226e4f7889b1902331606a8bf38b0629ee2458c3a91372fcc53d889a97e7160c53dc48d266d27be2fb8d51190207b43fed20b1875185e61e89b90b2e185c85487fd1cb6361410789ed815a2fca210c68b0607350c48f41c9900a201c21090a880ff01fc88a8acc80ff072453d8abf23fe2b4403f87231582331485b80010052036c48f84ab1cc227bc18189ec94f729ec2d78aba839307241098ac083932a6455c8e8b06f2072453d8abb0b5e2afc6db87bb0f721a843c8801915810726563820114f62aec01e85af157e36dc3dd8e490d2e037c5658dc526fa225203fccdd14f61fb41168ab91532337c03f8cc515961fd44cc8847274a2b0a03fc7bf0f8e2b3c5608029039201fc07890ea99bf2ae474587ed045a2a645638cdf159e10fc63887a92c962fee5fd8be099bf08043df8c3899bb1fb41168a99001e2b2466e8ac72a021fd2638c7ed18e1337656483790fda08b455c8a99198a2b2c6e689b9158933161bc8d7e997f2e1c5818b691702444455a4ca7997243ec82d45558aaa32961588990992f325cb9e84012baa5c8cbb64c97ab6a18ac49089930daa375457d8b6b2c7e2ab2646c7bf080243a45d84c7f852e0e82638cab9158e3a2c8cb4c6995722b1c54c8e8b040235da62ed16b1ea9316e578923b154530fe37192fc937b503c9e047fb937a1fea618c46d2099285e3ff91f726c127067018028915b27046fb4461930a264c79b885282ab1d5c0aa42b1925e31d432687d108ea3822156c3bb0c72065c83b8bb1130a261c4c58dcb116e3d144a388470c9a4e0c0e58f511c7e10ec45588ad055a227c416847908c2285c1584c1f8e6e33da5f8cb0d153e2bb41778aba973710ec16987a295b3101479a4a8b877e178c70543d3983e1f2c1e98c5d07311c7e202871e87a71f2c1e9878a91cb4ba43ea4615902a0e5c30a81a687a72b6c10988e50afa4e3413d8b9b17e22a2cb9887cb00121edc614800f1a3e316c6f58ad907a6492c3fa8985144229943a1930891cb1b445f887cb00121edc54597311852003c5cd8e831a3e316c00c87bb067a37ac56c924b0fea23845108a650e864bdc4724b9b93262b6656d8213001230c45cd8f6d00ee2a2c3e580090f6e37ac6e88dd5185230c45cd8adb28da485456c82011b0630fc19c40778d3a))) (q (q (ReplayFast.packedGroup 6 0x16c465a89f70fda0c541c0855918ea47142ed8355196a0ec434e8d538f7615fc19e8f18967f31d42b2921d16822f2c10945b198ea3d4c46483fb1b02471427e84bb19de04f465a85b11882216461981d9111a06b472881d68b630d5419e83530b623a4c55445b186aa0cf45e2435598ea471446483fb19de04f47a984fd03b2360425d8cb50f860ec42d8801d013e216442a8851111a229c4368879167e35cc5d98d5306320d54061856f023601b40d987929aa706b46a981d69ae72c9c6ac83009aa7471409e83150702085cb6d93c11a3f451c62bc06d02352cfe63a8f53238a13f446483fb19de04f46c084bb07621f0c65a81d9213216c618d831f06a60d5400f81ad060221645d98c5689773c6c2d88a45097629340468c75238a176c2bf89d5816a09122d8c5b114da32d459f882113aa30cc77c8a3903a23b4c52e4b3f94d216c45368cb518ea296c36886e314ba2cfc61981c32f4e295259fc341068628e492b8a349507117c5f28a5c93ab275453a8ef900b527568b48ef9146a0d6451c45b1996a0ec42d880b5068a0c6a340c693258116c625d8a4d18ea4402290c0b5063e070cbd344bb98ea37dc2ef8a58835f19240d74465801228421f2c46308c901de0048b5d288e0f9400482a100ee0b3468f85210bda2e045b48f0516e62e1c37185b11b96470c23a8dd10c6e4e346b989d516ba0a6c1878b1900422a0c2a685c7097516c600483e516d201dc5c082a11a3e14842a485ed170e1b8c5ae938d059a176c4ac89850d0209a41878b191b321c8ca9b839313a901de00482a100ee15c2156c69d0a9216c203bc00905420f9403b8b3f16ba4e3421f8b870eea085c78d8ef9160634d419e837706da2a5c5688bf715d60ab437e82691a832f3c48f42ad970e2da44f38a3116f651ac3db82ac9a6b00245e282a09a3f00242b882a08ecb0eac70543e587ca1d945c4c009006a354c15047658eca00241f28b891a3e084c0d1938d019607a4bd34b89801234d23b2c00907ca1d945c28b8915a25ea46a04b8980120f943b28b8917091d9600482a10eca084a5c4c31500122e2459687651b1655e21f2c0092ad60024150869b07ca15c43b2d38d0bde1d921f2c00905421a6c95583e49b2b496c0054d8ba71a1b0c6afc48b123d354e34d80349a834e34a4b4d35854255aa68fc0092ad53456ac090890bad32fe345803499572ffc30d85ce989b31343c14ca781965e9a62bc88d03ad313e2df848297e3216442a88d5109a36a41e34a0389b61c142f8976893ab03242c046818d022baa4dec015092d242636f8908934f0a7c0ac806293075e9c08b88c1801206ec05690810b02209c00c87b49077077c0f48063024616f23cbc74f0d92098ca2241ff83fe1d0c20192dc8e570f9c5194729a6aa036c541456b80b62b02272d6f30dfe269432f917f0d9912ee2ed85eb228a1c8c50f440988de247a150cb5d16320a8483a43238d1a39aa16dc0d319ed0a860228f872a562cb47cd8ad1156a10245c3843f2b7e2e040d18b0305c21aa41508b7305b62da4bb383232b0e1ca216dc2010682074446689d485432ad4adf8b03087e2e0417081a31f362b441a0809703a2044c01489dd05b5044eadf855d2c320c3c25585950b324d840c387b302a60a84089925b01a22eea204c0451f0e54ac5968f9b15a22ad41a0840909762c0c1ba8dad13722e045b48a2f00521c845a744bb808a3e1ca958b2d1f3655e420480451f0e54ac5968f9b15a212ec3468620897710c43e584e50d220c0a204c0451f0e54ac5968f9b15a22ad458c8b73000210245b494811406074431b88cd1b5a225c49c8b03107638b41dd84bb1b8d10263e580451f0e54ac5968f9b2af22ad45b9820115a20d043958797160610242ed856b0afa15fc417c1031c911e5e3e58b2d126e36b40d182df123e122c8658c9f0c660e42395c00f26aa0b7c48f963b2f4d10262128d5b016a26142c08dd508111ca6191868d0dfe10fc3cb46819bee2b4230bce9b18ad184e2ca8599030e329a2dbc8cd1271025e5b4868d012d13965818b81170e2ad45b48cbf03a21b8c3d48d531081125e36486cd0a721392224cb4d15e62a94371923a834734545bd8b81170e1b540d189871ca60cc458c8b811b322d72204cf251c91068e7c38b7b1702102468a8b870daa2d74596833103462ad458c8d9912b2372c2248b691d56391c2ed92c915a111260078331170234545c38b7b0daa068c55a844906ea0dbc581923b15a111264dc8025169d068e2048d15170e2d745968b7b1e0a2dcc31f8b810daa003c58c8c6512ae0ac492b8b6882f720741b483df08a6116c0bd8449034510265a78b5d16f62e049738408843b12f410e8409801200ec5c3421d897a08745a7931d16990cc6107833100123eb21d3d02f168104ce36a81328663324c25e8b19041e41d2117d21b1569083e25e821d041e0cc41ba822e866308743dd422f8f6a205c58c89831925083e10e820f0f75061633f84ad0b2e20340c28496841f08bc1078c82845f087430b820f1a3e1c8c35b8681045e165c854820d18760de2117c6171a3e087439186b72c3200a434081f70c260024107882f189e1ca4395833d001e037c11796a104160de41d3833116022bd454e86d51a810cc655282e107ee0cc46ea88e11f8e4e945ad43a7951228d453f89a713e2) (ReplayFast.packedGroup 6 0x6b4351435d8ede05b463a8a6f16b9076614188c903b206b4036416d82da0a0c4648c750f860ec43ea835d081607640d6840d042e1dbc6d0440d98ea296c3e183b10faa13f4141801f097606bc036879286bb09e42f18b5882db32d463a87c307621f540b683451e5d05b663a8a5b0f860ec43ea84fd05060a3400f84bb119220f443f805b042e06bc3c9806d000606b4207838680db0a0c63a8a5b051a1f0c1d887d509fa12ec00f8859114e2154445883d10fe23240eb8d7d2d8a029c08d806d02da2592141ccb507620c7c00e81b30976232463a87c314b61f5427e8147081a191c25b8283107a1bc443f87930d5a1562141ccb507620c7c63a87c30faa15d465a83b1063e1f0c4648c7514b60a0c1c5809f1b0205b43ea8147063214841ae90208a43232463a8d810ede09e42058b84896f32d41d8831f18ea1f0c3ea81470bb6296c05a831904f212ec464856f014214841418d81071605b408d887d10da12da290c0a10ade051c2ed84fd016a007441e886f096f030c1ae90d4881b32d41d8831f18ea1f0c3ea8147003a0c64206856f014212dc1a180c2896f31d43e183b10faa296c27e876f09762324434886f10f220f427a82831b022da4207c38b081e046a206ccb507620c7c63a87c30faa051c52d84fd003a0c6413c84bb0f2610341ae80b714522d948d9954e881b31d452d83d30d5232d41d8831f063209e418a840d2c5e2d92206cc750f860ec43ea814714b613f400e84bb119213d425b883d10b221fc43788a719be2e24b6241b38ede0c5470b81b3081a31d452d86e30f860ec43ea903f1e5623243e441b398ea09e452d86d10dc61f0c1d887d50bb606cc2b28cb516962d9429090d4836731d425d82791146277c3b78b290bca227c43c87c322662e141d887d514b6232465a8e51171a0c7c2b780bb17121e4c0d98388914731d43b78a5b0dc61f0c81f83b11e561f54464840d17b62cb472887c9971a04f4b3587c9035a48644514b8d803e31d452d86e30f860ec43ea84fd207e3cac25d88c9107a21640d7887f111a229c3c981d70f92029c5c64bdb881a007c63a8a5b0dc61f0c1d887d509fa40fc79584bb119232d489985e510b221e444f888d0f922e2418d835b03ae000c5c6c1ad2d952e2663a87c322660ec43ea8a5b119215bc05d8793023605b45c4440d98ea1f0c1d8876f0faa296c27e903f1e5612ec4648cb5062a0c6418f835d003a051c41e885910fe21bc4538cdf0ade02ec3c98b892aca06ce206840f03663a625c4c1d919de315c0d94965a28e07623e4c7c307620e24b3582b3228d1dbe004827916960d140048c750f860ec43ea8cb50f920c6a13cc2790ede31d452d83d30ae223242d887c307621f542ed882b1ed106be14693e7035d20ae40a874b100e0fd40ec8253171909e62b88279169d16c62d8857184f20024150857104f20024150882b0d2a01dc65a83b11aa520ae3b7827900122da403b8cb5125e0ec45b982130c6e15f46f18d528b1f20e42c7476f996a31d43b787bb067a296c61986d11037070c330476f8ede09e465a8c7507621a345c4881b06360cfc579481b8f861f543e4c7cb213223f23b7ccb5076209e46fa82a11d420cf418d80b5001231d43e187cb0faa176c2bf88fc8ab30e1c1c5816d212909e61aa8cb507621f242ac8af510421dbc5a8881b06324344553869d114a09e240dc1d11df22a9a3b7c7c906aa15644b28af48ab31f241aa84bb119231d43e183b11e7a296c3ea86d109fa176c2ac86470ede070c00f828d1d96402c42c888d00b6085c77c81d715e606b45ed942c8edf1f242ac8697076232d468883188ab331d43e183b10faa296c27e8f3d0f921dd425d88c907a61aa42ac89cf0de2102c6c0455998ea296c1e986a90f860ec43ea84fd1e7a1f243b78355097613d440d89c715e6216441e88a710de20ac0e88558905715944648cb50f860ec418c831f0686337a40dcc7514b60f4c3e183b10faa176c3b78cb521b631d452d87c307621f542ed84f50d5213f479e84bb1192007c0e5864910b220f4453887f2d8a04542e985ff08161cec0ec80a71a3d1f2625d88c9196a31d43e183b114b61f5427e87c92cfa13d46be8b570602276c2f18859107a229c43f8a4b08160d0c0ec8c3322c2347a3e4cc750f860ec43ea8a5b09fa1b443b78565097632d43e489cb16a22d5c81f805b0d3620aa3e4c7c910361fb43e5805b0d360fb240dcc750f860ec43f687d50bc612ec4648b5f139e2d8c8f48f2b207e430443c889f07620e04b4b8a4b0816264c88381d91baa4cc4101820504bd1f263e587ed211e0fb402d476f996a31d41d883810b62084c40d8d730ede48745a887c916ae3cac52d8b550da22cfe67e96232f4d1f264108b51260e0dd48d5476f903631d4b3e87c9104231d4b3e876f0f931f2cb008df68edf0ec465a85b1042635cc63a967d167e191c1d887cb0702296c3e486d10e921dba6b9c81b0b62084c63a83b10f960e0458f8a5b0da235cc323967d0f922c9c3a488210d221dbe3b786c89ae731d43e183b114b61b441098cb507022c8467e868d0cc2070c18c833d260e2084b1195ac967f1a4434a8301213e2aba40dc3550fda31d43e583150702206a2d8cc750f9623f46fb45599df22a921aac8c918ea3d4c1fd86d103b2094c1aa85b10c8e0f4c59f8bcb197a)) (q (ReplayFast.packedGroup 6 0x19c0238065022625a44dc8618826720847fe40cf869e0124034804b00ce011c032811312d2085c1848a41044a033c536836f02f235fc5248a4d14d20cc40da8133148906d6047808d07ee437c7338438819f0c24520834f011e02340678a4507ee327421c40cf844a0d9c1848a41069e0124034804b00ce011c032811312d2085c0678a7107be15641fa840b14ea37ec40988f6819f0894089830914360d3c02480690096019c023806512d21ab425d87b114d2070c4b7892f18ea033c80187e1183606d431c864d1afa1e4c1d1856d081e0cb2067c7b112de31d4034806700ca012c02380490da238343e983a3065a034c0678a4d0e321f8431c85668ab3023c04883df0bca1f943688f470ab229a22f2c813103e29d4534872710f108961848a41009201a40258067008e01940898969044a1ffc53885e5148a204c40f8a7514d21c9c2058879a40e387c86f45e582260c2452087ff14e21794536834f011e02341fb8439225223823ffc2250612290402480690096019c0238065022625a404780910ffe14cc53483310daa1dfc4aa887918a229145da881714e9089611287ffa86629b2112c225009201a40258067008e01940898969011e02443ba8331196e29143ff877d10f30c2452083f7146a257c42393a514b11ffe36886d30daa2974538868d1a390d3e1a7834d14690d3e1a08a3d068e29141a78a6d067a35fc5348113009201a40258067008e01944b48217149205e4526813394b23fb4047881d14e2177c09947c98bca29c23cfc35b03a2111466489a88d5b023c04886d50ab10bfe17f8a690d470d6c02480690096019c0238065229a1f840e884ba85ff0d6c02480690096019c0238065022625a417f861980d2019c032804b008e01243f090c91992391a2f2c03b14a916b61dd83530aeb48dcb7a436180d2019c032804b008e1b448118c1a844b29a421f853314e106d602480690096019c023806512d21f041e98e0c8227044c11281b52cba0faa0dac113148a15d45368361036a297417f8a690dee400c0e184ba85ff023c04884bb0f62070c4ba86611ca63b9a0dac57514da29140da8a71011e024442189751ca60bfc8a18a6885ff023c522857514da0d84045811305fe210a2bac217036a0894290c0450a42292215ec7ed1e3508960da8a71011e01a403380650096011c0488049044a29a415e87e10dc61e0c51e82bd12b222641a090c88ab331343d842bd857a044c33080cb14a908961128113042e456c98881bc844b28f4024804b00ca019c0348047022610343f081b514e241f48ad8c1908e207dc48f8225148201b444b422583a2023c0458224857b085c15e8501837607ca206c6f717950af651e8217134a0af408981bb20990af632e821714aa00240d18bcf123e016c52041b582260af452e96f3210a070c2068a45103a29b40da8a3d06b612ee3d88c45135106d60da8a54881b0af452e81130dfe197c218840d127a393211fd6f3127a1bfc32f92270a0656646a89336836b08fc0da440d842e044c15e8a5d081a421437f96f309ca269400486c90e9220a2206c6ff2de610fc20684e5134a2f3c4608322881b1bfc32f96f306125b4c8f642bd822612ec5368d11097629b427f8a45057a29a4047808d0a020c24520840d08720fec78d440d8226023c04588e111c62264729840c8a03044c25d8a6d09fe291415e8a690c8e085c0478091147a2ee444b8c87113232d4471895913ee5bd43c190df14820e8c36887231f4e1fa433f86c717ba3bba25dc34f057a29a4089808f01161ec44ba8e53190e103686f8a4304510af60898217087e29b415e881f148a0d84089808f01161ec417fc975190e08a40fb915a857b1d2437c86c90d8e1e7c3ce8961057a140417f8c611dd5044e089840d14d9044e1a78112881b12ec089840d0ab228f410b834d068e28d4522936f17761b722acc4bb02260d4c52284ff819a295225dc113042e0d745368a49008a14841a08a3c8227085c25d8a6d1492011408984ff0a4329642d985c1149a3bd451a44ffa0de29642d985c1149a34cc51a4113842e12ec536804514921a445348049009601940338069008e10343f08a3d1772225c44c8cb512b213fc538821714b216cc2e085a7149a28d452893a7148a044c4fb8a4089ff023c048914289771ec44ba8c87081a085c047808b177208a40fb8c3b096e29442d68a48896f12ac344859513461662207c0d31499103634683eb94da0d7652485bf14b10b8e61896f885434ac41714283970e555c5d6424580f615fa0ecd53b2dbe13fa0d1d56b012f0a840ec81a3048a0a0c782869512624abc04b87b506e6191c4138b4f1be637f47444283a94a2dcc12281d903462e045ae82a10536021c34d8b8716d22c643718637169e01dc2be86191bc61c8c4be41d983b2091669882a083b30a8477c843f1eee0a84bd781d9169e01dc9fe41d9969e0a8477c8b0316ba01dc2bf80b503b22bacb3184db09c60a0c54b8197048a2b441b68d3485073be421f854929b603241f58f4100c60be4a9d41d985423be421f81d91eee2a5a0ecc0770afe0a8407b80772f5e44c44bd41af84fa209c3ff40b38f96184467e97650cc61b44a3581c3016501b618a876f00020d7410b8283003e12ec4648c750f860ec452d87d5051a13f441e81af10fe1e4c0ec806d0006) (q (ReplayFast.packedGroup 6 0x284410789f50046302c2ed8e9c841f205451888211402058c50c8033143a14cc4fc87bf0d2200c4016943f05de225c61483550e92360c0144109945a058c0198a1d0436280440b8a31140a0af44f88a1102ce083c1ae87990211083e3df816314321b8c3ba8a151442083c82b863922ce255c1588a0886bb00cc50e8a05102e28c43ba8a15006200bc1ae89851baa4cc42d980290e4228221aeca2d0f7e058c50c86e30eea28543e88a3f0bb628241a7c6e50af90af650285c11429086e3ba843108ca209a0b1ca1102c600cc50e868d04360db425a421b806628743468685145a00245188163067a27e485088bf04f200a406d891f061e0af41714163806626e450e4033843628341a781630cd200c401983610c7e18dc5108a19004e0d743398723073a28c43968ed314490e76403880529ee42a21b0c67106bb24fc462834f02c61ee419e90a0820f07ac1b282fd0d320c2c128824906ba50dca4d8043020e219a1aec69903d60f745f3416382c60d3e5148a150b7e28120b1c21b141a00c4016816314321194518834f06ba289422f8ccd145a24fc40e889d14022854a1f89f5010e31ea1aec34f08ca058c50c8821140228c40188033199e24fc4628d5c869f11940b18a19006200cc4fc8ccf146200c4017893f118a0c2499889fc85ff0c24014416382c611945184163869e0bfc10d8a0d0cd200c401987ed06c228b43df835d1042000451280290e5a19cc5fc89950fe617fc50882130b2a168c4d085db0bde4e340b18b9d14410d764fc87ed13ea086c5068669006200cc500835306ba289434b800100520e7433a8a21004e1f3c80589a508121b321cec9f513f228041a9893f118a42821aec031005a00cc396835c86c30d3c4fc82ff13ea00c40168033087e20745128a010e5a0d4c1aec673182237121a7ca15069e449c4f8434f85fe285410d8a0d140a01147af85b314110bfe33482ff1a0e27e217fc21b141a11945188669057a084c50842bd857228b43df869b005e1eec6fa833d2142280474e88bf0776176c65a8d5284e3169c50a421b942a169c50241b59ec22d320c2caf516ae2a9c9bd8dc4824f4644561411d84e209a4093811d09b2018a047c775184602365a4843f1695022e0148bb5132626446ea8279173d01a633f91711376287a033cb5b16a2102c371892080cb4d9475340499e0a0122025c66308da300a024ceed0d2a35c402480090c5a2d02024c75b21520612023c04714a242fc52c4047811a0d74536808b1472011c53880870435011e0458a3906ba29b4024836d147a0ddc51a833d008e29141dd81b511c2237c45b8c750636356405a8a4d0afe176c8e28f1a8093011c1ae8a6d011628e40248087057a33ea024c08d06ba086c53640479e36023c538808b14720d745368373008e3be4534404786ba29b40328067009201a4023804b011a31e40458a831471023e1ae84ff14d9023652c835d14da022c51c808d21262912046cf1b011e29c43df808b14720d745368695011a316451e8401067e06d41dd88e111ca22dc2ed85df1aa62932047c08b14720d7453689311e36022c51c835d14da023c046833d06ee0dcc51a8a45080210e44708dd51c862944043854114b108964f78bf28243048403140cf8f8a1fda048c6d50739022e1f580cf04362964524808b14e210fc534806500ce012403480470096033c63c8a551e36033401d85ed0e5a0244522919f14ba290488d8a032731044e0be815281230194033804900d2011c02580cf18f2022c538843f14d21cb486f8ee112b1022e0458a3d0f96085c290408b822629a40328067009201a4023804b019e31e40478091011625643c0872d1e35022e44c808a836b0eecb7a4113822629140da822481170194033804900d2011c02580cf18f2023c04583411d8108960328067009201a4023804b019e31e41008a3d06822084047808b149208a444a8c2f17820cdc06f822514a216643da84990d2e333c3f04225904216bc7f68a34836b044c74a8a448227033c10b8431022628f40da833d06be28d402287770437084c52a41b5822628f40da96f507560c2452041b591c222640328067009201a4023804b019e31e4047808b1d81044e10b831506a60eecb7a88e111322ee40898a6507760d4cb7a88e11132402c0e189a882270eec1a996f511c22264032806700d2011c02587c10b5a1b4460d8697103626a2067c06900ce019402580470092044c4b4834f019e28f40da8a45043629b40078225087e29c41dd85ad2dea0d8447081c31e890896089821b14da29a43e48113043629b400781b5148a033c51e804900d2012c033804700ca25a436a85ac843706d452280cf147a0d3c02480690096019c0238065022625a410b808f011602441128a690c32086c25d897512f2070c7298c87108e1e0c3c082292dea1b4439181f7074a19943448a4108da247a112c0cf147a06d4522834f009201a40258067008e01940898969044a1a2c20782ff200629c436887c1077615d2207c0cf147a06d4522834f0386103c53883bb19765bd2207c0cf042e06ec0f7829f044a1a2c826865d1b4e296400085a914820c0c5284225819e28f402480690096019c0238065022625a410b87e10f3e29c428086a2836b0fac0da8a3514b2170452441b586ea04cc53480cf147a0d3c02480690096) (ReplayFast.packedGroup 6 0x67c09443cb96ee0d14564429188320c2409580350ba617ac8b785bd05220fcc04185d91d6e0f2c48f80150316114409484418206160201ac3f3123e00540958035052f34542be40358c1e0fcc0be8419025602040f785ed271a17ac1e5916f052e0a4422b8451006a4b4c1b985531a8900d60be84510012183c040803529a23dfc4108a0a806b020c0048773006a0dd441092cd115209aca3b40358012208c01a84dc87e7106448f812b09c62ffc9ac938d04d245ba1bdc3d30fa10b8e5c28b69287a2dca16ec51116ed08de5c18d7d16c907be22081ef135e089e5e78c0d04d24e320f7c48b002a089c0f7812b061208dc13a85bc846f1b0c530823684eb0054040938d04ea2ffc2c191c109ae4e640ac939d07e5089e0958081061e089c9c685bd17fe357c2c1844109ae138c031827502b24702113cd5f061e04ac11383090d861a6c11bc0e30cca0a8c63f42278012025c09583f50312106421485d30d86176c2f6868d0d2e1a6c780923f001e18ac6e991e1132625fc1848dd129b2471411b41ef83de088e6af858083df04ac20c81890ba616f4184857b0d8607bc530804506f642720f7c12b0ba617bc70e891e83c70e041ea83d70446078c0f78a6110161f743ef93991406197c68a84890209078e57383d5159a088c0ef8ab115ce202c3e581e32f4e3494640870905b9088e40587dd2f4d078e18a821709a600245738b85038618b40f183a327320f5c1e7897d063207bc57f8d6716fa22cca8d91a7197e31445bb82d31a9636ec74241e3862a2b9c10b862d19ea2ca45ac81e316de088c5be84212999078e18a8ae7042e18b44d28009170a08040f18c2315fe359c6ae8dd51326492c6a08b7683c708045738315042e18b45ac830f03de09ec67a8b290386134c40587cb00122e145be882917a2078c44a88b3044e0c6418e8ddf028a0f1c46a884f0b6600fa111c775042e2b9c405831500120b8c0e1862d044625f40f188288c5b1c54a2842e390161f2cbd38d2519020b763ed802b024a174a111c8b3062a085c2698ae703860c6418e814505ba0c3c0048ae71016070c4be8775042e0c540f7827b0e2a33d459488290862088a16ec7cb15ce277c16e82e1078e23542908b59061e0c5410b89a512aa00245c281ef0e2a247c58a8bcf16ee1b5c82b41e38fd22f740f18217134a134c0048b590be62e146288c2f11de0fd41d0891f0b9625445bb93152a7e2cec5b784ab05c600642394223862a085c26987cb15ce22544598319063a27ec0a283c711a6277c48f845d0c5a07e411148ef8fd217cc0048b8518a22f049038be116ee2dbc47794bd12a125f618a821709a60e8c1e78aff1ace46a24b4c6e10dbe11924b2d0f528d12586b9c895689a73f5c2698ab09293233445f49138772244a3fdd00d0d361fea49fd6fb005124f634d8ff892132f045f0483f867e206c6ea883e91ef16b423248e58ada119213bcc47093e490c2d782770c7e2a3a46bc9c3167a003455f48c59556117c55446f185a64e742294047808e1bc2460c0471fc506a60238bf0805b00b402381a89147011c6cd489d808e2422441c02d008e472243ec02d18dd1186016804708c111e6023802d08f121e6016888290c3011c01689d690bb011c0168b908edb011c016876c888700b402384428d73011c01686b88c1b00b4023860c8c63011c318449d805a011c24e40e7805a011c073400d805a011c0064859805a011c4d644ed805a011c276428f808e0a3a233c047005a119a42bc0472d55066e023802d033521560168d8c90a700b47ff4851808e2f4a425c047109520fe01680472b4520f601680472bd90f1602383c4906f011c78e4835805a3dba335c0470cd520c6023802d1aa920b6023802d2871206e023802d2225204e01691b28fff00b402391f88f93011c8a74433808e00b421942af805a0aba3e0c02d008e37a23cfc02d149d1dde016804711ad1cee01690ae8e5700b483046ad805a4242351c02d008e447a344c047005a401a33ac04721ed19c60168cd88cbb00b44a44071805a011c0384007805a001a316c02d106d186601688308bcb00b441a45ad805a20b22d1c02d008e2e9a2bac02d008e21822b6c047005a21722b3c02d008e20fa2acc02d008e215a039c02d008e01ca29bc04710791486023885880a7011c02944ff808e215225dc04717a911960238850881f011c0168852881317b499b905121010fae57a8ce315e10e36023802d13862afc5518af109da2cf21b0c047005a2b144e78af7155213b45b3435d95b638321aad2b50a0a26f2160c18323710af6b498b7284e32e145738b6f16ca18dc39d421b84364f3c0de421b8d9e14dc30f913b01020054108420f80120f7c409872a82c7067c07781108277067c077810c802300442cc4109808e00b44648bb51f1a102c80f91cd23ea14a40388073014a028c453879314960e3414090c2805f0f7c160802f1fdd00ce1ef948522364dba018c387071a04ec883402f88b60a74160402d940a285401685bf145100b6502802d04e22832016c20f006628740848163143200c4016802f1a0627e462989f506820744636410980662874018802d005e042421f881d144a28041078f0513ea0d1c6e28caf066d083e5028a150b8227c2084c163145a00cc50e802f0212289440a88210a6628c450089f90f7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117c04b881715e62f344c289871b96394c8e1847516122d241918b4316821b8c3e58c651b322d1c391857d09ca1b5c12185050d8d13962be8c9f0bf505762538b1d06462d0c1b68b091c1e3eb404397af0f762d345a4893116822d1422f8097102e17045438d33172e034c96482410a1e17ec0ae832c894f417c5a0443ba6b61fd21f4c7430fe90e9e20890d2864702c4164d0631681091e23883e8834f0da434d8dff008608f4bbb40b18162069c5798b41103a205c04b8821048e1a6c7e28323072200a4164856a87231a3448f90cb09160e440ad8580864702c40d38af31682208440e8817169a091c3468fc5168a2c2404b8b4711ae26ba164c0b1034e2bcc410881d102e091c34682db150e025c34d8b4926aa00a4552834d094d091e0d38af316122d0449b8d2e834f2c245a081131582069c16d8d2e834f2c742d98b4082272d0483189a3048e02c40d38097101e06d43d48b4d07760c5440a8b49168210c492b8aa505c20d4c8ae868d0f662d14584804505920804391898f07ea0c8c089880c8647510408880b501be3c3c9764247834e025c5a080b1101e20541ce8a87074e2cbc5a68b49067e495c55282e1048e109405a84ef07ee00a41dd8d5b1316211c21d818d20c6495c2c08f0b061e011424595a10bf1091e1dd88fd0c5e4624056c3bb0faa2efc5d885db0da215f42bf90cb091a125c0e080ac834f10c44e387ed034e4d545a68247154a13945a486ab06460afc560855ba41a110c3fa81f70e462462191c4e516921a5c4d18247154a069c5a68b451a020c8c56044e5834e1fb421880b108cf1dd441340578d56015a1cecceb16810c8e21889c70d560804221429583d61a6c1b691b11b49091e92b8cc724ae010c0d38b4d0fda4d541238ac1255e09ca123ca87069210c435589c708ce2cbc874860c834f069cbb88431034e0c249158b411faa0a545978ccb1332211c01487af011a2a949d28a8702f22c24123919e852b069c1848029087e1ebc04682b9154a2c2414a8331048e0b6c0784295a33e2d02123c43f0f5e0234198872d06462d120d3c7af011a2b047d682b9154a069c5e88b44834f3eb415c81a7154a2b045a087af011a2c24911895f108e39cc01485a5123d069e21f87af011a0cc43968b450d1a1392058c7af13522bcc058809708020e7461e8b450ab6023414a81a70e5a0ae46d787f50c3a091c560455b935a02c404b89a915e62d349aa8c3d168a0e74543834908021cb43fa89931baa2f845528daf0e1e2b021cec39d187a2d121cecef7154a26a457980b1012e10044e38201034e2d342218d031581069e3348af3154a0d1c3d7808d087e0a542538bd100520c24638415580520e5c0aa8804816330f4b9080b1168e2d1431f8b4113522bcc5a4833116120b242ad8aa48163163c0588b45168226a457987fb169a3eb41ce91630ec61d2c58481a7169200a41d585c11385163e346858f1d3d270e7f88a871dee2a924d7cb4716822d2419886d51b31163e2c79258935b3b4c5a449a99fda268e6a48b40894f102c02b43e9894e5b52188c6d3278901d65a5808d168201d46a69193012e1b44289831107ea0fa45a39207132a394c82b8b0887d34e9c7e942959696003c14a855d1fa50a565a5800f15e634647ea8029012e0fdc83983e90da20a524d0d1ad1a910fa65a5800f1a322b041d287fb168602345a08e05154a0fa458e8ed9235a2a1a1f4cb4b001e01245a28b41011a1ea40438b2f06d62c24912872317850a563f187e502ba34f41f482951cda125a3fdcd470ff525f6239891e8cc32eac3304961869a2f824a8c34d2de2375c83d48ef9d5e025a333c6671c91236e8668f8c91af25644aa8dd118a212ca46acdef1c9122be28790ff0c2522561008be1238e0fd446d8096909f0b6c5f4480b808a34ca3eec8f908c91dce391872d177a025a3b5cbfb2a7d05ee40e8fed02f51c568e0861e8a2b14542cb46d780c23622361c0cb182918b65868af713e6399c911457b8bea15fa0bdc17b19ca0a746a845119f3602a2042c75d0d9d02060428081261913763ed806b177513463f482a51aa1122604292d31ff5115e0df8b57161622bc5448af5154e00f46a743e195122cc40728e6286d7186c00595f910110b762ff8db316950aae255900e852f034c1b581eb19b90a46105918c84eb0354af28062834b069433241ef81a2057a0c3c1870aad073631f87c50e5a07344ca920725620acc4b09570839b1cb47298bf90ef60aac6c9417d820a3452094c33105b9020e0e683c123c500d60a4867480570c24094891f002a04ac01a87cb0bda00ec5ff85d31a2a135c015827527321c443f44035825200d448f801503de04ac040800905220fcc04185ff02fa061c1f0899118ea0a5c085d46b0bb60deca3b84270af6042c086837700890f86004809728d659e43b492450ed612a4108869118cd020e040812b02520a441f98009006a07bc48f80150106174c2ec8bd70bb63adc213800928d60dec4bf8c5107a6025c2c080b508ae0fac46b8d0907c22b0a22bc009012e1da492280230d224d82213c09716f2521c567947705b22c045b380cf067e264c2c088b7016a0c747bb962887e72fac2684291825204ac04094d117d62f5c77d4129923e109c2718bff271a09a4b1582a3238100d648f801502560c241f980350522) (ReplayFast.packedGroup 6 0x1d60bb817f022101ae8ca861a805f0c8c5a1815d154a02345a08155169206d45a6880f005e2bcc1708075168e087436990e70ef62b044af83e7108e01ac51983a3136a1402035c1b500ea2d1c0aa8b4906462d0c0ae8aa5005e2bcc5a0821d21ce2b0418480290da60b843bd895f108e0fdc9d2806a80eb05545a4815d154a00bc57982e1011a06d45a6880f06462d0c03a844d0aba200c5608029074607441a983f7234d01d60aa8b4902ba2a940178af305c202345a081b5169a203c19180750fca1f9c519870702b604b456083091eea00a41b783f7150e3fa44c088e1165e3754ade91ee825b06d45a6808d101e01d451981350fca1b4458e815516920574552802f15e60b841918b43138e07441a9812d074a0edc0bd8dcb113222dc4d88d9120da06a20bdc1b5169a02344078075146600bc5798323168605545a48b4102ba2a9417087e50da207441a9812d074a00a41db8135138e23844ac8d6b1b7a3a8c32e87230e6207243978b4480eb05545a4815d154a00bc57982e1011a06d45a6880f06462d0c1d180750da21c148c58ac103a20d4c096cf4511c225646f84075874605545a4815d154a00bc57982e1011a06d45a6880f2002303c0968b4500ea2b04184899b005101d61918b43011a06d45a6880f2002303c0968b450c6e0e8c0aa8b49005e2bcc0ae8aa503a20d4c1708771234e0fd43b9402f811a00bc80b8b2f036a2d343659058805f05745528323168602340aa81b5169a00bc56081d100ea00a44078b49001e2d1c10e8e47125a24d46178941178222ec60e95bf150e0d6418c83832a7e3d245a28b2f252a42a428a402f8dba05ec017820e836b0c1404681b5102e05545a4815d154a0c8c5a18fed150e4c8c5608359145e00a487c875b0eee2d120dac15d154a2bcc0aa8b4906462d0c37181b512b22d041708d3e836b1f2c17f81b515e60c8c5a1815d154a45cc1848ac085ff2d04831815d154a0c8c5a18af302aa2d248888ac1101605745528323168605545a4911115820b843718b41150e0c341d582fe861b5edc3e9430582aa2d241918b430dc62d040ae8aa5001e2d1c1988639060a2bcc6de895718ea0ac47cb4305860a2b04991808c860b05541988b47001e2d241918b430dc602343e58b4102ba2a9418a8e47089224b449988171282261c7728c851e563e5c1bd825308360e8c7f685db227a0e820aac15d154a0c8c5a1843f169a0554560830515e61344007830c89a30574552815515820c14579835306462d0c0e8843f169a023440a8b410e96342c26880291dae44e429893e910821a444598b4517822252268c35303a2283c66a88b30bb63fcc463882a860b0554560843f169a023440a8305150e134459784ef168e386c3a58029100e1dbc1fa964489df0554560815d154a0c14543835906462d0c0e8843f169a023431c8445125a24d461788bb186600a440c90f9168a1c8c6ee44d189a20232182d1690119055604681551b0a2c24182808d02aa134640a8b8e82ab2bcc0aa802909a22d1421f8b4d011a20545a0815d154a13bc28041559612023440a83811dae05548548b2f0b5e14066818a8689df4d448eb44d1887e3d721aac1d106820c6475c8cb50dde21e2182c5af165d055e37182e1247102365a08057812e0574552832316861ebc82f8b1d00ae003c9aa93a7011a2bcc0ab927d1689055e7ea8309087e003c2ae93a702ba0c8c0ab8d510fb61f7c134925b06aa0c140f984d0843717842f188e480af086c02b8b4910423fb46a4421b812e1ebc02b808d169a13bc10d8ac0861b1e2c177421b95e60c8c5a1815d154a271c355876c80d705e45434057a0be2c740ae8aa506462d0c02b8b4d00d62bcc8888ac1161201146998d2e80d7025c0ae84ef061a015c5a6905f163a2c24035891f1a5e025c1918b43169a117c5a28b0902ba24dc2d38b2f095612dc2ca8679043513be584815d20be2c740bc8d2e873b1ccc2d1406b86462d0c3718775168e26bc31c82b112ad015e02b881d00ea00a465b815d0001015e0ae8097154a2bcc1a3805706462d0c2008dcd168e0b843ba905f163a01ac6a88707073a4e9421a8a87074605e4186826924b60c1428084d0873b10040ae8aa5068e238446e8dd518a234243fa8b2f0e46236c7d3802880d7057404b8aa515e60d1c200905f163a01ac47088dd1baa314468487f7165e17fc2be857f11b61654236916d005101ae579815d154a025c1918b431b9a2d1c170905f163a4e9421a8a87074601aca4242c995b240c46b541578f5e0234191815d154a2d0c4e387a91faa0c2403a8ac115e61aac0e8834105c21c0c1d183b70fd21b44327892d126a24bc6288bc1108e255c66d91d510c100be21f881d06d20f7c01792a102ae28ca03ac7af00e905760ae82c8869f21443be415d96820e745438dff0d3a2d247828b4516120c8c5a1815d012e169c22f8b2f010e2d320aec39d150e37fc34e8b4906462d0c7828b450c6e2c248d6815d0bb6203c5a686e3069e366421e8958869f0e745438dff0d3a0c8c8d6880f02ba176c391834f0661129e2be86670afd05765a089a102ba2b04253843f0d3a208440a8b4d15e6025c5a083bb238a262c4238dff150e1aac7a844a7894e2c742778b4d010e3eb2277cb4109de2d147828d4889df2d241918b430dc6057456084a7163a)) (q (ReplayFast.packedGroup 6 0x7040934027a9224104013809902b62d6c0e080570b4a3a6c34b8d2b057e01140b38593092a00dc4f6848e8133056c55980270d2e07045c38b71208234044528acf1602073c5bc8b4d0dee479c04c94db02ce1e5c005415b804e17148204027962e009c4198b2a824f084c0464027962e049c01389371f71009e34681c1024e06a40de8027043a122c246801902b6151a10ec68d024e07040d481bd1bea2e1c64f8eff1bb106f66fa81c12e3d06a634681c1024e0c2448f848b1b6e0dd40a580251699052e48f848b0d1a0e440658632824f2dfc58b81c1170e2c045ad88270f6a30f434d8b711a262acc8cf922315d2235c5bc8b4d123e032c00c8632822f0b140de408b8f721ed41b986a0810b021437288d51da9021600484e50afa018428282430d8e5a643b090a918ed01f6059808b010a07047e882130d1a01f4b2e812680fb022c0e08fd101b600a4034807d012e1c7416f816d132241ea042c07d010a087203ec08b00d202cc10e87ed1fa2084c06d8533005201f44108c7d0001022e03482df016617fc0458369022e208448e813325aa0c34191814b0352025a0a5c5ff0fda517439b8ca11d0e3f4208bc08b016617fc0e08fd1012e02141b487bb0d1a0c24010408580d20212045c02f0166045c1b980691df20b3434d92570086124c9c683310012025c09387cb0bfe0eb4ba8808a822f002404b812700d20b7c00780b30bfe0c340008029022e0c3c098945d04e620847f684451266261c1bd85db2b0227a2098c30f0d1a456208bc30d0012000401480b300d2025c16f85ff29061cdc100811728ba247c245813106ea431a098c009012e17fc03482df061a520c39b8201022e0094a2e41178c7e0b9c8be408584e65172034c0b30bfe052c7e880972a8201a40658ca70262045c913802909b630ec41d800080d3517404280290fda3f4405987cb0bfe09e4156871d0dc601a461d84e325f2176c2f5840b08f6287a034d45d01661fb47e8808504f20ab438e86e300521f2c093816d0762296c4c8897f118e270434a840b176a0c1439185eb00d10ab62998ef90d2241f47368489095d09e601487ed1fa202cc2ff94830042117ca3f8c3704cf3be400040858fda3f442ff80db276e09a4042948308be099ca3f4085923e138c0428e15060d09ce38e845f29061b8c3f68fd10bfe0b7c011830d04e600a418481271c8e24b44998941130e15cca2b8ea684e71fb47e882df066217fc20342159d9e4be20dbc8a10b4502ce059802e817702ec06088f6816708541f587cb0012209c04b80b3005206dc34e82730a66049c13c88bf132235745da81f70e46456ca0a84a905bd09ce10a87cb0012209c0db869d016600a404b83eb1bfe09cc0938279117e237c1f082932ed509ce0db82150f960024413869d042637fc059802907d617fc1b682ad00864e34139835906164be42de96392cfe25ca1acc009012e0b7c1e984a9264906de059802900120fac04b82150f96209c18680010a66520c4b188bf18ea23241fd85ff102102ce1f582150f960024413809701b60d6c1ac94830d2214cc09381b71bfe02cc01141b7824e08543e588270d22025c1f5830d06d618440db436b867e0eec20087bf28ba0f4c3b6801d23f90d66004809707d6100410a87cb104e036c1ad82df0bfe1cdc925899105ce517434b830907d6049c1ac920d0f760ddc186435b8bfe099a1acc3eb0802264c6ea83e1052646443878a8486472d4c1498b34861b2a9c1498aa2860b1fb47e885ff13b21f0c1c442ff8196260a16fcb5505262cda10ac2150f690a4e300821d8382025a10ac5ff042a07047e880970c02087438e82930da21b543718b3728ba1a34098802085271c7404b86011fa20fac2ff82930052008434a8aa3160e0b849d442938e3a025c3008fd10f9617fc06d82df061e26fc2ed82ff166a22a4396829285ff1a54184838c85bf3f4406d871d012e180425e8293059a0c24a6342938e3a025c3df86010d362c1c62d91910b820b6c542421d8382025c10a86011fa217fc348869d0d2e00841098b3304ce5c9210ac3eb0bfe085410e86910d3a1a5c1498809100a108c3ab836a85272d4c2ff8fd101b64b6c133d3b70dfa04c210ecb310f9617fc5ab821d16a607047e892cd01b61a6c5858aa718ba2d5416f8130843b242c34a868d154e2d4488883091585085648583eb0bfe00a41d581c11fa2025c01083fb0d221a54346947f154e2d441a38156841f39a41bb85088383002401741a9901220143ab841c81e703cc6cc8a9e80674e9c7fb81a903821f6c7bc941b006507060d483df274e1fa46a881c105263de40e4c3670b9907060d483df0fd235443658d3b18761b243668f0108de14e400596df065216020dacb0b12ce2d4a0d4d3a71a763de409794d082ff4f44630415ba69212c429e86c6825f3fdc36584dd02fe35442fa85ed0fbe06a40ad8001025d06a6134962b092e4d2426f87150b2905fe7fb84dd0d964e9c3f4857f28c20e8c05a815b0002289a0adc15b0fd215f42bf8c61090e140c06481c10d99056e0bf8d510bea056c0d48e6d019106a61b8813b1cda568424b82630016298c2cb417f8bda536cb31948509b631820bdc3df00f21fa20aec5f719ad056e2fa8d510bda099c4de411186b604420aac2152a0e1d3c364412d8a4222c2088c1d118bd) (ReplayFast.packedGroup 6 0x8c436343b98a96192a1dbc41126050eb63118ea687230f4c97e42ed877652c422142cf859e062429f800a82431fd415982ec823b09bc134811d001613549a3812085db1ad4176864509e2148c3ee84ce818f105c063438d8dd223921c4c6ed097509165e48244870718dc53e885c86d7193c18bc3170fa50d6e1ff85a286b3484c2ba43578c7a0cca15ac63d040d00be5a08b09005e16fc5a5411b874a238446f88b711920c6c1c3957f056a05bc04f813902350d561ab8ca2861b01b469343078e921e820cdc19b094d03a686b80e8860b11dc32642e78afe15f4068848d0ba103a627192f90b06298c23680e900150b7e10283fd066505964bc884712da2f041ff8165086d006e00d801f04550b2e16d8a06858b0d2c20082c50c463412162c999108e28aa15fc76321510ab603988b084f30dc44ae42738f960c540248cfb067a32f413c85ff00fa16546db84a708da143c248869b04e60fb213cc0490162025c65e82791326264445b8c75238a176c2bf80b525d909e605892d9012d07062f08ce68163070413c80b084fb24e44c884b281632be404b805b00521efc54e80b10eea01245778315055a2bdc1aa83c104f90ab634b915c84fb0d0443e427995da02c457a869d1bfe170453f42738916025c48f80dc816302c4477414b867a0d045f28a9c81632bf43e5804915de2bd43f687bf0f0a209c57685a715e21ed434d805b005202c42be85db0296325a058c7cb0f0a01245778f310161099e7ef800c847b1004221421da06e26ea04ec09d0669076e8e5805683531b2499487a281b71004ac44049838215940d4804920be084c34680db03b600a2065c0cb0425076e2a092571a0200020d4c1a9005d06be1988e1106f506a60d480970aca084c06d8029035e076c13e821d042a0cc45da4215842608545ec421d8aca06bc06d8029012e01f47c64215847a084a0edc1a90aca084c06d802903b6025c8478049243a261445b8d0f126e16cc54041dba0fe01220d7c1af0aca036c01481a90092025c3e587290bbe264463a8ea706f61b8c10a826703b50856109827d015e010c10a8fb2835f177402441a98092025c3e585650e52177c10e905f01b606a44ee8c75199609cc06d89dd0426025c3e5872915da2c1c7648347067e2a7c0d78aba84e716cc024411b823621ec2d1421d8bbe264463a802f03531f2c2b287290faa084c06d908704fa3e02099ca7715e901262b2804903520dd410e802f0266084a10ec02f043a06a42b2954101b600a400482130ad233e2065c0db01962cfa10ec1a9009236b40d4804906ea08747508b5c843b159410e86e7125a31443f6802f01b63434014421d835201241ba85651372015a10ac0db04260da45ec81a70d2a245461d8beb042906ce6bf805683531594641411386865bc420591f10097436444140498382025c0d9804b15862bd448589cb08020cfc7a684430d723234335864916a62d44025804916ae2b0c57a890b1396044c0d480971e0a2a9c200855a8367012c5618af50aca01f401780db005216c4bad41a9902a30f2089c04b00922d5cb9085651fa6025c5618af51512272c41e802880972bd458585650f96044c0d482bf255e1a345ab8aa7005e002406d8097104e00a468b8a171512012c0e188448227159402b81c10aca0b2c5a88af50f96025c13e81af16ae2a9c3718e4f005e2d5406d8bd9005201f4978404995ea1dd448587cb15860eec0898b5122222ecc55389851b9622dc0248827259a314cb36411395862bd43ba89cb0aca1f2c0d481130012036c04b882700524c1c0d988df1ce62a9c1bb8bfd001901263ba8b0b121615945a886e7222239ec553804916a506a62b28056824f0ed4344409995f62bf457c876b15390236391867e804f06a409380271e0a2aca013c1c1011a026401382170382073e6d08028804f085c09381a9011a009c0e08b87159e0dbc13e87bb169a073cae78bd9272d073e04681c104fa085c5958b170fae2f64ae541bd8e6a07f461c41a983522a52093c1c1011a049a0d4cb17011a16ec595419b915e185a0b3c69507d90236046904082b718dc2db8ddc811b0704046815b1bfe1a7458b8f05004e249c0e08b7129222d6c5b386371a262dfc5c382cd02ce066c66884990b2a583c4ff96990da23b1c6cc8ae912b225f46e58de283372dc431b8b7f12722fe46e8892f132a25646f18bb51b322ba43688633123d056e559802716ce07045c3815b16e208040cd8fed10422dfc6668939169a15244668ace8337056c0bc8b0115662dc410081c1170e009c5b38acf1aba36e458b415b82f207040cd800115d2056c3488b1728f61c845a6419b82f22b3c559834102b61a445bf802716ce58a40e08b8701ee278c58082d91eae0b84ac88703123e0edc1dc81a9112e22fc46f895713223b4421c81f703fa059425b8b3d0c0e21840cd41a9804e2d9c0e0892f196a0c7405a858108ea420c36880190119056e55981c1126e1eec16c833d06de2b3c0ad8b3d004e2d9c0d48b7103822e1c0de8ec90c4253f20decb01004e2d9c65a89f70c422ba20adc7bb06de2b3c013833d038224dc16c8ab316ce056c5b881a992922f820adc7bb06de070401387b5126e056c5bf800115d22d34a6d8587061e06a421384a3123d06a68ad8f4124b608420adc1c108cd026606d808c80af))) (q (q (ReplayFast.packedGroup 6 0x1ebc00c802b84420be200cc01100d210c4008800f0032264c4c888b71baa31d4040806b061200ac6ad833f1882176c133402b802200ac1e940e38b4e022e1618b0a810300442188019132637440098023295210c400c89910022003c63a8bb113260c246ea802b8802004c0118ac7158658fc18992571531006601180130022003c03e87688027008c00880130102006430a80970056540c04080110032185404b802301c65d8c01580f515f20d1cb9e843f0026009c04583d328da003c1588ec881eb020400880190c2a025c01180e32ec600ac0458013087e009c1e9946d001e1cdc1008afb2baa0ac41a388bf13220ce44e4967881c700ac04580110026006421f802707a6185404b802328da003c07180f504fa2bea07ac0e3003210fc013808b0022004c1e980230c2a025c040946d001e10041e4919912421fd41bf89ab0bb6264c4c884f10afa099c6e58c75128611d479183bd0d6a194c0a481ad10ad038e00c843f004e00ac045801100260f4c0118615012e51b4007973d194a1fd2015c08b00322084015408b803210fc03580268057006400980231fda066a00cc01100d20884008801307a63f4c00c8081004651b400780970aaa5eca00cc0130046006440e808a8033020400980230702009c0248019164e2c8c5508b2106121ddc55e40198046004c07192cd012e00449358717004e0cc4040800f005e00ac0578937061205dc462801905aa176c9c683410b022484753827b016a104c4c2898723fa372c72983c304761ab2015c02b00460c2448f85570b3211b46db40e38026008c40b808a8103004c00880750102008c0098fd30022021c01383d328da3be42e297af0c2a2b2477e8097045a24841bf802f0bb6131c69440819fa6021c013802301023be42e2861504e50206009801100eb0b34017401380263f4a035c0491a59004e008891f002a122c8658c9f0b0202d404082db24ae413434b804501ea01ac01d91b51902353440787b30cca025c00980750852038a009c0230022003c0578c69002a004c84b80e301be0fd431589931baa0cd411c814a81eb01840ce884e80d7495c16d85db0046004401385fb0012025c012837500d5020648f848b0b02327c1848e1c80d7008c008800f084a31c2032c5ef005d008e011830900ca1b440358fd30d1a33f424596190cc234e4040821080d7019400883d300d301dc013406580ca0c2401181311fa501960178fd300460c24032806b005601a404b843f004e1a440088153123e350c25180f500fa15f42ed810b06c24cb44c28a9d15f62ae46e5844480d73f4c0159125061e1a44011882100d61e944cf852f0a9d01ae7e9802b0d22008c17a82fb25a6002c9c68535049901a640c806880cb004403b822100460194013807d00221c5c1848331001e025c0d787f30bb6264c4ca8dcb1ca6040c017830900463f4c015817702fa160c4f4913100d505f66fe8019091232aa0bbcbf5126d019600883310612008c0178009007605dc23b882700ca1ee4497837912ae03cc05741778612008c7e9830f03e6004401d871700561c84223913119720fcc2cc962d09564e340be857c80cb00bc004801100760c2401380970662008c7e9800f104e040c3dc87b512ae0de42408c75015e15f42ed8064820711dc07983af159619f45b140238d2a32b434a80230f6902ae55f8af120522a12011c0850d2a3f4c008802f001200ac01188270c22294c3e6891e810b004403bc03b005d01a6348875111a220541cb913905d64fa448887a50a7608cc34340119fa60c3c00881050155004604282cf01560e7c0818fa91776144c368801107361c8c01385db00d217ec7098076820715f4055839506120c3c008839b059e121c245810317763d04031829d0afe38741eb8227126e3dfc0bb82bf00250f5e1848e1d07361ed48d686a10eba1d7c005802b005d0afe8dc89be844f209c110c009005d040e1cd86bf0203461401740ab87360b3c48f80ab0d820e8415192a30afa121c75840ab923e0216113802e80230e6c0428011123e327c02f848b08de11b430996990b321654a6d822101de14fc30f4011923e0c3c042801100c63bc405584d926b200ba055c0ab09b25bda008c085002215f448f846f2c550046167808500220f5c1348061123e2f3c2fd401184d20e8448f962b179e11c4008408587360b3c0ce86c10d7e4e04184891f074211ec0318bbb1e8242d414e80270202176c081897d0b0212ac05a9131010a1b5c04b82d50b921efc2cb84250882523a081c46d0b2a172436b41018afa15fc23691310b3216540818101057e522c3dc447b80ba3ea4822439b873600bc137826900564e34005839f23290e6e0178bb7123d0b3e1cd82ce820b041401742cf859e00ba212c42501610b3e23d80c72f7a13849c685d9059e467223dc02b0012483c4bd938d2a6e247a13ec2b104f911de5ab8af516a22b0c5aa90e7154d119e0c98405086d112600e801f06410cae061831e83c717fc01781e3065600ea0f1c5ff03c61fa471b85d2888700a457342f9812e2e12152c2f90549109e3f493d12731108e37b86c90d8e14b4a12441d814a01c2084cc990212000c038440784be00c2003c00710c50ffe1f586030b450fb630287ad0fe50fae4b7896d18ea314420787f287cf498401843e18cde19cc32084a48463) (ReplayFast.packedGroup 6 0x14246ea88e11bce009c4c98e65012e1f1c7c68bb501b23f443918c1708123eca025c019002200a411080008083025400c808b01ee0de43d7802b002200a47328019154e2bd40568b5705c2022c1af87c70262010409981f70096392c4c989991baa211c19a80fd0871012e5ab87231cb6012a099c019011602b4008802901ee115a098cb5326f635da020c08b01ee00640208510822712dc61d40ad803202b40348019012a022c07b8379087e03d62998026815b10fc013807d01ea264c1108011015a00a207ac08b002203dc3fc8b30815b04cc04b40958116025405689b900322a9c0458b0b007a088404b8af506be0044014806920e2392c4c98899030902b6008802915ea088404b83fb0f8e022c00c8aa706be272c5a880ad16a607fc0348b5720e20b847258993132a26646e88e53108e334c6de878108720504318851b032215b2056cb51002200a457a8221012e0fec0458019154e0d7c0568ac3074a07448d382e11afe2d5a056cb51002200a457a8221012e0fec00c8aa7011603dc6bf8b5708ae37340fb8b550096111c25b844e80972a9c5a8801100520fec0984019811603dc57a8011005200642c380ad01ea088404b87c707f603e458f8049004e10fc5ab804300ae1a541a4802f007635c43cc93d3001607dc0b091c71bae012a07cc08719f503d6110808b01ee0db4008801901ea009c04385e911662f04628843f16ae00a456180970f8e044a07ac0190022012458f80f50d3a3ab406e809681eb0044014836d158601b446f88bf067a02b45a8808b15ea2d5c3718d6501ea397a056c01901162bd400880290f5e0ae434d80270f8601241d58b1f0f76316419e8e65158601b445f88df1d92359417c80091d5a2d5c0568985116e0c6c07ac0f91b0d006600c814a815701b44c8401981ea10fc01380ab16620044014836d0032083a0a5cbc501eb02ac598808b01ee00440148e650a1237544c98221012e1f1ca7d40ab84422cc404580f7002200a404b80ab004e01f409987f9132502ae03b8d711662025c34a808b01ee2bd40088029052214246ea89931c960044391808d043a3ec2045ca8901563c1407a808b151202ac21f8af5002200a411080970f8e0fec83894fb1326374492b81b481eb02ac0458a891e0a021c02b40ab844202ac072c011185902ae055808b087e0c0457a8aa715120044014836f01ca088404b83fb01ea26e45a881319b9a2d54081cbd9005d03d6055954081cb015c055ca8902f22a9c045843f06022bd400880290f5e2b0c0558b53005639cc3969004815700447328aa7011610fc1808011005202ac5a8868d263a0002055caf515860d4c008821f0051022e5448af5004e012458f80e5011602ac46f8b5310162a9c00880291bce2d5c3488ead000103965448377044233ea055c0270cd2004404588bf1cd1022e5448049163e0044014806d10162b0a042c7af010a40ac17c408595562be41a3801100525c240348b6d05c22d4c0428e731fd22b1c54682cb0d423402042c01100521f1c5d74069887e009c0248011005201a45778b1f1542084c5918ff32e0e322a040c603099501a6110806880d70044014927f203e1324b5c4069802200a4034806b037d01a60088029012e01a4035c179000101a621f801100521f1c2058ec918ea129c2ed906b191210fc0138011191600a2011c7b90f6a46b41b680230d3622bc6db40238afe15f441784a680332b0c009c06d117d0046009801900d6208404080111fda5c2c58340118102008c8d08081003201ac4108085004e01a40118011001e3fb40458a8f150218fc13b8009183e025a045c5ab01030064035882100d2004c011801116622d4c5aa8aa70c7e3fb45858327151101ae0098085004e01f400c80690046004400783310102025cbaf89931ba2022c362806b2b2d022e04280270022003c00980230032020403e80691b8501ae042802700320204008800f0026008c04b807d2ebe264463a808b1e7a265472980ab0bb61784017806b0b5651d41ba802480d702140138011001e004c01180190102025c03e975f132231d4045903f00d6264c6ea88b700d251b438b88c5120e05dc1a085610abe1e5462080e509fe0cdc0fc85e481570214013801100260064040809700fa169c7938b10803301a404580190026008c0088af115f62be40588af5153a009c1a0843f15fa5db43b58bf907ea26543809315012d01a6008806901160064009802300221f2c05883731bea3be475092cd04d622a2045c30900265362040c0130046004440b841b237500667e980190862004c01180110f5e022c04097250055020604580130206171421f802700fa0044218800f0102025c18480aa8117004408180f502621714045849f0442025c2008ba510ee2d52045c13102061714009808a8263004c081843f004e01f400880190c8e0f4c07a80231d7610c40078221012e4b6c684932d1326176c21e410b836e0972081c0190c8e004403a80110032191c081807724d5040e01180110662004c00781030e3a08846e1410381ea006432c8085004e117c11740f5804640ec0118b5300260c8c00c801116d603d45b686d30662003cbaf89951ca6366458740f58022008c5b58019087e009c36c8013166a0c8c5a98221012e100475e85ab005e0eec5468549158d0206009910a8033)) (q (ReplayFast.packedGroup 6 0x25c0438011005241c456180770fe50096007802f019a009c0048097010e00440148075004a5d7ca6c80778ae22642012c02f0426003c0358589004a295c1ba8db680d700bc0048097001e084c008806a80eb00bc0048097001e03340138213002217fc03e802100d724dc14d893e8047003c0118b050092012e00c80268077006400740238442008c583800f012e012c74a906f00763fe4034c02f00af003c1b48cf701aa3bfc012403b80462c1c007809700960da43dd8695007602a2025c00f1576012c40e882100ae1eec008802900b6423c49e4057802200a455d800f00962074013806d132222fc0118b07067a236a025c01100522aec00787b906e6016a011c023161500ee0078011005245a428c800080470a4c0078087002200a402591692b7e3fb404b80271042102c3fb899100da2aec28c8179052e3fe200cc0cd005d003e00c8023208e1ebc0158085002200a41d283f7004601d4043800f1196264c1c394fb1c96094c84787230662023410e86ce801f021400c833f002200a41d283f70046021c01d800f0c06015c5428f51184a01fa02bc023001e02cc01387ed1fa2006430286030076004401483f71baa021419f83a5116e0c6c04e901f01ee304c03889e1163641e44398fdd2379003e011803b010a0cfc00780111baa00a480f80df074a22dc18d80b500d6021c7c6880113320ddc4238d65031a043201dc08500760cfc0088029074a22dc1fb8dd5063602742248019004601dc69089911332211c48980571f661594429855f0c7653d202bc085067e00440148019074a34844cc88471aca063445b8dd5203e037c18d80b5254e01aa01dc03b0032008c8558b3280770044014803b1f1a015c4c9403b80461fb40598fd100d2009c01d80ca80af021419f800f002237548e381f7116e015c01483a507ee01ac01180871f1a20044cc808b108e491a02bc019010a0cfc0088029074a0fdc0358023010e0a4c6908993132226646ed88b700da211c0fb8027086a0b4c04580571f65022e34d83770492070c18c4087802200a43d787c7005502160078023157e535400c4057805e00ee03a801105fe00ea011c023010a19a402b40858046281c035802300323c142a0407f8236392a011c075004601fc57c80950442003c0118ab90022073a03fc023001e2ae400880290cd208840588027010e0002011c07500fe19a4110806b010e209c011407f802200a41fb807f0132021492b808a813301fc61e868d005e01d40048685104d01fe03a800f01322b1c03f80958d2a088414d407f801e2b1455d8075159600440148e8b00fe2a640558027012a27cc1d1878f005d025603a8019002200a43d788e111c623746ea8e5318a2488c46d80948157004401483f7001e1f0c84381568133004401483a5067e026405580d9010a2aa406e831b016a036a06ec01900ea004401487af117222cc45b8e5318a22f044c288db187e0be4013880f2b7a0cc455686d301e5036e00780111de21604736849081b30cfc008802907ee1ebc04380270f8601b4764802a815701d400c8011015600a204cc075003200440148217010a0264055c0af0602111c0cb89d481330cfc0088029074a0fdc03a80190f5e36c447088df11ba22dc6ea806d18a227dc01388db0c5a025617c91410661022e0078ac7002200a4a6188df00da009c043808480ef1f1c1fd903280eb08840088029001e000404b843f004e012400880290f86003c03a8abd15de01b44c88a7701b602ca03ac0771e0a025c008843f004e037403a4077802200a421f80270f86003c00c8221012e01ac2e28e5500ea2ebc13991e480eb003c00c8011005201f418980ab198101ae11080e5001f025406c800f00ee01ac03a4077af5e003a035c00f00860c2c14a4069803202cc7e7803b004d003e110808b00ee009c007806900d5003e03b802701b2003c0458019002200a41988221012e209c07880f50f720cf44ee8c3901322ebc10091d714f103d603b8221011601ac01340f18442025c06c808b002202145b6966128f901de03b80d98116036402b406b80fa004401487c300d503a62f6802e81b3025404580d9087e03a404380f10d42111c19287ba81d3006404a970d0585036611080d91f0a03a206cc0d90022022c3dc87b506da01a435082ff005d036601380950116088441380d901ea03e403440f5804e0884413809501d2036467d40e9804e01f4045801100521f0c04a806b812e00444ee81bf00d5036604b801100521f0c045833d06da01a44ee807d00d73384035409581162f7c017408b812a0044045868d047e01da045c09500ee4abc04580d90205038e2ca81870b3103660458095010e146406c81131c0219ec25a40d980ee0252045c7af0056022c04a92af1546036454285192a8103665788019087e2ce4008802922460d1c1fd81bd05c20b249d288e111be237444c8dd51192314480f92071932168c43d88a100622c1c8a38cfe812b022c00c8027009202545838b1b0a325c2a04ac0950d1a1a5407a80110052009c3e18221012e209c68181bf005e03647c085db01c62f6438640e38d1a004421640d9802200a44c2897f1baa02b662888da812b03d4110915e81173d2c28c80190097161c071404189c62ffc07440198442012c0568b57002200a457a8019154e022c07b80411662) (q (ReplayFast.packedGroup 6 0xc0404b8565011a1f14025809900d60b6c03a829900ce18fc6b68993120e3f34006429980d61fb43e5808714d61a2c801895b05325b920efc08d0dbe1b8415c80970576012c2b280990da20c0403582db00ea037411f898512fe22dc6288313015e1a646b6806714d6400c05d865f0386077c09a848b063e026c4e284fe8627025c04c84ec860303dc05842f584ee0bd217fc05312961bd217dc4c703210bd6135806285d72b6464c85a281b7025c03a87c501321fd464c82eb0e7e064c23280db1fb50bae3e28ad90ffe1fd216ec81f079e0b7494887eb0ea6309a174c81f05c71f943f1826b18c10b7640f868085770aec05582c38b6601fa15dc64701e60aec03b8d3b0c8e03cc03b81310da203a416182cf859615fa008c0e900220b2e16682cb0af90b360c89653005d0b2e8448eb72e360a02161c0e90fd20e8c0468ce927320b0c0a0857f05f202d407282c918e6033a164c07502ae0c6a161c0e90afa06562439618832706540c988e481b7036c03a42bf96722cdc36a8b3c8577023404586d300950ae604686d501150ac631f922d28610a9631f8739189107a60f482a485432b0c8868074853b0d2c1a380ae85371dec27c8780852b0a8417442478956091a149c05d116900668a880188127024c1c7429180ba2e72017c5d7005d0a062e9802e8247048c017427d8bd600ba13bc5f3005d09ce2e5802e823f047c0174125824a00ba095c12b005d09c626b802e84d717c401742678c1e00ba132c4e1005d086e305802e839b138c01741a789b600ba048c6d50f961c94004854d0ef2255c4a18221034607344aa8c510fe6181474181a71f7a0244140821b228909363e580091765092e3e580091e7909263e580090fa909063e5800912e108fe3e580091ab5006e00d884a846f100441f4233868a47320dec411037908be3df8460844f35d423c421f94363f02093c3b3024d08766108074842b243c04242138f861d9205dc6991c65007600e80ba803f007c42b420fa5461ef20ffc50321d907e61b288fa83e716e422141dbac5e012a0e7c54500ed06fe9bc808c836f559417c41b5ac86110a0d9cf6b009506be7df80ae834f16fc04c419d88da51320cdcaed032f16fc57a41918b9e00ba0c3c5d5005d06165f5802e82fb17640174179811602ac759807e82ef1e843ce82f5010d05b67c6816d1321003e00790dc82cf003c1e54157801e28ea0a9c00f09a5052e00782e28283003c4b24133801e0b72098c00f21e9047600782368237003c1384113801e452a086c00f07dd040e007838481fb003c13240f9801e0d4207ac00f148d03ce007839881e3003c3c440e5801e359a06ec00f1b39036e007953c81b3003ca7340cd801e5432065c00f299d02ce00794608163003c7bc40af801e2ac2055c00f16b1026600789de812f003c57f4095801e20a2046c00f16ed022e0078b7c8113003c4114087801e2092042c00f170501fe0078b1480fb003c59d4077801e2ca203ac00f159901ae0078a9280d3003c3524067801e2dba02bc00f0d3d012e0078b648093003c353404184960dc4021403b801e2742014cad9057615b2013c00f29a1008e00793b3178e2bfa010c00f17062ddc5b28d9d2e550066364811d0d8d0026017800f001255ac3df800f2bae2e0a008d081005d003e017802100320044013851900ae01240148009012e008c5ab8a891662003c5aa803b12a22a9a01dc027255e0082007c0090032025c0078021004600440248b57019a00a401d85db271a30eca9b84e30e461b0c03340238046008400c80270a32015cb86403b8032008400880270a320c2c0208c3a804f00bc01d8057166a008400c8b53002200a40048549012e2a34013977100962aaa013c03b0092002400780cd004e0064011809700ae2cd45b6802116a600445af86e304d6388c391830b00d64e340348dfd07265a34655406b804254dc61d40698032008463180112452429a02bc03b0092003c010801906d2008c00880290f764c8c8378097004e01a45a98b6d0a9a00bc2a480570b122d7c371830b088e01ec76387231cc101a601080190a3202a201dc019009201ac10b866900ea1a840108069004601dc85e803a80ef008c2d7803a80eb003cb2e8020807700ec0118669044201d454485a7150a01f4017407580d6085c334804900320084007893705b61a82035c669001e008400c836900d6088403b8cb720de1eec03a807f01a63d7c778804504820f6c0e4407f8092008453c97710f2901f602480190042152402b879480ef01ac0108019004600bc2a485a7151101ae110806b0cd20124007802100320da401d80750f7601dc03486a080ef003c0108669007601240d392cd0b82008a03ac04900422a8cbb888a880d716bc011404b869a312a024c00f1d2a008200cc00f00420da40d9800f0032550464180af004e012c0248b210dc6196c010800f002200a48b480971d8e0cc410a8b1c8097320c0ed8020804b3a446cc4021801e012c11087cb004200440148001001e3a6c0b34021801e00bc00480211df20392010c02f0022009403b806b004201d436185c7011101d601780110012025c03a800f019a009c043802900fe0b5203bc02f001e0334013802300fa01dc82e8009001e03340138097010e0044014807f8ae2264495f4077805e002400780cd004e) (ReplayFast.packedGroup 6 0x24cc4978c51130e255c0bb80ab0487022c03a8099086215342d9878300ee04bc004808509ea558c1258850804b48146cc802512b2255c4aa81cb03a6372c4a18c510c9a1ad42b989011b69083e00593a11c2905de02a8009074d015602a86d10e6a0e9c4ca8e531b3202aa0b7c1d30529057e1218340819b072c48040558f8a1f1c0468443177601540d08277017d03164978c7506d502fe092830f02be03140e6802e814f426c05f864702a6055c19e8075068601ac11081b7019a0bf438487190e161bdc0048085034207bc0b3813500d60264368821702ee031c221806d0762296c21589cd13223af44c2816f04aa096c12c8e85193222dc2b685a30d6221a4443890703ae1cec053832a82ef068417e86d108a211641d183cd0f0e3c8c75e844312fe17fc0a089cd18a205dc1298e850016474400740cd844206dc03a834300d602fc368815302ae0cf4045834700120214055808905fe067c0d0800b216a0bc40b380cd12fe314479b8db5069217fc6b1820f0a0e0642066c08500121f4c06683a3018e114a17fc34704420224042800900ea02fc3688157067a0d444c88c7500da1f4c22183a305fd0d461a38221011202ac0428009011606dc03a80bf02a6055c19e8f3706a20bc40058349041e11541af840b08860f349ce90b50a0e059c6da85ff06a50d7e90387f7011a17fc85a811f823e0a021a4c6d107ea031c90387f51932110c04687350ab2168c1d88a5b0856273485a887f114226148a38135116e0d221a8c00908b6116495182a307ea031c3fb83f1069f17fc0a782808693425418f43478dfe08841a383f5036e059c3e2812901161b4405587f5132a394c6cc807e868f08840db86ff02ce055c03a834300d632040d0812907c6022c368833d08aa11443ed82d31e22078e3e2907b0fe6078c2214177833e154c07782a3186a062a05fc221213601fc84d8075068605dc0458347036e1b440ab833d017e42d437f8009010a02241a485ff04ca05f40a881908693153409a851708620d2439a834f1d4e25fc4c48c5112523cdc3388634869f176c1328101005e55bc42f43499c261fcc13285db132201b40808442817f0d1c0bb909b0116153403a8343013206dc3688153042e055c218833d02ce04a43e280bf010a0244033868f06923c9c2f18351069d0d260a9909b00ea0d0c035834902810d4e1fa820f03210d3e3e28db51e4e26444ca85e118ea394c81f834e86a310443fa89931baa0d4c01340bf8f8a022c2a6806b0da232040d08351017e1fd21a9c4ad1ff620e40fb8f630b390d4664083e30e261b441fa840b03de115422182d30fb61dfc0f191b686931a3c256842e84f30f8c13c41778da21c2438c870b0dee08840bb83479dba02aa0bbc1b702ce054c34c815705fa0a14004833d00ea02141a1806b034207bc0bb821b1a56019c007924b0c7e24844c8837f0bb601b42638187024a110a0f7c3f5081611449ce844282ef050403e87f71d7a26441d183b118ea167c2218ea700ee04942ed81ee81af002c34c912502fe05dc53580d68683284c18f42898c0a180c3f787f10f020a2495882ad05290cfe0d38190867309943634331833e4492193c0950fcd0c967378323820a0a02189c4ab08e50c062d0807c85ff031c22a403d807a0d3411442bb9e121caa159c2a704b9095e1a1806a844b11c480841e58302061a002c02b000a00ea020c2fd008213a20cec185050105fe3478755041a0bcc34387a1033a197a051c0af0fda03941008097053a30e2002c2bb0096023436880a302fe021415c86e10dbe001422181e500ce003c1128699203202ba112c1e90fda0214055865f091a089461d8000844b019c3e28099020e02ec03a813500da12ec4c8924b1d061a8a0f2c443010a02ac34581e903ca30ec17e807500da26441128d2100f908963458d2b20921e843918bb483cb400c22187ed044a0794000422588861fb434581e926c25084000400582fe021415c82bb00961b4414c817f010a0ae415d804b01560234033800f000a01f40a083092dda264463a89931ba2026403a824b1af225a47848854800b019c04286df0dc2089400280ae844b1b4434c81fb83d2247a002c5870c7e02143e2844b17f224142b28099044a000c00281fa844b1f145fc89950fe61814741924b1272250c31f8381044a042c23586bc844b18fc1c087c5013224e45fc8c75128626543f9924b1d0618140858d6f1206014c184824b00e9042e159810a83f718fc3e28563000e221447f81fb1e6651bc49c86050c06250c12b85a283d3122c32f417f81d2028c15d804b0da205fc3f441df8d1e3cea051c2bb011a077c180822500ce003c04b8d6d1332211c4cb8991128623244c98dd500d6021404b804b0f8a1fb405580990da203940f4844312c602bc14b807502ae41e4943823912260e9416f92f707f2028c1018435070e1abc07487e3012a1dd417f82e500fe13e4455849d0ada180c29541e98fda039431f8085012e012c3e280ab01321b4418491b500ea055c04a891325ee2f843ba82ff015e13ac279939904a61fa40f48d50844b0c0403581df010a0aec02587ed0da208948da809505331a2c308865e844b03a411287ed0da21f8c3f480951a7a45344d3857e844b034c11241df857602ac04680990da20ae437086df03be176c2f184ff10da))))) (q (q (q (ReplayFast.packedGroup 6 0x3cdc31b8985120e22dc6e585e3078604d404085870b46156405f9249063e30ac05c8562817f22843549147017e110c20588ac81af558c5d18d8e802f0bf400b87a080bf023c04287231bda1d340f7819f01de110c06382670315005e047808505fa01d429680d700be154400b844303de1c8c7da401785fa031c7da8ded0f1a005a06bc52d12b61e3436340c585fa1a4c83e912f20120c1a053c01900aa054c0ab80a7018a03d406b91250eaa03bc20c81850315035e19e815702a601540128019014e031407a86930d6e057406b8e5d1cf10576256867e81af0b7434982fd01ae031c24a800b08a24e1410684e881eb1a4c0cf91251b0503160ab815300aa009400c80a7213600140db844301ea1a0419880c481eb102c34982fd00ea207c04281ef076210ac75e8723022a17fc3d084e70cfe061c2859008818b055c0a98055004a0064053869305fa1a043d3895b19224494296850b03120792053c1b7213601d400780a7088607bc84d801902ae057404240a7a13600640ab815305fa0cf40538cb10109029e0db909b001e019c00c800502ce01d40128153018a012c34c80ab018a012c1c0863f0f8a161c04c80f5132626444838c7512863f2c12581c11d4e28fc35a85370a42029c81e88a70566061207ac7c50fea0f6419785ff014e355c75340a78bb6177c0538076818b18fc3e280c51272264407a94c483df01b499941cf8bbe02aa0d5c917120e12142bc4183a2a6032200cd09b003202aa09bc16f034e4d4c01781910306083a00cc221036e006484d807f0116009402a81570a9a04dc03b81ab01661fa463081cf011a04bc0d386c7005e0b040c841cf88861aa439380051d8d06ae00c909b026e03a403b4137a1360b0a064c2692c56031c139916e8033088400c404d874e1fcc3cf87f4803306dc84d80850012022c03a802500aa055c0a9833d015605dc03e804d026e17fc3028603003206ac2d18411074e264c4c889951baa37440368e530886032449080050342019c1028f2106750326045807f0a9a176c2ef80c900ed06ae0ab8025213601d404281b70156054c02a800902ee01f419e804d026e0064045807f0a9a02640d585e30bc212ec1e086eb131906ae0ab8025213601d404281b70156054c02a8431001205dc03e833d009a04dc00c808b00fe153404c8217228a1ba437584bb0786092c5f1898712fe394c62882888343496c0ce875d018e002c0cf80ef031704ac0c5419d8d8e063e0e6891e803318142ff808b0e4604a43f881430d8e1b240e68253003222b40c6c91f0885006604c85db0bc6178414084bb022a0064375842b088504de045807f0156153404280090132040c09b85db0bbe178403b818d09760f0481f86eb12fe3af4628840b1b6a1fcc221808d0e461cb4033925b003206720c6c08b00fe02ac2a68085001204fc4c8899500da394c22180c90e4604a4396814300ce058492d8339001503263bc91370f02001402582d3219615f42bf848d01a20324031939d2a75050e39a839c827f0e9c79b839d0fe504de08186351986249449187350e6631d4628903f1d4e3cdc1c641038496178c262404d80fa02240558085001203dc10b8431031a068402683c30496063c0a18137027e26144c3897f116e37547298c51118e0c7c52584430356040c3fb872302520fd422a86c7034e4e720d5c08b18a20e9c03f854d0c0601cc45882951b2e31441d386030aea222c43a86e303ae000c0d580eb05120cea0d0c0ab010a022c04c80f70862068431386050c0619c439a841112421ba437588c083430224055807f01160634042800901ee10c43178f27011a068403381cf0faa040c4bf87350e66314479b8670839f0e8c1d8845508b6110c06384ad1e5a08d421741a180121cb408187f30746265422d8e5305a63aca0bbc5a700fd05be3ae833882bb009417440f5865e1fd205fc6c7249e069c03140a783d20c92012c025068a2b0c1428025844202ac03f80250b66073a012c15702a60154012815d036e021403a833d014e0bf436880f50df63d040d080d103de05bc75e83a30762110c03280be82df17fc0329551032103d60ab815300aa00940ae81b7015603d404280a700ea026400481db0da2059c7b8892d1266372c6288987045e0eb43f94037885e00dc2cb415d85fa335c40f827881eb01540128475014e03d40ae8f4101a2057e032858482bb11d4053807f01ea009c25c822100aa00940ae8085014e044c0b3807503b61b440a98157067a06dc3e280c51272264452f80670d2610bc6958a53095600dc0058597027617fc06487f30416319a0aec15d0af90156474825700e9009605381db0da2055c84d8075011601fc11081b702be059c38b812902261f1402a80ab0a9a00920afc15702a6088401381b7014e426c03f81db0da205bc23a80f5097e04bc04280ab02be31d473a415f825e0214004807501161b4410b843112ae26446cc878302ee3cdc39982430ada261445588b7052a09ec1e081d302bd05be0138221036e029c84d807f011601d40ed86d102a6085c0ab843104aa1ea4055854d0b6601dc097808505e205dc79b825912ae366412187830e6626142b68dcb115605bc32a4259925e0962178c9931322372c12ccc75062e195212ac027044206dc053909b00fe022c0ed86d102a6085c0ab864d125a) (ReplayFast.packedGroup 6 0x146028801b028a03240654051803601d40a280af0096074417c808b0f96005c065800101c601dc0288067040210cc66685771271014600d814500a2032a071c01b009602bc03a808b00b604bc07180670e5a056a0a2c145003600ea0a2c14502e1006e110801a830707240dd81f08037006c304417181d2060c0ca401b82e2006c44d8ef282ff226c02d83df0dfe062c0f583091876246c678959917425b54780853f1d0205f20b8c1711de5032637f805b032e0bd413580c882e303a400d815d03be02c20aec0e900b6051488d8c61091a069c0b840c9819209941484051832e09dc02841599876016c1ef943703d6051481392b6828b1bfc02d815d006502ce0e1831c8037024c77980b300360042059c0b303723bca059c01b016203dc00b87b112de25b46288bc1028a02cc00885b502b102ce059801b1af6006c00b87b1016203dc4b7896d18a22f040a280b3042e05fc3e381f282ff1ec44b7896d1782314446491db074e47d42d1857510f6224c0cf81f2828b23c456e8b9523ea102c5da8587021102ce058805b025e2e5200dc01b01270aa45ab401baa3e060c05880f701260c2402d8fd912de24bc635801b0b6a05fa00dc0171fb225bc65a96c712da31444a1805b079e0e042b281a501d21fa40a786d1159235a43d491db0035024e1848183002e0e043d8896f125e250c4ba8e5312da3144049805b016616d428640b381d2053c2df8b1081272d544788c931cfa2b0c7158c1d1b5606b404940519776016c059816f04d60324031401b8f6225b462883a7178225d46438e5312de24bc02d84310f961f640e881110ada478c0a288cf078e0a1c318805104561e0c84184c10035029e0c280a68373016c1ef80e9295a52120d2c7b112da31444b78943154e2ab43e285731802476c2df81e0833f1f1c8338059203e102c1f3415982b22c9a053c0a7050204ac005417b95be2b5c5d48ad480f3016c03c817b2b8630ec0cdc1cd048e11ca0c1c19700b609dc1358bbb00c609a40c1419780b60f3ca42818f0201038eb0c84ab01c5033e02d83cf019d06366868adc82ff05fc5904159994605620c5c37d00b505fe5928abd0a1a514a0accb25121a481a0a7cdb50ae617fc17d41058976148408285a3111a0ccc0fe81d6824710340bf81b8818b0b0c03b405b80b6031401d40f184de0612068d16700fd031602d8ef281871a4c0d440b9887227ac21b409f8e4603d204ac1230501024e6da92070e4e14740ba818c80b708840c5805b00ea025c0688443074a067c0498d47012a1bfc17c80e9013e446c69e819b0916009c05c80af00ce025c1fd80a38f8e03c405188bf0e46232449d40b98dfe1a6405d96f31cde048c91382810a5a223c0c2409381a2004202dc22100b62bb40cb805b834a030c0cf80930e1202e40c58b930c8e03a43f483a31a7a016c3d8896f12ea25e40628cb511922fe44238b1915d655e45b98d6107f2085c34c857d03865bcc50d815903b62dec031811505620a9413d838b0aea06b490c40c5831602e40d280e9033e024c38487e9172a34f44b68c51029e17fc1338185043e37b436482630189053e1408191029e166a02dc18b034a067c049870901d21fa469e80c316ba2b742be805b06aa122cb108a77069e17420d2c19f01261c2407484268187062c15040b9833e024c04fc709229a29ac07487e9053e0312049c18b1726067c3238565034602546a391b5143602e41fd8225074a39440d28093132626444cc88b71192211c6b0831b2442170cabf8387122606b40eb809f111a21c406141a599460692112c18b221d02e650d8ae315ca1c9c65980e90171067e110819e836f0bcc4cf419f81a203a40cac57f033e15f2068c02701d202c42bf857d01a206dc0ca9398841f069c0178019803204ac6f641e5824a076c2be41df859e15f4173848d0cae4e6a05cc5ff017105660ac814f03b6160a0c6c10b1839062e0c6818b231617d41ea81a7059a15ea0c6c18d031703a4110818b0fd21be404a844c83170884074818b0afd076e01790890501062e07480d503160b2a0dbc32719ae1fa2049c0930345062e0c58ce8834b2b746498e4a833f37f4166419b834a160a0c6c3d50021062e3f38cd7012906260cd8096830f0a74a25809682cf1edc5d88b8682bb39140ef848d1aa252d20a6c09d018504161fe835a818b018c6a8857f02b21fa2049c0e9018a024c63083cf17321fdc2ff81910a0615f2067c0e90209024e04987f7173203a40678105a90a04040e68758819f033c0df409381d21fa42ff81910502141c082822502ba3204092814d1732160c3158eb72ce6195c049848882bb03a40abce2903210416074948522365552062c0e90fda025405c85ff0fee09845cc40b98fc61f9c15181910502303c61a40a784ca0642047c6bb0d6a1cf42674081a44e0b34196405f83d61ff202ac6652b320b32012c02f2c92064200cc12501ea3edc0824017804e088484d815702a601540128019014e0314033808f010a00240db807f00ea0264055805f002e1a640ed86370102035c05c80bf02ba3cdc2d184bb09ea1bbc0e98d9e82bb009407a909b02ae0064047808500ea2644036818c81eb073436340ef99a23c2424c849b0b5a026c0e68ba108e502fe2088743040a10ea05cc24b12fe314405c841107d102e6125897f18a2)) (q (ReplayFast.packedGroup 6 0x13d457084bb08ca253c3c9946d0c72204c00c83ed01e2180c1198c7881e30024659830f0e46026c0e686cf01e205f201fc5bf007d013e008800908621dd401a80cf0aca2b3c5b88b5b170e18dc3d8896f12ea25b44978cb512862fe46288bc114fa01e45ca8587025a4e4409f838123ea15642b38073207a240c453825d02d21aa400c804f2386118c2b180a1014a43bc08c83a307ea0c3c1d0809b04de07340c2817c809f00243d8896d18a218dc4ba8bf914fa01e45e091f50ace252c2ac88d310de25bc4978cb527221bcc02783c7063606962e18fcc82d300440048b8716f2555c14184691add04fe008800916e21ec44b7892f196a4e444ba8bf912da314403c863714fa2f044648b5b15d2477c2ac807310fe229cb208059203e492c1018406825b00240088b7101a31ec44b786370f2503260048f0c817300243d8896d18a225d45fc807912de460431b892f18ea00dc4bc8847019205a4202926f025a02e2064c0090c6e29f403c80e300e60efc45883631c1500de00486ef0fa60a2c32740358442068c01b910f019e05740688217006a04fc0048b51139e1ec44b7897512da31d40368e5318a240fc1258adf23b62c342a6815b019238345d88d970bc221420adc009263d04fe00480cf221e00dc0ae80d1042e1594a1186e304821ec44b7897512da24bc63a8e5318a22f0411d903f0fa60f0c0ad9563027d056e004903f0dc6508c10b88a3226e1e0c39a8733052a1f6415640358aca547c00880090eea49ac10b942304821ec401a85e112de25d44b685e3125e31d47298c51047640fc09fc521097622c414a87830c4a04fa01ac01100121dd49358217284609043d8896f12ea25b44978c751ca631445e0823b207e54c401a84f7226e1e0c39a8733052a47d415640d181a2547a064c6d10dd21f840b080c881a30024887803702ba1ec44b78c75207e24bc06785650dc609040ad8d7501a21f4a056cbc1015900de01b860882e307dc0b7c0a5066d00de01b8092819305bc6ca4037802205c40648087006d067e3ce852d0d8d00de3498b95016210bc01b84ad030a1d540db419595ea100440d417398a200242008d050fea32640b9858b00e105c600880090192443c0b88b6716c62bdc0ca8c9b1761065e20082ec832b00445b38087031505c600880c9221e05c45bf8aaf15fa1ec40e8896f196a4d0a0b8c0110192033c887808702ba05c40c5c6d107a61d2436486c70a5a3ad40d440c9aa3e0324887815d03162d5c5ca81950f6200244ed866912de25b463a806d18a22f0427a956304963a9c57284bb0bb63cdc11983ff10622dd41fa80a70ebe09bc8e8419580122d5c4ed86d107a61bbc37687b112de25b4028806d18a22f042328ae51e6e08cc0ce856d0e46180c659418b8d262e54058803714a606120bfc0090816016464c835706b1057600895d682af073436740c9a21e05740008adf002200245b38b6302ae2d443d88e0d12da176c6288bc1172a03245b0815f024300440048b670f6225bc63a87d3078225b462889431c1a178c2f089cf00b60fac20781210fc1057e00487d882bb00440048431221e19a4067856502ba2dfc4ed9265155e2d5c3d881d112de25d44b6892f18ea321c628844509ea056c125899d16ea119429084ff129a22c447683ed188615b430187f30e460674368908309863b8a0aec001019e443c0ae815f02e300242b287b11c1a25bc4978c751aea13d43e9815b01a30f0c0d7867509fe07442df88ed1dc5032606480a70df63d0420b826f01a1057e36883d3019206d20aec0110002033c8878ab32c522ba43d8896f125e057410a9083036211d408880c9016a057c7a0415d80221ec44b78cb515d2278c21886d101922de436d828e82b70024ab191f3154d00b60168aec82b3051c0a4832082af1b4406483d2828b052432784fb051619d2099c0090e3d04c61e081d31e8904be00485a30286147c89b40e99d660f82071c0090705033e779803a81931d240ce40c180120f0c2f380c12f8501e60048743296d014600483c321e6382a00cc1251e82006200dc1cd062500260048011803601440dc801b00a20c24008405781c21f02019c0490969006e00d813100a200cc0ae803300360be402880ab000a023402b808b0252038a019c01b00a200cc03c80cf019501e600d8075006602bc02582f900a202ac0468057011604a4188807e80a300ec00dc0510035016e301873d196500ce019805180a2016a019c033003601f403f801b0b4e02aa02bcd3b00b500ce02d803300a3207c171871119ae0bd469b40338036022c028813105f202ac019818b061201fc03384430a9a1cb4763800502fe0562019c01b02620be40198005011a04a402b801b009602ac045807f00f236640998957098e250c2b940798096022c72b807e80af006c0198005022604c4055808b00960be4094807725be01fa019c05100b6015c019941b0151015e00d8051015601dc03c801b0096019c31b808b02620be4396807f00ae4b7c368805b07be1fa41b282f505ee079c0ec407980360144098807880a3088400d80ab018a006c06482f900a204a404680050156022c071c07f1b3203a44aa8c5103c50346092916e8193006c045804b05f20144094808d0156032406880768193006c02882f9011a03a402580ab011601fc0ab85ff1cad) (q (ReplayFast.packedGroup 6 0x95e004829484ab002462a4031801200c2129c00906b9091e00491cc8487002453e424180123a0a11ac00915b108ce0048a908457004468940ed802203b2113c009171508960049110843f0024177421d80220b62086c0110219086e00484a0842b0024705420f80125b82103c0111ac5081600484cc83fb00244c641f3801230e20f8c01117dd03ce00880f283cf00248a241e3802222f20f0c0091f01077e004883683b3002493741d7801244ca0eac0111c5d0716008948681b3004406c41bb801232ca0dcc0112c8106de00894d2836300248ed41ad8012466a0d4c009055d069600491f48333002481f4169801213d20b3c009176105860048c9882b30024483414f8012239a0a5c0091e6d04fe0048cca82730024682412d80121fca090c0090fe902260088088810f004404340858022021208cc011160104460088ace820300445bf40ff80222dc2078c01116b503be0088b8681d700442fe40e980121f42068c0090d69033600486b2817b00243e940b780222aca052c01115d101ce008800905f202ac03a8085013219a431b8073000a0234007907703de02944c2898712fe372c6e8894718a238c43278c071f7a01e406687f2814b41dc31b95631d56092c2ed85210976229c04d85ff0c0618140c885a3098e0dfc60382b729e6251204dc00907b251bc4c891772e7101ce17c80ab0aca1aa4037802f805e0064063821b01d501be00880090c6e01d40428099088601b41d88939132229f403c91df0aea01cc2d1886d114e01bc04d87d301f23afc4c2897f228e241c463966b02723f3204dc00907621bbc04d824b0bc625fcbe1871b118e04e4136406f80220024042807508860ec404c806f01361f4c07c8ebf130a02dc0e98dcb044d026e377838880df00241d885e3017a5f0a027c221009e2b1401a8b5f00de2d8c5b491e916a200440048c5516ce1ec44b68c510fe605d44b78c75207e25d45fc8e53139e3a0c2d4824b07721f8427f92b1056e23cc074406f844200440278b6700de547457b8b51002200245b38b69058a382a037c06f172900be0b4801922de09a448f8063039a0194017406f809e2d440088009009e2da45b3803516be1ec44b68c511d062b144b7806d15be2f042c384310eea273c0528019061e01bc1db91f50c82190c2d18619013604b407840a5802200245b38b6917da2d841e98cb30c0a0482037c011009e2d9c3d8896f18ea00d45af8ac5019e159403783c11e460a348f1406f801200445b387b112de1e4c4b68c511d060edc5e091f50ab240f42b688810b4622244358c75049625dc494897517f2321c65a87e1106a178475384f900de075c0d2831c80df071410082290c6a0cdc07f8198809f08840088009006a013c0d192cd05aa1ec44b7896d18ea250c6288bc100de2dc45b681a700da13d4125824123b632542ed814f16d602940538b94814b002415387d918f101be0048011006a013c3d8896f125e33b44b68c5112ea2fe416a92cd034618dc53e806f0f0a2b6405294351a3502960048c7509ea092c42e406f8022002402781a3006a1ec44b68c5112ea2fe403c863714fa394c4b782d5259a10c4037943516fe32cc5d686050ada159c45588f5191e1e4c895858c80df002400881a30f6225b4628897517f225bc4978ced178231d496684f504960442027c0351f860024008804f006a1ec44b7892f18ea33b40378b8715a22c0c036823f02ce2bac2ed8019031e00ba037c01100121ec44b68c5112ea2fe44b78c75125e18dc0378acf15862ae401b8ad91516038a037c01100de2d6c5808b9500121ec44b68c5115b2170c00485870f6225b4628897517f218dc53e8bc112de023c20087f5083a0462047c0090f2501be3ba806f00121ec44b78cb518ea092c1e18af51c1602e40e8815880df00243d8896f18ea18dc497803712da2f04628897517f20442027c035019e013c04780d1027e2d74a5287b112de24bc676896d178201bc79c8205029501be00880090c6e1ec44b78793125e31d401b824b034e014c481852112a6236445384ff11da1194036897517f2250c2b2806f0f6e2dec7cc864f08c6120c0e582a5075101be00486370f6225bc3c9858715d625b45e0897517f210c403784150666046410180a50bca117448f406f8d5223cc31b877502c201bc6f68747061e19b47848469094a16b4077809b1e8207340328100834f002437685e11c1904fe3d8896f125e00d4676813e82d309f437d820e827f00243d8897517f225b4628896f0c6e24bc63a803717820144088c7d901c50346004804f011e18dc3d8896f125e31d401b896d178231444ba8bf9019e15945688ac3230229f46f080d129b2161c8fa85a30ab2044444488eb207a085c0ea865108c6313a096c1cd0bfe05f2088ca99043a080419b8469014a158a068c00901a2023a075c26502f9023e027803516e6349c09680cf0aca00d45638b9516a600242c387750f6225b46288bc10466002463a84f513a6558c125853700da12ec4a78465207a1ec44b68c5111f2227c4a1892f0f56097407583ed0db238c4979808f060a20da075c00918ea13d44e99563049614dc25d903d112213fc4368111040e1ec44b68bc110e60cdc05285c301d504460d28110825b00d45638b9516a600244e987750f6225bc4b68c7500da31445e095630496) (ReplayFast.packedGroup 6 0x2865ca806f003202840008421036902867798019172a002e0378a6b01760194345800a812b294c0c28094801734ac5298185023e002a029c29900a61c6204dc40d134a423204acd2b018e002c095817d05020a4c28280ea80f31d2437b819d02464232029c06503c900be34587490185006600c803b1de600660378019010a026403a82f900ce014c057802f012e080411e402f803201bc03a8053000202ac17c802f00b705dc03e402f8886019c055807501320214017808d000a003c31f805b132626446e88c75128653147e580790f36034202dc0ab010a161c03a80990aca0252014c08500da0fec4c8813f0051014e03380ab05f20264042805b0702014c03e814101b60234002800f2dda18fc4c88c751f9601e444f809a80a7016c1c080670156026404285650b0e036c0468005001e18fc04a8993132237540ac8c751286092c0e08fcb00f203440668053113e11ac8bb816f10c5025631f82410296492c07c84110ab201e44c28987116e05644a3903d01a2042c13f83c1063101e612581c100f1016e221808500b6003c0f7405b8d321bdc3e78e6f03d2123405080bb0bfe019404a401980de1dd402d811d003203bc5ae8ad116062ad41dd8843042a178c2f080ef160625bc63a816712da2f044ba8bf9196a2dcc55a83bb13ce191c58c8841010605940e38047054a041200cc05b023a006456180f113962bd455388431952065200cc05b00020474064806f0f62021c4b68c51003225b462881bf0b7e5cea00cc4230e46006409640c980de191c3ba8ab7014a421c56989b315c22b7454d8843042a25bc4ba896d0bc6178465a80c917f23144119889d14e6011a08ec11d172904960328062823b182402d8001036a00bc08e8b5316aa2a9c3d8897517f2328208ec1b5005e1ec44ba8bf9037e16fc0d78ca1161d016e887805b02b9030e37b823080b701bc0618d5f00b5040e092806503b5016e02d806e80e3019403840db8d321bdc0fd40c3861a590a03ccfcb08c901ce032857e80e309f4031405b8d32327c0b5404180b60102037c2210043013c02580730042025c04280dd00ea022c04282f90dc609344c2897f18a2089c055898b108e119c4c38e531b96089422f809900fe3664399857511260ad411e402180e6021c027808501ba025c17c80ab00ea012c04c8021028201f4038806700f2264463a806d023a02f4221808d0da201ba03cc07d05f202ac072813e80e318dc09c8993132226646e88c75108e53ac09784670b46100c3a1922d26b900860398087009e021406e82f9015601d40108071132201e2038c04b010a31d4036811d088601c40464079809e02ac03980870042161c04b82f900ea012c0428029088601c4002808d0226059c83b898b108e01fc06b80e501b501c604b8085013201bc368821f015e1a4c8ad81f7047901be3a4925b0d8e067c29680c2805308d4042809900da392c1fd8a77117e237c294914910b202740384021809e021406e809705f201d402580cf0aca019c037838100520014046800f0042059c75f9077180a21244c2897f03963744628807912020f62014c08501ba025c17c80750132159401489931322266445b8dd518ea211c0b49563049614dc43780e505923d440a640298eea025c17c8085048208d4014821f02ce3afc4c2898b03a6374442380790ada22ac17280e5241100a604b82f9010a026401480198bfe00640c7817c80531bb437786d1046a0904b77812d0052064c2d1872308ca04bc081898b0a86211c5cd412f82d2558c12584ba80e701cc013406f80ea0214221806f0e6e07ba039c04f010a012c039808b0dc6036417c80ab00ea026409880af03a23afc1e083c3025e023408981291c8e368c497895702961ab2097c08505f2022c37180af03a23afc1e183c1015605c4221809902fe26144c3897f1b96394c628908304d6052c09784bb08fa01fa0bfc20d04de063c70a4131809602ac06c81710886021404586e305f20264098808d022604a483b817f029636d430180f900fe153406b81fd078611920bfd0770dc6264c4c889951b46372c7298f711b32077a098c217010a1b8c21882f9015601fc0bf820d130a261c4bf8dd50262394c62881a51b32365c1358733055a095a106cea70bb6029a0bfc20d0ebe105c13791ce82e30214045967d00da28bc4c288bf1322372c17c808508be1b8c8ef90d902fd03e63ff856d08220482050c16d010901ce2c3804f05f202ac02580cf00e6019c1368005011a044c050804f00ea012c0428099019e03e44c2897f1b96375422292f31ee202bc0e181cb029e118c34985870aca001c0b8804081f3013c0258075010a41dc04c95631d56092c02985db120603e4979892d1b9631444a0822f029e04b4603860308d6133a07cc1c303a202bc3498041041a082c0c2828103220c8c09592328143013c17c80750096021404c80cf0aca110c07c83b114b63afc4c281cb1b9605647b880a108c6001a136c0cf005e013c067804b00e6019c17c8075010a110c03688bf00021a4c8ad805b83ee0162004c00900b506ae00481aa809b002402640bf801202fa135c009074d09a600482ea8023004415f426580223252014c0090051008600880208213002408441bd801206f2131c01105ad0476008811c84c300241bd425d8012383212cc00907c9)))) (q (q (ReplayFast.packedGroup 6 0xae0d186a90f6225bc4978ced12da2f0462888c918ea00ac5af8b51083e09048ef8059203e102c2d182031b0221ec450803080571aa43d8896d178231444b78c750aca431401583b5005e2d4c15e81a723be180c1238c78805f1ec44b78c75218a25b45e08c5112ea2fe40d280e280571ec44b78c75218a25b45e08c5112ea2fe44648215017a13f4371802b14de006429082bd12a6180c1238745176900ae33a813d149500a600080d32592019413e81f8803b09945698ae113662bac56e8adf0c6e1ec44b7897512da24bc63a8bf918a200dc121814b10ba04d42f1821504c20e8c7a0800106ca0bf41858c3b02aa073491381c9280d005e13e8185067d00361328ae113662bac56f87750171002e18a8001802e00a401587ed001600a40458001012e01d404c8085003a19a4072806f001a206c32388b71baa065c46f88dd18ea31440b3823f0332089c0b081a50dd2051c472402d839e01da014d10f005200045c987b112da3144016803f000204643f681c5027100b6014803f003a00a40008b93009e1ec44b68bc118a204643f684011aba04840fb872327ee505448f81b680532e54017802d077600045c987b1042a25bc63a816704421b442ed801d001600d401494f0805f00bc01683bb00022e4c3d8896f12da25e46548c75196a31444238c410266089c0368194806b2e044f387c915d500be3f6802d077600045c9804f0c8e0074334800b13b64dfc40d800d047a22dc6ea922f043208e404e88dd01f605ca016c0011726002c3d8896f15fa31d44b68bc118a226dc1108b0304d6057c0368af4803b0884005800103460074042809900ea025c06e808b00ce1cb40728237001a2f8c05a856f0bb615fc03b40218b4e01f200ec1a300022e4c00e800100160874020401d834600045c9801d0002002c563822d04aa2b2a00ec00103462e4c3d8896f196a32a462081950b7e00b2009c22101b1000600b8221000202ac009807700020b0a009c0270002008400e8013019602ac017800b011601fc2a68085006a079c36882b924b60c3c48f8211096d00d62ed90cb2c3100be000800b05f200bc09440138002002c010801d00ea009c17c8085002607bc221868f005e07c4155891e80271a3c04287230d6e505448f81f70886004c02c401d800202ac02d85870016000401a80cb0116019c05782f90e5a008432380ab00ea02640428201037a07cc209806900ee03042d982010e5a01344c989911ba231d47998ddd03320814320801d00a501363968241009a15d402888f3130a37441f04069801601a48ae40538bbe1cb402986e90a96079a029c72d08ca12ec27f804d11da264c6e882bb035501360a5826b0482168a01ac00100ea0214005808b0156019c03f821705f21cb404c8431009a022c03f80ab0a9a02640428993132226546ea8c751ca600d4125819902f20ee4428404d8a9a1cb40a5826b048204b4090856d0c460a240f389570dd21bac63a824b08c900c612f8030806b3ce48ee400182ba08845ca8017221e0004058402f923e07341554029a4b6029a000c0530002068c3d88029006a25bc4b68c75196a31445e08c4100f24c140af806d15ba00bc58f80510286013409691790bfe1b4436a81a116a901e6005809280a7005c8878053016101b60cc824b0362168c8ec84ba80a71ec4014803512de01b434781b5278610ba028c199040a075c25d403f844203ba014c0b1005200fc1108111208602dc00580ff0f6225d45fc896d1782080419b80df034608ac0dd86730bfe3c7c0e2403f805203dc218822102a6002c0d1803f139641c45a98b57154e4dec0dd87b104aa039c0ba897512da10445fc8c510436082201fc153001600fc85c8ac7159616a40dd8fd904aa25d4029896c807f054c01f80510b5201e2028caab0f6206f4028896d010631440a581b118f21ba42f0825c80f3054c3d8872d04aa25d44b681bb00a7394c5fc8c510c06181439685bf0c52056c1448575040223cc1f0403f82a6002c5b68aaf0f6208046f2897512da020c2098411190e2fe4628821b0aea20d4426803f045100a61108028805f0c3c02985db04ba1b440174053925615fa017c223123e02d4059920a8053005c10b800b0862068c014822b01e203fc0808255005e1ec2014c1a3002e00a40298ac2805310c4014800b0112068c00b8371042e01e44e5907116a62d5c12a87b108220fd44b7897512da014463a8e5318a2066404a84eb0de20a6a04ac4bb10a201343c040798346005c029c2170862002c2df8b0f16261ec43968255005f25d44b681bb1ca6314431482888053002c0d18017005e00a40dc804181fe0954080402f802e002c5638acb156e102c12a40298016068c014907103de2b72014c0170b7e0c3456a401998ea29bc8ef80e28017005c11080a101560be403a8099010a0064334806f0c8e002c03b85df0052025c11f8985131622dc42381968053028400582f900de006434580290002110c18195408053021405580770bbe01bc3458079000a28fc4c28dd500520254aa0402980ea0214037868b088633540e180408017028405582f900ea0264042806f00321a2c00580970052110c07286b903864234331810317cd002e03780a105f2006400580010136014c221400b80de29ac03a808505fa02ec0178065001605040b681e50885) (ReplayFast.packedGroup 6 0x16c1c8400f80060be404b844307f602ac002813f00fa01c4391820e801b08840018037005201cc22182f90156002c006807d1a42264463a8ea70bb601a2006c083000a01d4039813b004e01140878095224a07dc33b400b80060014368801d01e5001611080730006001404b8443007e00dc00182f9000a025c22183fb0756002c03386f70172028c057400580e6000c00b82f900ce110c006808d000a003c0558003010a00dc31f80770bbe28fc490898712fe251c62880d10482096c351873b035900360018037010a110c00b8077001602d4057864705f2019c3ba86a90dee0804205803d176a07cc4c8833d18ea23240068d81015628fc02384eb005e01740548095006100f600587230099005e001800b003202ac0358073006e000c00580b5015e0d34033820108620be43ba844308160ccc0f988bf118637543a0874318ea232464389931b02477c41a803d00fd002e03980030016025c221803f00ce005c01d403f800600dc17c8005001e4c9200bc00305f202ac0258017000600dc042806b012e110c1fd802323ae4dcc88b88e111ba13f437785e31baa314425d82df04d1005e001803708860be404f809b0bb637f4086806d0e4617fc027400b80e6000c055800b00060312005c003088602ac02582f900ce002c0578201002e01ac013807d0282348408d89931baa37449988591199d009e0018037010601d42218061008a043c4c280df1baa4cc200bc003006e021402580bf0402102c1a6896103e622fc6ea8741125e31d44c991192ac629bc8ef88e48017009c0018037010a085c2b282f90886102c033804b0c6e161c00b808d000a003c92589210016264200bc029008601e40548095039a00fc6f6874f04ce005c0be809d2d7a060404940858006026201bc0030109002e63a80bd029224bc327803709f6002c29b903d011d00060c18000817333cc00040b7852e000205ac107000102ce25a8000815330ec00040a79c9a000201cc0390001007e3b380008017002c00f40a594460002050c3d10001027e9648000813b0f6c000409b972e000204ac30b0001024e433800081130354000408381a60002040c329000101ee0f5800080f30d94000407586ce0002001c0010612000a039c3090001010600080d3002b000401c805303f201940204003802a000a038c0010d261adc61d405f8002017c0008063065201ca037c00104160772001c00306960622036d2ef03110186000804500324b245cb936f02c6176c13e8dfd00c609846f689e4809f05f40c881511f6900fe0008c3b039a0bf47d881570d8e279416882c70df6081c3c8824e802b000cb718ef3005202c2001c00302b90046232868900d9000e0018ef28013000466290b48007013c00480030f6225b4008825d0bb600fc2be40118002314436880510022005461d401180021b4411081a3007e19940f6818d1a461804008806100e2160a030c00100f609d413882aa80bf09f4122405180a600fc000896b04ea04942c1404f9de6000c0048035800229ac345805100c6035403940098442017c00480611a4e0f4c4978c75017a302401a83ab15da2bdc23f8aee806b2b7c31c817a8013000c02f806108621ec44b78c75125e013c12983d30f6225bc63a80bd07660ed4497823b12da3144076945910b6078c31c8ba9028a13ec00491df006a1192036c7ff024101a600080d326de160c6fe802480c3326c000805f04c2176c96480b0809f0f4c11d8261017a05245718adf0c7213ec027405f80be1ec44b78c7500c2078403482630bb6000461d81cd004900ce019800080d31ec4030896d18a2000411081a31876027c1074041800230ec0e6804107ba0092030cb9500021ec44b78c75000601a436880e90bb6018400092c9015101a6000800300be00cc000800300be01a461d8221033607fc0fa4069800200a40544061a9be006c61d405f800601545ca405b80021d2400e8f410dfa035403285831f560e4c2368a370d05007600087490039016600e800080ab00043a48c3b27ee1adc0e68693022e3062029c06104fa04da028d7a90001000e1108002809f002c56f80370789013600086f70039010600081cd010100fe53d8000806b049c3ff8f168007000c7794031839a4d4a017c00107b6018c07581ed00020154196400380060064058402b80020d940f58cdd01aa42d402f401985b60002006c5e7076a0922001cb951de6161c00680030f6225bc4978ced12da2f044ba8bf918ea00ac00c8b7316ba480c55a8e2d0c6e069c53791191bba2f8425d8527105900663d8896f125e33b44b68bc118a225d45fc801916be1494554401998ea431400c8b53057a069c53791df048e180c472401998ea431400c8525154d00ae00087b112de24bc676896d18a225d45fc826515c22bac54d8add15be4ae4100911902960904a1e885d0e4604d47a0801d81ea30ea006c0a501de03c40dc87b112de25b46288bc10242477c2e181088007085c001800d00020eac21889dd0f62084c4b7896d12f207642ed892f18ea31444238ced25fa10d421b92f709fa12ec0d480fc80070074001800115f22bdc5819409136e4b242ed802f076a0852001c029042e161c3d8896f12da00ac4978ced18ea0f4ca3682610366002c63a80bd07660ed449785650c9a193c27d8259003e11940a7800310c9)) (q (ReplayFast.packedGroup 4 0x942006c007006e002c00186d10dc6007c025400b8442001c01b8003001a002c04b806705f21cb49928073088500360088221000a000c01b800f001a1b4415c807b0cca566436396d50a7e003cacc8191000e000c03382f90e5a002c2ed80730219003e00780118442001c00280030016025c05782e1030e019c17c80e50e5a24244aa8178801f003405b80b0801b00140018012801708840018007006e019c03f800b011a0244055400b800e000c0028067001a02bc10080d905f21cb401d8003003201ac1a6807300150036001800501b201fc01580770b6602aa005c0032cd2110a003c0050006022a002c0030076001401a822100e6000c00780af0156110c17c800d00d60d340038c4b00f9001e0018037010a161c006806b015e0d34221840b00961594002800b00aa0234089807f01ae00444c28dcb1baa05647b8833506ae118c0708006802300dc1a6840b218a29bc00889931b9637540ac92f31ee20cd4231805680230214205816102960042007c037000602ac22182f9001a01ac002800f012e008c5fb937300fa0154079400f800a1a4c03c82fd00de010c052805f04a100361108073006e000c007800d030e0be404b844307f60eac043800503164bf475e897f015a0502007c073000600dc0068097000a110c007899118ea) (q (ReplayFast.packedGroup 3 0x24842b2807f20ae228c763400b800206fa004c001006e001400182b8800301cc00180ab00fe0024010800b0002003405480b30036073432b80a700ba075401240098016000402890b500ca0022000c22100e6000c000807700fe0c04002800b001a00ca000c007000a00dc001800d009201fc22182f900961b8c007814100024bc404b4001806e001c001804b0dc6003403e8443081602ac0a08e231d7a1c8c1d1805900021704035400f801602cc006c22100e6000c17c80cf006e000c221800d001e025c978940b0bfe04540be81cd0151003e0058079008200e400a804300a602240548063010203d417b80a10cf2) (ReplayFast.packedGroup 1 0x88403980370012000c000800505f204a4221840b124200b40028001006e000c0058085000e002417c8129081641ec4c88c751e560ed453389951ca6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h64 h100 h105 h112 h113 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3247,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u27 Z907 27),Z3953,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1541 27),Z2388⟩,⟨⟨(R u71 Z311 71),Z3469,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),(R Z4020 u100 100),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1710,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z554,Z3668,Z554,Z554⟩,⟨Z1212,Z4100,Z1212,Z1212⟩,(R u70 Z1935 70),Z2785⟩,⟨⟨(R u71 Z726 71),Z3874,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1428,Z4164,Z1428,Z1428⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3308,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z962,Z3969,Z962,Z962⟩,Z1575,(R Z2433 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3519,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z4037,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,(R Z2696 u100 100)⟩,⟨⟨Z612,Z3757,Z612,Z612⟩,⟨(R Z1295 u58 58),Z4116,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1971 7),Z2805⟩,⟨⟨Z777,Z3900,Z777,Z777⟩,(R Z1478 u125 125),(R u44 Z2225 44),Z2908⟩⟩,⟨⟨⟨Z188,Z3331,Z188,Z188⟩,⟨Z993,Z3987,Z993,Z993⟩,Z1617,(R u57 Z2502 57)⟩,⟨⟨Z440,Z3575,Z440,Z440⟩,⟨(R u71 Z1144 71),(R Z4054 u45 45),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,Z2730⟩,⟨⟨(R u6 Z647 6),Z3801,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1377 27),(R (R Z4132 u45 45) u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2005,Z2823⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z3918,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,Z1499,(R u44 Z2241 44),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3385,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z4003,Z1032,Z1032⟩,(R u1 Z1647 1),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u27 Z477 27),Z3616,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1181,Z4084,Z1181,Z1181⟩,Z1892,Z2762⟩,⟨⟨Z686,Z3833,Z686,Z686⟩,⟨Z1393,Z4148,Z1393,Z1393⟩,(R u57 Z2080 57),Z2846⟩,⟨⟨Z876,Z3934,Z876,Z876⟩,Z1522,Z2343,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3260 u123 123) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,Z3957,Z925,Z925⟩,(R u27 Z1546 27),(R Z2404 u45 45)⟩,⟨⟨Z315,Z3489,Z315,Z315⟩,⟨(R u6 Z1073 6),(R Z4024 u112 112),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1725,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,⟨(R u121 (R u89 Z1249 89) 121),(R (R Z4104 u45 45) u100 100),(R u121 (R u89 Z1249 89) 121),(R u121 (R u89 Z1249 89) 121)⟩,(R u70 Z1944 70),Z2790⟩,⟨⟨(R u71 Z732 71),Z3878,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1451 u25 25),(R u44 Z2175 44),Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3315 u112 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z976 u52 52),Z3973,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1583 u91 91),(R u44 Z2440 44)⟩,⟨⟨(R u65 Z396 65),Z3525,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4041,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1784,Z2700⟩,⟨⟨Z619,Z3762,Z619,Z619⟩,⟨(R u89 Z1303 89),Z4120,(R u89 Z1303 89),(R u89 Z1303 89)⟩,(R u7 Z1978 7),Z2809⟩,⟨⟨Z792,Z3904,Z792,Z792⟩,Z1484,(R u44 Z2229 44),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3341,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,(R Z3991 u100 100),Z999,Z999⟩,Z1623,Z2548⟩,⟨⟨Z451,Z3591,Z451,Z451⟩,⟨(R u71 Z1152 71),Z4058,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1853,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z653 6),Z3816,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1381 27),(R Z4136 u45 45),(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2023,Z2833⟩,⟨⟨Z849,(R Z3922 u45 45),Z849,Z849⟩,Z1506,Z2306,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3412,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z4007,Z1039,Z1039⟩,(R u1 Z1655 1),Z2594⟩,⟨⟨(R u27 Z493 27),Z3632,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1189,Z4088,Z1189,Z1189⟩,(R Z1902 u69 69),Z2767⟩,⟨⟨(R u7 Z695 7),Z3841,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1414,Z4152,Z1414,Z1414⟩,(R u44 Z2119 44),Z2853⟩,⟨⟨Z884,Z3938,Z884,Z884⟩,Z1528,(R Z2351 u45 45),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z945 u91 91),(R Z3961 u45 45),(R Z945 u91 91),(R Z945 u91 91)⟩,(R u27 Z1552 27),Z2422⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3500,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z4028,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1742 u100 100),Z2678⟩,⟨⟨(R Z578 u108 108),Z3701,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 (R u89 Z1261 89) 121),(R Z4108 u100 100),(R u121 (R u89 Z1261 89) 121),(R u121 (R u89 Z1261 89) 121)⟩,(R u70 Z1950 70),Z2794⟩,⟨⟨Z745,Z3882,Z745,Z745⟩,Z1457,Z2185,Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,Z3977,Z981,Z981⟩,Z1587,Z2450⟩,⟨⟨(R u89 (R u65 Z408 65) 89),Z3550,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,⟨(R u7 Z1122 7),Z4045,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1795 u100 100),Z2713⟩,⟨⟨(R Z628 u69 69),Z3778,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 (R Z1343 u25 25) 27),(R Z4124 u112 112),(R u27 (R Z1343 u25 25) 27),(R u27 (R Z1343 u25 25) 27)⟩,(R u71 Z1993 71),Z2813⟩,⟨⟨(R u1 Z804 1),Z3908,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R u44 Z2233 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3372,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z3995,Z1003,Z1003⟩,Z1634,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z460,Z3599,Z460,Z460⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,Z1879,Z2753⟩,⟨⟨(R u70 Z668 70),Z3823,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1385 27),(R Z4140 u112 112),(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2040,Z2837⟩,⟨⟨Z860,Z3926,Z860,Z860⟩,Z1512,(R Z2324 u105 105),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3418,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z4011,Z1048,Z1048⟩,(R u65 Z1679 65),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R Z521 u91 91),Z3644,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1194,Z4092,Z1194,Z1194⟩,(R u6 Z1914 6),Z2776⟩,⟨⟨(R u7 Z703 7),Z3860,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1418,Z4156,Z1418,Z1418⟩,Z2126,Z2857⟩,⟨⟨Z894,Z3943,Z894,Z894⟩,Z1532,Z2363,Z3231⟩⟩⟩,⟨⟨⟨⟨Z35,Z3299,Z35,Z35⟩,⟨Z952,Z3965,Z952,Z952⟩,Z1563,(R Z2429 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3510,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z4032,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2686⟩,⟨⟨Z592,Z3746,Z592,Z592⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4112 u100 100),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u7 Z1962 7),Z2801⟩,⟨⟨Z760,Z3886,Z760,Z760⟩,(R u89 Z1465 89),(R (R (R Z2220 u105 105) u108 108) u123 123),Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3324,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z987,Z3981,Z987,Z987⟩,(R Z1612 u64 64),(R u57 Z2493 57)⟩,⟨⟨Z427,Z3568,Z427,Z427⟩,⟨(R u7 Z1129 7),Z4050,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u44 Z1801 44),Z2724⟩,⟨⟨(R u6 Z638 6),Z3786,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4128,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z2000 71),Z2818⟩,⟨⟨(R u65 Z824 65),Z3914,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,(R u44 Z2237 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3378,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,(R Z3999 u112 112),Z1019,Z1019⟩,Z1638,Z2580⟩,⟨⟨Z469,Z3611,Z469,Z469⟩,⟨Z1172,Z4080,Z1172,Z1172⟩,Z1884,Z2758⟩,⟨⟨(R u70 Z676 70),Z3828,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,(R Z4144 u112 112),Z1389,Z1389⟩,(R u57 Z2067 57),Z2841⟩,⟨⟨Z870,Z3930,Z870,Z870⟩,Z1517,(R (R Z2328 u105 105) u125 125),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4015,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1699,Z2627⟩,⟨⟨Z528,Z3661,Z528,Z528⟩,⟨Z1202,Z4096,Z1202,Z1202⟩,(R u6 Z1921 6),Z2781⟩,⟨⟨(R u71 Z717 71),Z3864,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1422 u91 91),Z4160,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R Z2142 u58 58),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u27 Z900 27),Z3947,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1537,(R Z2377 u112 112),(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3257,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z913 27),Z3954,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1543,Z2390⟩,⟨⟨(R u71 Z312 71),Z3472,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4021,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1715,(R Z2643 u113 113)⟩,⟨⟨Z556,Z3670,Z556,Z556⟩,⟨Z1213,Z4101,Z1213,Z1213⟩,(R u70 Z1938 70),Z2786⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1430,Z4165,Z1430,Z1430⟩,(R (R Z2168 u105 105) u122 122),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3311 u112 112),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z973 u52 52),Z3970,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1576,(R u44 Z2436 44)⟩,⟨⟨(R u1 Z379 1),Z3521,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z4038,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,(R Z2697 u100 100)⟩,⟨⟨Z613,Z3758,Z613,Z613⟩,⟨(R u89 Z1297 89),Z4117,(R u89 Z1297 89),(R u89 Z1297 89)⟩,(R u7 Z1973 7),Z2806⟩,⟨⟨(R Z787 u112 112),Z3901,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1481,(R u44 Z2226 44),Z2909⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3333,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z995,Z3988,Z995,Z995⟩,Z1618,(R u57 Z2503 57)⟩,⟨⟨Z443,Z3577,Z443,Z443⟩,⟨(R u71 Z1146 71),(R Z4055 u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1814 44),Z2736⟩,⟨⟨(R u6 Z648 6),Z3803,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u27 Z1378 27),(R Z4133 u45 45),(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2011,Z2824⟩,⟨⟨Z845,Z3919,Z845,Z845⟩,Z1500,(R u44 Z2242 44),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3386,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z4004,Z1034,Z1034⟩,(R u1 Z1649 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u27 Z480 27),Z3617,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1184,Z4085,Z1184,Z1184⟩,Z1895,Z2764⟩,⟨⟨(R u7 Z688 7),Z3835,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1395,Z4149,Z1395,Z1395⟩,(R Z2086 u45 45),Z2847⟩,⟨⟨Z878,Z3935,Z878,Z878⟩,Z1523,Z2345,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3261 u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,Z3958,Z928,Z928⟩,(R u27 Z1547 27),Z2419⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3491,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2674⟩,⟨⟨(R Z575 u108 108),Z3696,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u121 (R u89 Z1251 89) 121),(R (R Z4105 u100 100) u112 112),(R u121 (R u89 Z1251 89) 121),(R u121 (R u89 Z1251 89) 121)⟩,(R u70 Z1946 70),Z2791⟩,⟨⟨Z735,Z3879,Z735,Z735⟩,(R Z1453 u25 25),(R u44 Z2177 44),Z2892⟩⟩,⟨⟨⟨Z88,(R Z3316 u112 112),Z88,Z88⟩,⟨(R Z977 u52 52),Z3974,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1584,(R u44 Z2442 44)⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4042,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,Z2704⟩,⟨⟨Z622,Z3763,Z622,Z622⟩,⟨Z1312,Z4121,Z1312,Z1312⟩,Z1979,Z2810⟩,⟨⟨(R u1 Z795 1),Z3905,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1485,(R u44 Z2230 44),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3351,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,(R Z3992 u100 100),Z1000,Z1000⟩,Z1626,Z2551⟩,⟨⟨Z454,Z3593,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1858,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3817,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1382 27),(R Z4137 u45 45),(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2025,Z2834⟩,⟨⟨Z854,(R Z3923 u112 112),Z854,Z854⟩,Z1509,Z2311,Z3158⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3413,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1041,Z4008,Z1041,Z1041⟩,(R u1 Z1658 1),Z2607⟩,⟨⟨Z496,Z3633,Z496,Z496⟩,⟨Z1190,Z4089,Z1190,Z1190⟩,Z1905,Z2768⟩,⟨⟨(R u7 Z697 7),Z3854,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1415,Z4153,Z1415,Z1415⟩,(R u44 Z2121 44),Z2854⟩,⟨⟨Z886,Z3940,Z886,Z886⟩,Z1529,Z2360,(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3294,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z948 u91 91),(R Z3962 u45 45),(R Z948 u91 91),(R Z948 u91 91)⟩,(R u27 Z1553 27),Z2424⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3501,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z4029,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1743 u100 100),Z2680⟩,⟨⟨(R Z579 u108 108),Z3703,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R (R u89 Z1263 89) u91 91),(R Z4109 u100 100),(R (R u89 Z1263 89) u91 91),(R (R u89 Z1263 89) u91 91)⟩,(R u70 Z1951 70),Z2796⟩,⟨⟨Z749,Z3883,Z749,Z749⟩,(R u89 Z1459 89),Z2214,Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3320,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z3978,Z982,Z982⟩,Z1589,(R u44 Z2453 44)⟩,⟨⟨(R u89 (R u65 Z411 65) 89),Z3563,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,⟨(R u7 Z1124 7),Z4046,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1796 u100 100),Z2721⟩,⟨⟨(R Z632 u69 69),Z3780,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4125,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u71 Z1994 71),Z2814⟩,⟨⟨(R u1 Z811 1),Z3911,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R u44 Z2234 44),Z3096⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3373,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z3996,Z1004,Z1004⟩,Z1635,(R Z2566 u58 58)⟩,⟨⟨Z463,Z3602,Z463,Z463⟩,⟨Z1163,Z4077,Z1163,Z1163⟩,Z1880,Z2754⟩,⟨⟨(R u70 Z670 70),Z3824,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1386,(R Z4141 u112 112),Z1386,Z1386⟩,(R (R Z2059 u100 100) u112 112),Z2838⟩,⟨⟨Z863,Z3927,Z863,Z863⟩,Z1513,(R (R Z2325 u105 105) u125 125),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3424,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4012,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z524 u91 91),Z3645,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1196,(R Z4093 u45 45),Z1196,Z1196⟩,(R u6 Z1915 6),Z2777⟩,⟨⟨(R u7 Z704 7),Z3861,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1419,Z4157,Z1419,Z1419⟩,(R u44 Z2128 44),Z2858⟩,⟨⟨Z895,Z3944,Z895,Z895⟩,Z1533,Z2365,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3301,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z953,Z3966,Z953,Z953⟩,Z1564,(R Z2430 u112 112)⟩,⟨⟨Z368,Z3512,Z368,Z368⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,Z2688⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3749,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4113,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u7 Z1965 7),Z2802⟩,⟨⟨Z761,Z3896,Z761,Z761⟩,(R u89 Z1466 89),(R (R Z2221 u108 108) u123 123),Z2904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3325,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z3982,Z989,Z989⟩,(R Z1613 u64 64),(R u57 Z2496 57)⟩,⟨⟨Z431,Z3570,Z431,Z431⟩,⟨(R u7 Z1130 7),(R Z4051 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1803,Z2725⟩,⟨⟨(R u6 Z641 6),Z3787,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z4129,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩,(R u71 Z2002 71),Z2819⟩,⟨⟨(R u89 (R u65 Z826 65) 89),(R Z3915 u100 100),(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1494,(R u44 Z2238 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3380,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,(R Z4000 u112 112),Z1022,Z1022⟩,Z1639,Z2583⟩,⟨⟨Z471,Z3613,Z471,Z471⟩,⟨Z1174,(R Z4081 u45 45),Z1174,Z1174⟩,Z1886,Z2759⟩,⟨⟨(R u70 Z677 70),Z3829,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1390,(R Z4145 u112 112),Z1390,Z1390⟩,(R u57 Z2072 57),Z2843⟩,⟨⟨Z872,Z3931,Z872,Z872⟩,Z1518,Z2329,Z3198⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4016,Z1057,Z1057⟩,Z1701,Z2630⟩,⟨⟨(R u44 Z531 44),Z3663,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1204,Z4097,Z1204,Z1204⟩,(R u6 Z1923 6),Z2782⟩,⟨⟨(R u71 Z720 71),Z3866,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1423 u91 91),Z4161,(R Z1423 u91 91),(R Z1423 u91 91)⟩,Z2161,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z902,Z3948,Z902,Z902⟩,Z1538,(R Z2379 u112 112),(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3258 u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z916 27),(R Z3955 u100 100),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1544,Z2392⟩,⟨⟨(R u71 Z313 71),Z3477,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4022,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1716,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z558,Z3672,Z558,Z558⟩,⟨Z1214,(R Z4102 u100 100),Z1214,Z1214⟩,(R u70 Z1940 70),Z2787⟩,⟨⟨(R u71 Z729 71),Z3876,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1449 u25 25),Z4166,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R (R Z2169 u108 108) u122 122),Z2886⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3313 u112 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z974 u52 52),Z3971,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1581 u91 91),Z2437⟩,⟨⟨(R u1 Z383 1),Z3522,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1105,(R Z4039 u45 45),Z1105,Z1105⟩,Z1768,(R Z2698 u100 100)⟩,⟨⟨Z616,Z3759,Z616,Z616⟩,⟨(R u89 Z1298 89),Z4118,(R u89 Z1298 89),(R u89 Z1298 89)⟩,(R u7 Z1976 7),Z2807⟩,⟨⟨(R Z789 u112 112),Z3902,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1482,(R u44 Z2227 44),Z2910⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3335,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z996,Z3989,Z996,Z996⟩,Z1620,(R u57 Z2505 57)⟩,⟨⟨Z448,Z3579,Z448,Z448⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1822 u52 52),Z2742⟩,⟨⟨(R u6 Z650 6),Z3805,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1379 27),(R Z4134 u45 45),(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2017,Z2829⟩,⟨⟨Z846,Z3920,Z846,Z846⟩,Z1502,(R u44 Z2243 44),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3388,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z4005,Z1035,Z1035⟩,(R u1 Z1650 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u27 Z484 27),Z3619,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1186,Z4086,Z1186,Z1186⟩,(R Z1900 u69 69),Z2765⟩,⟨⟨(R u7 Z691 7),Z3837,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1412,Z4150,Z1412,Z1412⟩,Z2117,Z2849⟩,⟨⟨Z880,Z3936,Z880,Z880⟩,Z1525,Z2346,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3263 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3959,Z931,Z931⟩,Z1549,Z2420⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3495,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4026,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2675⟩,⟨⟨(R Z576 u108 108),Z3697,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 (R u89 Z1252 89) 121),(R Z4106 u100 100),(R u121 (R u89 Z1252 89) 121),(R u121 (R u89 Z1252 89) 121)⟩,(R u70 Z1947 70),Z2792⟩,⟨⟨Z739,Z3880,Z739,Z739⟩,(R Z1454 u25 25),Z2181,Z2893⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3317,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,Z3975,Z978,Z978⟩,(R Z1585 u91 91),(R u44 Z2446 44)⟩,⟨⟨(R u89 (R u65 Z402 65) 89),Z3546,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,⟨(R u7 Z1118 7),Z4043,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1789,Z2707⟩,⟨⟨Z625,Z3775,Z625,Z625⟩,⟨(R Z1321 u122 122),Z4122,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2811⟩,⟨⟨(R u1 Z798 1),Z3906,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1486,(R u44 Z2231 44),(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3353,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z3993,Z1001,Z1001⟩,Z1629,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z457,Z3596,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1864,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3818,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1383 27),(R Z4138 u45 45),(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2028,Z2835⟩,⟨⟨Z856,(R Z3924 u112 112),Z856,Z856⟩,Z1510,Z2317,Z3167⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3415,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4009,Z1043,Z1043⟩,(R u65 Z1670 65),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z504,Z3635,Z504,Z504⟩,⟨Z1191,(R Z4090 u100 100),Z1191,Z1191⟩,(R u6 Z1909 6),Z2770⟩,⟨⟨(R u7 Z700 7),Z3858,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1416,Z4154,Z1416,Z1416⟩,Z2122,Z2855⟩,⟨⟨Z889,Z3941,Z889,Z889⟩,Z1530,Z2361,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3295,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z950 u91 91),(R Z3963 u112 112),(R Z950 u91 91),(R Z950 u91 91)⟩,Z1558,Z2425⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3508,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z4030,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1744,Z2682⟩,⟨⟨Z580,Z3706,Z580,Z580⟩,⟨Z1269,(R Z4110 u100 100),Z1269,Z1269⟩,Z1952,Z2797⟩,⟨⟨Z755,Z3884,Z755,Z755⟩,(R u89 Z1460 89),(R (R (R Z2217 u105 105) u108 108) u123 123),Z2898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3321,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z3979,Z984,Z984⟩,(R Z1609 u64 64),(R Z2459 u64 64)⟩,⟨⟨Z421,Z3564,Z421,Z421⟩,⟨(R u7 Z1126 7),Z4047,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1797 u100 100),Z2722⟩,⟨⟨Z633,Z3783,Z633,Z633⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z4126,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u71 Z1997 71),Z2815⟩,⟨⟨(R Z814 u25 25),Z3912,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1491,(R u44 Z2235 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3375,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,(R Z3997 u45 45),Z1013,Z1013⟩,Z1636,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z466,Z3603,Z466,Z466⟩,⟨Z1168,(R Z4078 u100 100),Z1168,Z1168⟩,Z1881,Z2755⟩,⟨⟨(R u70 Z673 70),Z3826,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1387,(R Z4142 u112 112),Z1387,Z1387⟩,(R (R Z2062 u100 100) u112 112),Z2839⟩,⟨⟨Z866,Z3928,Z866,Z866⟩,Z1514,(R Z2326 u125 125),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3425,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z4013,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,(R Z2620 u59 59)⟩,⟨⟨(R Z526 u91 91),Z3651,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1198,(R Z4094 u112 112),Z1198,Z1198⟩,(R u6 Z1918 6),Z2779⟩,⟨⟨(R u7 Z706 7),Z3862,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1420,Z4158,Z1420,Z1420⟩,(R u44 Z2130 44),Z2859⟩,⟨⟨Z896,Z3945,Z896,Z896⟩,Z1534,Z2372,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3303,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z954,Z3967,Z954,Z954⟩,Z1569,(R Z2431 u112 112)⟩,⟨⟨(R u1 Z370 1),Z3515,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1099 70),Z4035,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2691⟩,⟨⟨Z609,Z3754,Z609,Z609⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4114 u45 45),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u7 Z1967 7),Z2803⟩,⟨⟨Z768,Z3897,Z768,Z768⟩,Z1468,(R (R Z2222 u105 105) u123 123),Z2906⟩⟩,⟨⟨⟨Z161,Z3327,Z161,Z161⟩,⟨Z990,Z3983,Z990,Z990⟩,Z1614,(R u57 Z2497 57)⟩,⟨⟨Z433,Z3572,Z433,Z433⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u44 Z1804 44),Z2726⟩,⟨⟨(R u6 Z642 6),Z3789,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4130,Z1375,Z1375⟩,(R u71 Z2003 71),Z2820⟩,⟨⟨(R u65 Z830 65),(R Z3916 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,(R u44 Z2239 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1025 u5 5),Z4001,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,Z2586⟩,⟨⟨Z472,Z3614,Z472,Z472⟩,⟨Z1176,(R Z4082 u112 112),Z1176,Z1176⟩,Z1889,Z2760⟩,⟨⟨(R u70 Z679 70),Z3830,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1391,(R Z4146 u112 112),Z1391,Z1391⟩,(R u57 Z2074 57),Z2844⟩,⟨⟨Z873,Z3932,Z873,Z873⟩,Z1519,Z2340,Z3199⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3445,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z4018,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,Z2639⟩,⟨⟨(R u44 Z534 44),Z3665,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1207,Z4098,Z1207,Z1207⟩,(R u6 Z1925 6),Z2783⟩,⟨⟨(R u71 Z721 71),Z3868,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1424 u91 91),Z4162,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z2882 u52 52)⟩,⟨⟨(R u27 Z903 27),Z3951,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1539 27),(R Z2381 u112 112),Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3259 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,(R Z3956 u100 100),Z921,Z921⟩,(R u27 Z1545 27),Z2399⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3488,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),(R Z4023 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1724,(R Z2645 u123 123)⟩,⟨⟨Z564,Z3686,Z564,Z564⟩,⟨Z1215,(R Z4103 u100 100),Z1215,Z1215⟩,(R u70 Z1941 70),Z2788⟩,⟨⟨(R u71 Z730 71),Z3877,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1450 u25 25),Z4167,(R Z1450 u25 25),(R Z1450 u25 25)⟩,Z2170,Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3314 u112 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z975 u52 52),Z3972,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1582 u91 91),Z2439⟩,⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1110,(R Z4040 u112 112),Z1110,Z1110⟩,Z1783,(R Z2699 u100 100)⟩,⟨⟨Z618,Z3761,Z618,Z618⟩,⟨(R u89 Z1301 89),Z4119,(R u89 Z1301 89),(R u89 Z1301 89)⟩,(R u7 Z1977 7),Z2808⟩,⟨⟨(R Z790 u112 112),Z3903,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1483,(R u44 Z2228 44),Z2911⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3339,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3990,Z998,Z998⟩,Z1622,Z2541⟩,⟨⟨Z450,Z3589,Z450,Z450⟩,⟨(R u71 Z1150 71),Z4057,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3806,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1380 27),(R Z4135 u45 45),(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2019,Z2830⟩,⟨⟨Z847,(R Z3921 u45 45),Z847,Z847⟩,Z1505,Z2304,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3390,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z4006,Z1037,Z1037⟩,(R u1 Z1653 1),(R Z2593 u122 122)⟩,⟨⟨(R u27 Z490 27),Z3620,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1187,Z4087,Z1187,Z1187⟩,(R Z1901 u69 69),Z2766⟩,⟨⟨(R u7 Z694 7),Z3839,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1413,Z4151,Z1413,Z1413⟩,(R u44 Z2118 44),Z2850⟩,⟨⟨Z882,Z3937,Z882,Z882⟩,Z1526,Z2348,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3291,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3960,Z937,Z937⟩,Z1550,Z2421⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3498,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4027,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u100 100),Z2677⟩,⟨⟨(R Z577 u108 108),Z3699,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 (R u89 Z1260 89) 121),(R Z4107 u100 100),(R u121 (R u89 Z1260 89) 121),(R u121 (R u89 Z1260 89) 121)⟩,(R u70 Z1949 70),Z2793⟩,⟨⟨Z743,Z3881,Z743,Z743⟩,(R u89 Z1455 89),Z2183,Z2894⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,Z3976,Z979,Z979⟩,(R Z1586 u91 91),(R u44 Z2448 44)⟩,⟨⟨(R u65 Z405 65),Z3548,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1120 7),Z4044,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1794 u100 100),Z2710⟩,⟨⟨(R Z627 u69 69),Z3776,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1327 27),(R Z4123 u45 45),(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u71 Z1991 71),Z2812⟩,⟨⟨(R u1 Z802 1),Z3907,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R u44 Z2232 44),Z3052⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3357,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z3994,Z1002,Z1002⟩,Z1633,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z459,Z3598,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1874 u5 5) u45 45),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3820,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1384 27),(R Z4139 u45 45),(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2033,Z2836⟩,⟨⟨Z858,Z3925,Z858,Z858⟩,Z1511,(R (R Z2323 u105 105) u125 125),Z3178⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3417,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4010,Z1045,Z1045⟩,(R u65 Z1673 65),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z507,Z3639,Z507,Z507⟩,⟨Z1193,Z4091,Z1193,Z1193⟩,(R u6 Z1912 6),Z2771⟩,⟨⟨(R u7 Z701 7),Z3859,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1417,Z4155,Z1417,Z1417⟩,Z2124,Z2856⟩,⟨⟨Z892,Z3942,Z892,Z892⟩,Z1531,Z2362,Z3227⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3297,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,(R Z3964 u112 112),Z951,Z951⟩,Z1562,Z2427⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3509,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),Z4031,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1745 u100 100),Z2684⟩,⟨⟨Z583,Z3710,Z583,Z583⟩,⟨Z1280,(R Z4111 u100 100),Z1280,Z1280⟩,Z1958,Z2800⟩,⟨⟨Z758,Z3885,Z758,Z758⟩,Z1462,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3323,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z3980,Z986,Z986⟩,(R Z1610 u64 64),(R u57 Z2490 57)⟩,⟨⟨Z424,Z3566,Z424,Z424⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1800,Z2723⟩,⟨⟨(R u6 Z635 6),Z3784,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z4127,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,(R u71 Z1999 71),Z2817⟩,⟨⟨(R u65 Z821 65),Z3913,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,(R u44 Z2236 44),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3376,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1017,(R Z3998 u45 45),Z1017,Z1017⟩,Z1637,Z2579⟩,⟨⟨Z468,Z3610,Z468,Z468⟩,⟨Z1170,Z4079,Z1170,Z1170⟩,Z1883,Z2756⟩,⟨⟨(R u70 Z674 70),Z3827,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1388,(R Z4143 u112 112),Z1388,Z1388⟩,(R (R Z2063 u100 100) u112 112),Z2840⟩,⟨⟨Z868,Z3929,Z868,Z868⟩,Z1516,(R (R Z2327 u105 105) u125 125),(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3427,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4014,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1696,Z2626⟩,⟨⟨Z527,Z3654,Z527,Z527⟩,⟨Z1200,Z4095,Z1200,Z1200⟩,(R u6 Z1920 6),Z2780⟩,⟨⟨(R u71 Z714 71),Z3863,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1421,Z4159,Z1421,Z1421⟩,(R u44 Z2132 44),Z2863⟩,⟨⟨Z898,Z3946,Z898,Z898⟩,(R u27 Z1535 27),Z2374,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3305,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z956,Z3968,Z956,Z956⟩,Z1570,(R Z2432 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3517,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1100 70),(R Z4036 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,(R Z2694 u100 100)⟩,⟨⟨Z610,Z3756,Z610,Z610⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4115 u112 112),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u7 Z1968 7),Z2804⟩,⟨⟨Z771,Z3898,Z771,Z771⟩,(R u89 Z1471 89),(R u44 Z2224 44),Z2907⟩⟩,⟨⟨⟨Z163,Z3328,Z163,Z163⟩,⟨Z992,Z3984,Z992,Z992⟩,Z1615,(R u57 Z2499 57)⟩,⟨⟨Z437,Z3574,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u44 Z1810 44),Z2729⟩,⟨⟨(R u6 Z644 6),Z3792,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1376 27),Z4131,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z2004 71),Z2821⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z3917,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,Z1497,(R u44 Z2240 44),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1027 u5 5),Z4002,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z474,Z3615,Z474,Z474⟩,⟨Z1178,Z4083,Z1178,Z1178⟩,Z1890,Z2761⟩,⟨⟨Z682,Z3832,Z682,Z682⟩,⟨Z1392,Z4147,Z1392,Z1392⟩,(R u57 Z2078 57),Z2845⟩,⟨⟨Z875,Z3933,Z875,Z875⟩,Z1520,Z2341,Z3200⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3446,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4019,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u44 Z536 44),Z3666,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1210,Z4099,Z1210,Z1210⟩,Z1926,Z2784⟩,⟨⟨(R u71 Z723 71),Z3873,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1425 u91 91),Z4163,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),(R Z2883 u64 64)⟩,⟨⟨Z905,Z3952,Z905,Z905⟩,(R u27 Z1540 27),Z2382,Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
