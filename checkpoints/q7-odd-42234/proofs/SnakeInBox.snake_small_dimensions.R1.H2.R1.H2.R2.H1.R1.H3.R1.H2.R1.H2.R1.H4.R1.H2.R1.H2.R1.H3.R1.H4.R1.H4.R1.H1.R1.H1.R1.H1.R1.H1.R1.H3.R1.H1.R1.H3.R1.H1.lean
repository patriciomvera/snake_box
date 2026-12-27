import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2177411 : Store4 := (node (node (node (node (node (lf 548883) (lf 4362543159) (lf 120410684874907) (lf 925761)) (node (lf 119309428007061) (lf 139100905971885) (lf 7181492323) (lf 3408231)) (node (lf 55528894341157) (lf 125358554259650) (lf 130307900334251) (lf 128655075131446)) (node (lf 16040452267) (lf 6107586627) (lf 132507192074449) (lf 131957099724906))) (node (node (lf 1812111379) (lf 106115288703129) (lf 16980353243) (lf 3211535)) (node (lf 120409073868947) (lf 4228309023) (lf 13134568226422340206660) (lf 3408249)) (node (lf 127005875364007) (lf 58829979639883) (lf 68726792429645) (lf 116561118134336)) (node (lf 3557187603) (lf 12544200348022960848916) (lf 2023635) (lf 3557187603))) (node (node (lf 46732801155093) (lf 103916399583387) (lf 6376087639) (lf 3506487)) (node (lf 4228112407) (lf 106115691421857) (lf 13208337187768711561254) (lf 105563317338136)) (node (lf 129205167038635) (lf 14832738507) (lf 139104127590605) (lf 2031736)) (node (lf 33538661834789) (lf 118211661586583) (lf 136905775456441) (lf 33538661834789))) (node (node (lf 47832446984211) (lf 68723570810909) (lf 14966988961) (lf 3424599)) (node (lf 12953329817) (lf 14161584323) (lf 7584161895) (lf 117659824472116)) (node (lf 15906250925) (lf 14966972619) (lf 132507192090855) (lf 138552827412566)) (node (lf 11437260579666835947558) (lf 136903762043033) (lf 8389500989) (lf 11437260579666835947558)))) (node (node (node (lf 1597603) (lf 4362543157) (lf 999920078253801626) (lf 3227907)) (node (lf 972878685320454294) (lf 9298023808194401697948) (lf 15772459235) (lf 3359083)) (node (lf 125906229502117) (lf 56630687883331) (lf 1071986469458690250) (lf 105565599039546)) (node (lf 8781505959783715651750) (lf 14295916691) (lf 132507057660081) (lf 138554572243056))) (node (node (lf 14161191059) (lf 864792845495992472) (lf 121510733455517) (lf 3162411)) (node (lf 4093878293) (lf 106115691372719) (lf 130307497681093) (lf 3219847)) (node (lf 126456052433063) (lf 120410282221763) (lf 132507057873101) (lf 126456722931776)) (node (lf 3959840787) (lf 990910679573217428) (lf 1728691) (lf 3959840787))) (node (node (lf 117110136283283) (lf 102816351084699) (lf 14967070935) (lf 3178813)) (node (lf 14966595743) (lf 106115557171361) (lf 135805726957799) (lf 119856968712216)) (node (lf 129205167022243) (lf 15906513101) (lf 8855504637150434525356) (lf 125358553464916)) (node (lf 11363446580124630417428) (lf 9076770979996205891734) (lf 136905708208312) (lf 11363446580124630417428))) (node (node (lf 118209782161559) (lf 106115557187741) (lf 14564335777) (lf 3359067)) (node (lf 11208532131) (lf 14161633475) (lf 136904835916005) (lf 128654940913716)) (node (lf 8707709976289488486564) (lf 16040845519) (lf 132507192058031) (lf 131956025983066)) (node (lf 11437260579116744491030) (lf 16711884953) (lf 16980476124) (lf 11437260579116744491030)))) (node (node (node (lf 1679517) (lf 66524279119897) (lf 51133398294605) (lf 3482023)) (node (lf 50031738707987) (lf 4362592315) (lf 15504007363) (lf 3359091)) (node (lf 125356406571173) (lf 127008023044291) (lf 1071985919098699946) (lf 119859250413626)) (node (lf 132504104607919) (lf 14698569923) (lf 1085498367919390896) (lf 132504104607919))) (node (node (lf 14161240211) (lf 33539064487979) (lf 16980353237) (lf 3424565)) (node (lf 14832345243) (lf 864796144299327662) (lf 1062977070778040516) (lf 3473789)) (node (lf 58827831877675) (lf 129207314768067) (lf 130307900350637) (lf 138551351017536)) (node (lf 12148170899) (lf 1761367) (lf 16712130743) (lf 12148170899))) (node (node (lf 810733705035423890) (lf 846779546229620890) (lf 14967038111) (lf 3195211)) (node (lf 12819095703) (lf 869299194305118384) (lf 9076870068535266394310) (lf 131951596797976)) (node (lf 3020251173) (lf 8707854109071898132676) (lf 62129856929895) (lf 136353669906516)) (node (lf 101716973625493) (lf 48934106603545) (lf 8389615675) (lf 101716973625493))) (node (node (lf 963857191877664914) (lf 139100906021045) (lf 122060556337312) (lf 3514795)) (node (lf 12013854883) (lf 55531042086981) (lf 136355080093924) (lf 102266795671606)) (node (lf 7449468971) (lf 16174948557) (lf 1080995317913796782) (lf 128658162139236)) (node (lf 9076653869361651925158) (lf 52232909905947) (lf 139104060407996) (lf 9076653869361651925158)))) (node (node (node (lf 1433759) (lf 136901614297269) (lf 68725718556749) (lf 3178765)) (node (lf 120407060603027) (lf 4228341815) (lf 8634112179769926238370) (lf 3506547)) (node (lf 6912663591) (lf 126458200121538) (lf 68726792478821) (lf 131953878499386)) (node (lf 1466419) (lf 48933972254741) (lf 811059) (lf 1466419))) (node (node (lf 46730922074131) (lf 94905178115550791936065562) (lf 139103053717709) (lf 3359031)) (node (lf 12684861589) (lf 860289795624386718) (lf 1062977070777794724) (lf 3441023)) (node (lf 96218878664867) (lf 5167996997) (lf 132507057823949) (lf 1867876)) (node (lf 12550824099) (lf 12617996333166656798742) (lf 1117028512710705334) (lf 12550824099))) (node (node (lf 954862087519273109) (lf 33539064504365) (lf 14967087313) (lf 3473749)) (node (lf 10805829785) (lf 869298094524989600) (lf 9076870068535266164902) (lf 102266661453876)) (node (lf 12684992683) (lf 14027448519) (lf 7584210991) (lf 126458199326806)) (node (lf 846776247694688404) (lf 136903762043093) (lf 8255266907) (lf 846776247694688404))) (node (node (lf 13745439023113) (lf 106115557138589) (lf 6913040483) (lf 3457381)) (node (lf 55528894275619) (lf 125908377182403) (lf 109412288176133265261609034) (lf 117659958689846)) (node (lf 12819243183) (lf 6107603027) (lf 1974385) (lf 128658296356966)) (node (lf 1515577) (lf 122610379350171) (lf 1024113) (lf 1515577))))) (node (node (node (node (lf 141841429446674) (lf 35737953558553) (lf 999920078253867210) (lf 3162371)) (node (lf 972865490711134356) (lf 139100905971869) (lf 6913024067) (lf 3424615)) (node (lf 99517413499043) (lf 1026937276964839618) (lf 130307900137643) (lf 131953610063926)) (node (lf 12819226791) (lf 14430150867) (lf 132507192074417) (lf 136355146301546))) (node (node (lf 10134659219) (lf 136902151184565) (lf 14832853149) (lf 3375401)) (node (lf 837756402579759250) (lf 106115691405495) (lf 13134568226422340206628) (lf 3449251)) (node (lf 100067236438178) (lf 58829979607107) (lf 68726792429613) (lf 117660629778496)) (node (lf 3959873587) (lf 119311307415701) (lf 2023603) (lf 3959873587))) (node (node (lf 46732801187861) (lf 105015911276715) (lf 6376087583) (lf 3522871)) (node (lf 10805829787) (lf 106115691389089) (lf 13208364209916567142438) (lf 1245208)) (node (lf 102816082649251) (lf 15906480331) (lf 139104127590573) (lf 2064508)) (node (lf 33538661834773) (lf 9076798002144061571270) (lf 136904835801273) (lf 33538661834773))) (node (node (lf 47832447049751) (lf 95509714830349899919622172) (lf 14832836817) (lf 3473751)) (node (lf 864779649745649816) (lf 15235326147) (lf 7584161893) (lf 119858847760436)) (node (lf 12684992677) (lf 16040714443) (lf 132507192090831) (lf 125358956118106)) (node (lf 11437260579666835947542) (lf 16711885013) (lf 8389369917) (lf 11437260579666835947542)))) (node (node (node (lf 13020446866) (lf 35737953542169) (lf 990912328639266970) (lf 3326211)) (node (lf 972878685320454292) (lf 9298023808193998979228) (lf 15369789635) (lf 3441003)) (node (lf 98967590576290) (lf 56630687948871) (lf 1071986469458690218) (lf 1523770)) (node (lf 1450033) (lf 14698602707) (lf 132506789224625) (lf 138555109113976))) (node (node (lf 10403111059) (lf 1116994424628740248) (lf 139103053766861) (lf 3244331)) (node (lf 10805813403) (lf 106115691372703) (lf 130307766132933) (lf 3391869)) (node (lf 10920940896786848202788) (lf 129207314784459) (lf 132507057873069) (lf 128655746220096)) (node (lf 12282405043) (lf 972894631594852500) (lf 135255098540210) (lf 12282405043))) (node (node (lf 117108525703317) (lf 855787295844221098) (lf 14967070927) (lf 3350935)) (node (lf 10671579287) (lf 106115557105825) (lf 131407277777063) (lf 125354526933016)) (node (lf 837765199746654370) (lf 14832738501) (lf 9298226494919463764140) (lf 126458065109076)) (node (lf 11363464594523139899412) (lf 9076798002144061472918) (lf 136904768684216) (lf 11363464594523139899412))) (node (node (lf 118209782145171) (lf 139101174472891) (lf 122060556402896) (lf 3391835)) (node (lf 11476967587) (lf 8338874188302428700867) (lf 136905372803303) (lf 131953475846196)) (node (lf 7449485359) (lf 8781650092566125297862) (lf 131407411994831) (lf 136354072559706)) (node (lf 105015777091735) (lf 1117012018962530456) (lf 16980476092) (lf 105015777091735)))) (node (node (node (lf 1679533) (lf 8120639513) (lf 68725718605909) (lf 3514795)) (node (lf 102815008792731) (lf 4362592311) (lf 15504007331) (lf 3391859)) (node (lf 1368103) (lf 127008023109831) (lf 1941613) (lf 125356808634426)) (node (lf 132504104607917) (lf 14698569875) (lf 1085498367650955440) (lf 132504104607917))) (node (node (lf 7748434236364146507923) (lf 34638576115755) (lf 14832803997) (lf 3473717)) (node (lf 10805813397) (lf 864796144299327646) (lf 1062977070778040484) (lf 3359103)) (node (lf 58827831894059) (lf 981897982156300482) (lf 139104127639757) (lf 1736788)) (node (lf 12550856883) (lf 12617996333166656897094) (lf 16577781975) (lf 12550856883))) (node (node (lf 954848893111279762) (lf 855786745484361882) (lf 122610245099727) (lf 3375445)) (node (lf 14966579351) (lf 869299194305118368) (lf 9076870068535266394278) (lf 136349643374616)) (node (lf 4094042157) (lf 7449731143) (lf 7584211051) (lf 138552693194836)) (node (lf 846777897163571364) (lf 66526426882073) (lf 1007723) (lf 846777897163571364))) (node (node (lf 963870386017198226) (lf 139100906021037) (lf 122060287901856) (lf 3375461)) (node (lf 8338730055520019054755) (lf 1459221259950268482) (lf 136355549880550) (lf 105565330604086)) (node (lf 7449468967) (lf 131955422773452) (lf 1080995317913600174) (lf 131956697071716)) (node (lf 9076653869361651925142) (lf 104576584825608357357961290) (lf 909375) (lf 9076653869361651925142)))) (node (node (node (lf 1695903) (lf 106115288719513) (lf 12839492372788972978204) (lf 3195149)) (node (lf 120409073885339) (lf 4228341807) (lf 1876069) (lf 3539315)) (node (lf 100617059360931) (lf 126458200178887) (lf 59930565189677) (lf 136351925076026)) (node (lf 3691421747) (lf 12544200349672429731908) (lf 679987) (lf 3691421747))) (node (node (lf 46732801122323) (lf 105016045559979) (lf 139103053717661) (lf 3408183)) (node (lf 14832345237) (lf 1581121) (lf 1892455) (lf 98966247473176)) (node (lf 102816082665643) (lf 6241755205) (lf 132507057823917) (lf 1884262)) (node (lf 12550824083) (lf 122610110881991) (lf 2039929) (lf 12550824083))) (node (node (lf 1237015) (lf 33539064504349) (lf 14967087265) (lf 3490133)) (node (lf 12953329823) (lf 5033730115) (lf 9076870067985174806694) (lf 105565196386356)) (node (lf 15906218155) (lf 14966989007) (lf 7449960551) (lf 128657222615126)) (node (lf 846777897163456660) (lf 119311441764505) (lf 8255266875) (lf 846777897163456660))) (node (node (lf 101715094462613) (lf 139101174472885) (lf 7181475939) (lf 3506533)) (node (lf 3557138469) (lf 125908377247941) (lf 109412288176133265261609002) (lf 119858981978166)) (node (lf 16040468655) (lf 6107619411) (lf 132507192107241) (lf 131956831289446)) (node (lf 35737953558581) (lf 122610245066955) (lf 1024065) (lf 35737953558581))))) (node (node (node (node (lf 1335443) (lf 3825655833) (lf 8191345281055680184474) (lf 3195139)) (node (lf 7969822190145161576596) (lf 7084401006900703232156) (lf 7181459523) (lf 3457383)) (node (lf 125905692565667) (lf 125358554316997) (lf 131407411962027) (lf 136351656640566)) (node (lf 16040452263) (lf 14698586323) (lf 132507057856721) (lf 138554169589866))) (node (node (lf 10403094675) (lf 136901614280857) (lf 121510733455565) (lf 3408169)) (node (lf 981871590655615122) (lf 106115691405487) (lf 13134550210374361710628) (lf 3506553)) (node (lf 126455515504802) (lf 12175328513094859710530) (lf 132507057873125) (lf 119859653066816)) (node (lf 3691405347) (lf 121510330671253) (lf 1859795) (lf 3691405347))) (node (node (lf 117108257235091) (lf 105015911276699) (lf 6376054863) (lf 3391803)) (node (lf 10805829783) (lf 106115691323553) (lf 128108608643271) (lf 116558433779736)) (node (lf 129204361715875) (lf 14027432133) (lf 9298240007368016167116) (lf 117661971955796)) (node (lf 11363464596172608782372) (lf 8191327264458147414166) (lf 136905708339416) (lf 11363464596172608782372))) (node (node (lf 100615582834835) (lf 106115557187765) (lf 14832836769) (lf 3490135)) (node (lf 1335331) (lf 13624729795) (lf 8121032805) (lf 125356405981236)) (node (lf 15906218149) (lf 14966972615) (lf 132507192090799) (lf 126458467762266)) (node (lf 11437233557518980268054) (lf 14564368537) (lf 14020088513050138345532) (lf 11437233557518980268054)))) (node (node (node (lf 147339658756124) (lf 3825639449) (lf 999919527894007962) (lf 3416479)) (node (lf 1269787) (lf 1564735) (lf 15369789603) (lf 3457387)) (node (lf 125355869642914) (lf 118211393151171) (lf 1071986469458493610) (lf 116560715481146)) (node (lf 106114751783085) (lf 14430134467) (lf 1085498367919587536) (lf 106114751783085))) (node (node (lf 14161207443) (lf 1531963) (lf 139103053766813) (lf 3375413)) (node (lf 10537361557) (lf 105015911309487) (lf 130307766132901) (lf 3416479)) (node (lf 10920940896786177097736) (lf 129206509461699) (lf 139104127639781) (lf 131954281152576)) (node (lf 12550840499) (lf 990909030104334484) (lf 16712130791) (lf 12550840499))) (node (node (lf 117110136316053) (lf 855787295844221082) (lf 14967070879) (lf 3547567)) (node (lf 12819095707) (lf 106115288670369) (lf 135805324288167) (lf 126454038577176)) (node (lf 1053937981860438178) (lf 15906480325) (lf 9298240007367613317292) (lf 128657088397396)) (node (lf 11363464596172608667668) (lf 1777753) (lf 1024123) (lf 11363464596172608667668))) (node (node (lf 118209782210711) (lf 103916399665325) (lf 999920078052524192) (lf 3440987)) (node (lf 15235063971) (lf 1613893) (lf 136905372803301) (lf 136351522422836)) (node (lf 3154468903) (lf 132505178595533) (lf 131407411994799) (lf 138553095848026)) (node (lf 135802505339063) (lf 1794139) (lf 16980345020) (lf 135802505339063)))) (node (node (node (lf 13691617436) (lf 106115288719541) (lf 51133398294557) (lf 3547567)) (node (lf 120407194837147) (lf 34638576148527) (lf 15772442819) (lf 3424627)) (node (lf 6912532515) (lf 117661570228418) (lf 62129722712165) (lf 126456320278586)) (node (lf 105564995961004) (lf 1744981) (lf 1085497268139327664) (lf 105564995961004))) (node (node (lf 1220629) (lf 94905178124558541550665770) (lf 16980353229) (lf 3506485)) (node (lf 12684894365) (lf 864796144299262110) (lf 1044961022799544484) (lf 3383707)) (node (lf 58827831861283) (lf 1053955576194228418) (lf 139104127639725) (lf 1753174)) (node (lf 12282388643) (lf 12617996333166656897046) (lf 16577781943) (lf 12282388643))) (node (node (lf 954862087250813074) (lf 1548349) (lf 1004422578034032798) (lf 3391829)) (node (lf 14966841503) (lf 869299194305052832) (lf 8781695141208057757862) (lf 138548666662936)) (node (lf 11879686315) (lf 7449862223) (lf 7584211047) (lf 119861129461846)) (node (lf 846777897163571348) (lf 66526426865689) (lf 1007707) (lf 846777897163571348))) (node (node (lf 963870386419859607) (lf 139100906021021) (lf 120960776274080) (lf 3391845)) (node (lf 1351717) (lf 117111747289283) (lf 136355549880548) (lf 1490998)) (node (lf 11879702699) (lf 1728595) (lf 1080995317645164718) (lf 136354743648356)) (node (lf 9076626847213796245654) (lf 104576584825608357357961242) (lf 1720442135247568958) (lf 9076626847213796245654)))) (node (node (node (lf 1695919) (lf 136902151184567) (lf 14832853205) (lf 3326221)) (node (lf 120407194820755) (lf 4228341791) (lf 59930162520101) (lf 3252619)) (node (lf 127005338427555) (lf 1663051) (lf 68726792478797) (lf 138550948364346)) (node (lf 3959857203) (lf 12544200349672429731860) (lf 1666398938913718322) (lf 3959857203))) (node (node (lf 29139004497941) (lf 105016045559963) (lf 9298154428528259072156) (lf 3424567)) (node (lf 14832607389) (lf 35738356260913) (lf 13208364209916567371846) (lf 100065759117336)) (node (lf 129204361732267) (lf 14027432139) (lf 139104396091597) (lf 1917034)) (node (lf 6863008549520194945170) (lf 122609976631495) (lf 1693419987324829752) (lf 6863008549520194945170))) (node (node (lf 47830836387863) (lf 68723570860085) (lf 14967054545) (lf 3359063)) (node (lf 10805813401) (lf 13356277955) (lf 1908841) (lf 1474612)) (node (lf 11879686309) (lf 16040730831) (lf 7449927759) (lf 131955757547606)) (node (lf 1499191) (lf 16711885015) (lf 8255135803) (lf 1499191))) (node (node (lf 101715631349911) (lf 139101174472877) (lf 6778806339) (lf 3539301)) (node (lf 6778363941) (lf 116561924366530) (lf 131407546245323) (lf 125356540198966)) (node (lf 11745452199) (lf 5839151171) (lf 132507192107217) (lf 136354877866086)) (node (lf 3825655861) (lf 122610245066907) (lf 991345) (lf 3825655861))))) (node (node (node (node (lf 1597587) (lf 8120639543) (lf 999920078253867162) (lf 3219847)) (node (lf 972878684850667668) (lf 9298023808194401697964) (lf 15504023779) (lf 3539303)) (node (lf 125906229436579) (lf 1630279) (lf 129207851638955) (lf 138550679928886)) (node (lf 16040583343) (lf 14295916739) (lf 132507057856689) (lf 136355548954736))) (node (node (lf 12013707411) (lf 136902151184537) (lf 139103053766869) (lf 3522857)) (node (lf 1946378261) (lf 106115691405471) (lf 128108474425541) (lf 3187075)) (node (lf 126456052375714) (lf 120410416455883) (lf 139104396091627) (lf 125357211287616)) (node (lf 3691405331) (lf 990910679573217476) (lf 1859763) (lf 3691405331))) (node (node (lf 117108525670547) (lf 105015911211163) (lf 6376054815) (lf 3440955)) (node (lf 12819112095) (lf 106115557171377) (lf 128108608643239) (lf 117657945423896)) (node (lf 129205167055019) (lf 14832771277) (lf 9298240007368016167084) (lf 119860995244116)) (node (lf 11363464596172608782356) (lf 9076798002144061571222) (lf 136905708339384) (lf 11363464596172608782356))) (node (node (lf 118208171548823) (lf 106115557187757) (lf 14832771233) (lf 3539287)) (node (lf 2885984291) (lf 15235342531) (lf 132506789404901) (lf 126455917625396)) (node (lf 15906349229) (lf 16040714439) (lf 132507192058063) (lf 128657491050586)) (node (lf 11437260579666835849238) (lf 136903762026649) (lf 139104127525053) (lf 11437260579666835849238)))) (node (node (node (lf 1417373) (lf 8120639541) (lf 1810525) (lf 3449251)) (node (lf 50031738724379) (lf 35738356244535) (lf 15772475619) (lf 3482023)) (node (lf 125356406513826) (lf 127007486173379) (lf 1062978719843958954) (lf 117660227125306)) (node (lf 132503030849709) (lf 14430134419) (lf 1085498367919587504) (lf 132503030849709))) (node (node (lf 12013756563) (lf 34638710399019) (lf 14832804045) (lf 3391797)) (node (lf 12684861595) (lf 105015911309471) (lf 128108474179749) (lf 3441021)) (node (lf 1400875) (lf 129207314800843) (lf 130307900350669) (lf 136352327729216)) (node (lf 12148170915) (lf 990910679573102740) (lf 16712130775) (lf 12148170915))) (node (node (lf 117110136348821) (lf 855787295844155546) (lf 14967038159) (lf 3342661)) (node (lf 14966579355) (lf 7121298999747529801888) (lf 128108608413863) (lf 128653061865496)) (node (lf 1053944579064422562) (lf 15906611405) (lf 1957999) (lf 131955623329876)) (node (lf 103916265447573) (lf 66526426882133) (lf 8389615723) (lf 103916265447573))) (node (node (lf 819742003801809042) (lf 103916399665309) (lf 122060556402848) (lf 3342685)) (node (lf 11476983971) (lf 55531042021443) (lf 131957033582820) (lf 138550545711156)) (node (lf 4228243499) (lf 16174948559) (lf 1080995317913796814) (lf 126459138850916)) (node (lf 135802505322663) (lf 52232909905995) (lf 139104060407996) (lf 135802505322663)))) (node (node (node (lf 148439304618014) (lf 101717107974297) (lf 68725718605901) (lf 3383707)) (node (lf 102814874558611) (lf 34638576148511) (lf 15772442787) (lf 3473779)) (node (lf 6912598055) (lf 126457663250626) (lf 68727060930667) (lf 128655343566906)) (node (lf 131953275027628) (lf 46734814781461) (lf 811091) (lf 131953275027628))) (node (node (lf 29138736029715) (lf 94905178124558541550665754) (lf 16980353181) (lf 3522869)) (node (lf 14832378013) (lf 864796144030826654) (lf 1062975421309026468) (lf 3408255)) (node (lf 10994736874783114616866) (lf 1679437) (lf 139104396091621) (lf 1785946)) (node (lf 12282388627) (lf 12617969311018801217558) (lf 16577650871) (lf 12282388627))) (node (node (lf 954862087519248530) (lf 35738222026805) (lf 14967087321) (lf 3424597)) (node (lf 8191210140627843104918) (lf 869299194036617376) (lf 9076843046387410583718) (lf 100067638165556)) (node (lf 11611234469) (lf 14027448523) (lf 7584211023) (lf 125358687682646)) (node (lf 828761849185206420) (lf 14564384981) (lf 1007675) (lf 828761849185206420))) (node (node (lf 963870386419851410) (lf 106115557138605) (lf 1859683) (lf 3424613)) (node (lf 3557072931) (lf 125907840311491) (lf 1925227) (lf 116560447045686)) (node (lf 11879702695) (lf 5839167571) (lf 1076488969238724782) (lf 138553766936676)) (node (lf 9076653868811560468630) (lf 122610379350219) (lf 1024121) (lf 9076653868811560468630)))) (node (node (node (lf 13825851550) (lf 136901614297241) (lf 14832853197) (lf 3162383)) (node (lf 120409073901723) (lf 4228309039) (lf 59930162274341) (lf 3375481)) (node (lf 127005875298467) (lf 58829979623499) (lf 68727060930661) (lf 1572928)) (node (lf 3557187619) (lf 12544182333624451366932) (lf 2023651) (lf 3557187619))) (node (node (lf 46731190542357) (lf 103916399648923) (lf 1826911) (lf 3473719)) (node (lf 8117414157133615939732) (lf 106115691421881) (lf 13208364209916567371814) (lf 102264782405656)) (node (lf 102815948431523) (lf 13758980293) (lf 139104396091565) (lf 1966192)) (node (lf 1482805) (lf 122609976631447) (lf 136905775456473) (lf 1482805))) (node (node (lf 47832447000599) (lf 68723570810925) (lf 14967054497) (lf 3408215)) (node (lf 12953329821) (lf 13624713411) (lf 7047274597) (lf 116560312827956)) (node (lf 12685025453) (lf 13893198023) (lf 7449927727) (lf 136353804124246)) (node (lf 34638307680279) (lf 14564384921) (lf 2072701) (lf 34638307680279))) (node (node (lf 101715631349909) (lf 139101174472861) (lf 6778806307) (lf 3359079)) (node (lf 6778429477) (lf 125358017388738) (lf 131407546245291) (lf 126456051843126)) (node (lf 12819226795) (lf 5839151123) (lf 132507192107185) (lf 138553901154406)) (node (lf 31339772813337) (lf 122610245001371) (lf 991297) (lf 31339772813337))))))
set_option maxRecDepth 524288 in
private def p2177411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x228a325c5b511710036325800c8007192c00146098d3a1822328c6a90ca118a635386288d231a8c34846718d5a22b2335c6ad0cd5191635686448c3b1ad430e46698d6a19a2332c6710cc9167634d859c8d2b1a642ce46918d2a167230ec6910b39182e34b859c801b187400640038c16000a304c609000500c624b87b8805f00bc018421184221a92435c39310d522e60da88b8904f137c4134851892621423dac48f0f691ec62e787b091bf088c40c48a1867e228246ec01305151f3e197840287d711c423580e107d51a4e35686930f9d236e2c7835d0b291a3e0ff87a48d1b1a3c34648d98a06102a318c6a30c61235e220874691ab02ac16948d382760622468c0cf04991ff62f587fd0bd9187e294852b0029005e30f8016919f056c0a648cd88d21652465c58f0692164a464c5f90e9d231e06f82d48c0b18140014815902a092a462c26b0bd5230e0ab824a9183052412543c58b420f1245fc38b0b55035e06d809f01ad22f62fc8752901b0dec3a3454784a6092c057861a8a8b14ec40644998a8a004c2a340318062126245dc1a3053208da45cc11f03ed22de008800f0a9122d61c284270bda216c159c40302ce02bc3d5801485630acc00c82b090df124c2da886e916710ec21c8014916310d421b8014915f00440098284851f075c0e980b900a5080610081a3051e0782456c6930b3912e627684b8915706740cd86f091530e0c1ec83a8914703fc451882685d3101c20482e90669229e23c847b0ef12296057840a8c3f1a9c30f48a38fc60712450c2df0669227e05c8804913b06740e2489b8b6206cc0fb46578d46195a44cc1b30b5519de35186768c9b12042ad887e8c8719343214897805e028a44ac6850cc506f60de85aa8f9716b43e547d98b5a1f62449c3830785195632a86ad0d4216f2448c5151119223e32081e2911b11ec251488b8d06078a435c007014221aa444c1ad0499221e026808a87eb02341fa4885806a0bb41d54499893216aa413c0ff0f8918e641386389107141412948818082072243fc119097d183608c859d097e183434946838d7218f6351863c8c2f1a8c34143998b3a1a4430b862d0ce607241cc84a48d4b0f5402086a50b79190633286710c811266002800709311fae2d887ea90fb017c1da465d8ca6017c30b865d076921de43b81c690f709540e2487986ee0e6a43bc8250c5921d61c980a29017202c25148738b5a171a34fc59d0d3e16f2438c11f09b521be08f84d690db10842f6486b866a1032307c60f0bc921a62ad84be90cf017c14781e28c0b1aa430248658336078a431c03d038d1fde02087f68c331864006486186ee01041ce485f851a092a352c6a50c260e7242ec041038d1fc61c587f085130b7c19f8302850f0a24007828690b70e14203485990ae196c29e87ec90af17b42f5843b1009215623c847b0efa15843c1480786e2201a32dc27f0cb5214e1a48345096121462b4811d09a5213e42784350a8217a2427c7ef109b17a42f584370cb5212e3d5833290930d3c00a84370a95211e1a582fc908b0f7439a484386960c0a420c73f09c61ce241fc5690b2520e641a85410a8620e241ec487096920ee41a853f0a7a20e63ce8015106f09fc2f648358bd217ac13e879c9067137c39d4831818a034416a479d885a1e723fec0b7069e1ff2417c163002920b611285c8905708942e3482987d21722413c6b50ce519863518660904b1ad432e4823844a20861f085c8903f14fc40ec2810bd5206e24485aa903306b413281d2902f16c42e448158b4e142a3ffc38b0ffd204e16e8316902309c42f7480f8142094a406c5390029189e13d85ec8c2b1854313480b8d6619ca404c62d0391201e29c8594900b14f43fe460f8c1e195a3fdc2a30ff5200e1b385928c93060c00f42638c92098a400c2230b9118be356862e8fff11241e346758d5a19d23fec53f00291f062d787c08ff706cc0f947f985f600523fbc377073d1fd62d881ab043207ca3f9c59d0c5a1ad434847f188a60cbc20647ef8a8600523f6c4390bd11aae35686aa8fd708642e4460d8c1a1a023f3c3850fcd1fa6198840c8fcf107420346378c2a18da32dc27d0029184e309865a8c6b196c33886348fcb1ab432a47e38c2218ca3f0c3dd0fbf16bc2e246b38d6a1aca3edc5b10fb51f761f185c48fb708742e347d989d217123ebc52d0bd50d5618583b306aa12f23eac2230b8d1f4e1ee85c48fa3114423947cf890216723d4c7a90c5d1f360d585b1043207d23e5c4eb0b891f260ce825d038919fe35a867e8f8f0d2c00a47c588f2128a3e1c27904ee00523d5c3410f551f061c183d9078d1efe25a84b3069a14ec00a47bd896a12cc1a682fc8f770d9c3d747b9829214423dbc47b0a2a13ea3dac5610a211ece2d685aa8f6311ec28c84f88d131ad434447af830e007a3d6c34308151eae1a185e88f531ab435047a78c7e1a1634786848c43188400146798142101a308c6110cf11e9602f81e28f4704640f047a18c1a18bc0e3479f821612da3cec42b00291e6e13a87928c37142c288816706860052303c00d0c0e186a3ccc551097d1e5e24a83310a1d180e001800d0c061a9c30c47958d6a18e23c9c5350a6600523c8c1ad04ca0932310c0170c0a1aa4310478f8c42005a307c60f0d5d1a7e34886b50d3d1e3617182df0a11) (ReplayFast.packedGroup 6 0x9bc00a496d82ce00521dcc1b9076706ec005437f8cfe20944b683b3077215742cb837d06fe27024b6c67f104a25b2505c38307b20e9a504c393140f0e440054a05869e02f400a4a0393fe10dc4588805140309cc2f549ff8bda17a413a880485071e4c14185ec93fb064c16849c58b5e27124fdc5f70bfe1cc24fcc049009e02924bbc38512ee216a016c02d11c527de2d485a103e207d4068807093eb00a402a49f3817201424b5c75912d61c3a4f8c0bd0162093a4f7c34d05fd27b619f833293d702bc05149e982ae052a4f3c15d032d279605982d493c702c405249e1821a07622d9c5b309b505ae08b816b097d03e607c819f0391242e1f4890a9393123c2b689c893bf032c03842618afa11c212bc257033a1a5a01ec261007a07324eec17705ad276e20189d986d214224ebc18302490b3e10d80e1059d173e2e7869293ab0f4443e49d386f2104c1ce49d1828e094a4a8c187056d03ee07d8950939f031403b48618452172232ec37907a22184220865c939b048c26d4891870a0eb2271c4e3112115462a884810c19272e0bd81969393051c28549c7852607824e2c3dd1001270e1ee881690ef0ddc1e8804110ee21f24e0c4c100ba0452301c2f105de180a4bbc361081522361eb89768203040444649bf8a6214bc00a49bd809a075244ac011001e152a1dbc3b7112a13024ddc309061618824dcc281050600523e3c5eb0bd20a0414187c6936f17ac2f484b3017a20ba4d8c27304ea26c24dac1e31367190c2ce49b1916600541a685e8935f229421385ed0bd209cc13a834d002926b61e888608f431e8431d49ab8b4609341298159051525ee126815904a5233e444825102fe233a448c47b12f62242351c385130a10744ab84070d46102a4c6c4310bd217b40b3898d002a0d242358475059226a606480e2931b02d405c898c934f25ec250492f891e24ba23fc47f033e19c240cc21903e118d612e8413038e18d41ce4221844220624d2c0cb00dd268e24889a18926002a01bc0370342071a4cfc3a9075602f43fc479989021e624cec56109a5266e1e48365102526661f188168fc707243f18954932f161423a499588821d5a404c61d1011264e1b884749323064c16a498f832616420a8c0e702a204da042c0e1043602124c6c431075e11d4237835b068a0dca4c5c1670509262645483ab085e261e16e82fe930b0e1420e83a89307138c4484981886e17b24bfc46f08ea0d6c1b9497d885e0bfa448c0ff112125d61f185c89207240c21b897492f7184430547ef8a821fba4bcc43112ef0e0c1d44975920622d44b9c27d116125c621885ec929b067412d894c92df09fc427496d897a165c1d94959836a25624b5c11911f125a616f8967867e0bfa4b2c2fd096d2496106885c853b083414e89250c0d256e4ad840292c714942584961896e257e34c850e836f0e4c0db85aa92bb125c2d5495b819e102a4acc11b03e1255e056802500a1218e05683ac853b067412d886285370a7414d878e81fb148c07e49178346245a4aac47909be12924a9c4ed0fb5205e10e881692a303dc301494f85f20e9a4a6c043039524a62d8838b07c224a24a5c6850c1525262d684da928f11ec37449458dd2154c37549438bda17ac2a1879c928311fc23e8604920b16c4482493f81de052a49ec9370f2620d249dc61d0ce6128a0b9c313003d05ae0b58173025524e623d875a926f10b441b4821844e16bc410493586ee0ed2499c05f0da90ace2f685e90566101a45ac7930bd5229621385ed0bd2059c1c288b5114a14b42a08015015e02e420583ad12630d8445048a5884e17b42f48167070a22d445280b9002a1eac205802511d922960b38385084e0eb41a682ff002a0b7c452492f8ac21342496c20f124b0674492492b83920e5e2cb83970949021603480848fbf0f643ef488581fe19d431784a5110a0722494c069078d12162428381870219c208ac117022a1882493c4b509620594085492584b203ec0e2484b8a5a212c491c8b30bd1248638f821d0de9212e2a184890bd6058c0ac84b70a16143c17c83631095247e00480e90f79247627684b292370a643d14919844e172a48bc29903c524561b383149227121c27485ad09a1244624384b08f0721343c1490b8b62242a487c5b10b92087410f86c0921b16c41f3890b843e1722048c0910c05241e1f38906909b240c21d84390f262132001c2f30006193a484c19d0ce1241e11385c8920b087c2e349038bd217b413f8792920319c435b48ff85e20e6a47ec207041e1b5a34ec2570d3923ee2eb85d50e2123e60d181e0827b04f428645478292151a47bc181030a03ca47ac11d09b523ce30f850891e300741b085110d36052a434c48110d123be14882990de523b606780a291d7229c28c84a091d311ec25045178a2e1e0428c877291cf125c0d785aa91cb0e1c24a85aa91c7034c03848e18922134228fc1d503b606bc08645178a2e147c3b848b98dfa1aa436b46fb8d92017c37d48ad875602ec1d348a383620e242d5415582aa142a3dcc2df05ea1ab2353c00503621a9a35ac01101451ab6284869b0a991a6607586988d5303fc3e446a780921a960eb81d502c60432351c38506620cac1fb82ff074d1a760ce820901fe0712175c33105d51a6e284815b0a211a660ab810a81fb03f43e2469789be)) (q (ReplayFast.packedGroup 6 0xe1400d801d0572123450b82b515be26642794adf803a006c15a836f08e2100c16283630b21285e0da8a16880b006c0f784cb070a002400282ff00220cfc05184048997002456f84ca95e30e2c2db83c295df021c04480b300ad2bb63a783770eb92bae3a684810e952ba63e189fb842a074a4bbc70f06ee1c32265c01b03de002400282fd0022028c2258408880b112c20241ef803a06e426589fb12ee0e141238ae9091a12bc27381ee95d327ec1c2800905fe0cfc56c4ae7914e19dc252873895c319dc39c8add914e146e252851b01fe1ba2561c5cd0ba61e1254bc98f099927ee265800913f613b418049fb8896132c56b800905fa0cfc27384af091a06e400e8a970812091c07981290546133656189fa899706e400e84cd099625dc1c2824715ca2b7424684af15c216aa56ec44b09960e140048add0805005e3bb877f0e0e1bbc0cd801695cb124c3d94ae38bf21cfa570c5b115b704a407948a7914e1dc4240876e83df03cc09481ef0b55133e2fd872c899b06e456d848d095e132c4bb8385048e16ac07984cd09e5132e2258adb15c212bc24681b900120bf4267833f12f210242b78247099603ca570c0090716100c56fc32705f92b6e0048adb15bb0c9c17f4adb95ae0e1456cc44b08052b5e0048300952f2b5c1938a9695af102411e85ee899f12bc24681b900120bf419f834508120dac1238319099e03ca56ac34505f92b4e04d80b904a129de1368a7695a3060c15b49a788f6269a515c77f08261d924c0c1bb04a50a5e1c88a2a852b0a5414b878e909f26044274acf8b4a121c1e483c706ca0b9a566c345069611d2565c2a905ad2b262758872958f0e144bb88a108152b162138385128617a429687ef015e02e44bb840b11420eb2561c5f70bf61cba560c5ab07b706bc0d8800a812301341ed408f811e024255fc3ab115a014231ac0410e1218d43984abd87aa1b0a55dc475089e0dca55cc2a304992ade1b984748f5f0da406a87ae956b0aac154801e9567164c2c6816103292ac605a80e2955f005417d83a6955b0a3c029800f02192aae1ac83149553041c0eb4a7b889a29ea1e5c34f07960b5405b801502b6093c12580c30376108405243cb869e058400a80b113e209340ba81b9032e149c0a643c5878a0f2a553c4070806026c1958014954b1694288869b127d2a8e1c9800a905713bc41549a98b5e0f64449471188ea26a423545db8bb617643884a9d90ae2a742f585e9087226e2550c27b0b46074c2f5862702ca0d3c2a44a9f8bda17a454ec53d1371245634e84790fe50a06269891509ad05160a2801e820716a4081828103b12a6e18a84da953309a41338014952f17bc54ac27504e60052549c4410e6d2a462b18565003d278e128824b019a278a547c429084a00521edc38307b60eaa546c04d016a02dc4de85a90751289623d8a2491a302bc05244c1937217ac0b281d886a716941a6834f07590af62378473068e0dca131c16702ca076a0b5c7930a15054e0588a5c8183008c03740a981aa234200bc1fd0232137c23c80ff094a19cc33e867f0f2a185431b84bf098207840f2816b025607140e483530182054c15e80a9002e098a545c18502452a26217843300292a1e3008730950b10942054a838b9a17543b6414b8a1e14240c0814a95031424286849702fe052a53fc7190bba1da2141c2830bd127ee4fd878a94fb0d7c172833294f70cac00a8423012a101a52ec0cb14b929e605980e294ef026c12846298ab61ba230cc6290c311a7e23d869e94eb064c16c4a7381a200ca447c2990346223a0f4c299034607a2538c37308d529be2fd86ee94db118406f861f0b2129ae1ee83c294d319c435b85f494cf17e43754a65865e0cc418a4a638db2068c36b4a6186820cd252fc0ff0e25297601580a2946f02e41454a2d84a603bc09247a18f421e92508c185003d23ae03683c68aa313842a8463586f218d243bc203145915c60cd88768a3713dc47541018a36040226cc0ad0029135626c84d48adf15bc00e85708c6b067431a487783fe21da3dcc2e30f71283623d8a1084af082412b44858bb21212478c36911e103f626f80fc91eb124c47a48bb8bae22ea4bcc49714190f5e1eb8978927f05f449f49ef86be28da254c4a913dd27a607589e8934b00ac4d249df8056277a52dc26b0bd9296614c88f894af08642e34a55837216aa529c00500a1208e2d7882294a306ac1478a29000a275a527c0070145293627687d4949701040ff81c6949303c40914a4781d60432522c1490a15290e0cd81e49483002418a468f83361a3a51fc9071002014251ec00700a128ee40b882100dd12fe23c84be903306ac40c48998716226251cc0e9021928de1728316946b149c2f448998b6e22623dcc2f90f7128ce27485c694630adc077825280bb017422383b48cf30e4c33c4a2f80a60762516c2930f4928ae19884029453075c011828e85cf0b9c18b4a2781420942512c5190945288e040805886070b8c1814a218142102a50fc2e305fd27be17189ee9297068c4a54a1d8ce2286e31d87a49433022c044802300ed13662cf84d8942f16d42d54a15809a0ea2509c2a3142602b43c84a13842a0752508c51509f1259e3c68966941f1bc4326871693af07d44eb81f2941b0524287496d83ae074c05c896c938306b40e9826d84da) (ReplayFast.packedGroup 6 0x102406184708da70cbc4ed43d3831a05a21e7c32f13b108e60578896846f0cbc56c41f7803e07dc005416f82de1d7c3a883d10da505be1e7874507a61b1209bc239046e05bc09b48d5815e23520fbc5a90b42046c0fb4b4f8b5223dc50449e5817227925a6c01f11ea002a5a5c5090302143a3fbc7610ea61bbc3fb86d4813b02740054b498bf21c0a5a3c36311412d1638482930de12d0e011800a967f011c0054a6388062b4420548ab9156298a574c38506012b7e14c86f695a3033c20249cf899a2c24421c569032216423e7c71d05321c1a353c08b0d4e273c043445992d20bfc1a58402850f107442141ef83de0d2c143845915d20e441718adf15a21f3c25784ed16722cc459f82b7118a2c9a5a0cb410aaa154c3bc4b418ef6156c3c04b3f854a2bfc1398a86967b088c0ea4b3b88960daa59cc1b30b6216aa4b3c1ad12cd1ad627682fe88b30a1c0f787cf0d6a11645824aff82fe05e40b444598f9e12bc1438ae907222b7c56882dd05be07bc1a58423002a11641c8840d048e08f40b4858b15fd2b7e17182df0722143c57a878d048e103406a8ade966f05042874aff82d22bfc2c1836b003d2b4606a8ad0966b0ee42d54b2f8372002a49cc9390ead259e0dc810e91e306b44b346b58f3a1a0e1398942850f07bc3e784a7050e2bd4574800911e20e4400383310d690a1e3e784af03de0d2c1468b2f087e03545838b3509da13a4224844b0846116c2108457003e00540bf817902d22cdc14382a9057e1cfc50c85f90d052cde3f587c305612cd659781ef08422c1406a84598896116457f801e966717fc2fe872c9663108c00a4b2f83de2ba4003839105be1ad2528c90b14a1085e0ec81d3042e014a58dc0bb017a0762581c01b16052ba60f7841d108e07ba43cc1ab15d10f3e1ea83cf0d8d195632a8878842b06ac10a44298066002a181c34b060a25a417f83850852103400383028f9f07bc20e87ce9607007415c46b58d6a1032568c01b019a228420647cf83de0d2c18242c388e60b0c2e446b581620c0e06680a283df07bc56883030d6a129c57a87cf05f22c0c5848a818cf2002a3e7c7cf01aa2b4435a84a715ea2c223e7cad106062c543e7496784da076235ac6b506062c6c5408ad1160625a44b38adf86d2007a540c30315a2061c4b489678a1214342d2824708151f3e20184090b4a091c28743038606259c17c81ef16062b442538af516122bd43e7800a92cf2b4418184a715ea07bc4b388f181aa23c400f496795a20c0c25381ef052e259a3e7c3930f9e007a4b3cb1516620bf2181cadf03de2b441818b0316322a04003801f06d2259a540c1ef15a20c0c581838512d2102c0518011001e287c0a5496792ce2a0417f4adf95a2061c4b38b2e86070a2456f8b2f003e282420188f106d20c0c540c01315012cc6009814a965f061c09e8a80965b19e45038ae696572c24573c67915cd28861c98a2095a317a45688b25165313b4593cae30e852c965908740941f283c38a44e789ce2c1258fc3cf0e652c5619f82df05f92b9e58e840292d725ac37c4add835628a40fa4ad183de1ad41c28b0315ba2b1c0508b1d08062b441528b0895a31ad41c28add03de2b1c0508b1d080610fc11e85ef0136091c581828d05da2c7c15b895115a205e400582dd05ea0b8c00a8169099a252407a8ac309ba1d0c57385fb0d722c52591c55b0be92c7e1568b08963b0b7c0054add8bd21ad4581838515ba2c141f18b1c962306ac0eb4b0f8cee128439c46298c521b9a56ec6b516062b7415c8187161e05e45888b1e964317dc3a146838f0a1c1c37787610efe1b542ad868f0d0617d258fc385163b2b1c20283a895bb2b7435a8b0305522c2458dc6b516330e144b48402842b08543524add950e1ad458182b5161e10fc0bc818705622b0c14682ed09ba2c4426684eb0fd61d0c56e8b178bf61c9a56ecadd0ce61acc2fd8b158bea1cac589c55b0e512c4622e8590961f1ad41c2801d1142100a586c2dd06292c2e3c2855b0efd2c060878168939b16b44e646b58d6a0a2456f830107222b6400f479982321e6235ac6b5051207bc0c382a502f22824205823d0be22b5c2c88a868d6b2c0406686b496032c04144840901aa2c26225801e960f175c2e987169603006414481ef14122bf635a840a95f30ddc2714405804a1012579c5c9058611d235ac301060a001c35a4ad7868a0c1250bc3450b2107be0f78ad71606007c50b8afd15e62be257ec48d095e2bf257cca1703de2b5c581801f158e08f42f782a502f2061c0048a870b220d1417f4a1783de2b5c581801f02fe061c1c28af9091a12bc2858b0111422b1c2018a17015e17bc1f1801f030e05e422e8591160b1d042fb85fd0f110eee1dd831496070354066885a95f32bcc57c41eb83d61722580c385000a0ea42028ac695f3006456b8009000a0bfc00880a3158d145e28b8af90eed2bfe0bc81870b212bce24b8af495af07bc0048af315ae12342578afd003e027c06a840911420cac17e4afd8372060c57dc14301e52a1e2678a870f11133e2fc84ce95f31e1428a878895e707bc5794af78b9a175c38e4af5830e05fc2854af380120c0417e848d095e004419f8a17942e2b7e06a80cd0811285e002801f0c92028c0bf840b0b5203ca265c5f90e31101605680a283df07bc26584050896))) (q (q (ReplayFast.packedGroup 6 0x11ba0efc22103be01441e981ef0482210c16f839105ee006457e489b914e2c3a17bc843003a0b7c1c8800705ee0dcc543889b0815234e11181d2913723b444d80ab0b8611d240cc5b1103123061b485729087112c143c44d003d088602882df0722102c04d895b03be0b8c11083d303de112c224801f150e145c4218a8715860a1a28bc1ad04ca088c4604287850e145c17182ed09ba13bc2d685ab0332234c2fc87850ea61d843bb8af90ddd234e3c08aed134e1dca460c24b02ea0b42143c4af05ee2a6414380149087001c1f182f50752210c09d80149137235447646b5847e259c0b441df8bd2014416f844d07a613b41c881df15fa09061f182df16d5077e02882df05c61134225801f169611240f783d309d613b41c88009000e0bb426e840b01361ad422f8241060a004c08681df0a3722843a141df88c208b4561843f0322038446f859111c6153c508889b114e005c57086b90bea230439c851b0e6619cc33f882503be1cd4369c3d10d85077e39e81df0da5230e1bb87349183229c39c851b0ce619fc30e873d0e660ddc369c7590c9a1be2120c241045a0b8c004800705da0bd41d48b39002a210c0c780e316ae043c00b81690bf60954393872b0de61ca436d851903fa066c34b46b585be0e44205809b045a1134225801f09d613b417182ed0da62b5c23a85bf167216ac0d6823f002e1ad4450c5fb0e3d077e49a81df0de9210e54c8a3f0e5f168c12546d389d60b8c00483e305ea2ce423a8015024e162c2c088d287a7014416f83910806014416f8391000e0f4c369840b12b627ac2f846d3960a0f4c02882df0722001c0f7840b12b623b44f580ab099a1ad622582d50322007a1e9c3d30be209ac501845996661e1c300872e87d703fc36f43d380a20b7c1c8840b0136256c0f78b05099a2c240c883d310860d142308a9905a90f4e27884af05ee00542668b0915320a1a180c26d04950a26133828782760f4a120c1750276060450b801484430e444ad86d31696007a028c28707d60a242f480510cf2100c50a822115ce22844b481b915ca04fc00e84af08b10886143833f0d6a07bc543800b04ce13d2028c5e9164e0a1c1f58289044217a412089311442002c0dc840b0136256c0f784ed0d6a0c04009834502222304125828b08960142460c143161109060f78287118209044e788c288b3129c22c49ab894e16aa273c7010eb615c4367445996722b6a028cb6d0b3e241c02883b387c60ea2120c1ef050e2304461896903de0a1c460828907d608842538241162a0ecc19f83ff04a6206c54c81410b7e26ac05c899e851311641f5828703de2a041448aa709ce099c266428983de0a1c22c8a8111822ba4461833f051226c454c84cc95d307bc14383eb08b22a0425385e90482133419f8a98950313d454084f5118613d44e7c3ff07660932460c97907fe132227ac1b91181090620582410a1d13260dc84c888b311642788459094e12bc4e784f5050e0fac0dc85ab03de2ba4498840b12b62bec09f824b02be2d6c2dc811b16570d6c1b4859095f7026c0dc8015068a2dba574c1b9080628544508b47027e0d5c125815f0b2128562018407067e026c00a49cf87d60a1c5738931118728840054811813e094a273c3eb050e2a9c13985ee88b30fac273828708b225a44ad82211442002c17f8013022206e4225881089b70d941b484da908f06e4408c49315f6047400f45c1827e03ca27ac5e916090fae1c283010bd22ca41f544f38bf21dea1f5cae909ce0e4c0058287095e0e1456a8b15071617a458e85a90b4a13cc5b783eb0999139e2f484e6899305241294221850e07bc0d6822109920d2c1d28a8f04da230c47844c9844213241f18985009e07bc1c28b57050e13d44b482ff08b2256c00983450896170408688df0e2117060d6801f0286092c132871089eb06b425384af05f616ac2e089c0899308841c284c9050e0e8c27a845905fe0d144b4895b1022211c4e78b04908f088414384c9074613c427ac4af05f623c2264c221070a0ea4024804f142a0a1c0f78847165613d44b482ff08b2256c1a2800b0896132400f81910e2113d60f7828704420e141d4884709e92cae1c283a909e2211e0278385035a0bec13680150496222409d813f013e2caa110c84704412dbe2258b6c8443088418044c9835a124c00f811d0286062412984c907fa16aa5b6c01f15f623dc0bb85908237007c08d8afa963b027c226840884430a1c257822109da237c4088a8695f72bec00f4221850e07bc58e8811095e0bf40088a2104421332517c6850c9908860d68265044228ba2bac509169615d258ec1ad067e0a2413684af0496222447880a109b204fc58e49db93b601c25b5c38514c60ea25afc5a30b822dac0b181d4850f2d7c5b683e3130a2d94143838512d2298a5b6c30116cb2d945628b65108e17a25b5c5a30b82075a5b4c87f0dad2d9e1c28a63158e228400d840496cb2ca45af4b6384ba24925b0c3e910012c463b787290d3a1b9a076c1ab04322c442d580ed0d4907660ec81d3044a014a44bc5a90816256c44b4b5f96be10744234201823208025afc5e916492d7602f891696b70e2c224840296b3162c16b4b5787ca28525aac365062d2d4e1c981f6805700ac0054b518b42256a4edc0d313b52b66149870893b7032c20449d9889a) (ReplayFast.packedGroup 6 0xe1420e831d87c60e9a177c7c3142a0b4a08ac743022a2b8a0f4c0750065045639d874307ee0c7408a4153809a08941f386a6822b045457b85fb0e3e0fdc276873907ee054c3858479094213b40f4875b10d21ccc17786dd0d8618b40ce8b6283d311e443c81e88ccb199434a4879844e03841f4808908e628640688b5890d3087407083e90112022c23780650846015a0f4c6c30e661cd437a805f06ee068c08c89b303d11ffe07083e90112286406882d28eb7088c2d8875b10f22d841c9839113ee1f9e074800a8eb7086447381ab01da16ac4eb849516851ac63bf855d8bf61ca208ac1150a3510163a985fb0e410c0e003806e822b0fdc27684dd02a6045418e873506061cea18ec385083a1f9c1f18221080a0ea2181cac30ab61d0c10e85b1114e1cf4399870b0e720ddc1818199033a07cc0f886dd16c228a451c827713f90c0e28c821d0b6218742e786730d022894413886901ea1b740898b6115b908c656f870c822b0fdc0a987350e7613741fb84ed02a60c0c2ae831d0a9e2b9c1b78b0300362b0c3a183f709da229c26e87390e7a1ccc385851906ee0454207875b0ce61844344861d0d6213ec11885e48eb71464512882701ea21e436e455d8aba1cd20a9c5af07ba0e2c3ff83c313de054a2aecab50ab61cea181c4ed083a0c0c448455b914e2b0c39e87330e161bd41bb894b0c990c761fb8b03063a1cd42d883dd07161ffc578835f02a50ec62ad875a863b1cec561874307ee2c0c1b7801b09da229c26e8af90e720ec410e89990b621cf4399870b022a077c0c9898f02ce0b6407084650d86200436e82ef0ca6103c4d641158a321c2c2358471079a0fa406f86c310ea045418e855c95f3156c39e4ae98ab61d32573c01b0022107c193887495c3150421585e895b707f437641538806054c2064ad786c60cd255ec1df080d2ae60ef8a7b08051a6e197869a952f2bb45398702950300441a78874880b030c2024a778682103211ac5d10469224642d8891019a1012181c303163106f630f81bc94e7068c33842ef8e661cd436e837705dd29b606f847094d7142c2d38252948f168c0ea42eb87220baa51fc427070a17b42f4827113720d341a18a631121289e4ab8ac6942f050416749098bae242246cc04b130919be04d88d90d15106e006866f0835285605980b503a922f645e874e93231d742fc87608b8306e42e0492b83720942474c58513222012330c19b0ba611e407f81fd0c9a24ac340461782fe0932177c19d0c3904561bb84790cee198430b869111d20d5402e886903520bbc08a4a01864e28041a84a13832215945364875880621d42044a018af60daa4e7c42710ae28d42f48805113e02bc563889093830ddc37b413d8c3e159409e44f195320a9416a43f787ee13c2495c6750c5e24ac33849a7870a0e9a25fca99097d12861b884a08aeb026c0ef8575132302d423841ef837607bc539801e92cf1a2c195850e8f63026c206468b835a29dc00a455d8d161ec22a3c4970372151a25ec1bb03dd0c2e2ae830b097923c60d6826d097d157e4dc85ee897f0934125809b11e11286294805109410bae24a82ea822f045c2af84be926b1f0c0d582a31426092c478c14100291286294832b083e0d420abc157148d0bc61788521094123b62108a9e9113030c05580e28f2f03fc5124683957a1cca22ccab503e50fde592883907ee116232ac01b089a0ba21fbc53707ed08d612e819d0469084e10782130d7516fe1c2841d16ad160e54c84ae8aeb2a9c20485a90a060942257c1b31571129e0cd86dc87ef10842f4430d855e0ab400f42f7823219340cd87a7138d0b3e0dd8a2684570e44203840301360ca400a41ef814219e44bd81df883e2cc20dec32f0ac614220a7c88904a205fc0a6408187161034050813f0276002c186812680a3020417b8051069610741fb41278722007c04f840c814728043ce408183be01441a5830500a21084028834b024e077c0408b6507220b7c0a788e3000e07bc20680b10146005400d80c3150e0af42e182d302be0b5a0b7c5bf0579053e0288421029d05662118465132200520a7cb0501022d9416f8391024e103400380510162028c06181df0696005416e8009095e129c0f784dd029e1e343cb858302b20b54266414f881a02c405180c30032006c1a5801505da053c2bb822b099a064c16b816903f21f0c3a081bd043605bc2de86a10fca17dc3fb422b869602c400a8a5d078a118c54b4081810201442108b26842f16bc535408189da077c093805106962c5417e800707220b7420680b1002a0204341822a810312bc13688f1035a085c4e08053010226ac03d83c50b7108ae0ef805106962c5409382fd0722103405884a7002a103c0f782ed09ba13340c98a9904560b4444c82cf03f205bc3a085f70ea619543b0456f8bf61caa115c19315320b5416880e10455115e1b78b3a860323c40d681570601049e028834b05ee077c09383f789d20c12093c0510696077c18282f700a20d2c0ef88e303de129c257896500120fdc21084570846112c22d8843150e00542ba856f024d238e27683048b67056428741899532093a093c18d102e0b54093815903110f4e385873b0dea080438f42f780a210845924241830205f42d941bd8b7206f20efc41d00a301441c882df0bd2077c201422187c6)) (q (ReplayFast.packedGroup 6 0xcc409341bd865e1ec40de429d806e113422584cb044613b42e5891908be117414e819105ae061c2c9429d8aee0ae414e4405806e113422584cb04c610fc20284e70ab713cc3bf44e784c626442738299034622f42eb837715c61ddc2aa847914d1139e5a48706880b1cec01b844d08961014265c2230b62205c0d58ab503e2117c4ee801e880b1cd41318223006e112c2268743003e26d40c884dd0ab6284c25087c305b10a3e1f48a18805f00bc36c8709107623b4425402f8dba00bc474851a805f1b7401b843f080a146c47684210506229c5838b41005e132c43b402f884217b44dc87ab050600dc22685b10432242c147802e89970ddc47785f50d6e2a5c47785f50d721a440d186010de51016390840511da213a177c48912c50a7627682230faa16342d1853905de1512131c839127a098a148c6cb0dfa21f4320829c822b1d4c0df8291022a1c5423c84810e261c5c273871d118a132a273c4210f310456225844d087e04543fb84e70efe0974279801f0eb21d2c21f81bf00ca064436685710dfe08744a982a9114e284c16b44e78fee11e42408733164e06fc032873912a613b44f484e6822b1e1421085e9022a233c3bd86010e51233e24088cf08f221e208ac115146a229a467c52d0f02180439548798e4e18043b947858d6206fc23c8481150e21e427689e90f09231627689e88f0b15bc3c2489b88f221e658b877685231cec148870a9097180438c483b8bf61c72148c753087e06744258291107224f441d8b070e661cd41bb873f0e7a138c39c4291852221d243bc7230c021d7243ac73f0c021c7a427c6010e9d0a4621085e90a26067408a8527160e213c148873490e317d444d86b885230ddc33886b70e3e2be414885f4909f1c8412b874890971d4c3a1844d08962b8c0df851b0e6601942e8825d033a1cd41bb881f8c3a2894361406581c2089c1f48a1901160224032801f00ae064415489e489cf1e1412e84e68fef20e449e88a6805f102c01789ea822b13b408a47a190ea20d23ccc52d0bd11d4e01b87408087010c1ce45b58bae21da076c5b101d90a3e1c5828e87970f2c46244e189c21e621efc5b507bd1c3e562884a8cdf207c4588a9e8c4325bc42745e78cde00520f7c0a103dd15d600785748b9f0f8c4c642f790f21e92104c20905ed053e0d6814e82b3107c0ac43cb8bce0f2a260c0130981145e0d688ce888b0a9428b411789be045a180c01306010e961d28b66836b0e445a9411b836a046a1f2c3e511b104f6007813c8837167c56743df892621c2042c3df01090fb61c28a8484070aec10143d1884e269a1dfc5a5169d0eee1b283ba867706bc5544239847e08e2016c3bf00590a1616f89ec84b3059c5024037806e0964142893d0842224443685e9115e24dc3c942e98b4a0e443de429586861522142c03704b71084448886d0bd2059c43a88af12960a1212cc03704b2108451a4259806e20ec476842110da17a44578805016a02bc238836f05d104564a18537022a17a4245879d02c6057c25c8ad50b2904565708537136d00de08a87e1006d039e270873e806f0a5408a851b006e088c3d287d50b3e16842d180e70f86107c2018b15068612c2073c1d303aa04244fe8abc806f146c08a87db0a360a5408a83ed11561e9401b871d0ea61d8437787070daa0f440ff805f0f9e245c073863b04b2096c3f289ad0fee0cec20d4037806e1114223c5f90eb9111601b84cb14ce04543d288c9115609742fc8703088a1b4201bc1150f4a22ac4f480370e8a1c3c37c86e10d8e0a6412e804103fe071c316879512d500de08a87a5115600dc38a89770db21bc438b86bf0b9e07fc02f863b06fb04645214037822a1e94455803706fa1b9c37f86cd04ba111614c80e686fb04543d280370b9a22ac36e8377022a1e9412e837d0d7a1c042408a2886fb097408a87a505321b0c073c04103fe1e8201bc5cd11561d2c36f86f704621d3457486c504ba1a3c0ff863b0c7a18bc32285cf0d7200dc3e4823506fa17d40738133088a111c3104a3987d208942e549e9891214944afc4b109662c544af420393ee080c35d49198912149425884b3162a0424083814a90cf2d2c4f4850e852b0a543a147a587d224621aac5b114ad0a760d1820310cd0a5608a8a3903f21ccc450821d0446089c3f0873911561cec385873508f2174441983770da6187433886c30ce618b432f86810f4a0bc445c8355052a0a7436e43d38ce218ec1e94a8183461bd23d2c37708f219c431d87a50de928e6385811511421f6c4da4a298c3a28963168924936b172c1f4873b0e72174423c8733108a1b0c37a837703460a6402f8205136927de0fd81ff0d8121de0d186710c7621da147c1ab07260e444fb87e7051d27f601280ad00a5275e1a783470b2909e613c80bb148d20ae0b285ea822b0454415842110da2b842f4852d0fde252e05780b505d210241ab847091d3250c57089b890570454415842110da17a4474816710ea22bc1428549126f02bc05a840908e20cbc1b9487590da108449b865b0f560d244ec88749123108443685e913720d0c1a489d9150120ae08a88ed09dd098e4768835044624dc13d862715421e74415816504c6074c013805290d307f410686bc8eb70fa40708227057a006c50c436b86320daa2aac5550f111a9e1a7854c87ef) (q (ReplayFast.packedGroup 6 0x49c172828883df13ac2d6818f03de20fa144c0370b5a02042758a0909a2135c2b485ab036629220f7c4630b89043e27585ad0ac224bc051892913820e2c18a40a3828214ac2854081806e02040518009021e0e2c49b828909d20c5415c801f108e11143cc81ee857306e4004800500320a9c2b98326851316b418a818483df06e407480eb12921284125410f814606e45728036814728240518081006e07bc274849908ae12fc087800b126e2704009828904ce007c04f8583097e002c2748457021e028c24c840d080e0b940ef835f02762bfc12741ef8102028c01b85ad1412061422b84bf0016117c16e82e503be049c25a8499126e043c14440bf8e7e154c39e4081806e16b404080050012119c1c58315017e007c2b68b4c817f00dc04080a3017e246420240bf854e2a1a040ca09006e114c27480a3010224a41b980bf03de19e450b801f04b227220f7c3c300160cc435640bf9252003c01b845700320ae405f800b03de031c02c83e908e5114e05180370b5a2824040892908a602fc153893688a712e425e8453001614c4198801f0ada1ab225fc0a1097e19e229dc01111b914e60dc842b0f3a2a5409f8250897f29dc43544b9863619243dd84d28943061c2b94469872606ec2d5446783722b9222fc403080e027c18d82e50015115e0d687b288a724644e4801e830b135c26881850ae510162a383c38ada007a1afc57313990c9e2d68949169a03bc408431b89ae284426842eb890e0c5417587bc86330d8c1af84d0860b134c1b384d685d71f9c26b42e78bf62c4c2b742e395f21cea040c013083e2a9a01bc02f0b5e11241ee80371042205c1e14037805e112401b80a3150e16bc224838b07ba0f1c10b85c50b921e144f784ed03be103404082e3078601f4239836f0b0a162c17386b50b550b8e224838b042e27bc20683dd1132114c173888906de11ca167c95d0da90b164a889a7056d0a7630b82cf165d08ae0cd8900831b1bcc3008702822b1ec430b40d786ee275205fc44d123101960dd880e805f16ec0c68065022a00bc36e829d080a1c2a032c18d13d601940d688df04ca088c0ea80bf0546035c22f89fd02ae094206bc223017e0a8c153826511be29341478107021216844fe81df029e102c58a82ee817f09943c882d301c227f2032c9eb031a019415382a3054a02fc00f88430e660dbc18c85630aea08ac03940bf89da007c1b7844b00e60d8c0de88db0a7615140ef80df04c101ce1b7844b0b26064c16281df08e101960c689eb00e6007400c8065017e0b8c39980d70aca0c62131c8330e71035e0c689eb00e602fc00e801900ca0b8c399831b01ae1374175826285c716c410e82d70ff612f403840d78322232c2c98a9909e211a423084670b8a0b8c39740bf832213b405f880703022a64278824b01be168c2a288cd0b8901ce0c6807313d60c1406b884313ba007c2b1873306331ce4419826384c61b72182c4ed13d215dc1b7844b06c606f440388db1532231c2a241bd8326077c2388403059a1d4a039c18d13d602fc03984dd01ae06f436e873304c71cec37a873d0cc21ce2115c36f131e01440ef822b08e20c6406f8a01002906f625084bf0b4e16a442181bd1232007a06bc5b10366087448587fb03e2277c5164073817e280c3d287db108612f4131807301ae007c1b785930b1a064c0ef854b04560c9c22b42639086246400f836f0aea163205fc95309da1e944f4830506e22a6405f858f04c6064c34c810b0372092a05fc371153214ec2a2858903be037c04d89e5017d098e27684b904c612ca182c5930b1a064c29c854503be2a6406f809b017e11c423a82d30caa015406089f50896233a175c14709420c144718a6b01420baa182c5290c3e0c1404d898105d7151c175800a88af0c6422b45758aea187a4f5c18d1406146a4eec01b123215da4e0c1df045526d61b884630ca91ffe3ff8706934f05e42c949a58012249a3ffc5fb0de50b8e33c8143027608ac00541b5805a06d2131c2e305f906362dd818d022a00bc36e87ff080a098c38c85f90e391ffe2dd8115005e20e4593418d92d6112c22688750ffe116c20f81df003e063427847ff90ea296c593428f844e038414744e781660b6222fc2270ffd0b5e40b82a3043a117c16b84e702ee007a4c6c3e909de17124bbc5d30e7925be07083e908dd1be64e086f892d7028c59349638336292a4aec5f90da1252e15382a5003d24de0518a869253077c55344b5896a059425849198572027c25e84c900150ae600c801b0571028e210886d0146296c13a8a9506921eac238846b163a0fa407148ed8022003c2a648d995d21d2a467c1bb0142007c01986170172288a462c1ff11010f2e1e58a5a90ef123452a46178c2e0942432c347032b16542c6817b03291eb60dc895c87870e2c1e183c713de1eb2100c72704021bf2427c1e3122e2b623fac7cd0c921fd2425c0e70e7520ee2068a61080d1fde0fd88648f6302e402c420984121e023d6c9a508191e660b181108f0b0e2c1e189ef08051dee0b3828a8d17059c345445387c216bc1c5892900d2226422982e707911d4e2d085c68e130cbc504840a8d4f055c0868163059d1a2e2a686a70f591906297868a8ae312dc02884b2829b25ec0a644e78b6206cc0f842ef89da0bba051c0a30bd1132e53386ee8573) (ReplayFast.packedGroup 6 0xabc12b82ab1141095e3bb877f0e3a1cc4266835504ae1bba41dc0c701aa096413048118b4a142c1b1850e901f16941c6838b101b142c28883430665201e1c7838d00150ab615689d08ff32a5421c89fe810f0f9c112804d010d0ad600d801d05691fa61f187bb0752253c59f47e7833623123f1c3910fd1120e0a4892a8703120c1c047bb95122aba3d8c4b3096204243fc479d809e1e4621983a8821b059408646838d061d02307c7890ed21d3c53f89d30826183a3c2c34d075914a629483710b191d6e1f487ca8eab123c4ce46158c2a11aa3a9c0e902451cbe07f84310d1e0e9c01a82ed0fc509d622f87ef086e09d42f646fb8b4228e45ab804d16be2a2236ac5e909620d2c4db45178b5e2182260c5ed086e22d2100c63d0d2211e410042918eae1c9c1488712884f0d341d34271803a0ada0adc3a707520d3426c40eb84e217b40ad80eb03b3109c019415b84e217ac2f6834f029e06b4002815b116a005428b80250981056e00780bb13c103ae13885eb0bda0d3c0a781ad13c6056c459801503b202ec07589e0829f06b413885eb0bda1f5c3f7854301622c6c083814e8d6b088c38f4207840e046452c46938bb21a4a356c52d09122582230c45f0f361182353c19d12291a3e21883a88d171e944ab86798446172a330c0bd08790e7601f839c8cab16b424389131516135a0b7c5af0b621e9407082f7051e006c0b7464988d611cc30ac0b701c516ee21883d713e617c22d9c259017a125425b834b05be16cc00a4593870e0be41d68259096d16261d385e90bda0d3432d42fd85fa0fda18cc0d301110b161f1898480cb0b5c4d083190589008e352802300c9161633784eb0b5a1f5428d458384a2092c06689508aeb0a34125856e8acf159c1bb87448adf23bc5a2456d8df61d522b4c9d30e85159e1bb880c8a9717ec49945398e62104c390453582ee20fa278c4b51026006c06044db92f628dc12644bf88620c6a25ec4ab018112a61ec84a1095212d225cc5d30baa1d9a25ac3d9070616bc4cd87c089530f641c184a90957006c0698813135112a6060806f0752001c21c82fe89430e0c2d783ab157e008c00384698f822d541e4428987ce0e2414444618bda14d4458406980d22bba096c0e9050101e60cd86730cfa1e5430a8637148604b403c81c888bf17ac2f482731161117618c833488af17e43b4437786f20ddc3aa44538bd20d2423a444586ba0da4239408b809e08941f38a8d0115108e2f585e9086a26e21fcc5ad090e13a418283f881e303c42d185a90b4e0c14269856d09fa256c00f414b891226fc25b8109020e052c20fc3410029101605c87ee82ab14ac0aa858e83b32c6c0ec40ef81de048a1ffc4930d490ff60838a0887f3121c54d43278bda0c9c2f443d18c76290a100c2010e250ca619487148787123408284b286bf1fbc00a85ef02c612ca194c6e704ba1dfa193c8b713150c6e4d885ec85fb12ac02842d785ca2382162c31509a10ae624885aa853b131c0fa4289808a0eaa143c3e7045108e64b4850d12d212a428841bd96221c520ddc9af07a1061e1c28427147e17b44d789f3075905360d887b282430c5418d41158f7a249c085801305f9020618c82e50635019655686a480b315b42884033806e016404084910926123c019809f01aa0532019c065006e00cc275808109220164224844b10860c542b4812109a9019601b803309d6016403281871085019601b85ad00b200cc275818108960b1408a801f00ca05d441f4115806e268c0404033837600dc04084870926169c2d280590892112c16b828f00ea268c05086a7003e00cc46f81148377016422580370102169c4d180a1003e185c5438421152a05ee3d58a20829b006400581bb0299020601b85ad00b205ec275808103720a1c0c3c569032220fc465846109e105ee02c844d00b205ec1fe838b072216a401b844b030e28220bdc059010208e401b893d0b5a112c0bd84e9037a007a0bdc44b09721014225817b050d08e60408059006e2c9c1e58a5b05460a941fc801f118214e41b289cc810300dc02c8081089a16b427581b9003e15a40bb81810b2506e61b2836909a1020602c80370b5a02042348239001206e457288bf07fa061c00c80d5099215cc18a8326847300dc2d68469140e2a1c02c844d006e16b423485ab001610844368a9504720ca420541878b5a007c0a18253030e07a618a88f4837b27242b681470a220ffc198868b053905360a6825282f715b40a3851100ca0cc4005417782f605dc269418188ba1712087c17d0302134a040c059006e16b400e84db010216ac59c8a488103007400d85a914120ff408f8a3080b300dc04085a50922124c247805909d606f4087800b0ace01cc25e41bd891e124c24885a5021e13ac00e856706de2aca02cc0370102123c24384930922169c2d2893700b2043e25f800a80b300dc00d810f0016028425e86790d4e0a8c21188df0eb601640f44081806e16b4040896b09d6159c1b783190b2616340b081df08e211ac20483e9037a22220f7c6e50eae1bf434786ca824f1cd44d686c2821f0c4c10b4081806e16b404084eb021e049c00481b910a2007c04f883b0716171c2e283e9136a0c5426b886f01de094412982bf018e08a4238841f04d9049e01b85ad010213ac0878a09097e002c4e0845f03de))))) (q (q (q (ReplayFast.packedGroup 6 0x21840fb830d0a4d038e1ee80e309de057c54340e380da113c228802d077a0e3c1c688070b5e2d343d7864b01c501b61ee85af00da2182071c3dd0a2d02de00d819480db0f7405b87e100da038c186831303d501b6275880707ba192c1e0806d07be0d1c222835d0c29038e27583dd056a0d1c06382bc816f0f741c682f7078a01b405b834700d60dd41c183dd0b5e17141c682f7078a01b405b834709da0e2c40385a51506038c00781110236149a071c0e308de11cc1b8843c868f0af428f80e2816f0f7405b846b08de0dbc55885ed150d02de1ee85af0b8a0e0c1c580b701c611cc1b7834709de057c21e40b7886e02dc239836f150d0bde18b8359003619220f5c5af03d60f12155c7210d821b6c31a87248407201c0a2880e832b0c4c03783c482bf057c2a187ef0a8201ac45885ed016a2aec237415f8b4a0e0c1c685e90bd610d4458816312c9052e0a58270829f080c4fb86da811301ac1f185cf0b9101ae29e806b07a6057c2758537029e0aac04483b3032a054c2be408981121cca155c08910b21cca0cac5b3029f19bc044814f07661cca0a7c08900d60f4c0af84eb0a6e053c37386ff0e9612a42ae8194829f022439986f502be13ac29b84a9029e11e4455806b07a6046439b87350e161b74361805f0bba07f44d981e4829f14dc39c408980d60f4c0af84eb09ba14dc155853d029e280c48188ab0afe18ec3408a0f01121cec39b82f70b5e0f742e481f912361bd217bc73b0e6a1b4c220827f0c9a1bd2044c53d05562084113828f07d20bdc0698088829f057c1558537029d14f6155821d02be14f42f589730bd114f629e85870cb61ff416c42ab82be0f4c39b85d509d601ac29b8a030cde149a035c3d300d60aaa0a7c22304f6053c2f545978eca0de43a542ab8e6e0de4399406b80d62664155406b855624340af84eb0b2e0f643f584a1096a01ac036843107ae16ec53c89968b2f0aac2cb859b87c61faa2cbc3e3055616c42cd837507a6057c27585370b9207e42cb837b0ec61b8c39787648b2f166c1ba87570eb21cbc37042ab8a6e21642cb85b302a60aaa2d9c8230555165e0af84eb0a6e0f4c2ca8735153a12a22cac37b0e6d06560af84eb03360aac1e984dd0a6e280c48181bd0afe1a0435b8a0f0e7a065439d457f914e06f433842ab8a6e057c27587390dba1c7c37a873b033603fc0fe81190526271c155863b0a2618bc43d85ea8afb23ec293c7390dba1c2c38f86a70e750f4e0af84eb139e00da1d9c7f910ad0cd62cb893908f609fe380871705021b3a0dac01b003215da0afc3b30b8a0f741d985c507d20ecc2e3857d0bda2a7c0af85270a6e0f4c4bb880504fe27fc39e81b50e72159c11481dd08f61b7438589210d3a06743f941b587a60ecc2be8a9f0b8e057c40285ed04fe08a44ff852704b600dc0da8843030205e441f41b5876624141e9815f100a15f42f680af13fe14f4293825b089a00dc4218181089606d429a840b09220cd21e9c7dd0767057c402857d0bda227c13f8a9f13fe149c29b85a1076616c445585ad114e2c1c2d7802f0ace0f4a2bec53702be149c29f88488acb251c37241bd8bb61c5c2ee8766832b0a64591415f8bd210d40ca85af0b6216b42f485eb017a14dc00a89b90cb62a540af856f1156163c2a784310842159c47d81bd0d7217d4100855d08f20f4a2aec75908821d92100c9950ec506f64558631040206f20cac5e90bd602f42e28195002a057c2318594832b171c00989d7068e0b1c0ca453789da14dc2ae85650b3e171c2f485eb017a057c16388650029159629b84ed0da9157629b84ed0b2a157429b84ed0b2a167c2e284630bd1157642989b68a672b344c3451f857a004405b8a7089cf139c458408981c20222273c27d14e906460c88aca850709ec2f8428180be0814447887c84e309c4140414f84f6201429f858709ce147a0a5c14f0a5a0a0c3eb87c7017a052a295c5eb0bda150c458430f890e249c32a8115061e2c3226bc4410be9133616e865486ab1224292891c865302cc158c2d305b205e40cb4281891214b43eb85e9017a00540b185b312c909c629985e90f560d2c3564257862a2aac4014207860a135c1408b0d134903262c08475019211aa0fdc01b04e1035629285270a260a342a7856509fe158c2b0857f003e0334063883b04ae03543bb877f0e0e081c37782b10e6207ec15542b18dde1c1c3bf8777018e0a3416c81f90557066c41386390f45081e23c870704c20ac438e84df10fe1a1416c82230c7e081c3c54261835a094206ac5610a4e187c29585250aca158c00f883b04ae03342bd84ff0556035415882510b4606b413085c7099909862d184cd0b8a0fa411440d5818e03542bf8513051a0a9c16c81f9065222ac1aa82610d5e18c431e855c84c31734289857d04c21b922bec1f90a9e144c26f857c84c30974130457d88f215f45b4825d0d2d15f634086870c5e190c2aec7a311710d560fc87130de21b642fb871b044e297c35f84df104e046403c43298afe031c16c81f9054e173406a857d051a088c2fb870514da046454481df0ea21dac3ba885506f21c6c157c1a3136623e2155c0c701aa15fc3b7855d054e0b6438a82ab055e088c2fb877c855f1734289832904c317942078260855707e435786310bee1df411186a90dcd095e289857b0556) (ReplayFast.packedGroup 6 0x37c15882d50b86065c0ba801d13e22ada08ecae30f9d046e209865c822b01944df852f0a4a043e21983e301be25fa078c72506f21c82054c11505c2249a04dc6f5076a017c361409988661fa204ac8a311ca002a032c52d0a4a2a1a02ac52d0a4a2a1c29787c30446015429889bf0a4a1f54256832903b50166515874a80ab168c4df852f0a5a149402a896d0b46285454387c305b2046c16940558a5a14941118a86809f14b42928b05008f14c40ef89bf0912011c00280070726026420382370fd2112422680370b5a13a409040478a62077c244804700160e4414b833110861fa401b85ad09d2043c02c4047937e011c02a8065006e013c1624065820e06bc24487b309d20e1417440478a62077c02389bf0a5e122426c8095058a00dc2d684e901e216ac200809b0ad62a9418240558a62077c24480550b420e141c5803709d202a420484fd00c902a6226844b07f6026e00f814500b1015629881df137e102c203823714f613f4224801f013600dc1f280550589026e004811d07f101564df80b30a62077c11b852f0a4a01541f18ab6808f14c44df809b015204e40198385151e0f9416287e9008e27cc24141398a5a1494582412f89921ebc01840a9937e026c298852f04da04e42418503015210343f18aa2815314c409c84ff137e026c297826d090606b430b80a9003e28243f8812f0e120d9440d893504f22c6c3a98223095a13542dc4139891219044b3412f891206b450483cf103614bc4df826d11e2179c05d8a4703da07ea094c4e50d3d046e0bc89e6818b06b42d5409187ce089c2e4890d07ce021e2d78227010d022e1138821120e021e070828f063205ba03bc04d044a0f9c0458887010e0314048882300ee054c0d882fb137a20bc0eb4091810e08941f38887018a0a2404880768227066c23c81fd09be2212081c10304e61e6c49141038bda10ec45a40f386f611ec076c19b01fe24ea073c30f123e081a06cc5ad146502360a786bd0dae082c379408187ee10745134053884201ac06c80370b5a00cc02983e90fb217244168227064d014e040805301b200dc2d6808d09d2121c47485c7036e08a2046c06b01b200dc0298007010200cc19383db072617a42f68167052a298c0a683ff01da11dc5ad86b50c021c643ae86d10e062bb42da408180a60e4c03580d9006e16b40198839106a144c45b85ed0c4e0acc12a865b0f56102c44b808d14ba16ac5ad843f01ce22ac040870a81cf16b410e829d0fb5020623b80b701ce1f6c420808081cf11dc2d680b709ba131c040821d03e9020604086f9053222ec32386450cee18f435b81ef0bea128c07f894481031a4432388bb0de9014e03580d9006e16b401980811346014c41c8835116e17b431388970f3216ac1c8800b0b560e4445f87a11086112c47b81e880a7036401b89a3010216b4019805309d2039c3f7889706be17bc25985ab07fa22ba073c0d9006e014c27489a30b5a00cc07381b904b5039e06c808100a6039c004803709d216b45ad82ea81cf282420580af1285014e03580d900660c9c0358053002222dc2af40538102036401b85ad0066225c029800b07220ae2029c0d900a600dc0408033112e2b9408180150b5a124c45f89db06ea002405b80e709ba108c4488513069210fc225844d0e220c543fa801f169a0f342b783bf0a9e0a4407a85f5066a202a073c0d9006e00cc44b85ad092622fc00485e9069216b444889d908960482040c5e900d6036401b85ad06860204274854902ce17b2040c08105ae268422e408186c615cc56b80191346020206cc06d114902de25c8ac3160e01b60ec8033037617b41f38a9502f6061a034c1830251019e0168821022603cc03684bb005a0f841c185af00ce01ac375872d01ce0444104406780da044c07980b700d200b41f085af0fa613b42e4871f14de0e2c54181f906ea066c08d80671522160406c87d080cf0dd40fc84bb07162a0c0cd811b071a04bc18b820300ce11441e2412f86ea07e425d838b1506066c08d880703f6151c293411b823212ec45386710c76271a089c0f300d200b408987fe80d301a4016411380d6242c38140f3805a15e40798069031903ce07981dd070615e403684bb005a0f841c583750b5e26340888275037a22ac30085510e5504462e2827109dd03ce2bc8a8680db01b4079806b10e903ce036802d150e1d6c35840b78e5a17ec3c4406987c20e0c1c7821f00d101b6410802d87160e3c1c688070b520dd42d783dd005a1f8440b84dd0b9207e405b806b09d613b4541874302360c5c09c843f08a2007c03688ab01e603d40888013066604f4453857f0b3a18ec3408637141e1f2445c891b0dcd03ce455801f0716201c2d483750b4a23dc101857f114e1a0435b86910b3a283c323863711720a6415785f5022618a4079812f046904e603587e107ba0e0c1c5838f078a28ec062846f08e60dc42c586611061046e1c1838b071e006c227836f00de0f14239846b06ce0b3406f843d069e164205bc02d07ba16bc2e488170fc20e3c593862109de046c09c844f016d04e607188070b52169400f811d01e6090409c83bd11620af416485ec823704443cc882a81c7006c06d8451057901b60a182a504a62344125402d8b5e1f4c036844f08a200b41ee838b071e0e341ba85af01c601ac27584ed1506)) (q (ReplayFast.packedGroup 6 0x2b8c02c83e30bf618bc12e819d0042020c39384ed0b9607e43e481c701ea00d4042408380b217ec01083e30c5e1aa410681fd121e1bca010c059020e0f8c322862f0ba209740ce81bf1332022c43487c9038e03d401a89850d5202143b18083117222ec14c8021046902161f184ed02be167c2d087910f7d020e1c084850ede0d543bc40218c5e26640458869038e008405380f7006a03d435580fb0c120cdc20b862b0bca144c28e815102da05c40f0863d0d7217d41f8867108ee24741f189851332022c100808300f901660428059006e16b40df808f01be1d2427484870fb61f8407340df811e021402c80370c5e17e43a784eb0f4a1b1410686a8811f021402c80370bf218bc04780b590e613ac39f408f84ba06740fc8227043a1f240e386a901ea010405a86ca810b01642fd8721006e18bc12e819d099e2b243ad81f910ba1b0202cc5fb0d56174412e85df00b2021407880df0e4a1c842f284cf011e0a442438726810b0164317808503f208743e480f50d521ce405ac4e9090e20f43de80090999021602c80b501b21ce42fc8ac90d56174412e874f010a104c09b40b58c5e177c14b87a509d602d214bc74704ba067415640598bf618bc12e819d00b20a5c3a387630e4a0a74156c9250d910a763d284ed08ad0a5e02c85fb0c5e067414b87210e921d2c46484ed12a61bdc3d287e10d8a159c0ff86930f921d3407a8354852f0de42fc890908ee1cfc148c37908261ce4355825d0ba21794289862f0fca13b425884b305da03d41cd889d079a07e42e540598d56174412e85df05221d2c3b280590b2e04de2f2808f8a32148429186450c5e174412e819d121211fc23e849d011e04dc4a68618852317ec2e8825d033a11e433880f1010a1d1c317867501fe137c1cb81ca810b159c317825d033a06fc1bc83eb113a072c0fe820d006a1bdc04286c4851f2824596893108150a2620e809f089a216a13cc045075509ce004849703bd09c60b180b90029096e22080b484832a0c0198af6846f235c3a2421f8da21c0c140875c84170be40554109809a04220dec3d90f9606f4250420982261a02101c0450751052e387814a83ef03340024095835a02540a4861b0905077e285850f06c60cca0cac431029a065418d832683b710c40ca897108460d344dc41d987060f6445481d90755075e3ea84ce83ab0a8c1e5407f87c6172421884bf12e202241d7807f152906c61138828831b0dec0ff819b143905e61f18800827b13a448841118ba6154c5064109822204244cf83ab03aa0be41ed411183ae076c2d3859307b503063d387a2804f0e0c03d83dd0b5e009c10b83c908a2044403e80c1036104461c18027042e11444e1811100f60f742d78a0b111a29e423a8acd0279009e1ee838300f6020c01389c303be29e408885331415020e1c183dd1311009e2d787df01060e0c03d817905ba261c2788011098a009a0bcc5af07ba1f7c041838300f6128445684c50622009e52980270b55020e1c1807b07ba16bc3ef81790fd610bc277807d098a0c44560407d87060f742d7821707921144060830305fe0eaa03dc82110e9001e1ee85af000e1712033c0b9049d001e27485af07ba019c410807b078e0f2420d844f10260c5c004807d000e037422d8083096e1e7c0b185f1150d020e3f78a86800f020c23a80bb000e04462188a8680fb0dcc1a480130f3d01ee2d783dd0b92019c03e807b087e0af42398359042d01ee2d783dd0b9201ec02d890b104213a40888275150d04462d783dd0b9207e4385856f150e0f5c2eb8111168217d435c863d122e06320fac015151211ac1a283a680ff01fc22941ef8e6e1bd42ee8a7283db21a435d82050dad07ae33a879683d30f8c2e541df8b6e114447541d98696287a0e2c01106e20d2c38841bd8b5e0f6440041bb89be066c07f81c50c6618b4342879510fe17cc3d141b9889e114400f41b78b1e236c2bb41b1885e22a20d7c73d0a321ce20cbc1ab08b1032e0cb80cb0009065e01580cb014906562d0831c830f08742e5410787c61f2a04cc4b30f6204240838098830708640d585ad023e07c43e6807181a201c20bdc8e7001505e61f188010706282c3ce8711068a04f20bac3e7147905be1f4882c82bf13b42e24153896a0eaa045c3e30115053621883e30b4216220a2c8670ae1050e05c87928077068401d81c8827b0dcc1ac844f112504e602485aa822301ac0884079840a01e2054c049015102660248098823b113455c411583660ab2087c387129d015e49e805280930e1c02b400b8092002a04bc09700150116022800a814302840054027804e002a014c0290015015e1c4800a804b00940054007800e015a052c0070149001600280a480df00140374071800a01c206fc5390e4902d63b485f90ed902ae1dc881a80cb02d4055848280ab1494296852f137e01540878a8680ab019402a804f0a6226fc297852d0a4a144c54388171216037c10e83cd0562095454c87430bf21bac368874f0082183a032c0650a5a013c54180550a4a212c2ad8ae30dde1c1c2aa819b03fa04643d1863f0c7a1a1435c84c30bea0c1c549843f0ec2019c10b40658a4a14b402a811500ca04e414689bf01be0474298852f0a4a122454c84f505aa249c0cb89cb02ea2c542884139851a019429889bf0a5e14b4292811d1532) (q (ReplayFast.packedGroup 6 0x1e3a03ec07d037904ae23c820910fd049e0fd880c82430ccc28640ef82fa03ba074c0e9024904760278144823717fc38f41198b4a0ea2089c219000616142cd8a508027004c0c9814104e62c02053c003043a1fec15180a7095d042605b8a8308c223ea060ca0b018222a207ac003036103c6243812d0965036e10287a2818312f425a400d801a193a04fc4ab096901f61a5898700f9026600181ad029204e2026c3e7044a0132045c08b0649023e06084e08017002c1d4404d809a042419d8048811b007400c8120811719443c7408780061712042c0a1051d011e1c282f901562b1a00bc8fd15b61c12001c5ad00f2000c3108903114e02dc03585af002e011c2b382b30b46021420788b104fa17ac0b280f10dba066c34a86130e66049c11380e102ed02162d680790006188448188a700d602fc05b85af002e011c2b382b30b6217b452d862704aa1c2c45582990b3a29a431b843f046e1b744b789630d85000e2d780170566000c04380850e861b7402fc7350e6e046c361400380f216bc00b80470ace0acc2d885ad0b46021c042808b011a1b4c04d865f0fca000c3b2877f0d9a274c14080350e16099459e4003808e0214043808d0da616bc00b8567011616b42d8809b0cbe1f9433386430cd62a0c159808f1066046439b87430d86104c4e983f300be08141cd803903ca0b6c19c81a50005023e0238085010e023436985af002e159c04585b10136199c32182b30d86046402f8205011e0794150829f0b3206940d389bb076d02362d787348117005c2d78a930e69021603c85b10109021e0238732810b0fa40434079852e21d2023c047052e021436e85af0566005c03c808d008e01ac3a1808b09da07a40fc8a830b5a066c3d1863b0c7a008435c870b01321cd439b82e309ad022e2d782b3002e0214046804705321c2c04c84a700d62a0c04587350e7a1654240859c8117021436e8643008e16c4045808d00f213b40f481f9056616bc39a86c300be0df204cc085008e01e427680170b5a05c402a83550d320472046c5ad0e75021603c804707c616842cf879d056901e62d6873b008e01e437d801700d62a0c1f182b30b5e168c04286790446137408c808d167a074c07a81570e6a1ce4361859508f2081404c812b03160b4416c828d018e0abc4fc82510e1502662d78735002e0acc2d885a30c4a188c0f787950e16217c047408d87c616843ce8047002e16bc3e18277026e07d404f80db05962cac22a4085852e011a03cc04700d616c403c808b0a3501e62d6873b008e01ac00b8a83056616c403c8085057602641bd86dd10d21b0c0cd805f0e7211e42ce864302320792042c04700f201ac44d85b1011a0214544840f008e01ac00b8a83056616b42d1811301321b6c360844106f6066c50e8691051a15bc33683f512f5044e035854b0526044a03cc5af0eae1b8436382b303fe11e42d7806b0ec2046407f84df00f206ec2f08826810b011c1f182b30b5e16c42d685a1074e0bb4042813b0eb21d5c39186e101161b1c08c80ff09be01e44aa413b8b62011c042813b01161c7a09dc5a107c60ea44ab8047006a021404c86dd06f616b439d85b110d20acc0cd801700d62a0c09d805f0d9603fc23c880882770acc0cd801700d62a0c09d859d08f21ce209dc2b30336168c31b8643038e078c48b8255051a0934385409987c6005c15985af0b6216b42d087630eca1c94371808b10d215b408c8098822717ec3bf87770eda1bbc23c837b033626cc3fb408580d608d2023c047010a2a1a04fc5a11512109c00a4085810a0f8c2d0868f03b610c42f485ed02860652042c3e30b42021434784310a5610142f44085950e011e0a68b26805f096c4c84017802e011c2d785ad005e0214593409982260f4200bc5af0b5a0a7400b408f80be08140f3401780a602dc2d785ad005e16c42d185a1011e026454382c507ee0f8c1d282ed158e08b404f896904c6100c21f844b003e005c2df81c509b204ec0c7815b04da15d4289887105ce2c2a0adc0510b9607440e78168802f228400b40998b5e16b401785a101320e9c1d48ac702b60144345415b8b5e16b401785a101320e9c1d483a5158e16c40ad816511be022c4ab40998b5e16b41f1802e811f014c2d785ad005e0b141fb83e305fa2b1c345808f015a1514543408f815a168408787bb07860092023c5af0b5a00bc1f183f7053a167c0ae804705fa043c17d835501321a64047415d855a16bc2d6802f07ee0a742d083e30b3e1a8c4b4879d16a22a44479411d8b3e12c417d82f9011e12cc1f185af0b5a168c2d081b5023a2a243dd83a915a602cc158411d8b6216b42d1816302ba160c12582a5036d023e2d785ad0b42167c0ef850b053a2a4404783c302390ab62d882ac856b13b42a287b0856716c437a42b1888a115423742ad87d2021c14b429d883a00ba14bc06b0a350a46272873884f725e41a08272846b17ec3a1420195122232038c7cd1032242c03841fd8a220d8440641e184f60ac440e817785b20584158402787b21f2c013417189120154177858d06de0a14284416d963e1cd20a8c41911fd04de217899281ef06ac13d89fa81e309ec46940df89ca16f2053c8d5019502761f183aa811f02742268406810b040c45240838bee00843a040598b1a163c26984d106de05dc52081228043) (ReplayFast.packedGroup 6 0xcfc1d64059809e000c1c282890f5a016c15b805902fe0984136832b07d9016e1c2894b0e120cbc2128a8f081a2a640a087af04a2169c34d405980060e143d6804f083a102c198805307c6018a02bc0bd0515013e027802c80a701241f38202809f00fc4cc88a0808f041c543403f801a1d0c00c8732807b125c522403b835a206a01cc0c305a900de27a84c9019e02bc00240238f5e11c2005c0490015008603e80c0801b177c01640018002003200ec3e3000610741fb8385008e043c43b80a0803317ec38f80571186008402c83e900ae006402785f90bbe0e541208003006e1cdc00e86dd04461f5426e80230d861cfc42286f51592110406b873b145e198a011c04f003217e43c08ac90071007601086dd043a01641f48057009e0e5400181ab15c600f400e82a912b2008c0cb4037872a00dc01d821d016900ee1ca80330e1600dc39a803f0aca1aec36b88ab03da0a6450e402180b20fa402b8019009e17e42ef839504821cfc46187350076104c2f18737006e00cc2758ac90e161f6c0fc802100b618ec3658b5d0df900ee1ca805700b20fa402788c30bf21cfc1e68019035e177c120803b0d5e179412e870b00661cdc029819b0382070c37a8569043a1f6c32c8ac909ba184439d87c50e71014e1ca85df0482006402781af00ae01641f488c300761abc2f2825d0e1600cc39b85f90e7e017410e8ac9114e014c39d405d80be1bd202dc19d00ba207a01dc6570e6a00ec4d686ca80b3006402781af0bbe0e541208003100201b439b805b114e098c36e881700b1016e2fc805a80db17e439f83950f9600da02bc5f9072a0f7402b803700b71f2c39f4057938a1b7439b837907ba006402781af0bf2177c1ca824100ae1cfc27587a5030e01b439c86f503361874316805b0d8501b602780190e72017623d873c80b31ce41bc80ed0de9015e4538737072a090439d80530336270c37a405386f2187433988270e71013e00c85f9072a000c02783dd02be17242e287d9099e02fc3c084f3043a088c26e803709021c0c375873710fe066c1bc86930d01013e2fd871f072a000c02780370e6e2b8c0af8a4d12a60f341f4873506ee110404d865f0fca014c4e9404f89d2015c03040198bf2000c00c804f1142293439f404f803217e402784ed0e7d013e00c804f00aa0e54244895e809f0e5400c804f0bf6177c27480d90fb207e41e683e907ba015c03082ab09d212240018229040e06cc40d811f0151015e001858503ad006627b85f9003200e401fc5850e7d00e639c8395006e1cdc20988a1138a0ddc00187d509ba20041e6822302de177c12086c30e76211401c86730cf6015c30981508073110423c84130bbe03f417880570ca615a41cd8035007200fc30180e5042a1a9404d81990cc9015e22084790cfe2094334837f022e0c2c02e83f30612022a00cc5fb003203d438f40198dba177c2fc873f00320e5439d85fb04821ce41ca80370e6e0de423c86c30e3e083407f80570fe6220202bc037033206740cd870b00ae1bd200ccac90bf21cfc450821d091e0e5400185df0ac213ac3aa852909a203bc00c8a7d0f6900662b0848f043a00cc00c403d800605bc2c28113035603a43e68071004500ee32b863101fe1b0c020820d074203e40e6803b007a097c3014019800613ac3e583dd00da2b2426884d300b22254039800905ca048c00c8535149e0604231840880e70f741dd83151556095c03982c7059a0564238406d891e15843aa892f02aa24fc53287b480c7000c4304061890e13a43f087db00c1016e07f87e680af000c10e82a3014e07cc0f882690196132408a8124801b003417940538dba0104361404f806e121c019804f023a2c5409e402d8e8604ec3a18057005a075438f402d81d61bd4253845f01d6014c0358003005a07e40a785c904d6296c2328176805b01b4001807f00b600b42b3405b81d61b740758275000601fc23080b700c601ac02d873f09c61cf202dc06d0e6e09d4029805b005a1d5a031c7490e4201ec36f405b8e4e1b2c52d840f0cb900b60358461017e02dc13a80eb00a6000c3e983dd005a13bc2e482290796038c14682a502e60f740018217079210fc02d888b0be9018600184e90fba039a02bc7430e3e015c310873880af015c39b89030e16000c0318179100227142b3808915020182044c003138a1f5440082230936014c03580f709de07840c18465021a0a0a030c735079a01ac05f870b0bae014c220827f043e11ec28a86710c1629a435b868d04620184361406380a6000c044870b00c61cca03dc9030e9a01ac271874e80c7015c39b837900d6240c2eb873f0dba1cf40ce84e280c3175c27c84fb06420c8c18f8133026a04c4030861d0ca6018c30384150739018e2eb829b0f1e110c53440618bae06a411986050bea110c3c7405380d6000c1f4816f00f6242c39f85c903f2089c047813700a61cdc084813b0de61b6c391819b01fe0dec22084e30e56130423082550e1615bc44e862d0d661e5430e85f5109e15642ab806300c204b2029c00307d21724113816f00d61084029806d10da17a4457879301ba11bc23a844b06e504ee03586010e7d023e00183e90b92089c0fc890b00d61cfc13a87d902961c2c2b78601011d04de00183e90b92089c0358878811f1cac39686f30e52068c047412d9282)))) (q (q (ReplayFast.packedGroup 6 0x1d2c390864d138a1a040f586de801b0024035874311420024003800b009e208401040098012133c016400987ba00343a18019117a001c0028743017e002c02786f500060e0c3ee8179099613742ad85f902561dca003c007000600b41ee801902be2322003c00f0012122c17c8011009a001c493401187b2003c1c182f9075622b42458003147a03ac15a8179150d003e005804f003a003c03b801100de006c0698317135100461ec83830025003e00e83d90016013c00784a1096a027c037400f803a123400781050b8204fc008800b009e01a412781670966001e2768006801f003c1c183d90f75003e1c1801d0016013c1ec800f115a12d404f806f0096080200ec383003a2d0c1ec83ab0772000c4d587de803b0f641c1800b0027000c234401187b20e0c0058011004a00ac0a940118706000c43b400b801600442898013007e13a4001804f027a0be43ef848701e2081c04681228027004c0088513000a06bc2f5874280270044289803f000a004c0d787430fda2a52009c0110a26002c01f8003090e13a409e84b305f60be4138816302162a6454a80f100ae22a2008c03f020e000c03f800b00220184543401180221cdc002803f020e00b400580b7009e1bd4013801309ba17e422387810dd603cc3b94013807e0f8c0434011807e041c001807f000a0e1420e83f7003a119c59680850932112c24882dd00a20612005c03f000605e40758046800b00b400c87330026002c02484c9070a13d405780050186014c01b82208017002c009804f00061eb4008801f077202ac59a80250a0a092c0118a8904ce0c04022402380061eb400f8011004a00a459a401f8022004c00188e5092a0924011850f05be007c4f88862803f004400188e504921254011850f05be06b41f1801f0755008e008800311ca08fc1248013004627c41a787930c3e00540b0802f150e0b1401c80a4805f004c008800311ca092401189f1035a1e4c30f8a3d01222a1a011c00311ca06b40088023075a0e9c056817480470bd417c80230f26187c1f183a9000623940d680311479008e0058011001e024c54881030a990046001800b0026013c01d88e5035a004427f824f02ce09643cd802305ea0be400a81890a9a02e42bd83a9050e171a011c3ad074e02e40ba40118006004c005803b11ca0044011809d05ea00bc00a40238006004c005803b002223940d6801f947a000c48380788023004c0058011007a02e405d80b3049e051c01183a300aa007c55b800301921f7202ac36906ba11b201ec3e30f2100ee1dc8883166900be2d383b905be2cda011c3e31159002e00581030a35002e011800b077206b4009854702820124426800307c62a243ee8907074e0ea451e87b90f1a161c4f2400b8006004c2a3804911ca04e440d802f049a00f41f1800b074e287c02a853b00762b3202ac00300fd00f60118141151100ee00182c90b9100be01181411512000c009854702722394012802987c60462011c0130a8e000c011802911ca009412940298052008c00985470092169c0d683b90a220b7c1d383e7147a255c03340298046004c00189f1005e005401481670f26187c125824f035a255c018c907150d00a62a388150a1609b454a8a990b4e125401284da804700a4011802f869e0d042864023802600a44f885470092008c4268a99049620541f183b90c3e1ee41d540298026151c0248003075a082c11c40238026151c0248003002a008c59a816b01461ee404e4023802600541808547009e125424480448027013c0018023048a091c06688e5005201240508025012e206c0098951006200bc3c9843903f60482018c239075900be009804f0046091c001824511ca00a402480a1004a025c0668951150e187c28681fb06660a141a083ac8027000c0118245005204e423b88e50142012440d809700560094123823d009e1bd4426894b167a00bc593861f0472004c286841f075900be4268a830e6e0a342a787af0ac61f040178991099617d41bd822a8053000c011824511ca091c3d68497070a07dc00881df005221344a5803101aa15ac02a88ec8063000c3d68029070a008c0fb8245129602c4032849711ca091c01881fd06ae0172014c023048e000c3d68385048a239424b80cd009e254409340238006016401d87ad092e05242418053004609cc4bc803d15ea204419e87af003e031c02e402380b200ec24180530292125c014826915320b0430d8349004500a601d84830f3600a43bd80650a7601640298149092e002402781fb0666203409780d506e60172029c14904b209ea01dc1030e8600ec450404580920f8c031805312fa09e201dc003008a00ec15f8974808b252c00188e5092a0cb412185110f5e0d741f182c28077013c37a8059109a0a9c4a580490052000c1dc80ab166a094423b848f028214042838505007610a404881d900e900ee5418737051a2cfc5a18045002a00ec1ad8a8900060d441d18af280771f0401d84cb059e06344c8403b86da0daa014c003035a239401d8265167a120c014817a807701640758003009e00ec2d280490132120c136826f012a1ebc4a880c700b609ec4bc833d00bb0f8c236405b8c3e2a1a01dc003035a239402787ad018a00ec0bd842901a2016c4a8805d028208ec4f0405d84c214341a9826c80b7141c130826d0682) (ReplayFast.packedGroup 4 0x196c00e8784803303fc2ec837908f616f409486a1033e068433a87e5020212943018379082a010a00ac01b0032005200fc5eb0bd2006432d401d803a2b442058736803b100c39b401b885a1cda00cc42b0e6d005e1c287368027046c00540038006005a008c0030d05003e0018782801b000c3c3400b80061d02004c0030ebd001e00186ec800b1dd4001c03f000e1cd403c80050e16000c0168999138a241c37a88ab0dba1b0c14c80830c76036c2fc873b020e1cfa003c079000a1c2c001802d1332241c0bc83e30dea172436188ab0dba0a640fc8083143500160068009037e001401f83e3000e02044c240078006002c0168009007e1f7426e804f000e001405b86f50e6e003c3ac837b0022229c0d780ed0edd0046005800f000600b401f87dd0bbe13b42ad400f8e6e000c0168009007e1f7426e83e3000e001402786f5001e0dd41bd83b102561d5c2768446801f000c0058009007e1f7426e804f0dea066c00280b7001e229c30586850c9a1cf2007c003005a00fc3ee85df16510036004802d0032002c450804f0dea066c0038005016e000c48387a50066159c57588d90e961374306400980f21b740168019000605e43994007801201ac3a18019000e002c006874b0e92137c004806b0e8617ec00c800b000a013c37a800d0e9a)) (q (ReplayFast.packedGroup 3 0x38400883cd0dba006437b821b0322139c23781b902d9006600f819d0e15004623d84e50026038406f86a10cea18bc36e80ff0032129425186f70e1a086c0ce84e7003900061098a0300021dc43a686e90e2e1b3c27283d501fe06742de87a91101000650182130baa000436286bb0d961afc0ce801e8003280c10980110dca1d243898291033a01041ea8379042216f420a84110d421f943178485073e24b40e4800101f5004610980110dba139400c8732803f0de407f84e508f60e6400c40158026007c29f8805002a20da00ec513093e21ec2f8401b8bfa1cfa00bc0130862296c4268017003e18844b88167052a) (q (ReplayFast.packedGroup 2 0x3c38580ff033a004400680171306138c339867d06f61acc34486370012223405f8111006a1edc1f781cb045e17d2008c8590025000e009800110b2006a000c0010036002a000c0131206002c00a87391406000439e81dd1156000c2ea86dd003e1cca000c73914061cf400085d50022083c36e40118026) (ReplayFast.packedGroup 1 0xb1642004c310800b000219bc00d400180260004218884d14b62c1c0018007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2177411 : (runProg 6 (evenMask 217) (s2177411,get4 s2177411 0) p2177411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h36 h58 h59 h63 h64 h84 h100 h112 h122 h125 h127
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u20 := (R (R (R Z4036 u36 36) u84 84) u100 100)
  have u68 := (R (R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84) u100 100)
  have good : Claims4 f s2177411 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u20 Z1380 20),Z2320,(R u64 (R u63 Z3273 63) 64)⟩,⟨Z569,Z1525,(R u57 Z2499 57),Z3786⟩,⟨Z863,(R (R Z1743 u66 66) u100 100),Z2733,Z4072⟩,⟨(R u71 Z1152 71),(R u57 Z2081 57),Z2891,Z4158⟩⟩,⟨⟨(R u1 Z373 1),Z1413,(R u112 Z2358 112),Z3384⟩,⟨Z625,(R u63 Z1553 63),(R Z2562 u58 58),Z3859⟩,⟨Z942,Z1866,Z2770,Z4091⟩,⟨(R u57 Z1226 57),(R Z2142 u58 58),(R u121 Z2937 121),(R u57 Z1226 57)⟩⟩,⟨⟨Z437,Z1462,(R u63 Z2394 63),Z3578⟩,⟨(R u7 Z703 7),Z1616,(R Z2618 u59 59),Z4019⟩,⟨Z1039,(R u70 Z1940 70),Z2796,(R (R Z4110 u36 36) u100 100)⟩,⟨Z1274,Z2211,Z3087,Z1274⟩⟩,⟨⟨Z490,Z1500,(R u112 Z2470 112),Z3719⟩,⟨(R u112 Z784 112),(R u65 Z1675 65),(R u20 Z2654 20),Z4053⟩,⟨(R u70 Z1099 70),(R u71 Z1999 71),Z2833,Z4130⟩,⟨(R Z1344 u59 59),Z2259,(R u64 Z3173 64),(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u20 Z1386 20),(R Z2326 u125 125),Z3321⟩,⟨(R Z578 u68 68),Z1530,(R u121 Z2519 121),Z3801⟩,⟨Z889,Z1760,(R Z2747 u125 125),Z4077⟩,⟨Z1158,(R u121 Z2100 121),Z2901,Z4163⟩⟩,⟨⟨(R u65 Z403 65),(R Z1422 u84 84),Z2362,Z3517⟩,⟨(R u6 Z650 6),Z1565,Z2573,Z3868⟩,⟨(R (R Z949 u67 67) u84 84),Z1883,Z2782,Z4096⟩,⟨(R u57 Z1235 57),(R Z2166 u122 122),(R u121 Z2944 121),(R u57 Z1235 57)⟩⟩,⟨⟨Z457,Z1471,(R u112 Z2409 112),Z3598⟩,⟨(R u71 Z721 71),Z1625,Z2625,Z4023⟩,⟨Z1048,(R u70 Z1947 70),Z2802,Z4116⟩,⟨(R Z1293 u58 58),Z2220,(R (R Z3101 u122 122) u128 128),(R Z1293 u58 58)⟩⟩,⟨⟨Z510,Z1510,(R u112 Z2479 112),Z3733⟩,⟨(R u65 Z821 65),(R u65 Z1684 65),Z2675,Z4058⟩,⟨Z1105,(R u71 Z2004 71),Z2839,Z4136⟩,⟨(R Z1348 u59 59),(R u112 Z2268 112),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z1348 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1391,Z2334,Z3335⟩,⟨Z599,(R u63 Z1538 63),(R u121 Z2528 121),Z3833⟩,⟨(R (R Z897 u66 66) u84 84),Z1786,(R Z2752 u125 125),Z4081⟩,⟨Z1198,(R u121 Z2107 121),(R Z2909 u128 128),Z1198⟩⟩,⟨⟨(R u65 Z412 65),Z1433,(R u112 Z2367 112),Z3566⟩,⟨(R u70 Z668 70),(R Z1582 u127 127),(R Z2588 u122 122),Z3877⟩,⟨Z1013,Z1895,Z2786,Z4100⟩,⟨(R u121 Z1252 121),Z2170,(R u121 Z3029 121),(R u121 Z1252 121)⟩⟩,⟨⟨(R Z468 u66 66),(R Z1479 u125 125),(R u112 Z2415 112),Z3663⟩,⟨(R u71 Z729 71),(R Z1635 u128 128),Z2641,Z4028⟩,⟨(R u6 Z1063 6),Z1952,Z2807,Z4120⟩,⟨Z1309,Z2227,(R u57 Z3112 57),Z1309⟩⟩,⟨⟨(R Z522 u67 67),Z1514,(R (R u112 Z2485 112) u128 128),Z3763⟩,⟨(R u65 Z832 65),Z1710,(R (R Z2697 u84 84) u100 100),Z4063⟩,⟨(R u7 Z1126 7),(R u112 Z2051 112),(R Z2854 u127 127),Z4148⟩,⟨Z1370,Z2289,(R (R Z3210 u122 122) u128 128),Z1370⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1405,Z2346,Z3372⟩,⟨Z613,(R u63 Z1547 63),Z2537,Z3840⟩,⟨(R u20 Z907 20),(R (R Z1796 u67 67) u100 100),Z2758,Z4086⟩,⟨Z1216,Z2132,(R u57 Z2927 57),Z1216⟩⟩,⟨⟨Z425,Z1453,Z2372,Z3572⟩,⟨(R u70 Z676 70),(R Z1586 u127 127),(R Z2593 u122 122),Z3883⟩,⟨Z1031,(R u6 Z1912 6),Z2791,(R (R Z4106 u36 36) u100 100)⟩,⟨(R u121 Z1260 121),(R Z2195 u59 59),(R Z3050 u127 127),(R u121 Z1260 121)⟩⟩,⟨⟨(R Z473 u66 66),Z1486,(R u112 Z2463 112),Z3712⟩,⟨(R u112 Z772 112),(R Z1639 u128 128),Z2645,Z4049⟩,⟨(R u70 Z1091 70),(R u71 Z1991 71),(R u63 Z2815 63),Z4126⟩,⟨(R Z1320 u122 122),Z2252,(R u57 Z3122 57),(R Z1320 u122 122)⟩⟩,⟨⟨Z529,Z1519,(R u57 Z2490 57),Z3780⟩,⟨Z854,Z1727,Z2721,Z4067⟩,⟨(R u71 Z1144 71),(R u57 Z2070 57),Z2859,Z4153⟩,⟨Z1375,Z2306,(R u64 (R u63 Z3266 63) 64),Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1381,(R Z2323 u125 125),Z3317⟩,⟨(R Z575 u68 68),Z1526,(R u57 Z2502 57),Z3787⟩,⟨Z876,(R Z1744 u66 66),Z2736,Z4073⟩,⟨(R u71 Z1153 71),(R u121 Z2093 121),Z2892,Z4159⟩⟩,⟨⟨(R u65 Z396 65),Z1414,(R u112 Z2359 112),Z3508⟩,⟨(R Z627 u69 69),Z1561,(R Z2563 u58 58),Z3861⟩,⟨(R (R Z945 u67 67) u84 84),Z1869,Z2771,Z4092⟩,⟨(R u57 Z1229 57),Z2158,(R u121 Z2938 121),(R u57 Z1229 57)⟩⟩,⟨⟨Z440,Z1465,(R u63 Z2398 63),Z3579⟩,⟨(R u71 Z714 71),Z1619,(R Z2619 u59 59),(R (R Z4020 u36 36) u100 100)⟩,⟨Z1041,(R u70 Z1941 70),Z2797,(R (R Z4111 u36 36) u100 100)⟩,⟨Z1275,Z2217,Z3098,Z1275⟩⟩,⟨⟨Z493,Z1505,(R u112 Z2472 112),Z3721⟩,⟨(R Z786 u72 72),(R u65 Z1676 65),(R u20 Z2660 20),Z4054⟩,⟨(R u70 Z1100 70),(R u71 Z2000 71),Z2835,Z4133⟩,⟨(R Z1345 u59 59),(R u112 Z2261 112),(R u64 Z3174 64),(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1387,(R Z2327 u125 125),Z3327⟩,⟨(R Z579 u68 68),Z1533,(R u121 Z2522 121),Z3805⟩,⟨(R (R Z892 u66 66) u84 84),Z1763,(R Z2748 u125 125),(R (R Z4078 u36 36) u100 100)⟩,⟨Z1163,(R u121 Z2102 121),Z2904,Z4165⟩⟩,⟨⟨(R u65 Z405 65),(R Z1425 u84 84),Z2363,Z3521⟩,⟨(R u70 Z661 70),Z1566,Z2579,Z3874⟩,⟨(R u20 Z973 20),Z1886,Z2783,Z4097⟩,⟨(R u121 Z1246 121),(R Z2167 u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u121 Z1246 121)⟩⟩,⟨⟨Z460,(R Z1476 u125 125),(R u112 Z2410 112),Z3613⟩,⟨(R u71 Z723 71),Z1627,Z2627,Z4025⟩,⟨(R Z1051 u69 69),(R u70 Z1949 70),Z2804,Z4117⟩,⟨(R Z1294 u58 58),Z2221,(R (R Z3104 u122 122) u128 128),(R Z1294 u58 58)⟩⟩,⟨⟨Z516,Z1511,(R (R u112 Z2482 112) u128 128),Z3735⟩,⟨(R u65 Z824 65),Z1687,Z2678,Z4059⟩,⟨(R u7 Z1120 7),Z2005,Z2844,Z4137⟩,⟨Z1354,(R Z2273 u100 100),(R (R (R Z3206 u122 122) u125 125) u128 128),Z1354⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u20 Z1395 20),Z2335,Z3337⟩,⟨Z609,(R u63 Z1541 63),(R u121 Z2529 121),Z3835⟩,⟨Z898,Z1789,Z2753,Z4083⟩,⟨Z1204,(R u121 Z2109 121),(R Z2910 u128 128),Z1204⟩⟩,⟨⟨Z417,Z1439,(R u112 Z2368 112),Z3568⟩,⟨(R u70 Z670 70),(R Z1583 u127 127),(R Z2589 u122 122),Z3880⟩,⟨Z1019,(R Z1900 u69 69),Z2787,(R (R Z4102 u36 36) u100 100)⟩,⟨(R u121 Z1255 121),(R Z2191 u59 59),(R u121 Z3039 121),(R u121 Z1255 121)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1480 u125 125),Z2419,Z3707⟩,⟨(R u71 Z730 71),(R Z1636 u128 128),Z2642,Z4029⟩,⟨(R u6 Z1071 6),(R u7 Z1977 7),(R u63 Z2808 63),Z4121⟩,⟨(R Z1317 u122 122),Z2233,(R u63 (R u57 Z3116 57) 63),(R Z1317 u122 122)⟩⟩,⟨⟨(R Z524 u67 67),Z1516,(R (R u112 Z2486 112) u128 128),Z3775⟩,⟨Z840,(R (R Z1716 u2 2) u36 36),(R (R Z2698 u84 84) u100 100),Z4064⟩,⟨(R u7 Z1129 7),(R (R Z2060 u72 72) u100 100),(R Z2856 u127 127),Z4149⟩,⟨Z1371,Z2297,(R u64 (R u63 Z3220 63) 64),Z1371⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1407,(R Z2353 u48 48),Z3373⟩,⟨Z616,(R u63 Z1549 63),Z2541,Z3841⟩,⟨Z935,(R (R Z1797 u67 67) u100 100),Z2760,Z4087⟩,⟨(R u57 Z1220 57),(R Z2138 u58 58),(R u57 Z2928 57),(R u57 Z1220 57)⟩⟩,⟨⟨Z431,Z1456,Z2374,Z3574⟩,⟨(R u70 Z677 70),Z1587,Z2594,Z4016⟩,⟨Z1032,(R u6 Z1923 6),Z2792,(R (R Z4107 u36 36) u100 100)⟩,⟨(R u121 Z1261 121),Z2201,Z3052,(R u121 Z1261 121)⟩⟩,⟨⟨Z474,Z1487,(R u112 Z2465 112),Z3713⟩,⟨(R u112 Z775 112),(R u1 Z1647 1),Z2646,Z4050⟩,⟨(R u70 Z1093 70),(R u71 Z1993 71),(R u63 Z2817 63),Z4127⟩,⟨(R Z1321 u122 122),Z2253,(R u57 Z3123 57),(R Z1321 u122 122)⟩⟩,⟨⟨Z556,Z1520,(R u57 Z2493 57),Z3782⟩,⟨(R u20 Z856 20),Z1736,Z2722,Z4068⟩,⟨(R u71 Z1146 71),(R u57 Z2076 57),Z2886,Z4154⟩,⟨Z1376,Z2313,(R u64 (R u63 Z3268 63) 64),Z1376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u20 Z1383 20),Z2324,Z3319⟩,⟨Z576,Z1528,(R u57 Z2505 57),Z3789⟩,⟨Z878,(R (R Z1745 u66 66) u100 100),Z2739,Z4074⟩,⟨(R u71 Z1155 71),(R u121 Z2096 121),Z2897,Z4160⟩⟩,⟨⟨(R u65 Z399 65),Z1417,Z2360,Z3509⟩,⟨(R Z628 u69 69),Z1562,(R Z2565 u58 58),Z3863⟩,⟨(R (R Z947 u67 67) u84 84),(R Z1875 u5 5),Z2780,Z4093⟩,⟨(R u57 Z1231 57),Z2161,(R u121 Z2942 121),(R u57 Z1231 57)⟩⟩,⟨⟨Z451,Z1466,(R u63 Z2399 63),Z3591⟩,⟨(R u71 Z717 71),Z1621,Z2623,Z4021⟩,⟨Z1043,(R u70 Z1944 70),Z2800,Z4113⟩,⟨(R Z1291 u58 58),Z2218,(R (R Z3099 u122 122) u128 128),(R Z1291 u58 58)⟩⟩,⟨⟨Z503,Z1508,(R u112 Z2474 112),Z3722⟩,⟨Z792,(R u65 Z1679 65),(R u20 Z2662 20),Z4056⟩,⟨(R u70 Z1102 70),(R u71 Z2002 71),Z2836,Z4134⟩,⟨(R Z1346 u59 59),(R u112 Z2262 112),(R Z3183 u58 58),(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u20 Z1389 20),(R Z2328 u125 125),Z3331⟩,⟨Z580,Z1534,(R u121 Z2523 121),Z3806⟩,⟨(R (R Z894 u66 66) u84 84),Z1783,(R Z2750 u125 125),Z4079⟩,⟨Z1191,(R u121 Z2104 121),(R Z2906 u128 128),Z1191⟩⟩,⟨⟨(R u65 Z409 65),Z1428,Z2365,Z3563⟩,⟨(R u70 Z664 70),Z1571,Z2580,Z3875⟩,⟨(R u20 Z975 20),Z1890,Z2784,Z4098⟩,⟨(R u121 Z1249 121),(R Z2168 u122 122),(R u121 Z3027 121),(R u121 Z1249 121)⟩⟩,⟨⟨Z463,(R Z1477 u125 125),(R u112 Z2412 112),Z3620⟩,⟨(R u71 Z726 71),Z1630,Z2629,Z4026⟩,⟨(R Z1053 u69 69),(R u70 Z1950 70),Z2805,Z4118⟩,⟨(R Z1295 u58 58),Z2223,(R u63 (R u57 Z3106 57) 63),(R Z1295 u58 58)⟩⟩,⟨⟨Z519,Z1512,(R u112 Z2483 112),Z3737⟩,⟨(R u65 Z828 65),Z1693,Z2684,Z4060⟩,⟨(R u7 Z1122 7),Z2040,Z2845,Z4138⟩,⟨Z1355,Z2276,(R (R (R Z3207 u122 122) u125 125) u128 128),Z1355⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1402,Z2336,Z3339⟩,⟨Z610,Z1545,(R u121 Z2531 121),Z3837⟩,⟨(R u20 Z902 20),(R (R Z1794 u67 67) u100 100),Z2754,Z4084⟩,⟨(R (R Z1210 u72 72) u84 84),Z2117,(R Z2911 u128 128),(R (R Z1210 u72 72) u84 84)⟩⟩,⟨⟨Z421,Z1450,(R u112 Z2369 112),Z3569⟩,⟨(R u70 Z673 70),(R Z1584 u127 127),(R Z2591 u122 122),Z3881⟩,⟨Z1022,(R Z1901 u69 69),Z2788,(R (R Z4103 u36 36) u100 100)⟩,⟨(R u121 Z1257 121),(R Z2193 u59 59),(R u121 Z3040 121),(R u121 Z1257 121)⟩⟩,⟨⟨(R Z471 u66 66),Z1481,(R Z2434 u127 127),Z3708⟩,⟨(R u71 Z732 71),(R Z1637 u128 128),Z2643,Z4030⟩,⟨(R u70 Z1086 70),(R u7 Z1978 7),(R u63 Z2811 63),Z4123⟩,⟨(R Z1318 u122 122),Z2239,(R u63 (R u57 Z3117 57) 63),(R Z1318 u122 122)⟩⟩,⟨⟨(R Z525 u67 67),Z1517,(R (R u112 Z2487 112) u128 128),Z3776⟩,⟨Z845,Z1724,(R (R Z2699 u84 84) u100 100),(R (R Z4065 u36 36) u100 100)⟩,⟨(R u71 Z1139 71),Z2064,(R Z2857 u127 127),Z4150⟩,⟨Z1372,Z2299,(R u63 (R Z3237 u59 59) 63),Z1372⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1408,(R u112 Z2356 112),Z3380⟩,⟨Z619,(R u63 Z1550 63),Z2548,Z3854⟩,⟨Z937,Z1852,Z2761,Z4088⟩,⟨(R u57 Z1223 57),(R Z2140 u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u57 Z1223 57)⟩⟩,⟨⟨Z433,Z1457,Z2380,Z3575⟩,⟨(R u70 Z679 70),Z1589,(R Z2615 u59 59),Z4017⟩,⟨Z1034,(R u70 Z1935 70),Z2793,(R (R Z4108 u36 36) u100 100)⟩,⟨Z1263,Z2207,(R (R Z3076 u58 58) u59 59),Z1263⟩⟩,⟨⟨Z481,Z1488,(R u112 Z2466 112),Z3716⟩,⟨(R u112 Z778 112),(R u65 Z1670 65),Z2647,(R (R Z4051 u36 36) u100 100)⟩,⟨(R u70 Z1095 70),(R u71 Z1994 71),(R u63 Z2823 63),Z4128⟩,⟨Z1322,(R u112 Z2255 112),(R u57 Z3124 57),Z1322⟩⟩,⟨⟨Z559,Z1522,(R u57 Z2496 57),Z3783⟩,⟨(R u20 Z858 20),(R (R Z1741 u66 66) u100 100),Z2729,Z4070⟩,⟨(R u71 Z1148 71),(R u57 Z2078 57),Z2888,Z4155⟩,⟨(R u20 Z1377 20),Z2315,(R u64 (R u63 Z3269 63) 64),(R u20 Z1377 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u20 Z1384 20),(R Z2325 u125 125),Z3320⟩,⟨(R Z577 u68 68),Z1529,(R u121 Z2516 121),Z3792⟩,⟨Z880,Z1746,Z2745,Z4075⟩,⟨(R u71 Z1156 71),(R u121 Z2098 121),Z2898,Z4162⟩⟩,⟨⟨(R u65 Z402 65),Z1420,Z2361,Z3515⟩,⟨(R u6 Z638 6),Z1563,Z2570,Z3866⟩,⟨(R (R Z948 u67 67) u84 84),Z1880,Z2781,Z4095⟩,⟨(R u57 Z1232 57),(R Z2164 u122 122),(R u121 Z2943 121),(R u57 Z1232 57)⟩⟩,⟨⟨Z454,Z1468,(R u63 Z2401 63),Z3593⟩,⟨(R u71 Z720 71),Z1624,Z2624,Z4022⟩,⟨Z1045,(R u70 Z1946 70),Z2801,Z4114⟩,⟨(R Z1292 u58 58),Z2219,(R (R Z3100 u122 122) u128 128),(R Z1292 u58 58)⟩⟩,⟨⟨Z507,Z1509,(R u112 Z2476 112),Z3724⟩,⟨(R u1 Z798 1),(R u65 Z1682 65),Z2674,Z4057⟩,⟨(R u70 Z1103 70),(R u71 Z2003 71),Z2838,Z4135⟩,⟨(R Z1347 u59 59),Z2265,Z3204,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u20 Z1390 20),Z2329,Z3333⟩,⟨Z590,Z1535,(R u121 Z2525 121),Z3830⟩,⟨(R (R Z895 u66 66) u84 84),Z1784,(R Z2751 u125 125),Z4080⟩,⟨Z1193,(R u121 Z2106 121),(R Z2907 u128 128),Z1193⟩⟩,⟨⟨(R u65 Z411 65),Z1430,(R u112 Z2366 112),Z3564⟩,⟨(R u70 Z667 70),Z1572,Z2583,Z3876⟩,⟨Z1004,Z1892,Z2785,Z4099⟩,⟨(R u121 Z1251 121),(R Z2169 u122 122),(R u121 Z3028 121),(R u121 Z1251 121)⟩⟩,⟨⟨Z466,(R Z1478 u125 125),(R u112 Z2413 112),Z3641⟩,⟨(R u71 Z727 71),Z1634,Z2630,Z4027⟩,⟨(R Z1056 u69 69),(R u70 Z1951 70),Z2806,Z4119⟩,⟨Z1307,Z2226,(R u57 Z3110 57),Z1307⟩⟩,⟨⟨(R Z521 u67 67),Z1513,(R (R u112 Z2484 112) u128 128),Z3749⟩,⟨(R u65 Z830 65),Z1701,(R (R Z2696 u84 84) u100 100),Z4061⟩,⟨(R u7 Z1124 7),(R u112 Z2045 112),(R Z2853 u127 127),Z4147⟩,⟨Z1366,Z2287,(R (R Z3209 u122 122) u125 125),Z1366⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1404,Z2337,Z3341⟩,⟨Z612,Z1546,(R u121 Z2532 121),Z3839⟩,⟨(R u20 Z905 20),(R (R Z1795 u67 67) u100 100),Z2755,Z4085⟩,⟨(R (R Z1212 u72 72) u84 84),Z2126,(R u57 Z2926 57),(R (R Z1212 u72 72) u84 84)⟩⟩,⟨⟨Z424,Z1451,(R u112 Z2371 112),Z3570⟩,⟨(R u70 Z674 70),(R Z1585 u127 127),(R Z2592 u122 122),Z3882⟩,⟨(R Z1027 u5 5),Z1905,Z2790,(R (R Z4104 u36 36) u100 100)⟩,⟨(R u121 Z1258 121),(R Z2194 u59 59),(R u121 Z3041 121),(R u121 Z1258 121)⟩⟩,⟨⟨(R Z472 u66 66),Z1482,(R u112 Z2462 112),Z3710⟩,⟨Z735,(R Z1638 u128 128),Z2644,Z4048⟩,⟨(R u70 Z1089 70),(R u71 Z1988 71),(R u63 Z2814 63),Z4125⟩,⟨(R Z1319 u122 122),(R u112 Z2250 112),(R u63 (R u57 Z3118 57) 63),(R Z1319 u122 122)⟩⟩,⟨⟨(R Z526 u67 67),Z1518,Z2488,Z3778⟩,⟨(R u20 Z847 20),Z1725,Z2700,Z4066⟩,⟨(R u71 Z1142 71),(R u57 Z2067 57),(R Z2858 u127 127),Z4151⟩,⟨Z1374,Z2304,(R u64 (R u63 Z3265 63) 64),Z1374⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1411,(R u112 Z2357 112),Z3382⟩,⟨Z622,(R u63 Z1552 63),Z2560,Z3858⟩,⟨Z939,Z1860,Z2764,(R (R Z4090 u36 36) u100 100)⟩,⟨(R u57 Z1225 57),(R Z2141 u58 58),(R u121 Z2936 121),(R u57 Z1225 57)⟩⟩,⟨⟨Z434,Z1460,Z2382,Z3577⟩,⟨Z682,Z1614,(R Z2616 u59 59),Z4018⟩,⟨Z1035,(R u70 Z1938 70),Z2794,(R (R Z4109 u36 36) u100 100)⟩,⟨Z1269,Z2209,Z3086,Z1269⟩⟩,⟨⟨Z484,Z1499,(R u112 Z2468 112),Z3718⟩,⟨(R u112 Z781 112),(R u65 Z1673 65),(R u20 Z2651 20),Z4052⟩,⟨(R u70 Z1097 70),(R u71 Z1997 71),(R u63 Z2824 63),Z4129⟩,⟨Z1334,(R u112 Z2256 112),Z3158,Z1334⟩⟩,⟨⟨Z565,Z1523,(R u57 Z2497 57),Z3784⟩,⟨(R u20 Z860 20),(R (R Z1742 u66 66) u100 100),Z2730,Z4071⟩,⟨(R u71 Z1150 71),(R u57 Z2080 57),Z2889,Z4156⟩,⟨Z1378,Z2317,(R u64 (R u63 Z3271 63) 64),Z1378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2177411 ok2177411)
