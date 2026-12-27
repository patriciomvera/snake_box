import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 17314365458) (lf 1753174) (lf 17314365458) (lf 17314365458)) (lf 136352328261800) (lf 136903761928345) (lf 141303419347177)) (node (node (lf 14698143899) (lf 136355548954736) (lf 14698143899) (lf 14698143899)) (lf 1630405) (lf 140202699612319) (lf 141304358904001)) (node (lf 125905692598437) (lf 1486246156383649867) (lf 136905372803303) (lf 3506487)) (node (lf 4228243499) (lf 1080978823360118984) (lf 139104396091597) (lf 3285391))) (node (node (node (lf 647199) (lf 131954281152576) (lf 647199) (lf 647199)) (lf 1423172670715166748) (lf 1810525) (lf 24831082578)) (node (lf 12684861589) (lf 15369674949) (lf 17248788689) (lf 3350935)) (node (lf 15436464295) (lf 6241787981) (lf 9150666052579048063144) (lf 3457353)) (node (lf 62125695688745) (lf 121510330671253) (lf 62129856897103) (lf 3424633))) (node (node (node (lf 14228324501) (lf 125358553464916) (lf 14228324501) (lf 14228324501)) (lf 12953575599) (lf 139103053766861) (lf 2072701)) (node (lf 14966595743) (lf 15503794375) (lf 7181459491) (lf 3211535)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 130857723322570) (lf 3408215)) (node (lf 132503030833321) (lf 999917878962077846) (lf 132507192058063) (lf 3441023))) (node (node (node (lf 84628054252200188107210760) (lf 128657491050586) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11806208975238511067168) (lf 69825364418639) (lf 210015244632126)) (node (lf 106113677910169) (lf 12101460473106039095304) (lf 56631493189671) (lf 3211559)) (node (lf 4094009381) (lf 14966972615) (lf 68727060930605) (lf 3391845)) (node (lf 1515577) (lf 119311441764505) (lf 9372022478413690945710) (lf 1376296)))) (node (node (node (node (lf 110512261243017) (lf 1917034) (lf 110512261243017) (lf 110512261243017)) (lf 12819341467) (lf 12765570287955625001034) (lf 141303419347121)) (node (node (lf 6241361947) (lf 139654620758136) (lf 6241361947) (lf 6241361947)) (lf 1613893) (lf 14967087313) (lf 17249050865)) (node (lf 1368103) (lf 15772262603) (lf 136904835915945) (lf 3309885)) (node (lf 11879702699) (lf 6107619411) (lf 9298240007368016167116) (lf 3408241))) (node (node (node (lf 1695919) (lf 116561655005256) (lf 1695919) (lf 1695919)) (lf 16980091053) (lf 68725718605853) (lf 206716306915384)) (node (lf 1302559) (lf 125908377247941) (lf 17248690337) (lf 3514795)) (node (lf 31339370061863) (lf 14027432139) (lf 9150666052578913616040) (lf 3244363)) (node (lf 62126769446957) (lf 120960574849172) (lf 69826438324327) (lf 3539321))) (node (node (node (lf 2080579607) (lf 136353669906516) (lf 2080579607) (lf 2080579607)) (lf 140200686117023) (lf 14832803997) (lf 1711436585126035516)) (node (lf 12819095703) (lf 14430101703) (lf 1603340847750594596) (lf 3326223)) (node (lf 8560118009301034107016) (lf 6375989323) (lf 130857655943338) (lf 3539287)) (node (lf 1080961229026328744) (lf 66526426882133) (lf 140203773485287) (lf 105563317338136))) (node (node (node (lf 101715631349909) (lf 136354743648356) (lf 101715631349909) (lf 101715631349909)) (lf 141300197744825) (lf 14967070927) (lf 140754603065566)) (node (lf 10805813401) (lf 128107668906181) (lf 1612349146650951718) (lf 3375401)) (node (lf 11611234469) (lf 1712209) (lf 132507057873125) (lf 3359079)) (node (lf 3825541145) (lf 136903762043081) (lf 1657386792662171728) (lf 117659019165736)))) (node (node (node (node (lf 368669) (lf 2080894) (lf 368669) (lf 368669)) (lf 1564843) (lf 122610379350219) (lf 132506789224625)) (node (lf 4093878293) (lf 55531042086981) (lf 17248805081) (lf 141303956250817)) (node (lf 6912548903) (lf 129207314800843) (lf 132506789388457) (lf 3547567)) (node (lf 11745452199) (lf 51132995625029) (lf 9298226494919463764140) (lf 3359091))) (node (node (node (lf 1812127763) (lf 126457259802696) (lf 1812127763) (lf 1812127763)) (lf 1564735) (lf 12839492372788972978204) (lf 141303956185273)) (node (lf 4228112411) (lf 56630151028807) (lf 1153043565163184288) (lf 3227913)) (node (lf 10920724719606218129416) (lf 14027432133) (lf 13355938164705535475786) (lf 3211601)) (node (lf 11216124835161333661736) (lf 12617996333166656897094) (lf 69826438291503) (lf 3391869))) (node (node (node (lf 5838725143) (lf 125358687682646) (lf 5838725143) (lf 5838725143)) (lf 1581121) (lf 139103053717661) (lf 140754468831420)) (node (lf 1318945) (lf 1035945575865450695) (lf 128108474179749) (lf 3490073)) (node (lf 15772000427) (lf 7449862223) (lf 62129722712141) (lf 3490139)) (node (lf 4228325415) (lf 66526426882073) (lf 140203773485231) (lf 119856968712216))) (node (node (node (lf 7969822190145161576596) (lf 131956831289446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 141300197728441) (lf 17114587351) (lf 1153061708313116862)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 130857454854310) (lf 3309867)) (node (lf 15906250925) (lf 14027448525) (lf 139104127639781) (lf 3506535)) (node (lf 66524816023593) (lf 16711885013) (lf 132507192107241) (lf 128654135607336)))) (node (node (node (node (lf 1679517) (lf 119859653066816) (lf 1679517) (lf 1679517)) (lf 104466222497946) (lf 122060556427466) (lf 9445818464107209818288)) (node (lf 10537361557) (lf 14295834821) (lf 17248805025) (lf 3187075)) (node (lf 10847144907794660253730) (lf 5167996997) (lf 136905372803273) (lf 3162439)) (node (lf 16040452263) (lf 12544182333624451366932) (lf 69826572574827) (lf 3506547))) (node (node (node (lf 1243008891927830546) (lf 138551887888456) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 69823350956079) (lf 14832853149) (lf 140754200232120)) (node (lf 6375858207) (lf 1468229558850879559) (lf 7181475939) (lf 3260685)) (node (lf 101716168335497) (lf 15906480325) (lf 131407546245323) (lf 3473749)) (node (lf 106114751783081) (lf 122609976533143) (lf 140203907735787) (lf 3506557))) (node (node (node (lf 14362542231) (lf 136353804124246) (lf 14362542231) (lf 14362542231)) (lf 35738356162593) (lf 69825364451415) (lf 1153060608667254972)) (node (lf 1297071879269629980) (lf 48933703852101) (lf 1062977070777794724) (lf 3277089)) (node (lf 4094009387) (lf 16040730831) (lf 68727060930661) (lf 3318163)) (node (lf 170428463513622) (lf 66526426767385) (lf 9372026984762366017710) (lf 131951596797976))) (node (node (node (lf 1270031589472165906) (lf 131957099724906) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 9445602264933595545760) (lf 122610245099727) (lf 141304358969585)) (node (lf 1351717) (lf 1663051) (lf 132506789404901) (lf 3359031)) (node (lf 8707709976289488486564) (lf 14027432137) (lf 139104127639725) (lf 3457387)) (node (lf 136902151184553) (lf 136903762026649) (lf 141303419363561) (lf 139649252048936))))) (node (node (node (node (node (lf 40134926082057) (lf 1785946) (lf 40134926082057) (lf 40134926082057)) (lf 136352328261784) (lf 9150562459341049888920) (lf 132507057856721)) (node (node (lf 119857371906203) (lf 138554572243056) (lf 119857371906203) (lf 119857371906203)) (lf 1663173) (lf 140202699579599) (lf 17249067201)) (node (lf 11544101029) (lf 13893214411) (lf 132506789404873) (lf 3522871)) (node (lf 4228243495) (lf 5839167571) (lf 139104396091565) (lf 3309935))) (node (node (node (lf 148439304618014) (lf 136352327729216) (lf 148439304618014) (lf 148439304618014)) (lf 12953559213) (lf 51133398294605) (lf 2039929)) (node (lf 14832345237) (lf 117111747322053) (lf 14832771233) (lf 3416479)) (node (lf 1384489) (lf 6241755205) (lf 8855486620552901755048) (lf 3490121)) (node (lf 62126769446959) (lf 120960776315076) (lf 62129856897071) (lf 3449251))) (node (node (node (lf 14228357269) (lf 126458065109076) (lf 14228357269) (lf 14228357269)) (lf 12953575583) (lf 139103053766813) (lf 208915598770268)) (node (lf 10671579287) (lf 118211393167559) (lf 1876069) (lf 3244303)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 130857723322538) (lf 3424599)) (node (lf 132504104607917) (lf 122060220711062) (lf 132507192058031) (lf 3473791))) (node (node (node (lf 84628054252200188107194376) (lf 126459138850916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11806208974138999439392) (lf 69825364418591) (lf 210015244501054)) (node (lf 10805829785) (lf 12101460473106039078920) (lf 1612349146651181126) (lf 3227943)) (node (lf 7315234853) (lf 16040714439) (lf 68726792429645) (lf 3424613)) (node (lf 4362543145) (lf 14564384969) (lf 1974385) (lf 105564391079976)))) (node (node (node (node (lf 11275534473) (lf 1966192) (lf 11275534473) (lf 11275534473)) (lf 1548459) (lf 12765570287955625000986) (lf 132507057660081)) (node (node (lf 2214830101) (lf 139654889193596) (lf 2214830101) (lf 2214830101)) (lf 46734412161093) (lf 17248805085) (lf 141304224686273)) (node (lf 2751782947) (lf 129207314784459) (lf 128108608430249) (lf 3350935)) (node (lf 11879702695) (lf 5839151123) (lf 9298240007368016167084) (lf 3441009))) (node (node (node (lf 13825851550) (lf 117661166649416) (lf 13825851550) (lf 13825851550)) (lf 16980091037) (lf 68725718556749) (lf 206716306915384)) (node (lf 4228128799) (lf 1026937276964864197) (lf 1153043565163249872) (lf 3547567)) (node (lf 10920724719606218145828) (lf 13758980293) (lf 1925227) (lf 3293515)) (node (lf 62126769446953) (lf 990910679573102740) (lf 69826438324303) (lf 3187075))) (node (node (node (lf 47830836387863) (lf 138552693194836) (lf 47830836387863) (lf 47830836387863)) (lf 17114325167) (lf 16980353229) (lf 1711436585126035516)) (node (lf 14966579351) (lf 15503843527) (lf 1603336999258325028) (lf 3227925)) (node (lf 1400875) (lf 7449731147) (lf 1941613) (lf 3359067)) (node (lf 1080969475564880044) (lf 48934106603545) (lf 131407411994831) (lf 109961363914776))) (node (node (node (lf 101715631349897) (lf 138553766936676) (lf 101715631349897) (lf 101715631349897)) (lf 106115691323553) (lf 17114587355) (lf 140754603065534)) (node (lf 12953329821) (lf 119310502109321) (lf 131407277777095) (lf 3424553)) (node (lf 12684992683) (lf 62127843418185) (lf 139104396091627) (lf 3408231)) (node (lf 8120639529) (lf 119311441666201) (lf 1657386792662171696) (lf 119858042454056)))) (node (node (node (node (lf 630829) (lf 109964048269376) (lf 630829) (lf 630829)) (lf 1564827) (lf 122610379350171) (lf 9445818464107210014928)) (node (lf 6241361941) (lf 1459212463857270853) (lf 14967054497) (lf 17249018049)) (node (lf 56628003266595) (lf 15772377291) (lf 136904835899593) (lf 3195205)) (node (lf 12819226795) (lf 51133264076869) (lf 9298240007367613317292) (lf 3391859))) (node (node (node (lf 1220629) (lf 128656283091016) (lf 1220629) (lf 1220629)) (lf 4362592303) (lf 14832853205) (lf 136904835801273)) (node (lf 6375596059) (lf 56630687899719) (lf 1153043564894748832) (lf 3178765)) (node (lf 101716168335525) (lf 14832771277) (lf 13355938164705535475754) (lf 3342673)) (node (lf 97318524526761) (lf 12617996333166656897046) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 10256777031044749778962) (lf 126458199326806) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35738356260913) (lf 9298154428528259072156) (lf 140754468700348)) (node (lf 35736342749209) (lf 1646665) (lf 130307497435301) (lf 3522841)) (node (lf 15772016811) (lf 14027448523) (lf 68726792478821) (lf 3195229)) (node (lf 4228325399) (lf 66526426865737) (lf 140203773452495) (lf 125354526933016))) (node (node (node (lf 7969822186296669536392) (lf 136354877866086) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 141300197728433) (lf 14967038111) (lf 140203706269886)) (node (lf 2885984291) (lf 8560262138234951729288) (lf 1071984270166769830) (lf 3211569)) (node (lf 12684992677) (lf 14027448521) (lf 130307900350669) (lf 3539303)) (node (lf 66524816023577) (lf 14564368537) (lf 141303419363565) (lf 131952670539816)))) (node (node (node (node (lf 1679533) (lf 125357211287616) (lf 1679533) (lf 1679533)) (lf 1548349) (lf 122060556427418) (lf 9445818464106941382832)) (node (lf 14832345243) (lf 15369576645) (lf 14832836817) (lf 3195139)) (node (lf 127005338443943) (lf 6241755211) (lf 136905372803241) (lf 3211591)) (node (lf 16040583343) (lf 12544200348022960848916) (lf 62129856929871) (lf 3252619))) (node (node (node (lf 1243039678521843730) (lf 139651399532616) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 69823350956063) (lf 121510733455565) (lf 136904768684216)) (node (lf 10805829787) (lf 1468229559387799623) (lf 6778806307) (lf 3293453)) (node (lf 97318121808009) (lf 15906611405) (lf 131407546245291) (lf 3490133)) (node (lf 132503030849705) (lf 122060287959238) (lf 132507192090831) (lf 3359103))) (node (node (node (lf 14362591383) (lf 138552827412566) (lf 14362591383) (lf 14362591383)) (lf 35738222010417) (lf 52232909938719) (lf 2089087)) (node (lf 88521357631641) (lf 44535120437257) (lf 127558718357668) (lf 3178789)) (node (lf 3288703013) (lf 13893198023) (lf 62129722662989) (lf 3342687)) (node (lf 170428060712982) (lf 14564384981) (lf 8855513644349823500462) (lf 136349643374616))) (node (node (node (lf 10671595675) (lf 136355146301546) (lf 10671595675) (lf 10671595675)) (lf 9445602264933595480224) (lf 140202699612375) (lf 17249067257)) (node (lf 55528357437477) (lf 58829979623499) (lf 136904835916005) (lf 3408183)) (node (lf 1433647) (lf 132505178579145) (lf 139104396091621) (lf 3342701)) (node (lf 136902151184537) (lf 16711885001) (lf 132507192074449) (lf 1572928))))) (node (node (node (node (node (lf 145140366901257) (lf 1867876) (lf 145140366901257) (lf 145140366901257)) (lf 136351858360472) (lf 1794139) (lf 132507057856689)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 1663175) (lf 140202699579551) (lf 17249050873)) (node (lf 15302197413) (lf 120410416455883) (lf 132506789404841) (lf 3195197)) (node (lf 7449468967) (lf 6107603027) (lf 139104127590605) (lf 3342703))) (node (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 12953559197) (lf 68725718605909) (lf 25233924184)) (node (lf 14832607389) (lf 125907840344261) (lf 17248788641) (lf 3449251)) (node (lf 26940786663461) (lf 7315497029) (lf 9150634525732254580904) (lf 3162443)) (node (lf 35737416605737) (lf 120960776315028) (lf 69826572574799) (lf 3473785))) (node (node (node (lf 1237015) (lf 128657088397396) (lf 1237015) (lf 1237015)) (lf 17114341567) (lf 14832804045) (lf 208915598770236)) (node (lf 12819095707) (lf 127007486189767) (lf 59930162520133) (lf 3260687)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 1071986469458493610) (lf 3473751)) (node (lf 132504104607913) (lf 1777753) (lf 140203907735759) (lf 3506559))) (node (node (node (lf 101715094462613) (lf 128658162139236) (lf 101715094462613) (lf 101715094462613)) (lf 106115691421873) (lf 12913148743045081579550) (lf 1720444884026638398)) (node (lf 12953329823) (lf 119310502125705) (lf 1612349146651181094) (lf 3309863)) (node (lf 7315365933) (lf 16040845519) (lf 68726792429613) (lf 3457381)) (node (lf 4362543129) (lf 16711885015) (lf 62129856946257) (lf 109962437656616)))) (node (node (node (node (lf 13423018121) (lf 2031736) (lf 13423018121) (lf 13423018121)) (lf 1548443) (lf 12765561280206010400794) (lf 141303419314385)) (node (lf 4093911069) (lf 55530505183301) (lf 14967087265) (lf 17249050817)) (node (lf 56627600613411) (lf 14698537163) (lf 136905372803301) (lf 3440961)) (node (lf 12819243183) (lf 6107586579) (lf 8855504637150434525356) (lf 3457393))) (node (node (node (lf 1543675923) (lf 119860189937736) (lf 1543675923) (lf 1543675923)) (lf 139101174472877) (lf 68725718556701) (lf 206716306915384)) (node (lf 6375612447) (lf 1630279) (lf 999920078052524192) (lf 3383707)) (node (lf 10920724715757726105608) (lf 14832738507) (lf 59930565173323) (lf 3342667)) (node (lf 11215908654132681343016) (lf 1761367) (lf 69826438324271) (lf 3219847))) (node (node (node (lf 5838675991) (lf 139652204838996) (lf 5838675991) (lf 5838675991)) (lf 17114325151) (lf 16980353181) (lf 139104127525053)) (node (lf 14966841503) (lf 15503909063) (lf 13134568224772871192612) (lf 3277077)) (node (lf 1342097980676988962) (lf 6375989319) (lf 62129722712165) (lf 3391835)) (node (lf 1080969475564880040) (lf 66526426882121) (lf 131407411994799) (lf 116558433779736))) (node (node (node (lf 6789122479188201341064) (lf 139653278580836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557171377) (lf 14967070879) (lf 140754602934462)) (node (lf 12953329817) (lf 8560262142083443769540) (lf 131407143297191) (lf 3457321)) (node (lf 15906218155) (lf 1513254010252525640) (lf 132507057873101) (lf 3424615)) (node (lf 8120639513) (lf 136903762043033) (lf 1657386792661942320) (lf 125355600674856)))) (node (node (node (node (lf 147339658756124) (lf 116561118134336) (lf 147339658756124) (lf 147339658756124)) (lf 12819194011) (lf 121510733373595) (lf 9445818464107210014896)) (node (lf 6241624093) (lf 1459221259950293061) (lf 17248805073) (lf 17248952513)) (node (lf 6912532515) (lf 1053962173398221003) (lf 136904835899561) (lf 3227973)) (node (lf 16040452267) (lf 12544200349672429731908) (lf 1957999) (lf 3424627))) (node (node (node (lf 46730922074131) (lf 131954818023496) (lf 46730922074131) (lf 46730922074131)) (lf 4362592287) (lf 14832853197) (lf 140754200363224)) (node (lf 4228112407) (lf 56630687948871) (lf 1153042465383121056) (lf 3195149)) (node (lf 128104447402149) (lf 15906513101) (lf 13355938164705535279146) (lf 3391829)) (node (lf 106114751783085) (lf 12617969311018801217558) (lf 110621361574202983892762670) (lf 3441021))) (node (node (node (lf 118208171548823) (lf 128657222615126) (lf 118208171548823) (lf 118208171548823)) (lf 35738356260897) (lf 1826911) (lf 1153060608667254972)) (node (lf 35736342732825) (lf 44535120453701) (lf 129757943210180) (lf 3195163)) (node (lf 128654538801323) (lf 14027448519) (lf 59930565189677) (lf 3277149)) (node (lf 4228177943) (lf 48933972287513) (lf 140203773452463) (lf 126454038577176))) (node (node (node (lf 7969822190145161576584) (lf 138553901154406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7121298999747529801888) (lf 17114587343) (lf 141304359002353)) (node (lf 2886000675) (lf 8560262142083443769480) (lf 127558852591782) (lf 3309873)) (node (lf 15906218149) (lf 132505178595529) (lf 130307900350637) (lf 3391851)) (node (lf 66524279021593) (lf 136903762026697) (lf 132507192107217) (lf 136350717116456)))) (node (node (node (node (lf 13691617436) (lf 126456722931776) (lf 13691617436) (lf 13691617436)) (lf 68723839311917) (lf 120960977551514) (lf 9445818463007429755056)) (node (lf 10805813397) (lf 14295867589) (lf 17248788697) (lf 3219847)) (node (lf 11678318759) (lf 7315497035) (lf 132506789159081) (lf 3227975)) (node (lf 8781505959783715651750) (lf 12544200349672429617172) (lf 62129856929839) (lf 3375481))) (node (node (node (lf 117108525703317) (lf 117661971955796) (lf 117108525703317) (lf 117108525703317)) (lf 8523341871) (lf 139103053766869) (lf 1153058409375531192)) (node (lf 10805829783) (lf 13893181639) (lf 7181492323) (lf 3326221)) (node (lf 128105521160357) (lf 8707854109071898132676) (lf 130307900137643) (lf 3539285)) (node (lf 132504104607919) (lf 122060287959190) (lf 132507192090799) (lf 3383707))) (node (node (node (lf 1253401) (lf 139652339056726) (lf 1253401) (lf 1253401)) (lf 11806208975238779568176) (lf 69825364451407) (lf 69826438225983)) (node (lf 106113677910173) (lf 12101460473106039095364) (lf 129757741613220) (lf 3195173)) (node (lf 4094042157) (lf 14966972619) (lf 62129722662957) (lf 3514795)) (node (lf 1396149973103722518) (lf 119311441764553) (lf 9372026984762365821102) (lf 138548666662936))) (node (node (node (lf 120407194837147) (lf 138554169589866) (lf 120407194837147) (lf 120407194837147)) (lf 9445602264933327044768) (lf 122610245099679) (lf 141304358969537)) (node (lf 1315075283132653602) (lf 58829979639883) (lf 128108608659657) (lf 3424567)) (node (lf 3288719399) (lf 16174948557) (lf 132507057823949) (lf 3162479)) (node (lf 136901614182553) (lf 14564270233) (lf 132507192074417) (lf 1638472))))) (node (node (node (node (node (lf 145140367032329) (lf 1884262) (lf 145140367032329) (lf 145140367032329)) (lf 1564861) (lf 52233044189259) (lf 141303419347153)) (node (node (lf 4093878299) (lf 138555109113976) (lf 4093878299) (lf 4093878299)) (lf 13557612740) (lf 9371950412022486253726) (lf 141304224751809)) (node (lf 15302230181) (lf 14698520779) (lf 136904835915977) (lf 3277117)) (node (lf 7449600047) (lf 5704933395) (lf 139104127590573) (lf 3375473))) (node (node (node (lf 1695903) (lf 139650862661696) (lf 1695903) (lf 1695903)) (lf 16980123837) (lf 68725718605901) (lf 25233924152)) (node (lf 8117414157133615939732) (lf 125908377215173) (lf 14564335777) (lf 3482023)) (node (lf 31338833174565) (lf 7315628109) (lf 9150666052579047833768) (lf 3195211)) (node (lf 62125695672361) (lf 118761551593620) (lf 69826572574767) (lf 3506553))) (node (node (node (lf 1677910035) (lf 131955623329876) (lf 1677910035) (lf 1677910035)) (lf 140200686117039) (lf 16980353237) (lf 208915598639164)) (node (lf 14966579355) (lf 127008023060679) (lf 1603340847750594628) (lf 3293455)) (node (lf 8560118009301034123400) (lf 5302214727) (lf 129758144315562) (lf 3490135)) (node (lf 864788446912544936) (lf 48934106603593) (lf 140203907735727) (lf 1245208))) (node (node (node (lf 101715631349911) (lf 131956697071716) (lf 101715631349911) (lf 101715631349911)) (lf 106115691389089) (lf 14967070935) (lf 140203773386943)) (node (lf 106113677893785) (lf 128107132035269) (lf 1612345298024710182) (lf 3326247)) (node (lf 11879686315) (lf 8781650092566125297862) (lf 110016382146554406048989228) (lf 3506533)) (node (lf 8120705081) (lf 14564384921) (lf 62129856946225) (lf 116559507521576)))) (node (node (node (node (lf 13423149193) (lf 2064508) (lf 13423149193) (lf 13423149193)) (lf 12684976283) (lf 12765570287405265141786) (lf 141303419314353)) (node (lf 6241394717) (lf 55531042054213) (lf 14967054545) (lf 17249018097)) (node (lf 56628003282983) (lf 15772278987) (lf 132506789388489) (lf 3522881)) (node (lf 16040468655) (lf 1744981) (lf 9298240007368015970476) (lf 3482023))) (node (node (node (lf 1812111379) (lf 125357748158536) (lf 1812111379) (lf 1812111379)) (lf 139101174472861) (lf 12839352759550854397980) (lf 141303956185305)) (node (lf 2080595991) (lf 47834058006599) (lf 1153043565163249824) (lf 3178761)) (node (lf 10920724719606218145800) (lf 15906480331) (lf 61030076801099) (lf 3178833)) (node (lf 11216124826914795126824) (lf 52232641470535) (lf 69826438291535) (lf 3375485))) (node (node (node (lf 5838659603) (lf 119861129461846) (lf 5838659603) (lf 5838659603)) (lf 1144019871287591070) (lf 139103053717709) (lf 140754468831452)) (node (lf 8191210140627843104918) (lf 127008023109831) (lf 1603340847750348836) (lf 3227927)) (node (lf 11745468587) (lf 7449731143) (lf 68727060930667) (lf 3440987)) (node (lf 1080969475564863656) (lf 48934106505241) (lf 140203773485263) (lf 117657945423896))) (node (node (node (lf 7969714099905612644488) (lf 128658296356966) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115557171361) (lf 14967038159) (lf 1153061708313116862)) (node (lf 864779649745649816) (lf 7969930299079227113608) (lf 130857454854342) (lf 3162411)) (node (lf 11879686309) (lf 1513271052884099148) (lf 132507057873069) (lf 3457383)) (node (lf 35737953443865) (lf 14564368585) (lf 1657386792527724592) (lf 126455112319016)))) (node (node (node (node (lf 1417373) (lf 117660629778496) (lf 1417373) (lf 1417373)) (lf 1400987) (lf 122610245001371) (lf 8892402629997261095088)) (node (lf 10805813403) (lf 13758963909) (lf 14966988961) (lf 3162371)) (node (lf 6912598055) (lf 1679437) (lf 128108474212521) (lf 3342661)) (node (lf 12819226791) (lf 12544200349672429731860) (lf 62129856929895) (lf 3473779))) (node (node (node (lf 46731190542357) (lf 136352864600136) (lf 46731190542357) (lf 46731190542357)) (lf 8523358271) (lf 16980353243) (lf 140754200363192)) (node (lf 6375596055) (lf 1468220762757857351) (lf 6913040483) (lf 3244301)) (node (lf 97318121824393) (lf 14832738501) (lf 13355938164155175485482) (lf 3424597)) (node (lf 132503030849709) (lf 12617996333166656798742) (lf 132507192090855) (lf 3473789))) (node (node (node (lf 10604445847) (lf 131955757547606) (lf 10604445847) (lf 10604445847)) (lf 35738356228145) (lf 52232909938767) (lf 139104060407996)) (node (lf 1297054836638056472) (lf 48933703852103) (lf 129757943210148) (lf 3211553)) (node (lf 1417261) (lf 14966989007) (lf 68726792478797) (lf 3342685)) (node (lf 170428463513638) (lf 66526426865689) (lf 9372026984762366017742) (lf 128653061865496))) (node (node (node (lf 7969822190145161560200) (lf 139653412798566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9445602264933595545776) (lf 17114587295) (lf 17249067261)) (node (lf 6644097059) (lf 8560262142083443753096) (lf 130857387475110) (lf 3326257)) (node (lf 15906349229) (lf 16174948559) (lf 139104127639757) (lf 3441003)) (node (lf 106115288604825) (lf 119311307448473) (lf 132507192107185) (lf 138549740404776)))) (node (node (node (node (lf 385055) (lf 128655746220096) (lf 385055) (lf 385055)) (lf 68723839311901) (lf 122060489179290) (lf 811091)) (node (lf 14832378013) (lf 15369609413) (lf 14832836769) (lf 3227907)) (node (lf 15436415143) (lf 5436448837) (lf 136904835670185) (lf 3342663)) (node (lf 1450033) (lf 119311307415701) (lf 69826572574823) (lf 3408249))) (node (node (node (lf 10470228117) (lf 119860995244116) (lf 10470228117) (lf 10470228117)) (lf 8523341855) (lf 121510733455517) (lf 1153058409375531192)) (node (lf 12819112095) (lf 14430052551) (lf 6913024035) (lf 3162383)) (node (lf 128104984289417) (lf 1695823) (lf 131407411765419) (lf 3359063)) (node (lf 106114751766697) (lf 118761685827734) (lf 140203907735783) (lf 3408255))) (node (node (node (lf 84628054252200188107210772) (lf 126458467762266) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11806208975238779568160) (lf 69825364451359) (lf 210015244632158)) (node (lf 10805829789) (lf 12101460469257547055112) (lf 1892455) (lf 3309861)) (node (lf 7315267629) (lf 16040714443) (lf 68727060930637) (lf 3375461)) (node (lf 170428463366166) (lf 136903762043093) (lf 9372026984762097385646) (lf 139648178307096))) (node (node (node (lf 14698127515) (lf 139653681234026) (lf 14698127515) (lf 14698127515)) (lf 9445602263833815416992) (lf 140202699612367) (lf 17249067249)) (node (lf 1315106069726666786) (lf 1486237360290627659) (lf 128108608659625) (lf 3473719)) (node (lf 4228259887) (lf 16174948553) (lf 132507057823917) (lf 3211631)) (node (lf 105565532782744) (lf 16711884953) (lf 141303419363537) (lf 1736788))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6400b858c94a3032406688e2949f08fc526c4630cc5292e02683cf07691a9e35384e8949306540aa4a4788a2113c00e444b8896113400e4a4586820ec2521c6271202139a520c4bd0c411ce625b8738947f171c125866a947b0fa44a04a3b87be0e92472c28f11ca131c45e8796947303241e14a37896e12e443746bf8f561afa51ac4e312c6131a519c2110ce51df63d5877c9463084c20f4a2f8aa6190a516c1ab0bdd28ae2ac8a2a8e6f1e8c39b4a2b851e22561ca88950e6d1d8e3d18762945319f431c494f8ab2253c4f88642944f0f7444e47038e221c0a512c2cd00ae0f0a511c5c90cd1288625b85590d31287e4618744943b189450dc9070cbd28664ed865e942f0f643164a158cc2241c3134a1393aa18b23c6c78f0f1928463428634941f18944ba839492a3143c4a84a0d8b3e0acc4b4865e93b301340f289cd046e27640ec4a0b8a1e18720eac1d509d128260ec88c103ad1b0e3618022940f0acc1da490392061892502c4f909a91dbe1d887450f1e1dbc2714a03848a19b2500c9fd077927fe2a7864293fb01140ec49fb862622a410b841e89d71354275828693f30e244e649f78222076a4fac76b0d471a8c3c9862093e7189c2ac87a093e323b43d747bb8f7627be3de878693db177c2a049eb92da191a4f4c64312da197a49dc93b0f691bfe2cb84bd09c51a9e3b786a70dfe075a4f3c2450cd527960f3862893c704942f549e187d218ea4efc11109c9245e088862109ca245c3c9493d846e24f44b549dd8f821bf63d186fc93b71f043b6c7a30ed9231e2b889ae8e6b231c39a49a5934a18aa0f9c3d703e618a24ecc7470eba1c024ebc1ab025d27564b3879c93a706ac2f549d187060e524e7c5990cbd273602683b28f231d7c356c6ad0f2218824e5c383072d27264c184c8938f232426448918c42224431549c5886e194a387c79d0d5a1eec4b546ab8d561c3a4e1c5a909c5224e4498762938316a427249bf851a131a4dec5530c8926ee08884e69373228c0ec49b7846e1a960eb86fd0d4a1f0433049b5897226ce2a684c68d371eb434d48af915e008a4d8c04d03b526be1138650935b14dc299831d05fd26ae2d489728d671acc00a47a1912a1e8234cc28f098d1a5e34c8696935308c410d827a934f0acc1d849a58f4e1aa41cb49a3898e268644a8762933f153c4cec64313371ec4351879f0c491ce614784c70e720e523c1c0230b661b1c3ac87828e4b1eac392458386fa160a39dc22f0e75266619a833109a926564ca8997889616143274995924e264e3278651089a1cea4bec2cf12f9264616684ef09ea170c08e498f87ca21424c6c5c30c35262e0018062916b110c45a46718b8e19c24c4c3fd0965261e16284ee930b0f841df48c7918e18aa46ec5c311b9260e464862493031f044bfc9390c491c863c7872092fb1704277497b893201d24bcc2ad09ed25de08481d692eb243c3cf4973846e198239fc6ad0e7e0ec24b8c3ed0c7525be321896d920a1eba4b5c2370cc525a647a83b08e871e8c3a149678f7a1cfa4b2c1ab0261258e476875e8e0b1eb43824961897a251615984e28eb70d0c4a246c98eb61a8601186a10d91257e113865292bb16bc32f495b8a3e07fa4acc2bf077d255e2be801c8dd71e8c3754955920a1d7a4a9c2c7077d254615384d48b0715f430e45818b02160a4a7c59f096e138a4a6c4831297174c3344949858e13ba4a3c197005525161a2865e9287119c1de47618f661d822c1c58300391b463ae86d09283146431a493f858e0f0249ec7c10d4a1bf40eb493b8c4e24e635287a0926f08c40eb49358cc60d4433049338842106a498c23703ad24be238866c8dab1eb436a492d87620d3c32f492b8b4a197a494c1c504f91bb635386ec924f161c00e49258a1207e431b49238c8e24863cf891f8f661ec248ec3e512371a4c31a491987be18ea489c3e51225245e351876a922b0f6c489c471077924461ed83bc8ecb10cc20d473b845a0072354c6a90e751ce63b2878f0e71243e3d98734921b0a841d1490b8b3e18b4484c661120f1e74482c7bd0f75240e271890191da1e7247fc7a10f461e2a47ec47b078523ee15884e28dc71c843c787a48d831e6c371469d80461b0434e86d500f123e627d86348e471aa439148f78ae2194247ac7430f461f0238ec79b0e3923ce1c48457056a0ec2478c50111df1a3c31a48ed8f7a1da2475c28f099523a625b84c891cf0ffc31c48e5870a1882467c32d119d238e1ef83bc91c3136c26b83390afe007246bc36311ad237e25c854d0a6523762e0802a91b716dc2a448d98972154c29848d7833600aa46ac32f0839234e106841c91a30d7c20c48cf865e193a466c20d0835232e0a7821891931d84463c7b30f3d2306028804f1181231637f88c38f1e1dba460c115022e226644c8000917f09342428672917b1a9c3b248bb809a076245cc11103ad22de26e84d50a2a040a45ac441003922ce115857691630cbc00e48af8d8222b600a86b58d3a1ad2455c59709c91a5e34b800091530c4c2a348a78002005434b87ab0d6522960eb88a38f3a1be63de86f891431cfc356879d0c4915de2bc85770039227e23f8418913b0b1c1dd489b861a0a1a44cc0230d361eb436048978d82008a44ac64311271a943da48918f221ef43ce488f85061502446c1e70ff5) (q (ReplayFast.packedGroup 6 0x15643e087bf0f861d8c3b6891f0f1a23a42638a5513c6190c322816101e20c8c04a8ac58d761b7c07e42d58b3e12dc2ac82d50cbe1f043e187630f1a2b14263478787be0eea16ac2d50b3e12dc2ac878b0f121e1c3b1891f120a23a426386430c8a19840b0828d012a2e5c5ccc8ad17210b562cf84b70ab217a42f5836b05aa131c3af88bd120a1edc33086430c8a2e5c5c8809502ba22b25cbc59f0ab2060c0bf8a55172b1da42f54b938186015a5c8c34d171f02e444b4b8d83b2060c0ed4b8b8a2e002417948ab897a22aa5c4c45d12b92e1e14083be970b0f641e7885897070a241d14a05855228125c0c37d09692dfe0e1827a96fb0e142054b7b83861862588c3c916212de63498aee96ef15642f44b758f5e1c442044b738d5218825b8c0ed095d2dbe1c187e686a70d4c1c04b6996d2225a5b6c43307492dae364846496d32c743564b67889a194a1abc4af096a0d5c1c04b1387f62c4a576c72f06d91abe576844d0d5d2d964da8b6392aa273a5b0c5a70cc1249e2c289269553111c1d246af95da2aa4116844a800b1abc0024b5f86da00543994b5d869a0b8244ec3e31139278e52a855913c623a25adc4bf021a13925acc2830745295e38988ad01f6295a5abcb3d07511ac635886b696ab0f741d14b5382fe04ba5a8c91f0df52d3e0d385610bd52d361c486a296970fa444e4b4987ea2caa063c0c708312d1e3a98546968b21ec25c88688aa30dac2a885e896870c042074b41821225e259fc00305bd031e063841c967b026401f4b3b81320ea259cc4fd12912cde2b88656966b15c426e41a18b4e0682599c5650ea12cc64b68662965f02d405580608eab10bc34f8754965b0a9c26c4b2b854e0e8a496c46112590d3e1a783b092d311844b4895c965312e44044b2790162c962cf8806964720242cc880a9643194c328858711692c7e2818948963b12ec34d495387062172475c3eb12a51b3e14783950c3e23aa029c1d9154a1b3c0294b1b851e133a58cc59f10392c5e433859910c92c56147839c9627144c31a43ed83f60fb2588c38307652c3e1c186c4961b000c0974b0b8a660c7429b4b098ad22c1a171c00305c52c1e27c84d6960b12fc44c4b03833e17b2580c81b09f62072471c455008a238a57fc38d00012bf61f083a295f7286c3134af989b613540ba810295ef04444e0473f8e7e1e7257ac8f50cbd2bce28684d68c7f07ec31f4af189f613ba0d0c1a10bd92bbe1fc8aee806300c420749938a0e18d2228caed08a2113c2bb899295df07ec31c4aed8c9e194c11785768d9f1b3c3614aeb8d461efa574c8cf050e0ce419b864e95cf0a441ca4ae58ff607c43f04ae383d61f82242c483090a00aa570c35706c20bd256fc1f5000604c256ecaab0a812b6e1b0835d050d270625e89c095ab2b5456cc87f0aa621b256bc5970a612b5643f87bd10d92b4e51b89958aa6131a3dec4b9098d1ece3d988790aa6219a3d9c54f0ab221923d6c3a701460e8a3d5c1670a851e8e141829d0f311e6e2ac88048f3315043ac85928f2f1d4c26e479586260a1a3c0c3f50ebb144c31d47598a8205b42a4475382d2040a3a8c0fb11d11c2e3468994802b1c2c00a46f78e161bda373c70b0dcd008e3ac80228e571d6439546b98f021ae234fc7810d3d00063cd80008d9f1e6c36746cb8f361b2a358c79b0d611d363d687528e4f1eb439346dd8f5a1b72377c7ab0ddd1b163d186c48e971ecc3a647118f7a1d2a369c7110da51d1e3ae87508d8f1d743a346218f321882362c7950c411af63cb862080471b1c01146b98d8a008a00ac6bd00291ade35b80148d3f1ae400a40018d3e0002472c4b911c928d625b8a34948712dc5214ad18b2e25824d7c687135d2b3e1e889cc959b002403a4a41859e13da3ddc7bb0cc11e4e3d9879314812b2e073827e95930d941ab861a958f18541ac861c958b0b542f448a3914618a2561c3e700ad2b062f5815d0e0f005435c87810e0e088255fc59f14292af6188836695770b0c1dd478f82a2151a3bcc78f0ef11ec63d8862895731ed449c8628956f01fc20d4ab5801201da533c1f914cd2ace48289ce8eeb1ecc3ba4ab1829e06723d8c7b10f3d2abe1c4883c955b0df42584aab8ada15bc00e4aa98aee194235fc6bf00452a9e235866c94c30acc5304aa5830e06140eb4aa387760ef41678aa180aa00aa35dc0150eb21aea54fc45907120ec254ec0a309592a6e16684f69533153c3224a97894e187254ac615066a186a1f6c3ed0c71296e52d85e89527273c4b689fe9523145431d4a8f859a13ba546c0eb04f52a2e23383ba9513071428e8a5e8d371a6c0004a87835a1ad600a86b50de51c563cd87148e271eb43894655844e112c32a4a858cd619b423b8a729503165432e8a80950702640214a81876e0ab42794a7f8f7617aa53ec04d0f991ec63d987b10c8929ee2e4867294f3126413a4115822a12fc2724a7786f212b253ac5a90cbd29ce1b2802a94e3115432f4a6f833e04240a34a6d88f619ca535c0e50102033a534c9010c49298653084e294cf145431b49ef8ab219123b4c9ef0ed1299628f863c94c70e2441f4a618c3e0ed252fc69506fe186a52ec7c10cbd296e322891f0f11296615284d492af152c2a1458b8afe255a2c4c5890036162a38cc7ab0e31295e14984ce94ab12dc2cf84e494a7) (ReplayFast.packedGroup 6 0xb544034cdf87ca0eea51ac28f146933761b089468ddf1bbc0a64cdb856616a451a4bf78b5232aa4cac4b913292ea628c837f07f62fdc0fd81f900162ea414082f499b30a3c66bc2b314691ce61c183c70e712ece5d98642999719b4665866899ab202c3ff880714421ff2669c4b7098d312e4058c4b100d33462e78668999f17443354ccd8336176a665c0c911ad33260048148998f00240a34c8d833200aa12cc3cf04b1295e2a68a5698f707946464ad38a562b4a2ecc0990039175e2eb80290bb131b625b8c7a84b3078c12c4303860631b2644c3d3191131a625c8c68940b15f450249c3897a270a633c4b918cd33162d4866098bf170c62f4aa987b62aa24c3c98700551cf608184dc8da71b4c39e4cc38242051a660c283083132fe1058b369977145465d4cbd87f200fa65dc3f917cf07f431d412b82c20574095477397ce1dca0d7c4fb0c7505fe12f826302fe06ba65cc04900c132de25d80f109912d865b085b4996b16c4330818319612bbe57783a48d5b0e0c35649eb93d61982659c15d035d32c625b84e4995f07c43134cad8aba1aca655c1e3096e044427287730e0624c23ddc5990f76274a654c1070291329e047825e994b0e2422c89a68f470a843d14ca38cc602d41d94ca18706283a64fc21f085a191a64ec42b05160e5264dc10903ce0772624c1a3189132662b081a90bd53246204864305f2324264bc7930ed626ea64ac36d0bdd324e2d3823d0cc10d4610e85610f610d3e1a8834e925b259c482892c92cb16c433041ef800607bc4b2499d8ab22672648c54b0a81323e10e825c86870d0c1a885e8991b08dc45d4c8b8626106250ac1e7046e2852644c28f1909321e0af825c990b189446484ca94d30f345344c838aa613224d1c559134522562a78894990310943214c7f8242050a63ec9db0cc131ee14789a298f31d843a04c778d461bec45d4c7587122bac610497792ee13c2639c905125531c602d807498df0bd414082f698db15cc14f854106c60a1a635c1c50c2931a62a6853096c31a843c247c582fe2d823a3c7470f8923fe0d5862711fe17aa633c54d0d3131961ef83a28d3b0cec052801c881f3194226844b0b0208a43284089881e102405880890d393196329864f04561602631c37f07de12aa630c3db0775317e2828c5d823613c262dc563137d3166124866c98af1754123866a98ab032c02b4c1387a6304a629c37f0d2a12d2628c0150ef6159a627c627119226d2626c7fd10162004159876f1897165c4044c49835222ba623c0a501360862577caef007d29a65348ad0988b0ea4621c0a1007d310604e84ac987f0fbc5954c3d88b2197a61dcbdf0c4930e604e827a971f0d0c5c74c378b9213da61ac46304761992619c6770c9d30c62db84f2985f0ed41a683b28d5f1a343574c2d8a320fec31a4c2b87f6264a4bac975073130a628d863c978f17345e34c1580060b8c60a82de984f11644e745f58bea12c259fc28f167d30961c484590765308e11d88ae984311643314c1f88320d942a040ab815602b43314c1d8ce617e43364c1b879218a260cca1f0769305e07284ac870f0e1c3514c1586820dba609c28f0d32187c1cc4c11808a04240ee4c0f87962732606c4250c8d302e1c28425072d30260ad825c980f0d342714c0587a618a2601c19b049d0abe23082af076130062cc866097ff142431d4bfd8cc624d45b5490b846e242a5fdc51b03fd2fe631c86350a2a07fa58ac3d516292fde34885190c792fd608e84f68b5716ac35f4bf3847e076405b866297e30c8c3214079805e01e25f7c23f009207625f6c62917d727541da4be98856190a5f3c70303b51c065dd870097cb1be40ed4be38566292a5f0c62717bf1ab43ce4bdd8bd2189416b84e297b70f8402b49178b2e12f448b4bd9831e07224e5c3c913952f5e33b866897ab0c7c19089d081172f4c12f808f0116272a5e9c0950122272a5e8c68d0ca12f3e0d18aa50bd52f361228683154d2f2e1f383bc979308f45528660978f054c2a144c5923e13143214bc58b6e2c7a262c90f0d4613141ca4bc381da09f25e0c0ed04fd271e4e38626977f07f431c4bbd83220472317c4b10c5e12b25ddc6c7149527661e589d8977311644b54bb78b9219aa5dac2450cfa19b25d9c6ad0f5d2ec60778493017e19b25d7c3db07492eb62ba857300392eae08881db009e00023a4c3b5143e139a12cc111009a0acc0018a4b0e8a1d2437686d30e0604bc030825903b92ea628c82f6974f0ad444c4a47845208ac523801d0672193a5d2c43d0ca6193c114822b17470ce400e4ba186fe0bd25cfc5e911fe189a52bc4b90b32131c4e987610f111cc61b68a570e612e6e0ec8b8d046a1afa5cbc6450c86087c10e832116bd278e5b68433167a253e189841c8e13111c327865302ee1c2400e8335095612d41378791818203ba384c0a115510ebe3c884c685ab156425b859f13c6198416a84e3146a253c3b5876d06461d8448f878b11d219142f5809502c21aec129870904410b562cf89e30cbe12dc2ac82d5069a2e5c3c587890ec61db448f88e9098e29543218b9b0e360adc1d786c497370c8c07887130d360a4c1c386c4972f167c4f1865f069a0b543308b97017212dc2ac85e90d7e1cbc5cd84c7117a1edc3218b9d86420db25cdc34d063e0db24f1c59f096e))) (q (ReplayFast.packedGroup 6 0x37e623d83ba9bef366c0a885430a8e0c442ef4de38706378a452c1eb114937d621c801c9be70e0c44a4de9908a37a44264df1901637be4ff88089bdb20dc6f5c3c713a137a666288429b2b36544054de790fa20e442d887515a2220a134c19b0cd1099e1338269096537961eb83c90f9d1cd639a89d081671a0c0594de38792283a6a5c19b1a9537863488b7a9bb7368c6ed4db9818a3286141841e966321a444389a31101295e4208ca110d126563b388bd0d521e94312884913a22162265c7ef14ae218a093c45504622cc4435887d1116221c6ba84b90a06147443a87f71432265409384ca966306340cd8455084208c4233848b0c32368c6b98643166236e26efc4b304ce18e26eecd770c861ed43d78763120a36b42638d7d0cc1376e3b0891f0c8626ca6ecc1e70c4d36ce4348889110e36cc4394dd793b633125cac1ab0b2e153c5ca4dcb9b1e0e0c6e54dd590fa21d457b87f69ba70f341e488289ba337344264dcf964620426e6c83b078e21726e5c54f10a91dbe43f883b110a217443b82b3070612f42cb876e9b9321fc2a78884876f211441e882910861f341db88469b8f205c409881d15a220826e2c2131abd33fe67f880699b721a443d8887106e2164439855319b5370e436888b10ba20ec56c8cd710ed370643e85a910e936fe082817897eb14245fa4dbd822222aa6ddc87f110a36b442e887710761d7c4768ad09b2f349c1e9882a932b365c6d686630f8224e431389949b7321744448db91192349a6dcc86d10fe26d44424db78706245a4d9c86b10fa26cc4414db58f6619126d9c2d5110136c64258d2710b536be41983d3108936b656a888a85cf0b9c19882aa9b570cc430c4da9901e20443318da10f821d8c6c147dd907221f443a885b11061f741dbc04d076d369e0d5881a9b471ecc6d1886a9b4b11546bb8d9f1b42198c3e08763098e1ecc6d1c87d0a9a220a6cecd3d0c4d35fe4458d7f1b3936863f6886310ca33144ed8af694af21c44378a571039367e3fc888b10ee21fc4428ad502221d7c47688aa9b3b1fe465788269b37066c0c985429b332b8c3134c858d2a1862265c455099632143af89050cc62d9e5b3884c9b2f1d7c45e89050f4a198c31388889b2b201c400880915a21ff24bac9750c49364e0398075013a010a6c8c4bd09c9363e423838310ad363642284bd1085362e39d86569b131fe443f888b10da217443b87df15a6044402681e917ca1d7a6c3c7630eda360c6c2c86510a2218c41782b31385360e5698808932b21ec4348995110d360643d886910e6221c662895515a535fe4648ad49afb21942d488629af722144388a1910f135e643882b3106935de51b8865097a218a4c0c9810cc535d6441888b10fa2d944354d73908221344228b65108d35c64288857136a21526b7c80710022034405880914d21ff26b6c80d10162024402888d189d35ae19087549ad3065c12747238186016a310c875084a217a16ec2b307060b7439186209acf1a540594d65996224043134b678792119c42e470b8d1a2d9c3854b818d2a2e026b1c331066e12d26b0c1c50a0a051a6afc283083935762dd85bd0055356e040841a93130dfc4c44abb87de2aea5edc2cf07862f6c1dd4d5989ee13bc27f811c9aaf13fc2784abb89fa30a21eec3dd157535561d387ad007d354e248848b0745354623a8bd69a9f0f5c1e987ca9a9b323427a4d4b831a18626a4cc09034a04c2674c5cd0b9600aa0e5c7a50a9e33a20a2c147028a05bc0e54d47803a0aa41d14d45803202741c084ac9a870fcc2d6cd11074901f6236807c82db16f40dd861682ab0cec343815504f6027c00e816d043202ec21b808282ab0cec0b8801d188e06240e4856b02a916ae2d685aa97d70f241c18beb1a4d2e8e212840c8c03183c3008178947728ec63280a11745350620d841900fe0c2c00e4d3f8cee24ba69ec1ed03ce1f223c8c4b50f2212aa50cc5a91432270269dc68708a134e625e8be09a6f17543354d35844a088c00e498789fa261a699c22b0d1308a400e42fb85f622ba207c689081d34c633089350f05321e0b28c8698130584604410b83c6042c4984d2f82ca1c1a5efc38317be306a452c111114a189a696c43f08760072695c3e1074d34a61e8862c9a4f0f243124a07879a281a641c4b9190534960b981069a4719fc4974d218aa631b268fc3d30c49347644282371041346e25784b306660e0251ec68f147934662bb85428beb17cc2fa4d17878a189268ac4f509de344e0cc811c9a231114224801c99fb276c6584c29854e2cac26a84db0f5a0cec0ba801c945307e45ff88071452204450f880b0c722a443438cfc943f07e43488c28876f0acc1e78ad1143e0eda687c30f02a901f6185801d087201f420d4d0d8baa19ca303c4af0c0e12b2685c09d01dd34262a788089a0b03346824d0789f213c2682c0c50835340e0a885429a030f141e883d910021ff42378aba99ff16a44044cc78a3a331a67ec80505aa203a635c69518d506a610e81a904b933ee3d486ab0f3e247c10f8ca70c9533e63598bcf0d7d02ce07684b280f3103420480b300f133de2e2866899eb147430e4cf380120bba678c249048e00aa677c46f08e600aa676c54b06d2184a675c381095533a63c685ea99cf190c4b6896a99cb0b544054ce3892e03ac555861899c3) (q (ReplayFast.packedGroup 6 0x35dc4078da11b0638a45fb86ad0ebd297634781bd14b935d63478289053a00740db8a5d8c3216544078dc31b0e297253cc283083a01fc553850108ce11b4234802b0d1e146c28c850d08aa0a246ba82e7096a0ffc1068d89101e29e46c38da90f8238bc704c65f0b5236aa6bac68f0a02146c1f8829d096a007408f86110bf62ac209ac283026a10625b3c849070621625b1c9b10f9929e634a846904f61a260de802a840f195c14e8688826b0a0c20e820d0cae11ac1418c1f083a01fc0638289026a081c6ff8d6d041a0a2403f8dff1aea11a401584551ae6368c0938a79003a0a5c5b3846716c62b4c3ce89051b9e197a53cca79020a183a6bac07f1bfe0a7414484551aea368c707821b1a6a19144088e090f5d383e03f829d003a37fc14c85290512049c53c8d6c96c721ec434888116c61ef2704c90519b529e60df84690056183c09e8a7904ed37fe26884ff053e0074408880d08aa36643ce890519b637fc6d7c2230c1d336e3318dab139e3472307c14f1c1d081e09a8283183e115414482071aee368c30787c11c7a2042307c763098e2012103c283183e04d42eb841d00fe031c093829b053e149c234801d005606cc1068e30826b0a0c60f80c7083a04d410682070a0a140c27c860f00fe336a6cbc2371045336e66d829d101a204400784551b321e7448289670d2a119c2488499040231c44b58817102a38243e44cdb820a007471d8178840f01fc106820695a7365c31242079c6a183c2fc81270512081c28e8469005638c400e829d16ce11542338cdb1b5e201467f865f0f82203c3b18ad29b5f20cc42288551b5e27546934daf908a21bc42a8daf1c830e0c4d34e31829e38c40bc42079c6a14940828297040d38ee0a78dfe9c6b134414f820788d20074015814f0c0104d609a8283018e107403f8e350a0a08340828281040e007419887ed0b861864719c18b09ed081e3f681b7040e05e23f6c02b023a38ca09ac283083a031c60f8e3500fe1154144846908ce00ac09a82970a3a00740828811029e06dc0bc821b1a6a1fb471d41358506307c20e807f024e04d26d5c96b103d081e0a781951b56007209ac52503760a241068217040e04d40bc801d066218642ca8cdb15f639044464135826a04f40ce82770b2a36044468afa9c6b01fc268829f003a11a4015814f036e08340bc4dd19c6a197c43d883710e621643e084bd0eda251260fc0c7183e381c015476f9ba21dba4dec679147d26ce6bb89bd116a197c3e087bf0ec6247c6da89b29c871fbc2d487f09c831a5464285950cbe2bec3e081e1127209f431280ed0dc526f6436887f137a222a3f6ce3f0f3e1d843f68d83101d38fe57286269c7b22d432f4e3b90f6221c4de88689c73223431387a50f3a230c4828811116a19847178d911c6f08dc40f4e3595ca2bea455c87b110222ac4434a7f939e166453f4e3386c20d9427b47df90ee1fe441d885d104e09643ef4e31826a0672717c237103938b63ba85329b43206c11b8da09c5708dc40d8553103d38962ca8afa937b2b4c44989bc8fdb21a43f6881b1afa38925fbc8530fd2205c5fb88549c53210c3f3881517ee21126c0c823046e36026bfcd7f11111a9e40f883310de1fc442a82b303c61a9a713c8c315ed38960f88afa9c47150470385de91572a643da876d127222ac4398dd91039388643a886b11061fdc4128e1f8b3e32aa3b7c76f109938764f889fe8d4f08dc3534e1b93be1f824f6ce07183e27b26dbc87511061fdc43e885b1b6e212a553c67b154d38664e0887a9c1b212c6f1885a970b222443f88770ff220ec42e84bd03d60f341598e0d0c5528be308827c8dc728bc5c283d11055098e047826285c71b8c1714e178a9e17aa70ac8b515f5384e49c8d269a133424405495392a62132708c03d1a85307e1888c1e9c1f06d40bc4b19963220826bcc31108d210620a0c00d040605024e6c853139a1f52525c8350fb235e4525415f8bda057c2f44de59bca216442483cb0fb537966f2883d07a21f32706c7a5118626ea61cc0a11871382e4ba8093141d369e6d387ec9c130e0c5674e078a8206542a34dc5911a189a6d6c0250bbd36962ea811b09ed081e444885d040e0f3441d4d9f85aa20825b3c88916ce081a539c0e518a528be3e783cd0f95260e436887f111636b44498a2e840f22244c18dac824f371419b82831b72049c2688206916b22d42cf859910dd22d643885a910f108566ca89f11be1049e6e28433042a36e414181271b8a0cdc14482ab0a32147c2838a73116a10841188da51b3d381623483669b3f367c6d18d771bba376c3b58dd49b4b26bc114824f020a37ca45ac231116a007403f8da5083d049e09384d11b720a0c6e28337040f10e400e8213040e107c6f98dff88d200aa6f9c193031a05e26cdc84910f620dc4408859110e0f1c6f94a739bfe28c2093c2151b8a10cc09342158506151c6cd888f042a107c0668a72824f371421b8126936b26547028841108e26d44224e05932a35c452b8de310f626d444041279b72371419b82ab05ce0a0c144812714612cc6434887b09722cc2701cda31c0221044288de310d1380626388bd0ec21edc3c485eb110628bc43c4127824e37fe125847f005537f61b3802a824f03342348127005536e60668db89bf71e7c3b08d8288f711ec6fc88d70cd1) (ReplayFast.packedGroup 6 0x7420f878f010206cc5598d9b1b321e7c48f86c913fe20d442383d30e5106ce1dd83e71449049e09a8437024e06cc5538dc7026a0cdc23282ab0366147c6e182e705060a042098421024e0a2420f8439010200743c785d706ce00ac0a782970bae368c6bb89831bb622d4265876b0f121394084819d033e38042f588668367049c09a83371b8e119420982810366180421c801d0506107c15582e905ce108414480810f1e095c6b680b31bca26d212bc66f0cfe19c401541b3826a0cdc6e38465082610e400e8283083e0b9c1408421024e0a24040878f1aee22ac4858db30a42368c2eb8ddb1c1a260c3218ddd06ce1e7c45a87b50056189c7018763036638c412b84c71a6a206a485c8ab026a0cdc6e384650506104c21c801d0f1e0aac17482e708420a244858d671bca2acc4ca8d8314ae2142485cdc7026a0cdc23282ab0a3a22ac1418439003a1e3c21082891566203471f879f0ec2360c40248ab826a0cdc6e384650506104c21c801d0f1e35dc20f808105560ba417382810842049c14483c1115636cc29085d71bb60d9c3cf802b0c4e06cc7188d35111922ae20f8b931ace14746bf8d811b42203c6fd8d988fbf10e424f849d16fe0072268c7e910a621540888d9088cb049c2328aa709a11ca644088471b1e283a268c29b08ca13442098135066e049c1418281083e026c00e878f0c0235ba364ce4710a91806497849d1bf111962688dc7082604d419b84650a2a144c1418281083e026c00e878f086e1802306c9530fbd180666f8421042a36da293c8b512e5119609a8437082604d419b8465003a01fc650446585361344141878f1ade049c09a84131b8e0a0c26885270f1e175c65080810c020a042108405075a1192300c281002e0cdc69a8da9037e00ac1b384a10a6f128c13d44658a4e14dc23288b5102114de443884b1116220c412883910ea22341e9890a88cb175c6f887b70f5e1e34482881119b6198468e84650056053c0d9819d1c62042410d8e391155119633080b9067e0d9c1b485ed08ca1f1436444d18826049c2868c1d09a2104c09a833705060a0420f809b0102007429b8229164218342fc8e0f0c0114de6e38135066e0a0c209841f013600743c78081050214442688421024e0a242028961075a047c71a8ab10b2a17f429b888b0e3b37544ed8e148a6f1c74323821b02f214dc403471d8f6a1ebc49c89051c7e20446cb86608a6f1c740ab814b029e14dc19f802a8e3b230c3d28e3f101914de29b88890fea2bdc43d45379b321e7c487891f0eea191c40484bd1b222c2c271853705fe1ca4392871d1bda0adc1e9839d01221aca6f6c1110fcd2ac620f80811bfa3914558802a92c3371c2878283026a0cdc209841f013600743c7851109a210840938289156638ec70c8595100225844398de3108525864b0876b1186243c3d28e3f1bda21224b0ce4712c220dc6f188289c8f21ec6f188449c3304d419b8413083e026c00e8081050210840938dfd1c8a00ac0a7819d02f2042410d86470f6a1db449c8e3f10e638644444e4586ee38126fec611036e37f271dc337003a144471ac695038634d413d827701da0812719c4b7128919be2e2866f0c1a0d9a70ac82510ea26ac43e4e0f829e37f26ffc2830f1d379e0e18d3502f1374627d85070555370e2868519055535ee0b585468827119c2094d738fe621c40888d7a8d4f34d410c44138d4e049c55384128d4f04d421b86a6970b09ec31882748d4f1a9c5c28413026a104422a833708420a2421989b30556381c28389831aee38f46ed87be8d4f104c27d8b85026a104422a8127086610e4234846d1c4600ac28a8da90d4d2e1609a84130a1a0cdc28c843305552d960ca819109ed104e09a843708251ab611488ca8827371c6e18455026a1084144846b08ce104c3568d731662260c6f1885510ae2d9442846ad851204d421084131b86119c6e3829b1b3611ac21c89b308da11546d48dff111a38543b744139b8e04d419b8b85055614744d9848b091210e400e81b70c32170c0ca8dc308d6119c2098421024e0a2410c8d350d5a260a5c2c135066e10e400e89b3036e122c24486190a220a6c2e185951b8611ac23384551b5237445c24dc7886604d26e1c1350822381c4d94ab39c1a221a09ac283156604d420c4ab391a6195a52ec3650bb926ce234846d0055183e6e3881e852f36a40828523052e183a09ac283018e11a40158c1f024e04d45538467083a01fc52e845505122acc4d98dc30a3e14542848da31aee1dbc71e87c10ec61db42638d849b870a0c063846900562a9c233841d00fe115414486a708aa370c66d88109b87368c3e08763100a36fe3de88088d4f0a6c27d829f0bae1dbc08f801d19b622d40a787c10f8606743b6878d033e379c40585eb0a9e21bc3f881110d4d26ce140828905420a6414e801d1b7e14240d985d71c62086c4d94dbf829e148c106810502f22bbe0c78e3295672bbc6d482891566254c4458ad5117a21b443f84b90d792ace5778da91b4611541448805101212e43de83af0ebe2acc6c74da989a20a7c307cd350c1e0072577c69307e22bba6c4c1bd04f535d61068dbe94bb04d4347864f14b929e61e383cb0f9529762368469005604d4141841d00fe049c5538e070a021434233851b0a3211541448a79092e35d452e88110d5b)))) (q (q (ReplayFast.packedGroup 6 0x1fc2743c1e30fc137d66fa880a9cef39dc7178e7714ea38da742c10109ad3a0e5c9841e9d030eec14284189cfb0ce415549ed93da39f420e4e7f8622107273ec07f17591fe63fc88769cf720544208847109a21143dd87e69cf336844364e77916a199245ec8bd108539d6710888a9b93006400b858e8ff3209c445888510fe1fe46e489971b7a1da44e943038ae60c2c1818e229ce707fc31b4481890239c6126866c828b04840a24ddd9bba34ca737ce53005612043364be7834617aa338c025090219c2200c4010a3e2f9a736c5d11cd7054c734c3130a91394e1258dfa95ab20f4421881510823924414823715a937466e88850917b22f44264e4187fe31c23aec3fb0eb935166de87e299c71a4c5334a6583f22992667c8f51c8131de28d8c768f9f07e43e78a1e89c306ec2704bab848e333a270c51b0c290ed60ed84e107692e8e0df8101199126be21c8bac91ff12fc5d547bb8a9a1eea0f8c1f111fd1c26342870882ab05544d74a3b870a2e8a4cbc5e31ca51cee34e8a3a8e171a3438589970e75336e28f840118ed0b761e382dc8f9f1a543e74c738cb6336a4b4c46118e51c261f88708856b0ad44b4407580ea18fa556c695155906ce16681b28fbf10d43ef473587921cd24ecc38313b119360518d4482ab19340aa44998932338a5f2c11117c9044e25f81129b8f12646e34de78036379a6e5c38f1b9539061e38e4098b311dc62c4e5389be394a51dc17714751b8e2358bd685ff0c6417f46238c461b8a687c0291a1d231e34688c68d3b05dc34e4cc983ee3322733c57109ad044e2d1811309c93996197858c94fb29f441e4e338b521e4c3df86609bab0ffc63b4ced8ad22d1e26a84d705062d1a63bc1fd0c7907960f287c68c7f1a4c1ff863e8e030fec1ff882f0fa60acc38088ba93eb0e0c25b8c768f9f07140a48d25020e09fc0ba8a96832f07140a381210332065c30d84a704f91af625b87cb0f9e0e0c4fa86bc917b375442046bd870612dc35e88bd051e38cc16e84c70b2a33b2199c33b0666187239cc8070ffe201440087390ff937d66fa88049cc71f844e987fa96e72dcc1ca4e618d260ffc07681fb1a36009c6384e5f93ea251272ece5d05aa394c4268a35107539764428847106a22d451a4e5b851e0eba517ca2f10d910c6441886b1072216c2188e599106167c445407187fe01c425286389b5b009c6d64cd599aa201272bc33b0b2539560da819c9ca722d42cb887e9ca310cc6ddc3f107450ca6194838088630e0c14783c71c66335c3b5855d0ab610c2517c84d10760a3c6dd40758d1e146428d800f03f603b41ff8075096631c40648a2e9c9f0f1c1e787cc96df2dbc3f44431921e10c44e84d83851e360a218c43107312b566bb89450ed6230c3b087c30cc237a41478ad49c9b33fc4084e4b906616a441d4d7d9afa21b2724c8450b522132723c16f02e609ea6eec5851bb910c604984309c8b079c40f4e3b90a6165c42b4e39856a1bfa193c323064d38d640284b7100d38c61b1835f050d31663418c5880fb180403e841895af12f456b475986221d6270cc0bf019201d270ac1bf04e933ce1e28cf31bc9383e0f188b89c1b0e0c69387930f3d380e02888ae9c0303ac2584dfd83ee09f260fc313183d37ee126802a9963230c3c685a3196205f42f5444388861106220864e888715dc22188b30ca537e60f382351411357e59e8d5e8883110469986509beb15344044ddd8882193a6edc5770cad1d5e0df8d3504e910c600a8757086133964028ce5101d375642382d51095374642b82d510b52ab61118d350c022ab26e3c1bd0b7a338a6e1c289075d36de69a824104f536ce21e83a282ff023c0bf4da982c219126cdc3c50745366662d861f19392f060fb8bc09b2f0c4c3ac4d898ade260a6c0c0a300392dfe11c8b7e91272ccc4498d4e9aff38bc331495782a6255a6b8c5bd037a0904671827a9adf2f7c40040ad815a09826a7c565043a1912653c10f0b6232c2193c327098d328621a833c991f1ea4355879f123e087c653864697e3247c3b0856317e2334a611c151115106960d28c8e983b0c943214b7f993e308a5a9c42d17a6191a598c2910ac6131a17fc34905fd262634a80ed1311025e05d809701dd2c861bf83e3095529866a787cd07b220a23c5c46d08350dbe3bc87c285c30d0c1a6878b0eda270a0eac3cd0566075453042df8d421ccc16f40b7816e0b8218fc10f16a50b86056806085bf0b7c170831f06dd2b0e5d6857515852c2e11b8824958701fc300894e9567198c32f8d1d0b3e38ba558c8b50cc1295e4618d949113365c444489f861a227a4dac47f19ed26562e28618930718046a0496186260a1c2a083631c45242e4b78660915722ac300841a915701fc00e87bd860e1ca630084188d93106c20c807f060e0072338c02b0cdf0204189841e8c0310d46fa452187ce359a265c2411b1111963b283a307520fcc59e4413861a00aa1b3cb7b00390ba656183ba84cf0ddc133425786ee00aa09ac14f05920a5a093c12704ae04d419b84331ba10a5e0158081083d095e09a84371b8e095c09a83370502049c209842105120a0c15582e90a060eec5598439003a1e3c59886c91b46190c3da8763127235c43de8d271081095e09a8433024e13e427f84fd082604d419b842105120a0c140841f0136) (q (ReplayFast.packedGroup 6 0x1cc207830300fa26cc0e0868f038e16542fd8097082210844078811005616ec16e8ad51b420a3c6c1875f0ece23b43548deb09a1071e039840f060601f44d981c10d1e203c408843104ae071c0b8861102ce150c208848d1d1e368212bc25713661a3c30c854b091a104620883ff095512362108738886301f41818073081e26cc407868f010219bc40882dd15aa10c40ff8059019e123431c4431881e19bc040880f0d1e0ffc07180cf008a18e40f08431100a076437d87611b0510c66bb8e2f1c6e16a4186880085bb1f9440941c180fa01cc3478e73086201ca04bc0270cde178203ec0730d1e146c6ea807d08d211b4015800d0606025a0ddc61b091e18d204bc1bb08da11a428d868f0c6a123c30d861d191a050c0ba810680fb01cc03e81bb004a1a3c28d8dd5001a0c0c2078097180635a42708a95028605d43008d410b21025e039807d03760094014868f0a3637540068303081e18d431b81e1038201fc04b86bd15560b7464685f5028605d430042dd8c360da424d8a21033a04243ff8d770ede21dc42e883b10da0a3c16e476f9aee20041c186a30df624c40ed871d809a1f2235ec68f0a36375427085950b7a1af4426888b0c632b6431846bd90021ffc1c187fb046e1af20e0c1c10836180434e88ca838306ec28d868f09c218740ca849b119a086203ec0730d1e146c6ea800d00fa00ac1bb84110c020704563817518fd01f6039851b0d1e009c040871d017e01f42f087010ede12c4309861b02e218023b7c49b0f151c0628d88ee80fb01cc380856f00f91c06039868f0a3618d438081c100f91c06040868f0c3a126c20d46bd900e0f14347870113ea1af238ec0810d1e146c6ea8059019e18d4246c49f0f150c0e03983030e3a1234039430380e60c0c28684550d1e375440887ff10021fec4ec87c6860701cc286868f06061dbc2468e728edf0ddc286868f1baa104421c86010b16070456344118962025c20d430380e60c0c208876e9443053c364476f891a1c76286868f1ce5123628684318d1e0ffc31a44118a1a1a3c6ea800d005606ec2c1841108722ada208c1bb0a1a162c00e84e1020232340a143038a1a1a3c01380250c6a19bc6ad85e10872126c2c5861280e701cc234846d08221a4c181848d086a180401581b51b6d0c0e039846908da10443498455080a257c181802b117a09042188a2113e20e0c38e8895181e1d043b08cd48e3b1a4c31f81fb01da0ffc6388523027e09f2181c07308aa0c0c3b745df83f603b4720441180e61154202871d086e177c38e860100e610e420884550ede22de0a88bad0a8d1dbe517876e8e3b01cc22a88b70e392dbe1ff8bbf0a4618d245bc8b700e611542028a670bbf22f421885df144321dc42e89531b9a20ec442886d134e31e451045df8bbe2aca533c685088528be74d8e3c916f01cc22a83030e3b1dbc74d8e76865f1a146ee865286070c4c4f6407380e60cbc45b80c7117a0c0c51789f1070635dc6d1871d10c6396c418471d93e20e0c38e48b78d2618fc1ff8bbf0a4522c60fc8515037e040431f800d0291183e26d88b109a90cbe197842100e61a4c533800f018e0c0c3078e61116e187c4a98b6f116a2eec3da876d13be13441c188429777363c32189ff1b962112197c073065e090c120841308310cbe039869314ce0c0c2eb832e916f201c38ecd950ffa1f1c400877105662eea197c41b0832330408f808100fe085c197801d1caa104a197c01b065e22da307c875111621f46e084bd0c1d0c0e06383030e3927c66e88852912b1f543ec82d50fa50c0e0398c8b060610e43008bad02a237dc3c784150d4d1ece1898c8b0c021a743c74073818e101403988bd08621c745178db9042b38bc68e823704291c761898c8b086a0aac3cc87951c620b42318c87710ba20ec66c886c8c1b19842efc7c10ec6335210ac2d5103501ce03986010842183406382150a2a040426d84d70512152c2ef884d12a63734442887f112a222a2efc8b51b7238bc71b84bd0c1e177c321460f90b6212c41c830d8706397a10ac7f9042a1c7206fce2f1a3a38dc4f889fe80e7330420d807f0832037c02d830d060e1b241c084db0a2a18bc541800f01de0ffc03986310955183664584390c022eb461144db89b605d426a40df818e020420280df117a10c433787b3145e177c49986428bbf1ed43d7876d120a149c307444181021e2a218c43110e9037e74b80df0cde177c11884410c1a36e645a8e9c888314546ad8601020211022efc08100b2033c24f841a81bf3a5c06f85df0c1a22d46dc82311d3b198474dc7c11d331db46ca4db981020164067841b094a2fe22efc0810a2a18d46ad84a50c02040402c80cf088336e426d40df804e00942ef83030882037c5d68d0300393a5e1ff802701c6346c04083ff1d2a003c20d841f08720a0c0218af90c6201da74ac1fd1521110601380250bbe0c0c1c084ad087218045d68d02818f1a1421b89c50882257c1158d33066a233c25884ab018e0ffc0774ce5900e33944084e938032005c2c94e499c92210a4f8c9f113853a4619d858e82ab1a1c0aa895e8fcb20bc4188e4b19561f92747c5531011256602b895892c7258c4e04e8d8c8638264048553100935fe7048d7e9d070eec1de82851d053a2e662880892e307f44b84dd79bae270a744c86f1956) (ReplayFast.packedGroup 6 0x6c21a8d408083010423383e500e61a4c1f68e8280e70104039846707ca0ef466f868f0c6a18e474082850a1a146c300841f026a3a0c03384b30c0618446ba40738082119c66f82bf0082119c063807319be0ab41f28e81084208246d188bd01be073443b8e5d10d9073610a81cc81bf222c6e080de841301042338cdf050a0f947408601026a031c03988bd055a22a42a4854b0b2a037c1048877107628d44364209842a183206fc83910ea28d4435407388ce031c66f82ad07ca3a0414284210872180445b828109b6145408f87f901be0732020c04100e62ea4039869300820fec1048243048200ac23483731bbd0826020807307f61a4c532815519ca01cc3498b13008101ce02083fb00e61a3c4a041c1817e12ca0a5c5270295059e25e8532823f21d44458883104a1fdc43e852713b636f204bc88b10d6220c41287f70f7621f2039c041023e08c4039809702ce070410482bd1021082634284370ca6193c699820911a90706020811f012e059c0398a670381025e0398041012e3392107c875111620943fb8e591d0e073e08886a4839b2ac43df891f1be1059e1fd800903fa38640b3414b9b3e207208fc04100e6047c04b81c100e6010408f8097117a20444f88383029635dc0e68215041d07364128aeb0a4d052e039811f0082025c45e88110a3e052c22a8ab30f821d0c0e3414b8082047c04b807307f6322c4fd863b0842152c0f0824f101d047e0a5802500e6010408f81670383204473a880b19c220120b3c3fb0a3e00246ea81fd18de12a4638411f829601cc0208685086e194c327844319b608a42eb8e65039e070408f414b80e601040b380970296147c73a8811042a073415ecab11b4622d43e1880b04d71e34731414b8082059c13585d7029600ac1b982bd08263812135c167028a00ac18884690082025c03983fb19161084300878f0a9618ec0f0880f1022093e4f88895042a190c5a888ba82cf01cc0208167117a100473a8811042a27c41c181cd1aee083e5758ab0839b07340a2802b06e611a408282bd19162af43d984210c0216540a881790cc2152c4b741679366031a04bc3fb0d0a10dc329822b1a660de43c8407380e6025c020851302ce101414d84d509b6152c30086c90b1e115418b88111566203c3e087bf0e86247c3228643012a071c40a821d0ea9071e40087c7033b0e0c607416786260a6c4b089af13d9052e1fd846d010201640678635094a1e2a0a2c46d0cdd01ce020807300f9025e21b832e80fb144c14d8af880eb08dc088859f0d4901ce28983fb001207f40a2802500b6364a020c07d00e6103c0208243048201d40cb880f005626cc3ff80970b76362417340979c9a059a03ac68f0a1a00ac234809706be01d4563857f0b16180407585f4812f0ddc234861b038609ac30084b0808301cc207807d0082025c0cb880f0ffe052c2ca85bd02cf35dc3fe8303100e360c3af88ed128a13420a5c07300fa010404b81970052103c3ff880f05a206f434781c702ce152c4088809061a083c127810902960672186c5a9100d083e3fe8d77041e0c0c40389631b05083e437885519b221920e0c20f0839059e0de8c8506fa36dc0758497094600745108410812f06f4347850d0b0636dc075858b152e18d2020c073081e01f4020859502ce065c40789b3012e00ac1bb835f0b7607042f885fd024e328469a8b8501d60074404841102961ffc318824f9aee093c3fe8777061a14ca208c1051bcd0c366bb8553060721441868862838301cc020807d0d1e26cc04b802b06be070420c87df0c69093e12787fc83831a3c556826f0c6d059e347850d0c7e00340b38ced0bc211a41af80750b062b1c69a8a8d0b1501d60e18728808301cc03e868f0082065c00781c100ea26cc02c8a6b00560ddc173854b0c0a0c0c69a82770c661234255430380361ef2173c3771bc222aa03ac07508da177a0e0c68f0c7e26cc02c8a6b00560ddc30d81c31155065e347851b0f9e375400640418d1e143431f800d02ce01040cb861515e6070c081419786fa34d42bf858b0c161804075807f1872029a020c61b0c26070c2be858b0c0234d4075807f0082029a0b3c68f03f2065c50f407d82ce01f4039840f060607042ca85bd101e204416e8ad51b42093c3e0866117ee38bc7158cd883771a3c0dd41c1838211540b3802905a201f4039840f0606071c407881105ba2b546bf824f0f81071e0a985430ada0aac3ca41c182ce01f4039840f06061a3c0e081c70462064c407881105ce180c2a1843085cf20441188d4b1b1210c20e3c1c102ce00a4168807d00e6103c18181c70c220b9c3ca880f10220b7456a824f0f6a10442108e8c8823288408f424f8ec61db46c18d84838f1a3c2088601029e071a0e0c16700520b4403e8073081e0c0c407881103820df4155824f04621e54218424f83820df4347824f04af126c31a424f9442106c03f801d038f06dc08fc11f03390706347861b036e180420841679366071c0b38097049d059e0e38073081e0c0c03e89b30382203c1278811017e13843178257084218040b881670a860b7456a8da11012348440344e180fa0c0c039840f0382203c40881c7049e08c430184410c02340c218c2dd15aa36841478d87100e1f04745425790221a3c31786190842152c6c482dd15aa36846368806838f))) (q (q (ReplayFast.packedGroup 6 0x23f420f83e71725180e28d84bf0d7a180c37fc46b057a1b8e6fd866c8d7b1af428d802b08d610dc46886e28d7b11ac33684371a09180e43e887508ca36c43cf885b0c06212a134c269125d146e35e846b0a3517f61b681ad0dee1cca24ec46b083617f424e83ba8d7b1af440646dd8f6a1db437f46bd901219fc341846b018e009435e824b05d20ab453685950dba208443884bd0e53138c4808dd88dbb1a0c01286bd05d20ab436e86ff11861e946e246dd88d6031c40342e988d60ba447e46bd901a2004232867f0d0619dc35e86c9101222345ef84bd100d12fe33b880e80430e0c1e48bdf097e00040108df88d93212c4228843102a211c2a781e70c4e29a42cb879f0f4a2e7c48f88c31c722e5a35ec46b018d1aa60708dfc8d4b15fc30b468789f213ba062c0c9018a17f447e466f897230ea000c6b70d660004337804f171919c6210889e8cdf1afc34b804f185d18c614789748c5f20dc14788688c332384080801c8c231b7407e460d9a6a09da301c3830f2517f6142841e8bbf093433945d78ab2203a2e1c88d101907b60f687c68b8307dc566449f89fa127a197cb3d065d1646404880b1532203a298c3f316e1149e3418a028a37092c33644e18c4a232466944a9948e194a252c0c7117e2f6c015449f850613546e4860e892f34f43144133837e09d4099817888cb11ac2198cc108c906d611181b504e9124e08d8d56891f19ec31a447f8ce200aa21ec5cf005510c61fc81fe882f0a0c2a4441387f22efa208cba51b650cbe6218218861b10f43298ba518890af623f894a85570acc08881e9009a1dcc4dd42978b9a31720ddc5cd0a9104161258d36818f092c686405b80b6010433d846b154e01c64a58e5280b701c402080c70a021a4402d89b30b8606f44c68a95092e36da063c05b08da016c08280c700810416038805b008204142088241005629741b08bf504ad041602081bb0a1213ec082858900e2016c234802b1b5e1804038804100b611a401582410d2606ec27d8589024e368c22a8297050a107403f801d067a125c106827b1016067c4048a7f10210a5e1208b65050e105c18386a68377010402d8257088600ac0e382d100e20a1434981bb04f6124c31a41bb80e234d421a88d280e30104038805b08da140412b802b0b86071c0dd425786c20d94277407180e206463428437138a34cc1068307083901c6020805b00e2031e06389b280e3010403884fb0a1220144058811027320243fd87e1012f08dc3dd40738f36190a038c04100e2016c233846d05a226cc0638097050201cc57c40df87fe3a52039c45501be0ffc03940df9d2a01ca063c5cd1cd5025e020807100b611b4168802b01be0a041608285038e031c08285891b46016c22a8139012e190c6da8421043610740bc807f003a064419e41c7831e062c2784191891e125431a41398f6a1ebc3b1890518e62134442887f10da319c41d40df8322065427840c780b6119c22a80c71baa01ca063c46708aa124431d81fd00e7204463987c10e86071c3ff40718082016c1b0836509de00a45fa405b808201cc02d85010d1e17041bb82bd0c36184c0b8872880b7010403980df018e016c03880290082093c15e8419086a1804165828709de0d6409c82ab1162047209cc63f0d260fec17a8a650015016e020807301be031c02d807189f61624093841280b7031c02080730052009c12782bd0832107c21a860115061294165828709de0d6408e84ef0b2a0a24210810900b601c44078139001a0aac08084d70a9605c432181490f6a078439b86fd04ae0a5c42e832f102d0a5e53c89d084af2d8c41e413987f60bd409c863a81bf0c442e587590e5101ce02080730a0222ac2188257052e0a1406f42578d1e14040db82571319037e02080730a0210c4252868f09de0b4427a85950b860204084811d0c6e18d406f81e1093e016406782310d4a2042173c1510ade150a039c0c700e6010429384fb0b12142408284a5061a22ac6d782230056020417344a5859a337a186c0c7008201cc293850909f604142c48da30a0e0c3404b82e70102085c015851b084218040bc819f1016190c3d789050f6e1e343da87630bd612946df84a91cf60a3c270883a8a371b2420c8179050a2bba173c50909f604140638589083e106c142860105ce053c6f98218861b031c020807309f6368c283850904360834466841f08420be404b86470f6a1edc3d787630f1a1de4482830d0a361292186c30d1a3a17ac6d388d91c6e21fa04bc0971115146e6df84a90a3639ea293c07300820c0c21882810582180426d80c71b46108440788050c861ed43b1880b0ffe202463387fc80e307f4038451b851e20ec41a84e18b3220ca254cd1d095221344a98dcd145620ea254c65d18e5129658b886c812f209411b8096861b204440286610f7e202c48f89ee828b17340154073818e01040398983028a0c342ba8313005617343cc449b89da185a221c2d1128e235c278436f8a620dbc33044318832106c040828505a1104e165889a882305543438924865f07944db430d8cde2f1c015430389ea13bc0cc85dc85cf17745fa42d189ea323427742bd86be0d6c277424f89e20d8c27a4215854a34ca020c04108d62a9c33d86691ca60d7c518420986aa12ca0e6cd3504f104d6725883081bf1a3c28d8dd480e7) (ReplayFast.packedGroup 6 0x258634a8e0085db0b0414c82ec906f11cc60b47db859a0eec23783b9877e0ee41dd46238c4621643ed83cf106d254e6888d46817b02f4256494b89fa251612b82d0928329843ed884907aa20da49fc2430055093e278824f0bb924ce0668a38925316dc2b6837d0c2d24962b6837d0c25248e69a824304f5248607683fd0b8124061ff88f0880712c4257837f080523f63f08ae30222290a479c321145923b61e889f890fb0ff4004887c8d9b1b3425548d5984223d46124825904a2054328838516ea3202469ccdf115722ac1df48d185423552466c4470ca5232e32f81870cc523260fb89289183316433d8bab116300ac23a8cd0915711cc02b489f8d0a08ae0998927089a08ac329489b87ca284244cc6850561225614787ca8bb30e8c1d283390bb109a623882688aaf10ac2ab8642911b12fc456434d87e60e8a18fc95d0b5e0d3427440b587de2e82002c79d0df204440f587a51186076c0eb80b509d22d6c4b386ed03aa01340278ba70d2e001418f42b1856204ca044c38908b20c040444883846e1654330487d86fe147417a44e791e60e244d382b3140e116c273486b8a0a30c2158c8b30561034636886c700c20ecc06884551a3520ee612845915e91fde1c4845914190966155861f04b11f961fd851917411f7e01e80e900dd1f3e27e84f28f93005c0a88d188f7b01141de464b8c96306a3d9c3e3127d139e02788c109d2139c2d18b048f570fcc4864795888a29da1dcc3b901960b423c8caf11a2613d23c5c8eb163e015446e477b8b3e287238bc4ab09661b3604f80ee8d3f1a4c1fd8a648acf248c31343378d3a029419b82831af60072262c91f121e0e146068643072a059404883250d3e005436687170ef6159c26282948acf243c1c28395064a1d2c1478567007200bc351852d14751dce0178a3b16fa0d24180476f87e22db2369c953004218be369862f10791d9e41c828f10d51d7e212890a8dff08dc40c46d38c5e298a328c825084a2052327c6d300c512a622384a88bff190c323831d010e34ba209c685082515e61df8c55077513062108c6486f70dec24dc3df170d104e1ef84131aaa2e1c1bdc05701960a043c342f18ab632b2158c6530af2112a114c2b11131049647485eb196e056c0928ac482e71a14099c6510c9e08a422540e189821a8a036c00903ee051c0e28d61199200ac070806d02ea05a40b98243026501b600481c503ee3584664837b01c2051c00e810705820a6c178849b0d5209fc06480a100d9126e2ff8d5886f7006400d837b020e0a942c5849b05e11b2625b89c88d7b07dc0048cc28ce3039c55a464b93aa2c42317c3850706213a0a3c11b0372051a2edc029004a06e40a3894704e9146e27e84d4893b193c19a84b489030d641b284b288ff07f45ff447b95420ef2235c7c112723712232c817079220521c9c7c11272306a19fc62f10910ba64838dd88043119402d8020857b15bc3d586148043008415e85cf08d61d644c142bd804239b423f40c58de20532010c80d05d2146c2358481004224bc23d866880430e4c0108bcd103d00861c982e90a36120401582bd10de215406281e7136a21e40108561067d0086437887908ca211442a83c913ca1e744b386f90f3e247c0f380208727127428d80c505d20e4c2ed89b5179a20822edc2e90a3639ba24ec51b018a119417483930dfe120401589b5108e215c1e489e50f3e363c3c9887087271bfc232849d179a178c3208393102e383440e449d890200ac6ec879f123e19c44ff43938d9220f2174c3930a361274040802b05920ba224fc3cd0c490e4e34180c50726127c4378e450bb50cfe2328845079218943ce86f90f4a1e343cf891f121e0cfc3388bcf0c96087c10e86bd17aa17bc1298a088d7b1acc45785df80a22e6a2edc465108a21541e4867f10f218943ce89670df21e7c48f8683103e0d44010c021097f157c5f44021923e327c010449f8726127c19f86830cfe119406285db0bbe20f471d881710ae0f4c2a781e7097d177e341867f0c8211941e486c8897f2e7c3138921172d0e4e24f80c50a36119425f86030ba6009c341867f08ca177c41e881710ae0f4c0f3882b130e2144627839313e5177e2e9846b0ce608c401386830cfe119420283c9079a211c40a88290a9e079c1628373130e381442082830c4e313c4f98cf30f5233ec19187e70d5606943aa44bf893e174c235867304620cfc01386830cfe1194062851b0bb6211443c8855103e39141c189e50f3e1e943ce87a9121e1e3437c86ab011606a444f8421072a177c4c384bf193a20ca2efc8790c82368c432829103b22f3c70144bf93ca1ea435581a90f3a1be445686d7097d176e06286830cfe176c21085df03ce267c41045df8c521e7c48f89ff1015176e44f849e897f12fc028804d1892035e06b8260897f2fb45a081dc893f19fc28d846b093e176c2ef802a893f1a0c33f8465018a146c235802b010212fc2208421083e223424f4603908a0f2442a449f8c82180c41e885707a627cc415849f10a1180e32083c9079a211c41489f3093e210225fc51b018a00ac34184bf10aa180c40b44bf818a146c015880908ca1ffc30186830cfe208425f8e130f69180e33f89e50f3e247c40584bf810211ac49989fe818b146c23584bf0c0624bc33480c508f700ac46b835f08f6)) (q (ReplayFast.packedGroup 6 0x20144588e53049a35dc1b9848106c612ac38b806b0842202c17782891346203a3b3c67b0cd919ae33d84711226332c66f46698cf61276335866904962232246c4470cf6233450681050c7212a41d5cd33075601a424e4105916204144f88771137a0934125802b0cf6223433485c50b2a0d64122865b07ca0fc436983fb07fe0f14010898f0fa61d9c0b9854b14a62ec424684b08ecf212c43a88391b461d9c66b49f18ee2227c407498f87ca0fec1f8882b109e20f442a885b02e6227c2a588e5131d1dc64de824d049600ac33d888d0cd2171445881050cb60f941f886d307f60ffc0108a570ed61dc448f86c7149629ac427883d13e22152535c91f149629ac3c98a7494d71904437862113fd292e525885694af0fec08283e5137a0934125802b0cf6223433485c5116236524f8c42513fd26f61f283f107f60ffc1e2867b13e229ac08289bd0e8b196c369866d08aa194452b874494db196c3698a6d100d29de0f487c694eb20cc5f187d694db202425e8c4c937b19ec4de8a8494d70f944004a698cf6299e69b8a84820b19ec038c071020a223248bc3fb0a3e123a176c8010bc6130c32082ed19ca201c010848f1162200c28f88090712245c3f042ed8a0e264c14c83a309420bb2260c761123e131c32182890981012e1c4845b00960eca262c42509891a7e2d8869e94cb1a540e2837f19e9298e210856694c32dec68845319a2214c2448c389079a22424cac67f147e223433446818d0226522f0c615158e178252ecd11149b070c4914945877e0eec02a89449483237430b4a3b87fa314a51cc463194528d60e1801c8187030c0414a3187b60b3c1dd495d92ba16bc60340d98156036247dc5af11f5241e4838c20945f117c11d8662919303b434a88c894431a1461548f187e223c248dc3f112350cc6198864e925711844954a0f858e2a2a477c50d11dd283633d8708941319ec5b7455d8aba03ec58d4a078202112a4fdc47300aa1eca4bac42d006e26922d5cc1b0f3e247c2158c1d0e69155e64f85570d662dfc2d586608fd72fc465a88ae8f9708ec526475f8b4e1a7e11c8660898b243c2628c0a8c9f0e041aa846f07750e5e3278396824b004c09244e7879a139a16ec65b05b919461d687ca839b0f4c0e6463f8b921502319c7eb084a1f9a206c65110310a2e180840c839b0e14211828b141d07261ed890c831b15c4407418995862eb42b985710ad2152c0c489fb0c6622c44078515031a18fc175418d831a1a7c175418d831a1a4c175418d9022063440082310c5e07240fc80eb039906360c688108c67062428a89fb12ea15c42b4891d10222b0c2a5880f136606320e4c1c908b2200a0e4cab30f821d0c3e587c7079e1ff20c4c07d0312281c458857115862eb42b985690a9620444078a09031b200c593875f0ffd06260c68231140e2eb434980eb0aea15cc2b48d3504f62be40e48bd90312105a0c6c07d0462281c2ba8bad0ae615a469a80eb170a07240c48693031a311c319835694131a4c22483f106af03ac1ab4a078ae222c42a585691586083c4fdc9f5175927e63fd8e8712b32564403420f936620441078b2713f23a1c48589590c4127e658c88190ca2242a4e6cb0b11151f2e4e683b3134e01343e549f58892229a458c67b13e2093412588b093e319ec336866b0ba222324f7c459046e205a310c62110851cfe1c183c90e7e306a4f6c383079224b247fc0ed07fa12b21c8c61f0c860e4426341eb83d61e943ce800511861be44b38be51376014430f88ff069e2a9436149e58d260fb24eec459199e30824edc471077527661598389097a325a4eac4af096a11d41c049c993ba22e24e2c03d0755270e27d870c8f2313ec3c849b78a0e0ee24daca7513861154156878693671fec11b881088ff016c208876f1ca210cc6af441187f211fa1dcc3b912910c3602d841107f20c32038c0710cd926be0418218931b1f8448b880892b3137c3fd87e110222c9c11b81ce91a3009c07284731a351b3624083590d99027e04f80ef817e346a04fcd1b013e03ba31ac63517f618e242fc48319ed173e2e785d100550d26405834910091f461ef88d08c7b145444d450187d20afc1dd83bf019625620f2c1e50ff50bf6280868f07ca07fc31e42fb85fa0bea384c3f10e1218e2155c61f071220b43f587d10556217a0aac23102a9261e40183850ffd1cae610880083332ca4402418b8332062c30a43b987d2141c1638b4b06ca0ee233ec67d13cd0d263fe8c670ffd0bfe1a4814d0de21cac011845f05fd027e68d8019013e33aa44ac0ed0d2a09fa3e6c8950f99260e02d880292eb0f9424747478e8e10222fcc44b1865047608e85f8911b11d4446479195f20a043c8418d84f209fc0c681c8911b11dc015470d85422be201dc06100c600b401d45f989ea17d61408af8818317ec2fc84b5018212aa2ddcb750c8516e625b84bb023115ae38687b50352327c44642eb90061fec40888010ffe11642128ce685cb15ac40782e50b722042172c5bd0b7600ac05f80cd0b2a152c118890b084217d20fec1fd0286003417282eb050d25be34e85f492c7172c52048658cd219ac51f8863819a00aa052c03d014a0e92417c3850d8904962ae81248fa7219c41788630fa621941598ad1009a3062453c3f1121900d61c283d51816327401b8035114d) (ReplayFast.packedGroup 6 0x223437140b5816a19dc69f894d04d237ea05ac7fb00d6203405a880b0fc2034404f87c71d0e20444d98191021616542d385a5195e1e943ce87a90dda24143558663145e115401186df030a1ff400181ef1a92275c07f8109098614a42784185858e1ecc60884f6816b034404f806b101a002c3e387fb1d0e1f840e08811032206141ec83d70ffa1ffc1638503016906162ca87fb102226cc2f18caf0f4a1e743908905126a28bc58f87fd0006075c084818512f20b7a0e0c5bf0cea253443240d180d6203438187a91b89027e035880d0f8e1fec7438803013e0f4445187c70042204463d87fa813f2004035880d0fc21fec7438803004220440c887c7013e03440d9c3e30ff903462ca8a170f3a1be449881091535027e401880100d620343fd8e87004226cc3e38a0f12861ff402289b9142d01ae0ff87e100d6027c40080d11006016c1ef82cd0af103460ff806b0fc2027c40087c701a20bf440540d1900203442f18139080a200406887fd0ffe261c1ea83e5035e18e44028685101e063e2128a2a813f1f1c0c787ff00ce1f1c3fd80d10ffa0f3c0268811136623541f888f1100606bc40589e3013e20120c7c0d10ffa0f3c026838f00ce20444d988d51305034628383fb0c7501ae0ff806b01a21d743fe40d180d6201c3e387fb0fc2096440083e501a223bc4088b27031d01ae3f0880703fe1f1c3fd806b0ffa096440083e5038101ae40381ff0ff61f84035880107d2083a035c8070fc238d40d98041130e1ffc088800b0f8e01341e58749055a1f9403589f883671f8440381ff0ff63a1c0d9820907ea083e402863b0a32202c70f806b102108263f087fb1d0e07fc0d988070f8e1ff412c880107be070631d86390d1e148a0d9c80702221f1c3c087fd0006096440083df1aaa246424d850d008a202c4eb8be50dd1064632d89b3114a201c3e38dc50f3a241437c81d90cca22ec022845510020b341e1418f83fe196c4d9818f05fa202c33087c30f1a0f940d78639100a398c34285d6831f1fec743865b13661f840e788068297231445c41438202050a09cc06902660a041f280691aa904ce1f288d2823f052c26087be820b1fe445a81050c66103431081ab023e10946c68ded108a08dc50c854f080e0dba08fc8611c2e1da457b4105820a38bc11b8e371c3a3512082c8b51562242c3e0854f0dfa207c4378e0f0fe101a61f28075020a1a1431c8b6f00d21a141f28133032239f415882cd07762ba4143846f062901a634283e51552111c03484b506623192082c11f00ea279403381050a123392082c11f00ea148c1f2800f101604f409c8639020a01543fd8e87046e06cc0c78804836733a416681b309ee1154084893c827304e409ec067102104e603a811f0a46202c09e81391009063e04f87e0827b07841f282cd07760efc22a846708e61fb40328ce916ca2f1c2a484f70a96105c17c81091a5624f44128818823f01d41f28067123a226c4b8811f11161f6c710411f80ce0f9403a880b100a204416a87db100d027e3dd880880eb0f9474a8075013e0f943ed409f87ca226c48e8067013e119c74084330081027e386820f0a962d1c08f407587ca3a54405809f0d26019c27d88110ff6201c3f08e8700e9047e684811e820b25ec1de409f87ca18e40f083ed09f63a544ac80678cf6041403588ef091e18e428980d1013e244c03380ee813f04f4400806b0cf60344082863903f6123c28a85130986008404f8b01102620644ec87e2813f19ec035810511f2201c035889f027a200408288ef1016123c28a85130ffa1f8404f880e827b22c440440ef88e20eec1048d1a81a303bc33d81050c72008462c8bb5111a092c33e819501a203ac13789ae81a303bc5da888d0cfa063c2ca824b020a01ac33d88f908e223bc24785150a261154405870b11821f74010827b04360344404813d0cf604140778bb500d61c2c46088f908e2123c28988ef08aa1f74010842103820edc212884f105a393c53641c1914e01aa068c10501de19ec03588f911de123c28a84710a261154405870b11821f7423a863903c200840688421114e188209ec4bd0a9e19243da876d0d8a0aac26840d190a620c443787d50fde0aac2a78003079e013406887b90c9103be33d810517f201aa04fcb9515a101ae0358669020a19ec04f85bf0baa174c534888d0056009c077409f8cd2041433d848f027a19b40cd809f0b8a17ec0e0802a813f19ec0828639091e01ac3348a090a4607e404f80270d9904f633d81050c72123c035866b0cd2115423b888d0cce17442e38a090a4607e409e82ed0cf601ac5048d770cd6201424683b70c5e0d8c1d7462f851e1f3441583cb0e891236082806b141235dc4028a0d1b462e0c1d742ed804218bc1d283a31a16358c4ea413d80d619a444685c7141219ac23b867b020a18e42478523027a17440ca818f0cce115421082ed1b4616243ee87391a2205e410d86491d321ed2176c021089a112c04186ac80d7196c33582ed0da619a4035888d0baa245c2e885c7100e263440542ed8cd201ac44685c70cd62014082848d10160bb440743638a9604cc6d1406b8cf6280c3b3866906c6041448b867b132630b431c866b100a196c458824d02e612346668d7703fe235c2a586d306e612040358dc305dd0d8e082867b132630b431c87670cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x2394402415599c61e420a5c80f0d0a28841fd8a110c72147c0a581fb081e019c4fc414b901e0fec508851f06f605542078a2107f6019c508851f0d0a18e40f0837b0d5e201c40881cf10f21fcc0a58af6839f103c51083fb00ce284428f86850c7207841bd86af100e082440882d7039e1fc216bc2d707f6284428f87e085af28841fd86850c72078416b880686f71a141fd863912b62842068c37b01a119c64db813883f307e403e44858056121473844078a9e1ddc3da8ad7080e190a326c03d0bfb07dc338454d9a66376a162c2c506ea0bd2134cc8506ee0df4134802a8907169444b43dd99fa19821a3c285068d06be0ff81ae868f0b2471142e1819a337216bc14b1b790a8e2a6881a84b7120c1ee41ad8c9a00fa0a1c1710285060600b86a502de23820bec6bf15d9059e2878b2c814f00f4053415985462d52094c167097a167c094817d139e05643bb87750eda24e43c48bdc82fb1f043e1876d12721e345ee4167897a167c170865f0f821efc3b6877509c60d1c56b41298b3e04a40c089cf02b21de43ba87b70f12190c5ce85e882b305f412d80b9112e167c56b816702b21ed43b689391382074431341598c8a190c04a8159063622b20c0c7bf0f86247c3ba878d0c862b5c2f4831b06d904a612d817d0b3e1cbc39981810d7e1bdc32f8afb143229fc11d87bf0252247c3ba81ad0c8a05640b3425b82fa12f42cf86611216375c55f836f0f821efc3e1831b068e1db449c891f0eea1e344e086250c8a059c2f585e902b2096c09482d70bf9060638c86bf0172118c15b8dd682fb12f42cf817d0f8630043e281810d5a385a0bec59f0f1a230c2f5817d13811ac604a87548d5b38b43c441e995c62032097c8010712200a096c111000607a439b86eb0eda04b4097811502b600d21cbc08d006e0e5a2ffc74f0f6a102c2ff84088d5308dc02688d510051a1e3b588c3123e1f0c64f8a2f115d19fe400880313ba1ffa1e7c04d079e20ea33ecd11175d05164b1814487eb03b41f583f518a519ee06183be85731c7c15c467587922f4c697402f884a0e142ac85bb0c861ebc4828711139e00bc20543f586fe359c1fa8cee8cd730940e98c208cd303b451d466788de28c2332c4f905551926346844712bd18ee16686868c67142c16383eb128918be4b38b11009e24144f688cb16d118ae6e9882b07a620f203dc15100f60c2400e4621850a1e62139c2731a4a0522300c485154517ee2158ae6800f1ac400345978b2e2e7a2ebc79f0f3a247c4828645135219822e8c8950b8f34d42e2c445170103be34180ee8b7f15345cf40ff8cfe265451f85c501fd148e6888b2a8a2707142894519801207dc076892118e2032c0648531037e1aa2289c1f7198d13ee288858289b711544c444d185320e8a0d9c569036512a63e281ac893b03942518d5d1909126e1898c1f0f1e1802247c4d509ae0aa408089f5003912361f888ee88ef10cc45342e38b1615fc708418587b20b8c0c2447587de314a22ec3f307ce2d9a228c0ed112a0ddc563861b159225ba21ec683175610f2085c6830216279c2e98cf0887b1a0c4f38c59087907e60fc8a90888310a42b3440d8d1a11421fac1bd0d2a03b444a827d0d3a352a03cc07907350fa649d8642878336dc01543b78542136a1d7c38f00b50eae219844080c70234048806286c7197c16f86608663329c2d8823918f90c662b189a1166100be2ac86430f5e24143da87370cbe198c46585a50162225c393802f06320c02017c9a3073600bc58e42fd8d2630aa176c96d19010b7e4f786fe85ab0de415282f685570a8426a4207874a0e8c01e8577040d09be1ef88ab0f0d09a6072892284b31a3c61642558cb6201c400880313661f844e48c2084a710845a4424b8e260a52114c3f10d0a18e422384a9119a0eac384420f83f6239a104c0671b9d07be4cb8876838313ec26a41b38b6e150a0d2c59918d106461e688a1134d06160fa862a82171a0c62b8a8481a30f7c6aa40c78dba27fa05ac5a508ba2bea038c2c700e1027e00d85850e7901c627e8d1480d723ac1f582c7167213f402a83bb06ca3532030c2cd0775012633b849c808f1f84035880d00c2201c3e387fb1d0e36743ce86f90222011c4d88800808f1e7448287fb008e1154238896b1021011e3d288c30f3a1be44fb8049008e011408881d70ff608c44d982330ce616542748115055a08a40d983c080c301ac40687c70ff63a1c3f0809f01a201c44078dc50f3e1e743d4890f120a1aac0c2880100c220444d9810b12d6069422a89fd0f661ff401a89110ffd01863fd87c700d6203404f8071101e1f8474380d11b8a061440084710f4a1e3406381c1008a064403088091a0200ac05a88be8383070440485c9117e28920e0c0c70fc202d445f802b059e0f0a05ac5950b7e02d2030c7fb101a203c0c2880108e21e9c36887a50f1a1e7c48f819100c207620c8c0c70b9229ec45f823100560774084896280c308c43fd8191058e1ff4001806104aa348c2c84191901208c440787fb032207042ca85bf1c2e202a0e0c4710ce506460d58253101619142df86871c1106163ce89670f4a1e341e8804d11da309422a8811117608c43368a7b0ce619fc4048595016b202c0d58e1680e3027c035880d0f8e02d440083d1009a01c440889b311a901c633b807081ff) (q (ReplayFast.packedGroup 6 0x3444632406584160f7c0328dff0745019605f83df0416084c3c78337050a0192109c15104321e3c45482850cf5082e1ef80c3017e14ec29c873b04320624555820b050e0afc09c420b853204e20c4c017188e176206dc541111e0c243d6801c8187030c0a880db0a82223c184801d025f0fc43d640db81b60a046dd80c302a2344206dc0c302a60624015853d025e085c1058151050e0a7400e82290f46344410980db014d084e1f8807c83130624061815104260a0468883a884270624061853d025e0544143814b0c821e8c1f8868f1a8618d20c4c229018614f409780bf04261e8c56d82870ce60b2c0c48ce484272b74051803d013a084c143839f00f9084e1b0835508dd04be06180bf02a234ec1f88d1112361a4c5bc83a3074a00fc3d1888f0c0a30e2061ce690186084c05f854905060e8c1fc832e8187084c05f8421188e0b9400e854302ee15dc5558bad0432030c59e80670a9218845bc8985102226cc0974213849a084c172c33b065a1512109c0bf049a311c109424d882e0ea2109c01d1a320b9c3d1821187e20e9a05fc213072e084405f83df14a2102c2a48283050a3194032c7ad074e1e1c1df803f0916019431c40bf845208441cb8231101e0c3c2a485470b2a102c2a582e5004e02fc066824d10220fc4485842107460a6414e838108dd0c3e203823105060c3c729881107e20e8c210812f85f2200c400812f08b21d1c610439786860c3c1088549072e0d641f886931bbd11be1f884ac8817173c6014407880e0d0c73f83111a5a107c1cb8758880f0eac0108c03129e365c69640c78982031a200c8f10ce109ae61e826b0f8501ce0398c2087f716745f3424b8496225a1eac2851ab10f2e2828a8e878f02444d243b9847a259205dc0bb04f50ebe1ec898a8733185424a8616872f0d940cd886280bf1ef402f437b846230021a7c1c509f50d2e1bf850f0c2501ee0a9815100f6343c0154343848224fa198c0eb15550c660e28894846b32dc0eb41f98ab22f3c2da8b610efe1e1411a88ad0dce075c0fc8cb702310c3628b8c2885fb1e744b387a50f1a0d3c1a18a45173d00e61cc8e0b00710bde314879d125a16ac45742ed91ba341a05ec0cb01790bae320814a84cb00bc0a54263909209261c2879283f7087c13141f98abe23ca0ecc5e5068a191435f821d0d65073e0fa8b0c835f19dc1154197848e092401582650d3a1a020c7c50f054e0fbc1bf815505ee040400541738a960fa42108c3e82ab0fbc29141339a662cdc5038e66825b07dc5654105838a2f0206fc2750c1209e2063c76b0f7e26d2058c8c30eda1f0c2038e3c80e723d454f4069945e2e2435f405787062002020c2ed184100b601681d8806b00ac1bb846f0a4100be0208693041e00d402b838f005e016c4c3402f8f8e00bc3fe83d5101620141c780b1145500d60208057005e065c01a8a770fc100d61d78803005e015c020819700d21ed43b18737105e109440287fd0f8e1f8425d83d50d9e03ec01a406980ae0104128802f032e0ebc4018425070a32046068165100a1ff43e387e10ac60f5400183970e0d010602b802f071e20143fe8041101601a43e383d500b6200c4c3818e80d3015c4028067071e01044058559005e01a402d82ea8083019c40889b30ff600bc3fe8057100a01cc1c7868f01be165406383ff120231dc02088071c6a1f844018893066216bc33f842506321a1c4dd82ad19be1154677895719cd031e347838f00ce031c40840df8d1e019c40889b300ae0e3c33087c10eda037c063c63507ca031a06fc68f07fe240463b88071c6a386a039c05700ce204403983ff100a1fec4d980df0d1e240463b88071c9a32ac3f040df805e019c408838f164605ca039c38f00ce204403980c785fa260a039c057071e0f9403e8073016310944c14073871e202c01780730f6a1d8c1a4880880fb1a3c31a405780ce20441d78803084a01f41f288ef00ae338c40580df016237bc3d7890503f62ac422a8e2f1c6e337c15680c68163037c017807d07ca23bc03480b081bf01f41f280570a2a1f6a02bc02f00fa0f94477806900ae05540d74057805e01f41f288ef00d20ebc40184250162015c3da8df080af00bc03e83e500ce2044320838f075e200c477806901622c8c06f8455077a04b4082869311a2015a096c7d9106a1fcc096887081bf109471e8d730f821efc48f89ff039e1f5a058c3e511de019c0c48347026501f61d78803084a0e1401780671022037c3c8807d11de0f141ff880108b219443a08743123e1d2c3e08c0d0162190a03ec3af1006037c03e880081bf019c4088ce301be0bf203ec1f9075e1e4403e41f9805e20041e387fc80fb202c017880300ce20443fe87f7100d00be1c7898300ce0fec017807d080220440fc850105fb10143fd88010f8e0f2c35441ff8d26019c6158ce4805f019c408838f03fe096402d8803101620044028459005d07fe51e864100ce07fc672851f077107fe1c7805b100610941c281ff1c1226dc6bb8bb283ff0c3428382c705fa27844a484f503fe172c4fd8c8c861b19040338ce485af19e451f885f090902c60b2840b010e102418e86630cbe232c058834b115d07ee71e8a1f1afd073e419886f025a1fc20b9c80906922554330414b901e052c342830d100605cc2a588990452227c3ff87fd1012) (ReplayFast.packedGroup 6 0x12b2000c61f0001049625481b08023004409241eb856607aa094c54f02510c6e2498d58862b005c45b4313880a121a188c40508a5020e2028082861f101418a430b883a200a183c41910050c1620d8802860710ec40142eb887e200a172c415100501fe03f88028103020440142df860e200a16ec47d10050b5e2368802859311a440142c588ce200a14ec439100509ce21b880284e310d4401426f8866200a135c3111005099623c880284c70c1440142598626200a12ac30b1005094e1fb8518849f09c413941eb879a07aa120c4250ee508a634a8450803300641ab421787ae25d2108c8fd0181083e288861883eb07d41d7406d8a1601b2106c3f70c99082e28182c484130fbc3ca42058a2e2e8a101c3f30fbd06d612081b482b3113c0ac420188ca049a0ffc29b171507f620f880283d3147428b8ce483cb254415383f70f5a162a017c02f04c5078e01785c283bb00bc0f441c1805e11720ddc02f1689064e0178402831300bc3114171805e25020a5c02f067d050e0178888828300bc6f2413d805e050209cc02f1ad904be01787f4824f00bc4114121805e21ea08fc02f0405041e017820081e700bc10240d1805e2202066c02f110d031e0178858818700bc42440c1805e203205fc02f10e502ee0178868816300bc294409d805e149204cc28509dd01f616483ba800312ec000407b944603344468947032630dc14281ba80eb35dc313879f0eea14cc40440678a8601ec2a04065911a19ca02dcd5d05cd01661668346807f028c02140218042200a017c0590ff6052c01780671022019404e803f0132200440488070ffe0fc451487e10222286422a845910062db459e876480b309941758075013a0164261805b00ce22f202dc0750162016c401807d0e0102c6033807500b6200c032803f013a016451b8251102208dc63a8bf680eb01d4060805909860944032809d007e019c1f8870104b2204416e823717ee0acc6eb880880eb0164261809d00ce08a46724059827a052c03a8059007e38242468d0880eb08dc017809d00ca00fc03a8805046e02c401f80bb0f821db404e8065091a3654129890a8177027401f8cfe816300bc32d809d007e2ac43308de9091a35f203ac05b107e20f46c68c7480cb01d4402809d100e019401f80b105ae204404e80c31c8602fc05d8075081e203c7048d770b52044440f8e370982078c37d87bf03ba238c6d540c3817e02ec01f80750162103c4078e0905ae204404e8d770182030c063881e81870304058840f101e02ec01f80751c12027416b881100ca35dc11b8cab1d12242c330836f08421f043df831b18ca1d8c48f8775051219146a78533099a02540798ac48183027440340bf817602c434880be817702c420780ba817f0fb406840b1817e02c4032809d007e01d46bb80670296204473c8e09023d02fe058806500ea027401f80670296204473c802f1c5102c6175880f005e1ffc03a81ff02710196032809d00ea104c1ef80670e02339203ac07500b6200c04e803f017e019c0a583e5102200bc4778845108636343f388471c9202c44ef40bf80ea18f405dc059101d01d615087d119762be42868074813b02742a580bb00ca0a840e040bb813a00fc704814a813b02ec01f806511e2082403388110802030428387fd018600fc04e806700ca23c440880bb100608245bc80be8187200c3e383cf1001030605d880300ce204401f806511e2082404e891b017f2004135880a81770194478822900ce00fc2198e5108ee33042c484690502049c181409d8a12019448d809d136e01944788138813b0bac032841103ca142401f806707e223c4408820908fe0d8c3e086fd01762aec247800d1b92254c04e81428177019c408803f00ca23c4104847f06c61efc48f82eb101e3a3421087c10dfa0fc420881e50a120e941d180bb1a160a04277824d05a102ee012824f013b0424060407d80ce204411b814b005e0f141f2807c81331a4c107407d87fe20f453e88d480cb052c02cc02f0ffd00fe0a5802f0ffe016405f8217007e151c1418065188e2cea032c059042e00fc2a3828307e204bc1d3403f80b2083410b80650186165405f854b00fa311c19d8577003a05c401f80990ede1a4c05d80828133203c21080670ede20444f482df121500fe05f8059042e01f462380650186165401f83a11ca2027203ec05900fa0ea41d18099197901f615081070aee2aac1f883a5007e0194061859500ce200403e83ab1af200ac2e68ce4820f016410b80bf07e2062202cc0c3017e016429d8539043205dc34e88b304160a74150801d0d4e164c08380a111b616f42f985f70be20e94090863703fa10c2105c3a90746028465e405980b2082c108829d1bfe0072105c059025f00fc03280c30b2a126c04ec80100fb08a403383f900fa02747438701082204ba04ec80300ce20445bc822907f2027412a8701025f3a54672409d80ce20445bc814b11e2104440589c30f3609aa03ecb790ff5016605f80c300ca165400c820b0142028c01e809d043201640a9853f025e0a64140839f00ce2044126802b019e115403e8e23070212d4349865f03ca1f0437e80c1021213d42848046818324c40ed871d102d01f6060891b00f909361b283590959082e1f880170b59019603283df0f5a005c1408e1104dd0196032801d053a))) (q (ReplayFast.packedGroup 6 0x1ee288861d0bc218540cd8195043201fc4cc820e80cb13fc742404b85f20c1a024c2dd04ca00aa010c8210546207a00fc049002a02cc07f880b01821f8471f87a50f1a203c02587fb03562b940088021003e0fa421287ff00f617ac0328800803f012440780ff1016007c02580110a96156431f8bc707aa2012032c0150166011c00f852b009203fc40580c10fc238fc3ce86f90f4a1e343cf891f0ec2203c572801109be1fec010865b07d219145168247084210a410e83450ffe1eac0fc8804803f005405980ff101603043f080491c7e1e7437c87a50f1a1e7c48f880f00962b9400887fb0042202400f8d0907d2166c2ce8425084e10a43ff8591145a08740ec807b0d66177c40040498092012e00a87e10166030407f880b00221fec2ca85c91012007c33b822b1bea07c200fc7fb0fc206ac060880f039638fa00ac0b303c60304008801f05821ff41668801079a00841c480ff10160a1414082ad00ca17542e9802b01521724404859501661fec00a862d100a1e7c3d2879d123e1e344b385510762115c275880b0a9617ac6248085124e203c10f8590803f02cc008801f09ea078c06080650212189c00885d50ba600ac05480210b9220242ca80ff01661fec3cf879d123e1dd437c8e5314ce19dc40785911a1237c410f821d084e1aec37881d703b608cc02282fb009614d4070814c803f004428587fd01fe01942e484ff1bea066440288090b2a202c05980c103c604e42df8627138e0b6407c8015003d019600880b3018202bc27b8da50212078c313879d0df224dc03240af80220b2c05784f10236394c03240af8182004416087fd059a20041e680ff101602cc27f880503c6005200fc80108e220243d2878d0f3e1d8400f84c30166178c008889d06920f6c1dd80af0b2a175427685eb0c02067c09e40af802201ee23884a4803f130c2f180111bea156403d880e802b00841c480c1018a00841c480c101661fec312879d12ce1e7c3a580110a5601ec40789f306a21564213842905fa0054456872d003e225c22d83b3015e2d0a00fc79d0df21e943c680b30ff6007c67c40c58cde202203dc5c90cee354403d8bb680fb0adc38d871f0d36044c350404b865e0082008c04b0cee0ac4008404b8166078c025880501fe202c4078559018202cc3fd8e350042189c4f9879f084e10a448f8645043a1adc03e8aff17c101f605987fb00960304403880501fe202c40785591c6a00844f98425084e10a4313879f123e1d842638645043a01f43ff8cb714862244156880108e2318203ec6b70e2a0a4a008c04b01661fec03e80ff1012030440388051c6a202c6258df50c4e35944e3879f0f4a03c43b087750f1a32c400888df13a603f437786da815b07940c781550afe059a025c0ff100e02cc3fd80c11016012c0d7880f033a20240f18d09097a02b4313859707d2087c10e879f0f4a0c843ba878d11861aec29983fb022a03120cec1af101e012c06080b30ff6202c2618807004214ac0f186270f3e1e94487891f0e961e344618c99022a06743ff8385084a327c25f86b30d6e1c9438a86970482302c1cd83d305290676010819d100211c41ed83bb121a0a1418a8d10833b1e744b387a51186030400284e70fc206463fe817387de0c32056c80f01822a640f1893a80971654625804b0cee15c42fc88f702d6150a025c0c100fa189c3cf891f009501f605981e28097203c025880b100e168c2d080c101661fec01087a90d5601f4400845b112e078c05683e90c8a109c214821d115902b62f385610abe22b410f81fb0acd01f6025880b100e168c2d0859508aa19cc11887a90d5624e440780b30ff600840f18e5300fa1ffc212856b0c86225c2f380ac80fb0f6c03e404b989616540598021009605cc40084710ce62f5c40781910f3e06343ff825b1ca506466e280c0831b10941c2891f0e9632420b9c04b018205cc1e283fd07de18943e387ff0f3a259c0ce41738096312c2ca80c1016600840c8854b031a091c3ff830d15ca05ca123c3c9065a18920c8c0c10a8606443ff83c90c4a1e7c48780c107920084122828913a210842128c33101d091626a84dd0a2e1d4a0c8c2a7061a1e5a025cc4b0b2a030440380210ffa012c0c882470a820a144ed419180961ff462580c1100e00842a5818d0aea2eb42b98191100211c412287ff1a3e0cb621287a0848b344433e864f1881012e40588070b46312c2d08595018202cc3fd8021078a09142a5818d175a345c042879f0f3a247c4b386430c8a1094213821d0ffe22b41ed83f3112e200402587c6848b1ff40608021048a091e400819187120642122c54308e228ca0cbc04f0d3503be0f688c903b902ce0598683125e0912059c0c1016607b419640b3848e2234678868301da02cc1bb84b1032e04140ee832c816733c4123888d016603b412283e701dd0916122832c81670dcc1fe80b2865b03fc196432f870a0e243ff891510010cb640583370c4e0302122c24510020774196832e866f09143418337125e200219bc337065a149a19bc7e1066e042c40343378f4a230c6de843d10110cbe341866c865b2234123868300420e2422a80c103720cb419b81f7065d0cde44682470d0600841c48455018209f4076832f8f8e0f4456786c70f4e18a4060432d83c22f0c0f642ed928e0bb20d8c0e9053a) (q (ReplayFast.packedGroup 6 0x5843834125898e133c25d81611589033609281e303ba028400c811b019a078402081c50d2a03b446488950d3a04b43ff8145078a07040a38aab03760d0c5b984250225051e05081e103c6077400c81c5044a22520a2c1c5112a1a740768b811a6904b607683f30b8d04960f081dd0142010400c81e3038a039c144814b0d2a03b444a83f302ee171434e89c50039046e0e285810d1604b2073c0090a3a32a40ba8148814307b40604019818201040f181dd03c2005400c80a119ca18cc00480ed07fa24846388e190196039c34e8e151cad039e28584af095a093c1bc8e150b25028600c804103ba078c05080ed07fa1a340bb858d066a07ba050c6af03c5011603f82590615006602287fd03ba005440581e301da1a340bb801901421abc6e7401988961a340f78019066a0072050c1dd002a204402088050a96048c0f18251078a0fcc1f386250ffe20043cf87a50f3a0a3c1c187610f1a24146f184cf1c1617a42f5815b06421f1454340458ffa077400a88110082202c402854b0246078c128880f008a02841e283f3133a1ffc21682a6814307840f181dd0082202c00a8811101e03b402280a119ca1624073865f0cc2115411884ad066a1d5c2c940e783c607742a587fd101e1f043df87c31272247c3c6849f1a3e17a440087ff06d2199c0738837191a0512050c54b08421a7472b890b04623852022c1e303ba010400a87fd19ca1654022849f0c4a347c40083c50ffe199c11780a11cae05dc245806081cf199c2a586430842028641b802b02362a6a022c80b03ba005440885a7101e0104402854b0246078c128879f0f4a1e743b0891f0f1a24143218645012a01142f7854b101e01043cf891f0c8a190c210876103c6201474980a102ae058400e8b1b06720d343ff40a1864202541288706808b0574543812518b60a3437984bb0c22133a020c0c103da01145d685751c2207740608015102201040228569164e15c440781e303da2eb407385730452152c0f087ff0142051c1fe87fd1a3e1e7c48f86430c8a3204210821b04f2124414a414784520b62050c1dd03c607b406f83430141037e16081fe8143203c0ee81e303da039c0f087fd0702347c3cf891f0c8a320410d81b104ea0b5c0dc802a808b01040ee80c1002a07b411481e303c2373c1a180de8083077402087ff032201043ff80c103da0b8c16981dd0182011440480410ffe07b411481e3101603b41f980a10b0e16141c081ee81430fcc00a8811101e3724094880709fe0edc4a9404580821ffc06081ed04b62eb2020c0c103ba005440881ed0452152c09181e304a207841c780450ad215cc5d6857110160214073880f054e1ff4004851700ee20041e4804103a620ec69a85db05ba00aa020c80100120054408890b008210841fe892118e21c8c0658304808b01140ee81470ffa145c05041478182077400a881103c2078c0f6823101be202c11e81d30a9609441e981471a3e200450e8beb0f3e1e945c8890f123e1e3438587050b2217ac5e9815d0441037e2c580e7044a037a0a3c1dd01820054404881103da152c0f1880b1a3e1e943ce80ed07ce1e3448282a30bd2197c1b4845503de3a4425640a1818207740f6822903c607840508009038a162c03686bd01ce08942ed40a18182078c0ee81ed040a00241fe82d50e16163a022c1dd01820054404881103da08a42a581e303c20b844058c010f821f0c37e89390f1a347c3fe80090a2e028425e8807028e1774490804503be0b0408487ce8143077440589391a3e1ff428b81ed00121db40f086c507062004035880709ca29bc2f5407787d6002416580770056010c05085da85c30054408854b038a15ec40786610f7e247c322821b11290b7614e80fc85b30d0c0f142cb80aa0fac2e0422f866a0e02114c01f045105de0df8177178108a6408822903ba078c0f080c103da202c076870b101e08bc1f9825b175a20240b981290ffa201c333880112a6127c0df81770f3a09d4482837a84b7005c708422f83c2078c0ee80c10e16203c0f680ed0a961ffc1178809175a0ac43fe8d1f0f3e247c3218c810842096a15bc26b060d0ac6004851706e60ff455a8ae115390a9e68f879f0f4a1e7448f878d120a191425f82a70bd508be3ff80c103c60774385880f03da03b440882291016048c128852b0b32372411782a3003a3a4418b837111fe12b43fe83c51a3e267c3cf87a50f3a10b448f878d120a2a6470b82a79926057454342a3902216640f681dd03c6078410281bf02ee1ff413a8d1f04622422117c45505921094549412d845e04b2114c1dd0a2203040ee81e3038a078411481ec852b01fc182429390020fcc115426582aa096e13582c9060d09061f981fa8467006c3ab422b92a600f433e41fb844608944a941f988aa26020f8ccef0cce11ea014c51d038a00a41ba8a410d7907be346844b096907961fe800911fe0bbc05183a1008507660f681dd03c603bc4c4887d05c2144a0e5c07f061506be22c877a833b07bc442419b84e60c1a0cac01b002e0c420c7c2cd050d059e250861482ab09c414e801c829b1a541bb835f12c20d9a09ec695069d04e6138829d146a1a54563861d068614da089c377059212c207ec08105ae0c1207cc0f304f103c61138bd081670dfc50540af8a221a540e280e50b06248a054c34304f5) (ReplayFast.packedGroup 6 0x5601487fd007a006c10d81dd002a02840f181e101da0c6400c87ff07e600cc13a81b900da07c4400406d83c2078c0ee80a10036086c18c80190ffe03b400a803d00521ff40198e151a2209d40dc8811079a127c3ce890512ce19ac07e802b075a0fcc013824d18e204fc09b84f3055a0a141b08a9f060d00ce40882310686199c40083cd093e26043ce845508b224141378661060e09ac6e740198142078c07680290ffa077400a803f101e00f400d8019024609444058d1f0f3e247c019880107ce01b42ac880509fe1f6a036cc810c860b1421083bb060e12b416783288067204468f879f123e12fc48783d317a619d438382a71902055c2ca8dcf02aa011401985408053077401f880f007a006c10d80190142078c0f080090a1618cc0148801101603b41fe892100862ad40368c710e46201413c80cb0ab20b040f282f309420a6418282470ffd01b6004863307fa3864638404387fa037a014c06d004e00a201fc1e303ba028400c801b04361a345e08659037e112a01ec01b0436077400a8811003202840f181e1100e03bc4058b27007a201467280430ffe01dc3128d1f078a1ff4076868d156a00fc32c40778f4a1e744618905014a2952021c1dd002a03bc01e8ce510222c9c40381e30086039c3578808807b077400a881101de2c9c40380a103c604040a5801d00ee083401e87fd01461e943ce88c3120a259c33081d50525028e31283c50b5901de051880f03c604040a5801d010a077400a881101de202c593801b04a21ffc03b879f0f4a247c3c684bf1a5e2b02051c0a31012231c0f140a38202052c00e81dd002a2044077880b164e201c00c80a103c604a40738147101e18943fe83c50bfa028c6c5414b83ba005440880ef164e201c050814b1012039c0a386250ffa0f14004851705a9052e0f188c703ba005440880ef164e201c0a587a50f3a230c482866103a213a4156829f06120a1a0a5c1dd01de052c3ff80779a3e1ff428b80768297189408082a91a22366a080c1dd0036086c00c80a103c606fc10281010ffa05e40a381511011051e0ee8015102203bc4058b27100e04a4073880f1a3e010c3ff40ef83ba006c10d81e101420c640f140e78f4a1e7446189051b2202960e8866080e71504173803384aa007200dc07301ce006c2ca803303ba005440880190142078c0f080ed07e631ac59380a500120834490863318e2032c0648209003a094c1278e14814b077400a881103c6006400d859500e631ac40580331b9e103440780e7100a156432287b512722c9c05083f30ffa127c4008667052e03c2039c03303ba005440880a103c6051c28e85050ffa201c07683f301de1a540528231079a0acc4c0807308aa09bc25740a58066028440083e10036077400a8811028e141467f81e3038a165400c81e101da321444a85c5014a00740b5854505060a1457e84890775051e0738805003600cc0ee80151022006405081e31016373c593850b0ffa0fcc206880f0ab219143da8939093e2004333811b978e03c6677847a81cf006c0ee80151022039c28884ff164d039e01980190555006e01980a107e6078c076801b0f3a24143d2878d03ba0054408801903c203c4407865f0cc2046c22a8231095a03bc1b4880b0bda2ddc0cf8805048209d205ec0811aba019a00dc0e7101600cc02181dd002a203c31283c50142078c0f080ed0236006c3fe800912422cac4028ce50ab218cc52d8c7106d202f200dc1e103c607740198043101e0284076811b01ce202c31283c5093e20040a38cef04b6006a08dc015102234440df811a828f02840f180ed095a0da452d85590f56201208dc4211a2227ac118822304e9006e05081e301da00cc0f0801b036a344200dc03303ba00544088043101e127c40080a103c603b4073880b0c4a0f140f0811b003608ac40285590c8a296c3d78369120a29c4256411b836a0072073c03303ba18941e280a103c607840e280ed0ba1010e00c80a103c6010c1f080ed0d1a111c1d18d631b15010e02187fd093e2002021c1dd0142078c021868d04a5010e00c81e302b2111c6c540418536146a019c033101e02840ee81e303c203b43468041045a06fc13f40418066203c00c81e30d1a1952019c1dd002a2044020880b0ffe00cc215842d008620041c18d2707921e7c3ce892d123e24143228c93149e1584457404380861ffc0198425084202840f180ed0c82077400a83e7058a12b41b480e71a3e1ff431981e881cf010c3ff8033085a10ac0ee801510220104405812303c609443cf87a50f3a247c3c689050c8a324c2ac8561100a2a1c27f8b270bd9010e3ff8033085a109421584210142078c07681dd002a204432080411016078403b879f0f3a247c48286450b22324c2b088ad019a20041f382c5008612b4183825506a5033648289ed149e225a03bc0a103c607743ff81e11a3e1ff40218d271001010e07683fd156a0054319804300ee0ac467240338142078c07681dd002a190402087ff03c2191c3da87371272347c3fe83fd156a00cc4e588010c66010c67281e9056201da020c1dd0142078c0f081c5112a1ffc05081e303b203bc34a80ed0ffa089c1e9880f13363034323842102260d0a00cc0a103ba078c0f0854b008200640e280e7023603343fe880f112a086c09686450ffe1ed41e9897e828b)))) (q (q (ReplayFast.packedGroup 6 0x84385804a81a7060c0e740d1802a18a2025c0210d5e012a062c7c70fc22cfc3fe404b9022201404f880b002a18a43ce89050f3e1dd406287ff070a09cc40489cf034a1154025405780ae1ffa063c385155d02fe0278c2481771ffc40084590c5d02c633383db144e06b204fc6490043007c010407d8b6e006a029ce270f49010625c855501f6132201fc25903f900b6487876105a6304c34c802d0c3e2c7437080b0806720047268c3c805316541a581348043103c06080290042014c0198041007e36b420580bf0ae20f8c03e8b3708961134109407d9a660a9404f4033802a031c014805301aa01f4413884d10fe21dc0ce84bd0c4e1ca43cf82ad04920f8c019407d818e00a41d6805305a6035445a880b0176205440f881d157e12f4313823f0f3e1e943ce8387118624144ae807d09c502ee05d80c780a600a41f1802109fa1f6a05fc5710a2e2964099409797aa2d7a014c015018200a4408403f8ae21f242a1844b048a085459b4029807e0104010802901aa025c0b48820812f00fc01080290082014c16980d5012e031c05f8853046e2afa020c0210ae2010402940bf8792306c22c877b0f3a1cfc48289ed0f961d7c05f40c790ae34741c9811a812f00a404b883c807f008402980d5018e2054413881f1042205c1c18c1b0f3a241461389cf04e611540b5803f1a722072063c8111b9e285201fc177042a146a010c0c1007e00843fd4033858a0eea010c81110160084313879d120a2c944b94021900a014c0108033018e0b1c40580d50c4e1e7448281750ebe02d451786bf0e5e225c36a87a50f1a1e7c3a5890f05a6220c27b8bbd0a8634642a4854b010a0be40ac87ff070a0a44211807881870984659825e8067204406087fb142a00cc01040bf8d420ae2019cdd90f3a241459380331772200204bc62708b21c3a017c9071835008640880530186025c0178021018202ee45a8a14805f035402980c3012e0b4c05d80d1024202fc06a80d3005e1efa069c8b501a503463ff8809100a1fec23588b50cc21d7c11d81e3173e313c3ad829102f902ee45a80d1142a208204bc0c71bea202c0a18127024202ec04b812e828738fc3d2878d1012166473140c787c6142c3ed40c381aa014c6fa81530242030c0dd80c7161e1f0440880d1028630020a9c15310fe213443686d310ba0f2433741539002054c40a881f103608041c1866e82a705e41698dcf0ffe0f241c18d270f3e1e943ce890f0f1a24142f585e9186a068c5ea81e302a505e643c884710ce12e40f18bde82d3205c10081af1039054e17e817c81a7050c330405380a60302019c2730066034c16b82c90056054c12c854880a7204402987fa82b70e0c3174053846e014a069c5cd0b96034c16b802a80a7056c02981790ae216542a0854305062cd40b4844b197d014e029817985d21982069c5cd0b96022e01580810609014e40580d502b6014c04588051bb21e74482817901a505661b68c490bdd034e00a85a50b4e1b0c36086bf00320eb42cf85950c4e1e7c3ce86f901a620c40ba83850161034e31387a90d561e7c3b083d3051e2ff41c281cd1c1622b41788c091635022e06a815b1016014c06a8ad30f3a24142ca808b031e2142045cad30f3a241404587cb1001014623180510c95022e56987a90d561e7437c89050f3e243c3b0862b0b4e169400c808b105630840fc80328117005435f808b051e1afc5fe8385039a382c62488ad05e209742ae812481170e0c045863105e200b458e869880a7079c6ec879f0f3a1ea448286f90d5606442cf8843075a1d8442088290b4e16942ca81790d861afc36081750162187c1c68aff02b2014c11a80d30bce0bc404682608163075c35189770b72048c0584191920a165441e818f984209cc01982d7059200ac0a980451a3100ce12c819a805315c4014827302ee00cc12a8d3282f328bc0bac2c504e605d4182825500fe15320bbc2730cad00be3ba802f15ae0be40ba415b82b603020bac2c50335056e40488111016166406a815b02ee347c3ce890502e9056e2cc815a82ef28544094175936630020b5c295124d056e50a881482b3156c4df414b85ce036a0a3c255017a0c2a09fc2df0679045e3fe83d90f8d035600f80d48203373c50a87fa81ab103c06080d5022e111c06a810115fa0fcc00a88110c4e1e744828c7308aa0a041dd4137858a04da080c101022e035209bcb59060d045e22383f3040d040600a86270f3a241440880d507e6111c08083a305060c1c22a8c7281ab03541f7844709a1035620780c1088e03541ed83a3050215e206ac015031218a43ce890501aa2044073c9b30e55035607380d5088e194c6ed807f060a045c6a940e7888e34cc07388cf148e2d5c18540d5936636743ce89051022373c33040d384ba097c06980d4823722146108856822f0a0c1854101822e040440b4027831e0c3c013835d1449045e22c8c728203215442b8237180103be07683f30b89035606a8c4881cf039c59e830b060a0cac6a940e7874a0ea4248832b060d037e11e85b1022e0f72065c48104d102960a8878f06860b9435340a384d60d0a00ac015018102861f3811a80ef0f9c078406d9926197c5c78660807b03b40148343046605540198255008a0072019ce0700560b5c183402984d60c54132401b84b2150200cc5a70905) (q (ReplayFast.packedGroup 6 0x20144078001071e1f84313879f0f4a247c3c6803b0ab227cc06f8645012a01f46a78d6b145901f6010880f13e61f84313879f123e1564322881101be004e3ce890519261be43d2878d012a2fcc01687050e9a10bc00982208077008440286270f3a24143cf891f0ec220444078001071e202c01d807d0ff626cc6a7896b0cc224d464784550b2a02841f4864508420c1403f80d900cf0664555806681431be448284df0aa6158c359877d179216ca03ec03b0082008440788050c4e1e7c48f864504360fa4210880b0ec200041c7869501b206642db801b05ce03f45558265005603ac26540418042202c407854b00fa382201dc02110162014313879d120a1e7c48f87611022203c26f800100761fec07389b3008e353c5178667126a323c3c580770ffa05ec69886bf0972316c359403b8042202c40287e10c4e1e94376879f123e1d843ce8811101e137c000825100760fa43228421084e10a406687fd01a2200438380410256202408485b7153500ee01088050fc2189c408880f000238242a985650ac600ec2b3880b0b6e152c12887a70da21e7426f8695016e1ff405e88010cce34bc046809103ea028201dc0211016152c128879d0fc2203c26f838f084210a406687fd017a2004333803b014302843e3403b87b2000c01d40df93e61564313879f123e191404a879d120a02d421380df0e0e1acc3af8a2f0d7d037e31387a50dda1e343cf876102c2069c26785ef02620b6c39840d9812a132419381610ea9034605e80410e0d033628183ef0cd229cc00588dd04161a2452f403b8f4e1b443ce8905115a1adc36b86cb01b200ea05ec967120a0f341c48c21187a28e415781870f0502de1bf85030c25000600080c0805b225c00c875b16ed00063ff8805000200b400f802119c900b600f80150042203c000880b0ab202dc3fd881113e6189c2158425085a1e7c3ce891f120a1be46a7875f115a26cc066866110021654090802d0ff902de00f80b6812f18a43d2878d0f3e243c3ce838313da025c0d08038816f0084000825119ca203c40288111016156405b87fd07a618944ce879f085610b43b0891f1636051432240b7802a00841698805101e0004405855913e6189c212842b085a1e7c3b0891f0722048440083c900a3189c3ce890519261e7c48f86450f4a1e3402889ed00721afc0ae872f1929000606087ff01fe0002052c07f155602f2039c4b712ba1faa003c3e306fe2c8425a8dc719dd000601080010bc6203c40288111c6a201c03983ad000e1ff41e9828f0c4a0294270879f0f4a1e742a588c3120a1be465a80d100ba0f9c26282c5002a037c05b869501da0414257821b14c5037e3d288c31c36165400d40d18042201c3fe8e35101e0f4c31287a5118623ec3ce86f9120a1e7c4878805051e138464481630f8e00545f787eb085a00dc58a4007804220144088001100e01cc40780150c4e037c3cf879d1272247c5f889050df2001c0688425070a3034640816501f6327c03486b281f7008440787fb09b617fa068c015075a20441628989016f26cc5f98bfc800f00840008e35101e005431387a51186201c3ce890512ba1e9c36888050f3e2fc448f82d300e61f1c1eb80a501a2048c06e87fb12d6353c64f8007016e1faa06ec69514ca0714544854b155616546ae80dd0bad034600080150c4e1e94461879f0ec20f8c1bf88071c6a201400582111c360ab42ca82ef0512334c2a5888e814b00844028807101e18943ce89050f4a230c65a879f17e2247c71a8e0919fe3a3436486450cc2197c481842d02c22e62039c021101e200402b83c91a4e0ad43cf87a50f3a243c48f88c3120a259c5a98a390fd615946d486c88003030407f80010ffd00e6314879d12ce241451c82f6800302940938021101e201408d80a500ba178c068879f0f3a131400083e700c1000601089670df224142f1805d101e2044262891f121e1d84400805716a628e42fd8039024600540ad845500e61ff414780010aca049432240398fc20054010880f121e17ec408890512ce200451c891f16a61be42f1805d098a1d840ad845500e61ff414780010aca03ec2674001921e1adc00086cb070e00e2039c5b707fa0dfc0d88aab00e504be31484c50f3d0186162806082370294408811b024f0f241e988010f161ff208dc0a501a21e7c3b0891f024e200402b8021101e2024402879f0f3a1d8448f890512ce27b408d8e8d14721ff421086690ff6353c2ab40a581fe029406040c584b20c1a052c021002a02942f1880f100a1ffc3e383d70c521e7c3d28761121e247c39081270b6e2f143fe8d9907961ff414787c707ae0eb426f87e1018a061460a83410e5e1c6415d41278042203c704811b19021ff4090c2c51139046e0108805101e38240cc8698814b029406040d586ee02ee07580a9844a02a2052c0a5002a050440288110ffe1f1c4008057009a2fb431480510c960ab43ce80bb08aa1be406a80470ff626cc64d886a81ab16dc17381550d2a006c1988192814b00540cc8d6f0ffd008620780c1003e008204fc595059a0c6a045c2a116ad0166052826b0629012602482b70115012e12c8059050d008640880210d5e012c04f880b002a189c3ce89050f4a1e341e280210d1a089c3ff83d70f8e03b44048599139e300422a8231096609ec1b48b028097) (ReplayFast.packedGroup 6 0x28c1ed81fb00ea07242248d110b16070c313879d120a029c05484a3190a1654330823100a502a6079827e814f1a540768895099609ec0158cef04cd01d61ed851101522432005c0b3001501060598243014602bc072850f0d2a0104313879f123e3034640821b0a9609ec0e1810305361362020c0ad0d2a20f405384590ad238941a540298016143c03a80ad05a61a543ff84250082189c3cf87a50f3a247c46189051902152c0148c3d10aa2bdc3f440418d2a04f453281c5151234d42a5858b0b2a02f4485400b8a1e1a5402080cd0176002c1fa80d11a6a09b419940bb80820f8c056850f06fe1a5417a82d50586023401581bd0175034634a898901da132c67740cd80820f8c0568695027a0714544808d01d6120405d40b381ca1a541bf847307c612ca054c4490b160aaa052c44911c1026615a824a8103143c2b484d680f70f345098ca480830f8c1bf869518a612ac0758cef0b1606f405940078146001c27c804105ae020407e81fd053a0a0c307404189f2237404c802b00820a740aa858b036e185425086168083237427c802b00f6010427c858b038e0e6204cc4f906ee0b2403d818102a901ee04c830680b31a5409e8d350209014e0798276807f09bc3d540078182204400380a30ffe0284403803f1002015c1e48c1b0f3e1e943ce87a9121e247c461890512ce1aac5a98a3900a61fec34f82f7043a1ec44d98c8680a7201c02c880900f62bdc3f0403f800e1ffc02987fb007e33fc0548c0503e632bc3fe87c7014a1f82054c79d120a022e4d9866080a7201c05180590116202403d87fd0fc2014c60240a5857e21f201fc0a5058a00fa053c7e7014e211202cc5690036357407e827100b2055203dc13d0a2201ec69a829d0b1604e2045c695058a2c84045829d0b15022e34a82c5164202cc0e18154800f030440880070146189c3ce8905015209bc6bf84550f56022c18240a984de03f42b48d5d0035001e051826f000e01ec34a826f01fa02a401581bd01760d0c2c587ab01e609f413b81fb1a6a129c154813e815309bc1bb82c912c20c1c2c58263029901ee0e2813d0d2a34d403d858b01d6044c05440758ad201d2062c0e1032d030e0d987531611029e029862681470004060409d9a2203b40778d35003a080c39180a68107020c10c402180420652046c021062101ce01089cc80bf008442540338042216a000c001100900b612c826f060d001e052800701460c2a003c007014a1a9c0a8801d04b20bac1854007860615b40a34001803e008403f8ce50142001c000809d1022178c09187fb0c4e1e7448287a5118632d43cf8bf1096e1d8448f805f0f521aac01680ab0476323c35a80c2805b12dc4ae8cb500e6008c10f86f502fe159a000c811013a00cc00381c50d2a028400080c5096e189c3cf8761123e017c313879d120a12dc3d288c312ba1e9c368896701ba1e7c3fe80cd012a200408b87c7005a03443f5405f8aca19140b084c8805b0f6c214856704360244046802d00bd034622f823f0cc503361e68ca4818b09bc07e80a51aba0c141858499059209541e040958d2a0252019c0a11c12000401983db013a0fa431384210f3e1d845c18cd280670284704807f1aee00041c7809d07d2189c3cf879d0ec2247c48288e9064e19140b086b10066204204ec07f100d01d634a8d5d0c2618541bb8688800f008403a80a100fe000467288111c6a201c3f086270f3e1e943ce876117e2230c4828b33196a031440083db000e1fec034826f026d01a6313879d120a01a4359821f0881001e00083db0f4a230c03f88071c6a1a54003809d0422386c1568595124a34d401683ba818b204431387a511861e74482895d0fc21e7c3b08b33018a1fec3e587eb1366323a062c79f0fc203140f587fc818b2d3434a826f01fa318c23a82c91b8e00aa03ac0a11c1201fc408880710121f8467f86271aca2bec03a879f021e04343b0877519a61d4417f88d8800f001c68884450ade070c062849d12463572062c37f14c2001a050c021101d0256096810480ff007c009406d80da17b203ec55f084e0fa2033c45911d9010604c81ca8077259c482838908b230f44968a3911961e0a018c3db0fb500b634a8d7119dd004e0108001071e203c40288110076048c02085e313e6189c210879d120a00b4009825112d6040422a80c4802700b44f985590c4e1e7c48f80130c8900b64f985590c4e1e7c48f8645012a1e744828c930f4a1e3405a8427006222b43838a2f005900c64f984270c4e1e744828c930df21e943c6879f0e961d842ac816102ba320c4e385eb0c3e2fcc01686c30e4e2c7436083010b72075c0ed865d0061010601d8123102201f402089b300421fec4058805101e189c3cf879d191e1d8448f89050df2353c4b58661126a11542ca80a107d208d4210830500fe019c1938ac5099101064058505038a0104010880f0c4e1e7c48f86450436190c3ce86f9120a1d84405880509be00041c7869501b2066425c8bf3179216dc4948d31057a007405ec231151901f6405800100fa26cc3fd88110c4e1e7448286f901ce25ac1ed8455140101f601d8505100a071403e802104a2203c31383e90f3e109c2148761123e1a54322870702ae058464188090b6e24a430d80d5003901f6010803b0a0a203c2a58e090b6e31aa01dc0211022))) (q (q (ReplayFast.packedGroup 6 0x1ffc64e8b530016373c0024009802a000403f800d002e002440887c7003a1f84313879f0f4a1e743d3891f0dda24143688c9300e2045c3fe8003005e00ac0078429006500763e3800100fe094400e81170c521e7c03e891f004200a43ff4021800213fc0188000803b227416384731295002600b800d0002048401081710c521e7c3d2879d0f4e247c37689050da220443fe87c70ffe324c25f80090fc2000c015801d005e22b4216803380c6159a017c561034e19140b08ade805702ac65c4009800e000403f8017004204840b886290f3a241440887c7001a1e7c48f87ff097e1e943c6890f04a2048c0048005010a10b401b8df1073a2eb4144804a8013000400385951b9e124c00d80490aea0552002cc93000a0022012c55f06d60fa41918184803b18a43ce89050f4a1c8400c8897003a2bea00bc00d000201fc128802500d61ff4313807d0f3e247c00b87ff070a10946408c0d07a60f1c697402587ce0184000401787ce199c11581fb068603c400b814f004a020a014c385181a02ec6404027965e2602010c2c5000e09bc0588bae801f02d403e88ae8003028400a800d000e004440388110c4e2c9c0948abf0f3e1e943ce8afb123e1d2c3c688c3120a02e4000807d016a0ee408a88970d862bfc3938005115a10a42b38087051500162b085eb02ba1912000c807001a00444088abf000e2c9c57d80b90c4e1e744b386f9120a1e9446181291012000400783ad08c20ee408a800503aa225c3f087fd0d36002c0b9838b009e2f840a083b4801f2afc57d80b90c4e1e7448287a5118600843f083b90222003a010c6270f3e247c55f812910122bec22a802d0ffe12fc05c879d120a1e94461878d00020944091800b0f8e0ee45b5875b12ba057c30f8217001100763ad8b5c801f0c7c5b5400d800e202a005c1f7007a15d45d68155008900264568a8700d9001e00a80ff10220304007800b001a002426f80070bc6009c00e8020804f00cc02f8073005d007602e85e30ffe0074097400f9022002c006800909be001c2f1800f004303040a080c7100218a422c879f0f3a24144b3892d007628e44658c25018a225a007c007001a002c00480a300b2030c06080a100ba178c007812f0ffd003e0768695078a18ac3018c531312108422a800f003b0f24400400f818e20f400787bf187a165405b854b0b7614bc5d9400f923e1d2c35186430a5a1022005c00d014600240058021020e011c55d800f0039008600580a300122aec502800d000e083c22487ab102203040c484970f3a2414073401d804e281427c88dd07e631c4074858b11c200740b7818102ce1eaa005c0090146281400686950042039400580af0486026a013c02509f20472010c69501460024502800d09f2001c01080271a6a19942c5844901d6132c054802b0c16095c4b040278146002446e8695140a13e40e2820f01aa186a010c8dd09f213bc0108361062500861f980ed0d2a359c298805306ee0bb4723400d8146002427c89910182028c004800700420104014803509f211cc44e800d023e05c4314879f123e01542b4857d151e17dc0a484d3004d015631d85b7059a24cc1e18b9300ca292410c80a1043630343ff40298052028a029c4f9160e0294303404189f200c2010c0c1000e002405180290166008412880a10ffa1ffc212838507a618a44d280410f3e0244487891f193a34bc32140419572191a01ac02509f225f403b402989f225f401582d118be17d2010c69509f225f4502802111ba00ac22184f1037a317c0c582e301e61832010c3db0d2a13e40728473095e0ef468880a50192391a004c0090181002e0568095014e003c04e4009800e00240058811100e1ff403d88008017002400580070146130c16980ad018e204405088070ff61ffc40084250b5600bc1e48735047208ec04c40099022002c00380090042028440387fb0ffa1ffc2128c05039a159c3ce821d120a00d2010c00b01460f6c40389b30c4e1e744828cc50cc220242ca85690295002640380a1014602b4287837f0052002c00385e30ff60024010804680131ffc1c28425098600243e381f307ae085c3cf879d121e247c48283950c8e190c4d58325043a3142010c47300aa2f2a004c3e308e6038c02a8009095a008416a8d8100dd00a6408800b000e00a405088070ff61ff4313879f0f3a247c482869f00821ffc60681cd043a01a2020c6270f3a241405180411c9a022a020c3db0ad2357402d80da806b1a7c03440298016001c05180ad0142201c3fd87ff084a0e1401487e1195e159c1f4879f0f3a087410f890f0e96241434f8b89145e01a444b8325063a1b5403c40298146002c40380291012001c05180ad0ffe0e144d98e3280530f8c287837f0ad202046ae816d0a82185c015835b02760bd2005c811000e028c05088070016200403d87fd008200a2005c0a104a2028c00587fd0c4e1e7c48f8035048601d404680bc806b0284051800b0ffa189c3cf891f04a2014c01a80bd8ffe1f1c1c28c0d1902073405dc2171a5d0276072869501de293404e40a78d2a0fcc04a80ed01de003c69a809d099615fc0e180cb0055026e69a80f8811b11cc072869507ce015429084af019e0df404d808c80eb11cc072869507b6171452e84ae806b1a541f380ed006a06f42658db70436298c5c040538d2a) (ReplayFast.packedGroup 4 0x26cc55f880a80030304000810b01420054408800b000a000403f8009000e202c40087c70fc20f44694879f121e247c00187fd1576015c00b87fe800734a43d386d10f4a1bb43cf891f07a200bc001800d00c6191c047809303e900363ce89051256000c012800d115a1e7448287a50dda006444b86610f8a034a006c6290f4e1b4423180268017000403f8009000e0944005881110020e2422c862715f61e7c49c85951b9e06343ff87ab084217fa005c005000201fc00480071016204440087e10c4e1e7c3d2879d121e247c3c6890500361ff41e68c93001a015c3ff8b530072055c5a781550b2a002c6e7401b800e202c3f086270f3e247c4878801000201fc1698abb00ae1ffc1e480178b562d4c04b856100a10036000803f00fd002e00d8045175900160048005102220043e38d290f3a259c0338007101620043e38d290f3a241449589670df21e7c3ba83d1000201fc27f812309be324c527804d00461a84372872d1176076c0848119150203dc07a8a1b17be26b422a87ff005a2022002c00100fe002400380431016204440087fd093e0f343cf879d12d21d2c48289671926293c350872d000a01f46138c21017e0222002c00710160004004807f008620443fe8801093e1e7448283cd0f4a1e343cf891f121e048c128803f00ae)) (q (ReplayFast.packedGroup 3 0x400f80131022202c3fd80a10c4e1e743d489050d561d7c00587e10356002440087cb12561ae436c800d15761ff44d98003191e035a006c0091002001c405801f102200043fd86270f3a24143af879f123e02843ff8057193e0f241a88038801300043fd80071016002c3f081ab003e2044313879d120a1d7c3d486ab01420eb44d98c8f035224d4331826101560022005c0071016007c40880010ff6189c3ce89050ebe24e4050800b10021f2c49588971366039c33086630ad6373c22a802d0ffd002e0028001003e004c40886270f3a24144d9809f0cc100260078b6a800b004406088110002078c0008007100e) (ReplayFast.packedGroup 0 0x30400a8005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h26 h27 h48 h52 h58 h59 h61 h64 h89 h93 h112
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u91 := (R u27 Z1322 27)
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R Z4053 u26 26) u90 90),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,(R (R Z1423 u90 90) u91 91),Z2269,Z2896⟩,⟨⟨(R u93 Z622 93),Z4162,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u97 (R u65 Z1670 65) 97),Z2424,Z3299⟩,⟨Z884,(R (R Z1875 u5 5) u33 33),Z2678,Z3578⟩,⟨(R u7 Z1124 7),(R Z2060 u72 72),Z2793,Z3823⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4098,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1502 u26 26) u29 29),Z2329,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨(R u70 Z676 70),(R u97 Z1727 97),(R u112 Z2475 112),Z3328⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R u6 Z1920 6),Z2695,Z3656⟩,⟨Z1170,Z2161,Z2812,Z3860⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z4116,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,(R u93 Z1562 93),Z2363,Z3158⟩,⟨(R u71 Z721 71),(R u97 Z1775 97),(R u57 Z2506 57),Z3384⟩,⟨Z998,(R u7 Z1965 7),(R (R Z2747 u113 113) u125 125),Z3718⟩,⟨Z1202,(R Z2221 u123 123),Z2838,Z3883⟩⟩,⟨⟨⟨Z552,Z4135,Z552,Z552⟩,(R Z1612 u64 64),Z2399,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z771,(R Z1824 u52 52),Z2610,Z3500⟩,⟨(R u6 Z1074 6),(R u71 Z2002 71),Z2768,Z3776⟩,⟨Z1375,Z2253,Z2858,(R (R Z4032 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z4058 u26 26) u90 90),Z187,Z187⟩,(R u93 Z1457 93),(R Z2297 u61 61),Z2900⟩,⟨⟨(R u6 Z642 6),Z4166,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1693,(R u112 Z2463 112),(R u112 Z3304 112)⟩,⟨Z898,(R u97 Z1884 97),Z2682,Z3603⟩,⟨(R u71 Z1139 71),(R u57 Z2076 57),Z2800,Z3827⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4102,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u93 Z1516 93),Z2339,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨Z686,Z1736,(R u112 Z2481 112),Z3337⟩,⟨Z956,(R u70 Z1935 70),Z2699,Z3665⟩,⟨Z1178,(R (R Z2168 u105 105) u122 122),Z2817,Z3864⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4120,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1570,(R u112 Z2368 112),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u71 Z729 71),(R u97 Z1783 97),(R (R Z2563 u52 52) u58 58),Z3390⟩,⟨Z1003,(R u7 Z1973 7),(R (R Z2752 u113 113) u125 125),Z3724⟩,⟨(R Z1212 u72 72),Z2226,Z2843,Z4019⟩⟩,⟨⟨⟨Z565,Z4150,Z565,Z565⟩,Z1620,(R u112 Z2410 112),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u112 Z778 112),Z1839,(R (R Z2619 u52 52) u59 59),Z3508⟩,⟨(R u70 Z1089 70),Z2011,Z2780,Z3784⟩,⟨(R u27 Z1383 27),Z2257,(R (R Z2880 u52 52) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4062 u26 26) u90 90),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u93 (R u89 Z1465 89) 93),Z2304,Z2904⟩,⟨(R u6 Z650 6),Z1710,(R u112 Z2467 112),Z3308⟩,⟨(R u27 Z907 27),Z1892,Z2686,Z3620⟩,⟨(R u71 Z1148 71),Z2122,Z2804,Z3833⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4107,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1534,(R Z2353 u48 48),Z3096⟩,⟨(R u7 Z700 7),Z1752,(R u112 Z2485 112),Z3353⟩,⟨(R Z977 u52 52),(R u70 Z1944 70),(R Z2721 u61 61),Z3690⟩,⟨(R Z1189 u8 8),(R Z2191 u59 59),Z2824,Z3874⟩⟩,⟨⟨⟨(R u27 Z493 27),Z4125,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1587,Z2374,(R (R Z3206 u122 122) u125 125)⟩,⟨Z739,(R Z1797 u67 67),Z2583,Z3437⟩,⟨(R u93 Z1039 93),(R u7 Z1978 7),Z2756,Z3739⟩,⟨(R u27 Z1327 27),Z2233,Z2847,Z4023⟩⟩,⟨⟨⟨Z576,Z4154,Z576,Z576⟩,Z1626,(R u112 Z2414 112),(R Z3262 u123 123)⟩,⟨(R u1 Z795 1),Z1848,(R (R Z2642 u113 113) u123 123),Z3524⟩,⟨(R u70 Z1099 70),(R u112 Z2039 112),Z2784,Z3791⟩,⟨Z1393,(R u112 Z2261 112),Z2886,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4093,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u93 Z1478 93) u125 125),(R (R Z2323 u105 105) u125 125),Z2909⟩,⟨(R u70 Z664 70),(R u97 Z1721 97),(R u112 Z2471 112),Z3318⟩,⟨(R Z921 u3 3),(R u6 Z1912 6),Z2690,Z3642⟩,⟨(R u71 Z1155 71),(R Z2141 u58 58),Z2808,Z3840⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z4111,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,Z1543,(R u112 Z2359 112),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u7 Z706 7),(R (R Z1769 u3 3) u33 33),(R u57 Z2493 57),Z3376⟩,⟨Z985,(R u70 Z1950 70),Z2729,Z3712⟩,⟨Z1194,Z2214,Z2834,Z3878⟩⟩,⟨⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z4129,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,Z1595,Z2394,(R Z3210 u122 122)⟩,⟨(R (R Z763 u8 8) u48 48),Z1810,(R Z2590 u113 113),Z3472⟩,⟨(R u6 Z1065 6),(R u71 Z1994 71),Z2764,Z3756⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2243,Z2854,Z4028⟩⟩,⟨⟨⟨(R (R Z601 u5 5) u29 29),Z4158,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1636,Z2419,Z3295⟩,⟨Z845,Z1852,Z2674,Z3572⟩,⟨Z1105,(R u112 Z2048 112),Z2788,Z3806⟩,⟨Z1419,Z2265,Z2890,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R (R Z4054 u26 26) u90 90),Z161,Z161⟩,(R (R Z1424 u90 90) u91 91),Z2273,Z2897⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4163,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u97 (R u65 Z1673 65) 97),Z2425,(R u112 Z3300 112)⟩,⟨(R (R (R Z892 u66 66) u81 81) u90 90),(R u97 Z1879 97),Z2679,Z3579⟩,⟨(R u7 Z1127 7),(R u57 Z2067 57),Z2794,Z3824⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4099,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u93 Z1509 93),Z2334,Z3052⟩,⟨(R u70 Z677 70),Z1730,(R u112 Z2476 112),Z3331⟩,⟨Z951,(R u6 Z1923 6),Z2696,Z3658⟩,⟨Z1172,(R (R Z2164 u105 105) u122 122),Z2813,Z3861⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z4117,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,(R u93 Z1563 93),Z2365,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z723 71),Z1777,Z2541,Z3385⟩,⟨Z1000,(R u7 Z1967 7),(R (R Z2748 u113 113) u125 125),Z3719⟩,⟨Z1204,(R (R Z2222 u105 105) u123 123),Z2839,Z3884⟩⟩,⟨⟨⟨Z553,Z4147,Z553,Z553⟩,(R Z1613 u64 64),Z2401,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u112 Z772 112),(R Z1825 u52 52),(R (R Z2615 u52 52) u59 59),Z3501⟩,⟨(R u6 Z1076 6),(R u71 Z2003 71),Z2770,Z3778⟩,⟨(R u27 Z1380 27),(R u112 Z2254 112),Z2859,Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4059 u26 26) u90 90),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u93 (R u89 Z1459 89) 93),(R Z2299 u61 61),Z2901⟩,⟨⟨(R u6 Z644 6),Z4167,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1704,(R u112 Z2464 112),Z3305⟩,⟨(R u27 Z900 27),Z1886,Z2683,Z3613⟩,⟨(R u71 Z1142 71),(R u57 Z2080 57),Z2801,Z3828⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4103,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u93 Z1517 93),Z2346,(R (R (R Z3076 u52 52) u58 58) u59 59)⟩,⟨(R u7 Z694 7),(R Z1745 u66 66),(R u112 Z2482 112),Z3339⟩,⟨(R Z973 u52 52),(R u70 Z1938 70),Z2700,Z3668⟩,⟨Z1181,(R Z2169 u122 122),Z2820,Z3866⟩⟩,⟨⟨⟨Z481,Z4121,Z481,Z481⟩,(R u93 Z1575 93),(R u112 Z2369 112),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 Z730 71),(R u97 Z1784 97),(R (R Z2565 u52 52) u58 58),Z3415⟩,⟨Z1004,(R u7 Z1974 7),Z2753,Z3733⟩,⟨(R Z1213 u72 72),Z2227,Z2844,Z4020⟩⟩,⟨⟨⟨Z570,Z4151,Z570,Z570⟩,Z1621,(R u112 Z2411 112),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u112 Z781 112),Z1840,Z2626,Z3510⟩,⟨(R u70 Z1091 70),Z2023,Z2781,Z3786⟩,⟨(R u27 Z1384 27),Z2258,(R (R Z2881 u52 52) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4090,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u93 (R u89 Z1466 89) 93),Z2306,Z2906⟩,⟨(R u6 Z651 6),(R (R Z1715 u2 2) u33 33),(R u112 Z2468 112),(R u112 Z3309 112)⟩,⟨Z911,(R u97 Z1895 97),Z2687,Z3633⟩,⟨(R u71 Z1150 71),Z2128,Z2805,Z3835⟩⟩,⟨⟨⟨Z421,Z4108,Z421,Z421⟩,(R u27 Z1539 27),(R u112 Z2356 112),Z3098⟩,⟨(R u7 Z701 7),Z1754,(R u112 Z2486 112),Z3372⟩,⟨Z979,(R u70 Z1946 70),(R Z2722 u61 61),Z3696⟩,⟨Z1190,(R Z2193 u59 59),Z2829,Z3875⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4126,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1589,Z2380,(R (R Z3207 u122 122) u125 125)⟩,⟨Z745,Z1799,Z2586,Z3439⟩,⟨(R u93 Z1045 93),(R u71 Z1988 71),Z2758,Z3743⟩,⟨(R u27 Z1328 27),Z2237,Z2849,Z4025⟩⟩,⟨⟨⟨Z577,Z4155,Z577,Z577⟩,Z1628,(R u112 Z2415 112),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u1 Z798 1),Z1849,(R Z2643 u113 113),Z3546⟩,⟨(R u70 Z1100 70),(R u112 Z2042 112),Z2785,Z3792⟩,⟨Z1394,(R u112 Z2262 112),Z2887,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4095,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1481,(R (R Z2325 u105 105) u125 125),Z2910⟩,⟨(R u70 Z668 70),(R u97 Z1722 97),(R u112 Z2472 112),Z3319⟩,⟨Z931,(R u6 Z1914 6),Z2691,Z3644⟩,⟨(R u71 Z1156 71),(R Z2142 u58 58),Z2809,Z3854⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z4112,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,Z1544,Z2360,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u71 Z714 71),(R (R Z1772 u3 3) u33 33),(R u57 Z2497 57),Z3378⟩,⟨Z989,(R u70 Z1951 70),Z2730,Z3713⟩,⟨Z1196,(R (R Z2217 u105 105) u123 123),Z2835,Z3880⟩⟩,⟨⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z4130,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,Z1598,Z2395,Z3211⟩,⟨Z766,Z1812,(R (R Z2591 u113 113) u122 122),Z3488⟩,⟨(R u6 Z1069 6),(R u71 Z1997 71),Z2765,Z3757⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u112 Z2250 112),Z2855,Z4029⟩⟩,⟨⟨⟨(R u93 Z609 93),Z4159,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1637,Z2420,(R u112 Z3296 112)⟩,⟨Z858,Z1860,Z2675,Z3574⟩,⟨Z1110,Z2049,Z2790,Z3817⟩,⟨Z1420,(R u112 Z2266 112),Z2891,(R (R Z4050 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4056 u26 26) u90 90),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R (R Z1425 u90 90) u91 91),Z2276,Z2898⟩,⟨⟨Z633,Z4164,Z633,Z633⟩,(R u97 (R u65 Z1679 65) 97),Z2427,(R u112 Z3302 112)⟩,⟨(R (R (R Z895 u66 66) u81 81) u90 90),Z1880,Z2680,Z3599⟩,⟨(R u7 Z1129 7),(R u57 Z2070 57),Z2796,Z3825⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4100,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u93 Z1510 93),Z2335,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u70 Z679 70),Z1731,(R u112 Z2477 112),Z3333⟩,⟨Z952,(R u6 Z1924 6),Z2697,Z3661⟩,⟨Z1174,(R (R Z2166 u105 105) u122 122),Z2814,Z3862⟩⟩,⟨⟨⟨Z474,Z4118,Z474,Z474⟩,(R u93 Z1564 93),(R u112 Z2366 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z726 71),Z1778,Z2547,Z3386⟩,⟨Z1001,(R u7 Z1968 7),(R Z2750 u125 125),Z3721⟩,⟨Z1207,Z2223,Z2840,Z3885⟩⟩,⟨⟨⟨Z556,Z4148,Z556,Z556⟩,Z1615,(R Z2404 u48 48),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u112 Z775 112),Z1834,(R (R Z2616 u52 52) u59 59),Z3505⟩,⟨(R u6 Z1077 6),(R u71 Z2004 71),Z2771,Z3780⟩,⟨(R u27 Z1381 27),(R u112 Z2255 112),Z2862,Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4060 u26 26) u90 90),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u93 (R u89 Z1460 89) 93),(R Z2301 u61 61),Z2902⟩,⟨(R u6 Z647 6),Z1705,(R u112 Z2465 112),(R u112 Z3306 112)⟩,⟨Z902,(R u97 Z1889 97),Z2684,Z3616⟩,⟨(R u71 Z1144 71),(R u57 Z2083 57),Z2802,Z3829⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4104,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1522,Z2348,(R (R (R Z3078 u52 52) u58 58) u64 64)⟩,⟨(R u7 Z695 7),Z1746,(R u112 Z2483 112),Z3341⟩,⟨(R Z975 u52 52),(R u70 Z1940 70),Z2706,Z3670⟩,⟨(R Z1184 u8 8),Z2170,Z2821,Z3868⟩⟩,⟨⟨⟨(R u27 Z484 27),Z4122,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u93 Z1576 93),(R u112 Z2371 112),Z3204⟩,⟨(R u71 Z732 71),(R u97 Z1786 97),(R Z2566 u58 58),Z3417⟩,⟨(R (R Z1025 u5 5) u29 29),(R u7 Z1976 7),Z2754,Z3735⟩,⟨(R Z1214 u72 72),Z2231,Z2845,Z4021⟩⟩,⟨⟨⟨Z574,Z4152,Z574,Z574⟩,Z1624,(R u112 Z2412 112),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u112 Z784 112),Z1846,Z2639,Z3512⟩,⟨(R u70 Z1093 70),(R (R Z2033 u8 8) u48 48),Z2782,Z3787⟩,⟨(R u27 Z1385 27),Z2259,(R (R Z2884 u52 52) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4091,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u93 Z1468 93),Z2311,Z2907⟩,⟨(R u6 Z653 6),(R (R Z1716 u2 2) u33 33),(R u112 Z2469 112),(R u112 Z3310 112)⟩,⟨(R u27 Z913 27),(R Z1902 u69 69),Z2688,Z3635⟩,⟨(R u71 Z1152 71),(R Z2138 u58 58),Z2806,Z3837⟩⟩,⟨⟨⟨Z425,Z4109,Z425,Z425⟩,(R u27 Z1540 27),(R u112 Z2357 112),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u7 Z703 7),Z1763,(R u112 Z2487 112),Z3373⟩,⟨Z981,(R u70 Z1947 70),(R Z2724 u61 61),Z3708⟩,⟨Z1191,(R Z2194 u59 59),Z2832,Z3876⟩⟩,⟨⟨⟨Z507,Z4127,Z507,Z507⟩,Z1590,Z2382,(R Z3208 u125 125)⟩,⟨Z751,Z1800,(R (R Z2588 u113 113) u122 122),Z3443⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z1991 71),Z2760,Z3746⟩,⟨(R u27 Z1339 27),Z2238,Z2850,Z4026⟩⟩,⟨⟨⟨Z578,Z4156,Z578,Z578⟩,Z1634,(R u112 Z2416 112),Z3292⟩,⟨(R u1 Z804 1),Z1850,(R (R Z2644 u113 113) u123 123),Z3550⟩,⟨(R u70 Z1102 70),Z2043,Z2786,Z3803⟩,⟨Z1395,Z2263,Z2888,Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4096,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1496,(R (R Z2327 u105 105) u125 125),Z2911⟩,⟨(R u70 Z670 70),(R u97 Z1724 97),(R u112 Z2473 112),Z3320⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R u6 Z1915 6),Z2692,Z3645⟩,⟨Z1158,(R Z2143 u58 58),Z2810,Z3858⟩⟩,⟨⟨⟨Z460,Z4113,Z460,Z460⟩,(R u27 Z1552 27),Z2361,(R Z3103 u123 123)⟩,⟨(R u71 Z717 71),(R u97 Z1773 97),(R u57 Z2499 57),Z3380⟩,⟨Z992,Z1952,Z2736,Z3715⟩,⟨Z1198,(R (R Z2219 u105 105) u123 123),Z2836,Z3881⟩⟩,⟨⟨⟨Z527,Z4131,Z527,Z527⟩,(R Z1609 u64 64),Z2396,Z3231⟩,⟨Z768,(R Z1820 u52 52),(R (R Z2592 u113 113) u122 122),Z3489⟩,⟨(R u6 Z1071 6),(R u71 Z1999 71),Z2766,Z3763⟩,⟨(R (R u27 Z1347 27) u59 59),Z2251,Z2856,Z4030⟩⟩,⟨⟨⟨Z610,Z4160,Z610,Z610⟩,Z1638,Z2421,Z3297⟩,⟨(R (R Z866 u2 2) u26 26),Z1866,Z2676,Z3575⟩,⟨(R u7 Z1116 7),(R u112 Z2051 112),Z2791,Z3818⟩,⟨Z1421,(R u112 Z2267 112),Z2892,(R (R Z4051 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z4057 u26 26) u90 90),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u93 (R u89 Z1455 89) 93),Z2278,Z2899⟩,⟨⟨(R u6 Z641 6),Z4165,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u97 Z1687 97) u105 105) u113 113),Z2434,Z3303⟩,⟨(R (R (R Z896 u66 66) u81 81) u90 90),(R u97 Z1883 97),Z2681,Z3602⟩,⟨(R u7 Z1130 7),(R u57 Z2074 57),Z2797,Z3826⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4101,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u93 Z1511 93),Z2337,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨Z682,Z1733,(R u112 Z2479 112),Z3335⟩,⟨Z953,(R u6 Z1925 6),Z2698,Z3663⟩,⟨Z1176,(R (R Z2167 u105 105) u122 122),Z2815,Z3863⟩⟩,⟨⟨⟨(R u27 Z477 27),Z4119,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1569,(R u112 Z2367 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z727 71),Z1780,(R (R Z2562 u52 52) u58 58),Z3388⟩,⟨Z1002,(R u7 Z1971 7),(R (R Z2751 u113 113) u125 125),Z3722⟩,⟨(R Z1210 u72 72),Z2225,Z2841,(R (R Z4016 u26 26) u90 90)⟩⟩,⟨⟨⟨Z559,Z4149,Z559,Z559⟩,Z1619,(R u112 Z2409 112),Z3257⟩,⟨Z777,Z1837,(R (R Z2618 u52 52) u59 59),Z3506⟩,⟨(R u70 Z1086 70),Z2005,Z2776,Z3782⟩,⟨(R u27 Z1382 27),(R u112 Z2256 112),Z2863,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4061 u26 26) u90 90),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u93 Z1462 93),(R Z2302 u61 61),Z2903⟩,⟨(R u6 Z648 6),Z1707,(R u112 Z2466 112),(R u112 Z3307 112)⟩,⟨Z905,(R u97 Z1890 97),Z2685,Z3619⟩,⟨(R u71 Z1146 71),Z2117,Z2803,Z3830⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4106,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1523,(R Z2351 u48 48),Z3095⟩,⟨(R u7 Z697 7),Z1751,(R u112 Z2484 112),Z3351⟩,⟨(R Z976 u52 52),(R u70 Z1941 70),Z2712,Z3689⟩,⟨(R Z1186 u8 8),Z2181,Z2823,Z3873⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4123,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1585 u91 91),Z2372,(R (R Z3205 u122 122) u125 125)⟩,⟨Z735,Z1789,(R (R Z2567 u52 52) u58 58),Z3425⟩,⟨(R u93 Z1032 93),(R u7 Z1977 7),Z2755,Z3737⟩,⟨(R Z1215 u72 72),Z2232,Z2846,Z4022⟩⟩,⟨⟨⟨Z575,Z4153,Z575,Z575⟩,Z1625,(R u112 Z2413 112),(R Z3261 u125 125)⟩,⟨(R Z786 u72 72),Z1847,(R (R Z2641 u113 113) u123 123),Z3517⟩,⟨(R u70 Z1095 70),(R (R Z2035 u8 8) u48 48),Z2783,Z3789⟩,⟨Z1392,(R u112 Z2260 112),(R (R Z2885 u52 52) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4092,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u93 (R u89 Z1471 89) 93),Z2317,Z2908⟩,⟨(R u70 Z661 70),(R u97 Z1720 97),(R u112 Z2470 112),Z3317⟩,⟨(R u27 Z916 27),Z1905,Z2689,Z3641⟩,⟨(R u71 Z1153 71),(R Z2140 u58 58),Z2807,Z3839⟩⟩,⟨⟨⟨Z434,Z4110,Z434,Z434⟩,(R u27 Z1541 27),(R u112 Z2358 112),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u7 Z704 7),(R (R Z1768 u3 3) u33 33),(R u57 Z2490 57),Z3375⟩,⟨Z983,(R u70 Z1949 70),(R Z2726 u61 61),Z3710⟩,⟨Z1193,(R Z2195 u59 59),Z2833,Z3877⟩⟩,⟨⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z4128,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,Z1592,Z2393,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z761 u8 8) u48 48),Z1804,(R (R Z2589 u113 113) u122 122),Z3470⟩,⟨Z1057,(R u71 Z1993 71),Z2761,Z3749⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2239,Z2853,Z4027⟩⟩,⟨⟨⟨Z579,Z4157,Z579,Z579⟩,Z1635,(R u112 Z2418 112),(R u112 Z3293 112)⟩,⟨(R u1 Z808 1),Z1851,(R (R Z2646 u113 113) u123 123),Z3551⟩,⟨(R u70 Z1103 70),(R u112 Z2045 112),Z2787,Z3805⟩,⟨Z1418,Z2264,Z2889,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4097,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1497,(R (R Z2328 u105 105) u125 125),(R u57 Z2926 57)⟩,⟨(R u70 Z674 70),(R u97 Z1725 97),(R u112 Z2474 112),Z3321⟩,⟨(R (R (R Z948 u67 67) u81 81) u91 91),(R u6 Z1918 6),Z2693,Z3651⟩,⟨Z1163,Z2158,Z2811,Z3859⟩⟩,⟨⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z4114,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,(R u27 Z1553 27),Z2362,(R Z3104 u122 122)⟩,⟨(R u71 Z720 71),(R u97 Z1774 97),(R u57 Z2503 57),Z3382⟩,⟨Z996,Z1958,Z2742,Z3716⟩,⟨Z1200,(R (R Z2220 u105 105) u123 123),Z2837,Z3882⟩⟩,⟨⟨⟨Z550,Z4134,Z550,Z550⟩,(R Z1610 u64 64),Z2398,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u112 Z769 112),(R Z1823 u52 52),Z2594,Z3495⟩,⟨(R u6 Z1073 6),(R u71 Z2000 71),Z2767,Z3775⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2252,Z2857,Z4031⟩⟩,⟨⟨⟨(R u93 Z616 93),Z4161,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1639,Z2422,(R u112 Z3298 112)⟩,⟨(R (R Z870 u2 2) u26 26),(R (R Z1874 u5 5) u33 33),Z2677,Z3577⟩,⟨(R u7 Z1118 7),(R u112 Z2054 112),Z2792,Z3820⟩,⟨(R (R Z1422 u90 90) u91 91),(R u112 Z2268 112),Z2893,(R (R Z4052 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
