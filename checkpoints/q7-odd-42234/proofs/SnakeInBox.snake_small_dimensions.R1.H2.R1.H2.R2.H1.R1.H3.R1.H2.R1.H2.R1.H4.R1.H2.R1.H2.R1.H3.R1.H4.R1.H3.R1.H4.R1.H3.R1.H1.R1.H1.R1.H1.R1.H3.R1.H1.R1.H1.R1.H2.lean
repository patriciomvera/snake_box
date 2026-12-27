import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1157564758855909568) (lf 286725) (lf 286725)) (node (lf 10920724719606218145800) (lf 15033171975) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197744829) (lf 120410684874907)) (node (node (lf 663569) (lf 3227943) (lf 663569) (lf 663569)) (node (lf 8781505959783715651750) (lf 116559507521576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 123710025212065)) (node (node (lf 88520954912905) (lf 3359063) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 131954818023496) (lf 105015777091735) (lf 105015777091735)) (lf 14027432139) (lf 1117020815994978472)) (node (node (lf 53328528777241) (lf 57349) (lf 53328528777241) (lf 53328528777241)) (lf 7010609527555859234970) (lf 186923151433748) (lf 141303419363561))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 8560081976655523119240) (lf 12080021521) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 123709890977997)) (node (node (lf 46732801187861) (lf 3473717) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849705) (lf 123157382692916) (lf 132503030849705) (lf 132503030849705)) (lf 44535120453701) (lf 9445746397716005191888)) (node (node (lf 102815008792731) (lf 3473761) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772715033) (lf 131955757547606) (lf 31339772715033) (lf 31339772715033)) (lf 7449731143) (lf 1941613)) (node (node (lf 2617548835) (lf 1523717) (lf 2617548835) (lf 2617548835)) (lf 106115557187757) (lf 188022797295686) (lf 9445818464107209818288))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315267629) (lf 15033171985) (lf 7315267629) (lf 7315267629)) (lf 8338874188302428700867) (lf 1576312102153994270)) (node (node (lf 47832447000599) (lf 3440961) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286629) (lf 136351656640566) (lf 33538930286629) (lf 33538930286629)) (lf 128107132035269) (lf 1603340847750348836)) (node (node (lf 12684861595) (lf 3195245) (lf 12684861595) (lf 12684861595)) (node (lf 136901614297269) (lf 15705342052) (lf 136901614297269) (lf 136901614297269)) (lf 62127843434569) (lf 1080994218402152652)) (node (node (lf 125906229469349) (lf 835589) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405495) (lf 119311441764505) (lf 136904835801273))) (node (node (node (lf 647215) (lf 3490073) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 105563317338136) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 140202699579551)) (node (node (lf 18143619768341) (lf 3424585) (lf 18143619768341) (lf 18143619768341)) (node (lf 6936804533563976614036) (lf 117660629778496) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 129206375243971) (lf 196819494158374)) (node (node (lf 10805829787) (lf 3408249) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 132506252353737) (lf 140203773485231)) (node (node (lf 88858040197222780681601030) (lf 11275395112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084410014100092207262) (lf 136903761928345) (lf 140754603065566)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104984289447) (lf 1106022) (lf 128104984289447) (lf 128104984289447)) (lf 106115691323553) (lf 990912328639266970)) (node (node (lf 1712273) (lf 3424553) (lf 1712273) (lf 1712273)) (node (lf 62126769446959) (lf 125355600674856) (lf 62126769446959) (lf 62126769446959)) (lf 56630687948871) (lf 123710025113761)) (node (node (lf 119307280490633) (lf 3490135) (lf 119307280490633) (lf 119307280490633)) (node (lf 855785096552530070) (lf 123159530176596) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027432133) (lf 131407546245291)) (node (node (lf 87046200935750735069642768) (lf 139269) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 846779546229620890) (lf 121510599237829) (lf 141303419363505))) (node (node (node (lf 319495) (lf 3211529) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1523729) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 123709890928845)) (node (node (lf 117108525703317) (lf 3408183) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 131953475846196) (lf 132504104607917) (lf 132504104607917)) (lf 12101424440460528091144) (lf 9445746397715736690848)) (node (node (lf 102265185861787) (lf 3375461) (lf 102265185861787) (lf 102265185861787)) (node (lf 35737953542169) (lf 1785958) (lf 35737953542169) (lf 35737953542169)) (lf 14966989007) (lf 7584194637)) (node (node (lf 55528088969251) (lf 13422362629) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138605) (lf 119311441748119) (lf 1859763))) (node (node (node (lf 368669) (lf 3424531) (lf 368669) (lf 368669)) (node (lf 11879686315) (lf 1187942) (lf 11879686315) (lf 11879686315)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 84022336846697872777953286) (lf 3547567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387141674337476628) (lf 14228602964) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 128107668971721) (lf 130307497681093)) (node (node (lf 14832378013) (lf 3285391) (lf 14832378013) (lf 14832378013)) (node (lf 101717107875993) (lf 1917030) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192777) (lf 1080994217999302828)) (node (node (lf 1026919682362613892) (lf 16107044869) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 106115691372719) (lf 136903762043081) (lf 136904768684216))) (node (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 14630977560) (lf 7449468967) (lf 7449468967)) (lf 125907840344261) (lf 1843297)) (node (node (lf 18143619751945) (lf 3162443) (lf 18143619751945) (lf 18143619751945)) (node (lf 846776247694688404) (lf 12885737536) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314800843) (lf 132506789388489)) (node (node (lf 10671579287) (lf 3506553) (lf 10671579287) (lf 10671579287)) (lf 9150418326558640242840) (lf 8855446076609906933904) (lf 1974385)) (node (node (lf 95668787273862) (lf 1523719) (lf 95668787273862) (lf 95668787273862)) (lf 1581121) (lf 9150562459341049888920) (lf 140203706269886)))) (node (node (node (node (lf 1089541) (lf 3227907) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 16107233392) (lf 128105521160357) (lf 128105521160357)) (lf 106115557105825) (lf 6510321749)) (node (node (lf 29138736029715) (lf 3309867) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446953) (lf 17047027752) (lf 62126769446953) (lf 62126769446953)) (lf 118210990497987) (lf 123709890961569)) (node (node (lf 6789122479188201341064) (lf 3162463) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 131955623329876) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 131407411962027)) (node (node (lf 106113677893785) (lf 10200743941) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 990910679573217476) (lf 132507057856689))) (node (node (node (lf 1368199) (lf 3178765) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 13422362641) (lf 129205167038635) (lf 129205167038635)) (lf 13624713411) (lf 1008927827197329564)) (node (node (lf 954848893111279748) (lf 3522871) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8855301943827497320592) (lf 109963377180726) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147973) (lf 15772442819)) (node (node (lf 2214830101) (lf 3506533) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119897) (lf 2080986) (lf 66524279119897) (lf 66524279119897)) (lf 16040714443) (lf 13429734148748914294828)) (node (node (lf 29140078370853) (lf 14362001413) (lf 29140078370853) (lf 29140078370853)) (lf 864795044787617948) (lf 999917878962176198) (lf 3080313))) (node (node (node (lf 1679505) (lf 3227925) (lf 1679505) (lf 1679505)) (node (lf 11879686309) (lf 16107315312) (lf 11879686309) (lf 11879686309)) (lf 55530505183301) (lf 140202833862863)) (node (node (lf 118209782161559) (lf 3195205) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740197) (lf 15302344804) (lf 101716973740197) (lf 101716973740197)) (lf 8560226109437932765320) (lf 1062977070778040516)) (node (node (lf 8117414157133615939732) (lf 3408241) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703129) (lf 16644915320) (lf 106115288703129) (lf 106115288703129)) (lf 114912858317001) (lf 1648379043718479918)) (node (node (lf 30239321546787) (lf 2080773) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117023) (lf 136904298930389) (lf 892989))) (node (node (node (lf 1433759) (lf 3391779) (lf 1433759) (lf 1433759)) (node (lf 12819243183) (lf 15704719384) (lf 12819243183) (lf 12819243183)) (lf 8412634141899923931268) (lf 53332555735073)) (node (node (lf 10330428900450345582600) (lf 3211601) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 34638307581975) (lf 17047224384) (lf 34638307581975) (lf 34638307581975)) (lf 1679437) (lf 128108474212521)) (node (node (lf 14966579351) (lf 3375485) (lf 14966579351) (lf 14966579351)) (lf 105016045559963) (lf 14295916739) (lf 62129722499121)) (node (node (lf 26940786663461) (lf 13422362631) (lf 26940786663461) (lf 26940786663461)) (lf 35738222010417) (lf 122610379350219) (lf 141304358904033)))) (node (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 128104984289417) (lf 10200743953) (lf 128104984289417) (lf 128104984289417)) (lf 141300197695665) (lf 6241820749)) (node (node (lf 46732801122323) (lf 3326257) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318524526761) (lf 109963242962996) (lf 97318524526761) (lf 97318524526761)) (lf 963880284776317062) (lf 141302345441489)) (node (node (lf 7969822190145161576584) (lf 3342687) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279136309) (lf 123159664394326) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 1071986469458690218)) (node (node (lf 8264866511433774596240) (lf 12080021509) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4094074925) (lf 990909030104334484) (lf 132506789224625))) (node (node (node (lf 79790579942186610048679940) (lf 3293453) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128655344107691) (lf 14362001425) (lf 128655344107691) (lf 128655344107691)) (lf 14161600707) (lf 1826911)) (node (node (lf 30238247673875) (lf 3309887) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550840499) (lf 125356540198966) (lf 12550840499) (lf 12550840499)) (lf 128107668906183) (lf 195720318328900)) (node (node (lf 6241361941) (lf 3424615) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 131956428636256) (lf 66524279021593) (lf 66524279021593)) (lf 8781650092566125297862) (lf 130307900350669)) (node (node (lf 88253503491431971867082756) (lf 15033171973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211759) (lf 999917328870719638) (lf 25233924152))) (node (node (node (lf 1417373) (lf 3375385) (lf 1417373) (lf 1417373)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (lf 97926681079912863791333380) (lf 122610245099679)) (node (node (lf 963870386017198214) (lf 3211591) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 99517816152213) (lf 16644522104) (lf 99517816152213) (lf 99517816152213)) (lf 181424653697099) (lf 1062977070777794724)) (node (node (lf 6375612447) (lf 3506545) (lf 6375612447) (lf 6375612447)) (lf 136901614280857) (lf 132506252353743) (lf 132507192090799)) (node (node (lf 56628540153895) (lf 1187975) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 136903762026649) (lf 141304358887647))) (node (node (node (lf 1187857) (lf 3227941) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 100066832859176) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 1585320401457250336)) (node (node (lf 119307280507029) (lf 3424597) (lf 119307280507029) (lf 119307280507029)) (node (lf 1396146674501730326) (lf 123158724870216) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 7315529805) (lf 136904835670185)) (node (node (lf 35736342749209) (lf 3473789) (lf 35736342749209) (lf 35736342749209)) (lf 105015911276715) (lf 981902380739748034) (lf 1657386792527724592)) (node (node (lf 89462576903014139050622984) (lf 14362001415) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779502624) (lf 121510733373595) (lf 141303956250817))))) (node (node (node (node (node (lf 286739) (lf 1157564758855778496) (lf 286739) (lf 286739)) (node (lf 10920724719606218129416) (lf 15033491552) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691389105) (lf 999920078253867210)) (node (node (lf 1187977) (lf 3309863) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 117659019165736) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 123710025179345)) (node (node (lf 101715631349909) (lf 3408215) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841239) (lf 17047289928) (lf 105015642841239) (lf 105015642841239)) (lf 13758980293) (lf 1117024664621220008)) (node (node (lf 53330676293661) (lf 1105925) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221098) (lf 186922681532436) (lf 132507192074449))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 12080783412) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 123709890977949)) (node (node (lf 83417800140907063963435012) (lf 3506485) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 125356405981236) (lf 132504104607919) (lf 132504104607919)) (lf 40136939708425) (lf 8302034753247350751392)) (node (node (lf 120407194837147) (lf 3490145) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136297) (lf 17047404630) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 7584194661)) (node (node (lf 1306066984232058915) (lf 1523845) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115557187741) (lf 188022797295638) (lf 9445818464106941382832))) (node (node (node (lf 7379382255801213173892) (lf 3260687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094009381) (lf 15033573472) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 123710025195735)) (node (node (lf 30238650327059) (lf 3473729) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638464533) (lf 17047142454) (lf 31339638464533) (lf 31339638464533)) (lf 128107668906181) (lf 130307766132963)) (node (node (lf 14832345243) (lf 3342701) (lf 14832345243) (lf 14832345243)) (node (lf 106115288719529) (lf 131956697071716) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192783) (lf 1080994218402152620)) (node (node (lf 125906229502117) (lf 1089638) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 123709622509769) (lf 140754200363224))) (node (node (node (lf 9961593105864873607174) (lf 3522841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228259887) (lf 109961363914776) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 8265145767599913156766)) (node (node (lf 13745439023113) (lf 3457353) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777897163571364) (lf 14631305280) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314784459) (lf 1612349146650951718)) (node (node (lf 10805829783) (lf 3424633) (lf 10805829783) (lf 10805829783)) (lf 7084382990303170461848) (lf 8265082710607389065360) (lf 1080995317913600174)) (node (node (lf 88859811084653856798556166) (lf 12080021511) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588751483038) (lf 9150593986187843240136) (lf 140754603065534)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 1916935) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744817) (lf 999919527894007962)) (node (node (lf 1543675923) (lf 3457321) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 11275124776) (lf 35737416605737) (lf 35737416605737)) (lf 98530627489893313900199942) (lf 141302345490593)) (node (node (lf 119309428007061) (lf 3539287) (lf 119309428007061) (lf 119309428007061)) (node (lf 828762948696850582) (lf 125358553464916) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832771277) (lf 130307900334251)) (node (node (lf 106113677910169) (lf 1187845) (lf 106113677910169) (lf 106113677910169)) (lf 855786745484361882) (lf 121510599237781) (lf 132507191877809))) (node (node (node (lf 581639) (lf 3227913) (lf 581639) (lf 581639)) (node (lf 163830319906859) (lf 1523857) (lf 163830319906859) (lf 163830319906859)) (lf 4765294659) (lf 123709890928797)) (node (node (lf 117110136316053) (lf 3424567) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607913) (lf 17047126068) (lf 132504104607913) (lf 132504104607913)) (lf 1477220814650114056) (lf 9445746396616225063072)) (node (node (lf 119857371906203) (lf 3391845) (lf 119857371906203) (lf 119857371906203)) (node (lf 66524816023605) (lf 1917146) (lf 66524816023605) (lf 66524816023605)) (lf 16040730831) (lf 7584194605)) (node (node (lf 29140078338083) (lf 13422862408) (lf 29140078338083) (lf 29140078338083)) (lf 106115557138589) (lf 122610110881943) (lf 1728691))) (node (node (node (lf 9887797121271134814212) (lf 3522835) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234469) (lf 1916945) (lf 11611234469) (lf 11611234469)) (lf 55530505150531) (lf 123710025162959)) (node (node (lf 84023517438318590189256710) (lf 3359043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1387139475112755220) (lf 14362820694) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 128107668906121) (lf 130307766132933)) (node (node (lf 12684861589) (lf 3309935) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297257) (lf 16107044966) (lf 136901614297257) (lf 136901614297257)) (lf 101553310987325458780586000) (lf 1957999)) (node (node (lf 1026919682631049348) (lf 16107217008) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691372703) (lf 119311441666201) (lf 1153058409375531192))) (node (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (node (lf 7449600047) (lf 123155503644696) (lf 7449600047) (lf 7449600047)) (lf 125908377215173) (lf 53332690051153)) (node (node (lf 10330428900450345598996) (lf 3195211) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 846777897163456660) (lf 15705047104) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314768067) (lf 132506789388457)) (node (node (lf 12819095707) (lf 3539321) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433495704) (lf 8855446076609772716176) (lf 62129856946257)) (node (node (lf 100066833784966) (lf 1523847) (lf 100066833784966) (lf 100066833784966)) (lf 35738356260913) (lf 9150593986187843141784) (lf 141304358969585)))) (node (node (node (node (lf 73733) (lf 3260675) (lf 73733) (lf 73733)) (node (lf 128104447385737) (lf 16644104312) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728433) (lf 53332555767837)) (node (node (lf 46730922074131) (lf 3178801) (lf 46730922074131) (lf 46730922074131)) (node (lf 91880723694654925561987088) (lf 100067638165556) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118211393167559) (lf 141302345474257)) (node (node (lf 7969714099905612644488) (lf 3211615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953558581) (lf 136353669906516) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 131407411765419)) (node (node (lf 123708011454621) (lf 10201636888) (lf 123708011454621) (lf 123708011454621)) (lf 4362575925) (lf 8117540287063797563540) (lf 132507057660081))) (node (node (node (lf 1630343) (lf 3195149) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 13422960712) (lf 129205167055019) (lf 129205167055019)) (lf 14161584323) (lf 1008927827197264028)) (node (node (lf 954862087250813060) (lf 3277117) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8855301943827497287824) (lf 116560447045686) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119311039013063) (lf 128658163130562)) (node (node (lf 4093911069) (lf 3539301) (lf 4093911069) (lf 4093911069)) (node (lf 35737953443865) (lf 125359358771296) (lf 35737953443865) (lf 35737953443865)) (lf 14966972615) (lf 132507057873125)) (node (node (lf 55528357437477) (lf 14362386518) (lf 55528357437477) (lf 55528357437477)) (lf 851282596235411612) (lf 999917878962176150) (lf 25233924152))) (node (node (node (lf 1286277) (lf 3277077) (lf 1286277) (lf 1286277)) (node (lf 12685025453) (lf 16644186232) (lf 12685025453) (lf 12685025453)) (lf 55531042054213) (lf 140202833862815)) (node (node (lf 118209782210711) (lf 3227973) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973740181) (lf 1523814) (lf 101716973740181) (lf 101716973740181)) (lf 8560262138234951729288) (lf 1062977070778040484)) (node (node (lf 1302559) (lf 3441009) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 2081002) (lf 136902151184565) (lf 136902151184565)) (lf 132505178595533) (lf 1648378493358686254)) (node (node (lf 56627600613411) (lf 2080901) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 123709622493337) (lf 761917))) (node (node (node (lf 1695903) (lf 3457315) (lf 1695903) (lf 1695903)) (node (lf 16040468655) (lf 131951596797976) (lf 16040468655) (lf 16040468655)) (lf 8412670170696942895236) (lf 1585320401457348688)) (node (node (lf 88520954929301) (lf 3342673) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437260579666835849238) (lf 116561655005256) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315497035) (lf 136905372803273)) (node (node (lf 14966841503) (lf 3391869) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 14698602707) (lf 1657386792662171728)) (node (node (lf 22542605918217) (lf 13422878792) (lf 22542605918217) (lf 22542605918217)) (lf 35738221944865) (lf 122610379350171) (lf 141304358904001)))) (node (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 128105521160329) (lf 10201735192) (lf 128105521160329) (lf 128105521160329)) (lf 141300197630113) (lf 6241820701)) (node (node (lf 29139004497941) (lf 3375413) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (lf 963883583378350214) (lf 123709622460577)) (node (node (lf 7969822190145161560200) (lf 3375457) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558569) (lf 125358687682646) (lf 35737953558569) (lf 35737953558569)) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 8265006124671624773776) (lf 12080685108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4094074909) (lf 990910679573102740) (lf 9445818464107210014928))) (node (node (node (lf 79791760533807327459983364) (lf 3326221) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 14362484822) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 53332690001999)) (node (node (lf 47830433718291) (lf 3350935) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550856883) (lf 12214648886) (lf 12550856883) (lf 12550856883)) (lf 119310502125705) (lf 195720318328868)) (node (node (lf 6241624093) (lf 3457383) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719541) (lf 136354475212896) (lf 106115288719541) (lf 106115288719541)) (lf 1712209) (lf 130307900350637)) (node (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211743) (lf 123709622509781) (lf 141303956185305))) (node (node (node (lf 1679517) (lf 3408153) (lf 1679517) (lf 1679517)) (node (lf 15906349229) (lf 98966247473176) (lf 15906349229) (lf 15906349229)) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 7896026205551489900678) (lf 3227975) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103916265447589) (lf 2080954) (lf 103916265447589) (lf 103916265447589)) (lf 113813212455107) (lf 61029808136231)) (node (node (lf 4228112407) (lf 3539313) (lf 4228112407) (lf 4228112407)) (lf 106115288604825) (lf 123709085556937) (lf 140203907735759)) (node (node (lf 56628003266595) (lf 10200743943) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 136904298930377) (lf 141304358887615))) (node (node (node (lf 139273) (lf 3309861) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 12483625000) (lf 12819226791) (lf 12819226791)) (lf 47833655337027) (lf 1585320401323032608)) (node (node (lf 88520954929289) (lf 3473749) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437260579666835849238) (lf 125357748158536) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755205) (lf 1117024664621449416)) (node (node (lf 53328528793625) (lf 3506557) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276699) (lf 1744981) (lf 132507192107241)) (node (node (lf 10920724719606218145828) (lf 14362402902) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806208975238511067168) (lf 122610245066955) (lf 141303956119745))))) (node (node (node (node (node (lf 548883) (lf 1157564758318907584) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 15301927012) (lf 97318121824421) (lf 97318121824421)) (lf 106115691389089) (lf 999920078253867162)) (node (node (lf 1319057) (lf 3375401) (lf 1319057) (lf 1319057)) (node (lf 35737416622121) (lf 14631108648) (lf 35737416622121) (lf 35737416622121)) (lf 47834057990211) (lf 123710025179297)) (node (node (lf 119307817394325) (lf 3424599) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 117661971955796) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 131407546245347)) (node (node (lf 53330676293657) (lf 1089543) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844221082) (lf 1531274456545656852) (lf 132507192074417))) (node (node (node (lf 73735) (lf 3383707) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 12214255633) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 121510733455565)) (node (node (lf 83418980732527781374738436) (lf 3522869) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 12080431156) (lf 106114751766697) (lf 106114751766697)) (lf 44535120437257) (lf 9445746397716005191840)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136281) (lf 15034171488) (lf 66524279136281) (lf 66524279136281)) (lf 14027448523) (lf 62129722662989)) (node (node (lf 1351717) (lf 12885426181) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 188022327394326) (lf 9445818463007429755056))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315234853) (lf 15302008932) (lf 7315234853) (lf 7315234853)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 47832446984211) (lf 3506497) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661720085) (lf 12886425664) (lf 33538661720085) (lf 33538661720085)) (lf 119310502109321) (lf 128108474425541)) (node (node (lf 10805813397) (lf 3162479) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719513) (lf 136354743648356) (lf 106115288719513) (lf 106115288719513)) (lf 53331750395977) (lf 1080994218401956012)) (node (node (lf 810742502202318980) (lf 1916933) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691405471) (lf 136904298930391) (lf 140754200363192))) (node (node (node (lf 1302673) (lf 3162395) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 116558433779736) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 9371954918371161129118)) (node (node (lf 18143619768329) (lf 3490121) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163571348) (lf 123158187999296) (lf 846777897163571348) (lf 846777897163571348)) (lf 120410416439491) (lf 1612349146650951718)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (lf 9150449853405433594024) (lf 8855378520966094717072) (lf 1144046262788145326)) (node (node (lf 88859811120685952352403462) (lf 12080701492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588483047582) (lf 8265118743802991411352) (lf 140754602934462)))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 1917063) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744801) (lf 1810525)) (node (node (lf 1234000593027235859) (lf 3506473) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 62125695672361) (lf 15704850472) (lf 62125695672361) (lf 62125695672361)) (lf 98531217785703672605851654) (lf 123709890961617)) (node (node (lf 101715631349897) (lf 3195229) (lf 101715631349897) (lf 101715631349897)) (node (lf 855785096552431766) (lf 14227914836) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 130307900137643)) (node (node (lf 123705863954585) (lf 1089553) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 119311307415701) (lf 141303419347177))) (node (node (node (lf 1122439) (lf 3260681) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 12885426193) (lf 102816082665643) (lf 102816082665643)) (lf 1450199766641705027) (lf 1008927827197329612)) (node (node (lf 117110136348821) (lf 3473719) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 12483739702) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1477224663142154248) (lf 15772459235)) (node (node (lf 119859250970779) (lf 3424613) (lf 119859250970779) (lf 119859250970779)) (node (lf 31339638497305) (lf 16107913328) (lf 31339638497305) (lf 31339638497305)) (lf 13893198023) (lf 7315693645)) (node (node (lf 55528357404707) (lf 14227767301) (lf 55528357404707) (lf 55528357404707)) (lf 864795044787683500) (lf 122609976631447) (lf 15168323762))) (node (node (node (lf 1286289) (lf 3178773) (lf 1286289) (lf 1286289)) (node (lf 12684992683) (lf 1917073) (lf 12684992683) (lf 12684992683)) (lf 55531042021443) (lf 140202833862871)) (node (node (lf 100615985504407) (lf 3490115) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387141674136010772) (lf 1786042) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 8560262142083443769540) (lf 130307766132901)) (node (node (lf 14832345237) (lf 3342703) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297241) (lf 2080870) (lf 136901614297241) (lf 136901614297241)) (lf 101553901283135817486237712) (lf 62129856897103)) (node (node (lf 1368103) (lf 16643981317) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 136903762043033) (lf 1153058409375531192))) (node (node (node (lf 1433735) (lf 3277089) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 125354526933016) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 53332690051105)) (node (node (lf 10330428896601853558792) (lf 3342667) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1499191) (lf 131954281152576) (lf 1499191) (lf 1499191)) (lf 981897982156300482) (lf 136904835899593)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 9150449853405299277976) (lf 14430150867) (lf 62129856946225)) (node (node (lf 100067236438150) (lf 12885426183) (lf 100067236438150) (lf 100067236438150)) (lf 35738356260897) (lf 9150593986187708924056) (lf 141304358969569)))) (node (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 101716705222793) (lf 2080775) (lf 101716705222793) (lf 101716705222793)) (lf 141300197728417) (lf 6510321741)) (node (node (lf 29139004465171) (lf 3211569) (lf 29139004465171) (lf 29139004465171)) (node (lf 91882494582086001678942224) (lf 12483723316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118211393151171) (lf 123709890896033)) (node (node (lf 7969822190145161576596) (lf 3277151) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772813353) (lf 17047388244) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 129207851638955)) (node (node (lf 123708011454617) (lf 11274616837) (lf 123708011454617) (lf 123708011454617)) (lf 4362575917) (lf 990910679573217428) (lf 141303419314385))) (node (node (node (lf 1122313) (lf 3244301) (lf 1122313) (lf 1122313)) (node (lf 102266259734699) (lf 14227767313) (lf 102266259734699) (lf 102266259734699)) (lf 15235326147) (lf 995415378645057692)) (node (node (lf 954862087519248516) (lf 3211583) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8855301943827363070096) (lf 14631223350) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107132035271) (lf 1876069)) (node (node (lf 6241394717) (lf 3359079) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023593) (lf 15033221216) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 132507057873101)) (node (node (lf 55528894308389) (lf 1785861) (lf 55528894308389) (lf 55528894308389)) (lf 864795044384964764) (lf 972895731106496662) (lf 25233924152))) (node (node (node (lf 1417349) (lf 3211543) (lf 1417349) (lf 1417349)) (node (lf 15906250925) (lf 2080785) (lf 15906250925) (lf 15906250925)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 819742003801809030) (lf 3342661) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 103915996995749) (lf 1917114) (lf 103915996995749) (lf 103915996995749)) (lf 8560262142083443769480) (lf 1044961022799544484)) (node (node (lf 2214846487) (lf 3457393) (lf 2214846487) (lf 2214846487)) (node (lf 101716973658265) (lf 17047617648) (lf 101716973658265) (lf 101716973658265)) (lf 123709085573321) (lf 140203907735787)) (node (node (lf 30239724216359) (lf 1187847) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 136903762026697) (lf 7315628093))) (node (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (node (lf 11745452199) (lf 17046896664) (lf 11745452199) (lf 11745452199)) (lf 8412670172895966150788) (lf 1585320401457348640)) (node (node (lf 84122774184073) (lf 3375445) (lf 84122774184073) (lf 84122774184073)) (node (lf 1396149973103861798) (lf 117661166649416) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5436448837) (lf 136905372803241)) (node (node (lf 8191210140627843104918) (lf 3416479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 14430134467) (lf 1657386792662171696)) (node (node (lf 26940786663433) (lf 14227767303) (lf 26940786663433) (lf 26940786663433)) (lf 11806208975238779568176) (lf 121510733439179) (lf 141304358772929)))) (node (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 6789194545579406164104) (lf 11274616849) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 12839366271999003951132)) (node (node (lf 46731190542357) (lf 3391797) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849709) (lf 117659824472116) (lf 132503030849709) (lf 132503030849709)) (lf 963883583311200390) (lf 141302345441441)) (node (node (lf 1269787) (lf 3408225) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 14362132566) (lf 35737953558553) (lf 35737953558553)) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 8265006124671624741008) (lf 12214255621) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 11658630518499183001628) (lf 1761367) (lf 9445818464107210014896))) (node (node (node (lf 79791760605864921497911300) (lf 3162383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234859) (lf 1785873) (lf 7315234859) (lf 7315234859)) (lf 14161633475) (lf 53332690001951)) (node (node (lf 30238650343447) (lf 3375425) (lf 30238650343447) (lf 30238650343447)) (node (lf 102266796671155) (lf 15704965174) (lf 102266796671155) (lf 102266796671155)) (lf 128106595147913) (lf 195719848296484)) (node (node (lf 10805813403) (lf 3506535) (lf 10805813403) (lf 10805813403)) (node (lf 101717107974313) (lf 17047486560) (lf 101717107974313) (lf 101717107974313)) (lf 53331750412365) (lf 132507057823949)) (node (node (lf 99517413531813) (lf 15301640197) (lf 99517413531813) (lf 99517413531813)) (lf 1432179870104141854) (lf 119311441764553) (lf 141303956185273))) (node (node (node (lf 1679533) (lf 3424537) (lf 1679533) (lf 1679533)) (node (lf 8707709976289488486564) (lf 100065759117336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 963870386419851398) (lf 3375433) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 103916265447573) (lf 109964048269376) (lf 103916265447573) (lf 103916265447573)) (lf 120410416455883) (lf 196819964190790)) (node (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (lf 136902151184553) (lf 132505178579145) (lf 140203907735727)) (node (node (lf 56628540137507) (lf 10201653272) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 123709622395033) (lf 141304358756543))) (node (node (node (lf 270353) (lf 3162407) (lf 270353) (lf 270353)) (node (lf 16040452263) (lf 105564391079976) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 123710025212121)) (node (node (lf 119307817394327) (lf 3490133) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091763) (lf 13422608456) (lf 105015777091763) (lf 105015777091763)) (lf 7315497029) (lf 1117024664621449384)) (node (node (lf 53330676293663) (lf 3539325) (lf 53330676293663) (lf 53330676293663)) (lf 105015911211163) (lf 51132995510293) (lf 141303419363565)) (node (node (lf 10920688686960707141640) (lf 1785863) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11806208974138999439392) (lf 122610245066907) (lf 141303419248833))))) (node (node (node (node (node (lf 548899) (lf 1157561459784024256) (lf 548899) (lf 548899)) (node (lf 128104447402149) (lf 835591) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744825) (lf 999920078253801626)) (node (node (lf 1450129) (lf 3408169) (lf 1450129) (lf 1450129)) (node (lf 62125695688745) (lf 123156577386536) (lf 62125695688745) (lf 62125695688745)) (lf 56630687883331) (lf 141302345490641)) (node (node (lf 101715094446217) (lf 3473751) (lf 101715094446217) (lf 101715094446217)) (node (lf 855785096552530086) (lf 14631469140) (lf 855785096552530086) (lf 855785096552530086)) (lf 15906480331) (lf 131407546245323)) (node (node (lf 87045020344130017658339344) (lf 1106053) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 121510599237843) (lf 141303419363537))) (node (node (node (lf 188423) (lf 3178761) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 12215001142) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 121510733455517)) (node (node (lf 99516339658901) (lf 3359031) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833321) (lf 15704948788) (lf 132503030833321) (lf 132503030833321)) (lf 1477224663142154308) (lf 9445746397716005126304)) (node (node (lf 120409073901723) (lf 3539297) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953542185) (lf 15302606948) (lf 35737953542185) (lf 35737953542185)) (lf 14027448519) (lf 62129722662957)) (node (node (lf 29139809902627) (lf 12885991488) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 1540282755446259734) (lf 1859795))) (node (node (node (lf 630801) (lf 3326223) (lf 630801) (lf 630801)) (node (lf 7315365933) (lf 835601) (lf 7315365933) (lf 7315365933)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 47832447049751) (lf 3522881) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387141674337476644) (lf 13423296584) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 128106595131529) (lf 128108474425509)) (node (node (lf 12684894365) (lf 3211631) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184567) (lf 17047519332) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192781) (lf 1067481769849749676)) (node (node (lf 1026915284316102788) (lf 1917061) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200686117051) (lf 123709622509721) (lf 140754200232120))) (node (node (node (lf 1433745) (lf 3195163) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 117657945423896) (lf 4228243495) (lf 4228243495)) (lf 117111747322053) (lf 9371954918370892693662)) (node (node (lf 31338296188951) (lf 3539273) (lf 31338296188951) (lf 31338296188951)) (node (lf 828761849185206420) (lf 125357211287616) (lf 828761849185206420) (lf 828761849185206420)) (lf 129206509461699) (lf 136905372803301)) (node (node (lf 14966595743) (lf 3473785) (lf 14966595743) (lf 14966595743)) (lf 9150449853405433594008) (lf 8855446076609906966672) (lf 1144045712696787118)) (node (node (lf 100617059377319) (lf 12214919222) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 9150593986187843240088) (lf 1153061708313116862)))) (node (node (node (node (lf 13020217476) (lf 3219847) (lf 13020217476) (lf 13020217476)) (node (lf 128104984289445) (lf 16107044871) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728441) (lf 53332555767885)) (node (node (lf 1220629) (lf 3522857) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 131952670539816) (lf 62126769446957) (lf 62126769446957)) (lf 113812943986883) (lf 141302345474265)) (node (node (lf 119309428072601) (lf 3277149) (lf 119309428072601) (lf 119309428072601)) (node (lf 855784546461073558) (lf 15705210964) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832738501) (lf 131407411962059)) (node (node (lf 123708011454623) (lf 1187973) (lf 123708011454623) (lf 123708011454623)) (lf 35738221977645) (lf 121510330671253) (lf 132507057856721))) (node (node (node (lf 1237127) (lf 3326217) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 12886089792) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 8265136760400524181660)) (node (node (lf 810733705035423876) (lf 3506487) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8855234388183685070992) (lf 105565330604086) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1477224663142137864) (lf 15369789635)) (node (node (lf 1286173) (lf 3457381) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 16644784248) (lf 66524279119913) (lf 66524279119913)) (lf 14966972619) (lf 7315693613)) (node (node (lf 55528894275619) (lf 14228168788) (lf 55528894275619) (lf 55528894275619)) (lf 864795044787683484) (lf 122609976533143) (lf 2039929))) (node (node (node (lf 1417361) (lf 3195157) (lf 1417361) (lf 1417361)) (node (lf 15906218155) (lf 16107044881) (lf 15906218155) (lf 15906218155)) (lf 46734412161093) (lf 123710025162911)) (node (node (lf 118208171548823) (lf 3178821) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608667668) (lf 15033909344) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7969930299079227113608) (lf 128108474179749)) (node (node (lf 14832607389) (lf 3375473) (lf 14832607389) (lf 14832607389)) (node (lf 106115288703145) (lf 16108044400) (lf 106115288703145) (lf 106115288703145)) (lf 101553901350691461298487312) (lf 62129856897071)) (node (node (lf 25841275035683) (lf 16644087928) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117039) (lf 123709622493385) (lf 893021))) (node (node (node (lf 1695879) (lf 3359011) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 10201382936) (lf 11879702695) (lf 11879702695)) (lf 7822338331541218279556) (lf 53332689952801)) (node (node (lf 10330428900450345598984) (lf 3178833) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772698647) (lf 136352327729216) (lf 31339772698647) (lf 31339772698647)) (lf 1053955576194228418) (lf 136904835899561)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 105016045559987) (lf 14698586323) (lf 62129856716849)) (node (node (lf 1384489) (lf 12886007872) (lf 1384489) (lf 1384489)) (lf 35738356162593) (lf 122610379350227) (lf 141304358969537)))) (node (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 128105521225897) (lf 2080903) (lf 128105521225897) (lf 128105521225897)) (lf 106115288670369) (lf 6510321693)) (node (node (lf 46731190509587) (lf 3309873) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494649641645491191824) (lf 105565196386356) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 927851487757353094) (lf 141302345474209)) (node (node (lf 7969822186296669536392) (lf 3318163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772813337) (lf 14631485526) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 7084274890716363292816) (lf 11275378728) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4362575901) (lf 972894631594852500) (lf 141303419314353))) (node (node (node (lf 40134926082057) (lf 3260685) (lf 40134926082057) (lf 40134926082057)) (node (lf 128654538801323) (lf 14228267092) (lf 128654538801323) (lf 128654538801323)) (lf 13624729795) (lf 1008927826794610844)) (node (node (lf 1237015) (lf 3277119) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 123157516910646) (lf 12282405043) (lf 12282405043)) (lf 114912455614601) (lf 59930162274341)) (node (node (lf 4093878293) (lf 3408231) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023577) (lf 15705309280) (lf 66524816023577) (lf 66524816023577)) (lf 16040845519) (lf 132507057873069)) (node (node (lf 55528894341157) (lf 1785989) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 999917878962077846) (lf 25233924152))) (node (node (node (lf 1679493) (lf 3277079) (lf 1679493) (lf 1679493)) (node (lf 12684992677) (lf 2080913) (lf 12684992677) (lf 12684992677)) (lf 97926090784102505085681668) (lf 140202699612375)) (node (node (lf 963857191877664902) (lf 3162439) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103915996995733) (lf 16107651184) (lf 103915996995733) (lf 103915996995733)) (lf 8560262142083443753096) (lf 1062975421309026468)) (node (node (lf 4228128799) (lf 3482023) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280873) (lf 17047683192) (lf 136901614280873) (lf 136901614280873)) (lf 132505178595529) (lf 132507192090831)) (node (node (lf 56628003282983) (lf 1105937) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 119311307448473) (lf 208914457788476))) (node (node (node (lf 927837191354318982) (lf 3195173) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226795) (lf 98967321215016) (lf 12819226795) (lf 12819226795)) (lf 8412670172896167501956) (lf 12986944728738600452128)) (node (node (lf 101715094462613) (lf 3391829) (lf 101715094462613) (lf 101715094462613)) (node (lf 1396149973103861782) (lf 14631370824) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 6241787981) (lf 132506789159081)) (node (node (lf 1318945) (lf 3441021) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 14698569923) (lf 1657386792661942320)) (node (node (lf 26940786647049) (lf 14228185172) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238779568160) (lf 121510733439131) (lf 141303956250849)))) (node (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 11275477032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 123709890978005)) (node (node (lf 46732801155093) (lf 3424565) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 14631206964) (lf 106114751783081) (lf 106114751783081)) (lf 1646665) (lf 141302345375905)) (node (node (lf 155033153011739) (lf 3440993) (lf 155033153011739) (lf 155033153011739)) (node (lf 66524816023607) (lf 15705227350) (lf 66524816023607) (lf 66524816023607)) (lf 6375989319) (lf 1071985919098699946)) (node (node (lf 8265006124671490523280) (lf 12214902838) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187765) (lf 52232641372183) (lf 8892402629997261095088))) (node (node (node (lf 110512261243017) (lf 3211535) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703013) (lf 1786001) (lf 3288703013) (lf 3288703013)) (lf 15235375299) (lf 1576312652513787934)) (node (node (lf 47830836387863) (lf 3408193) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (lf 119311039013061) (lf 1603340847750348836)) (node (node (lf 10537361557) (lf 3539303) (lf 10537361557) (lf 10537361557)) (node (lf 101717107974297) (lf 15301656676) (lf 101717107974297) (lf 101717107974297)) (lf 53331750412361) (lf 132507057823917)) (node (node (lf 125905692598437) (lf 15301910628) (lf 125905692598437) (lf 125905692598437)) (lf 1432179319744348190) (lf 136903762043093) (lf 141303956054201))) (node (node (node (lf 918828892453732484) (lf 3473689) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1433647) (lf 12483493912) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 140202699579599)) (node (node (lf 1253401) (lf 3408201) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (lf 120410282221763) (lf 196819964190758)) (node (node (lf 6375858207) (lf 3375481) (lf 6375858207) (lf 6375858207)) (lf 136902151184537) (lf 132506252353741) (lf 140203773485263)) (node (node (lf 56628540203047) (lf 11274616839) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 136904298930329) (lf 140203773386943))) (node (node (node (lf 401425) (lf 3211559) (lf 401425) (lf 401425)) (node (lf 16040583343) (lf 109962437656616) (lf 16040583343) (lf 16040583343)) (lf 47834058006599) (lf 141302345490653)) (node (node (lf 119309428007063) (lf 3539285) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107957911) (lf 15705112648) (lf 101717107957911) (lf 101717107957911)) (lf 7315628109) (lf 1080992018976014504)) (node (node (lf 35736342732825) (lf 3383707) (lf 35736342732825) (lf 35736342732825)) (lf 102816351084699) (lf 186923151433796) (lf 132507192107217)) (node (node (lf 10920724715757726105608) (lf 1785991) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691421857) (lf 122610245001371) (lf 1157564758855909600))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c4508c1e98f7262c4c1864d0b6e1f943f08be702ca31ea65dc7c30ada16d423c80190026222c47184ab135233a464f8cbb1339341e31c86789a0b0d043e44d03885e125a680cce719f133fe39e805e99fb07fc447c823111d22264b2888899f731245f94cf98032005c35e4cf78e7a1e9267ac1cd03fd33c61e68c6c96e72dcc44f4c1399e2120c609893c99e72dcc47c4cf1839a1be44e089a919df120c3704c9b8032004c37c8c9a99db0f046504ceb85760f5c1c24ce98032005c00987c70f860d2c1a386f30dda26544d289c9137a0a4410186bd19cf33244434ce5802e005400980f1059e338e668885a99c309ec03b4cdf8b0a152447c867b19bb207448f4cdb86821f1a66cccd1117d335e4308cd5904225a43da4c9f802e004c37c8c9e99a70d4c3e34c1f802e005460f4cd192ea2272610c017002a308265cc019002632e42578ccf8a922722666c6430b65307e60f87c69977172465d87c29997237c664c9751255331e4b48cc5924a2182661c6f30f853306453897f117932fe40e896290cb25b44324cbd92c625944604cb98dea32e44e04cbb93821be465cc1d9132932de4608cb5903a258c3d94cb38df230e2658c17307c932be32f807690cf25bc4334cad8032004c63c87c7135a175464dcc9b135132ae39186ba99531bd44e44ca785760c242078384994b0aac2124ca393420f5c4e84ca185760c2264fc1ff132932765e786e0993712ac24189c099331d6c2ac87a0992f259c64acbcf0dbd324e2c189ac99230adc1a08308991f207c4454c69867a31a2646c65509d2182a645c3c7134132263088584990f2584642c97512e5320e2e287fb0f8532062df87c898ff260c6018c6d04f607a263ec5bf0f8d31ee2e287ed0c9a1aa42d985b70aea149c3e184b5092d31e600c80150b0531de1a987c498eb15b42da4c738b921f0a638cb89113531be1e38b7c98db0adc19d830898d715b42dd864d0b6531a64ca8c67802e004c60bcc1703fd319632c85b898c70aac2134c5d8ade3172630cc05058d317e275860a98bb187c30248a59046229262dc35d0556089262bcc5711ed3166629899898af206c62ac9610f69314e3db896118a325d444e82ca989f160c626c82111f9312e40d892b0d7931262c18c47925e255c47d4c458fde2742621c2cb188323f461fc925114530f646f8c3b92ea23da61cc3570f9130de35e8c3597862282619c56d0b7616cc32689d098631b74617cbf512bd30b600c80170d7a30ae5eb87b69853258c613c96512a5309632b85b89313238c4ab896693031fb44e841e5930600440074001931200044c0806303ca2104440c95d1101308e1a387c498431f1460fc3530596266260ec999002e00541654c1b868e1f1a60bc88b103e305a60cc46b09ad305e4b387b6982b25a4609c4ab11cb20844724c118baa1f0a607c4890b42148c36e4c0d86a61fe43e24c0b9082236e4ae88da9813120c2554c0788f21b72602c7b717ab2f5444e4bfd8032004c5fe4c03856e0d041854c018fee1f0a5ffc1d913812ff62558519095d2fee18a81d905962fe63708bf791362fd64bf893497e7114c35e4bf18fda177c3e34bef8e521cac0254bed8ada16fc2d94beb8daa1b4c288873f00bd2fa636a86d30a2211ba5f3c53504fe01da5f2c7eb0fc12f8e283824f00bd2e7e5cf8b3697c3141c3044bdf8f560dd43024bdd845a0e1a5edc3db07b201da5ecc4430afd2f5e4958bd592ea25825e9c0c7018a2de25e8c8ad179f255c49d4bcd811e16025e5c1a50dad2e8e1ed86610fd12e7e5cf8a0317452f26275800e978f0f141c24b9f940626ec5cf8ba516492f164b386b91787207c4974bc181820bda5dfc4530afd2ef60ec82f49777030404f8bb58b4616045d5cbab12012e7e59e8bb5173e08cc1188a43140626ec5928127024a2ecc5ce8b9300be180c5dcc5130e2d2ed65da860b16491c2e38587ac976b2e7c1198bb516492ede1bc87ac976b290c5018b3d1767197432d80769763206c44e82c8975f206c47b8580975b02642c04bab904a23d25d4c6d70da21bbc0e24ba791362e064128b80971f00240db8b8e974b15dc0074b9f967a2e9c5cf8ba50f520e2c3d38a4314060f6c1ec8077164a196c3054ba7973e2e943d4838b1486280c59e83db07b201dc2748b24974b280c5218b3d174a2e7438f8ba393762e8c0074ba5967a2e7c50189bb07b60e2c3d5800f17462c9432e860a974713ac5924ba18e321c7c12d850700bd2e7e4dd8a031726003c5928a431406049c275871f167a2e763b0875f00ed2e6e41f8b998096203e4078832972f202c04c8809901200225cac6b109d61c725c9c6b1001d2e460048b8f809620244b68830971b1edc17a8b8b92be2e264bf88a6970b2e1441e4b87920220944af87b0970b25b44774b83904a120c5c0c9350db92dfe274865b0c052df615c839f07092dee24784e508812de60ee81df16ef0024031880d12de20fa5bac83f00c52dce40e897696e310d4218871696df135426985090acd2db60f380770106021450d834902312dae2ba800e96d315c40074b678156165a5b2c31f0f692d8e05582e696bf2d7c5ae4b6186562aba5afcb5f16c20704557833514f12d865af8323063e070453e4b5f86220b8c5aecb5b155e0cac5494b5b86320c7c54b4b59803a04fc094806500bd) (ReplayFast.packedGroup 6 0x7f600c801503f21ed44b0881b11ee160c4d68963103a247c0008991130207f24e6c5970ade26d24c0c33f06aa32244ce468193522704254c01900263022177cc3b12c107f60008991016e02ac2b681150b2a16cc0bb860d0d0218e433a89b883f300044c889cd03f20c440fe87c51a4e1f1a0fec9cd130226e462289a503f2006400b801303fa2664193899505de1bbc37c86f5137a26a44e486bd0a923432177c9cd03f20c4425441fd939a260462289a503f20c440008991016e262c4c180111a261eec0fe8bff13620bbc4ce8c9118062ff46904bff816e27340fc8c45134a0c4468987bb03fa26a44c089b9003200540098c59135a333c2c141fd802e004c65986f31a1626544e4892b06360a4440d899d110e300c0e681fc83f32734000899103f2005c00a8c931a4e328c4cc82cb113a206c3e38887069a0d844ce8bff1329328e1ac87c69927006400b80151866266416588a310421f0c47e8c9298670d643e241f9939a31144d28019002e00540fc8c3313320b2c44e8ca3114130ce4e68c45134a07e468787bd0f7626044dc8001132202dc4c58983003200540088c330b0626b40558117008a32a41068d109a1f006400b88f711f6328e40d881f110e24bc65186bd139226f43778d0f132931664e68001132202dc4c58c5913a107e60fc8d12992717646494d13939a12a63e489d1003200540008991139a17644d6858311ee206c46f85cd1362177c4dc85e11352004c3f589c91a2615242cf84a883f3273462289a50002264400b801506b20d341b08999133a07e44ca4d29839a0c2a693c019002617642f085df135a26a44dc8ccf18f1349641289010b41348e2e687c885df0bbc18d89950dde32cc4de89c11352120c67c8c9f0dc1342e3768d0a9a43011408c8117028a05940cd4d1f904a24d43704ccf91ee23ec40d881f11be24bc66784ae9a3b1d545f24bff802e004c5ff4d1b92ea221a0fcc2cb113a206c44388bf13a2005c00987eb13920a440fc82f11a330e4c1fa4ccf9946333a482c9651209345e5d585a09a2b25fc4804d138bb217844d689a918f218442a488f919ba19ca654c6ef196626f44d48cf9199232a2619ccb3186626544e081cd03b23446601899c97ff2ffc0ff4d0f802e004c6744d0184ae0b9a674c2910405327e5fa892898671bb46198c9e99471b9c6854c5986b22fc42e680ab0ada2fb408a85950cc205240cd4c339a0226f2000c0b70002273461980c1133a3164198833713322694634ccf113a1316661980c1133a00044e680b7002e005462c8ca318d1337e4218949116d333629d86a69977070437586d29973120c36e4c69856e31a2645c6ad0f5930ce00089cd016e30cc1888325066e26744d28ced134130ce00089cd0f6a26c405b8001139a30cc4d289d11916005c00a896110362274165899918da26743da89b11866269400b801512c2206c44e82cb133227046258c2d132a26f41a781c118ce2682619c7b500320054009896112d2206c41088f710c2160c07889ad030a30cc4dc4cad802e00546294c69861e0c240e68c68994b163c1744c9b869e3292644c99518962702631c34f18c524464b6891098ff006400a8c8898cf0ae41cf82e2989707646334847869e0aac20e48199232039e0318819108d000605b80e7018202fc4ce8c9b18fe26640008311065a312c4ca4001933a31fc4cc8c9b002e005400982cb00022274451881b1042216c46f88fd01e231e44d685d1137206144d283471959326e00b8015002631144d28c7f13320ca4165889d1036216c07881851a2131fe6518c909897006400b87c519361bbc46f8c4b1379304e2a4867897fb00640098cb31352304c4e043f3926a25fc46e4001933a00045fe8cdb1332005c00a80130f8e1f0c1a5899507e6080c4438c7b903622741c982ce87e7005c00a83f305220b3c4e488a10dce207c4de892f19f100064ce800117fb306c4d2400180260054078885f103e238c445899d0032005c3e38ce9069626a44ca8bfd095607fc10182850906000260fc7a90e31039e05b89b1183e039c63f8c1f197217142df85c9137226b44d48cdf13a1307e6878c1f1372171463d89d0984315cc6664c1f9a1e006400a8013183e16fc2e489ad1352160c47b881b10b603c40c289a51842322c4e84c1f9a1e00540098cbb01e2061460f89a49977006400a885b10be206c40f88f71976324a687cc45134a343c688c9811371343e4c18019002a004c008818501e2216c42e881b103a23dc48f8583135a15b42df8bed0b6a18e433a860d0b2210bc0074d0b99f226f263fcd0b0b9226a42e289b90622006400987c518fe26641968d0f132931fe18887c51a22269468585c9135216fc4d685c51372006400a80130c22161447b881b11be12bc2a489c90dea265463f83211339344668585c9135217144dc83110032004c19989950f8a343e37a86ef139226f42a48cf91a1b332c2574d0b86221f1a66fc019002a1fac4e4861119bd342647b8975123932e665c8c45134932e64c5898300220c741948333133a26644ca8c911806079c5b585b50b6614cc0b98076984331e447b88fd103620844518c21133a324460e4c21984232a646f88870032005c0098cb903fe12bc4ca85491951313e33884ae983f334c4cc8019002e005460f89ad0596313c4514c1f9976)) (q (ReplayFast.packedGroup 6 0x21404180d11bff0d3408c4dfd8b1e133a6fdc3b705e937e623c8d9a9be3023c6f848219042248a6fbc74b0fc537d606886809be70d94055836a9be3110c2cb4def836a1aea40fc93b103e22b417a4ded8cae0134028864d0c6537ae2e68ca29bd31d9438b4de78e421ae26f2c6dd17ea23d2605cc0b00c533766ed8cdd0f61378e2e487c89bc3027c1654ddf8df2287c6eec1d90dbd376e2a48672915725944554dd992ca24e26ebc1b5058e30d45f94dd581a20d1408c4dd3813e36aa6e8c08501060c441988a1b01a204626e7c04d131e03440584dcd94ae014402686370c8e18d26e5c1dd0dbd37262418dc78a9216844808825123619ca6e2c8fd104335dc41089589b87013c4c781c49b83242449288ae98b3316447b4bab8906114c2d08bab0afd36fe042808306220cdc08c8a1a991b021c0428311064a32326dec337030a1ed433a8cdd99ba258a68bcd170b0136ee0da86bc9b731b9c5248a5103b236de14882009b6b03040c285a31202209448d86749b67061433a4db1810a020c03289d901ae037419f811a9b5f34544af4dad9782289a6d5cc570b0136a6032804d0255369e06085a29b4b168c66accd51211368e060809f0b4636666cc82c89b4310fc2764d9f85221dd26cec6470d4d366e3a586dc9b33345444d4d978c721d2c3f04d9586960c2a4c1c98317e5364e1ab87c49b231d2c6c7ccb9149136364c186ba9b171ee45eb86ba9b1306146094d8789de182a6c2c3370f6d231e35987ac9047208c4634d8389de18226c0c9771aff207449686ba9afb0d0415b82e29af7290c6bcc5490ee535de2a487789aeb021c041834b044d35ce19d84269ae31d2c36f4d6f8e961b7c5244d6d83e20fd26b5c4510d7135a60f980ec9acf183422185989acb07643704b8b8f6e2e2c17b4d63809a263c05882ea9ac3229c4bf88589abf16942418a489abb27544c58079012602745c84d5b904a229c6acc2f903b22922613cc2710b9355e2e485bf1466114c51b4d558b4a128c0764d5382fe026c0754d51801221fc406c96f1019353e3a5876f1a0e1fa26a6c18317372e6c0314d4b818216926a4c243047e0ff26a3c0c105f10fce1f984a69a8b120c2a48d438ee62e044a74d418776031c17b4d3f82fa0eec1fd4d3d86ae089a69dc087010a0cac18c8c8d145d34e604f85829a6f061433c4d358e9634ce0e686de906320c40254d3186221eda697c1b517e534b632b8a3a9a570f1c2114d279a2628ca690c09f0b01344e22986b89a23260c35c4d0f86621ed267bcc490d71202e22184d09013202c4044cf58f62257c41289011492333e24185a0991b32345134c938f62027c6498968995325ec649cc4d0b0132361e684249913027c1644b6996d225ca63ac4530d72311c2bf4c698ae63232474c96d11d10ebe218850308e90eb61d780590759314e2b786049897157c67b4c458a1a14243684c0986860c1a4e6c7e10fca0f445f349c18a1e11ba4dec50f08e926e6027805101121d1c3d249a9865a00dc0784995964616fc58a44a98eb6155c3d1440d879a1f920fec35b032a04620fcc0b7095226940fc840d132a07f41978999064631a44ce488b8bba1aa2340c5c118e912a60fc84a90d022662254c9a903f210344ca8335138210344ca81f9016e005c00984a90f6626744b382b7103e0c2c4458cf4935300044c881f9067e26742068995066a2704254c1f9081a312c4ca440d881a26a40fc84a903f200044c889b90b8230224dcc40d135207e405b8c45139a16d2206c1f9000226446498c89133232a40008991007e02dc0088119022e051420680b493030cac3da440d8002264401f8c89133207e400b8015081a2604629440d83f2103437889bd19f2260e5eb87b0881b00044c8803f03ca11742698c89133207e42068ca9137200044c8803f016e046466789a502ee260c3d8896112c6206c40e892b123e33e433c89bd0a763062654cca903f132b618c8cac9a1b09f41124d0b8922003a667c1f90d030cac3404ca9802e00541888c52991307e400089911912324e2eb8c08991307e4000899106aa00fc05b8117015630224c1c6391316260c0c589d10fc22f9c3f24c599036247433a4c45930600445b5440d83f21034604c9ad003200545fec58316db23dc5b4c81b12c21ec24e6c47916d110360fe831103f200044c880b7081a27324d8ccbf0f6110360008991081a175c4d481f917fa12a625489b096d300640098c4491c7255c471440d83f22ff44d8840d135212a64e08c09095110360fe81f916d2266418c899d065626941888001132202dc4c1803f0232062c2068309061a1ea43d581e516da117424784cf0a4a11025b4c31103f200044c880b71316260c00880ab16d204542cb85950292143c02f81bd05d60b9c20a82b7134a0c7c4ce4bfd816e00044c885c10ada16d423c81f90032004c5fe89a9188b12ac604c8e3103e2ffe4b387b097fb12440f249cd932a0c8c1978335133a26644d282b718da02ac20082e493030c440fc8001132202dc08c8117032a02ac4d2832b133107f60fc81fd195a2662340ccad03f107f60fc80011322006400a81fd0f6a25844b3881b103e23dc4718583135a17042eb8681136107f60fc80011322006400a87b512c2259c40d881f11ee238c2c189ad015607f44d889cd0d0207e42358c2d1379) (ReplayFast.packedGroup 6 0x1d241c984650fae25dc40e889f05920b1c04781a50b2e1eec36a470b93b2263c38887090f5a2094007467d8b0e19f43854da98eaa1fa240dc81d011e227c164470b8c6a161c3f4870b070a36a42fb881a8e17161c3f48a5300d2019c15c8a230e161fd45178393147e1d8c15c8a230576289c18c89d9131e003c2c3860d104a1c846f6c7b3190f321c3eb470b94a6161c38587e89b9b117437d4d1b816e0bda412c7ab09d62e541bf860a8e170ae451182bb144e0c644ec898f001e1eac3d4874b0b0e0144027804d0c6e18cc38584eb1492182c3d9837f12be2e544128749126a1194603cc0708811c2e03480670ec518d62c3806900ce2764028804f009a263c31a87ab001e0ae41ba87e9076a1fcc3fa86330c1613ac3b146358b0e0144027804d0c6a0ed43f987f50c6e18cc2b78d1a8c6b1c2c3f885870fd236fc40d8051009a18d46d8c9d9131e2e926adc7230d711c2e2c38051009a18dc319856f0e161fac68dc7e910371eb4034806713b2263c5c987628e170e7c40385870cfb38443f4458780ca27646e68ded14ae19f4529870b144e206c6dc85870fba035c64845878e16289c40d82b70cfa294c1a08d5b14ae37346f6806900ce0194027804d19b617442c585870cc60b942f983b10f5a0f5c3f1838b0e2208da40dc70b144e356c52b804f009a0ed45158ceb0be636a2385cd5b1b9a19f4529870b14a2295c6f68a3b0c72183403480651b6219fc3ee87d91486198c2f885f3145e206c68d891b104a24047118db9810a020c1ac85d91c09346e04280830ce619d42a481851466286c2ea83591c09206e5178089010a020c027804d14460ed41c983131a36386c4b8897312ee209440d881d1202247444f86730cea0b242a48185011e28cc50d85d509aa044c23c80b70b4d36c66f68a3b1ab628bc33e8a531b9a18e43068db91b621f0a6dcc60d0c7237346f68a3b0cfa294c52b8d5b145e1c2c528806713b2013c4c78d1b144636e41c68a2b057228fc2b785f30f5a387c1c44e25834a1aea711cda7143536e668d8a231c46287c18d82911c4a25cc40d88bf12a20fd41db87e30e9636e43ba4e258fae36e63918db91489346e1c983131c46287c1488d1a9c471bbc37c8a45149228cc39184830fae34944b84d1b9a3628cc5248e2183b2385e24185a11c1f32744834d1b8dda292452281d90e4606d43eb81fb1a3625ca6dccdb10f861f1c65186ed0dde0c4450d8a33143e369c01b890b111e36e26d8c5d90ba2286c6da8a429ab7295c6ac8ded1476295c33e8a53194e289c3f78087010a013c026842508460c441a9835d06be0ecc50f8a1b018236c46ad89709b630e346e6870b14a218343eb87210e46293451f8a450d5a17c470e83730e39329e3f78087010a0f341a384248cfb295c6f6806513b236c45178ca70cfa383c51380d719e1383e6f68a3b0cfa286c3d8895f104a24046fec6391b4d19f66538db1145e1c2c5288dcd0c721834042808301560d4408d867d0bae383a653cca71b9a36fe30f8a3e994f36c45178a570c1a1ec44b0881b1b7e258c40e891f113a257c41289011bda28ec3858a510c7201a40328a430cc6337433a85f31466329c5138ded1476373431c8089010a020c2d185a11b4e02dc23c8a1b0bae37f40894ca7944628ac6538345143633ac1c685a301c20b22653c3cd010e0214027804d084a329c20e4dbf94461ec44af8825120236c45178ded1476295c31c8087010a01a4032804f009a0c4418c8d3b144e19fc3ee8663083a17cc653c3b3196a329a6d8ce1712e6206c4b08db11302288a6d8ce1712e6206c4b08ded0e16294452b8dcd0c7218346df8647148633746de87b51466286c2eb8db09b7f385c4b9881b12c237b46e68051009a18cc33e87b31b630cdc6df8a1b015636c270ec56f0f59385e52b860d14561c2c5288dcd0c720214041804f131e293451f86470ade290c66e8dbd1466286c2eb8e170fae0e341c98a2301560ae408d859705d20d5423581c69c2f175c0448083009e263c3908723148a1ab423585970dae135c05586f103891c2e52b8ded1b9a1834034806700ca2764027898f0e1619fc3ee87d90fd61fcc3318a53145e15bc2f885f31c2e289c18f87b512c2206c4b98e1d14560ae41c587ad1c3f2e4c11b4e1d945e013c0268a23076a0e4c70dc7d70e42293451587170f520e1270bc63914ae1c2c3f58a530fe628bc306867f148637b46de8a1b00ca01a433185f30fba385c027804d067e386a70bca3b009e01343d8895f104a240470b8e1b876a33ac5154e17856e0c2465ac0b70b451c2e52b870b144e3844515881f87ae1f8a385c60d1b9a37b451d8a57196a28bc0448087103e294c70887a10f62258440d89731c2e0e341c98a231456293451f82b90ade17cc3858388903f384440f4e139a2a246a40fc089010e1e8c37a86f31492287c51981d90636120c3f186e1076e207a65accb51ab30f1c5154cb59c26289c0438085084a108c188838d1c2e25c465a882514a6229c1ae835f143e286c0608d589c33076417c4e178112021c3eb8e158e4229343aa87a0996b0c4465a4e13879a1f8c708c7551499383e5218cdd146538364bf894e9c170ae41c24e09876e0e3420e4e07810a020c1888319064a288c50d85c11c0b02ac08d4cb5996a25da6f6cded14ad380e642891c9c03))) (q (q (ReplayFast.packedGroup 6 0x3bcc77d8ef7083a0354141829f00e62e8c3ba87630e421ab4007845f0da13bde1c684131ded3bee4fb874b174603525b7c9f7146e033c2e5803f16de1fa45ce8b0e9df307046334b6f8cbe16bc5b74eb996163ae458a4ef7858e3bd60d2821e9de7058c06a4eef892216c275ccb051d723b6667f87e49d733b445598ed916262c1424f83e90fe62c443918eef14ca0c943d9896112ce25d44ab892b12aa24ec35d81a51de21d2c3ba86df050609840e68eb9043d3bc65d18eec9ddf033c7764ee992c2259c4ba89571256255449d86bb0eea1b7c0d28ee89ddb27dc51b8b0f160e2e74775c6570fd13ba61418ee7839a08725c9c9f7135e2c3c5838b931cad3afe3a58ebe9db32c1437c85c91db13b9623c8eda9dc7058409e81989dc3063c09381749dbf00fc0ca85dd02313b762218edb8a76133a76bc6ef0f893b4651b89f7068633b415d830703ce3b445898ed7162938363b989359c1a24d276cceb70f953b5e3f78ed49da33b4458287b112ce255c49d834305760c1c0e68b0d19da034c4fb8a3703ce01dc58a865f1d9d3b563f187e50a6e05c403b4ed392ae1d2c49d86e29da32c541a182bb060e2c340e68ced016e1ec44b3895f12ae25fc49d89011d9a3b3e6b887e89d9b18e42d14ecb990a2542764c4690da13b1e1c5838302822e82762c31106322a6c761c39f08393b0658a8b0d0f72259c4ab893b039a3b046778b049d8309f413d8ebf8fd233fe32b8b068e871cfc67f47418e8201743a14bc993ee28dc4d787d70c1a2c1c5648b0f1792049c5ce4bc99792181a75ec7230ee61dd435d8543047e0a4c75dc063107a224a75ccadf0fe62c443a58af3146a27d475c8a810de22c3458587230d761ae436e87730eea10ac28c823f0526122c44988d792da235a75cc1d916193ade3f78b149d6b120c3d88daf0b4d3ace13c82369d6318ec33c8eaf8a321682200c40f08020c1a756c7eb0f853aae3d98c2f0dc13aa617382e3029602c2753c3cb019a0c225f4cbe91d4b008436a4ea38a1a158a750c6f51b253a7e35c845315ed332e66584aa99c300c46704e9d8eba3a6e1ec87e29d33007401085969d2f17246614e95836a114c7394e938dce1b62748c3df0fc93a362b685bf0b292f6e03b8bdb1d193a3e1ef8e8d8cc21f92742c1b51d0a37ba745ca1300ed3a263028607087a13ba743cce703fd20f64b6883c9d0b30d41634e83890639f2740c43109dd39fe59785d515ed39f636e8c9f0d7139ee00e80210b3139e63f487e1078e201a4a2c96d128939de03180c91086252442b4e75876e1fa2739c57f188e1af2738c3d7061d39be72485a09cdb114c2538c3d0afd39ae2fb87ac9cc307343704e4185221de24ecca2f125f329c52b48f794ae390447b467d8112020c23c84830cf923de51f88f70ade161c4c789d914ae28ac52687e50e161eb4007837b18bd23de6ac8a490b0e0224042804d00a2183451b86371cc21aa42ef85db143628cc241892f148a23dc36e874b0fc2295a47bc06713b224dc49d897512ae23dc48385810b4a027c05b80c11446289c60183410f8a1bbc0f44e698f4a399e3998a4c925f022404384530afe23d447b88fb12fe25d44ab893511be24bc36e84ab1ca61d2c01b8a51143e1bd43d1492d92ca110c49686b897072e0c47a4c198baa306247cc96511f1398e62386b89c372594496485d92ca21726acce1b1ab2294c51d804d00a216fc2e286369c37398c70d8a2a9ccb1fbc3e34e1b947e161c51d85730b62263c4ec800f086e182c1bd8e1b14ad398e51f8a3b0ae6392e4c789d91c9539863f68a569cbf25944704d599476356452b48b1919222c272dc6ad0da1381e18f82f69ab335645288e110b0e39043f04d59947e396c30f8a431c0e16f451985490b82286c30687b112c6259448f867b030a28bc52b8d591c3628aa38ac7150715386e2c38e1a9cbb01940268128931326242534e5b946e381c02680510c6e170c2e38a33143628fc2b9858700ca013430687b112c229344ba892b1ca629143568c931446396415c8e4d0252317a72cca3f1caf15cc3d64e55856e1eb2729c7231a25381e51f8e531c0d392e7258a4c9ca715cc4c789d9149a28ac5c98e5185761eb2727cd9b0e2d381e7038a489c9b263c4ec800e9c0f289c72780b7147e15cc2c385b114ae381c3d9895f1ca225fc3a588a71c9a1fa2703c5870112021402680511c0e0c7c31b8a2f0fea1aa2728c4791861393e51f85730b0e16ca726c3b705ed392e5c987ac9c932f3c4834e478112020c4ec806909aa135c22e849c9c8b0af43d64e439c76230a6e8ce071ba2289a720c81d145530663768c189c7f33542d04e3d8382288a60cc0890106306271dc95712a938e62418549094d38de15c87ac9c6b1ec4177c2ef0afd30fe2b685b091fb23f461f82c89c67114c62bcc570afd38c617b8bd305e9210642080629c5f0304716c4830b4938ae2418c310f6138a66468a2e9c4f02dc0884e238906387e2d0890712ae24ec36e4e1b8c6a1f925d2c67b12472494491481d947e18d438589d9131e2e942c389d9131e1eb4007837b0c1613ac526470b93b2263c5c98a4c8cfb133c51946358b0e01a40338051009a18d433e87eb0fde1fb43f48a2f0c6618dc3b1856f0b0e18344ec8051009e263c38583830f520aec00782b9144e209451183130e42) (ReplayFast.packedGroup 6 0x12c419896f112a0a4c5c9c26304c20bd207dc0fb16192346478841392de234207dca3513ea1d2c3f386390b46168406386db1e120bd206dc0db01f6104c14182ab053e2c4476a8b0d1da22acc4fb8a371e1a2c543f187e50ca62e4a76ac0db1dbd104e7688ab301f63b5453280c101b6107c212838d073e05dc54d83171dbe2c4c3db896112be25a44ba897f124a22744538861058e0be420981a51dcd3b7e37c87c49dab036c7688ab301f63bdc14182ab053e2c447858ed51dbe2c34786cb1316121ec44af897f1202259c4ab893b12aa2c5451a89ad13ea1f8c3f2874b0c721ddc36f86dd0a86121c5e985a29dab036c4fb8a371daa2c52785c6f90f9717843e54ef7807e036c7688ab301f60fa451a89f5083e0e341cf8a9b1dd22c4c18c87b112c2259c4af897512ae25fc44e893b114e0b1c0d28227043a1bdc0e68b0d16220be417a80c71e153ba637c8f029a9f04fc05a492b807e044210cc1770839036e58a8ed1156603ec06d821912562c2c14f8eb7162616743d88969124a21844af897f1202229c4b38957127625544b08975113a3be454d831905562c4420d828307d228d44d689f50fea2c246a78a650bce030417c82f704ce3ba4209818102f60ef445a88b912de245c419884517de018c3ba851d0ef13ba63788a3513ea2c3475e87770dba14ec23c84d49d7b3c2436d815f0b4d353e54d86f113ee00fc088808f059606940f68222925708641558b11053e0a0c75b8b130f6224ac58a4d0b807e178408c492b92ce255c4aa89f7146e1c8c3ba874b0fd22ecc58342199da22acc07d82190de23be454d892b071a10546854c7198e20be2495ced11566086477c8a9b0de203ec51a89ad146e26bc20e81771d6e2c4c18c87b112c2257c4b4897512fe249444e88a710c2104c1138225034a06fc0e682c705960be409b80c1018a2994052819110a2017c4ae84f1106a0e6402542199da22acc07d8b0b125608641c6839f082a2a6c685ceb716263b143d8896112be25d44bf889d114e0b1c77b81a5039a089c17c803f0182299210ccb0b1da22acc07d849f083a05dc75b8b130f6225a4492886108262c543f98b1104322c32495ced1156603ec24f8a35135a28dc4d786f90dee2c345898b110f6225844af897512fe24ac4b9889d1202342c1c6839f074610541d08a9b1d8a017c39182c9058e13c435c87d7036e04e40258837106a25244ae885311a6115c00284871a960292685ced1156603ec37c8b130f6225a449288610dee2c44586849f083a05dc2098b15043310740bb87f504322c22209c035007e2994060832501dd08664b0897512561c8c35d81a50d72258c4b2891f12ce255c49d895513ee28d44d68a37043a3ba40e6874b1a9e1b843f48779090e18e42a3867508ae185c4698b0712ba2ecc41a827500960e0c0db82b91535036e76882190de203ec2ce89f7135e036c14f82a5082603740b48171001e1abc22f8b150fd20e1c11b87090da1036e7688ab304323be454d86f1016e03ec2ce89f71d6e2c4c18c87b312c2257c4ba897f113a229c17c81cd044a3bdc01f841d02c6036a10ccd0b13ee03ec2ce8ed101b200fc1558b11161608647818b151d7a2c32685cd0b16293c0e2f087c89ddb092c1c14d0b9616086405b8ed115661fbc3f98b1316221c8c3d8896112be25d44bf892b114e1aec0d2821f18ce073454d831905f1086607d859d0df21bdc5868b111a16086458a8ebd96263b444fb80dd0e461ec40b88ee91a1b1d2c3f44d0b8df22c4c58686f7162202dc7688ab301f616741f481ef13ee28d44fa8b150fea2c2439187b112c2259c4af897512ae25fc4958955114e1aec0d28c6715360c6417c82f7039a077c10e803f01b6054c7848ebc81f703ec58644cb839a0be207dcb0513ee28dc07d84cb0de2342c58a87e30fca3c1432f803f17b60a7c6864d0b9dda2c5414f89f7146e26bc5b58eff0fb2342c2dc4eed8de23be454d8ed11566378c58983190f6625844ba889d1dda2c5453286f11bc62c4c7688ab31df22a6c18c87b312be25fc453896712ae24ec4b08975113a0fa44fb8a3513ea28dc4d787f30fea2c447818ef7039a0be417a80bd1e171b7c784c74d0e9e337e0318cdf07793c0e781841d0f521eac0078ee308be12441c386d10882093c3868f078a0e1d12776c5cb007e045c08c808f08360b2c0d2822689972c144fb8a371dda132c58a8f058fc61f9429b86610c9a2f6c14f841f084a0e8c0cc4ebf8df217243e544cb9dda03ec5828eb709963afc58a4b85970a018a75fcb131da22acc53283250f66259c4ab893b12aa25844ba892b161627dc51b87f316221c8c35d81a51e0a087c0e68ebf0dbd3c16141829f0eea1d2c77fcba3195e1fa2265c4cb16292e4e29b807689971bdc5888b131da22acc53283250f662c2c4fb89af0e462e4c77f84cb1d7e3ba2781c3851dc61072780c74b1de13bfe3d5800f1dfb12442da4eed81f62c142e5803f0232062c5828eed16293ae637c87c881f72c1475c80fb16293bee1558b109de720cc43b8bef0376026c1654b6f834a0b1a07dc6f113ee28dc5b787e30fca1984326865f17b60a7c13e841f084a08941d180fb03312dbe7688ab31df22a6c37880b713ee26bc3f787f50fe62c4c58883190f6625844b3895f12ea255c4bf889d12aa229c17c81cd16de)) (q (ReplayFast.packedGroup 6 0x7c0e541c7803e071a0e4c01f0391071600f81c49dc702147714d4f803a353a740c5031d010ebe01083ae9df71bbc3e44ef38b8a1f1a778c1bd046d3b9e35687390da53b660c2832907ed3b460a786371d8301741da4dfd807e0462683c551099d32be274871697df14dc29487a297b71e7429587a49793369c5324bb389d214e25cec5730b61036e06d83c71629258e18b8bc092ab0d743e2493b807e046a480c70d0c11227e4b2889e914f04f4210489d8e721c5c28186d0907f05b41c2483d8e6a1cdc02f4833847e0b1a265c83d00c503ee127823681b72c545d9883f1626036c57980fb06b60d3c5328a9b1a1e259c6fb89571276132c58489731201132e41f8b1301b62bcc58a80fb06b629941a78a9b1da22acc687895f12fe229c4b38957127625544b08975113a0c445d98df713ee28dc0f784cb162220cc480cbc9160920ce3f28e9d0cbe2f6a265ca6507d228d44d685490ee61ddc1208b93052622544b7883319be2fba07dcbb31da22acc41f8b1301b63b0454d83190f6625844b3895f12ea255c4bf889d12aa229c4808963161225cc58284cb05060a7c1528efb12e62c141f480fb0eee1dd429d872113ee28dc4d7872316162c3c657818f00ee2e7432887e6995f1ab4210838d07460b1c02f81a51db22e7432986a70a1e1b5a265c9f7146e26bc20f8425071a06541638a650086069406084cb043925ce32687e492c720fc5898ed115663b0454d83190f66258c4b2891f12ce255c49d8bb301b62bcc4fb8a371a0e1c844b98b11055610940bb8caf160a37f43f387a10c723af629d8678995f0aac2128f0503161f9474e8cae92e7036c579883f16263b445598bb31d7a341c3908ec115360c643d9896112ea22741c682c7034a0e8451b89af0746017c334896712ae24ec4b98723160a2c2c5878dfd1db31ab438b85030dad3af620f842105060aac0bb8ebd1621341e06d8af3107e2c4c7688ab31d822a6c18c87b312c6259448f896712ae25545d98d0716222c3c762c7550fc5341e2a48d770ee60a0c3a584250fce05dc6834ec1907e2c4c5d980db15e627dc51b839f16fa107c210816105060aac14f8177162201dc75e8b090ca21f9275ec5490f62259c4b1895712ca255448f87770cf21d2c31c87e697672ecc7864cff84d609a417a4cdf81360e6c1644bb3907e2c4c06d8af317660d6c5328ed115660d3c54d8d0f12be25fc48088a712c6259448f831107d228d44fa8b150fea2c242a48cff160a030417b82f904ce3af431e863b19bd3af633c85a702f611fc66f4cff81b62bcc3fa8b090a922ecc1ad883f0bda2c4c5328ed115660d3c54d8d0f12ce255c49d895512c225d444e831107d207bc51a89ad1dce3c0467f87770ee609045868eff1b96077c78948398096245c41c4bb397662c5275bc7ab07092ece41f8b1301b62bcc3fa8b090f62259c4ab893b12e62c145d98dfd8e962f2665c8b0c97673b44559883f1626036c57987b112c6259448f854913ee28dc3f486390cf205dc5838bb3053e3b147608f0e92e73b44559883f1626036c5798b090f62258c4b2891f12ce255c49d895512c225d444e854903de27dc51a89ad146e33fc3f4874b0ee61ddc391872b0e520a0c5878b0b173a3be45868a9b1b960c644b9838d058e0b240dd887b122e20e4025861716d704c433d497393ee26bc5b5841d0316058c2f685b2916b120c4b288b492731a6c3d248e18f3a14343d148b592721b7241fceb7107e2c1406d8af3161a2c543f187e50e9618e4711486192ca2384256483f962a3adc76c4419816e0be21dec1930845036e0f783e91da22acc24f80db06220d74589835b14ca0d3c54d83bd162a28d44d689f51bee106406087b712ce257c4b4895712fe249449d88a710c20be417b8267161a372c36e8489090e20fc0ab8cde907f03bc075803d012220a4406c80d0011106676c8b04877b2c5406d83111da22acc1ae8b13069e2a6c3d9895f12fe229c1ad8a650832030417b82f91bfa24041f487f30fea2c445848ebd161a1ecc4af897f114e030417b82f904ce24044b38957127625544b08975113a25cc0f78dcb1b4e28d44d686390c7a1fa41de8bc9116a25bc779441981b60d74589835b14ca3b44559834f153610641888dfd160a3bc40f78b0d107e2c52789cef3052625bc44a4eff92be25fc453896712ae24ec17c86e3016e11e42db483f87d21fcc3fa8b1116121ecc4b38957127625544b08975113a25cc4fb8a35135a27d451b8dcb192e07340ef8eff0fb22f243958b0f173a054c779896f107e225403182930a861dda779c72b1de52f2651a89ad17913bfe4fb8a371dfe3c3e1408233161d325e64b87b29de33c0458a4ebd87d228d44fa87f316223af45864dfd81b60c441ae8b131da22acc1a78a9b0f66257c4bf8901114e259c4ab895512c225d44b9835b14ca07bc77880c105f20bdc1338f0f162a0fa451a89ad0fe61fd46fe8b1116121f643918bc98eea1dcc5e4854707360e64788c293101f012c40788949e1f1d2c58a8dfd9bfa1fa2778cef11e1b2c443f98b14983f307c1c14ef78096115c41a88d392ba234a778cb0501b62c54773c31106ba2c4c7688ab3069e2a6c3d9895f12fe229c4b3895712aa25844ba897307d207bc51a89ad0fea2c243918ef10e961f645e487750ee60e6c1cc85471dab) (ReplayFast.packedGroup 6 0x264c7dac35f1f693f1e2e484d699b3027c76c8cd905913f1605082c89f87059c2114fc1801a00c27dfc03704013ef6356873b0dad3eee01b84ae9f731c942a387729f6f029442888409f6b17343e34fb38c26183c5cc4fb1986a0b2a7d7cc410b09310e04f8c431a413eb67af87b29f5716fc3e14fa9836a37c66648cd10d7a37c41654fa78ada17047d2c0d10b653e8e0eb81d316ed3e8629d86729f3f132c4674f9d8b8216427cdc5450ce53e6636a86d104b207127cbcc450ac53e5614883f49f2703441844f9183620b1a7c7c29113b93e3614887769f172d3c2a48afe9f131b9c3694f8786be1f327c2c48315ed3e0e42680a49f032c0c7bfc2911aed3df62b8846508813dee14387769ef30cbc3d94f778bb23dd61a687c69ed717647b54f738a9212b27b8c08100fa19e27b7c5e10f8d3db651f800d1191002622c800911a93dae1af87c69ed30d343e24f67830e3d9640b886c9ec7183c7b0c4550afd32564b381d919293d7e7af8335065629da7afca7d065e2a5a7aec7b31eb73d6c191832f15253d6e53b831914f13d66117871a9eaf197c330800c9eab14a429984d49ea7151c2a18b9a9ea312fc261879e9e9f03042d34f4d9e9a29e419c8a5c9e9b0c941918a589e9705b40954f4982ce06627a3c74300be11b436b4f45907a1c5a7a1c0750a5e3d0638f89e104693cfe299852f08813cf6019802f0b693cee29485689e7314cc24e4f3780e614cc79ac0d50b693c5678a8b4e9d4b007c7524b5980161ab45018b589e67152401b84ac9e632a445a68d6515853cbe03887649e5b14dc3b28f2b80e2199a794c01f003a0b9a793c06f00d6199a792c7810f1a1c5a791c5710d621eb2790c17101ad3c7e2d18dc19b820be278ec467099d3c6e22e84ce9e3305c406e40458106011278bcf1714f20c7452c4f1786660c6c52e4f158e462d025acc56f0d5a119427585990e2e2784304873916b13c4e53480c115693c3e358800e9de7165c0a685909407161c3128a02942f0abc12a82490e31284e21884611409284615e802f00620c32506c05b0251282600f801d05d5281638b89e10e91280e2f8862713c2017a4ffc2e705ca27ee12b81c693ef15bc27584e30be211c42c849f3836a0b1a4f7c6ad0ade11944f5c4eb0881279e2ea89e58dda1f224f0c717049e1c7a4eec18506660ff24ebc24b038926de66083f4930f06cc35d497f8fda3bca007c9cb001d25d64d9897492df26bc4b7496d934e25b24b2c99f12c925764dd895c92af273c4ab494993a625224a0c9c7128124964d58924922f266c48b490d93262432484c9c3121123ae4df88ea919b265c46648cb9346232a464c9b7119101de4c780769177263445d402d803600b2011c9850045072e00f81ca808b006c022404180360102021c01b008500ee03d803a807301ec01c403d80f600f201dc025007500e60128038807b009401e4077930e01da006c00d00ed003e508800e92eb27ec007496f93ee003a4b6c9ef001d25964f3800e92bb280c00749579426003a4a4ca17001d2506506800e924b27cc007491793ca003a486c9dd001d2426504800e91d7281400748cd93c2003a465c9eb001d23264ff800e9177275c007406d80da003a035c06b001d00ce019800e806300c4007402d805a003a011c023001d01be037800e805f00bc007404b9176012a004c8bb0011226645d8898905f22ec4174063922e018a40ac917102920de4a48836902f252440b48139292204a416c949105920464ae881090f3257443c485192ba2142415c95d105521f64b7894090ef25bc486487392de23aa438c96f10ed213e4b7884e90df25b443e408d92ca0232422c975108921264bf8848908725fc421483b919220ea431c8c910c510b6492842c9097249448441a392ae068a216c8cd08592126465842c834721cc0d1484590e2068a421c86f03450236424808c9077212c0464063908a018a41bc84300c5012e41d804a906b20d40254817906e012a004c8170011205640a80089027204c0044811902200225e9c02717a52de60148b78939b00cc4e6489d8d5a22726a9c3291aa526e604389b89e170d847854f0d8dde2552685c3611a153a9e1a28ea69a770c4469d40cb804e032a14bc07f052d0a5603f8294830f01f40c3418980fa0622052c01501490a4e03f82928373005c0dc41bb802e06ea064c0270191078e01481e283c300a40f0448b8056122a246c02b0919116600c845888af006422b454b8102152a01dc013007500e600980388a9f02042a7454d8102153201ec0130079028e00a80a29e0b1bb46f141cb8496072a780c35318cd3be61a78ef89d4702247514e018b9a3802681c0331a05270601089c0937b00844de4569811215a224ec033093912660198498893700cc24d44978066125a239c02108e5011601680448ad702242b545638112158a2b3c0890acd15960448564815f007405740b3803a02ca058c01d016102d600e80b4855f021c15742ad810e0ab2159c08705650ad604382b4832f02140cb419d810a0672020c02d0081067e042819e808700b40214199810a06625f3c03317cd035601780d481af00bc06b40d9805e036206ec02f01b911be010846e8563021c158419b810a066a0f5c03103d507b601881ec83d300c40f44475804211d2238c02108e111de01084769dff)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c4e54d838f5639ec4d7800b137618444d987a90042007c4cf8d83134e44a488e89932272245c1898393226e272c89f89bf0dce1b5289fc00b22761f143e183610bc223344d581b508a60b1c89ecc410afd44ee00586f50de623346eb89aaa26f0e4c4d78611227644dc4df513b935e18443d4800b00ae007c82d91350e42254464287d6a26f1c8c89b513980aa014c15c83590762282289bc98d130a00441c987d712ee23e46bf85810afe2eb40db81af0142447e22a844d17214476308800b0182061488f88ff1a42447289ac7a90042002c02b801f20b61b5437687210dde26ac6bb8291119944a600587ab1cf626bc4dd86111b06269c899897711f2014c00e801b1196232415c91272252245c690899302221efc08951338f520084005801f11960ae448b83930fae274c39087eb0dae003c39189be9b07360c898c7ef13a544be39087230dae26fa6c1cd83225b266c895c2b91345360e4dd87ab1cf626bc005912b133e18444d982bf057a0dd41b789d30fca360c31c835f177624326c1c99f0f5639ec4d789b3003a006c00580570fca1f8c31c8f190a6e2eec4c98111031601dc33187611b0544ae4cf86111366007400d800b2256245c15e89d3078e1f943f186391e3214dc5dd899306be044420f818b04e601da895c353141144a63d58f1901ba05a430251278f56066c0b091150c0944967118908a24714bc3045121803a006c0c580cd0221447e18e800b10c603ac04f911d93360ae4465511b8f5616fc74c5119892e16e288bc19f032e1a140b287e4a22b059c0cd51138e5e44461ca87d6a21f06dc35d510d8e761ce402f510b81560b92884c05b00b21d1a883c38d05d1383e70785a4a20b07640608483006e352c483890b191e218c458820101de0fbc17d51038de6135a880c4390a4e127287fc48709122dda87ec09f21f730ec2c150f9824a182287bc7330f3543d604f88fd0b0543ce217849ca1e325dc70d86b8a1df18ec7a74c37986e0b1a876c0c114e92ec65d888a8a1d70e14126838aa1d337bc74281d912520e4c5fa8b890dbe0be417a815b1e11439e3b990e598521eca871c1c10da543860da8d7ea1531e9c85486b8a1bf367c86eccc912a1436e1cb817f07f9436617b90bd0776132a86bc167032d43561eb8382a1a7070439d873905c60b9c0a5805ea1a32e7c5674b8f835e2e3a867c3df01ad43361a08306a19700ac5cc90bea19324d43ba49cd939a16c2863c35118cd43163f78fb4a18718446d550c182d2035285fc51f02be2dd285ec2f704ce0be285dc47b0b4942e604882c8a16f1fe480450b58d9a1b3c28a4f418f523d02859c00d005d42c60ca811aa15f0074010859aa15b16d42998d02a157174460d50a988861642853c2a9084542960478c04a1470aa43d04bd5813e343c5ea82c8a143218c485509f8ff6306a84ec7230ee532261948c88a13712c42178470a13315bc30f8594a12f1fec7e6c5db1f9942560da81fea09f02048275093810a02246ac86a6a123113c253508da11a021404485870d5537560ca85c71ba9423e4a88772a11b021404486a8a11700ac01385a4a113132c413803aa10f012c47950858b9e187c2b78ffea08f15246ed8f9b0cf2185c823508384ca09a4100508188d61b4283fc33320fb06141fd507b83a61b7a81dd03b0e3141e6218850308e141de8178598a0eb120c2535073905620d2838c3fd20df208c493504da09a129a836c67302b219ea835c54709fa1dca7eac1a51fa941a623d85a0a0cf060c09c8674a0cb11ac8305063811e1662830c56d0b7a164282fc5c10b2941762f089e4a0b71b4c36b86ed08dd41661968c88a0af2dcc16450558ade2cc2829c46b0b2d41463948772a09f01fc3bb4f5381023d4a826cd1511b9412e3978b989bff03442e68dfea09315243bb504782f62e6a822c5270acd410e23c8440a08317547ff5033a066180a81fc7330da140f64eb871ca077275c36950398c2602842c04f658cea19cc0aa81870a8e3d9281bc1d9166940d601b84aaa06705b43045031830e20dc436502f827e02ba7b9c02b004a3dcc4f8502d886e14b424b502b834e3fb2814c1f50dc5409e01c84ac930f1cbc4c3502589f22e6a5c6c1d91719408e2808562a04306141fb501f889e12ba80eca23001a245a80dc611160d40662b68596a02f120c5a650158a7e11fc256501382b6055c077501182be18ec5ba490f8c3a205c4874c05980a0b22807c8a111c6129a806c9230ce93e6e30a8f9a8d031704340500b8116168a804c6e71845401e35686d6a00b14fc33c468181a21a041868591085e00c2000c01500260004076500388d61b62800c0d1022d3ffe23585909ffb069c5c84ffb88ca16427fcc1570ce93fde2b985cd1f493fd63e386ed0bc93fce29085a09fdb132c7f68b749fe311545cd4fef89962dd47d98dab013a024c7f6c831089220327f5cfb31a41313e4518cc5189a2284471809f006e114c5df8c4f13513fa62658b75108220444188fb308913f9e0508099106220d4404882b03a63f9601d81fe9fc718347f0c4431c693f7e2f08fcc9fbb23f42c04fdb84ca09a40fd4fd98f6a258461d84cb10822dd44188fb3089220447ebc0991b551126224857e9fab110c36b4fd3944e286c7008a3a9fa3114c3604fcf88a616127e6c6ed0f853f2e04f8fc99366) (ReplayFast.packedGroup 6 0x7c89d515b836a362a8a9c17302da0e1a8a7c65300ed3b3668a8ecca29b02dc8a5c177022144ee1558226a2671ccc36b512d8b4626ca895c18507ee230465f8d84a23b1d743ad80768c9f193c896511b8ff6334a864c053003a006c08d8117019e066a627c1b5189e0b2a7e5c0550036007c111822704de0ac27e4c29103b2432436f4fb180161bd46dd88cc990717345fdc3610f8d2fe614881fa941307640fd464f9412446c4d7859d00162fe45fd864f124a1bb437c86f3137e233400781b50e461aec4e98e8512660e4c452896d05961fbc7e5464fa2962fec5fc8a09223626bc029801d0036193c4df8c830f7a45544dd86112256027c4c9811b022e058c898819a9907282488d89af0c9e26fc229914b17f62fe42ce800b0f8e320c1c9896d1f920d7404f88cd225606d43ea8fb10d81320e504911b135e193c4df8bfb17f244ec005800f1412446c4d7864f137e114c24f8bf90dfe394c1b08931121a313404f914e8c9f127c8a58bf914121bbc64189bb22aa1f1c88e8a090f56002c60d8fb50c9e16cc2d88f3781aa3cd603984968c9f1eac0058f370c9e125c79a49cd8f5619344e6511d857e1eac4c789d312e6193417e85b30b621f841b180cf17cd320e0058bf90dce003c504911b0a92453488e8c83226545360058bf90dce003c504911b135e18443d4801f00ae416c390895112b2321449187d71bb60e4c465863912da45044e9514b97f62fe4504911b135e002c2e487bb0b9a17144d5890d1376027c308912b137e1b9c0078549226645264a988f90b0144ce3d4800b003e015c504911b20b61c8488e877312da1d2c4e987e10fc6198432f83cf00ed44ae00584530b0a23ec47f8bc3114a0b2c0da89970dea3a96729800e97f72fec1888a0900161f1c75289932002267c189896d218a274a800c01d00364002752c00b0652320e898896c97f728240058bfa97f328240058bf906221f245fdc5cd229a24325fcc7a91d4a26fc504911b135e008400d800b1906172426987c30f9211e44848bfb013e264c1b0835f069a23344d3899f036a0e4c0ec8bf9058d2fee005912b119a06d45fd914aa257282488d89af0f56002c1b0835d0696269c1c982c9113e25dc899860d0c2223244dd86430c0a43046104c838f523a944df8a09223626bc4d58453190622844518bc3189a44ac8a48997229e1f242e2858522a318444dd514f9412446c4d787ab00160d841a585850c1a184446489bb0c8618142e290c10b6545263d48ea5137e282488d89af1a5e26aa895c9ab0f523a944df8a09223626bc005809f132617343e4835f06c2269c46690a18726375a641c7a91d4a26fc504911b135e002c641809f132617343e4835f06c2269c6e2c8cd1b070e4c4f94c838f523a944df8a09223626bc229801b0016007c16482cb072606d44b6899719060d7411389bb05060aac308800f0b0a1c8c6e24a09801626cc504914f22a626bc895891722a2243404f90a1137e45244e587f722b61f0c3e285db1356114c87a8583072623fc4b688a506ba360c165515b813e002c37986f5121226ac46681b522b60b2a850c00b2256245c5049153135e4544486809f1366453c3d48021003e1b5437686ef1356242446680370906232c15d899f0182352c85080eca2b7120c01b809f1142226c45188e31a2a313466284ad199e16044d4853b0c7218340bb91578d4e1eec3515149801644ac48b8a0922a626bc8a8890d229e45248ab90f508a624942ed91550f85452600587232256245c5049153135e4544486914f2292455e4e1800b2256245c46582bb133e28241c9896d0ff60e34391914f131a261487489d3132e45041e3835d0ca6194420f829f00ed452600590f508a6249437c9148a2a3002c89589171412454c4d7914f003a006c2ef915106be0d344d3839322ae1f0c8ae800f22b605dc0898f1901ba05bc3f289d2a2bb1b9c89d89bea2b728242ef91570f8626cc8a8834d133e002c895891706be269c1c98361119a453c14883fd1182227c6ec82c7036a26fc37689ab121245662418d64a2af28248aac7ed13a545468a88a08a2a71eac2e88e98a29f44b41888a09229e264c8a8cbf113a5453e005914d862e452e8948964a2933a144664d7f836a0a446bf88c107e9451e3908e84a28b046c08b8163033544fe66789c298b3061462c8d209b0706d44664a099b0618344dd89b30f56014c00580570c6e3a642ea85d91356243489f89bf141218e44e9800b1282232c68e82b9001e245c39185492282269c0c29143872619ec70187d6a2830f1c6a1c7ef0fc928264d989bb1b06183402980570c661eac31b8e990baa002c2ec890d141226ac00d801f1212120c711874b199e274c465890712160ae415d8bcf1162245c4cf86e1062e03040e681d905ee265c1db82230f7e1f8a504c9ab227e1f043dd89bf1356002c484848314121bd400787230a92274c6e386390fc21d2c6a14a098dfe274c02a80532282196c32e80770eba3a743f183cf07ba0ec450482bca2831eac005805717ca34743f2875d0eb613bc03b816b0c1544fe3d480210016007c36a86d70dde1b9c3dd8721121223340078483006e152425688e31cbe24844a98ddb0ee618e43a587e113a5360e8948d82a2730f3489bc6390fc944d6391800ea2530aec4d1511d8f52008400f86d5226a)) (q (ReplayFast.packedGroup 6 0x3344642818506260afc327898d130a015402980110726337c1da82c71db235241db83b90776232c1c183851aaa18544648b99024e2dd48e489409aab06144c68985002236f43eb867b0a36409266cc99f0c5e269c189800b1aaa26ec8ae896f19b2274a8aec393013e18447ee4cd9933e18bc4d38cd907760ee400583931aaa26ec0c2831323a645542ea89b31356457448f91d70cf619d42a4863923b3250468e89caa3af26ec894c00b22522322802c63b20094576060898d130a004444f88ab120a42e416382f921760684406901116ea11fc7a74cd98c5e269c00583931aaa26ec0c2899f062633641fb896f118245544558bc113653d2e7a5807704f20e2a8aac5bf1d3135564cf91551366030431789a706260e4c8ae85d10bb626bc4d5809f21ea0b2444d88a31a2a33146aa515d8c5e269c0058393133e0c4c00e915d0c1a23f44b79099119123f604f88fd1a41457631789a70726267c8aa89b301820c4c010801d0b3626bc04f8da3059218e44518cc501d605dc4e987ed0d4945562e28e99135e18bc4d383930b8a037c4cf8313013e0b244508bc322aa45728eac7230fad457631789a70726267c18982bf00161f1c3e1836322ba1bbc37c800f137e394c4d54c4f813e313a8e9c0530042007402b8597215e15bc3194d6181da358417c51d185f22e2448d51758bbe45d28e7c7f90de61f328e6c6f52275472e0d88b988c5f18bc4e951c98a2e470a8e3c35b216147163da91c19b5e16928dfc021003615842e184d6a373008400f86eb0db146862b78598a33b2f4c2d14e998ada3a628bac35f2163007400d90b0a253002c30891750ade25ba317d19d001623248dc800b133e18bc8df8957234247043fa89bb0fe6003c3d988cb238a257c68a86390c9e007400d86570bfa26cc78c83851b4e10542079128a38b1ecc4b08c850c9e002c8ba8941191626fc39187d711920e3432e865b0706470e1198076a38318bc3f151bf8fde1f8a66accd51b4d46e631791b8880b101435251bd86be2fc28ddcccf121146e68ce87e89ff318f47fc51b5818e168a8d1c3830e320e3439087d6a33b0f1c4d1462f933e468c317919ca35b46d43db519d9336002c8ce8957235a26cc327801d0016007c8d082e712120d3c1a888cd121a1ed40ec80c1236b257c8d8cb8905f146b64cd83d10cc246b43f251af902e22cc1ce51ad8c9e007400f82e7081e0ba2317c00b23460f4431789750cc2271c464864f001615cc4658127236a182a317c99f234646c4005919d12ae167418c83d102a61d2c4c6898500a6004402b87b712c2259c4af8c3b179e2e2468a91ad135e46e48dd860d0c5e324c5d6865d1326062c4848dcb237a46bc0ba51bd824e268a8ddc00b119645cc32e81270c0946e61e8864f00a6002c02b85790cba18dc4658941236f049c30391b58e260e2a8d6c00b233a054c8d691b38ade23228d6c74b1d32270c005895706321edc4b38bcf1b9646cc4c985d7235946ce4b48cc512be34545c4800b12ae16744dd8319131a261400880df0182369c2f590bd05f2169431d849f03b243fc2658091104e00f407651b1a34646a61e887f5235146be05b90bd21fe16928d4c6530fc946761e8800b0fde1f9431c866102e2059c4d991a9121a369c483890b179e22c4060874b0036002c00f919d122e0c5c17c81cd22be265c1ae822312121be48d6c6dd2357120c4d551a9803a006c1af8110a33b193c00e801f2339469e060890ca347468c3b089c6a34b07641918c96a34701dc3af89c6a343193c1888319233f3ca44cd519d86a60b9a8cdc5c101a9466613982aea32f0edc8cac6390fd144b605b80d12259464e1988bd4a3230fec09983f4a31f13d427b857ea30304ec1fb81350262160209dc13b026e16028bdc5cb0b6545de0ef89c287df25a449189671c761ddc1f7867aa2db0dcc11a51298222264a7b2c28919fe1dd2327c00b2252003c3278957131a00448bd88cb05720aec48b899f063245b44b0895f12d2321468a8923230226ec8bb87d707360e641c989d3119225b41e3918f0fd218e432b89b31b4e3d942d1518f801646044dd89d30c9e255c894800f11960ae448b82bb133e0c648b68961190a45dc4a0917b0fae0e641cd895f1712259c71d898500221d2c3b0875f0eea1dcc03b8b9302a63d4a8c0c00b0c9e255c46582b9122e0aec4cf831922da25846688c85199245ec3d587a90042007c8c089af13a623244a086472316269c1c982c90fae15f430686b90c0a180c4df837b0dae1c1c3f4518d850614ec3bc518b878e1fd48c4c6470fc9461e2a4867aa30b079c1e4830ca307457c466518180161eac010801d0b3245fe30f88c8a2fb0264164517b801644a400787a9225f008400f912ea2cb07744e1512993a645943d5800b22522584642917b0fba232c1ed837b07b223244a0860b09d201da894c00b0c9e255c8b287f3134e44a44cf831f22d945ee8b287f11376002c8bb87f3134e1ea446582b91192250448b875507261fa43eb865d0cb61c8403b917984661c628bbc7ab22eb002c30686111cf625ba8b2c9d322ca1f8c3f0817322e6196c03b8e9d134545ce00588c8a2e30e4c48b5165a2ca274a8b7c57d059545b6005864f22d71ed44ab516982ae2e6a8b3c7e322cb1d544e351638cba01da8b0c2f522bf07644e1513b8036) (ReplayFast.packedGroup 6 0x11ec4dd87b512c233441c78fc512be2e2423f8969124630ec4c6898500222dd47ec8fb3173207448c782f910ce19ca416c01d003618ec758914d0b450e3e1c78f9083c7267c00589570c5e269c18987b512be2e246a0862f134e267c18980cb136611ec4dd800b12ae1ed44b08cd1009226bc7e2895f171211fc4b58823105a0bdc17a80c510fa45940f1448587b20e0a0f1c7b512be34544c6898500223f6431d85a121fe12146a881e290fb0e3c163823f07e920b6065847b0092178c24f862f134e267c18989b30016255c3da89af12be2e2423f8d1512ce2f3c4c6898500220edc41680c505e2219c2d0890921fe12245ba887d11b61f8c3a58dca91b726ec0058957134e1ed44b08cd1190a30ec40383930c221da416387d70afe06bc0d584fd0e61219e3da8967179e167c37089c2905b18bc4d3899f0626032c4d9847b13761ed44b08cd11f8a257c5c4847f12d6208c68a8c3b131a261400882f90b461694808863b10ce210408f88db07da20b42bf842b16f21232416c98d002219b47d9838f1a920b1a1f6c099107501264cf862f134e032c4d9847b1376002c4ab83130f6a257c5c4847f1a2a33644c9898d130a175c4d5882d0772457c0248003018a0be42d185a50c76120c8f4884080931ed44b5882312d2248c4b388e312c233444c68985009220a48f68b74809315ec4c68985109e0fb48028ebb00910fb60c183ed014a0b22024c84f0af60124052918787260b22024c04907220b241fe8139230e0a528afc2bf0c5e07bc1b2800b119620b41db847b19b2264c327805500a6007400d915f016e04448fac19b23e70584812515f8016267c4ab862f134e0c4c3da895f1712457c17c482d933e11ec4dd800b12ae18bc4d383130f6a25ac411895f171233644c982bf00a6007400d82f7016e47c441681ef06ca04448efc177033605940b091dea3e30e440c18cbc905b18bc4d3857b0726032c4d9899f0c5e269c189847b13761ed44af8b8905ee031423f896b1046259c471896119a233644c6898505920fd45c980a5109a214c265882d23db00e480a40cb9346002c06591ed024e23228f7c755100d47b606591ed07b6274a8f6c2bf0c5e4796327805500a640928efc62f134e267c189864f00160fdc1c691dea033170480c40cb93a6002c0658657119145ae119838aa19341cc01c4d6d8b823a624c7c8790375032e317847b00a6066c2ce89bb19b2264c4cf89a706260afc4c68055001600441da839323ca263c2e685cb0b82255c4d589af16ca18444b0895f12d63f5c61d8c8519a22e2441187d7058e3f1417b83f7048a05f42bf80cb089e2e6442a498f8c5e269c23d8cd91326267c189801d0036002c8648113016e263c5c58956931f18bc4d3839319b2264c4cf831300160d8446682f7128222ac68e88c11f2a003a179c31312ee25f444f88ab10460b1c6b682f288f7015402982bf0c5e0ed44e9800b08f625d43268cd9132645ac4c791e58c9e015400583b711960e0c8f287e8a2d7171c00e801b031a033c089498f801611ec4ba89d30c9a18bc4d38cd91326171c4cf8313131e23242b98c210b6202dc06782f7116225ac8b587e117ce25ca8b5c00b0fda45aa8f5c2750e3147a644081e2a3b708cc38f51cb84fe0f927a5c64f00a6002c1db87e50fc6232c32886530c8e3d2a8bbc00b0c8e23226e9c23307b20e2a23dc47b13a61fb400588cb1282232432387e10fca1d7c3b083db00ed11ee4cf862f134e0c4c00589570f6e257c5c4847f08f635061dc917705e911fe1898d4088f718bc4d3899f0626476c4d7800b12ae33644c98dd30bba1edc4b08cd11f8a257c68a896711c626ac4c6898508f620a45ba847f0b42169428d80c5094e12b422784450072472c8f3c393058d472e4c6898500223ff60d88ffc88f718bc4d3899f0626476c4d7800b12ae33644c98dd30bba1edc4b08cd11f8a257c68a896711c626ac4c68985002211ec413882b099611fc2d085a50a360314253844f088a20d4406838f03560b1a7e2c3911f8911ee3db896118760e4c23d501f8fe21f8223dc7b712c2259c66888e305920b1c04c898d130a004423d880d034e06ac01c901e88f72634008844508f615fc25384ab09ee472c01c4cbd8f6a32f41fb501f9732463c80f51e382ee044a6e9c2bf0c5e33644c9859d1ba60d9400591e312ad36be6d78ccea3c707bc8f151e584f201dc3af8236a3c718bc4d3899f0626476c4d787b512d6208c4af8d1512ce2f3c4b08cd1190a33644c982bf131a261402a8053003a006c0058011076a0e4c16482c701424784089817707ee0ff46a483b9077624246078b7509962e644498619052a1ca43eb51e18b3a193c00580dd02d205bc8efc385119547764af8d1512ce238c2418ccf094e18e429d86a0a3b733644c9800b0ba645fc85750bf8c721f826e9c01d0036355608b811b02c6037266cc99f1aaa26ec6e9860d001618bc4d3831319b2255c5ea896f239226cc0608393131a26140088d0f12c2257c6688b891a2a42e416382f7217a0be40d090af0b4a369c2e790bf135642ec40651c9804200742dd856d0b25374e005862f134e267c1898cd912ae47246e989ae97ab0e4c5ea51c99aaa26ec0058021003a23242b7861f0b3140961da83849aab002c66c8957133e18bc4d38d0f12d6208c4b4892312c2))) (q (q (ReplayFast.packedGroup 6 0x35444cf800b08f6255c3da896b104640941fa824107ee257c5c4896711c601244cd864f003a007c6b68e3308a213e425781f5132e0b9c1aa890d01ca0bda719c00b08f6255c8128d6d0c5e269c0ea8d510f6a25ac41183f707ea259c4718e33019625ba6b6c99f001611ec4ab81d50f6a257c5c48d5105e9032e4c68011202a2e6444a864f003a007c024899b05ce3f6423d80cb0c5e269c130829503de0dac2e98d6d02fa26ea80ac0cb0c5e269c0c1817f1376174c4c94d6d8c9e007400f804913360b9c7ec847b0c5e26344c2801110622e64265886b112a0a540f781f506d6037c6b68189202a26ca719c00b08f6255c0ea8e32a20f30ec5df50258092266c327801d003e441a810c1851b7a403633d851b0a99401e6648e529fb3270c06581d5001611ec4ab862f134e1ee44b08c3b1fb226ec4cf8049133635444af8b8905ee193c00e801f05ce0ba41c6896b10460fd4148899706aa243406089750b7626bc1fb80e10b8626ac05c817f051e0bd40ee800b08f6255c0ea898d130a00446d5858309f611145c84fd9801611ec4ab862f134e35444cf81d50092266c00e801b003e2d944af896b1712208c7ec838d07ea0fdc141829102ee06144cb899306aa044410e80b7039a0bea7ecc0491336193c00e801f05d13546024899b0c9e007400f91071aa13e46241854c9e97008400f91329aa3002c4a08d511396274c1db8021003e1d543f187f11e9626fc39990069e97002c4cf862f134e232c4e98049133611ec4ab8b6512c232141db864f003a007c17491d719b13546005847b12ae18bc4d3899f11962d944b08c8513a60edc416860d128223248eb91771a831fa4327875f0ec246dc03b48c580163542416c00b0fae47546a0447b81960754024899b0c5e269c327801d0016007c17382e906ae0d643df838d119a24347a5800f052211ec1db882d13a626ec0c287e507fa475c31c900d11893d2e4e980cb0c9e007400f804913360b9c3df8055001611ec1db88cb0fc63a743f2911d0eaa08dc0b6838a88f7002c024899b0c9e007400f82e706b22434174838d0196075431789a71e9625d42e285c9137626ac0c2847b07ed3d2e00589090092266c327801d003e0b9c1ac890d06ae233406581d50c5e269c4cf8f4b1376176c88289aa9e97002c484899f0092266c327801d003e0b9c1ab88cd03b207541ac890d01820bec45588c105d20e343179021134d236e1db83f6819701244cd864f00420074005801f01960edc46589d311b60ba41c691d71e961f5c66c8721137e401c4a04f4b91b601244cd800b0c5e269c065864f003a007c17491d713760e3417389d3076e07544bb897b12fa32fc49188230f66273c1ab8359119a24344ee8185052219d475dc9cb0c721fac3f24cd9871a193c00587d723aa1c844e5894111921d543f4865d0cb601dc6e982330bfe1c6a46dc0cb13a6002c46d87f1001e002c66c8d518e46350689789410d5a26fa66cc00b105a255c0ea87b312c232144b38bcf0092266c327801d003e0ba41c68e3b133e18bc4d389d307760ee41db898d130a00443eb91770c1a1fa4857874b135e439c3ba89090c36186414786dd173214645ba48db81963d2c4e9482d93a61fb47a540cb83aa032a0f1c651229d0756024899b0c9e0c4479440cb8092266c31789a70c9e0074005801f019622a445688ab1162332461d8bcf118225ac3d989cf05ce0ba41ab8359071a233448683f707ea0a14148828b02f206140bf89cb137607543fb8909105a26fc370887d03c625ba43ec98d130a004437086df0a422dd45cc84550d7213fc2bf482d8dce1f0a0f1c00b121245544d984830f861bcc49240cb933e002c17a81e3118232fc06589570092266c4cf864f003a002c00f82e7105a264c1aa9182905b18bc6c289a68197267c17a80490196266a23dc9bb118a248c00591d70cea19ec31c854923b2274a0f1c99f05ee02dc024899b0c5e269c327801d0036002c00f82e9071a0fdc0bb8113121a03040c289bb001625d461088c883ab01244cd899f0197193c00e800b003e0b9c1ab91828093274c06589b308f626ec66c8993057e18bc4d3801d0036002c465804903aa078c45688af1c76212c41683db01ba044c08885e106c21efc4d588cd10fa1f8431c913e90fb002c3a5911d001e219e1489048905b20b431782bf08f6002c465804903aa33644c9801d003621f40898867022121f6416800b119618bc15f816923c9219e327805500a61efc3f2816d204920b60f188af109618bc15f847b0016232c02481d5019626cc66c8993003a006c06e8113022217843df89ab0fca18e48dd41e38c5e0afc23d800b119601240ea801d19b2264c00d81e30222044c2f08361119a26ac3df899f134e032c4d98313105a0edc8b0482d80161f8c3f2874b0c7244920eac64f00aa014c0cd816523e5012600588cb133e11ec66c89930c5e269c18982bf0c9e0154029801d0036255c3da895f12d62e24411804903aa0edc0f191f50225078e31780cb13660afc02a8053076a47820eac99f08f633644c9862f134e0c4c029801d00360bdc05b91df0225074605b91e28093267c06589b308f626ec00589570c5e269c18987b512d2248c4af8d15171233644c982bf009226bc0f181ef06ca20b40e883b903aa0bd20e8c62f134e267c18980cb1366) (ReplayFast.packedGroup 6 0x6c00f821d04461bd48b248c58092193c1848307016e03440e688c492ff448448183111c4e273c024864f079a1fbc18480b70412034489b89b284130124188864f079a0c1c18487ef00163ca448b8053121a0cb44cb91b7041210940b180d712fe0662890c00b0622389c4e78f29122e012432789d3231a25b41e687ef06124484486832d132e47840b887e4a2430124188864f001646344b683cd060e1fbc89091e123c740543f151e180920c44327800b231a25b41e683070fde079c3f287e30a6e01da8c6c00b06223ca448b8327132e46346a887c4a3bf18442bf51d9860a044408b81652387177c0cd51bb9c6601228dcc4e90eae1c5a8dbc64f0622012418480b7236e26cc89b8d518fd635428dbc0490622193c18381e70612002c794891701a2034c48680770652197c6a1896ca3470c443278049061202dc0058f29122e0c9c196896d132603444d989d30fde44de89b85a29e53193c794519f809238cc7e5518d819626fc0058c3b19920c4432786f91356114c5f98f29122e0b0c2c14e278f620c44327801d003e467c8c689bb2346264c18880491c4e38cc02491210c9e002c4a088c92357232c4e9838322e2470a8b3c0490c9e0c22713ce27071a032c4df804900aa014c30883b30fae0f0439189d313961fcc8b351a38622193c00e800b003e0cdc19890b112d946368c6895ea297012400e801b076e0c148a583f8a31b34544e183110c9e007400f918d233f269c195899b85ce266a8c6c7af0af60c44327801d0016007c6ea890d066242c64cd82e11c4f0e7c4d14dd58092006c6ea90b10bba389a8c1c60322ef14dc38b51718ebe196c3f4516584e20ac28b1c7e90f021f928b0c0d119d9457e06885c71841453e1eb87e8a29b0f741ef8076a27f0c3c1a280d6a267065c354502583d201c406b500984f607a27e8c185013e03aa5f7c9350eed23164d9862f8906383a065c9d30092032c4e780550c5e272c3f590090dce1f141a58fd107ba0f7c1568077223a2fbc5f2462f938e032c4e787690042007c462862ea02b09f40f448c5a04a4054024864f00aa015c36187450f5a2314183830f069a1ef43f285ad8b5a3c82462c00b00ae07a403a827d04ea1fa4462871ea04b01540108057003e1b6436a86ad0e894056024834b1dae1bbc6a8c7ef1f95271e02483d71345032e06589c2933f321445f48c58bf613b2065c021003e032c390862f9aa21b5a065c00b019623344cf87b312d6208c4b38e3b118a269c4e3800f05220124176898d130a18bc3ba83fd07ea1d343a781571fb320dc45b83be8c5f23144d3800b0c9e007400f862e938f35444e34fd18092193c3f187e5223a1d740b88f4b83d20c3a462cd51118a272c4e3cf4b138d35b63f98fd8918b002c06588cd133e35b448b87b312ce2f3c024864f13a60f3480a88c50dba1b7c29d81cd060e0c3c1a28d510016243405b80cb119a075c23c899f0f66259c5e7907b12d2331471d87690f5e193c4c689850042006c008801f0dae1b543d687210e061dd426781f50b5203b44d980d701223f4280ac04913a60f3400580cb119a267c3d98961190a193c3a590150fd2250435691d71196468c46482330cb6458a7e8c15321fd231600580cb119a267c46290e69adb0124327801d003e0cec173499f8c9e0c44197919e8197002c48480cb12da1ec44b38bcf1ada1bc44d5899f204a26cc24180490686006c00f8fd1225f398410e50258c9e15b46a887ac933f012400580cb12da0d0c48487b11ada1bc44af8d150f5e193c4d7899f1c4e409406891259c660c22812c7af00162424065896d0f62259c6b686f1135e267c5e790250bd9389e4d5801d003626cc2f485e3090606546a0ce270b49267e0058909019625b4897800f0f62257c68a89671c7601241a1801d0036267c4c99001022e26cc05b8d41235616924cfc00b133e245c68789611876348489291d6a25f01241a186eb2275449600580cb12da267c48b89091a1e259c5e78d6d204b405402483430036007c7e88d3304394056024874b13a61fd47ecc3cd0fc53f46024864f04123024719c3cd13a535b6010801f0daa354635689c69a83008400d801f0de21b6411384d70e424632065c00b133e245c19580ca933f0124327801d003e0cf417340cb8016193c00e801f019618be1c682e922e1153e43f81e083ab099c0ea447b83420b1a0eac26107e9032e00581d5001e1ed44b08c850092002c41691d70c1a274c46588c9128245dc1eb8d4080933f644e58049137e032c4cb81d5a3721ccc4e340cb801624246a8899f08f6255c0ea8b8c8093002c024892503aa18bc4d38d51133e11ec4ab87b512d6208c81283f505063f644e58d6d039a460c00d801f0dee0882024c1d5001611ec4ab87b512c23324024854f1ad6032a2a7c00b08f6255c812804903aa18bc4d38d510f6a25ac41183f512c2332411f86ba8197075431789a71aa2002c23d89570f6a25ac411902507ea01246b6826107ee259c471896119923f644c680111c6604d45cc889501960a544d781f11fa10126005847b12ae07546a8899f0f6a257c5c482f5131a012427f801103aa18bc4d38d51001611ec4ab87b512d6208c81283f504820fdc09a8b9911e222544b388e31fb209840658295135e07d422984af095619c4072c5190a9d01260ea862f134e)) (q (ReplayFast.packedGroup 6 0x26bc06589bf08a63ec475242e185c2273c0f191310f890b864d581e304120124327801b0016007c3dc8967179e0b844cb822303ce44ec0e689091d56467c4e984830dbe0c244ba874b01a601dc32f87e885c3078c327801d003e42c410487b912ce323c4b08cc903c60b8406589bf036a002c4d580490c9e24248dd8307039a3aac25181fe85c3032c6dd89be83c7193c00e801f03c626ac462899a83c7269c005881f12ae459c0f18fcb119a08243dc89671c7625ac411895f1a2a274c4c989b3225a002c00782910042006c02b84d109a614ec3bc8f8d0e421d2c4a08d2905c2159c34c87e29a53012402a80750a5214943f4871b07ae08d24c9c00b001e0a44010801b00ae264c26884d30a76170c2e58f8d1376159c486874b20fe14a473a49938092193c005847909260b844848307039a3aaa0f1c1e313450b868a6804883c7459c3278021003a006c005801f03c60b8448b8d2912ea231449291bf137635044c98557092613426a0c00b103e255c6a089af134e0824024864f0f620c244b48cc51fa1264e02483d507a601da462d1670016207c4ab8d41135e269c10480cb137e006c00f84530f7225844b58cc9104646344cb8223044e24241418bf321f6027c162899322962312694c00b103e255c10487b512be345473089ab1212120c6944e619a82002c40f895704121ed44af8d1522ce3984896c4791a52270a730c59d0092008400e801b09a2134c2b085570bce398408880cd225a01dc31c89d30eba0f4c3f44d298412012432785a51d5602dc6945075819626fc29d85611356114c83a4fd18092002c05b80d11fa2243266cc18501d5078e4e9800b103e255c06589bf1a8226bc02483d703c61ec44dd89610c22321466c51c3893a13428dbc1e9060d078e3f881e2a2cf007c327801d22ce266a8d1c7cf1c69459e104800b103e255c3dc896711c6323c4b08cd11876332406589bf1a8226bc4d389850022459c4e591a3132e1bdc4d5890908a61ae45f98245035e43ec04c809f014246dc27c84ff089212bc4048827007146de4c6898500222e644188829101200e48d5c47d0955468e06589bf001606d48c689090d7a11547f3c44d019626fc0da898d130a0044165838f013e3f9a8c6c0cb1a5e26fa8b3c81f01961da437e82090016207c4ab87b912be34544b38bcf0092193c484918d22ce0c1c75dc049039a079c36f874b13a61fa431c8171225a01dc32f8f20903f207c4dd89d30fda268c0f1c0490c9e0f5c3f183070fca09f40f1481f80163ca448b8049019626fc6a089af134e007400d866913a6468c4c98ebb0bc239844d5811108a603341c986110afe23e44bb91d51396232c3f5911d103d468e0058f29122e35044d789a7041245728b2cf210fc93aee029801d003645126a0c9d3001635044bf890d1e52245c4d3912f105b26ec024800b0726475c8e985d513563aec41689cb119625043f58755103d3aee0c2897b12fa248c4118ed90cea19ec1db85491d7544be2e887ed0f8d3506005912f1a8245fc8e44d418016255c6a09165231b271c4e951658016255c10487b512ce2f3c024864f13a60c241838f21039a1fa43a586df121144be00589571a8224347948917134e26ec0c2912f041201243278393197a0edc184513987263b644d888c0a25f26ec0058d41121a3ca448b89a7041244bc1db8393196e3b6289bc3d7119544be024800b1e52350476d897501a64006005805500a60ed4464864f001646ac4a04edb8c9e0154029859d01ae05bc0b483b5070a268a6a0cd4113853986024864f00a603f40cd8165061135060058053003a006c6a0811b022e42bc0b1917f033535063d8895f1a2a082400e801b0ba6175c2e089ab1366120c75581cd1a82012402980fd03360594186420980160c44104896f226e255c79489171cc20cac4d34e61801608244b7913712ae0c4479489170662264c19789970036007c48487b1225e259c5e78e61043a07343708edb0bae17044d5848313653b6e005820912de44dc4ab89090f62259c5e783111e52245c19789970036007c1988993225e398410e81cd0dc211e44b48923227226ec0248021003a046c80090af02ee26cc30684830cf63b6c4924e61803a006c155841b1cc2046a897c00b041225bc89b895706223ca448b833113260cbc4cb801b003e1ec44b38969179e248c8b285d70b8239844d589b30556120c8975165801608244b7913712ae0c447948917065e265c1988993227226ec024801d0036046c85781770c1a19d431c840d13a53986065801b003e175c2e089ab0df626cc2418e61044544e62e991c6a26f0c44024800b1e52245c4bf890d065a0ca44cb896d239a242400791312156389e89891551366474c2ea89ab090626ec02491d713a644e46e3497f8092007400d8f770bb2046c857869723a508264bf8977120a32fc3d889cf0412389c188800b2346274c4cb91b70df2242446289aa9c4f01247198e26a2434484024420980160c444bf8977197e1ec44e78f29122e2414486832912da08244e9497f92fe274a890c5cd2001389e00583111e52245c0248053003a006c4d38327132e476489b497fa242240c00583111c4e273c794891712fe269c1938329132e264c4849165236e231437c8924a2cb0124029801d00360f7c89b83050222470c08b513780aa) (q (ReplayFast.packedGroup 6 0x333c49285a108f219a44b4892312ce323c4b08cc9103e269c010801b0af607cc48685e7030a3af426740e380aa26cc00588cd103e269c06589bf0042006c07189bb105a15ec170887d12ae1ec44b0896712be25a466488e31a2a248c0f9890d0bce061469489251396168477286789397002c06589bf119a01544d9882d10fa255c3d8896711c60b844b08cc903e6243469489250af6038c2f38021003618e44e984f308f2133c26986fd0f2a1e0c3f0487d905a038c4dd861110f9268e02b80210036168433c84790a76133c3e084d090fb01544d9800b0092015c1a6890d105a0d0448b809f0412038c4dd881f134e0614466807710b603ac05d80bf019626fc49b8903181e06d44c6898500223164739859f089a3e8c370482d81c6002c40f89a712de21f4005804900ae0d344868341122e20b44e9487d8016038c4dd80551366233440f89a700ae082406589bf0092255c3d8896912d6248c411887d067e245c0da89938726318243ec00b12ae23344d3805704120124176864f131a261400e801f121a0db40c291290cf60ba46de851b071a18f44ee83f7050a3f62071c00b01c62322170c057041201240058887191e259c3dc89cf06820d3448b890d013e01da0f9c0cb137e002c466881f134e015c1048049069a0cfc4ab89170f62456c0da89610d7a2fcc668899281c7032c4df800b119a207c4d380570412012462889af00a60d3419f8957122e1ec48ad81b512c2259c6648cd1191e268a029c0551366032c4df800b119a207c4d380570412012448680530682255c3d8896112ce257c6648c3b191e2f3c68a8c0f09e607cc36f887d017e272c17081a903fe07ec0718d410c3616024e5c74b0e9e274c4e58dbb8c8e407a43ec00b00ae0124029834112ae1ec44b3890d03e601544d98bcf0dbe1d2c4af8d1510fa168a6a8c0551366032c4df800b119a207c4d38209131a261400880eb01de02740498d4107f607ec13581a921fd350606589bf131a2614008828b050a07dc7f886bc90fb18e4024800b13a644dc3f441f389e601544d9800b119a1ec44b38bcf12be3454607896b104625a46628c8f12c230ec664881f134e08240eb81d305c2168c0f9817902be03bc0fa83fa83e7075c0e982e1019626fc4c6898500222dd487f80930b0621f4075845503e605fc82586ba85c326344c2801105c113ce02a89b3019626fc00588cd0f62259c5e7895f1a2a303c4b08cc912d208244c689850022169475580bf0176075c7d18b75089a10b443986b909e613624cdc0cb0042006c4cd487d819626fc2c1844d131a261400880ed01e202fc05d817f1f4607fc10081b3050a21f2029c00b121a01544d988cd103e015c10480cb137e245c1b6809f00ee237c69489250bb6014a694c48308a640d2029c209103e269c00588cd122e243404f807712a2237c02b836d00aa26cc06589bf1a52003c14880530a761c8c3bc405380a6008400d800b09ae133c3de849d1e7201cc8994d298042006c83a910298a3187c73d49a38d7a46344c9c4fd1fcd015602a89d280ef032c4df81b518a101568b989a30092002c466881f134e0824327805507ae195c4c987e50fd21d2c88e9015001e0c3c068890d1a8226ec6a88d29071a435413c807722e208da6a8c0cb137e230c71d87231b3d350640f89a7019626fc00587ed12ae1ec439189671c76367a694c00b119a06144ee83f705220edc4e58993223a1fa24cdc4cf09a6158437e4997806e46aa40fc0cb137e015c104804900160d1c19d834312ae245c466915b103e274a4c9c0490c9e01c40698f4a918b034c187481f80920f3406589bf00161c8c4e589410fe63b12170c0bf017643fa0f1c4832389015e0f180490c9e002c17089d3079a0c1c40f88c512ae264c8f181cd0412008400d800b00ae1fcc3fa890903d23aac03a84790ace13424c9c1e313a6207c46280cb13261fcc37e499383c601244e983cd103e193c8f18306918b012432783cd060e1fbc8f1481f8c9e01240f189d3079a0c24170881f139e1be46a88f0b1d7e459240fc00b0c9e078c02489d3079a242418383090f62259c4af8bcf1a2a3aea34cc99303d10b8610480cb137e002c4d5869912ae1ee44b08c3b05c226bc229857f22a20b84005869912ae08243dc895f1a2a078c40f8dd51385207e17089af019626fc4d5845300161a644ab82090f72258461d881f136615fc3068cc903c617a4689872313961ff48ee89c2903f26ac17089af00161a644ab80490c9e207c18480d1121a193c00e801f118a266a4c9c27d23d5231606589bf08a608243dc90fd12c1207e8dd81e285c30b8434c81e3009223147198e990092193c18485ab103e274a4bfc421083a1e5c3ff48c583c6012432788c5016e4492462c1e30d3226cc17089d30016255c4d588c50c723ad44e148c580920f3440fc0cb0fca1fcc37d469985c226ac0f180490c9e002c34c881f12de45544bf88c51326409489249938092193c183830b0796035a462c00b239a2424713800e903f26ec06589bf00163ca448b8453103e23348c68931189a477a40fc0cb137e26ec00591cd1212003c2a48e53019626fc229800b1e52245c4988c4d11ca129c2418975224234e44864699819626fc0058f29122e26ac02491750ff6243485589af08a6027c624800b1e52245c02487fb2156) (ReplayFast.packedGroup 6 0xd045178a1f0dfe289c6cf89351bbd44966648902a24710d44d75093947619348495121884a0f1c1d941cf850e073c100511d81ba0462886c6031ed944060558594a1fb135487984d69d87021c0428ec2a1d31ce423187170a6a1102869c3c1216604fc5be50b386760b92858c2ab0f3942be37a90ab86961f127f2c95f17120be406280c105ea056c4b38bcf191e1b7c2418cff21fe132c0d488271fc91cc66428c3b0c2215fc5d680a10e621f5a029c0530615409617382e30296409283ac2b905c6412e1d283a700bd409612d805ea003039c4a64ff187b21d843f44fe786ae0d640204fdb85221ecc61487749fa315b42df85909f9715dc4b24fc18a26053c02f4fb18572442a7a3c13d02553d162b085cf0d4135ae3968d6a9e7b1984794c3d10fc93c9e1e787e29dcb225c14946c1944e00344b240198032005c360494399a2321461d832b072615e45d68c6123463f14398c24509e613f402589430e613b6e056812a9d8f15bc8918c529a13028475d8d090b013afe50d800d12193af618982f49d77060c30986749d531eac183830b02de035a752c4d72202134a74cc14b015d39ee73d82f505ee07640608a6e9cf72ef458e4e75898627026bdc9371bb233244a986b908a628dc8978d7a9cc3021c04182210f820872719c28f1735007e0db801e9bab019c03280691eda110c2c88599149a06143da8969198a023c07580c1144e02ec2ce87af01be19a42f5849f12be34544b08cd10af627544c58dd50c7236f427d8e2708ae233c40480cb14460adc7918e4c9c4f10ac2d04dd58c0629346cec4eb1c993546033806500d235062b78f6c8017002c8594d2f80164432694c00b21a51a06005868098a3002c7e04c4980163d1a036c00b00d92fce0058f2697d7002c7a24a038016280a035c00b00d500be005802e9423002c508406f801601ba018c00b00612f8e0058f3c8067002c019474380161d0a5d4c00b1d8d20f6005883c9743002c7544b8f80162f8a4e9c00b17d5273e0058ba880bf002c02f49cb80162e824e3c089010a36722c3c7ab0c12161c30549c3829e050c1c349bf8f5616647b580ae93770c5487449b38632030466f8da705ee42f48e282f921961b6c83549af8a2211c24d5c5d7015d269e2eb8112930b002c3d589849347140c276499b849a45b24c6c253056126162df8f3c91070cdc895487f828204a2416c24b0469207e0a284228eff05240cc468986323182327c29120fe24322bcc3930fad13ce22a844d171d0a2e0cb86a682ff038c0bf820905150b862d2851f0b450a2e7d18b7503f609045cc420983ae3f6c36f41f3817e168c0ac80ea83e307dc076417f8d76038e0d981a91721032e0d782ca80ef0d0c1864057818203aa02ac5db0f85014e80483088023027c00840498dea1f32010c689099d002e00589c2803f0e64630401d82d2035a00dc77f0d4d00462298c491a5d002e005804900ae007419e8917103e269c1a589570692243400889af04122f52008c00b119200444dd800b0092015c00e834b12ae1ec44b58823067a245c1a4890d103e269c1c98ed9076e007c02989b31db6002c02b8049003a0d24486881f134e06141a589570f6225a44918967179e0824327802100360c3c0e6820b1d561b7c23c874b09a214ec33c86390fd2274a029c9a70016245c4dd896b10460e4c76c83b70ade012480085bd01a619642d9401f903e269c005804900ae007419e8917002226ec1a4890d0696255c3d8896b10460e4c76c83b70ade007c800807301a6196488c401f8092015c00e801106920d2c2f591d28023002c0248057003a0d2c4ab87b112be34544b38bcf12c2334419e8917069224340f7881f134e0824176898d130a004400f91c9215e26cc2e789ab09063aac36e8269072642e423d81e110fe220c40690bb181e333c0ae8062803f002c8bf401d8016038c416800b0092015c00e834d121a0d0448b80e300aa26cc06589bf119a207c4d382090af6027c2bc807700a6216c46f8903123a24dc4dd8d29030a249407589a30b3e18e436e89d30e96271c3f4401d81c601544d9800b12ae1ec44af8d1505c226ec00f890d003a168466784790515007e00589570f62259c64789611992038c0f9882c803b0b844dd800b12ae038c02a89b3103e269c02b864f003a007c06f836d05d20e34279817902fe07c423c8483051724944cd85cf135e014c2bc41f1819626fc00588cd00aa26cc3d88967179e257c68a8c0f12d6208c4b08cc9103e269c10480490c9e26344c280111d5616940e681d7016e02ec5ba830f1f460edc1fa828b03e22e6422586bc89e7193c00e801f00ae207c06f836d05d20e3400589570f6225ac411895f1a2a01544d989a7041201241fb83b709e63aac2d281cd10fb02dc18744f38016255c3d8896b10460824327801d003e015c40f80df06da0ba41c689a707ee057c1fe82e11376233402a89b312ce2f3c4af8d15181e25a46628c8f12c2332423c84830b3e2494077899b03ea173c36f8d51135d0b86071800b119a01544d989570f62259c5e7895f1a2a303c4b5882312d2331464789611992207c4d380570412193c00e801f05c218f4464856f135e07cc486836d030a13cc174859f071a03ac07789dd013a3502170c0e300160b84416d1b312dd0b8600589570f62257c68a80551366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287c73081cd1fde1f143e386f91aae28cc2f28a3b1ad6111c24186e1126e33446a88d630f5a26fc5174d6393aa01e44c58329072642e466f8b9099e7295c52487230d72110c65581a5138e290c35a80890106473451781851af6287c1488987035233cc1a08a2703b2432c5198d6309ae133c6ef84790e961b843f1893f076e208c83f4d638886292404480831aae1f0451d84d1018211e47074cf38ed2037c35a89c714861f143e386ff0baa28dc6b18455089a18441c68d5d0b0233cc8ea4d7b94ae271c521808701060d5c10e87c50f8e073437c8d57146628ec2a484830dc224f46bd892323ff1d2c85f8678a39b06947808a2a9fdf0d2c7f74e618d6a021c041804d00a2088473086f91466114c51b80af23fd3fbe03381ec9fd729244e38a430f62259c5e786df1c76344c3b987750a860984065c9c714861ec44b08cd1013e032c4b48cc51876275403c898b1bde1aec0db8feb1fde20a40bd91cca21b11e4033806500d228ec24e85a1087210dc886520b8aea3932865c9c7148606142a4807913160ccc01b829123f608044468c8f1112331447288c312a603c47dd84ad13ba41fc3bc8777026e1144123826b219548266a486ba96ef275403c898b017a02e45bb520783421aea902d0010ea530261e68c08a407021c042834307821072704c087010a020c08c811b016e363c70482f6a3cb0cec8f25201834a36328ffc59b0b2a15c423851fd865a3f4a8fdc0370666061414885490cf2247c49088891cbe38ec1018fbb0d6e35da8fcd10321e613527c8c9d500f2039c4798f910b4147de22a8e34a3eb13fc27c867aa3db06d48cf515586524572866c2b72199423615d8e56a04f0cd43d94dbf8e4e20c267ac1ed0439271e52b80851b7e02244e38a3719ea28cc2e791550d4533d667a8a2a9c9704d41fb4d8f811e0b240558a22901f203c14a4cf599ea295c3f68a53204e1ec44b38bcf1b1e29347258cf50fe2295a831c9451061392e4e38a370e9635448468cf514ae1fb452987b11c9625846689062a04f271c51b8a3b0b76409a8ebc15f16f1418e1f48dbf138e28dc385806700ca01a43d582bb0572289c80e8b5b1c9a0e4c5099063059142368eb8cf4942711945094cf5938e28dc84685bb147602240428dbf0d4e174452985cf146618e467a4dbf938e36fc51b51e587823b0a4e3c9c714ad459630c844f0afd424e0428083009a02d408d49c7938e2922719c31f05f538a61448e3297ab1cac1478774938f2f544e390930fda294c3f88a51010a38a4306808922ca1a8c2ee8a330f62257c68a8967179e19a42418ccf0b4a057436e89d500f23fcc3a788189ccf07a41864ca187ae3282714ce671c522922849ca3b0b8e409a733cbd50fda38d45294e2997aa1fb452989c7088638a48138e670f61409e04480851476356432686a29ccf257c68a896118760214041867d0b02169404780b7022538a65ea87ed14a6271c4ea8085010601e44c585c70bba1ec451d8a3312c2259c4af8483088a30ec5e78d150b4216942c080b702ba022c0478111181e1b847d18b79143e0d245134bd5938e037c4ea8085010601e44c5908d2126177c2ee8a53146638a45ea8a511c6a1ec42218453088a25844b3895f148a30ec71d88e3179e2e2468a8581011e29242418ccf0b4a18e405b815d011647cc0888a271cce1d2c3718dcb03b22de44048541104e409a733c31114a218e48f98a2714921c2c4ea807913161f9c1db8dad0e42146c7184dad8da21b5c108870297ab292471489c7211a17745198bd51b5938a604480850c1a45943534dad810e02243d0872118ea399c5224bd5938e42342ee8a332126120c2ef8a5301120214041874b1c3e1b7431c8937127a2f3c3538c3b1096259c30685a50f6e160405b8311011e04424e3ca5717aa286c6d689c714a6361471487b4938f295c5ea806700ca01a447b89c69b5b2f54044808523da18e435388f717aa295c8f6863923e6289c8f28a1b12be34545c4866914a60c946d651ed92be345452b8bd523ca286c6d38a2723da47ce8f487e4a3db455452b4d258906349446e51eb8aee1eb28f4c3d714553fce2918ff29b5b275403c91ea97ab479450d866913aa01e4033806500d23db452b8a2b0c8e1fd43f68a2f14a60cdc6c28bd512ce257c5118bcf1712345415c8dad23d2289c8f5c0c11b4e42f45e082e102be206640c863ea3d3167403287e90e96292436f81cd01ae0c3a6d6c3b707ae36b2674c037066633a28f2cd591476019c03280691eda293432191e38ae636743014e5d8e1618143d682b91cb947861c99192a3bb0ae451551d981620ba28ebca2f0fea295a28dc51b0a461dca8e9c4eb0c05473601e80f0a3930a441fe51c788661eb28dfc09f143546ee21d849687f31db41fc51b3887612728d5c30f04160c228cfc7b1231b2f5c35e517f8ce20ff28bac7b114a52db65b68580a2e70e6c630516d8f520d0c1844daf9b5e1ec28aac06700ca01a48aa51678262421e843854ca2cb019c03280690c22290c8aac6471ed945463918d10a21b18e4886514d8c123db28a5c7bf0449271e4e38f6ca2771c8c89551378f7e1eec11351338c223482898c43508e944b60f68220a1bb1524229877321ba1ae2895c61118e9385604480871c2944a621a84709a57021c0428d2a9bbf29243b4835306ae) (ReplayFast.packedGroup 6 0x295c034806700ca407469d80cb1436377c1ad8a1f1baa31526efc087010a013c0269121084d37566648d631bdd35ee61d857e994f0d542eb80ab127526ce6c785988197329c1c689b314ae271c52180cb1786259c3d88a5311ee24c4491806700ca01a43e98f6d145634ac5178185072619d451186391aeb36c472e4ca79366358c0658bc312f21c2c033806500d21f5c1ce8a2b0f5a0ae415d901d144e0c5c6534d6394ae1c8c70a8a50994f01a40338065203a329c52b89c7148629240658bc312ce1ec452988f7136624cc41188a51252275403c898b1a5628bc0c2839322ba3b641fe90b9058e0b2451b83b704c60eec0d7808f1d1a1f8c51d874b21fe2e02653c06900ce019480e8a571492032c5e189670f62294c4d989d5010e021403c804f009a0ed41d98ca7078e293451384250fc61d541ae8a51143e354639189ba9367032c5e1897912ce24cc4528a57138e290c033806500d21ec452988f70fd61fbc5288a2f0e46350480e8329072615e4742915d073a0b1c1648a1f146e069404789b30b293506385806700ca01a48ee89bf8f5a21be6d88f6c873b271c521806700ca01a43088d41146d032e52b870b00ce013c0658a5110de26fc3f58a531b1a1c8452687550e3208d41ce8a5710de032c52889bf0fe61fac529870b1ac6288c6a88e369ac728bc19b8992937f295c70a86ba90df032c5288a5713aa01e40338065131601a44df8a2f0fe6385443786b91ac640740da81b7035e287c37a86f714a628cc3d883311ad6111c4b08cd119be20c451588091a560e3485c4d6394ae26fc51780cb14a21fcc6abca2b073e34aa693c4cb191b122487749bf94ae032c528839d149a35444e38a43030a1c2c03c806700ca262c03489bf0f5a477480e81b5036e06bc19483931a4e185430b8b99112a3234460889f1ac610a47264d278726271c52187550af225ec4be892310460fdc1db87e90c7219d24dfc0cb14a2295c5268755073a1c2c033804f00d2014439087190e2e26fc5118d9d09da3c8c15c8234937f032c5288a571c2a1fac52989c714861ec44b5882312c2334419b872d0e5e061403c898b036a0e4c66f89be991b0fdc1fe8263052926fe1fb83fd1732098c44a829493731d543f988b3878e1f8a1ceca370196294452b839d0fd6385443786f31a4d21be52b86b50112021c3d1875513710e7651b89c7148618440658a5114ae01e44c58a530f6225844b48c3b12460e74397872d1c2a1fcc5178635173223c45df90208c6b0cdc317c09d1b550e764e38a430f6225a44918961190a30ec30880cb00f2262c89586bb0d721f5c22a82430b02348404e8b99102e23c445990210739032e39186b9088632ac0d289c714861da43858089010621bc065880711ee18bc3d68635143e26cc2c88a37225628cc37c84d69367021c04191368c6b06d48ee8a228c5f271c39186b910de1da406588070c6a01a43178439093918be4e38a490e4632ac35c886f0ed2032c4038635147623dc5178443034a037c044808300ce019403489b3203a37bc50f8e61039a26fc6ba84d1144e28cc060862e937f1be451984531aa228da4d9c7ab01be26fc50f8357136526fe06f808901060ccc4df87bd068213445139105146526fe3d589b39aa22e8231ac8f70886271c52180890106355c7e88a37225628cc26784911c99032e43787230d7232ac52b806700ca01a43f78a530f62258464280cb0fae29341c682431eda28ac1e386351366195c8f149b3810a021c52b83c7083a292452987b112be34545c489671c76258466884430ed21ad40448083147644344d98a1f0dfa06d42688a23146647942418d4b144d26ce4e38a4300f2019c032898b00d20d3c901901d1366289a065c86f14ae1fbc52987230d72110c4e38a4301be019c03280690c1a184430a8a371eda15bc2c88599011e26fc2f5849f0196288c6ef80d7064a33c451349bf809a195c72e80ae90df1c8c35c8443138e290c52b806700ca01a44df8a530f6225846428d7b1baa28bc646886f0c1a184451b8f6d0ade16640478ddf0cae39726efc9c714861ec44b48cc512be345406f80651476035c6788a27018203ac3368da690df1c8c4378a569bab26fc52989c714861ec44b5882312d2248c4af8b8912ce38ec4b08c850e461ae46558a5713aa01e44c58185066e35246ef8a331baa36f48ea867b0c72146c1cb91f3144e3d947a985471062057486c4dd5866e110c4e38a4300ce0194034860d0c2228dc7b690610ade375451d4ddf938e290c3d8896912461c8c52b854923fe439a6bdc9c714861ec44b08cd1190a1c8c35c8cab00ce0194034901d0662007c0d78d7b0af2185406584471ac535ee034806700ca407452487b112c23214668833119be1c8c6f7801f12ce38ec35c8a57145e35ec06584fb10df1f5c515838d1a55032e52487b112c233441988cdf003e259c5e787230d7201e44c5804b11aa032c7f586dd0856115a065c723149237bc4e38a430f622584668833119be262c03c801f173220a401e804b11aa20c44378cab035e25a46628967179e1ae44ea874f0e9a132c065817b08ae03bc21580bd03c21b826bdc723138e290c03c898b1ad615246bb8b9921ce2254679c74f052526fe52487230d72110c65581a5138e037c385806700ca013403488f719e640746f781b7035e)) (q (ReplayFast.packedGroup 6 0x27c18186810daa110c7d7870b0b0e370c0658a45143e0bcc50d881d146e01a40338065203a0c0c34086d5138e290c196915d013e18444ea898b20b234f41cc81a714560aec7268a270852348447a88fb11fe2e24647886308be28cc01b8a4901da076405c8d8105ea080440a8263112e0a5a340c0cb148a1b9c3768a51146636045244303938e290c30888f91a410bce034806700ca407440e8a37138e290c3088303145e15e44bb88f9113e0bca181c04d016a021c0428083009e0d7c088868106060aec29ec3b308390bce40e804d016a161c6e1806900ce019480e8a1f146e271c521861100a218dc0658a450e16021404189b3144e0c54340835f145e0e4c2bc838f1f8a0b1c16481a701320bcc08987c117b21b52179c97b1246289c4e38a4313aa01e4032898b016e03fc06e82f307720eec7268429101a20245ba88310a7a19cc3d5806700ca01a431c85b11eda10dc3014681809a02d4042808300ca1a022c3c81d146e271c028804d0c6e161c7264d3d9bc20c5c4d98a2690c334f43f7835d1bbd1a0684986810221161e034806700ca34f480e87ab138e290c30880cb148a1c2c52b8a4d1eda28ac27582bb0b0e180c513837f0c72195c38f8a3b0fb22eec76b8361143520760658a4500ce0194026806910c2207452988f71a7a36e47b6856f1c9a02bc23285989b73032c5228d9d8dde355a69ec0cb148a1bbc04380831a7933d60558a3f86aa0b9a40ece4d10c2032c522870b010e020c033804d08ca15c440e859d1ab216442cc85c1015e07043d68e5505a633d240ec5710196291423287af10c2271c385881d0b22166451f81c101561b5437885ea947f032c52284650ae220742cc859100ce01940268069015e175c24d8a4d13de3db240ec0cb148a1194430870b147e1bc436a8e470bae286c71e881d12ee32fc687481d8c1a15e43eb8a57145e28ac1c6881d1a5528fe51f80cb148a01a424d89ef149934f60e08d3c9ae30d3c1714d578bb230661b087c890c321845298a49143e306451383230f66259c5e780cb148a019c03280691aca29347b6847913de393260cc0cb148a019c0328069149a3db4515856f0576322a430ca1f1ae229242df8a3b138e290c0658a45183228cc6ab8a1b006e120c6c78a510a9221846c04d8f819629143738089010e295c3f58e689ae3032c5228a1f149235c44e38a430196291460c8a331aae286c01b88f70a92360472f8fbb095a110c33e8fd1147536064e38a430a92247c4a98e411aee1dcc5178287051a1d2c4e38a4313aa01e44c5874d14ae411c3f790be96ef07644e38a430a9200dc44488ab1cbe08040ff82f91f7612b414381a7085612045bb4d57819629142ec8d571ae329443738ead14ad35be3fc8f869aaf01a403380651b7240742ec80cb148a306451988f7138e290c2a48d57145e295c6b1c7ef1ed5355e1c983271c82254c4a8889f190a15e41ce8d8f0b29032e06589bf8e16019c0328069137d31562bc81b51b0126ee2f086fe8197477406546818b9a0372065c68114ae032c3f587ef14a228bc39189ba81971a040658a1b14ae358c4dd8a2f06be377a4ddc06900ce019480e89b3144e1ad4027831307263bfc4dd8e85143d26ee34080cb1436021c041806706c233d24d9c2bb14551a0662a80cb1436271c4ea807900ce019403489b30ed21c8c4038d57203a1a041ad8345143e289c4dd8a488d0301a403380651aae407462a89c713661da4403872314a6032c50d8a570d6a290c0448087010a020c51583c7083a0e348ba896112be33246428cd1171234543eb86bb0c1a18441ce81a5036a1ae451b8a1f0886089c34086fb221a175c26746818196286c34085c1144e37447044d5798aa271c4d98769100e032c50d8a5706a228ac1e38ec29a77114c0d285851a5b023c17549b398aa29444d9870b00ce01940348a4d1eda367479249b39366295c04480870e4238443cf49b394a6295c62a87f3145e1ec44b080cb1436019c51589b3144e0aec1eb8d2d143e0cd48ad8a23067e46da696c0cb14361ad40438083009e34b41a48eff044d26ce5298a5718aa1fcc51787b112c233446428cc90196286c4e38a43063e34ec3eb860d0c220e7435c8a37088626ca69dca5718aa1fcc5178a53063e1ec44b08393144634b46b78a1e9a5b33240658a1b010e020c1aa8e25044d31565298a5718aa355c5178d3b143e0cd43dc8d3b143e0cd40658a1b1a5a0cfc5138d6f94920764755847903b2259c5e786df0a42257c5c48a5713aa01e40338065131601a47f282f91eda28ec05b8d5f8ae63092696ca2b0572295c4af8b8912ce2f3c69d8a1f066a275403c806700ca262c0348f6d1abe289c52481d90dbe3aac17a874b0a420edc3f38fe51a59357e52b83d7060e1f8c0e68d6e9a77358c0658a1b06aa357c18f8a270f62259c5e78a2b240234ea6afc7b912c2259c4af8cc9179e2e2451580cb14360d544e38a431ac6021c04280830d76069410e81cd1a76289c17c80b70222023c05590c3146d34ee0418087043a073452b83d7149235c43f14c55938e290c6b180cb1436295c03c806700ca262c034901d1a76315451783930f6225844af8cc9190a334468a86bb0af206dc30686110c2a185c1ce804b102e1ae41648a3711aa214c221808f014a164c002808b0b82115c6af8a3a98ab) (ReplayFast.packedGroup 6 0xc441988a1b2126172c886880b0afd01e603c89c714860a5c390898b146e18440658a450e161b4422182ef00d2019c0328d411ef240724c5c1f51466032c522870b21011a060d2898a80f301e452b453d8c76168203cc0cb148a07d451986e914a201a403380651a8240741978a490f66257c5c48a2f0a7a1a0403c8a268d03032c52281f51466019c03281ef0e1601341e6834514360a5c3908a4d14560aec340840f19d607a418780d71c9a04ac905849108be27aa340c0cb148a07d4519806900ce01946a0901d03de34ac1c69193146e11ac34049d588d6166229ec1ef145e3504043808500ce013c02681e914ae275429e8a2693ab032c52281f514661ba4528806900ce01946a0901d065e29243d9895f171201e64ea807903b20be417a815b1e124692612c59d1ab207d451980cb20ca2912511c1850182335c07548f7872607fe18982c683eb07d45298d8f11ed07d60fa8a3b144628bc3d88a5712be2e24028849f03fe34f447b881501962914044808700ce01940348d5d0f3e1bac50f8a491a060cd46ba8a2703b20be405b8c251ed935d60fa8a3b0e16014424f81ff1a7a39445154d5d94ae384447b41f594ae1ec44b38bcf1492120c37089c71486288c51787b112ce2f3c4af8d1512d6208c0658a4511ee021c40a80891b221e7c3758a1f14920cd447181ff0886120c2538cb9095614fc14b84f90ed209a40ec81f5144e47a48ca8eb51f2205f40ad83fa9a7b10cc2b6846e91ef20540ff849f0e16019c032804f00d201445268d5d14a623dc69e846f086610c43d6871d046a0dfc8a64d5d94a2271c5218815149a15240ff8443093e014469e8a3708de1ec45b889670e9638ec8d187729a7b07fc0658d3d148935360be8d4c9447295c51181ff0e16393421984310f5a1fbc6ae88150e161c745264d5d80ce013c11a899b1a55288e0ff80cb148a288c69ec4651c9930362b687ac9447271c5218a5303fe110c51b89938c2238d2437c32b132507fe38580cb148a07fc40a86d0903b00dc19982028b0f30cc2f241ff819629140ff8a3b0b0e294c47b86e70dde294450f8a490906207440a8c0d0b42032c522806700ca013c03489071a2a2f3c5118a4d046a0ae44378c8a981b019c03280690c7235d47b64bd992a6390240ec58714a6032c522870b103a032c52286ef1b85288e4e38a430906152446e84ad129e1c2c52687190e9640a43bb4587819629143858587103914f61e68b770a79161e2c380cb148a1ebc24f87030382084410381a514ae288c5138a2b16ef0aec1eb8306944701a40338065203a021c0428689071a0e4c5158a2f078e10722c3c1ff1476292424180cb148a1bac2c38a27143e0c8c3db89d992ce24be5e78d648b0f20540658a450dd61c2c497858693170e34630492f80ce01940348f6d0e1636c472a41ff819629140ff8a510dce1bac5298a1f125e0c4419783390646288c50d8a27056e0344029492f83fe29440658a450dce294c52486eb143e019c4978a2303d2262c4df8a2703b2276405b91ac93b3032c522870b102a1b5c905808501061eb416c82d1022126fe15b80d1067e0c2a4c5c0cb148a1c2c40a86d7241606945298a1b006e305c0ec8a270e163952497c1ff14a220540658a450dd60afc340c0cb148a1c2c2c3c04f073b071436b41ff819629141ce8a530dde161c460891f12a607fc40a80cb148a1c2c02789ce83ff16746ac8fd11492287c03381ff144e1a0415b834103d2014c1838dcf076e0b941c6892f1f2a28ba0ffc9c7148616746ac8fd1146e032c52285490e16275403c898b03b226fc50d8321006e0a5c394872b0c221c846ed867b0dae05640c081a5173207fc44688e5095a12045ba874f1ef526fe0658a450e16021404183590b9a046c4df8a2f1c821c8436b82d91cb1161e1ce8a53019629143778a1f0b0e1a0418d8321145e286c4dfd0c514ad1a0650f859d144e3f4c19989d88b0f0e7452980cb148a1bbc2ce8d591fa2161c72f88ab111221744e38a43146e292450f85490d02289c7e982b70682380401b8fbb089e11144d981a5040607fc029828d03a602dc6ae80ec93670adc5d046818196291452486ef143e1c2c0ec8681143600dc0ff81a5103b1b5c40ac721052d1a060658a450dde287c52481d9010a020c1ac85cd083204622c3c8ab10ba28dc5248a1f0b3a0214041806700ca0134034901d0b0e1a040ec8b7705f2286c05b85cd016a044a340ca1f00d2019c032901d0b0e271c5218a271fa6027c4d48037030a03b451780b7068e33b45154587862a47f21cec9b1138e290c2a48587145e247c2ce8d59149a1a046ed86790c220e740c28a371f3a286a340c59d1ab2019c03280690c72478c7b64587852e1c84526849f0ed2032c522870b010e0214033804f0dae295c2c38719046a0f1c9058c8b06e60ae420e821113ad161e38580cb148a1b5c0d287af010e02140338065009e013403487031b5a070480e8ddf24161f6c20e838d07661a247288a2686071b9c6064297937e207451b89c714861844028804d0c6e1c2c033806500d21eac14b8a5323ba407451582bb1c9a289c18c87b512c2257c61d8d151eda295c2bf8a4d09d6180c22184410cae4432179c09f062e0b2214bd1dd0b0e287c4e38a43103a28dc30880cb148a1c2c033806500d240746e182f31436))) (q (q (ReplayFast.packedGroup 6 0x13441e4b8f809a2e3a4e9c04d13a501060268040808701340214be7809a2f9a02fc04d00bd272e02689caa3d306dc35d8247058d479602686270c4a017a8f1c571005d477605581470292442c3d58594a39b095c77f51bf8ada0aec635864d0b76034c3f485b10a6a002c87482790716050409551ad865242e28cac25905d13a2e0268e8aa30b013432d865d1d1545d61c78b98a2bb1f8c513830ea29b01340e090e30daa14448125037a06e2ada2b2c6a50d52142c2b2504b809a412a89ec14f076144de12d825905d5448e2c08675201604c407081870146213c43550878ce6419c843477d8b6216e42e580d480371df400d5121809a0034466510d83820b9a882c53121ff15cc3058d5f0c0643ee0a18fa2a1df03542d9856d016143a61ec838304f21fa241fc173107d3a1e74386bca1ab120429f84aca09b41342d250cb809a18a4315805ea18b189430450c3966242fe2bb8948a1271c7438b827904694196026800d11954166810871aa08f0c7c71850318eaa1c6c814c7e3204309dc11a4fef829a0b927f5c04d08d63ffc36886d51de6144c12c805e80930d743fc80489fa714b421b84ec9f5f0134271805f0c46048c3024fa382d204a27cec1a504b93e4622984a69f1b04941c44f7d892616c2515c6f714553dee3a7870a9ef3303c7184f4383b207740dc4ec3872a0a3c1fa4e4b92d6208c4b08c85072e392c3eb4e6990623d942654e61832a1aa272ec75b0fc1396637b87a49c9b0f441e7901c842b47e402682150081391e1b0893a9c7b197480e4e158f3a09241564e118b9240b2704c5c50b6138062298e7c9bc30d1c1af835d1526296c53b81d91b4e392436f4ddf809a1bcc2b085db239e1a841af835d0082440c26a842f137937562298e829ba314142774dcf95ae2b4453d8ad314522ab44f48d509b872b440da8a7a9b730c4c1938a789b63182c30181430251368e02c86369b232b5c3918ad0948701343f28a430fc1363e36e8aa4801701340054d81953e15e4571498b954a262c59a4d7fa0362c926bac1a5039a0a0c10f4d5d8c7a1b226acc5250c16180c0a18d418a1618da292c5250a02159a69ec3af0c16180c0a1850f0c6d34ae06785b299c3079c1834cd9813e0ca466c4cd782960ed2628c34b03d1313e1ee8a56984b197c5d8c75f0fc1295e3b087e294a7120c2298549209a333a528c27f0ec529365d88bc09493134c26a850908e929161388224948705bc5f34a3b8fda1f8251bc1a5195528ce58d8ae116422a0c1c98723064e3a12517c03f044d28ae01f8224944f09f450fc04d18a1286e02686611eae1b04509c031005e0c3a4e3d0e11515262e537915515d11cc6162873090c30cb462744db8d62136a318c04d027e017a316c62d00b618c2398c0150e6120561938d7e81c7005c07144f3802e13ca405c31b22091c2e01590fe8d9300a47d144db89b643a2340c32f22b519f618b8da28b0b01f48184419886a284a1c7c327071d0e7629b8f42852f0d0c8c241f585764352065c6af1ef9022613a8234810b1b24891408388861332034c4d30a4e135a033c04d001a2422032c04d001a25b2028c04d19c1013e3088c56809b01341f48d4103ea28cc0658a450e16014437686f10dd2294c50f8f5f14a2292414887b312ce323c40a804f144e07640fd81a50dae110c23584c3052d013e4e38a43009a032c52281f5146601443768a530dd229443788a1f052201a403380651a8240741f48f5f0f6625ac411804f14360e4c4ee404f819629140fa8a3300a21bc46a088150e16013c0418a3708d60e72041c0cb148a07d451980510de2350440a870b009e020c261839c8107106451d857b138e290c0658a4503ea28cc02886ed14a6295c0268d410dd229441f486f11ebe29243d9895f1a2a259c71d89611876287c0428083212602240478113016e0c042d185a5232a19f43a584431f1a19ac2bf4089819629140fa8a330dda294c0268d4107d21bc47af87b312be34544b08c3b0112020c2c185810886183488684ce883301340658a4503ea28cc02886ed14a61bc46a083e91ebe1ecc40a89610e160214041804f184a03442e58a370226023c87d844307390a5e026806900ce01946a0901d144e0c4c5298a370f6a25841f4836521f6424c8df408781d6218c47f4051809a01a403380651a8240740658a45138e290c385829707261c844c586d30da228dc0d284430c220144513913d03fd014614b8721131628dc38580cb148a1b4c0d28051143601a403380651a824074026808710de294a043c1f51466032c5228079869a4172028c04d00d2019c0328d41203a271c8aa8a42809b01440268a531a82032c52281f514661bb4385804f052e1c840e286d280a3295c0268a5310c228ba026c1f51466032c5228079143e1bc40268a37102a262a026c079143e28bc4e38a43019629140fa8a330de201a403380651a824074043808501060a5c30887210f6225844af8c3b19a22e240268051144e161450d835b044e08940d281cd0596023c20c892a8b0b01a403380651a8240740658a45013e37842c281a508861b62028c06900ce01946a0901d1456032c52281f514661bc404380830686480c3408226809b271c521861100d2019c0328d41203a1ec44b0895f1a2a30ec028804d0af618dc0658a4503ea28cc37880890106) (ReplayFast.packedGroup 6 0x3c46687231aa21ae480e89332202208c327532b91d60edc9958594a67b4abc5aa4e1da67615bc97991d30c0623ac83c894925e628348e9806d00de4b846298371006600bc26185b706f648841188059005a15bc30183b708860f5c1e386c112da387438787e1267a24cc5e1882312ce2d944ab8d1d0df21fb43de8f0f119a25740cd911d0c9d4cf685486bd0e4606943cb800ea677283497983af26624cd499cc7df24a14cde3798764a66b1c5c38d87a706fa1822998c6030c0e1e9c1be871c941b4bcc50686c525b24cc41ce817320c94cce2b99306a6634bcc997d1d31195283656d905925e62834970856f265b2dfc832532b801a25748cf87b112c225ac66488230d721c8c00787a10dee0a0c46681b5203a4404056890d00be41fc8518064a5a715bc301860520f24b449675059a5e609fc5b8806c941b0ebc9699329141a4bbc301839d0a6e44c402e9058941b0ebc506800d0c1211d43d3805d21254ca613f8f5920b14c9e2328940a5e72b549798b52a62b191c8c2800d132725744c9896ea5e70f6498a931125e54c965ab930d0f6530565ab8b0315222aac5a68b2314ea120c6878037182940d657f8a8d16922c7c81a8a70a64716e42d885cd218110162038404a643140c218846ea63f4c145ce531d8016340c2dc5035890640d2000c00113214c6e2bb8940a63315dc98bc96f12ba264c4ab531580e63a04969430182260c0408d531380ea0f82988ce81086201ba987c2b705cd370e6e18a94a61b2b0c18c8aaaa6173a0c5a653098ff2306a983c655001a2f8a982c49500654c0e7408602a6030e4c40a52ff86aa0b9297ec4c10a12158a97dc1c904b94be657f92c3a5862d2297bcbe317e54bd60178052a5e74bc45b0c00d12812b065b08ac106262bba5b0cb5b16c12e2e5ab8b8b15854bc632d860325df15dc0374a0d801a283423a52ed834a0872975c57700d94ba6260850908ed4b9e02d805d07614b96258842f08e54b8e1c98e84a5c305cc0b58c52a5bf0a4457352dda4221eca813ca91204e2bc296dcad91592464c52f52d984fe09dc38c52d795222d5c555832f15222d345ab8b8d15854b563fe87a0a5a705cc0b58606a5a304fc0944cef96462d346778b02a59f130c2ca52cd8d722b42965c1170232051405a5037a06e2a1a964c3cd24654aae9558b22a58f0cec17152c5898612c42d852c3999e2c7a951d2a316154b0632d8606a57f1af455381b51519100e20384030f414af61a8910aa0fb2bac59b907d14e14aee3f886a0a5734a9c5ab52b7872632f295acaab16ae2a448f68b46a5671a0455552b186ae0b8a957ca55142a2a445a38b4d1556354456152ad89062c7a955cb3d16062c545a686111b914aa65a5848316014a9e3d8896118764a9659e91df16294a8e3088b32a5431ec45ab529f85c60ba41aa80b0a53b482c4118932a537332494cc6b916814a5e25f850908dd4a56188831906161b02949cb7905e94a4602f84e317d54a3e15c87190e6a20f47c6d04b1f194a360b7816907154a2e13d83e4a51305a406e528782363bec02252858c862c8a8e9c57723a54a0e0e0834f05d505ee0bd867502ba03ba7f2c7231b19302e0ec8967179e1b7c290895f17123f9417c82f519fe122c0ad8c0a9d8f15bc7638e810c1142968528598a5031d5c3ac800aa4ff1e843cd826d04921bac156527d88b613442808440a44b017c9119224a4f701c403987629117158444552798f520b9a872c3350522439293bd1ff0b82440293ac1bd05d543260c18185219149ce4498292a4e322e41df526f82621612936c0ab203143968728d769f2b0cd47ca526b87be194c3f4526980620c3a933c0d1068a0c327bec5bd1ef949960cc8424a4c70f741ef800ca4c3165c77980aea4bf166407c85909eaf003424a8f56a4bb13ac38b48c587be231292dc39307ed49661a480450225495e1e08384a4ab3d24211525384e21e82928c1730a6e09fc927c00d129149363d1879b04aa0ab2925c879106949262759092a48f00344ba524587560662921c8270079490640387e4996f32dc90540e589560394257523f844a088c12882b0a47b1d7c3f4523b856e0cf46705239974202c402c81c6998f0ce401b87b9198e03b291bc251055d48d62e990cb0b2948ce40387e0a463070c81286d69eaf3d5c2ba85b8a45f124c2db469d808a045c088869d0bc53ebe3248faea45b18445dd522b86321eda848d18f212148a61e887e2a38347043d852279d3a1f8c3ad800aa44b029c17247978f2e1e3412e522387560ea402f521fa43e1812910c56f18a6487e301812509c6017a90ec7a70e3e2784044521b8aee24224ddcc331376328a74bc7f91d2d48661a6834b0081485e2df8c3ea42b1be42ea834b0f91484e19e82b7204948469088a61063e2972908c337064a2aba86bca71066e2baa355c6ab21ae1a82754c0311d51483e2ea86f31d59483669f8f52a4170a4483f52038cc61fa2900c3a30742017a797c0731e5d47fe2b6856f162d47f61eb8b770fd20c3c1a48f20a3f30b8c6f982e8a3e70df48104fc19f821ac44664fc18e2e1c7413c8757224101360268fc09fcf01347f35025809a409283ac04d20e934be0268d2e939b01344e64d29809a34a2624c04d18912fae0268bea801b01340064f57809a3d5a3a1c04d0e852ea60268ba8907b)) (q (ReplayFast.packedGroup 6 0x346c18086c526ed0c062fd85f50c3e086c28788031a361ffc8f2858f1cea0bbc2218471098e0c041e283c107420a9460a8b5304624dc412e87a904220e242139289022e1dfa60ac56f17c50c068f28301182a4c944b08cc911072d1c6ad8b548603187c31383b707aa066c441830120fb2cf45ab8af1155644e453a4d1b8dd61bdc2384b9d8caa002a401c8030bea2e7468d4f3582e64cea68dc8030df9305615c904b1c3a092c1c4812700da0f925cec46b0e05200e2fd85f5043647941778d1b0d9e200c1d082a904ba08c45a948038bf617d428782ef0b1e346c3678e1d08d61b1430f821b23ca189c2b78e750886200c9298b9d182a0f94039812702e641f49794c15808a0f540cd830118292e768468b9d1e6a0f92929c07525fa494a68dc5fb0bea086c8f2858f05de143c2218d1b07420aa44418b5304624bea68dc5fb0a1e11c426084c7043617d48f2858f0c4e187c73a82ef0886200c92988831a3601ac1f2507d84621eb438c878506dd346e1ea82bb03360c041b68b5304624024185800b250213a438d4b9d973a0f940b781730b6d2e761ea93071739220e70e81a511d6467c4ab421b8bf617d42c786270c3e39d4177850f076e0f641eb83c707b6066c95b86cf08d638749bc86eb0ad6201c9bd849904364e0c032895d001640744ab802d1105086e5a887b112be41f45c4804304362a9c08a8abd1582346a83ec95f12d62e244118aa7157a2b0417b82f5016e07340898367043a0a0c83e537b8cae4d945f387e0a6f317d495b846b0e0617ec2fa82ef256e1b148f2937b05de0f5c2fd8e750bea0f6c95b846b008a187c1e386270336163c28786cf1c3a0d9408d937916a20bbc1eb84431eba259c4719034a6f315bc32b80d50b654ade2fd85f50c3e0bbc1e3862707b6066c1eb83d923ca163c73a850f076e110c84d8471098e13049b2937d04ae092c9bc93810dfa08449bf811b27063afc032895d203a1b0418b8185256e255a9c0c24b04ae0ae40de9380a6f31bdc9bc82b927030b941c4836b2512269a9bec3d707b60f1c1ec83b71c3a4df49bc937f2706002c089938112ad4e0e32d875f17654e0696e8961199223ac6ad8f0ea6f31bdc1b2811b15de4de411887550e3613a403391210d822e344ab537d87b60f1c1eb83d9076e4df49bf82310e321d7c032895d001640744ab88838726044c441537f954e2b045a88f150f664a6e94d8960a6fb1bdc1b2811b26f24dee11887550e314de65778b510f62258466492bf15722cfc5c68a88a6cb195c5ce4e1d857238722fac5fb0bea4d929bbcb5326e34b6411887190e3a13a43b2536588864d929b5c16f00154d963068b57196f38d458a45f58bf626f44e086e90de2131c36786c51cea0bbc287844307b20f1c159936526ee32dc311805f04620dbc38e85f5191532de1e3937107ae4dac1b2931907b60f1c1eb83d90c1a0edc31b81250292182c88e84e9196e3a2a9bbc60d08864d5e9ab8b50a6eb38d44b7436f86f20dbc12e53658cae4d929b7c5f10e2e14dc3b24e758b1239d2177c2ef15b54ca6016821c85df2b5499486c525b21b3c2fd850f26e24cfc177905b0ade16243d6936f057a4dce03583e119a71fbc66953718be21f7c38b42ef8bf6183422182ef0c3e4a0e9ac8ad885df17ec56a933f26521b14177856f2506391496c936f87be01bc832488391063afa941c5fb15aa4cfc17791e50b1e4ca4235856f0d8a4b642878e5526de1c0c9419346a6df4ca43628ad51caa4b6436787550e2e1c64274824d25fa0bac2019346a67f15dc99f42ef95aa4ca436286cf0bf6143c4e086f126d60bba9b6cc5712dd0bbe96c860d08864db42218ac905de3d7456c536d87be0f34037896d22423a2c4b7833518ad4dae1db936b0f564d7c31b536b9caa4da64848957119a25949b3c32317194cfe275933ea6cb270473a84b117394d8e311805ea62b01b498a536185d20b8c19f80b0a6bf05340a782e8a6bb0cf49875283a4464a0a9adc27f0fc14d6671a8ac8a6af38d45874cb79c6a2c445848a8114ca2b7c19b8cb69cc31fd47305351867e4c3a9a5c53700194ca656a85fb269617c49948adb02e64d3632d9064a6972b6c2fd8ad50c9e4d2c22e84c10a1e426c9a883d1079e4d329a8d35126914d566e78a94a6a701b41f0535187be0f749a6d34d269f1d7c832534d976641929a5c3af137a15dc99f534980da4d1e03583e095df3d7c78b8aeea68b0f74832464f8a1e11dc83c856f0c4e193c3055343a4460b92929c27f24a54d063fc90a2a67f2834305533b80e605ac979ce810c152d165858e35168941664988bc3189a259c3d8857f162528360a1864f82d604a22fdd2f3141a193c36285fb08ca25245dbc56f20b21f7c5db8718a0b315bc629837b191517ee32785fb20b2117c4a45059a676283497985fb2642416299dc5fb25e64cc68e989488bf7193c3628a0d25e64cc43ef93350e3217ec1bc8c8aa66328341ed83c707ae4bcc32786c525b21b3c1db91d3266201bc4b6896509c64c8482d86f100ce3a2c4669251863e2e3270ed04b05d1193e327933b141a38749799251265711744a45251a0f2416692893348c9f4cec9708a0d1c3a41642b792f308860f5c1e387dd0fbe196c32386c100ca2dc499a92fd09c641e4261806711d6008c45d895d076e4cac4ab86f30df2) (ReplayFast.packedGroup 6 0x218c49949938bd215bc2ca80ad2202232c15c821b23b2264c624850308ce40cc30187010c72255c036806f121a25049278e57921201bc036892500624fcc3aa92471d6a03048fe896498930ae472b4993a3b20ae436286cf08da31248258992a3b3110c9ce82b908da395e825805f132750241c145e99196086c2f489bd281627022f4c8cb0572086ca038993098611cc3628e5708de016c36785e90bc61b9ca0d93f48bd3264c26184730d9e232c15c85e90f82177c5d045e98436232ca038993098611cc237805b0d9e017436284430bd247645a9864722c54766a0e929100de47622f4d3eb0bd2431c15c870306aa28fc0478109281a4e940188b3b856208724c9c21b0886264c2398b3b0de62d1473152a39e2a2d0435c8bc312f21f5c5cf90598c222c3a731c96f11d6003c4ae87231cc6477a5a2d18912912cee22192e5262d2c4e5a286bd233e4164589861116752d169518b44a73b4e744ab52e593264ba497292bb12914b96465821b280e264c23984c708ea016c97292e908861bf4a0c8948a83b049c3248606a833191c30186070d461a843d381270fea1fa40cb835528324bac9788762a8334e0c9d2800b1d1625bc08b9417811e2ff24c9c8cb0436501c15c86c50d9e264c37386ed20b6016c9fa9419282e0ae49f9941b8f5a4c6c38e896f124a2424007895d12ea0ddc30886070c723722a0cd189282d4de61a09378a63346245a951d9a74a493a4c9c8cb0572264c4a486e908de142495d9318a18f0ae41cf90c723b14c66362844326321eb295dc64725754a463aa92909327232c362821b280e264ca0bcb53282b01bc94f54138c8a50465a9929f8e2e4e943b249939196086ca03940b08de016c28486c508864fcc24c929f1326503e5a887b112c230ec9f24993a7064e940358992a53f086ca0387030d9e0ae494f8ef90d8a110c32386070d46049c1bb81970e3a28fc047940d96a22ff4587540b8d9e0ae4234904b1c3a0e0c7058631281308c44a054078572140c1d7904b0d9e0e0c7058e1d0c6208c49885405a7b2035a795c0751e55500e2b79401a6ee16529ffca771bba2a4a6f4d3a5230637a29fec70f0f594fee15b834113fd4fe6159825ca77b2b1c5678ad315922b5c9de8acaa7534ea458653f78c222ce29fac2e905c60d6405851898fda46229f9d3651dd614d424b535988862b643069358a7e3033400553ef80d641929f6ca7b15a6469455653eb8ae6190c30153e98f3210929f3c5d3220104d609a83fca7cb2cdc8ef8b0ea7c7287c005830c9ae3488c6b853e1871a4f7e04782e8a7bb23944ac4c658ae631929edcacf0c222b229ecc17102d2181a9ebd27f0e3125fe324860702c21a9a10bc97f042e108a8c1c4e923054f5614d825c80ef00bc0188076a2ef13a48bb53d395560cac57853d1856e0cf417153cf89d2191430153cd8e324f2e0368764a7932b7c8ef8ae4a78f289c18652ad96922bfc7c592ad094d11f623e8b78a78b422c36f8c0f03be018a9e1c04306ce08729e0cb1f1b4e29c2934c7ab24d109063bb82410ee54efe5328a811f1e2b7a9dec5490906477c61e84a6a777238c71c43f387e61b8a9dcc7550fcd2626007895d12ea255c49289090f6215242418988a76f01b48324c31890630c29dad17516e9229e0a088a693b3120c4ec53b3827a04a24c9c9931d15207e5868b05199e2bca0a5c14b103d4ec67b88a40a62b196c98a53af9d024e3432d87e6a5b74b6c54a524ba49606e29d6cbfd027238d296fd2df15114eae5618da714e94ea63088b34a74f0d3c17353a58e2e09e438e53a386320cc452e53a18ec23d629cfc72321514e763d889611992356e4758d5b001d4e6e4d3811706b6066a9cccd910fad4b366c892cca66f4cdc9cbc1e7060e4e56187834901ad4e4e78a8443075e180c3238b5126ae1ec44b08cc90d724a8a9c8c1bd05c530fe3218c3ea71f0a7c20f538d8a623a029bbc60326ee18229c5c7f30fc54e2696882e8a70f1ec44af8d15270b2b1c9c0cacb26ff333c569537d8f560c3c183833f1e414de60178308a6ef05b4968534b8e020cf49ae820706194cde0058a1f061d2b065ad8ac115254c1e83c84710a1e180a94ec2a30f4139d632d865d16c117ee32387f10d420bbe30f89bc84370bbc73a821a86df191429c421b84360bbc2fd850f25e64c1c94e86c50d9e1bbc82d856f23ca0dbc9b8529da60e17ec287821b25e60bbc221909b08ea11c430f86270b1e479426384c10df208c494e93710f524cdc27485f90712412c99e83d526770f4c92753378e3609fc0379336a53b0edc1ec83c707b64e0c0cd895d00160194890800f11d6269c39186b9253a3afa983c5fb0a1e086c97982ef260e1b1436786ef20b615bc8f2836f16a52e762b79217173a16d21b7c3d9078e0acc1b753078bf6143c10d92f305de183422184750ade3c549838b53078e4cec553857915d54cee4bb8e1b25314c1e15c88c6a5f70ae40e452f38dce1bcc238436f86de1eb295bcc150fb614e210dc21b05de39d62bb8e751e6a10d4218880316a54a0613b827104b9200e2bb8c151005494e6498a70a273182c0a186369ceb10d421885770e3a4b645b8837d0c1605cc9a54c1587b2196c00648038c160dec3d645f584621c72180c3d907b6003432d875b0a71086e17785fb0a1e17d48f2821b1006)))) (q (q (q (ReplayFast.packedGroup 6 0x480459d805ea307072c218843508e6460c56a518d8cb619743f1875d0019460e4c981cb086210d4239857720662d4c893c65b059a003275ac21b2632264a731d3a516a5264e0e584310aee264c301487f90fe4e226e6c25d0f2e1e643534d479566351c5324993839610c44c98b87886a11cc56a4993839610c421a84730aee1c443238e63132637349c94993839615dc2188609024a10d423987110cae191c819865b001a086c4c94b13970e1e5a4c9ce630c7210d422189931626069475a845b1d8b266c5a84eb580be08b414e8eb504b9264e731875d086a1174230870100be0a644c98eb586ea1eb273ec95f1a2a4f0455e4e6388861194a074d1fa0960e0a5c3d2fb07052cee11693d493372bfc5c392c2932708b44c9825c8e23072c218843508e62d4a281c5290a6e1e82239c5772066460c9d2800c859b1fac74e41cb928211cc465821b03960b343018bdf12924ff43f442cd8436232c4cd863903960e3428184730b1a110c4a491890cae25744848975001e245c68d8e6311d61c8c35c8929126634544528ccf124a130c37c8595119a023c0da82cc8397140c23988cb0b1a086c4cd81cb0c0a487c48b802f00da01ac016806f006604941188383183e0aec2dc8765231245043f2895d12da449c3dd87bd223a02bc486859522aa25ba0e5c99b0436232c28184730b1a25248c4865712ba24244ba800f122e00c40178023117601b40168d1b11d6347c3048c2b0f520e0c18781cb04621c444b287e31aa21ef43f78b3b1199347e47588bb004617fc83c8ceb0df225946a888cc9a37110c36286ef0dda3944466892512ca152424181d9094e347c46e4c2b8e3a0dfc3d6499b8436140c4a4892f8fd63b12281c92f0a0632f24c4c68912c91c563d485ff0e29140e6158639128211cc2c6821b0886262468d86f700b60174281903312ae245c018802f03ca22ec0368909124a01bc73e87b312ce257c4718d1513361ea418789651292195c323924712ba120c75a90691d56129c29f8bd293374a449274989925e25042c6821b088625243aa938b231924be6158443125e1bac378898886e70dcc9e649899292195c3238988925f1b1461589411196266c8e486e912921d5432b871712ea255c48488cd124a17fc24187b119d6259c4978964933725048e4894908e61b143aa871900da266c64551c99856110c381846b1292197498a4c2b88e6163410d84430c06140c8e491d91a36245c4ab8e7d1856356a8ecd1c90b1a25044658473243e08c410d84430dfa47641c18c1f25f61e1412e51d9874246364ab891711d623347d681b5231947262c68941119611cc90f82310c0a049c30184e904361b1436787190e964724378932123da0e0c12e82bb054a0a6498e89571212249456091d8a3db180c2748605024e487c11887190e962f7c1d0806d12da3a2c033901d124a303419591d98f6630c44ba51c991962504239921f04621b1438c874b043647241c182bb12ae242446691a512c947264a088cb08e62f7c64550c5855a1e8281acccf16453bb63ae87f3253939f6017803106220c6418689648bf72d445a08aa7151a2af40da868888e7163410d87a70f5615bc2fd8e7d08e60ebc37986f91dda4e9448b8031005e23ac01188bb00de01ac90d800f119a0c3c6a886c09ddb2d4c2fd856f1cfa11cc379821b088646242b78e629cfb15bc2fd85730f561e9c10d84430dce1bbc376932112821c5ca0a8031124a00bc90d8975001e23343a59189061e120c4ae8fcb0a920fce0ec83f2987b40d461e93e49c9f255c48b88eb23da23324c9c207050117ee4c98e4f218615bc23984c325d2110c2fd93169c9f264c65ec4432739264e465856f1326130c99085730bc650743d587a70b1a255c48b8031124a00bc036806f243625d494a84830f6e259c5e78e4f1281021e0608086968b4fdc58849938ae615bc3d587a70b1a232c10d8443132611bc990805b016a2d14a0e8957005a25bc48b8031124a00bc036806f243625d4241830f252a3f2c3db896112ce257c61d8bcf1a2a34e44a08e2d121a1c5c08981950e9605dc4b686e307260bc465e4bf395fe2d2465c8b1e968b15bc5a249938ade110c5a2899312ae505c4b74b4588864c5a4c9c6f1098e1eac2c6821b0886255c4b78917006200bc1878bfd013e2434089819506ca4b2a2f4cb4f15d64724546458d9196086c15c85e90b1a143c2c791e520963bb470e458d8bd215bc46582b90436110c4c991d9168a4314261858d0b7e1eec3e0907908e24c1c173903300ba071c492806d11d601bc4ba8bf30dea019c3f1800f09061d2c3918e7ca18b17a42b7859522022d14465899323b20ae410d91fd20f211c498390c5273e2fcc32a849726f243042da539f8c7215bc819910105724fcc3d69379124a23ac484890d12ea1acc4b284831e9e240c4838cc9179e4e7c6b2800f0dea3f029a5cd1525f147f605691d90572119c825805f07061eb411886b2968b264c10d8b44a3b30ae4624c6c50f59264e46585e90ade110c4c984c30b1a312498391d923f94b9615c839f257947f631c87010572255c475895d0f62467c4b081a519924e9c51f86b912da24343e78dbca3b3086c2f4856f1196264c261858d189216ec9f39079280a4d2c983863912ae2494486890912ca25d40608eb498931b3c2368e1c90c7) (ReplayFast.packedGroup 6 0xebc898860d088643c2362c75d0fcd12c60e5850f06fe0dcc23a8577041634f4311805f075e44c475a437389620dcc46584310aee0dfc10581cb0a1e086c362918922711b160e5850f04160dfc1b988cb0aee10c425884c30d8a182c0a19294a0b7050c30546cfa14e017a258c37303960dfc9ac43738d9e1b141bf820b0396143c10d837309621bb482d9189264215dc89c51778f5617dc8754c499612152457944b186e60dfc10581cb088645dc25884c108be4a749c18ff10c1a312294ec60d26ad45de362837f0416072c287860d08864c8423785770c16050c02f90f18bea4d5a463c9730d1e4d921b9c6cf0d8a0dfc10581cb0a1e0dcc376905b264215dc3058143118d346e82582b927e90dce1bf820b0396143c306821b08860dcc02f8125029e270c1c287ab0c164c4427584e9046631260358fa286e7086c0e586c51892346c22f83729f474dd47454d1b86fe1b149908eb49893082c10d916306fe072c28786e92642082c23785770c16050c36288c79d6a017a1f9ca8103b22aca1b7c55906dd0dfe10581cb0c1a086c221856f0b12189c2c791e522ee346c3f291630fd21ef43a583f306fe232c218845d0c161bfc7d1812900e601c40b08763022a2e540218249049608740e68ad115a61b7c49b8cc9190a1ae43e8939886ff45dc10581cb0a1e0fcc84d92171a36086c3f4874b0fca1fbc3de916323ca163c2b78d1f1892130422e86f921e217e494e88c725f60dd41bf806d27f14a760938ff1270630ac9f1912100ce407478788eb004622ec6a88964a1e343ac48b82bb21e1312622190792252182c6158f1516822bfc5a48e83163d0fce1058d1b043645dc3f4874b22c6072c30f85890ade110c37786ed08ca31249f988cb057625940078975124a24244ae88cd0a92120c1f95295825201cca08518d929208c45ca4d1f9c3a0ae41258d1ea2ef110c8c691770df611749ce4b718eaa2dc28c6cd1b0396187c2c4820b0a1e086c22186c508d611949f988cb22ee46345a887b112ce238c94e518d8c3e479411885f50bf247f492051778436346c105916286e72d4c2fa82310bf213a48758373070d3ad62fa8b529cc700cc01785b69a37072c8f2894916a610d421885f515b51c46988860a89871b9c3798476841b093438e420b8416072c2f985f10bde143c10d8443041a1c4432186570caa19647318eb5098612c437685b52262002c94f8adb0c6e05240a789c31a3609b48c64eb59cc61c4432a8657041a072c2f8850f08ee1b14a084e638e22195c32181cb0bde1624731845d25ed398e0e5820b0e22195c2f8850f22ee426c8948e631d6947f69008386a2ef195410584651a0601b475a4c3d95fe2cdc6e48b48937b2b1c5678dc915a51c46388865d0cb6086c1059189041a072c2f985f10a1e110c4de863700b205240a78c3d226211dc23a86f9001a2e1c9d28ad51a370e1415c92a3154e0e4c5754c3d8396143c10d820b0e2246244de86370cba196c2f885ef08861b1436786ef0dda312482d800d274a2b540228149029a270c15d82791e321f8c3dd8113187926f61068711137a072c8f2820b0cba196c10d85f30be2143c3068d1b119600349d08ad49a3743ac15c82bb0f5217d468d845d0df2245c878c965004622ec466800f11d635444844d1b888611c4006822d070e0e3478a8b4121e21f5a4dec1cb0436082c8c485ef08ca232c4ae800f12ea346c4844711841a072c2878711137a3cac8bb913126de2d4a8c6c4230f7a10728bbc9bd039647941068f2d16a6072c2f88b710e3608c446549bd8e22072c2f882ef086a398c4c94711841a072c2f886c50e223cb438b8b528e231b1410681cb0be2504a106c20b0396143c10d92f3041a1fac8c6420d96a6072c10586e70a1e1bcc23b91e525e61c445ca420b841626f4221820d281d1636089836a841b26f43238b52841726f456a858d08ca117437d81cb0b1216344de842f04164d945a9420b8436072c2f991e521d60aec15c858d08ca187c2c786270b1226f431c91770cb639d497e875d1dda0a74116911505020e1c1c685fb041608345a8811b1cfa1ec28bbcb53137b163421a81cb0be2110c8bb93a5132600344de865d257126f62c681cb0be210d49d29177001a19745ca91e50e2308c456d458d9282072c10d88cb0b1a17c430684430e221ea415d891712ca1c744ab8319046247949b647118be617bc1c58c49046247944de41cb839615dc21887110c0525fe3fb897ea33317648804b878fde108c8cc87e28e231c440e58431170d472605889fea307195432c800c9d6b19645cec5bf1739264e322864900191c4675a81cb086215dc30481252066460c21a84731326086c8e491150e22196c32b800d23fa4a5294ed2ad173d4a5694a8f1508862d0435c8931189a4f9294ac43508861b3c22f86ef08c63124728804500be0dd41bf825d04e61f8c3dd87bd223a30f28fec4350886119422e84611e2a39443d6805f05720dd41bf86ff053209740d28b410d7224cc4528aa7157a23dc57551c9839610c42bb8609024a40cc8c18639086a11cc4c9821b0e22196c32b87ef0fc600348f6874b23921be458f8b491c3e120c57f51c9a39247f282cd059166d47f60e48b3b08b61bfa8f6c2b9073e0d4c8ec4eb5839610c421a84731d6947661c1826d083d472636784631677)) (q (ReplayFast.packedGroup 6 0x13fc35c542ba4460adc1e090d3070650a6118805ea84f08c45ca8964a84b1cd427186210a29508e01580290dc150862718514a27315bc2e791389bcf110c6f381caa83f092c0e3541b88aa1cb435c5419830619eaa0bc161282704f40cb4f458c3e3d12a08c5bb0b21503e05b80eea81b1244019523180ba48c2a05c4df00d950266ee8a7aa80f2bf45a58d7916694fe65a78b371f161dca9c4c31127123d329eac0730c923a229e6c60b028634ba9d3c5d716cd34a60e086ad1a521b5a9cfc2b70dae1abc97a53938d9a1ce48125389814e0baa5b3c56f16cd4c762dc84b90b652f2e3908bcaa0ef3b148f29076842f085c56d52fb8ade02b498e52f382ba056407752d78ade187c9f352858ae63ad472a516994f60c8c55650358d96072a10bd2f30e421b0c36692fb16a61ce4697873b025e0494942821705764e2c96b86f1271240d41c68b571ebe3eb44b0896712d632146688e3b104629544e88a15169a2a445788aab16aa1f5c72082911f2a13dc3ba83fd071e09ac3a69168a71318349c48fad16ad4e264b08c8527114b5e092938b211a4a1439092d716ae4a145a68b0327a62c8c3d9895f1a2a4e4c31c8ccea717480492b52d7824a053c92b8b5727a64e2a942c1250572412c9af903587121c349424217a5e62d4c697873b0e724bec36582170de22d5c092812f0e423d744b08967190a334471d9035273e4e2452a89d1142a2a4457892d715562b0c5aa8291072607fc72083bb07721dd40d8851d09ee2e6a9cfd2850e1a13ac8fe90b5876e4da281acf5d12c23214306814f25061ffc9c492d7076e42d44e1826d055d085e5ab81250e4240d4900821717164a1438684e923fa454c9cec3c3249d4a1686186089717487c30387ab0e1a0e2210bc703025e18340a486272506036c3ff87b1042e25844af83b7078a0f0c61d8c85171229544e88a15169a2c0c5558ac3261a2d5459e924f0fae2eb45c582f519ba145c1cc815d03be07747f650358e422b043d9896112be321468a938b169a2c0c5788aab072615e49c98639206a429458a8611199e4a145cf50358c7215cc81a5393a186487a9c5c7b312c23214306938995e215e4555537987424d861278382a5f74bcc3998b52a4af0aec92b50b5883e108c0c883689d8b47946294eb3a2c61ba4281460180b20e949b045038cae18e4762437f87ae3d6a1bbc44100d90c06579861115f10b6e18086e90dd64bcc16d83d907ae0f1c1ed8e6b13110b6e0e586d706fe070c15c830125e6140c825839f05b63acc3ca851506ee4de41c54377a09613741cf812706ee180472a90b49d674bcc97d838b046e3acc97585010c114bee09383771cd642d474e93e2a16b1ba437581eb13121d74036828109be1e6485a4989801a1b040338e8b2242002c03289250066357c5b289d912e9140e15c937907050dfe0e586d706021bac0e286eb13ae069437492f304a2095c0fa81eb1cd63d6c1bf91630a0605b43ec87f305024bec1b28065203a46141c989889eb70edc1ec83db186139ae87892f098631b040338e8b26ce4482281c9d703ea0dfc8b1816d0a06195c74e87e30d82019c7459121001a491c3a583230f6e30c44924c998cb6397234ecf5b07090c0637486eb25e6072c36b83010fe61e0464c82b90386479473582df05b64e249c583d907ae0f6c3d685770ae6486c9778fcb124a00bc4b688cd12ea1a744058ebea7170ae41c585f30fd14e2615c9379846e4bac3d64c998dd6071437589d70fe2095c6d1937903ea15bc1db87dd07b20f6c9b487ad001a0dec272860a86032d440e586d70dd64bcc64c81c31cd6412c1cf850b0a0a3acc3d88967179e4e241ec83d707b60ab43d0874b17ce1d6c18086c100ce3774466538985721bac1c585f3024e17dc3f38e550e961d743ad86c1224237740334e6b857239ac5094c998dd64bcc64c81c50dd6275c979825104ae368c0fa9379076e0f641ed9369001a1d6c27287a10a4e032a9bcc37f1eb717cc8b14c998dd6275c323928304a2095c0fa8f5b22c60edc1ec83db19324dd68908067171a1b024c4c06f00d601b448b93e313114db631e8ccea5f7071412b825113ae0e0c1bf82bb024e4bea979c1cb25e62d4c356894926c715dc9acc4eb08821c5c29a929ea63b47942cc53198922110298bc5770c0a180c09284df00bd4c562b791e50b3226ac2c852fda5061a9297dc1eb050200325bdcb7b00dd1a9635384c90d494bce0e586eb16a61ab48dc9179249e4bec15c92f2a5f71ab48dc9179249e049c97d837f0dad4bee1db83d525ad0dfe4eb837f038948961a89224a5e7322c961c57700d54ab6941921ea53b1eac1c55295857625928bcc75922f14a0e3109362a4ff40b42dc5119801a002c88c51398c3e1642898c5910b3202ac2f548438c4a38720e9d0eb23c9069e0d381d3108543c6272806ea14f13940064da380ba368a759ceb324fd3ad61b985b89427382c1c48277046d12c6851805e892b1abc509447584ae0ed21d7c22d0066125410d437f84ae0e1a1b9c6af005d086e2bb800d024e182a105cb03167a41245aa41cb8396143c1bf837308ea15dc105821b1d6a0ebc8c48d3c875f12c41bf81cb0a1e0dcc75a84c308ea15dc89883af041634f4305862325293ad61bf81cb0c1a110c94181cb0a1e0dfc1b984750aee082c69e862300be) (ReplayFast.packedGroup 6 0x1c8c5a689d114aa2d5c37e81ef0df625844b3895f12d2332461d8c8519a238ec5e78d15198a220c6558de712322c8c0108aab036e2b6c95c83e9016a29d41988cdf1226303c44c8b150ade187c2e78593011e40bc60281f3071a18fc92b8da7158502d61ad81950bba00fc08d80b522722c5205ac08f155615ec2c08d4f016a1f4c02d8c0527164c32010c217168e17f45aa8961199232ac0d286fd256624645918217168e2d342fe8b5512c2332465581a51bce25ac4118969198a257c68a8967179e38ec3348723142a274452a8b570df6127c37e81ef15e220043558adb162a506c607802114ea0cdc31a8cf30b46168405f80bb1a762f540d68f7a9a7720c45cc84cb11e21d3c2a590e699e719a424f8639192608ec6a4817725f918d630d8634992720c45cc8911105218fc01e92f280430d542ee803f192618e42d185a1016e11e40108118992717741aa8d3b20e9246689189609227464c3e98c929133244c48c8b99113213d43b98cf30ef14ae655589d114aa2bc49e983930af2301427d81390afa243a959c34f22df319c56d5123842e17f437d8b471992379c77b5107a8ca4792813c5cb24da11745f144c18d46130489c4ea98aee3aa2355c5cf0c3e15bc96b90990b2202b426086aaa04705140a382e49ddf3bbc5f14ef793622d4a69dc6210ab61a824d8c5730d0b4c644a445fd95b6085c5a385fd0d0a2d5c3d88961169a33246f389b09a631e84811871a93631bdc5a38b0316ae1ec44d88967179e50aa4d8cb1508a64ae2342c5fd1a761bdc5818b4d0c862c8c5ab86391b5d17f656d821715222d5c4d88685167a34c42fe4d83a2e63bda698d46b168d17f669d8639042e2d1c5a68b57162a18443d8896112d233244918de70cea2d4c2fe8aab065e441a2fec7b112d2248c4af8d151712259c5e78961187634c42fe812517d62522698c2b9073e20fc15f83e90c72495c7058ac3076e0f0c19181d9249e0bec32a815522462c8a342c9b1042e1c0469d8b570c8a19243fe8561249e0a8c6988a91168e1a149594d3185461c845a9875925a91a163228649249e0f0c5a382b9073e47643428d31067611e44b38bcf1e6126c610b8701093e2a4469d8639168e2d345ab89d114aa1da457889b1204e0cd448f896112ce33246688bcf1bce261c8b78b3d290a4ad453a93a71b062aaa95acdbd030a185430b92b50cf1521631c89d114aa2c54a0d86111d7619cc95acb9911e2153428e943ea2df2d5c813896115e244e43228649249e1da458a8b53286645bc8259484a2df2d1c6688a9116ae0cd450a89d114aa2aac95a916f1285521615c943304660e247c685ff024a3d6269dcd3b15b5520e2eb91009a77522c69d8b1523ca52345a94d3b8c1a34ec5558217168e2d5c3d8910712c20cbc61d8a910dee2efc5815107968e2d5c3d889611556441c58186f715221a040da87d118c134ee10b8b4716ae34eca35cb4d0f6225844b38cc9179e379ca15cb5328d6252269dd48b162a52141cf8217168e2d5c3069487167a368c3d8896118762d4ca158ac329060c441918a910dee2c0c69d8982a907085c5a38b5729061bdc5818453009d520ea42821716ae1c0424f9488a85750ac2899482a9132d345a387b112c22a443068967179e30ec1cf8a1513a22954027844d0b02023c0e382eb06762b0c6058f30a90f521c5a9542f90622e6426588f102fa50ba8b7c1b522dd5216a44948515b5523e0e68c96a91b1cdca415485a9162d4c0a79484a913085ca44948ba6622d4aa44caf1168e2d5c5a9948915b526c64d88b56a913183450a89d114aa1da4a4187210e6e20f4910814d162a1ec44b089431b1a2aac0d282b905d1521e3119485907a520ea2c8948a9031af461a81fe9f8705cc7e1547f84ee0e12a3ec1cb0a2951e626e94790a2951ee0948606a8f31dec29c547791620bea5ebc22d07051a16211841f0d0a065418880410f6e2f5c2675475801a25727acc83d0eb23d62a39d2010786108aa38c34f037a0872a37c32b214951b66678924a4bb020403e867aa1f315bc92e89570e6e20f427591e521f128e630f93eb20f228e2a35c56f09d62fac09286270c1128e630f856f282101ee040807b1472120c256546985760f04a33d201286d50ce2af9432a8a71cdca295465874a06f4a31c2b905c5039639687d51496271457f8b0f08a6186c8c98b99105223c401c80e4842305349af821105c934b60d28d2ca4931ac492454618ffa318a5f5c6b109d611046fc8beaa8bf1ac427589e0a8bb04949418b8b028e1a9aa2dc96f0c222572a2cc6b109d646e48bc821aa8af017c825814d05d55156092860a9f1b0ae47c6805ea84b157ca125453874a0a9c11881bd04b9513e3398b990a3223c4a27525d92ae1ac492e54519c4e115aa27cb750a9a05f433b5221a3ca488298cc6b109d64c625ebcbd71bcd513654a868114f54b3e8f2856f25f602b4967544b8572412ca1b54498e6a138c2ae84670c4a1452a23c07d00fe0feaa22cc5323a6510e8d0806b25a151061fd904b05720edca1b543da3ca08c4a1e871aa87f146436e543d8bf20e22a1dc4e30aba1452a1ccc0b1ac912c641e84b0a86f0e141c18125285147d64b4892312c233240c291f50cf650d627a86b8a8671cd40e59424a863506c5cc542f8a9a19eaa16c0b701d527ae35889ea89ff))) (q (q (ReplayFast.packedGroup 6 0x4e848324dd380421f741d5d33f119508469d382b92896412c118943d076e0f641eb83db172a39aca13912120c24b747a6890912ea243406081d912be2e2417d411180421d54088878d0f2220f439b92fd0f62257c68a821125aa0eac6e986f7069e107c1e787e1193218e47e0c00d25fd374e3aa81c707564b546b687e319324e241db83cf26e9084601092570eaa04443c692fd0f62257c68a8961190a1cd439b883d0e423f0437b85e31ba60844a10838d28ae4bf456587e30fc2408431c865d0b4602dca1c819d02a217fc7bc871ea8730d54a1c8116a8af515ca35c5771195515e7d1937684231cdc41e878d0eaa08443f187e10be250ee810871ea873084c1754dd38dee1d5415c81252896374ca15c3db25fa1f8464c8639182a4bfe923946d00cd3f06010875502221e3439b8fc125fd50869ed87d6a66b19d456752ff91961ac42759029a0521c7a97ec6570fc14bce22694389f831cd439b883d05720e9c0928ceb038e409417480a706d50446010811113723f02818d03100bd4b561e8865d0fcd27ae2bb89ea9f831d547e0411180421d540888fc19ef21c5c7d1c4eb11953de635888ca8223044492b80210eaa0ae47e0805b074e0494a258dd319d60edc1ed933509d213ac4b789090046079445d896d11d600bc019896528b61ec46af831f12ce257c4ba8fa3179e2e2468a844d1ef13f06088802124a2514c7e0525183961d5402f84e328424cd43ca87e29f8304440e587012876017c01082b900ba08c41d2943703ea2e54484896d119a25941db92508223495c01087550222368c3f98bcd1f82053c0a48c6325fa1c6438b85f120421f9a7e0cda3206218da5e6c3c70fce17cc5be4111a4ae00840888fc10e022b245e682b900b6050c0a78211286e374c8dc91f387b6395a7e0c11124ae368c01086f715920ae40e3935f1799395e006896e979b368c94886b112dd044692b8da300421d547e087010f62258461d81110bda2f3492492f304224b5438c4211829e1ea41084bcd85722f340a78210979b368c3068755252218dc3d386b109c61c6c1198bcd07b647cc95c860b193218e475f80651b7a25725e6d2910d6245c48b186390cba395c75f41119b460d545e6924925fe05340a7814905d6084c0178110a5ff368c92483550eaa4a4431b83b10f52138c171871b218b01b44164bcd85722f340a6814f25fd2f3615c83551b4618343aa92910c6e1e9c271850b0e3643145e68a3ea18b083c10382130f422ddc95c91631dd6197488a85e322393f0692b8da300421d5437b8fc1218a50ac97e87190e2e17c48109162a857368c0108637285640c62719030a18b1bdc6d18021038e4314a15805b0286053ca2b8ceb06d550ae3ca86f70082368c0e580210eaa4a4431b87a70d62138c38d92b922c63bac79c85e7099d3f0692b8fc128552e365c68aaca857368c92488caa5fb1ea40e3935ea5e7368c92487550c6e138c38d92d580da08d27e0c02124ae1bdc3d889611b460ae40e390c51f824d7c6d192910d6223aa862c2b926be368c3aa86370aba3a748624fc198761bdc92b8da3038e0ae424f80210eaa4d7c94886370f4e1ac4271871b046607a43d8895f12d234544918b9f25664ae48b891630c7219747b880650016491c7e0830f0d8216840338c7f23be008c19a842b181530b67b88c2d130e303c84352b98fba47cc30552b38cae172c7315257804236ee3aa8dbaa2df2f3c71d874f0dbe09843ba512383b61b7a836c74f0ed641b45ba44f3813213ca83ec155031141ce9bb91a09c631aec27986b8905f20bc46a4d3ba05e1652480c31f077638c2421c5d70b211aae2b98ea88d0b04944808f8c8bfb137426f849c842f159c267402196ae1ec410b85fd16ae2d1c5aa8b4d00422cf437e86fb0d56210c5558919162a25844b3895f19922f3c68a8de715b62d4c3428b231a7625227bdd1c5090e353e5bc82f89a7715bc35884eb088211e42d086dd0c721d2c679c9e124411a162b7868492331c8c30887b11fca258461d8c850b020b143eb484396aa2d1c5ab834f1fca06948b746ab80422cf42fe8b55042e2d1c3918b4d142a274452a8b570df6127c57886ab15564f4c4c083931b1625844b3895f036e33246428bcf1a2a220c6f385790c1a184430a8617180a2c5441a8b99011e15bc469859308ae175c2de842b20fa2c8c2d086e104ce4042355c021167a17f45aa8217168e2d345ab86fb093e1bf40f786ab14ea06143d883371fca25844b3895f12d225ac0d28cc9179e345466288231bce2b6c48c8b2319e62c546078d3b011e210c8d04d3b942a29540f780f100ae07cc01e8ac3104e4f44265838d05120ff2679c7b112c2332464281850e460cdc4b588232412257c68a8b8912ce2f3c71d8c3b1fca069450a89d114aa184431a941b0b02303c8ea8dbd011e0e3431e82eb1cd20cf456149198f6225846648c85030a1c8c19b896b104648244b48923198a259c71d89d114aa127c2ce857312322c542de859720c2023c30680f123aa47d401e839720e5246619b87230c2218d4a0d8dbd106220d428d89111056190444cc03d02f51aae0108b3d042e2d1c2fe8b5516ae1bec37e83550f623f944b081a5199230ec6428de7274e1aaa400d13723c91aae58a861123aa0e3405acbcd05d500865ab87b10cd217f45aa8217168e) (ReplayFast.packedGroup 6 0x3c92560c0210ade466c89843ab80422fac3c0914f0fe204443b48ac10f6625841d591f1a0b24a028cdc57317463bac1ec8e6b22310eae0108beb0f0243bc088856f18a6180c093902d07562d045538aeb06561ec400f91f087570eac2d8914f233543be088860d21de1ec44b08c3b1e494a065538a4b141627145758943161d43be380878d03961e0401087f117d604448f28625047643bc3d88969198a47c40de904b28ca38749e8831106aa495e04792518d0a2c7a8f8c96b1046257c68a8b8912ce25846648bcf0fe21e048a7916315820edc5a48b1f181e47a2877c62523ca189c380802117463bac8a783b707b247c493681bd1c3a162c87751f18ade446428b823b15821ecc4b0895f12d633245c4882323d32d045a48aa71496282c4e28aeb166e2bfc55e925b1ad63af40ef8d4ca22f15cc97e931d1932458c3ae936aa0631d2c3ae8067001a491c7d1ccb912493c9e65c8af29b0f04a40068d869e4b2d045878bbf15fd37162b9865725fa32648b1875d195a4462352c5610c8e1a9495d85dd1932445c02d813d1d1136ee1ee87e29b5315bc32b92fd1932458c3ae8cad26f616f488c4cad8cae05bc0b583ab0c152fae0888ad48f2f2d244e28aeb166e2a34538898725691a165758b3714e22af4264c18500ad0eae98e927e822300843aa83ab0f1a04444dc802125aa1f8432d8f2720c904461d58737107a1e3c3c6802109920444323945c822300841d5878d09923a743aa872102221a143d88961190a1f8432d865d001a019480e945b0af11a161d5883d0992049401087550f1a4bf439b8721022215bc313922116fe182431c865d09d601b4032901d0d0a0cac47586f722b64482342c7b112be345497f44c9875600843aa878d25fa1c8408887e10c724e1c37b944d15a112c6969880e87571a143cb80210eaa1a143f992d5075615bc0e5869d09622dfc407864717d6419477684c90b212fae01087f30eaa1c044f982ab0f41203e2b7860525a21662258c0210fe61a743aa92d50c3e189c8f284b113e61bdc2ab9257081a1f9c1db933f26d11a161d5811100421d5440792fd17d61a1437b8cad08e61f8431c86470f6224944b688bb122e257401188eb03ca25d44b0895f12d20cac1c98cc919a2345449182c7180a47a46b59069035e419c8058b90995b1d5430f91e50c4a27cc15387a097d700841d58cad004230c4407c3ab0042203c5f58cad8cb619746d48473276d2fae40783ab0ade072c65681cb0756203c3d8862712ce2f3c2b78ad317d6232a6d4c65d0cb6495c8f24cada3a6510c302480f80420eac08887550d0a07bc37b880f0c72195c3ee87b112be34546568473124a24246678974995b47942f982312051203e3f8856f0eaa1da49108ff128b208ec118871b1b5213a41db83d707b601944ae8ac10f621b0480e80672232491c8f8896112ce257c4b58cad0726249445d88eb19922f3c5c48823197235ac75e83f504d2203a342c3ab02223eb47af868512c24794668847312da245c6e288ea93e730c432d85628d3b016c02e9030875700843aa83ab25fa27cc34e86f70f62257c68a8acb158e30c431c937e98631d543f043ab93e61a7437b80210f62257c68a8ac70756458c31c8657270111ce35884eb08e50eae01087dd13e60eac99749f3804226e434e86f7022200843aa89f30f62257c68a87e30eaa0f64a1549f38eaa1da43f887b112c2259c5e789f31e4a30c49288125205208cc8b1865b0cba00346dd4c318eaa1da43068ed1183e08cc8b1865b0cba00346184f258fe21da43ee94591b77516c618c8bb122e25bc4b6802303ca250a4f9c7550ed208c45ca87190e3613a410883d907b640740338065284622ec4b781e528b6250a34ec0210e021a743cb87550fe627cc9248d6d216a1f8a4f9c7550fe64b5485185571ada1f8c1db83cf18611e5e4dc80208d3b044434e8dc3152a21bc562469d82223eb44b08cd10f2e00843aa869d24a204946dd865b1e4a00846dd865d0cb63d7c3aa8fa30fba0e348148233001a407489089f311d540a638c87a907153e8e01087551b76196c32e87dd183e08cc006901d00ca448447581b510dd1a76010875525063b4434e8c991e4b0dfc3f1469d80421d54792805b09c64a4438d87a70f524ae434e4f258042017c0928dbb0fba17c4a1b87a91e4936ee010916306fe13a4977860a8f2f0084342875503920eb43cb8c990fc21f8c32e928120c91e5e0108dbb1b461a141d681c90f2e08bc9978d738cb61c5632e90648d0b00843aa8231172a1c6438d8211076e0f5c9b442118e2a458a088c0210eaa04442b782110f1a20f439b87350c4e39ec9678685010a41e481442118222072c1088d731cf7016497d4d738dee072c2b780211ae60174271862524a241ca6b9c05f054e514c3aa8d73049a2e544654d73837a4f4412e822f03da35cc1748fa31e8135ce0558043119608741698f228423072c08880210eaa1c04a249139274e374c02c82110fe64b5491182a921464bf40cc8557084e108c6b987b106220edc1e786c112be44845c48e7a9ba74b3c02f42118042044438081cb0f6225a44918967179e51243aa823b04224e246e987e119324dd29c4d3a72272127c2b787690b3251149bb863909d64ec44b6890d03ca257495a89089ba700846e9917122c64dd632e92578be2)) (q (ReplayFast.packedGroup 6 0x1e343bd8dcd0f1f3fc4a2c806b1d151dee3c6878f1b511a163ae83cf0fcd0b6e56c821181ca1ba401089f313b218e432d865d0cae1ec44af8d150422371434282db0ef63a6c7e042118dd208447e049899de6468405485ea8d0b008437486eb0f523acc74e86851311371601087dd1d65276607289f30042260c37486eb13b237146e68dd39ba60b6c3bd8f5b0fcd374e6e6802113061ba437586af1d663a740358989878e26226e6c02113061ba4375878d0fe60b6c3578eb300d60f644c44dc58042039437586e913e6260c4ec8c991b531e3467982da93b31d543998ff128b22c4c6d4806b248e019c36087b1124a27644664da98ae62e8c88c4d838e7e1d0c0928ec499e71abc0374b138d5a46e24f9c0211626039437486570c724e1a34ec6ad0eaa1ccc34e89f30e324f5c8518eed0469302e0b093b297d7070c8f29130962700848b180e5206a00845898ad4979b05041d84b138eaa1ccc4c34ac198a646840b592d0930f1ab496c87918e3220b436b4785873e4b9492a40e581ca00843c28791128f46145a8821184221e3474e421184661d741ec917904221c6a478d1850eba43e23c8c02122c60394010878507b20f6c745879119311e66274811120b62dfa3cbc4e919e51e4607287850f1a2d443c7d45912ad1e160728ad88757193c9694111907a46e2072c1111682008407287f3185a04441d5864717d60f1c3f987e70e962d2458f87b112ce2f3c3c28cb9151a1bdc57f43ab81ca00845f583c707561fcc61681110f6225a4491895f1a2a259c5e788e312c230ec66487f30ed22d2452589c5161e2c7c59b905927ca360ca0d858108a61bdc6078a8d130e1e1431c867522ce19ca3c2c40d0fce1a9455e470185761a12352c74b1bb90eae01080e50fe615bc616811116922c7c1d586470c3e3d143018aff20f21ec44b38bcf19721d2c96a87e7078e203a1d5c111004203943f98c2d163e2d042bd87690f6225846648de707561c0424f8ad5078e1a941cf92e516fa3b8c21187910f0a1e6415487e7179a374c3c0c5ff0a291a965a487b112c23324546898712be34544b38bcf191e27145258aa7257e0cbc0da868122e608243968b990096251c46a84570856303c3a886dc8757008407287f3022230b458f87b112ce2f3c5a486f715fe32e43a58ad5078e1f9c31c878083af291c03d8a3081cb00845f581d70c8e260c1d580e5185a04443b48b411692292c50589c515d62c3c58f87b1157a25844b3895f063e33245e78d152836303c3c78aff0dee1a94546860d03b24d5c370844d18151e3e2418cb908a6344c37082690ea24eb4397906283af075c37b849f01ca00841d58c2d02221da43c7863916251e3e0eb86f7093e039401087b117d604444c190ee83af039401083ab0f62257c68a896711c630b40888d8281cb03941d58beb004215bc0eb86470c3e31747a293e70c06049c0928701032e1a9c3c787830a021f9c825805f06fa06f46e6468587ae489c8ae4285818e1c2a0ebc021075603946168beb02221da45a08b491496282c4e28aeb166e2c7c3d8896112ce25a46648bcf198a248c6f38685093e1bdc9d38a8d0f2e435c53889870c7a18ec0c282850c1a185430b91a11732023c5ba80eb03ae167c3704285830a2584664898712d6208c4b4892323ea19ec2a688ef11e2132c5cc828521b51a1658f856f0e0244c48f28625037a0e94a328e1d27a20c441aa808f0d09039601081110ed22b0407286390c8e3d7a3cac00d11d503965608021075604443b480e50dee3eb44b087950d4a1834940498387ae458a3cac0e50dee2b040888fad12c21da48f840e5958204443b4870103de1e543348b41154e2c3c57f87b11306114c4b08967036e4d5c66488e301ca344a6c1cb4116922cdc5878aff163e4be424184531f2219ac9ab479580420eac3ca8c2d8cae445c6e24ac1822200841d58c2d0dee36a42bd8fad12c2257c68a849f158218e46c14ac1985a1bdc0108beb02222b043ad837f22c530b6010856f022230b4323861f0c0641e45538aeb072651ba616c021075636a40888c2d0c72266a616c021075636a43cacbeb02221ec44b5882312be2e244b38bcf12c233245a08b49154e2bac59b8aff163e32e4195874b003e1f9c8a783b70f0218ec8f443ab97d604443b480210fe20eac31c86571e9a1e544cd849f0dee2c4e3d889691246257c68a8967179e258461d8cc916822d245758b37161e2a3458f905928360cd461685808f2b0ae401087dd0cae197432d878d03961e543f8856f0f5a1acc21f800d03a644c428a86f71ba6412c1168b1283a717cc0e94f4d80420eac31c87f102221da47a68f5f8f6225844b4892327622a9c50589c515d62c3c82c89429e9b00841d586570c7204442bd87b112c2257c68a8781093e1bdc6c1cf5f19922d045538a4b138a2a3458f92bf130e456c0da8e270e5a360a792cbd30dc11e069a5895e875700843c087f117d604448a783ab093e1bdc7928f4d0f6243be4b38bcf16822d245258a0b138a2bac5878a8d157a41649ab831f25e53d3615c86f70f02453c3c681cb0fe215bc3d893a712d20dac7a68cc521de495c4ff50efa29e2e8c06a931c9e4b00840888beb0f020eac37b8ac1a29e17ee5538aeb072617ea1d5c02117d61e043c681cb0fe2044487783ab15821ec44b08c3b20b2) (q (ReplayFast.packedGroup 6 0x1f943f083cf07a24d3a994d46b25a54c4e3f7840ca5ff07e497dcad51a3a2b6a6aac0ab06b217646aa52f98b7e4b126f8cdf1126d242e6a580c1064251dc4854f758bbe3dd2979c7f70de61bd4022835f032a177c08c86a9223a05bc9f452ed832a177c08c911d02de108267dc45305ca0b8c04781a519f54b162b992c50b654b4e1a082b70f5a014c358802ea59f061407852c98b8a15cc61092c58b6240b487d52c180e6016c31084dd28f543e63f090f90fc94afe93d92d4a5034a042cb50f9a1f2294287dc60321f6182a95ac0c106420be2959c58109e7028427941f983f22b62948cad714f6367c5625281a5a2182a92ac53109dd489e58f8bc114e1484e59b818514e147c60e0935ca3d31abc72251b994a21f928d5caeb063e2af2264cacf158a2ab456584c914bd466e2c08ac8a2e701cc989516987ba1fa28b1c07309ca04a4305513584ae050402f50ef95a62b5c53d8ac5052243ba851c5430a3e19ca7d7cab31526348452e44ff89f613fa7adc33f01ad07e60fc8ad4995f14c43b14b8d8a6a14c4220806e90ff1fd4206486b8b8e03523c7c68f0c051e3643581888d9b1fd479441f980422e343b0878f03f21ab407286cd0e061e3481a9065258621fa091cd2f0e0e188c091487f90fe1cec7de824b17672e540354b8d80421e3c0fc90350fd23d6c311932e8f1b1d7c2748fc125061e324c3c75f195d21fe9418faf0c051b36010878f03f240d45c686f12506474c0728bb310fe1b343b093ee8247048c30346cd80421e3c0fc9035171a1bc494191d301ca2ecc43f8497226a428c3f489870d9a01ac7ad812f130e1ce48b1921326a5459e3b09064a2c71ec44b388e303ae25ac411895f1a2a38ec4b08c3b076e261c39089a113d22b4c56b8ac715922b2c8329385152a2b148b28e2d04be057428d832b1d862e6a89ad28323a615cc882c02f0b7121fe8e9903500e601d428b875f279e13a43c887ab0ae61f84303947b0fd21c8436684990fea04bc1db887f0a7214ec3d8896112ce257c4b58c3b1c76345441189a113d22b4c56b8a29158e2b245659385152a2b143bc8e2d22ca05741958ec305122e6a5d9d035210a2ecc38150f98a6a44123c7cad521f207e43c780210ec21d7c83292c300d6445e8e98d879b46361a87cc02103f240d43c7875f0ec2419486b806aa1df29ec5048aaca1af15bc6c3873b1f7a092c5ca4d8789d6474c9e69248976715bc5c691e51d8a468430184e30c612e360df8fbc8f1f2b5401081f901ca3d346c390d70de21e3c3d8896912462ecc9ed83e927da43445c689e915a62b5c5148acb1ff23c225d9c0e521ae07e437880211e9a201c3f383b7171b2b4c53d916917191e3e2b9878f092635645d950d795aa00840fc903501ca1c0c7c8878f093627ac85192328f231ab43c850a38fc21fa41e8840b080e261c02886cd26511e3e01085730fc21e3c4034f918d5a01d42748fc1046a1c7a6c3c02101ca48cc7c881f9004240d46c387e8a0c728a48d7505b8c4e47946978fbd04961c626c3c56f15820f441e786270c4a3d6c6c34ff19e1232e23c7ceeb0f1e32b41e7931d22313e4601081f9206a01cc40786271f221fa27e0c4e913c13e4656a8f5b9a5e261a7a6d2c90fd13bb67de8ad487630ec43f244c189d2281216dc3d120c907e601080e50df60b6c3f287e1076209fc3a583b7098241941e883df0f62259c7768bcf03f22b4c36f86dd14522b2c5568489090e2f4a260c75f15a90ec613f8573195a4c745f3910500150b6e5698ad500420b6c26083b10f61374e3608b6500c9272e9f180cd056e46aa1d8c96112ce33245e78ad10ec21d2c6f386dd08f227ac9f7424d939609341d844c18042374c3fa84c105b603943f48f4d1eb61ec27afc16502de04627adc7e912be34545c48967179e258466483b728462b444d08a2915922b146c88acb0d72303c2269047155a49ac9a24f4d876e039437d80210ae64b1498c8cad263a02dc00583dd1dda4acc96e4eed92be2e245628e0715593b9689a88ea9d67090c8d74e9b869e4d0a6e9c0e5100e13046e6c7b112c20fa46648c3b190a2b444d08ad714522b3c56493db1fca2464a0d858127322ee612189f3826e46ba4ecc4e31771130656a80e50df627642e78c5d0c3e27cc0b084c093e7187c25849d98042039437e86fb05b6201c4f989d915a5301e152841c93b327643f4876120ca301c6e2d1d300d5301e3f4876120ca4794152823b0c1a054c3a583e90ade07bc3d8896112ce257c6428e3b179e34549cc838d1b8a301c39086df15ae28a45658aad03be1dd49e28ee4980f18344b08c8527320e3466491e5054a15bc0e58c070e2609740d28ad719562b42603c967179e1d2c03586b1180d37161a1841d02c2182c6d4c4eb00d527ce40383cf07a2102c203800d143e23ac016800f25da3f924ecc56f0b7a4b144c1d3191cc51e3e1e78cad00150b6e16d8ad48f1b15540398539258251ec25c813d0d450b6e03980e500421d7c27482db0f1a1e3c50287490f4e2dfc4c187f51b45260e01080e50df6201c2aa9383128f123c019478f80b6144ca3d478d89d200843af87170ef71ac403742db89d20084039856f16fe182c108c62702510396010821105b6251c01080e505b6084437589830ef61e346e987330f1d1e36072821100420b6c64c877b8042) (ReplayFast.packedGroup 6 0x44f47f78636a26f2b2c562818515ae36444f48a2913421844060831d23ae4e648898397226e247c33d86750a86151c31e88311ea643648b788aca26f2b2c0608a291342386c47c88ab120a1ae48cd82f905ee369c1709136a3af2b2c0608a29134225dc4bd8e1b11f222ac48289230d72466c17c82f71d62369c89bc44d0126475a89ad2fb226a4344564913706c20d349aa5137958a28ec54a5135a1a24bec0fc8ac915a236445628a95225645545638f0314bd435e2b985c9223205ac0b7927f0c153e4668e8ad49d2b39b417282e725ce44d2741c2b70c0a1eb4736927905ca4fec0de8bcc9cdb04fc0584e4995e229d48aa8aaa9c8b120c2a48e6c9bf72a6c5518c75153132b618a8c4298ab2e044a7877697ef2aac5818e951521193e5818b1521ba2cf22b2d20d1c8107e60fc8ad287571ab472241f9875640d40fc8ad5098f435c46541f9a5fe07e41d58adb098e193c56a81f90dda32b48c487ed0fc209fc3a586ef0ebe2b1c8328e4902ca177c2b2464f95aa1fb43f0918907be09fc9a744c7a5fe07e41d586ed15b632b432784c70dde2b5456b8a95265e2b244d08a29159627a453d8aad158e2b3c9de93db158a26f418a81d9089e111414883931fba026405089b7076e0ee480887e9101a45d43a58bf71b9526de4db8ebc8c9f07e456d9313098e0eac54a8ac9159e2b1456a881b0c9e28ee8aa8a5e90371f943f08c4f07be4d3a327c1f90f761bbc1a6864f0ec21f6c3af8e67019a4f8a327c1f9069a1bbc37680450fd23e441ee83df00164b2a258d3dd09590eae26392ff03f20eac56d8dfb1d050eae56892ff098e07e41d586f926aa07e497f84c707561be456d8ad70e464c4c53d8a95158a0c9c97143ab95a244dc0fc8a3b15b6131c1d58acb0e4631545568ac7152a2b3c2a49231158a0c4c258874b1c1912c61c9856f0fc21fa43dd84b10c1a193c8ea8597103625da258d2e1096148c69978ad4875744dc0fc8a3b15b62b2c3918c55158e2b3c2a483ab1c1b383465c43ab8ade1d2c3f087e915aa1eec1ee83df20ca0eac274928097a3258c5e88cb8a26f4bfc56b4c558ade187c8de84b120f240ca51dc4c725fe07e456d8c5514763a0e7418cad8ae632b40fc4a3b898e315497f8a3b03f23a0e37c935494772b4456d81f925fe2b5c3918acb15922b1c22993bd1d061d2c51d4c5595b607e426392ff262637ec62a91890fda0edc3f091370df22b4456b872314f62b149808a94a26f4ca45684dfb83f215cc6fd90938b923bba731c4911cc537ee2b981f91bf64b143dd87e5189e30941ef911898ab424c56886f915ae1c8c9ed8a7b158a315454a509395a22b2456b8723159e44ac5634eed8ae61814301902d26451e465888b4318ea2c02366c27b03d91b1e2898748898f07e4366856f098e40d43c886c70d9a4794263903503863bb23c8d2ff098e1b3481a8e7b15aa40d469787908d8f164456087bb0fc9131e97f86cd098e1b1c0fc86f906ae424c89b8ad4a12715bc849513783f215bc98e86f91cf643e636188ca8d8f131c3668ad503f20d5c37c856f25fe1b1c849d079260e072c30184610e92163c89b46c783f21be497c856f1cf62524361c9eb22c6126a263c6c30d9a07e497f86ff0d8e4c742638ad49a871f943f0917314a1131e6a184430396117426387211aaa25d447588cd121a259435c8321018207648d889289a8715bc2ea91bd274e16440208625042e4cfc4f587e908f21d2c6a18ad715a21b743918dd92125085e019806f042d1b1e3668ad525fe1bfc99592ff03f21bfc2ea93a70ade165c2c891e5237a25243588f23267e13ac9b182d305ae182c12a87c71dc6107440246c38d9a15bc0fc8341056e43e481a86ef1cf61b0c91891e500be3f442c885d900a600bc26f94048d871b1c361939ea1f30adc0fc86cd0ade4bfc87c87ad268a1d040e58e7b0d664d2e15b87ad22c610fc93190fb19214d1615b8f2325eb00bc0188c02a1f343e45a951bd8ade187c2e88590a1f30adc79189488d9b1b3456a4dfb83f24b143dd90f88d9b4bd456d81f91bf61bbc3769035268a4b248c487ed0fc21d843af849b13d64d1c8c483b7237a1b344b2924722423afc492890b8906076448553459bf64bd456d81f90dda4d142b992c5222e1734019806b01aa357a9a2cadb25fe37ec97a93450e9607e43778ad70dda4cbc5658acf14f62ab45638ac5090607645f7c54905222fbc371534583f21bb481a87e10fd23e443dd849b13d601b49b952f583f237ec377834115aa0adc3568e55252315dc97a509392a64a42724cacb14f62ab452f848303b2352c72486e28f231ab436b93630386424c274806d0eca1e426fdcdfb15b64c762b981f925fe4c7437c8cada58a1eec3f290f90fc232b4612827f22314c762b981f925fe1bfc2e4931d0b624d0e248802ea237114c5814dfb95a237ec0fc92ff22361be456d87ed0fc24ca63a58ad70e462b245658dd5158d446e6fd92ff03f21bfc2ed8adb0fda446c66d87e10e962b5c6c88a7b158a3f245564dfb95aa4bfc0fc8dfb0df22b245638ad108a64ef289dcb2116322bd489d8b049bf74bfc0fc89a115ae29ec56d89e915a2364456793db26522ab40ec932f158a0c6c69f88ab1bb237743a58dfb0fd134fe18d82911182254c4bb8d3f1b3e39048ea91130e9e0e5c7a9532f8fde))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d1601f9352a2b70c9c8ad49cba476272a999c73326893f6e19a8fdaa527196499950c980fa4322869c3a721a539a617b80c7018a4a4a00cc0191cd1421e7b89086a4131cbc9044f078d5e3c1a6adc00d1ab537861a98de092731ff449c4beb8ade2faa95bc3db256d4d4e2eb939a976f1ab45db49b7862626da10bc02d042d272e1aa89caa69f0164a2e480387b6200a9a2c6ad27ad08563478214a0c7268483152f3a5e6222a8ecc3c323b1284e15c8a12a50f01c49cb50c9802643226efd05d250d34263fc8dde9437197c50d46138c263422772c00d1dc9416e356905a8f33196c3cc51ed878647b25bdd2ef16f5347e02e8d1ea4d315dc9345259a4b2045287fc65721fd46fe1eb91be9ddf1eac7774f5980b23d62813c56d204d4cfe1529470a63315dc98c4eb58f4e3ad261fc5bb187d4cbe99f91d2982b05cc60a532b8ada3df293bc59d24ed434e15b90d2939b1fd44e64b7387d22dca521c64314851a163f986849e8f0ae448b416182c23d1a4d1c4311345013612d804ca6532e644188b7522462022517c35b145d4c7669086730cf618f40c35301a0d6116203fc07d00fe0ff297fc0a10c263f7297dc63d02fa19d2891c74f22454b9e3a781d50dbd4b863a68b74885b212c21685a10c761362961c1df0dbd48c6398886e96271ccc58951e98fd20c243ae875b27e13e1e1b08f029c231eac2bb830b806200bc1854d598b6638442dc4123962a2d545a38b23169a2cf47228b0280ab048c7c3812300aa15cc6ac8ad4a1af1f843f28c990eba435a8ebc57321253c1e3688f07088140f60e0822704460a7c0f64e47991229aa5e4c4971abd2c1628386d092e32f24582408392ee25c447c8b8123be11e40414d438fde1f12205c40b0449293604f83171499048e0918ada921717847234123a462048a352c7f900920aac25f87a4889f177c741412380aa113c352812315b5206e5748ae1155e298456e890b14f90b462ef83590f99048e0fc91890fda1f84177827f02460b441f046a595b6113c3f680550d4a048c40d8ad4905b1a9ca098606824707e43f687c30bb646243f0827f1a860f8435681230da21b4c990882c8d4b113c35280549f231ab439986d10da64c8481e46a58d4a2b6a741c3610f992f364eb8b9496e73f1c18e8a5a8d4b1fdc8c48d1d17ca32643ae86a514770f7c83246a587c205ac9618e82889f2b4c56d86a500aa07e45b99117089e0d0415b87c90bca3e443d386ad1e6a28ec968935105ca070c5e64f91856e39548a69290889f07e402a86a516e6445c56489a114522b3c9ed8acb158a2a545638ad7090615249de8ad50886113c35686d10e4215e44bb897912f6397c71d8923095a35dc33d8e411f21445e75687eb1ed217925b9c6a500aa07e45b98acf158a2b1c556858715ae152456a93bd0d5a110c36a86d1034a07043908a7b063639048778fef911e256a2c3cead0fd6161a7c8c28f21912dce352805503f22b1454a8aad07262b5468e86ad277a110c36a86d1034a1c840ff8b7328413aa69d2882d905a1c72352c6a515b528ee7f786048d4b01547c886a514763a561ac905c947751ac02a8a3b1ab3445c4654a3b83f2015474a8d591a86475c3df8fe725911a965648ac5159e015454a86a500f228ea352cac5152a0e4c5678ac91f222b5c02a81f9155a3564189915514be41742f08361259229ec01a829103b208044db8885076e2fd435287e89d2b0d0415b905d1d2a3aa48f492818d5a39526accd590f4e31142b3852b25014b2626a84d721e614d4940d1730fd1475e0fc8f3523d23a543d4812900b601640a1874523ae180a8f4c6050c16368c2828637227a1d140a682e50f52475e98886d09e6b01cc93d87e902d63cd4302860b1b4614143a284ef0d5e1b42850c36120b90b463f587e503f21f145f2875b1a3a4b0c0b58f350c0a182c28284ef0d5e1eb416886d49d071814305850523d213ba02ace8300aa3e1e2b98e090b8a3e1c2d94a438ae617142d98a431c113e1e56d8a438fda290a445c7fb0bbe3e1a02acad11592015474181f915a6364456d8acb0fda1f843a58dd5158e176c56d86938fda1f0a177c3410f89085634982ef09ad015674187f723ae2b2402a8ddf06a60d741af8ad1152a29ec52f8011158d01568eb8e830fee07e402a85730b8a16cc964856111161aa4350814902c6065a02ace8323ae2b243fb81f9042a0d041a5834d15a22a5453d8a5f0022015456342159d06475c564831103f22b445628aad042a177c1ac836111162a5453d90a1158d08565628acb15a61fdc0fc8a5f25022b1c2ed8561042a1aa48c48be5193205943ae9064a503114c241880b1a9629ec4818357187634e454a488b8fee158444586a1021a440c177c4d5085e0bba10ac7f70ac21aa435081492506065c0398071042a1e943d187370ecd475e74181f923ad49fe06081d91c1d475e3fb87c492730aac11391cd1dfe109c12c8938a26b0aac11281ed04fa09ec3d1869b08493f1e189831714c13a0e56d923115a62b4456792fb226a3a0c1a08ac906b23f9c0fc91d70ae634f46ac8fc7158e364489551d79592297c89b8aac9d072b4486881f90f924bec74185cd0bc22b24569861122762b5c7228ac69d072b4c564913503f24bec6c88a5f22562b1c6f19137155a0adc7548e831d2a3fbe3058da30a0a) (ReplayFast.packedGroup 6 0x18f431d83931bb2227c4fa8a35135a4eac5328f2715020c9c1488d9f1c86254433693b3990a15e2793d0a11e4d4eae9d58393065206147218cdf1c51390e3ba8e4307f9380e728834b0d552f4e2a386150ce6380c2bc487ba7122b7c1c98dd9161232e4579887b1502367c4ad88230dbe4efc03c83f290f737645848cb917a621ec0c186170cea2474642857927131c8458786ad1f0e261c9c38e5697a737644828a35135a2f544a78b810dbe168c6078487039a02dc5e9938890f70e4c43d93ad8e524eae2a386150ee63b2e765857890f707bc579885d146a26b435a8b99107220a443d803d27562acc15d83d700f20d2c532830906520614a0753ab9bb2227c0ff8dcb03754ea658890df16294e266ca8ab2a1bf0b343f58c9923e6395c67cc65d0fc9311e63c8c4719f138c6a0c8b989b2b0aec6ca4a47a1be37ba043c18525f63d4c04e80870b01281e1448774895700ac01380291c1d05fe25587af010605fc5558aa71f0e3164441d387203905fe255888309561ebc041817f1682271e62c898ba70e3e1c3ca497187b20f6c3ca417f895625c43d7808302fe281c5238b3515d24ea45a583930e461f5c4bb88f9113e477c4c5858108a613cc57e81ff0bc22aec1a687c90df2271a0bfc17f0e4638c44bb90d10c2215e45758c59270e3e1c032538780e219744e4806aa2770f641ed80649c631c8c70d88f919561ae47188ae513da28b430892b29c632e7c3918e1b1bde4554718913b1506299c8f5c5e118331be460c4e318c22241447c8e1b0b0240e45d6908b1c6105fe5908b3915da4fdc1c9817f12ee1f5c5a78c5923d63e1c77251eb80e2197400789c989d6086a0bfc393149e283c4e48e1b11f2222444f89051bb2477c8aa8f630b0240e45d6844d08a629cc8f58b01069a178415d83d706121f2405b86f90b460b84547863d064e05fa4b8c7af01062b7c5858b1107262c3c62c897112ee47543068f871cae19748e9896e9f0f1d84119806d0d6213ac38f4971961e1c8c70d89051bb2438435c8a81088625c262cc65b22e213a43af92ef25e2182c6d186c706fa1c6a4b8cb0d0f5e020c8f989710fd21d2c36e847913d625ba4b8c6390cba207c62c86f915663e1c4b851f387b247ca441cb3d162a285452a8af1168e2d5430883930e461f5c4bb8e1b11f2220c9598caa9c630e4c39191d5195638c44be82c3104601fa8f5cabf149e13cc0ff51279b461b1a628c2bb0612314418744aba24e12ac5554f039ce6245a255d127095539ce35891ea89571da45a68b1516462cf45788b470c22455453a938715860d347818b030906114c5df8e7317ee23d447d81a50dea2fd44718cef0956073401a82229e071bcc7815387962a2cf41c9861114aa28544e88b2306263f7497f9387123e25dc97d87d722264e2439688310c76132c0ef83b91d7a22a46688731058d4e265d5867309f2421c28e85191c3d4e1e58a8b3d0c223f7452a8a1511f2227c95284f3058d449e3d78083059a1fac64c93890c721974893901d00ce395c92388eb28b62eac9c3861321550446274945502214e7e03881270c0a182c7688da3071236a411b53898fd60b343f28d1d07b62d829c0c5db0dda1f32955c5df2239451e9cf8054a1c71bbc871503f83823936113822304de07b2041c08315b1294e356903e8107294c0414dc195862a4453a93ab03b20c840608dc094af196c32e87ef1c9a295c80e5137a5562d52529cadb27020152142c519210d020e5698083152a0a1456d80550cb6197483283dd24764bac9698ad4937b196c32e93a120c90a1656d914715ae2ab45628acb00aa18e432d865d20ca097c5298a7b050a2b449ed89bd159d0a165658acf145226844f493db1a7e386c47c89051956466c2d185a10352022c1424a53958a2b3c56b8acb14a64f6c4dec9bd1b6a3a5452f4a5395ae2b2c5648ad114a62b1c65985e1226e297a8a3caad15962b245678ac500aa18e49ed8db514be2b6c31c865b0cba1fac83291470eba09c43099389158e2eac5684edf86ae3b7a62cc6f918b20d2c3e487dd27c617840f380d706194e861ee91468107020c56c535386ba1be43e64e838dea3a0a041d35301064e7e3238adaa7371be43e153978bb61584024804121f924e61ae893900914dd61509374a7131b9c7ef8ea38f463a8c3ce538780ca51d48aa8ebe81072b4c9a9808315b64e0632e865b20ca1fbc1e79380a70b0f3c52b53818fc61d8456a51cf86be17848e7537f879e451e3f5875d0fc5020e0419352a1570034492503b86522972815c3611dad316637c90aa8c271bcc2f08eac8107451c5658ad515b62b249ed8acf0c722b14309839326fe1ab456b89bd18b2297c03c8aad0dda178415f865b0cba419412f8fdf20ba1f64188836114f6227414881d90ace26dc1dd808328421c8481d408395ae29ec56283931fba026451489a113d225dc04188f91112227c3a690ef071e40aa9bfca2913d23644568939912ee386c47c8bad1c614dce2868566a28f2b2c5648ac527b62b6c567863918b2297c1c9865b0cba1fac832875d0fc609c41ee8aad15aa0c4c8a3937315a1451e5d58ac70de63c2c3ce914714f54dd637a879ca6e73f7c34e536b8c4634ba9b4c80910d2233c98e84f50a921162887c727221d4d4e02a8ad8a10f00548434d3f8e4634fa95bc4e5256d)) (q (ReplayFast.packedGroup 6 0x2aaa1f9c3930da61b4422181a523be31040ff40bb82fe02fc02389530f5e020c05d83f321122e0c2418c79207232e449e88e5109601ec848908b199e455431d863d0b0640da1f9c4830f5e020c1b083f320561fac6f2848318f240e44098cb9126e24f449f8cd111ca212c458807b2122422c667847f0c76160c9fb858107261b92409d03918f2120c65c893d11ca212c03d90912116333c2d2863b0c7a02dc7b485838a92160a1f9cb832072295450a8483093e0fcc5618313197224dc49e893f19a2239442588b12122333c23f863b04161da41c986111fba1b9639881fe8417295450a89d116aa38a410543f386c21ebc04182bb1c22047e6458b5281771ebc041817f017e011c48f897701760fcc08f460f85760c1a2c1ce290eed0fce85083010af21c8457f86ad1f0e261c0d8d387215502ee84486b50362240c4838c3b179e4ea48aa89db017506c60d888f511fe2fd445293ab27520e4c30892fb0dbe303c6448991143229745bc831322f906c637791550c22477c2bc84430e42396c53840bba75631e481b8a5d275a18448ef8dcb175a0022023c0bf02fe23e44828dd9008e2bc49d58ae5152e28b44f689a5279218442218d21175a298405d8a7d1f4641ec576880910d2233c0d88483199e1b8c31d8d5c83632eb49d590390d6a4f5c980854712b2248c98e40bba14232e456e40478dca011c555408d960601e45614047808e012e3d78b9f0105011e6ec80bf07e61b940bf886519721ad405d9089120a422c47c8c79207237649d58e5f111202349e680470d920c9c148907b0c1e012c0d88b970b0506c64138831007606c4101404b9bb2227c35a93ab08b223541c7804a8d93075c03c8a24808f37649e6907b05220c9c482908b11f231e444486b50afe2eb49d593d7174a2024409804702fa209c42b803b0192080417086c8811b241484588f918f240e445586b508fe20bc307808d0b0602645488a55271120be8448905211623e463c8dd90afe2eb49d593d7008e4e2454840bb920a422c47c8c791bb2217404f8329030a348466c8d3901e2183c05d93ab105e26a4548482f905e41ec00448659bb232e40bf80bf0dca490c08fd0a1160502366ec8dcb275615f422c8009119e03140468865023d490e0f78dd910ba23e435a8a75013e0ca40c28d211a7203c430793ab197220be01e882f08b11b961f980bf02fe1ebc04186e511f22a848ef86110b0226644f18dd91cbe1ad49d5924314ee41ec9e28a5b277a376403c93fea78b06140498ba51e67120c7994ba59012233c00493010a8e2e944ac52439bb223e455093ab0c22160492190a1277b32e454c524383de26644f18dd914b6061404993a9152632e46ec885d16e6372c0608809248603ba372c3f30f5e020c0bf80bf0dca2e7a8bfc721166e1ab47c38987270e51d2372c8f90c222eb4482908b23be455463f87af0106376472f86b522fe4eb49d593c527ae127c241807b0dca1b8c9de81cd069a2dda9ebc6b5001241ec6e593cd94fe01e453c53c59bb24eac52c907b197200229d5c4870db945fe47c8bad0f5e020c72f93ab06c242840eb917f277a0aec1eb8e1106120dcc72853bd9bb232e455853ab9bb223e450c917f1f5e4ea61a58d3316ed45fe6ec8905115611fc36e86df181e121c5bc503794e60b343f58c991c863afa7b4cca1157d1b9648285a10c7616940ae88f9175a31e46ec8b790dc90fce3d78083173e02fc1f9817f11f2477c2218b5316aa26b63738a5290f71b9c8bf43f38f5e020c723817f10f6376405f83f3135a2ce437387eb1ed240dc36f49ad91f231fc6ec88f90c22477c5d684431f46293c5479389157e01e44d653899bb241ec45581d908fe1b8c75e83b90e153e8e37386131f321abc7d143f382fe227c05f938911f245548ef8a7308861b9c1f9487b90f605fc05f8b3d0dde23e48ef844316a6294c5aa538994d60e4c644517f8886294c5a95089a2aa29d243dc0bf02fe1ebc041887b1c8f2aa416687eb19324074721c65d1a8f0f6c3f2487b9bb221ec850902b0fd626b695486dc90f7227c1c98e470dde23e48aa91df14e6110c1f9ca5314e102fe0bf87af01062c3456f8a9b275202fc460891f12a625dc1f9874d161e2c5435693890af22c2430a8617072626b443d8a81064e0a448bf8e4090f7428443d49ad961227d451a89ad15e631246bb8e2902fa256e31e867890f727d451a89ad14ca380c19481851db22acc1fe83bb1c510fce56f93a907e62a046cf938916290fce58a938916120fcc5328773214231221f9c18515360ca44fa89ad271215e45ea925b0eea1dcc30b8b0f076e0a247a98f8722e2054c72b40bf8f5e020c0bf93a91536222444f88ab1cbe241443d87af01062c3458a93890e9a1d3c6a38adf15020a44193839316122c3405f83f315e635dc4a8895b103e321441185790cda0ff21f9c0df15020c9c4fa8a35093e01e455983f308fe422410040bf95be2a041488327072627d44d68a65277e22fc4618c851c7615e466f87790cd6168c1c780bf1ea5351e3d780830dde2c3458a8b0f1f0e1ab43b48adf1a8e0d848508af31892120c2568035247e07b47088e509a8f1d2c53283291c062acc6a391971781351e5328ab31e9e1b6c6a3487b82fe1ebc0418b0d162a2b7c9d48a9b2712390c43d4f278c2e18547144e439612) (ReplayFast.packedGroup 6 0x20c00a82b910aa264449382e305d20d6473683891c1608c411983e510ca01aa4cec9d900bd249e1d2892693231ebc04182b91322071ca0f825904ae4dc41c14991837a249e43289488e931d243638be090cb13ac2bb88650e921b1c28891d320663cfc33348658aee13ac6f49359274a4dbc69e48559ce64bd22c3c7af0106005415c885510ca1b9c2c3892712b2261e44788830e7a3b22493c7eb0dce3ab473989ad0eaa4a5c9994865924e1ebc041801510aa21944acc6af128124f67c58672924f1ebc041801510aa219415c931b0f59227665487d690cb0ae43568f87019202346458e730f9621940078fcb25de257403588cd113a0a4418d81d90dda40d4492880b1d7e0d64372939309c61b5c4938716913b0ae464586ad0f9639cc0078fcb12ba2334148831b03b22274486887b018218e449e81fb034a1b4c773873b1a5e412c9af8125171524f68d88884913b0ae435687cb119a0a443728e95113a3b9c49289278e9606944338fef03f521963568864919f18446da488f80b2070c4e94883a096017c0928a1290f715dc7e5890d12da516c6da486586820ae43e592911ca1215642a8b5290af3fd43e24855802a1ebc04182b912b1212e66082fa8dcb0d6437248458d5a1ce4271929f09b650523e5c6ef06ae4532372c2b9209641d417281c3014e017a0bfc6ed0f9502fe36b81cb0da500563d7808302fe005405f86c9810e2c7a337c2cd0fd632647219246810f1ab47c3820b07b6491c32d898709d21d7c3f0873b010d0fe658f820b9f0e45c40edd387248d02fe591801582fe1ebc0418015169a2d24046c6ad1f0e02041ed80670cb61d7c7e084e90fc21c7c90d92b881033e1c8b88047a70e019a00ac7af01062e7c3d7808302fe076c3d7808302fe011c3a580bf011a0054723839304160fe404086390c7618f45f28a4f141e01fa1fcc26504d609a44db4081872618441898fdd0e960fe444f88ab120a07fc23f908b0b421b6c17a83b70fc602043f5891d149e1cc21fcc74b123e4bec339853b07f20202105c20b0cb619742c182cd1f0e2d3a2c1ca1f001a002c36092951ce10fe65058a0f0fd64cca105cbe5229e2afa040cf710ce6147403fd0010ea100563d780830e961ad41058015154e1ab47c3807d0cb638f203ecf870fd21f841ed901d1f8213a404340158e9a1d3c308874b07260c4c97f8fdd002a08f447c88ab120a0fe4040807d00fe41bc33d43f9a11611fc8ef83930c220c4c7ee8099002a4bfc42088d307f218e43f483b71d7a07747f6872b1d86267c2bc43f98c223724713845909fa2f4a11ec3930e9e230448f897700fe15e43b6876b0e561ca41fa8673173212ac808420b8f5e020c1058aa715260aec781420b8e9a1d3c308874b041623e472f890523be45545d6908b0886160c11e83f90b461ab431c914f1579160e3648a1887f3082c482908b11f21d343a7874b047a168c2d286390906453c7d78ab10dda42847cc423d872639dc0be92fb02b624744938c8510460fe42bc420b8e9a1d3c3a5891f12ee4bec2bc876b0e561ca433d8673095601f40c1863916ea453c4ce8b98811b02fc3d7808302fe011c0468aab16aa1b9c4c8820b12ee23e443d91de841718442bc8721119d02363b4874f0e9a2d4c4028aab13a2285452a86ad0726082c47c889f115640e48ef8443011a07fc23f81a516ea1b5437686ef16062a448b29174811b455453a86112072295450a89d1011a37248b2902b0c7a4ed4548420b8c220e4c52a8a1513a2247c4bb92fb132215e45ba83130e561ca497f8b98808f05fc3d78083008e076e57880c915d5073e16687eb193244ec67c806481931ab4025913b0cb61d7c7e084e90fc2021e38f92ef2571012e7c39171270e0192023c047009501ee8758236808f1ebc041817f0416021c023895300f629dc7238d9f154e1c843568f87130e220a03dc04712ee254c48f88c1017e073c03d83130726184403f92ff25f63f7400a84ab1c4632e431d8937187633448b281ff0b061cc203dc4830c2215e497d84ab1c4632e48aa863b126e24f461d88e5109631e481c916523be2eb42c0807b0b4a160c22280c90e62215442b8b99101a20dc11e81db1089073e0bf8087008e02fc337831312ee254c48f88c1072618442bc807f1fba4bec39084ab10ca073c6ee893719a21b92432ca7f151a1bb4432481386c61f12337c17f0416021c0238953123e230405f87af0106184497d91550cde073c81b881300f2184c55f481395622c043739116839f45543088393275a2f540e7466fa79a29620e7d04f09560c9c14892ff1fba1ddc1fe8015013219bc7a98b991062387c9738829090e24fc01d8809111e073a105caab02fe021c05f804712ee254c48f87af0106204c24f8483152226441c986110af20c9c0ec92fb0e421b8c97f8b53126e1ab47118c3b07e618ec8b286e70415264656182bb16a625668618c8a902702fc023897702fe204c308857916061c8437688cf96a6219635683f29027023484440bb87263e3a043c0bf008e254c48f87af010602ec51089e31332021c54c8aab1c8e152430887730cf64bec6ed8729030618ec2c14087817626644f180bf008e25dc48f88c102fe1ebc04188131c8e428452d8611154e0614356867b1c062a4c5b9882f010e1cac888482f87720a241fd48138176))) (q (q (ReplayFast.packedGroup 6 0xe7c35283c706022116a0f83828d4b2c54107801506a61ebc04182b9073e0b9403b87f923da3c040bf86a5108a0e2473691cf168e33ec58148459de2507a352cf010c1e071c39b918c841f005403b87f90ed205fc3d78083041e0f1c86f937f19321f947238e4300ce18e42c1879528ea18445d58bbb2156473c81b420f96a62c543d78083173e01dc107817f002a18443078b4715562a4456181b5062a2fdc62191cf14e9183e3fc86f512a9083e3d78083002a0aec1e083470c1e1fe48578e7300da07a203bc0150f5e020c03b8f01073e0d4c35287ef078e350c8f6841f041e48da352c17f002a01dc58a8b3d06a61ebc04182b9073e0b940478f01034a18442c088fb1786048e5a38cab16a901de0bf80150f5e020c03b81230fde0f1c3f292bf0fc6196c513876312e209cc42286a5166d21165868a3513ea036c54d8b0b16222a046a88ab28d4b1fbc1e387e50c722d243f783c70fc61d2c352835f1bc2184442246a58fde0f1c3f1874b1cca107c21283a30332388c2f08afe82472d4c03bc17f002a1ebc04180770fde0f1c3f28c591f0e390c4e380810c72295c00694751cae002c2c1861117562eec01690ab1d7e0d7c2f092ca80ef05fc00a8b3d162a18443d7808300ee2aac5a68b47267a274450a8a5516aa048c561872306ba3ba453a809f062e2eec6908cf71fba18ec31e88fb08aa0e6c1cc916f173501de59e861107820aec1a38ced0c1e39cca3380b7039a13c45558b4d168e274450a8a5516aa1c8c7078487091201dc5488def125224c45e18bf51a2a31344bc85a320722eb43eb863d07324ca203bc3c100ed05fe00a817f060600540bf83530f5e020c15c839f05ca3c040e18ef90d4a1fbc66983c7170e041442b46a5802a1ebc041817f1e02070c1a982b9073e0b945a9839f05721804a1b805f0c620f141e1814d249e161e27492ef0c1105fe00a87af010605fc3b486e70ff2161c1e390df26fe391c6a18c990fca390c1af86390b0651d49168ebe8b0f00540bf8b53216e1b9c3568b13135a1ccc2c38f91239e117c4ae896f0d5a1ccc36981a5158618445558a91195a29d22c3c7f90dce0aac3528f970f4905fe0bf8b0f0f5e020c5cf801502fe161c3f787af01060f1c3f286390c2222724b8c34716ed22765538b4f187a1bb43648c23108b29c45dd8abc904b076478f458796a605fe00a87af0106161c0bf87ef078e3e1c0468e4322e21f9480e8e57001a1b04a3a8639001e516c6e48bbb124a1b24486417f962a05fc5a64613824a34ba300c6ad0e72138c42292ef253d05fe3d78083002a161c35690d115562b0c0bf8a9103b2184c3d5894909d6180469781250c1618e489b8dc10d930d7c82e46139556161c5618a91062a1ab48618845240250dc1db82f5115222b461d8bcf23be33bc22186ed1f3105fe3d78083002a161c56190d10c221ab40bf87ab129213ac3008d2f024a182430581490c723c6489b8bbb1a1629d20bfc7af010600542c38ac321a2430c4229201286e0f141e1924f03da13a40bf86390c06182c205c1250c6d05fe1ae86ef0c2244dc5dd8a7502fe00fc205460189d6209479687168b0f0aec1a38e73005e33b200ac7af010600542c38601163e19bc7c38c5903b5180600a87af01061b242c3cb23002b005430987af010625c416687eb193212ae7218b6086031fac75040158c262c3c18086130b0e1ebc04180150c022d2459b8b4f16823c5415c889d06220d64255899e913b2d04308889d071a0b8c17281a5011e264244ecb41113a1f5c047897705ce386c71244ab988e18442558aeb14e2292c5468abd072a0e5c6da8fc91a7e18ec31e874f1c3650c45ba499f9e2a2274951857d0fae25f44118aeb242617a244ed0591139236e47c89770fad180600a87af010625c41eb8c91016e0d045bb83010c26161c15c89ff03d2023c13e914f0c7241645da43018602184c5874301802a0d5c30985870f5e020c4b88f150572180446d92b105ca06940de88831426016c09392891cda066c6858b4106022d143c8430185ca023c18089918b0223ec5e18caa860333ec18048db8f5e020c5cf80150c26161c4b88f15071a2d0482c8b4f16920d5c4c886f9196617844cf874b15d629c49098abd0fae0c746da897d0c72208c46d87e8934b4c5c4a0499f8fae25dc4bc8e1b1bb238ec65586df1aea1dd24c8cc7515fd18063d7808305720f5c91d8991046e092c30049918f5e020c1eb8c911e2a0ae41c5928d266e007432d8e6b229e18343a591eb0f222d0457f90dd1baa2cd24b8c61316a5215616f83888c27161c3d78083002a0ae442a876913223e1c86f87eb039e34743aa8e7319321f8c31c865d12e2160ca3a806728b62eac6da89250c2640da4c8c7af01060054493c2b910c921ee3ac8233251d2196739894890ab161c3d78083002a0ae44328f871ce6271c62c938710aa160c50f94751dca019472b80671e1e00b40f2802328b644ac4928927119a34fc18d81d91c3623e445586bb0b02069404782e706b2469c17c485590ca00543d7808305721eb42c38c59138e39cc7c3938710aa24247e5800f005a00c44b7896d12ba0794011945b1dca39144928927119a34fc18d81d91c3623e44558dd90dc21aec2c081a5011e0b9c1ac82f90b3e21ea493c3570df248fa432c8650d622522432c5870f5e) (ReplayFast.packedGroup 6 0x27d602182268c27260c368850700bd181e8e986ad282a184c30349c98386346a4d9c01513662d4c85f89c8939f1c8c63a49c992921ac427591d30c4211dc50289eb171a126a4e1c2bb10c926ce4d98b52892b0aec24a8e509367005435693310c464a0c69785f504624dc427485f909d64f2c81449838daa096436846a5824e1a94a0e478980d601c403989c88ecb049ca0e860527aa4c843d38b048d4b1a8c28093d48b5f0d8477d42b1824e0aec1ea90eb25064c5c0354015802a15cc0bf8657056217249b284910c9d0ac600a817f0cae01548a082b10fd630b486b87c28b570f1c3f242b1802a05fc32b805505621d9462c8b411e2a2c3c57f912b166d0ac600a817f0cae01541fc82b11dda1d942b9911907b23e1c7758f150e9609e45a489c30c6e141462184790dba37644a993f887f301cc5d1938724f50ac600a817f0cae01543b285730576453c728874b05621a949cf83f918b23c545a089f515d50fe632b83d70fca453c51391bb16ee1efc9b242b1802a05fc32b805507f2010c8a7874b07ae1f943b2834b0b5616bc4d480d300163c545a48e6b263e368c3dd82b1044e06945a086bb193e4ea23b2c01502fe195c02a857313063bb46d189b30f121d944e7938722311d9600a817f0cae01547768da30ec9273e2b98c8b22e20dec63447899f0e1d963b289590f1126ce00a817f0cae01544c185730dde2c2c5f080431366273c03a81ed247e1efc97e85310a6a310a4e7c6570ae644641ec8eeb0fca289c139914a936701cc9c38f34930715cc32b8e511d6a1abc019496fa47227fa0bfc17f15b5083e15183c9041d257613e871e90c327145058a4b173505fe0bf8b528f1315cc3d682b9038a1b4c81a89ce8ecb144c3a2464f806644120bfc17f002a193c74b801502fe1e2432791d70cb21724656857325ee320c73986c905724cf2327c789195a05fc00a87650c9e1fe44c189b31f6a25bc466892511d624244b2890d10c207641908453006e3c040d28e8690c325bc466892511d625744868861122d260e00a898309c61cd462194590065193e3b28015142e195432c864e942f33dc3b2ccad02fe00545da860113061d941e18cfa8ecb00546568573176a18044c1865902fe1d941af80d50d5a1e2468590350f8216d45f1902d23064d8c03b823319b11d9600a8cad176a18044c186590caa05fc9ce8015195a15cc5da86011306196432a817f24021ab43c48d0b0eca08cc036838709d617cc03b47658eca003450b92f70f76107a685c6550ae6322c15c86ad1f3233ec9908233253e01dc66cc9c31a5d260e00a857319b23bb23c4c17f002a0d744c18ef919f2183c5a9878919ed260e4c18b530f1300540bf860f0cb219541ae8cf90f12193e927823312921ac42758b950e3e1c843a58b550c9e2d1a3c4c01502fe0d7467c8cad1df61bbc3c485cd0c02010c9008e4d037e017c0928cfb078608cc1c34cfb8cb21954927498393062d4a670c1ed0449260e00a817f195a0d7467c8eed1b46260c670804319ee1bd46204cf98b923ae267bc0150ae634f46568eed224e2524493936299c300542b9817f06ba32b47868f050ff23bb43008cd98c6e04943058d59187b13ac0174983802a15cc0bf835d195a173461e8efb0b66260c69e802f1dda249c8939362995b05fc15d8347061639cc5a94ca9854232260f38224988f184452f8185266905fe0bf8ada987b1bd45854c2b85724fd4092885482ff05fc5a94855a8fe0e220bfc01510aa17240bf8573187a260c5f189b38d6213ac8c1875923b5260e2b98d3d1305215642a8b52924f10fc21d8c4290ab249c61546a58ae60ae43d686a5068226cc18586af27f6507c7368854985705fc623801515e22a44555839316060c9c58a8dd718562d1a641cbe301aa3bf2623cb53124e05fc37a8b3d162a00545858e48988715cc991860a98833bfc72645ab8b560d2c15d85731b2a16e418483d5260a01422d5c34b135216ac9494a2591e615322d5c34b135216aa44ec5730b6216cc44e8493144930f62e489ad08be2f8a5f0c57317c130ae5da8b5297c316c42d9902d10ad2ed62b986ad135a1ccc99091791856182c304918313812e963a186d08f133b5c37a8b0b00861ab44d68733264245e438b81ed0f1208925cbc4d509a614242b3417f82fe2b6a5c3c3591a452e0e37c8b0b86c2348a576cadf14ca0c745594a9b8dde0d5c81f4a57a19219e2527ca1f247d291e1a58eb882ff05fc5a94a35846e0e1a516c34b1dad28968608a138c1637443024a0f966e484c7c586788b57195432c85ab143e36524facaa7169e291c54649ed89a610d452449c7966e2d3c57f8a7123f62a324d4c2bb07a633824cfc313063629da4c8c31305ed22762b985b10b6610dc42bd0c10c1505fe4938b15002a215c0bf889d0d4a4cf24b8c5730b6240b4301485790ae22724aac273044922767248b3c876b096c1da4857900a320c00a46a5857603441a680528b5f0aec1a58e7306150fe62e685731fee03448468655237616d20bfcb15173e201400a817f1c9215cc3568fdf0b9a01143e18be3206a13ac220936300ee34bc0a48125029a182c2d7811282ff20148158e4880ef1ab46f486130c1100563d78083002a01dc0bf83c707f1083e212841f028e06620bfcb2300ef00543d7808302fe01dc10782b91e02)) (q (ReplayFast.packedGroup 6 0x12640c9947900bd1cf69798649142d04461bb804528664804a3389ff0f521eac2fb81110f120042346c2bb068e46da341c01506de0ddc3fb888b184617dc34180d91dc200442ac87a30f360aa49418747262e13744e046838bee1e24008855910261e6a2fbc6450c9200421bbc7f70dea24e4227804286df00543fb90b70dce222c02180fb06de157c2fb879d06ee0aa40e245f78abe480439f87430f264a0c0c98125029605421bbc6e71d2632b4369436f8f461e6c154873d0e864a0c9008193024a02cc0a840fb8fee0d7489a8048816326cc07d80b116a621ec145c6b100d903ee05889b3140a02c4346828b06de03ec0588075093626cc00a87f706ee1a0c23b87c2898708cc5d44377816201d424d89b3002a0a2c3fb837708ef2d4ca1984c305a10dde3d1879b04da0a7423b91090e8e0ed4283851107061ea43d5837688ef1cd423b82d081f702c4346828b01f60dbe1e98b8a81f703ec058807509361a344d9801505160dbc97482d116a50dbe03887f7135a4a0c116829d0f420a040268383057607aa07dc0b10d1a26cc00a828b01f62e2a168c9eb00d903ee03887f705763dd41e980d7061e09d4137838307161e7409283b481631a3414589b3002a1fdc16880b101f60ae41b785f70f062f741f289ad0c42188c82588451a351a464f5806a8bef00544d987f705161a3407d836f05a202c42fb855f0ab2493c82582b9024e0ab41c48623283e4fd22fbc2b90fee17dc1f28bdf135a1e8431086232506096468d45f785721fdc2fb816522ae1aa431185df0f8247222fbc12705722f7c70590eb07161e841d39283171e50721b7c2b9002a3dd41a0896e81f70054168869101f60dbc5ee83e486df00544d9828b0d1a0b4405880fb0f061fdc7ba82b1002214c4416860d162a2fdc5a340fb802a26cc145868d05a202c407d8b8a855b049ca0e8da927a903ee00a87f705763dd415880110ab203ec3d082ad04a60164124836e81f7156415887f71eea0aec409910901f60ed41b7c1970712455c2fc85f706de394421d84988d2300544d9828b0d1a0b443488b8b962a2c0c5788b4715862aac5488393133e375a4d6c9ad0bbe1a824e0c49906dd204e9a7883c8d2300543fb82bb1eea0ac406b8f4a85a31914324924e81631a3414589b3002a1fdc40982ef01620f9403981270d220ae4926855f20960e2470a824f25062e2c3a340b1802a26cc3fb881305a20bbc15c868d05162f7c4e08bdd19ee15645ed8757135a442494180b11a3d270615c88e10f3a412ca258747221209649fa48138d1a26cc00a87f71382204c4d9801505161a344e087f7056200442ac924d193f1d5c5a94ae795be2ba45708add1baa2b9a008cebf22421e548558e57002240724e0c9b3138200525efc2ad0492094c1c14bdd80e61a463c487668d1b26cc00a87f70dea113c021868d0c8a192492782a10d220d5c3e682250d0609f43d14691936600543fb86f5089e1a343228649249e010c14582a10c92191437a87f70f861a0c3d187a5144e088412c8efe8d1b00544d987f70dea113c021869105421a341ab8227037a01b494193168d1b26cc34882a100e200543fb86f5089e010c857828b0d1a472c945937511c208840d282592506017c3a3812517160e3458a8b0315e22d1c5618aab08a65202346c9b30d2200543fb86f5089e010c3e1868d024a2f7441e8b5297bb00543fb9375140b1d645a9468d8d1a2814941804d17b92816685929d0c091a3615086f50fee4dd43d2827913921a345ef8386939301c403a8279144e0e2c1c18221024a11d2348c01513661fdc37a844f008642bc34883e5249e15644d69283054e2f6c12c912c8d2326cc37a80150fee01cc093869102ca1e243b3897f13921a9c3cd87a304aa4a0a4e4c55f0d1a4f524bfc6f518011d969418b8b071a2c545918ac3140a2aaa348c12700e61fdc37a844f215e1e2406c876702ea1f0c348869b12fe4f54283879a851726cc00a828b0c9219149278b530b5b1ccc3569178851716b44d986e7002a1fdc3b2828b00ea15641f28cd9193e26b43108623250627244094cd98ab21b9c3fb844f135a188c9418743054e2f6a4d6c6a7282e065c30281471d6d0a2e00a89b30eca16b44d68c9f19b233dc1458c2b8c42188c4e4928285171fdc1458c2b038633ea685c22d19f74c5c036428ba0960e9c2af828a99ef019492390ab00ce1b0475f880b2241336664f86e70fee204a64fc6e713831fdc2ef87c2935b00544d686e70fee113c021924f0542312c4e08623024a3a224e0c2a10dce1d0c02f9375037e289c11049ad8fee26b4399932128b22704237855f0d42177c41647658dce00543fb807300e21f0c3c487650ece188c34687430f3516b64d980150fee3dd464f86450c92493c1e984950b5a49a264fc01513661fdc5168f750dce0ac464f80750ab24934298882d0c42188c94187430f4a094474989d3195b10d42374c9f802a26cc15887f71eea4cec24a80d724d126ce00a89b3228d320e1ae938e98eb222c1af81950bbe44743778044942f0d7c0ca92aa93ff1fec1af92ec936726cc31c8a17002a27fc94189b30c4617c4621cb53176b1ab41188d2f0e392c162ef8bfb0dfe1f0a4ffc9b30c7227fc50bcb15169a2c8c5818b55168e333c8928e52940b293453a49ff96a642fc03b84eb1291) (ReplayFast.packedGroup 6 0x2f3c3b287670c0242aa3b3c6ed0baa1e547728cd31bde40723b2c00d130a25d43f78c770f860af42ea83c70fc642ac3a58cb88e7b17dc3f79313079a0d1c32b87e31e424f1a352c5f71ac61a941ae912f16c21c461ae87ef079e320c14f87e5084a051c7a446a58ade19f42fb8d630fde2d841e7806d23121f943f186570e9609cc346849b0d3631dc34f84651f311a7e5a08f15151a2d2455e8ddd154e24dc6648dee8d3715bc37f80cb206a17c42cc859102961f04932468d9ac611742ea868399a6498233ec5f71ac61fbc64c920f26fe183c890800b001a42ac75f8033173a25d403386070c022592303c3cd068e399a300c48324fd17de3f7865d1e5111be5f48f99038a0174237419f8aee13ac6d841438c16180c0a1916280f7049c1ed865d00e201cc035807b0aee0ae4302819f1b4628d22efc9c715d511de811819a889f2c249df8b10882f142c2b34409809a1e7a03dc07b07150ef65918aab1586258c53a42ad84621cdc38c419f9da23a240bac05b1d81036606c819f02e90436006864e80ab3a14890401180220054323805523120f6c3f687e117ce1d2c8a082ad0bb61f0c3e386ed0df21bcc18185550ebe1a8435487410c46072c0cb810d099d0c0e1ed83d92276160c006879500ce448400787231f910ab600a80110c8e01543f6918907b60f641568c991a3a2d82156c0150022191c02a83030fda1f843a5918907b60f5c8a08a43160a0ab41de875f0a6214ac78a882d15ce1834310862325061e4468d81a5037a102470d8dd90d76105a204c9531b3e2a321dec3db07b242ac8f9800d0f2a019c923800f0e463752156c6470fc21d2c1ed82ad0ebe14c42958f15105a2b9c3068dfb0af225dc47c8b0f0b02027c53843af96e640ea181c0150022191c02a914123121fb452183af0606326437382ad0bbe3ab21d7c011002a191c02a918907b60f5c1ec91410fda1f8452183af00862a6c67b85310a5630ac41643af86b22fc2181c0150022191c02a918922821fb43f08a430606177c156853125de0dbe305837b19e61eb2156c3db07b20edc80e91f32276160c92382ad1d7d0c0e323918922821fb43f087c30dde40d407d92ef056333cc5c640fb87b60f641db901d2276160c006806722420c0c00740778a5a1332008c0150022190c2b98e09281a2d4c00a80110c8601542b98e09205a17144b89283075e01dc58a8479138625244938b950e3e1c843a58b4d160638045a340778ae6190c704940d0ae6190c70485c512e240b43118c432505004600a9147002a004403b80fb239e1bcc9cb8645212e342207dc01500ee1fec00885db26a603ec15c8f01073e0d4c8f692372702109c172941f032a39b41c4411184da0e0a07dc015002201dc2ed909f0ff64d4c99e801500ee1fec7e6801080ef005400885db00ee1fdc661407780ee0ae4058c86516a501de00a801100ee02c415880fb02224cf2158c0b100ee0edc1584111816201dc1db8111169a2d545788ac315562a44181c393052207644db411182222d4a158cb1516462bc45618aab14ea0ab61c98a4c822301dc356811104fe09dc38f819389d601b2088c6010d5a005403b83b70162004407d83e50c92049c088873b0ec904469b89283055903ee2ed803f06c23d7c1f28075022102c64e18b5280ef01dc058933d016201dc00a801101f62b0c58a849f0cd207bc59189d114aa2d545788b47155629d45b98723072643d447e82f30cfa115430d88a111462f0c71d8cc5221e146c64941118bb61be401f844f06c243f434f911c81f702c403b8011267a00542ed8c188163005400880b116a60aec739806c816304442ed8a4705760d348db407780221bb403b836f00ee02c400a80110dda03ec08883030326493a088c11101ae3142088c649056103ee07d801480ef0054008811100ee2d4a1bbc6af00d901de975806d0d5a13ac22f935926d601da088c011002a176c52380b101f60c0c9278cf302222dea181c6ed0bb6192409380d902ea1f0c34b869f27aa507423485fd099903ee07d924f0c8a0c0a07dc6490f1102c600a80110dda02c407d836f86ee25641b743778d5a0dbe7cc845f00d903ee37685db01f6493c3228193060713a43038623176a4a0a0c9c9591f32044622f806e81f719240938789031a1a944ac928322ee1c444c140b180f21bb400a85db007e0d8400d807101ba4b2a00dc1ed247d004600a9147002a26cc3fb80b100220ae4780839f06a60b9400d83c1060604440218e6d0712507c37a80fa8223222c4ff86f50089006e1cf8b7d084206547364011816226cc00a87f702220f141e083c300360ddc022873d002217dc2ac8b530eae204c3c18408803700543fb86e718ea010c07d83bd0ab21914204836f17b61cfc3a192830326006a1dec3bd1cad10262ac86450f460aa420492830d4d0ef675f92472156019c80e86c12242030404f8317006e07646b041119366044450289b30162044400a8075093611dc15187f711c21e8ca39869b0f8504464d98015016204441de8377008a1a3439e85f717ba327c008441796362bec59f8ab922b22a221dec0150fee42dc373888b008603ec7c887670ab219141b78c4b17b648041de874286df1fdc15492830d4e105c3e2411193660054058836f06ee1a0c346811116a51e0e2ac87f72682072c94193170d4e)))) (q (q (q (ReplayFast.packedGroup 6 0x132434fcad115ae1c8c0e444c992ee227c8f38a9487630ec44618e3b15a22b5c5638acf0e4635da1d8cd1915290216057865b0cba02148b387e2810b0c0c39e868d008602bc2b780850d5a1a7c3d6408586061a342028ac5015e1f7c202865d07c245cc028827704e212ac3238107010a0a2c6c8804309560c0c2b783b10f8a08740d28eff04b2072c2cc808f15a21aec49988a5152a0ebc16543b1808612ac20283b1060602bc2b783110f8208840d28eff04b201745ca84710b32023c56886bb10c61322145c28b140502162b787c713ee0c4438d8721010a16442cb860d011e2b140e4866f92ee227c8c38a9489570ec41818107015e3b7c1ab8d93225e3b5c0fc865b0cba126c25587e30e961d84033800d248e42aca3a8ee51a8a003a181c0af06060bb4627866f1c860f5c8b885828cdf15bc0578303189e19bc3f291710e2919be62783df0cde1f840fc87c505fa4ff46d8466f87be4d32181c107015e10143378e431f0e0c0c3b291890fca1f8c8b8804b0102195c3a5858328ea4484006901d0416008c45d800f052235444c585f721561e46241854918a91d9618180af0cde041c20287650fc21d7c07d47658cb603ea181c0af0ade19bc7c38e43020e101415c8f23191626ec18187e322e2012c040874b0b0644847728fc9001d0c0e7c38e4306061f84323876486071d2c3af83028ecb0edc32b865b2276160c75f924700ce51d48908f17030a0304007829103b2212c1fd466f8cde174432381f90f8519be0578791080a19bc3c981f9020e2a541d880af0fbe1d942fb8dce8f271f0c3e285d906c51d962b781ff0bb21f0c37f903520b61642337c3b1015e1e443b2866f1fce3dbc02043b19f56195c3f085bf07624b123c8c7e50fc645c432e91668ecb15bc0578107080a45cc33785d50f8607e432e87df07c209dc3b28591083201b23b2d1e50c4a17c450185670e361ea48d984cf009a0964652466f880a45cc057849b0cde1a764f793488cdf02bc20284ab0fc24cbc3b093468957101432e87df07c209dc168837ba0f2021438d4107815e101464c920f09561d5468e87e30cba191c1db810706021bd48578ead0f8a3a8c2ec831105423afc923806528ea407436081cf830a030435f4107815e1d543f183b71a3a1974255920f193210140228107059a1c0433781cf0b0642ac0339121090607641b8901d1d7a32744564371a24235543008ebe820f02bc68e89bd015e3474323920f0d3a1d543f184ab193210142b7810704ee09c4698873723ca02142c885d903ff2b4c5658aad14f62b1c3008a5e839315e454a4085a0f2021438f40af880a15bc057807300ea196c64c87e50fc20edc5f3874b0a5614c45ce86030c1618348f2861f15aa0f5c1b7837b06e20df478a87410f5a072415981ff0e7b17645fd41ff95d62a9c1c983af0af225dc4be889f10462af41fa81ff05063e72159c35728c907263a082b304ba072435989bb00821cf42ea8f1a8e7b2d2478a8aeb163e1cf459b8d45169d1cf65808ab11f9229fa388c601151d1c1649a8866895730b47d540af815e12ac56a46bf85ee330492d46a58c024482083cbe50fc619741f040af820e02bc74e8ad48ad329f43008aae85a702140e541078ade187c8de8647260502be05787e307b22b52057c74b04fe09e43f28657015e176416980a90f8e041c04783111eee328c3e18bfb0ade15a43d686a51fbe3c543a081cb0b22183431285f30ace133c23c82bd070e0e343eb8977113e37641648d8e8d4b15bc24d86ff206a16442f88683819601b22b4d1b306ee1d0437f81cb262a133c02e856685a71f0c2b785970d061d92057c56f0ad21eb405785d50bee1f0c3e38741039649841698596815f15bc2b487ad00e21d2c13f8a2704e609e43f28657093602bc15d8ad48d3711947cc87c124c102be021856f0f5a1f94202869b15aa0ae4553806d0d4a1d045a080af0396498422087c10bfe08748e68386815f3c54021856f0f8a088418881a51dfe473402c8387015e17cc2cc84430d7e24cc45291e715d51a96377846513063c1a34fca9b05791a6e2b78ad505721a7c03680cb08ca17fc2f885990bbf3a641c3456984fe1f9432b84050bbe1a3413f827906ee1d0420287e50cae1ea42ef80430ad22b540e98383071617fc34d8d9328fa412a34dc27304fe272474c81cb2341177e8d9856f008225643a085df0baa2e5c0e584cf082e16422efc63912b2177c5a0468d8baa4e6a341c56f0f8640d42cb467d9992152484745f78dda3042202c5f70fde15bc202865b22821e42202c6830bee2d8403686a50fde358c2fb867d0d061cf45b083cf0fca195c8d987e304e61d2c20287110ade1abc346869b18ee1a7a341c6a50fde1ac448486830fc60f1c46546838cfa3c3c35886ad11d61fbc391806f270a10143a587050d05101630f85d10c8e4624202912e8d0717dc0198b9d248e00b433e856f28ea351449285d5172e072c6b186828f231f843c1c5311b611d9e0a580ae8ecb1d040e546a58bee15bc352865b00de13948a08db08d4b15bc3d6867d0bee358c3f7873d0d4a4e140068067130a003c4ba8765143e00b4466835d1e1a39948978ee50baa51d485585491c1a1d2c3f183c7057a3d0499f84e320f239ec02f47658d82358c75f800d130a25d4060832103b20be445488ad1992) (ReplayFast.packedGroup 6 0x196c3af87968e2715bc20280850fda176400d83ab075e3e1c25587eb16962afc59092a916862aa418982d3151e0d8488e86a50cb61d7c78787968d4b003401643af833605140a48594875701cc9c342d39aca06d46f841b189562a9c55e831307261d0478a85d90ade06c41b087c9039616442cb860d011e073e82b857883633c545a08e85151901f600d80850fd61fb4202856f0086073c0f783ab1f0e07b4169871300fa2a945378b35163a2aec04083af0d4901f65cf8f870eca2dcc03e8a6315ea2a640c280c10d7e0edc8b881b080fb1d945b98f870a9201f450c89db14b6299c53684830e4638343a6874f0d3e450c3068b7f270e3afa34fc7230a9205f40c18841105600e425688df11ba397c6648b8912a6443c105cd6b003101f62a48f87030a01f41058b1b153a0f6c3919143248e18345bf407d830a030403e872313162a8c34f917080fb03040c285491f0e01f41c9914319ca1afc30686170c2a0ee41dd8b7f270e262c006802311763834387874d19922dd48878b9880fb06142a48aa313c626645108e0d0e1e1d2c66486b90886245c35884eb088201f4299849a8ecb3e1c52e8ab115262ae40c285490e46450c3068b7f0e2b4e1c2c147139f0e29cc55f8b3916422aa40c2831d01821afc1db9171270e1c46006800e85a715bc15c82b306ae1eb48f2923f0f760b4c2c843ab87562d22387c549123a254480286790cf635dc31e8f26875702143f58f150fda2af41d58b73154e2d3c59b84c995fe29c458f81850906351406083710e96465c35f43ab810a2af40e7801b15fe2c7c53882b323ca1fac3f6848306e218e44d24371941e384c7a741cf803602143f587ed1e2e073c1b883ab0d3a13245378b35163a2a9404086a5830a030434fc3b70d7d132604287ed099228045208b331542354454344c989921a7c52c8a83151229fc53b818501821c8c35f8d45076e343234fc2910d3e08044f88a311532354457d469f9432276c52d8d5114d908060ec8037040222144468b8911ca0bd479983b704151a7655b8ab115262ae453c85490e4643845ec44c99f0e196c32e8583248e3afc35290aa87570c0c5a443718086006c15c83ab1f0e3c8c035806f00ce160c923837121550eae04287eb039e3c5c3f68f15060629bc5458b35163a2bf455d8185052200dc0608d77184e03ba181ca71157a2c7c57f86011519073e5a58a73157e2c843888b00803702143f5830303f2006c2ec84ab0f920d840e78bed25f203dc80c846b26a9073e00d830303f217643e48361010a10143f584ab0ade4d540e783ab15d5073e00d830303f217643e48361010a1fac25587ed152a4d5426490d107262b2c5698ad7155a2b1c53d8483052207644db83b70fd21d2c5f7401b860607e404287eb0fda10142b7801b0b7e2fb497c90c121f62274302860d039e19be3568fea839f2b1486885bf0f920c445f680b7039e02bc34f89770cde386c047859708864b320e7c7c906223bbc3d6870f0fd20edc56b89a113d22b4c5568ad114f60bdc4558d3e80371014562801b099202143f681cf21a113262ea830303f202143f587ed0ade07fe0838cf31fd5073e04287ed0fd60c0c0fc801b0baa1f241888d9103fe02bc34e805d039e0edc3f48713099245c424e8567172e133401a844315962ab452f8ad10182061435c886301dd1c4e2b7927b1b624e34930469d8ade3b148f28d3a83ff175418181f9010a1fac3f684050ade010456a92c90a4a180c312856722e645c200dc405158a02143f68acf0036101456a81ff22e2126c4f788ca83ff45cc24d869c803702143f58ad700860c0c2028d9103fe006c3f4874b15962b4c6a28ac689930af479143b18fd207e43c18a4f144e255200dcd9103f215bc1db801b076205ac302860d039225f44118a9507263b6452f43b1876e0ec418881cf95962ab452f81cf1529006e0fc8357076201c400d43b1a2e60f840288a44860702143f587ed0cae196c1d88302845f08bc14c8280876312ac2ec90d1076230649aa86ed020d0ec6255856f15aa0eac2ec86390ade27dc5658ad315ae2b1c24183b0895717642b7910101560d6440085d906b22d9c0e587c88763371c30694008607101456280850fda2b3c04287ed0fd6195c56b856f080a18e43ec8ad507621ab4501904106050ec6562856f15ae364486883b10baa26844f48a2915962b4c5568a5f15a20c740c284ab152a0e4c5e984c9039218342ca8da7011e3662264c97712fa19bc2648e1b120a208c04d80911a9206bc35c8e27172112ae06085d51966209453d43b1a1a20c0e5658ad3155a2b1c1d88a5e820f15bc2ea904108d63fac31291b30ace1332057c5d5196502160578303020e0214627834b0f8a35cc0fc410786061cf43468107015e10147218f87095646243f287e322e2012c04094750c72195c3a58ebf215600340c29247001e152445a891f0cf112ae057856f1f0e390c181873d0d1a041c20283b709561f84910874b0ebe0acc2c180671d7e42ac0069119203a2f444ba44ab8c72195c32d8647182a44ec2c180671d7e491c8559475001e0ec60c284830a923d3c12ece130cf10216181868d020e02bc202856f095602143f287e103f20edc3b087c30f8a0f842e8831102d6182c3028ec50e0e1c4c387860d0c4e16243098ac5075a0ec4141825d034a)) (q (ReplayFast.packedGroup 6 0x1b4202c56f088217fc26f91fd045a262402f43b18fc20f3c403429b87420a6c20e43ab94ae12b21b8d1e50c4a17cc11691fd100d0c362b1879e839f0e4c60241b1a3ca18942f9822d053a158c2048386820f2d4459b8cdd15fd015602a8aa081b3060c1fb4085857238741d2824b071101a61ed812701b101561c981ce80970ebc88e401b8ade012c32b90930096195c90b85bf003615bc97c83d71ca210ec9f9404b803602143f587ed080a15bc02a85d5242a01a402580c925a6041c188834d0f7a48640d8830316fe45c430683b7152a2b141c9939912fa208c1fb8acf030a297a181d0f3172d06c600d8107010a0d343f687eb00aa01a490a856f00964b4c2ea9260820f02143f687eb003601540349215009617543e481b10cb619743ee87d927c6041c100c45d00d9041e2b785910c4a280c358821680d317544f286ed08d6486403481068097006c02a856f04020d34025845d15aa1acc72842fd803a0c3a100c0850fd61d0400d8055242a17542b787c9039616440d887dd03a22b52025c0550baa15bc025926083a30aec0e941b183f2453c80a8b7680ab006c2b780550192074494086ad03621eb4100834b05fa1a6c8b8806d27dd08060e8801b00aa1ab42b787ad2502021406482010fba1f645ac8a108403006c06484c708ca232a0e8c01b00aa021406481d10f7e08043ec89f728063de45014201810a006c1a0856f06961fac3df831104020324202822f260e474c3068a95158a0e4c9cc8977113e370c163422f8ade49820e8c0550036021406487eb03a2196c3ec849b045e1064465422f93d6232a0e8c0850fd6006c2b780550192080411787c9061a0c0c96981d100b243e2181c0850fd6006c0648201045e1f241868303056e3c8c185430d8ade4c1c2c491d28607101400d80850fd615bc0648201045e010c3f681d100ba01642b586c309324e0c181806b07610c0e1ef83dd149d08be37f808d03f10806042801b01921fac2ec834d0f921bfc0fc865b0cba1f743ec89f727c6500c0f3822f23c9032617683d71f0e45c438a405580aa032456a41ff864e29620e8c56f20ed032600d856f019106c600d80850ade17641a687c9206a164406481f90cb619743ee85f109361a0c9f140c987ae125202ac405010a1fb43f58aeb003615bc78a874100aa1764255834d0f922a9c37f81cb0b2218342bc897712f2376471d80c903f2453c5bb874b039a1b7ca0340c98cb619743ee85f109364f8c0f3806d060e1ea42204055880a02143f58aeb0036012c55380550696023456a914f07ae0aec93d80d70611023632d865d0fba4f8c0f38f21061901561c98f15168229c454683291d09012e00d856f056e0d043d6804b006210fc02a81e7086a39ec043934b220e180a043c65b0cba003202ac1e904fa40240298f210fd1012e1a082b71806433c183401b8096195c2df92171cc6006c025865717da02143f583f9011a485c23c85bf080a15bc5f08971205a12ac30680550b5e0dcc5f1846510064064775808f0e962bac5a48aa7072636e45d382c880ab485c2b780552032023c043408d9f0e1c4c00540879e2a2bac55e8aa700fb0e4c2bc831320ad01562179306809702143f587ed0ade012c02a85d50dda07fa02ac56f0036012c04287eb0fda101402a8f8719160324046808707561c4c0f682b90b0651d485586a5001a1d94241800f0726152403e86ef1b3a48fc75f87bf01824984221904c80fb15bc1d58f870fda1c4ca3a87eb191600340078549010e120c20280c905721d942c183130d4a037435691210522080448685d9075e447408987bd011e3e641648443201d01565a480850fd61fb40258055154e1014575801b157a0c4c03e8d9d169e06c48bf872b0e522c7c57f8a712426120c06083710d7e18ec31e83b910c2354c6718cde83632cdc18984c880fb02143f5804b00aa2a9c55e840515d60c4c1c980450606176458f8aff151a120c0ec8d65126e24fc66888b110460b2417c85e9011e074202ac56f00360ae44ac87ac8097006c202805515d6012c389913a80ab01f42ea801b010a1fac3f6869d1f0e0eac0d8876507261c4c4c585831dca00343528033172e1be44cf80548363021400d87ed0fd601f434e856f07563e1c2ea82b9095602bc3d68f231e2e01bc4c5858300ce3b94a3a92471d7e4484787802303ca03040ec81b08d3b175478a869d095630645a08b49157a1e0c5058a4b151a35445534783933e2d0c55492e3151d1a762b787410baa1a7493081cb0f920c4478a926108862af45a086b912622f0c662897914e22c7c9098aa700ae15e434fc08f0c1a165234ecf150ade0ae405787ad169e2d2478b8abd1682175454681d9166e27145058a71163e03040d8c2f9115222ac6648d3f0c1a42a203ec01b010a101403e8aeb00961f743ed869f227501f600d80850fd61fb4202856f00fa17640d88f8707560ebc34e8361223a1a94389c65b0ebe1a7e3bd87968d3b021400d807d09561fb43f581b10eca0e4c38985d901be1bfc3e4869d06221a7c59f808115161c8c1db88148d3f0e4c1d58f870fd61fb42028a330f061c8c34f8e8514fd1a7e2b7848305a61a7c543478393164b7c544917103b20edc4db469f8a92120c2b7872305a635144ef8a1d22421d343a78b7f0d3e18348a1476587563e1c48b901d0d62) (ReplayFast.packedGroup 6 0x2d4456a8aff0362007407b807f25ae0ae42b7861f0c062d2458f8a710f62257c68a8105074a38bc07f8abc820b00740d8861f134903fe8a790e9195d03de62e81270ade187c30187f101ee157c2ac84ef214e0f6436240f78fe2317430f92bb0d4e174ca0b407f8ade006c0d8801d0c3e3174301812700fe2d7455e8b49138a292c58f8aff169e2a9c5758981072625844b3895f180a33445e78b891a2a023c23f90990ba629c465c80c1235a1d3485d8d4e80ff0aec8a783d70a624e345138307266e0c3c1b680f70ba6164a00ec01b16a22b5407f801d020a18948f281b10572412c874807f078e082c7758d1f0ec6162c98f407f803a03fc15c8c0d020a189482591e50362006c03f80e5081211c4894926d17c2162c70e82e5037a0daa07fcad501fe006c082801d0c4a479431381b10ade0f1c1058eeb07f21d2c10c864f0d5e11945c6898322321c0c3d881bf12ce2cec71d872127f103fe56a801b020a00748f2860d036201fc072840901fe11c62b7864f0d5e11944c140ff96ba1ed44af8b8912ce2f3c4718961190a006c07281b10ade2d2457f8b41154e2bac55e85fb0af221bc15387210d6e11c40d280fe88e31d2c775879f076e14ec75e86db094d03fe36e86df08f2073407f440987ae137a07fc5b90b624f0c07f821e80ff006c2b788071cf20fe43f283d714a22f9c9bd85310b72170442b4029854e06f4113401d95aa041431291e500520f1c1d0807f05724b945be8383003a092c6788d710f62259c5e78409157901fe00d81b1020a4794312802904160f1c1d0860d00fe3d3415d938b21d21d2c3b185f90a6a01bc06582199e2a1322105c3c703af1fcc3f2407f87420fa455e807f154e075c4ac93271305075e18c87b512d2248c4af8b8907d21c0c15281d7166e3e2c913867b06b608620ebc3190f6a259c47181d712d2248c5e78b4914162c7c57f8b37169e3fe47f8407f9e2a1ec44b0896712be25a46428bcf1a2a248c5538b490fae508c5cf839b163e2bfc5a78f8b1c5a303c2418d4b22de19ec06385848053041431291e50c4e006c10585890b1e00a415c904b1a3e021470e82e507b60f5c94481bd033601142c64029820a4794014876908e20f5c03f44718ed206c426f807e805315ec23883b707b20f6c1eb802888e3006c40384708417006c082862523ca082c072849507ae16bc82582b90bd61ed496e83111f6117ae4b38bcf16922c7c57f91ab157a120c2048eab039a0a9c9c881bd04420d5402145af8ed201fe5ae87b512ce238c03f4495803603940d884df092a0ae48258d1f070602ac116824b0492010c89691f889bf0bb415d914f21d61d743ad81270b0512565ae84df0f6901fe24a8b4903ae2bac5ae87b512ce2f3ca11895f1a2a2e2458f8aa7157a11fc6078cff00fd137e3f4874b092b259c5e78bf28417006c08291e5047618942bd880715d611c41db83d907b60f5c01482b92096082c5f58b5f1c3a023c05582998f7225a4662925084173c543d88abd12c2259c4af831f199238ec4718bcf171234540eb8e4b05ee2d245058b1f15fe2d3c5a080c7181e082a014caeb16ba0a6455e87b5005225844af896b19a22e244118b37154e511c5a4839324b626445b081df05923b64098817d0116145c7db447183621f92082cad50ade06c430181050c0a049c853894085332af43da895f17123af455341058ade06c4301902d0c0a01d40388299079e04144b885b90b823bac3f290c1144e09e456a810b857610040fa410595aa06c414c856f0c0601d4740801b226218141e791a10b2240bc08581050536269214cc29903622b54230c75d06170f643f4429980ea06c400d880723721f820d8c299003603941858e7503622b521dac0ab05d506c6323865b0eba0f640d8430b95aa006c5a882990cae197432d830b0fe60f1c74e87e300ce491c855874b1c550c2e1858ec7264e15bc1da82b90f5a10d435943b5824a0a6400d80e50cae191c32e865b08e20bb41eb82bb0e024cdc2c187d908c2158c1da805e88c3110c2308e4e88e3110c14c801b01ca195c323865d0cb62d743da896112ce33245e79031092a158c02f8471010e0a743cf872125311256230894086170a6400d80e50c8e195c2b79131092a46842c8808f0bd602a408587430da21b643d486af08ea25b448b830b16be073a1dac29d1d461e7c3ee83b526c112563238657003615bc898829901ca197432d91a10b2217ac92f80a902160424650849500be12542b18b5d0f6a259c5e790310bf6131e153822704b21e7a24ac05d188217ea204cb49163e2bfc8ac8a8c8533195c32d849b08120a642f880cb12810a6614c8ad4880b0d548a6429988124c9c2048e750ade468432b801b0c8e16442f581090152042c32d849b0cba0f640368377080a110426f8613100e017c38187e3037e0a64513821c880b01b41bb840488132b5400d86470c7210243068b510f622e7c4b489231279102600d8495081216bc3d4801b098e191c79d86570ade44c48d08591011e17ac92f810b01520c243a08b51157a1ec44b08cd1154e0c6416581cf214a0694575838d16761e041c245af810e1aca204c01b098e10243a586471e2a2d44264c7b112ce38ec9fc44c7982a2502204c01b0fc6102424ac4431e2a2d4421fd29b0f61102673a801b0c8e201c32b865b0936))) (q (q (ReplayFast.packedGroup 6 0x17e44b380cb179e11e436e8b488537051414d8369803a11ac6798b7a853700742eb804b028a11ac117801b23ca189c73c927b0ec629444ac81990fca260c40386f106d20a6a0a2c01b028a2d42117c56f0c0a049415641f187b6049c87541459e2a0514221843e828b0514312804b003a006c2b781f109723d3415d83d70fca49ec3d6822f100e16f490080d721d20c3c8b681e8897307c40a28f1523ca08ec306801d0ade49842de87b1097225844b3895f154e32145e78b891a2a4e8c5a485792846292c5a78abd244e4f040af8f0889731ec44b0896712be25a46428e3b171233143eb8aa70af20e6c9d18b9f0002292c5a78b41157a1dd47dc86811da907c60f8801b003a012c2eb84b91cf214d429585148973006c02587631cf107c60a2860d0c4e189478a87410f6225846428aa70af22d3c5a08aeb1fca069459d41458ade012c30281250c06007400d82ad271a39e2042c185063a015a025c01d03e211ac0a2804b15aa17cc31291e5003a0ae404283a510aa162c25c404b80962b5225cc087042d012e0a285f30c4a479400e81f108d6012c1e391fd03a6092c12787a90dad012e0a2801d03e211ac32e865b0ade012c5b092610be2479400e846b06ee01b44c184b90195012e0a2804b097b0f5c0e8404b828a07c432e865b16c20074235856f0bae165c2f8865d0cae006c1bb806d1fd6032c37884bd1be6012a0a2cad503e215bc0a282b91cea0ddc3d6458da8ea491c75f80650b060fe61928a2284e7484414c414595aa07c42b7801d08d646847ff85d7205e18242c686570ac6006c1ec827308d60dc4136822d234215bc7ff85d7205e0ab41fc8e9900da05149c5841d1e0e1bc41b442738036201c139458d8cb6007404383f909dd09ce00e846b07b20dc413c87e284234b744b48cc512c233445ae86f1043e08940d2803504220b2c54e8a5b018203b20f8c01b16a239d400e82010b1a07c43ef827315aa0db615c81d284e7163432b801b003a07c43ec865d1cf64e9c13987df0cb646840478f2115aa0ae43c2836c8b1b07c413c87df0b1a3c5456a85f30c4a18340e891fd070e2d741c68dec8b1b00741008ad503e209e400e87df06e315bc2c891a10bae40bc2ef41f19cea07c456a801b07b20dc43f14563886e3ce227dc4fb09ea19ca2accbc50f65145626684cf007e1bf20f8c1f115a911c637e804109a10fe602d8467055907c60f88e74861b369c75f41f187b20c3415c81f120960e0c116888283e3006c32b856f003a520c15c8f150e820f6432e865b00b6119c0cc91a11e42023c3d8896712d238ec662836d16fa33c41cf85ff07061454136853b083a0c441a78b4f163e2d045388abd151a3f943bc80c103e10db63d88969198a201c8ae921124a10c36186836d003a01b422e86570c7215bc2c882ad0bae04943d8938b1cf90db600e846700ba016c98a430d80360f6440387e2855b15bc2c889ab2341084655b8a5d259e2aba023c3cf0ec21f9a00ec01b008e2b64023801d00363e1c38980f7a70e3a2a023c0f7003a011c1088755203d095615692208423007407b80470c3e474c108825500d6187c186801d01ee474c036856f003a187c996430d803a15bc07b860309c64884a25873b176d095600e80f7008e187c8e9806b008e15bc07b861f04aa00745bf91d3276d095607b8047003a0844356861f0ade2dfc62e92211f0e049c2c182310e76002c03390ab203a0c6438c8c6b0f661d2c1fc4211803a011c30f80f723a601ac2b780f7003a011c30f8a3916fe084496b84710f623e1c2c1895f00ce42ac9238ebf04a73454717421181ee011c2b7861f04220db400e421180361bec0238a39003a03dc30f91d30ade2dfc9108f87122e262c2c18231143e019c85586a5248e3b9445d81e50046003c3d883191aa2362c4b0896712be44840d28cc9179e2e241108d5b1972094c12a84470e961d3460f83b71cd1011e07b801d0036011c3aa80e50422156418686ad0e66294c369871916e243122acc0731b8a189c8f28625107a158c3cf824917650c360238211003a03dc186856f028713a40a1806e861b011c108801b01ca419400e875501ee0c343f444718ade0db68e99307101d0c362b7932f04e24c1c56086270c4a20f418642118036039400e80f70eaa4884389805d0e6e158c3cf82a706fe1fa20d8c1c31f79011e07b801d003606c402381f906da084426f874b158e1ec44b38e3b08e1137e77587e107a2201a108c01d01ee15bc88c8b7f042231a2264c0c1064a42f46934499a3a6181424b81691abd12562b78605205e4682238cacf15ae15243b987211b221ab4368846500d50db6023836d036200745699065158e1ec44b388e309362b3c5658ad70906152425384430d210db607b801d0ade2dfc27481430c4a12642b59382808f00740d8804706da1d2c3af9387001600345e490ab0f620fe64b38bcf1972491a023c01d06da1d7c023436d81ee006c73c41b1836203dc00e8761079e1fa20d8c01b01ee00743b09232820b13ec25340f78036041407b801c820b041400e81b1158d041632b8639003a0db40d8810486db007456981b18cba196c32b86391f0e42ac0338daf248d04166d78aca81ff1c6c124879e81ef46147c38ad880ff0cfc184401d836215bc00e861f0c0640b461f801d00fe462c56a407f8036) (ReplayFast.packedGroup 6 0x49c42387e70846429c020875b0f16470a07ac10300d2066431391e50c4a007407a845d0b1e2b54117c04b003a006c15c904b081238740f882e5037a066c1b5802d005e269a080d35d008103d656a801d00d24e9c0cc862523ca040c00d804b01ca0ae4825840903e212141088b610eb60ae4825848516c2155c07a8e1d020209443cf40f5811e162c07a84d68333040c2b78603262215bc034801d2906040c302804b2342418404781990eba1d6c56a820b8036049c2c18ebf00ca3a2ca3a83f9248d066656a8103229e01a415c91a1011e15bc00e90611cf6520c301801b009603940cc855709ba14b4268805f209603d60209391062203d20ccd14f0ade181409391a1011e007483094830c06006c0cc8ebf00ca3a2ca3a924707f21b020ccc2b9045e502c82541978fe64e34740855709521e6c1548746828b012c3f986850ade0f1c3f393af0eb6182c0938b6080d30074034845d128101de1d2860a80d32b54081804b00ee082c03440778036012c00e80e51b06051436c908123ca092c0df82570f521abc20490b5070501a60cc8103009601dc0cb862723ca1024108824f0eb601a45b0424f803600740258103032e47942048077033209cc1b391e501ca15bc5b085570516093c930428b8082251c268424f8aae0a9c263879f0976096429c821f214e00c203bc1030036007402580e50ade175c03b812707b609cc30587e5074a1e1c26640778206012c00e801b01ca06642eb807723ca1024127427387b61fa2127c5d716c2155c26b803f0bf501de2b786030c0a049c853807709de00cc352855d1e3901de2ab80768333066456a4211803a16f444e41d38336175c14c41998096040c23041978206065a09fc24f0f3d043e01f82208207197432d8b61003a080473a8103021e2b541ec836c821f040c73d865d003a4e9c0cc804b2342043c3f982a3079e109416e8422821f040c8d0801d274e195c790801b15aa023c1ec82b9021e0c2418782dd04ea0e0a087c27316a1040e32e865b16c20a2c73a804b003a15bc08186e906ee3fac36a89830bae47948d08e99038a0a8408787f3079e1d9a087d1e523422b5402582a1205e023c00d8657003a0f64675838706ce09d41088b508207012c3ae801b0ade04fc31391e5053a03940e987f3079e1e74026841f08463d2408781030b2d074e09f8627222a074c56a429b869200fc6544299a68a09b61b2811483a7012c09f91e5053a17c42f9875d0cae007400d856f07b212f411681d300da3c641c382810f52110402681cd01ca11e43cf84b3096e498408c831116a23aac5a4413f8cae00742b78591055a46842eb80591d3204fc77f8ad50ade4684047801d0b22175c025875d00360f641b88ceb0fc609b413a87f306ce039410f8aef01eb0a645a8404b809603d4323801d210a187c8e9801b197a10ec07a428b84020072094c22104460a941b340f58036007407a846b08ba32f2080c04d232903d607a804b020204a400d856f0516050c0cf9065076212520cfc071033e01b2145c6250096006c7c38713270e0a6c158800d0f2a3a2c2c5800f1fca069470e40f58ade012c08080f524c200742de83ef0286006c145906509720ec63a583b108f21a4225cc12902020a2c1f7856f0096050c8328495a3ca517c03543ef8036012c08081290516479411d860d0e264e1c75f87651d1651d4033800d0b06491c687833103ca008c00788bb018225844b3895f12d2334471d8b891a2a248c66f8bc105f242f47fc81d91cf213247a9874b11261ddc1f7829281eb0404094828b009618948f2801d003615bc2eb829b0286159c24a8d2b01e912560fc8567099a11e424e91b309d6278421fc74b07632b64186c7b112ce2f3c36e8ad28537012c00e8713270e0a6a145c04b0036085e3b083b10fd103d60fc801d0ade175c2cb84cd09ae03d40cf85b3093904a6080804b003a15bc5bf91d30c0618142718217290639ec83091a1011e04a4145806b101d0a2e025801b024e512c74583c70b1904a60388f870251085e0808197828a0072080c1970202012c6b987610515065e080865d0cb641940258101032715bc8d0819326ed040632e865b0cae18e4025801d00363e1c2c19185010e491c3d8895f1a2a065c3128101042d065e0258f870f62257c68a8583027b00742b785910203175c186404b803a15bc025861f0c8e173c62e90850c061d0421f8e81039601cc2aa852d0d421a8c26a87f5027a065c0809098887f012c21dd13900390e9629684371425012e0258ad486d30d6c6fe41458ade210c24a404b828a012c21f82b1803a11ac15c91e50c4a070c1d281f1090a0da470e800d0b16085a025c01b16a20514025801d087611742338f150562163c70e81a51b1a23aa158c01d08ce117400d856f0562180a21dc145057210fc8f283a5090a07c4312801b009600749d3856f16c23df45bd806f08761ec473c89690a56331423881bd28ca35c470e93d10622495a242c3d917ad10fe00d804b028a0ae42b786030c0a049c4d2805d074a08bc85382b1a4aa39e2117cd0b09090516025801b028a0ac41178b5085630074235801b0ade3d3415d87ad05620ddc3b1422f828a0da4117429b801a085a117c04b0536051400e846b045e006c31291e51cf2085c3a5876314a21abc11687e51306201c37891fd1eba)) (q (ReplayFast.packedGroup 6 0x18444b0895f12d230ec68a89230b0216842d1908b276219d4569900b091205540708e76811b012c7c386571596052c0258f870cae006c041808d0c7243441f4825f0c2227a45698aad0f6225844af89691876345449185810b42168c6d386750912031c93740f580362b22046c04b1f0e2b1432b804b1f0e2b2c00d86390cae097c0258f87010602340a382ed02962b4c3d88acf27b636f451489e912c2257c4b480f51876345449184890b02168c97d81448297006c0258f871591051e5648acb158a1da412f8acf13d228a456993db155a2d944b0896901ea30ec49184890906477c97d867301ce13ec512408d84be2b4c56487b112c225a407a8c3b190a248c0158acb09122b149d88c79159e2b5c9ed8ebb23be4bec33984fb1ea602343959420828b402c73b404b803600445a8865700962c7a089c41f084a4804911825b028e0eca025c01b0096097c31c8103020f0fa45058b37169241643d8896112be25a461d8d15124616042d185a10cea0384244815524dd040e00d8b0e81ff2d3c82c81068097006c008804a811b184475d92fb09960e54418404b95aa2d4432b8b1f0036012c281849f01ca1da431c808d01fe1ec4587825f12c2257c4b48cc91876321468a892318f2168484593b1166e2bac5a090591d76506c889944e81ff0ddc4c3408d8096140c32b80e50cba196c07f8fad0f6a0c445ae87010536023207fc01b0c72012c3b48b0f0a06127c12f896112be25a461d8d15124616842d1908b27622e7c30891df0ce619d427d85190a9a05545c240f592be34542d08aca8097006c0088b510cae2c7c02580f50d6a0afc00d825f0c722c3c3d88a0b14962cdc5758b4912be25a468a89230b4616846678ebb016e122424380ff157a0f7493483771ca903fe3d889691246257c68a8da7018e03145ba884f0826028c5fe84fb08b103d632b8b1f003618e432b87b112d2248c9d8895f1a2a259c5e789611876012c12f865b13362c3c63c85a10b46422c23c80b7169e2cdc5758b4916823aec6078f6300d22af415b83dd061248ec19f86fd0bce01045cb4069890e031c06293290e161c9c0d68d8c80972d445a78aa7003618e432b87b112d2248c4b38e3b12c230ec65f825f161e2cdc58f8aeb169240e41958b371416271482c867325f608f45ea8f52803b3124588401b803a012c00d86470fe23d1200dc04b00d21d5400d80e50226189c8f2883d01ea1fcc0a240f58226479402580690eaa517c03580f5003a012c03487550036039408991e50c4e20f407f810320c903d60a5801d009601a43aa801b01ca044c8f28627107a03fca2f810301ea51249c3822f0d4a00cc2c7858b09a5052e08991e5009601a43aa945f00d601a400d801d0096039407a81030226052c3aa91e50c4e20f483280ff8aae13a407f414ba3ca012c3aa8627107a006c3898255270e08c43d48a1f0d4a1c6c3f485f906fe0e2415384750441044e08180f500360074025806928921d542b78b7f0c0a371474580670226520c771814b0fe635b49118c630fce1b0489083b726cd052e2b7806901ea37140818b7f20ca15bc00e8113290601a407a804b1b8a040c5bf91d3001600cc6af860528924884092820b011e08ba089c56f00d22dfc08180f500961d546e281130fe61f9c094c3c720c9044e2b7806916fe040c07a8dc520ca15bc0348b7f0036040c07a804b0eaa3714745901d00ca0cac1c991d3001626044b08cd10592023c16381a5005a287c00e80e50c0a4884204812503a61fa4094837e8207012c034875502064794a2f806c820703d403491d300d903d600d804b01ca01a43aa86390cae196c32e80f50fe6040c8c292470226189c8f2883d028b0aa43ce41138096006c00e80e502061d546b686c10ade044c80e94831d7e04f61928cd48227012c6b686c10036007407287f306321ed44b0895f1992345409e844308d61e5435c86bd0e4206d485891208207012c3f9801d28921d542b782a3079e05143d186270296468425f859481eb197432d86570c72006c00e804b01ca01a43aa856f01ea040c8c28087001651d403286a51e72064c75f80ab0bae0ebc08941938d4a0cdc6de81850f6a25844b4896b1992248c41186790a76134487e844308d61e5435c87210faa3d4414183fc820701a40258193003a01a4100856f1f0e195c2cc82d10ac64dda07ac0f50205064e8f285f11eb1040e0818d72828b20f402f829d0f3903d600e820101e9040e00e80f508ba11ac221865d0cb6195c31c801b009601a44788f871316245c2c19475248e019c03281e5004622ec9158b5b0726257c4b48d11180a1a2468a89230e5a1cbc833900b035e20c44748809090e10b207ac65d0cb6012c03480f5020647942f88f5920c9040e07a865d0cb64194034819301eb197432d86390036007402580e500d223c47c380870b0651d403286a500662d6c3da84d109a625a429d85d7124634dc75f40698096007400d856f01ca040c03480f50fe606642358467028a488c0cb86030c1647941548c0b141a108a0ccc04b01ea1fcc034801d274e06648f282a915aa0ea415c83c703e21dfc21141998206012c07a87f3081a007403493a7042239ec00d80e50ade180c3028ee303322b0412592230d9d092e2ae85070bfa1e9426882ab0081066600e93a700961fcc34283c7073e) (q (ReplayFast.packedGroup 6 0x4bc43058da3024a017c0728956805b025c06d804b0036020401681db0ebe13a497792f10c16368c092805f12ea039635889d881030bb41eb91710f12160a016c097009600b43af8e7925de1dec3cc402d81020f6c1e383b70036012c06d80970d820034a3a80672276079401188bb28b62d94016896712be18ec5e78b8901ca39e43a5821681cb0f6c00d91f3078e44ec5b289611876477c221831f076e25ac411918112be2e246d5800d1176008c0f2876901ca48c41178a531315020602580970f12006c06d808122e21fa43f28e570d820034a3a874b0eaa0794011800f28b622ec40387b11c6a0fa44b08967088630ec71d8bcf0b0241ac9d58dcb011e075c35a86ad046e3d1c80e9467073e0b9439c83511b5a3afc24f8093001108de18c823c83af006c72b87b112c232144c58ee51fca24645dc87d6812f2d4456a809703ae012c20687f3079a1fa493d8237039a1d2c120c7b112ce2f3c36f8b48846f0aec1e6913f16ed075e56a8b1f0096025c1e3823703ae2d3a11bc01b012e2c3c1e383e901b62e7c1208247073e0ae45be8383024a431c0e18236848f18443d8896112ce257c4b48c3b190a2f3c5c48d15124631fc2c08b49154e009c0f8925d157a028404c80690632065c7bd859f0dba1b843a781dd1fd21cac1cc87d6848318443b48f150f624d5c4b0896712be332461d8c851a2a16045a487d703e22af45a08137032e45bc655845504862182085c8351062204408580c5217908f63da8961187640e44b489231fae4da42bf4097812e2d42108c3df0055040e9778e54812f2b5404b82ed0036036c025914f07ae1f94403875b00f6160a04bcad5163e2af4108810315d6025c18f87b512c2257c4b48c3b1a2a248c0138b9f0c22477c0cb925d169207c418f8dab011e1ed44b08c3b18f2257c5c48967179e250c55381c9063e1ad45ba884101ce104c4a687512756372c40880c519720be422c81d909e22a340e08e1c812f2bac55e8b49063e1ed44af8d15004e0c7c3da8961187631e44b5882312d2248c4af8d151712259c5e78c85181e2e7c30891df1b56292c5a089431ec6444c2299087012e052e8c0822e812f0c7c3da89611876321430891131ec6292c6d5895f1a2a065c5c48967179e25a41dc901110c221cc04b814a845f321461d8f632226205c42982f7178203140514211963e006c3d8896b104625a4491895f1a2a2e244b38bcf12c230ec3b48807161e2d240708c7914962cdc82c8aeb157a46ac0f892fb04220edc8c08ec3042e1d3c4308449208d085e9d590468423012c3f2420b839a2dda0f8c4890a7907260ef83b905e9067e71483f480ff413c63c87750ee6463c714402b856e033403f40278056009c2d289f88217132c40480c505c103860158027238227e206dc01b0022012c06d80e1079e1fa43b08b5081c3036c02580e107b22b62070c7e50fd21d7440340db81b60384025819e81c32b5406dc0e11f0e0f6406d875d1dd62c7a06dc3d91f0e0384038807500962c7c77587e5144e09e4403810b1f0e2d3c02583d9003603847c381c9163e1f944038eeb00e21d2c2b980db0f6225844b3895f187638ec5e78b89209e07c41bb8e37157a2a9c07fc01b20b2012c18c8bad138a15cc00d86dd0dbe11e46af877d016e03fc57f82f70a3e057c23e41f18f62259c5e786dd08f21df410c40db9566036c8d28a8083933e1c5a4414789221df2070c01b0b3a03840418f8716a1038600d804b01c207e40a38ac903e24344342875d22d22ab45628b6512c230ec8ef844314a62b520ccc1a507d207240e090ee828f012c070859d0036097c0cc81f10ed21d743429169028e2b4c100d0d115a22b143d889611876477c22a84530c2216044af8d15211618f431d8c7912d2248c5c48967179e32148898a29155a50bc073831f012e23b40a5c14b1ef507c602580e1042e2b520e9d41b195624641219062833303d4070c04b07b203843ae87e8820f1ec44b08c3b18f204ec418824704863632070c01b00963e1c0cc81d3169207c45cf8b4f15d63e1c00d87b112c230ec525895f1a2a422c63c8967179e38ec35a804b04be303c185874b275632e4070810683e3012c1ec83e92481074e78a87b112c230ec6428c79173e074c1f48a4b27ca41645a78b4108aa1f5c6c6891902763aca0e9c3d9248106667c38102832f18f48da414b8c7a167c06286e102962de20c9c8710371052e226842c828b0adc1838f5b061d038631e80e716ea23549808e350cd609047d94087890e12248ce404b8036004432e865b0096021ca3a8657248e006c31c918528b600b42c19064805b019c00d8e57006622ec0f28023005a03840328069001e03943f981450f2a1ec44b489230ce614ec4a0875521ed05163d88bab1c6a25a4855844312463e8426840698f6233744b0896712be25a471a8c3b179e34544918e2709f616042d185a11b4e402c33a80c7091204c42c2806922460022070c067006622ec0f28023005a0c7c5b28dab12c2259c4af896918762f3c68a892323be168c66785a120163aec33992fb0886389c27d90ab091214ec26880e5001e01a4004845922463e7a034c0c50912121c0638b790f62259c5e7896118763d8c034874f0dbd02361c68f948097012c7c386571596012c04682ed02963e1c32b801b0106097c31c90d10f62) (ReplayFast.packedGroup 6 0x2d245a7831f1e2a076a070c3d70fc901de06d80ff15aa000403b85730c8e049c08680f5260a038207ac0010c8e03d207fc0ff15a9050e8328a9514be084455640ff80021fd432380ff16921ec44b38bcf02860c448d58b771a6a453a0a1c01b161e2c7c00087f1169e1ec44b5882312be34545c48967179e258466887f515d6292c4e285170c8e19a41008f150e461cac39487cf23461f446d592e70262066441a8831157a234c488914f02861d2c10bd3ab08b104c60478aeb0c6a3f140988a71154e17a41aa82b92219080658f87b112ce2f3c71d80730002191c0ed8abd07ae453c15d874b0dbe367c0e68a8d272a2dda0edc01b161e1ec44af8b8912ce38ec4b08c851876145c0ed860d1cd5076e7b28a4b138a1f5c1cb83950332463c224877907d639a20ccca4b141627144188861018e43620a1cccf1c5a057431f40ff80021fc406d86470ec609cc5b040f587ae453c2988535118e4faa072d35b12e5036e56a80db0002191c1ec87e481b7036c5a840778ae60004323860500ee1a3c2d840db95aa00043f88b4f00021fc400d80db01ca191c1ee91690e9609f45bb831122be1fd45878aeb169229c43d989671c762f3c48986dd154e11e491d9285151a3c546cf40e595aa036c00087f500e20f64775874b01c211e455e8aeb16921b746178b6481c315cc00086471abe21ac2d840db95aa000432380db22d209f413c874b07ba1fd43f88071057607d45bb830f071605141c68311016e04749438b51163e006c587825f0f6a47144b0896712be25ac61d8bcf1a2a208c63c8aa71692168c1f68a4b0bd22a340ac907b0e15036e5a88ad5163e2af400d80010fe21fd458780db0c8e1d2c070837701ca2d743da895f12c230ec63c8b8912ce2f3c12f8b4914962bac553847f039e372c04c870b170103969758e3681c3038455e87b112c230ec63c895f1a2a2e244b38bcf1c7632146648f1501ca43a41c687d70c3618645258b4f16822bac8d58b4917aa4eac60789010031039615c8b5d14962d045758aa71b1a1ae41c984f31809025e04b800081b700041ec80978c8e1fa2025c65d1d2100b63ae8dba8003006c008800115b2000406d804b005a039407a80f6805b000401680db0036039407b8c6922e23164092837d012e255a072c00116a1020e3828ddc8003012c000802d010615cc0a18ad50107006c000802d0ae6036c025808301020f5c8a787e50eb614c429a852b100e180c3058d5f0b62183409280d10c6e17b428780e5250a012c06d808100362c3c9298aa681cb453c3a582bb08e209040e68c0881070004025808301ca03d63af8b131cf10396000802d01ca0f1c775875b169e020c0168573000201cc07283c71dd61d6c00d8b0f19e638dc3d8896116922a9c4af8b8912ce2f3c71d8c3b0e96413c07f8abc81cb00b402580830002039477587e50eb6201a072c573009643c41b74083800200b400d808318d245c462c812506fa01bc04bc83d1729020e016804b0ae6020c00080730efa025c3a5875b0431025e016804b0ae6020c0008eeb1cf21f8400d806f1cd6139495b860b0aa6102a041c001260a00b203dc2b905c90006016857301b6012c086807b270e00040698d5f08f20f7c21f8eea8003012c016807b01b615cc0869387000243fc61e8c64800300b402580db0ae6043403d93870002020ca0680e481074e1c2b9801b019e020c6af84991b0e125a000c02d00f6006c2b9804b1a7a036c086938700020f440a5809701ca4c6432740e5803617b49624097a70e15cc00d80cf0106357c24c84971b461b1c924400180f6012c06d802d0ae604349c381d7265e05bc6af8479092e020c56992dd12ce2f3c6cd801b005a15cc02580db021a01ec0eb816b0c0a182c2718637025e4e1c997816f1abe125c041921101ea4b74569849f0c1a11e426f8769061a25a4662800112c2321452f8923159e27a45148ac515a2311c8fa8eab2226148c134942e8107033c8bd407b95aa00b42b980db0096006c0418eeb0fca1d8c3f9807b0219020e1ed810c805b006c0168083005a025c02580e522e24cbc03740e5803600b404b80db01ca06640ed83cd15922b3c30890650f62258461d919b011e080452f8d21152a4a0419d86aa84030d14066818b022a399c49585e283b7012c06d809703b606660168acb01b600b40cc82db0036025c01680e50332012c5648ad321a2052c35681f907d22ab456b87b112ce2f3c68686111c6a110c4f489a10d6a372c9d58237152a1b540e094088333025c072801b005a012c56481f90d5a2b3c9ed8ac5155a0c7c5b2896112ce30ec6428c8f23be110c3688a530daa1c840cc40e5805a025c00d804b01ca08041e6814b1b99080602580db012e03940edc02d1476075e3f491ef0fc9039600d802d01b6039416d801b0096025c06d802d01ca052c3d88961187603d41f48107820e43420e9c74f2585041e9ed81070b01052e3f993b8820f2b443d88961190a33249cc8ad7026e074a072cacb15a62b145648acf134227a451493db155a4194568831f16ca054c6d5896112be25a471a8c851a2a248c22a911303e2052c07283b916ea132c5cc81071d764754100414b923248c2072cacf134228a49ed8aad15a22d9418f896112be25ac6d58c3b1712208c0a5402d812e036c025801b005a03dc3af84e925de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3941ad810d1276064407f410d86b6029c0798144819b0d6c08680f30322033407f410d81ca0d6c49d80a7028a033622d802e819303dc37c80e506b6043406682b7033e052c04780a701e6076c0f680c908860794100cb1517fa2d5a0f6c5550ab6002c1e48144819300fc07280f7021a076c37c80b7099e11e406481e59cc20f3432889ca83b7052c047810d056e067c07b86f90042040a0a5c10d056e067c07b86f90042039405b835b007e052c49d419f81ca02ac8f185971d36143ca41410d821a329c0c580dc821b03dc37c802101ca02dc1ad803f021a44740a5c177032a2c1c8688b2f162e1ec44b4892312c230ec8e084791afe477c76e867a80430004010410d81ee1be407280b706b600fc0398071031605c449d80a7021a11e425a849d086e052c0cf8e610191067e0cf821b0c59067e0fc862c829705bc94493d916fa2b32086c16f028a023c37c802f08b6133c2ad850b0a024f64081cb2f0f62258461d8b07020335fc2c040f781ca0d6c07b818b1276029c06780cd007e01cc87e816902de00bc0868e4d09a60b640de82df236610dc02f850d070a3aa456a40f781ca052c081810101ca040c1ad803f053e08940f3934301ed052e072835b007e029c079802f021a134c24784910016037414f8c88821b00bc22d922300be0a940864145a446301c02f40fd8aa21342072c0fd0b9603e41ad80e502960bac0cf83c71c1610749448169040a05120cfc0e503330004566414b81ca000401f835b01f2048c07e85d70bba17841c6839f0332052c15587f3095228ac64d83d100a1066600086f7029704a44b08143990a04c66bf939882531ec459740e586b603e407282eb073e2b6a091d1f10de240f2072c5e101ca06940e0812281cb03f41ad803f05561bdc517810d244607040d280f90bc200bc22d8123007e1bdc2ae80e509a1048e5ab87b112c23324091410d821a089420e830503d9043603a8071053e0894028841c82070d6c01f893b09aa134c0c8850901ff488c93a805e81cb4d0c1ad803f01ca089407f80f71d4e079c080c00b091e00ba07fc2b701ef07b403880dc81cb11e405b80e50836242c06440e5816e364c064cb5723822c8a04bc52b0a6e1aa2040c0ad06b217648ee811a80ff0c6c504407780222cc2033caab077a29d445588c11db10196000871f1e82408403a80712405012e01785b4808f065c591402382ae055417b401b80022d4a007cb1522362d1a000c01b002201dc000800f00ce2b62007c00115b2000403b8f8701ed000603b80010c8e01945d8807700ca008c0008647001e011c025875502964b54094404b8002191c0238711270e2b5a007c07700ca008c0008647001e30c456b400f8002191c7c380811862003a011c07700ca00043238097019201fc0258023270a46a4832404b989e012a064c0010c8e15cc4b980e5021a05bc0b580c880ff025c1f480010c8e006c03f8022819330846af860b0b8640b204bc7690002191c7c380812316003a032c07700021fc4032806715ae01dc032806700021fd4562807700ca019c000864703f21ec44b0896b199233444118097152a0cac06440978036019c56480010fea01d403986470ebe45c41f092c109d21fc404b8d9109822b4435d87a71ca60694301860b158e4b4410a93510201032603b801b000201943fa807500ce01cc323875f22e20f841db84e9152a0e4c16382c924b63e541fa92db034a023c0bb8a7b05060d24113821f007e0c1490e878f24b1025e356810280cf1d7c000864725de4ab4a2f806e80cb00043f8807700ce032456b807700ce019400080c90fea025c56240658002191c062857300ca034c08640978002191c03b80670192006c03fc0c505da2b245658ad320ca025c935874b00fe0cac19b814280ff1ec44b38bcf1c7625ac411895f1a2a258461d906502a628a44f489a12302303c03f87290fa2067a062c76122d1025e3d8895f1a2a259c5e78a2913d20edc3f4874b0ec241940a98c0f0dbe099c7ec406780ee00043f887f5001e191c01180650ae6000432390fb09d6193a032c0010c8e30846af85c30d1e474c24b4023955a2b1418f87b312be34545c48967179e19a44d089e914522b2c5698c0f00460bd417b8e6903be031c24388190b41008e569831f0f66259c5e78acb12be345451489e9181e19a41db83bb077220642d182f11d9d003e00d8f87270e395c006800b00ce019436088bb03ca008c0078033063e357c6e9924712ce257c4b58bcf171234544118c0f018a1c8c39491a30fa24b9c07f83b70776025c5ba874b082632e410b40ff9cd20fd43b693aa818b259c5e7895f1a2a303c5c48e3b12c230ec18f80010cd23d9406283b70776025c265874b11de439c65c918f0a9503164b5882312be2e244b08c3b1c960bd476182f703ba031c0628b751fda18645cc40f592a21de203bcb5100ee2b5206dc1bf13a5012e000864710fe012c032407780ee036c00086471c86038407a857312e61f840868be726f614c46af85c710ad03d603b80010c8e03d42d58aea81eb01dc06d8e4316c22d2458f80010c8e038455e831f19322d3c07a872b03b503d65a48b4f00362c3c58f8b6512d6208c4af8b8912ce2f3c4b08cd118760c7c1f4851701ea080439487cf0fa203fc6d592e7077604c443040ffa3020bd40ef819881eb) (ReplayFast.packedGroup 6 0x297c53d8ac71e2e067a128c05306e6094403543f982e603321f3c65107cd0fbe29b80cc87db1ab43998f8887cf194c11b43e58ba2300208fd05515b60aec08f43e1a02e129a1dec5d50cdd0ece35686d10da63aa44eb89a30a621c621d8c6ad1f320ea6232806a874b1d5c3ac823684e71d34a1f877280e701cc139438986e216ca1c0c80d08962e621bfc2b906e21eb41bbc6b100d50dc62ba806a86df32ac6738bf886db3c4c2d2436b87a645aa1b4c0a9029e16521b3c5d906b202ac08b43658832517c8f28fd0826704cc2c2435b90ce2bc2120c2911c821c84120401d803a2c220b5c389070605ac1f2430d882e43f2185cb3d15e22d5411ec54904790c162e88ffb00d50bc68e9806a85bb241447c8101103d035e1a081c104ee0adc0298d0501ae16a472a4277856e0d04029807102de07a486640f9856e4c3c02980f9005e2e841b984650da909662bb8c5e838f15c4035413d84b2071a00ec01d0ce501be8108277078a08da036ca75158604f4591406b80d601bc036823685b748041e2842285b31bd42ec90af00863382169c4f71c810b463f78c2285631f2490c8f54855b175c653835523ba4452153c33f1f250a8e2e78ffe85434794a41429f80020a7c38c8717204201747e9429f80021ce439d8fd328750a76330865f046d0a6e8f2907285331bbc6a142978de24202145c2370ca22ec213dcc350d7109e61ef8236825b04b40ce815084e701d41f2425594de2d2c59a8d8915f909468e386d0849f1604583424b8fde4e1461282479e7a08da120c81d1faa3eea11ec1850cf508e673786e2846f493c0008f6c845f1bd462d421f843e1f1a112c36117f6087e3e486f51009086e3088b1484330adc8a6416586b20adc6ff8f9302ca11da10bcc870f6108568ff859484230d2c77d420d8ff6176c9a94207809a053c358850f0862083402f42058ae211942cc804d0dad08063fc85d906be3ed48e787cd00922c8c5818b4d0dce2a4424182d3168d07f6239894883db000455a8ae3165a2cac3aa8d6c83cf28f40008a5483cb2b0c0edc0011569067e1488549006e061433d891f1242222472f8e3b1b6e12b436d9048832315b42ec8081095649b4880850f0c6505fe02c863282c33c4c58b414b94ce2c646d98ae0828f1bd461c414583ce30220a1d0eb19ae0e12098caf1230e2aaa086c10d01a9048e2df856d215a2fb2086c07302e2340c90b41078ada4982081c9eb1bf2517a07fc7251b7d03f64828e2e81ef165c2b68ea481e715ec2ec90ed1329032628587a72081029e3fc8cc28113192c917405181122572019c171019900c6064835b01e6023c49580330bc200c40108161166231bc566403181920d6c079808f1256062c05380ff007e048c01985e101ee0694018822505560a7c028895711d601bc7728d8c80a3116c07e800c806303241ad80f3011e24ac0c580a701fe00fc018845b0206014407ec48f01f9040e01985e10bba03241ad80f3011e24ac0c580f7040a040c08380a701fe31b420f80e50ffe09f42ae879f0e6a2d4a083c0330b9617740648cf101ca01d413e827b019a1fa2081c0f3011e03dc10280c906b624ac0c580a701fe00fc09180330bae17842e585dd07d20e7c1ff841518da039403a827d019a23843f38b1516ae1ec44b08c3b020d03de064835b12560bac2088a2e814f03241ad80a7032224aa079c0330bae17742f0810300022c545ab8b3d0f62258461d86110b0103961ad803f19c100ce064835b007e045c0fe810d011e02ac07280f301ee00cc0a1800102fe00840984143828a04c687e84d3172e1424014805e8067032401f835b022e039407980f70156023c08681fd006610e421b81310286051637c8102828703241b4803f06b6045c0fe810d01560394079818b01ee00cc21c8437026205840068297053e43f47268225037a0b7c16c8051144e09d402f83810a1a1c6c56a4131800205fc01086031a8243f207bce630b6d03ce01f835b0192045c055808f021a07f4079800102fe008407b82a500be154426b8443040103de064803f03fa0d6c08b80ab000205fc010810d044a28bc01881c1037a4bbc24789ed24fa017a079c07501920da41ad803f01e61be45238f0b08363382079c0c9007e0d6c08b80ab011e07f408140e581920da40bb803f06b6045c05581fd0c7203947aa86f9004243440948969124635fc33a40e581920da40c5803f03fa0334a06803f01920da40c581fd019a039401f835b0192045c0558031137e03cc37c8021119103ce81e8a4881cb03342ba85b4819b198c0008666819303340a180c9019e03dc37c802101ca043409580d1007e04c40a2814704f64cfc02f802f08b6138424880f30881051e00583e709260e7c15c83890462017c017845b1a0d04c61e7800b092604c40a2c575005d050e06680f70df2008459883c715a904c632f85b0821b0d6c0538191127503ce06485750922033c06880f70df20084072803f0f5210d40a384cf0a52002c02883cf267e19942ad9224819b03dc37c80c901a21bc481380cf00421bdc072835b007e033401784910aea133c29d810d00b601742ad85510a0204ac0058441053e1ac40a38b7d1e2a08e431c80f3083a0e340988977197e1ec45a840f38f5205dc079927905ca081c1c682810e96050c48e89510ee62d1433b8b38821b)) (q (ReplayFast.packedGroup 6 0x92c02880d70f760544566806b01a603547ab40d38d5a061c6bf8d2f0e422e8c1ed81211f321c242218387071a034a0a8c6ad0ec211bc7cc82bd0862476a06bc18702960194399801d0236173412580a906c61cec15a8c250f8a035c0f5814907b21d84119828082930a74096cd47046d046e0598065029600740c3873b0e721ccc3908acd019603ee3f79385055e03ea089c7ef270a1f843f2875f07a208da07dc7ef2282105c9008fc307dd02ce376801d0d5a02ca069c8db0afd02a600e86ad01521bb4059c4951f3102a6054818702960194316801d1a5e1ab406984090b9a0dc43f787bf1ca20eb405940d3815201940a5801d030e1cec39c87330e4217941a680cb0fde4e141e682af022502a60c3814b00ca0074399872102a202a403c80cb88e22b8c5928d7f150a2a7c07d8af68153052c032873302a2061c6bf801d0e4201040548b2915c607fc21a8579072625dc4be88f91046113c6908a68815302a406586ed0296007439d87330d5a3e6418180750ebe0e7411a87e90e3e0a7c29284d481971bb4054814b003a1ccc35683d71f320c0c158923c81530dc42048151030e052c032862d003a34bc3568e510f5a0eb403580a91f321bb43de8165016702cc096807107be034c73340a98d9610bc3e482ff0b69019669786ad0236071c0ce80a90292052c00e873b0d5a39443d6806b08ca3e643dd80650ebe1c1c24d80ca80cb01943f184e724c5067669781c707523bca0a8c7ef1835052603c86ed0baa11ac0208ea5077902a600e86ad01521bb42358f98815334bc35680a9023730342b685bf1de611944c240fb8a923b2c72040a99a5e061c00e80fb0fde05442ec80a9008a052408d87bd07610526697818701f61fbc0a885d9015205241d4859a82a32c5c0ce815115b906760f28af7150a2ca44058a6882a32ba42b48a6081f734bc2fb837901f61f8c3af87070936054207dc18701f60f1c56640fb830e2b3400e873301f61d7c3f0852f0a660546065806a82970a2c208401d830e007415c8acc81af2b5c3768d7f06e62b4a028cb0d085a2c2200ec48d030e1ce439987210d5a1f2c3d680d700821044825828b0932105c00e86ed06e209dc0288d7f0fc201ac21984391d4a13443df853b05ca023c2388a85160e2b8c8a48e4080a31ce4825883f0dda1ab43d68371019a14cc294849509a10076208848d0e72412c24c84170516035c02886ad0f5a1f2c0c3873b0e66007470587e90c620dc413b863905ca35fc188814b02a22aec5378ae9166a36d458e415182a22c8458c8a671506067c570415188e237245cf414b95f22bd45318add1b6a2ac200ec01d0e721ccc2468411051615ac82584990d5a1eb41ed83d90fba08dc0358439087a14e200ec733091a104414587392096126420b80d700a21ab43d687cb030e34bc3f187e1076e0f6c1ec8639033a08dc1b882770a5e206c3168d7f0e3e0df40a8808f05ba247c00e825502963e1468b44998ec21d7c384823707b60e0a145c7ed09320f6c1ec828a893b15247208a8489331fb43f287e30ec20f9a208c187159909de791806a81af061c39c86e515990146356848d0f5a1f2c39d873906824e4c812827701ae01ac372843d09320f740288410893308d411b875f0e3d12360c38b3086f316fc2b68fab0d963bca10dc21b1679061e013804780022b6a013c02709660042013c4991a5e049439d8027250619243228237093a011a034c1a50d11011e9758608804f00045ab84b300021ccc24684991a5e1ce439086ad096a009c59e821b042d009e0008027261a0494000938b27a5009e0928001025e009c9c58aab07262bc2013c001008e05cc01385870cce15cc254402782e60e3431c80010c1a01a442a823718d2009a034c5f10c1a18e4000806b06f2009c38f827f2305011e1c6863900020e1c1c282330e1a1eac035860923061834013c7b512c2257c4b48c3b19a234544918c1d004e4ec45aa8aab167a2b0c591804719ba0e4c0348bbb030d12d60008b14896734bc092873b0ade4794254c609093b13ac03544999a5e049424c448d9a5e0494246849984b201aa246cd2f024a1ce482582b910aa20fc11b82b925de322a044c5c30111061e2d0857f0cea19cc71381870a3221a446b848c80a71ea4029449588be01aa0b2c0d1069a01140b292ca86cf0d642ec80451c0a0d9c0b180dd032315b40c88dea892302ac9a8448581a2048a0e5c1cb083226ba23ec3151f5111de0ec8315212911c62388b5483370c2408c81171ebe02a40cd4475878e10820c8c3590b9a44040c886971c0911c60008b2c88c315bc8f285910b2a3b1c233863088b702ac8a2444b8dea0d7402487f90556175416c80751d4511262df8146887f16fc7d587c906ba201220ec41d14ba2a4c1948aae88772bc459e8f8115210cb600d8b2a83ff0cb453081ff14b50cb621d832d065229f221dca97066629da21bc65f1cb910d65548a7714b62a840cf8a98885b2c4456f8a8114ca2bcc576819e884b1d7c3b0823688473134446441d96e63f1c54b441b99722ca220bc7ef1165083e038820e805b00b4205424980421b42088c2bb083a0444124838282230aec08882ae881b0004548440b881a46a42054415904208f2208ce55018a0dc49be440b8ca208da204cc25189e3a3c11b43ff8b8a1a4a1b9cacf158a) (ReplayFast.packedGroup 6 0x14e0558438806f01141f280370b9a0b3c58a856d03223ddc1818485069a37d46ff80d11f4a3bcc816816700a614cc88a839d0cca1fe4676926705020cb437f873b0d3106460228037059e2c540c88aab15222b0c18a856d0b9a2c0c5a68347168e4abc23881b508fa0804443893715e211dc7988393094652021a3c045006e0b3c58a8191065a2cc402586ad00d62f3405f42cf8af601da01bc07715222c0c53a803707ca2cf452a89d1142a16fc2b684bf085e16d490b80b70c720d1c57881850666132442d885f10ba3344471891f09823e6c33a8b4d0c1a2cc430b8fd11d1a110c0478997099a1b9c6828aab07260b3c8d68ffc899b41e45a9846f2805130659e8c1316a90d1e2b685bf068e4c24640832d0dfe1ab47288198885f1304217806a8993061419980ee898315b42df84bf020e4b4c5a944bf8ada16fc53a8b0315222b0c19084bf01aa11e45a681d909823bcc1a184c90dce2e92264ca91006e0f9459e8b55065a152402884ad0dae239c0d28cfc89830ea425fc4bf01ab15b42df92170b6a05c406a44bf88f22a445a38ac30ada16fc25f8aab1e6211f449b44bf95b60dfc5a943e5952212fc58184c116aa1fdc03b85d1169a0f9466d836714ea107426343e5897e2c0c54884c116aa01dc5a687f715560f943738b47036a1324591848309a229d47ba8ac3099a3cc4578893719a223da268cb55169a2c8c24183e50dce2d1c0da803709a2110c8de8b3089a3332c35e44c1865a13045a38051065a2cc4008861f03f9133e0e38e50899b2b0c5818f6b0c0229d2264c4bf0839131e59186011585130625f872309810dee22186b5160608cc1bd874b2615130635a832d16062b6c59880110ade187c9e791bd083a110c83c8b230d725074494823717ea08cc1bd874b19722d3225fcb31002246f425ec45d00d512ee5558adb065a01dc25cc2b904ed12de5488af1064e2d545a3872325c512d638c871d0a6213b21e9c38307aa0f4c11b449b8bee126c364880489672d546bc8b3c893b0d5c77d449b8bee279c402835306ba01040e24499866600dc0c28549198a239449180f11f7608f40478d6686070d34181449596464ad4561448d85720d0c606445b86a6350a040c3590bb2020422d446f8576113e739806a86170c2c581443d811e2eba21cc3a90b2d0816173820505d510de3b98779047e099478841c588d61bb42ea84d709a6149c0e2443589063d3a218d44b0e6a18940fe42058f520814035442d8fc21f8c1ec829c88471fac598441d8b8a0a2c598864312e2187c0084411851601da205c28b16610ffe3a792e087f71f8c3f083d907cd0a2e145819887f3044c196428b85160cb21efca69013e2c1a107c7f9068e083c30393131ada14dc019412d8eb604b21e8c64b26550f2e3f582cd086e052216dc7fd0556158472c4247a6fe10dc123418f831e1ff43c5855f05b50f26299852d0c0509c61388236877b196432a8236875b110c79f439d87920f2c11b438fa1a60cec1e08ced16fa05a60b4812a86fb19cc33a84f91a990de63a6876b1c6241b21b9c52f07f10dae0e38fea82f30eec0bc83fa82cb17340b241178b02023c1ac8ddf022e05dc05b91d10cf5071623593730ace1b6402e81c48193135c269852726e6159c064908086c717646b7421984320d0e357806a860b1fac85743038bb21f220ccc19915b50bfe27f91f685bb148c13284ca857b390486d920c856b4b4c19642b188b223442a6416385561fcc1e68cf10562326c0b1924485630f341a1841e855f186c31742ad8d761ae40d78380854f171c7d242a3894215fa150d423265104062bd8100853f00044d840b3838e02ca0fec00103f90a6e000918c8533071c18242818ade0a6a12ac611042d07fe01882ac83d715bc150419f800246fa0cec2bb06d5054615b82a6829715c47fd41218666067a08dc3711c6d03ee0e382a2819701d403880cd018902a63fa8c4f081501560c38b310e421ccc697812f030e0074028804b00aa02a41458acc815335fc0548b2d160e26d454f8b29164a2b8c58b80d3023642844bb897912f62bdc47c8e3b1246372492e863d0c7627f457b91651c5235da02ac1870d5a01541b88e51159901560c3804b019635fc02886ef161600743908b31049603ec54f841d01a6015207dc18700962c1a069cae322aa29a2065c0510dde061c1ff8b3080970144377801d00ca071c0658b0b0b7e041c108846502463cdc02540cb80a2367402886ef030e032c2e886931661032e06581c70d5a394420840cb80a2019400e81871a5e04bc3998721019610745968b25162e26d451e8a9f165227f455a8af702c22b8c53485490726061407e91430d7e230448f861507760ff48028e288197061c02880a986ba0a6459840658dde071c1de4051830e2cc420880a9030e052c032801d1a5e04bc399872100a2032c1258d7f164a11c43768ae3023625dc4bc897d113e22ac72f8e3b10463dcc069899f183a12747b28a9914fe0e3c148856480ab2a845358ae5013e0152065c05100ca052c00e81870e761ce4399872101f61bb4065411b8af22a7a06bc42303f5034e53c8f7f156102ce23784331f31014600e80510f861fbc0c3814b00ca35fc39086ad1f32110c583857f11f225dc6c040518152061c0a580651afe007439986ad0166046c2e683710f5a))) (q (q (ReplayFast.packedGroup 6 0x111c9368a75008e069452a8a15073e0ae463382e906220d3c19d808f15222b0c0fb8cc701e202e40c080e282672d540688723000a4a844b38e3b16ae04f458184b3167a35dc132854912c23214598856f12d2248c662895f171233241f48a1516463f9435c84432262183466e87d70cf607ac28d863d026504f65aa80d1000a4a844b08b3112d233144af8b8919922d5c09e819d0e462cc47f286b908864e9c53a81eb834a2c8c56d839f0572319c1748311069e0cec0478a91158612540608d68833b1c8c35c84431ded04f600280d1254225a4491895f1a2a259c4b08b3d16aa1c8c6428aab036e33245ab8d8d036a2a440ce813d164506de1cd86170fad04f652a87231b1a06dc0f78e3b07d2285435c81eb09ea3ee427d813d0c7a0b74132927283d707bc24f857b1c760fa452a89d1142a20d421b88d308ae389c31e8f5322de2d320cecb5519922d4c3918b310d72110c14f419b987640e2068cb31168e05ac0688b5303231ab4124416b830e2d4a0a1d033019a180a09ec7b118521de2068c0d10752086a07bc6ad16a503462218b57075232da002cb5701ee2c0c0028b47027a034423592a681a303445a3413d968e110c068cb3116a6008435681870da100165aa80f7160604f45788b57167a1ec44b0896712d225ac61d8c851c763314491882315b62cc40a180051b1a15e43eb8b53034a2aac1c683970572034458a93df0b01034615c844314aa274450a93a705c629d41748311030a36f4047867b0c72146c07584f52442057402e8e29288100162218af10f6225ac4118969124633144af8d1512ce38ec4b08cc916062cf452a89d1142a183410d86110c2e18540b58aab27a60e4c068910f106a073c415885111a6023c01e84570b3600142de80a51646061476c8eb107fa404c714416b8ade185430b86110c1a110c5818a5513a24e9c53a90610b320cdc0c28b23011e482407888351056234c01e84571c8219ac71341439a222d5a09fc60d0b3504f607b8b5516a61c8c5a386ad0e422c0c5ab813d162a086c59880211fc21b4209ec723168e1c848408021166103de5788b5716aa03dc5a3813d0e422d4c3568143155604fc356872b0e522cf43d889691246259c4718c8f1c7615245788a5513a228540d281c103862a4419a829106b609040fd826914ea2cc40b5821b19ba19ec1bc81590a4648120b5c0ab23ca468493b844307c22c8a0a1cb570f622584668832b07262dbc09fc0bf166104f607b8b4716ae2bc4598813d15564f4c1c98c6116a606943568187017d04f607b8b4716ae2d543d889671c76127c21d8b3100422b6c15c813d0686101209ec0f7168e2d5c59e8b550f62259c71d849f0876070459880211aee0a0c4b4892312be2e245788a5513a228540218a750442089c0c2830b039a0cf426086170c2a2b0c28d8e2902ba057c71940f796ae2cf45aa87b112d2248c4af8d1512ce238c71d896119a2321424f8af10d6a1c8c5988d77096610ec56d91510886003c22384511fca04f407b8b52827b0a3c39190e50a9229544e88a1506560e4c2bc81cf035e183430b808f106220d42cd8809105642e40458a75007217042568b230a42168c31e8e2881ef069424f8af1167a2aac15c8cf514ea061418584c10c1a18e417840d18e46456a053c61f024e1924629407380aa1ab436986d113ae11a422f84b4806f1bb4639403587ca00dc01a8073093601da039c035006e01dc376846b14a60cb201ac03715222d1c0398aab00ee17540538af101a21bcc01a830300820cb456d86f306062aac57883930baa0c9c0da80f7088630da07bc2bb01ee135c8178557028606741ea8236806b0e4c5a38b4d152206d456188f7290222842218c8f179e11dc798803508f2134a068c0a700e612dc55540a7806e01cc03b85d5014e0cb45aa8b31033211bc957407380e60ae456d407395b601cc1bf832c80e700dc0398b3106b200440f580ab1a02442a039cb23027a2bc454880d115860c6c5a681d9168e00dc1f28b3d13a228540208a75030a030459880110baa15bc56d819116aa01cc29d855d0aae412c09f83b705f622bc6628923010a1a7c33d413fa86e0e0c1c28461045a049c11b40738de600442b785d5220643f426a846700ea01cc1e4853520962f7c0b5813f23c90646060831b03b20a4439191b106de3f244a788bd03661d3c15e413d832200dc5a3813d0b923a5c19683530f922d345988011033624dc6648de7053d066e2b986e10dbe11e43a585b506ca00ba0c8cb4d152207640688ac2827b04f456d92e500ed04f601b8a91169a29d40688ac300ee175459183530f920cb459881910c7207e49108f01027a0a6a0c8c1d901820c8478f40d1966200442b782b4806f0cb45988b031522034453a8037169a131c08fc46f15b5034601b8a9101a22b0c03b83671556064408f81b503362bc447b88a1179e2d340ec8cee833717641af87f90f8d047e196807703222d1c373836315e20344561836715562a4401b8b2316061ab439983ed169a06944eb81d90906047c47b419181a201dc1b3933d01a201dc1b3832d15862aac5488315006e2c0c2ec8b23169a01440ec848320aa1ab403584650b2e1b5c04781a513ae0b2c08fc7191da62282068c077069a01141f285d901a20cb456d82bb1e4600bc0cd40d19eee1fe4181811f0dfd) (ReplayFast.packedGroup 6 0x442e8897f006901260248b470022187c14c4049802246f42b7861f0ba21ad41969079279e500c81993eb046e2c8c1bd872103f9004603b832d006a00445a380298dde012c35683a90da10046598804916aa1c8c5a68067164601dc0148b3d002215bc2c884430d7224c44728e39097a2c0a033c07700920cb45aa8029167a00d421f856d0dde1be45a38b030e462cc400885910396379c3a5867c809301dc5a98b31005200d40248067044a29d2033c011005215bc2ca80350052037c008814701b500a603b85d50bb2010c01a802906ba019c3fc82ab045e112c13e82d880cf00a41f480770af626542ea8b03169a120c2ec804314ea2cf401a81ef13a229545aa832d0a9201b4561806715562a6c5a38723166200441788639086a371c48189070c2a185c6648e3b086e32aa042c6ef043100a603b85d900522aac033806d865a047c5984029967a01dc2ec8a7515e206145a685d5160615ec4ca8035166200442b78029065a01b456180fd15b6247c159921f0c721302036c2b7089d00a65988029056e02c2014c0350dea01dc2ea85d900860d5c0148b310ade00442df832d15b6487c2188f2b1961019e5a68a75158615ec2df85d501e626545818253123622f444d885911ba019c05f88f715e1019e2418ac314ea0c5c59e82bf006a07bc4e88a1514aa06940368af1030a02146a98d49200a0b1403383fd07720eec0318b75112e2e6414a8545020a08f2036c483167a0afc01a806d16aa0cb42a484a708862cc4008856f2342036e81784a8817f2b0c03b857b0baa2654581859d169a29d418b803506ba127c24185e504a6226c46e82cb058e0e3406d87f90556112c05f841e81b7023c59e8b550a92129c2218b310022468205fc27f05b102e63fa93850fea01f48d4875f046d01f63f187e1079e0f9a019c7e30c0e1d7c019406d80921bd41ae82ab0bb217544fa40698f62258461d8bad017238d200dc001002200140008b4d2506187c0008b1500222d5c30687b112c2259c5a98d7b179e110c036401180120004034832d00222d545a38b4d0e46006c70d86b9088637648f2806d820601aa00dc00100122d1c0348b55006a004403684ab15561764391861f167a479411d832d003618340f3891f12a625dc2bc8af1054a01f45918b83160635e43a5945f00d501f65788b4d167a2d5401a81ef0c1a28542ce807d1606152406d407d8df200fc0728075061901b6000806916aa00245a380110e46187c59e91e50476189401a801b158607bc3068a1503ce29d45a6806d07d20d7403e8b23017e2c0c2ea8eb881b719cc3b987790c7a1d3c16e9272817f152470684830e9e1d346e3863d0996224c1498d7712a624146a5407d800200d40f3860d0012006c034801123ca189430f806d06ba2d545a68b3d065a10fc2df8cf916062f8406a85490c72195484d8673092e247c6ec810280db2d1c5aa8a75167a15ec561803515e201b44ca8b23087e035410f909b06ae041a036c185063a1c8c11d8035142a030456d82b3155615e403e91430d7e25dc4bc809b0a86151c1dd8e1b115638ec00c4069802200048f28adb16a61cdc14d401b8002006c15d8ada8037004400ac27706590026000800900d2005401a8211065a1ab40c386d10b12004200ac00116ae002400a801b000a1ecc4b08c3b15b62d4c35685ad1626493c1ea87890c7217bc2f881d1077a2c8c9528e3f088611e4220806a8037000400d4009801201a60008021027a00d2004c00101ee0024034806d00220cb48f28187037e02fa036c001000a4a0c0df8133017d01a60008035000a006e941813316a60a6c56d40098002005400d8b5700122aac447928323ca2cf458a81330da2110c02740098002006c0048b568037000401a80db002100260008009029a2c52004c00100d205ac59e83e915862d3400a86b50c1a274450a81e70af61ed47eb8adb12c2259c4af89691876066c68a89230266006c2d68b13046e054c3c486390be20ef4339867500da1c7459192a5231e037c11481f1199e389c0048f6716f206ac0d1416b80024a0c31087fd05521cfc3ce87a517b61a5456d818f28e608da034c001057e1da400a81e715e20e4c0ce8b1500222d5c0b58b3d0c460004561806913a506760008ac30c4e036c4e98035034a1a245ab416b95562bc450a87b512c23344918813081b7479431380da829b47941d48982827b1bbc0104015802a04ce000816a802b000400a8aab027a0d0c05f81bf23ca00445ab802102661b4209ec03515220cbc5ab40158622000400a814d038200d45488b570646008409e8ac3009a0b54128414da4f20bac02680be802b0c44000814d16ae00d437787c5093a1a3c2c58014829b05343d7819d0386017c289850f00420d0c368419d862200040ce82e30f5205ac05f419d809a0d0c05f413d86220b9417582b703822b0c1918a90826700047f183a9162903460938bc6817340e488f4047856e4b1a002c00507d22d5c5aa8b3d14aa27440688723254225846648c3b008e2c5410d82551b1a0bfc1218581123227ca023cb55000a034495089671c7625846428cc90e462d5c1f48b3d14aa274409e8b030a92011c55581b71fca1a046b58436808f2d540688723000a4a844b38e3b16ae04f45818b3d1aee25844b48cc5199204cc5aa872316623f9435c8d6b0886)) (q (ReplayFast.packedGroup 6 0xc7c40387b30cd22ad418f8b310a2e25844af8c3b17120bdc05b8b29035631ac0448b0715ee4594061847906e216e2061c95f17120bd459481dd12d6208c76182f712ce2f3c4da807703be03b407281fd11d2030c26c812f088a21220efc96b1046392c3b6919083572ad418f82f503be0bdc4da8b170356031c2438250810f1d7c55a86ad136a10b43f08b170c7214bc38b805516522cbc18f87b312be2e2468a82f5010e1682128c1cb1c7d085e5668b2b08e2094458381c71662085c7058ceb070a0e1c54f8ab50f5201ac1198319046e15641d6923c84a3094410bc38d042d09465958acd1662382c1c38a9f0466246411b8b9f0ca248f2038c07500e203320f0c11f11020782086c10d024508b6128875f04590356287909b01a909c67468fd1011e50b40914269977a0edc497801084cb176402942519e5e0f8a124c1c70b3105fe2b6905e80bb01740bf423b87ae0bf46754053838e014a117c0cd046e4d6c3f2420581560d540e0820484331bac19e8218845b0f7413c4229838e2752112c001002108863a78a06843f2ca46678af681b30e4406c421b825e0392106c11501c9079e0f38436814f079c05383788403029c0f3837c83fb029c0f383fe83f3079c05382ac81ff079c07f41f783ce029c1c041f183ce029c7fe41eb83ce029c90241db83ce3c920e8c1e72495021e0f380868217029c0f3810a8397029c0f38818837b079c053870e8357079c73441a383ce0a820cec1e71e21064605381e71c51063e0538d3e8317029c0f3906c830f079c8d7401983ce029c00c416d83ce029c4a140e3814e079c071416b83ce029c86c414d83ce1c2a0a3c0a703ce35420a1c0a70b0904f605381e71fd904ce0538f528263029c406412f814e2022095c0a703ce2dd208fc0a703ce210208ac1e7014e132a073c0a703ce039a082c0a703ce20da031c0a703ce018a07cc1e7102d03de0f3883881e7079c41a40ed83ce2e62072c1e71061037605381e71e11025e0b683ee80b3025c007805906a2037407240db83321fcc000835118de0f1c06d88a7031604aa072c0011afe2c1c6d5808f00f706641cf807a81bb0d440ca87f50332036e1cf847480b300041a885d701564b9402c82e701b6488c23385970b361e9c02685051d522caa06dc0592579025e06d83231586036c19181da80fb06541a880dd00fa045404b82d701c903764e691a901b9016603587ab01560162072c7f52352109c138842081b700c420680311509034624c888c817f1f8c3f092d9053902c61cf82b90b56476414e40a7942a00044fe40778dba2ca2037c6191ec100960f38013004a2e6a036c3130d7d01a60e380ab19ea06f491a40678ada17647d38dff02ce0eba032c2b9219a07a403a827507a5016e1a080f91a09016622e8596809306947f24021856e42ca00dd00d0ce9003e56d8b531662003c00d81fd05364a0a00dcb3116a6061c56d800f009220f4861801b07421d241ba844e8037430c0088b5716622d4c0c38b4715b6003c024883d0e42008458a8a1514aa01ac00d82bb05722aac992930d12c2362c6648c3b19a21ae427982c90fa64aca00dc01b255a264c11983c30705006e275945f26f24ce400d860280932cc43118125218612a201ac6b109d611cc2fa9282801f008458a8b3116a60fa40088b57167a001410d8035001e1ec471a896708862f3c59881fd169a18dc024874b0dba11e44f5806a80930ddc4ec400f87d22d4c5988021162a2cf40088005043600d45ab8e3508860644010821b162a00445ab8b3d0f62258461d8581011e38d45a98adb1662016ca348ac3074601641f48005006a1da450a8a55168e003c0248aab05723e34a2580d100de0e942ab840305c901263d8896119921cc435d87d10d1100d60088b5713a2285452a8721030e20f45a3812f1b1a38d412a8455048646bc0d7806880432cc45a98adb002215bc0248021000a20f43138125095100860088b570f622b6c59880a70ade2d4c30f93cf046e0f0c119825f0cd200d45488021160600445ab8049030e2d1c390857b07d2274450a8a5512c2259c4b48cc9190a334471d8cc50d761ae46b581a50886012c555806714ea01945aa9425107a04948fe40678c3e15bc2e9859080cb0cc466f801f121e2e6421b87d70a8212941628b7501da0554078404b869e319a01ac01116ae2cc45a98adb0092061c5a387210ade1a0455592e5073e0ae453a83390f7236344b0895f12d206946648b89198a0ba435c81eb015a110c41e80050c3e5042010cadb16a62cc4024872100222d5c01a8a9100422d1c3408aab25ca29d419c87b312c2332435c8443227239ec41e8004809307f414d91e480431ab40c38021210100d65988b53006a2d1c37886ad030e420201acb3116a62b6c0088b57006a001437b82ab289251a45a68049078a0f0c1d282370aae1ec43cf87a312c21c8420386cd19923bd435d40498ade0044218932500d6259c22e931909d627ac5e7848f020647940a14035966215bc5a98adb00222d5c30f80a7006a4f3c92780490f66258466486b9088644e2024c01116ae0c444d48ac3261a0c9496b8a74806b1c8439182db16a9004603b80350092012c5aa832d00ca2d1c3918011041a2bc425d921515860c4c15f85db166242648de808f088609ec098404980ee0044024840a8097) (q (ReplayFast.packedGroup 6 0xa3c6648c851ad647541cb80ec80870074593804500522c1c0578af700221c8c3f78ae306ae26d42ec87bb14d2010c0c28415037a0a0c6648a37044d01160148b07015e2bdc1ab8c7d0f8e3a8458b8b290ba2010600e8b27164a2cb400884830e46371c6cb8d4480530074593802914d200dc59280451e162bdc02d8a9f1d4237ac59480411659016e0328ae300220074593802914d201147858af708a6019c58b857f11ea34540cc805b0b55019e0328ae30022092c1964065805229a40228f0b15ee007459380650b9a3a0c4e78b2c80cb0e4c008801d164e00a453480451e162bdc2298b170afe23d447c8d1512ee4754596812d00b718e410f4045808a01562118b2c808b00dc592802914d200745938723225647ac57b40419c8a2c5a01bc28b002100a60148a9f06ae0074593803715ee1be465985db0b922c9458b8b311a860c045718b2d165201044678db3156a247c0cc83d7120a32d464840418e4606144da863d0082247c4a989770cf608848ea9113072e04ca020c63b0c7a1c8c06f89b51c3623e44828dd90d721aeca0d8581089a06940478093013a4d740d18ab506da06b40e9814c806f00a454f8037165a0c045984037803a273c5934029813e0074593803715ee3f3c0208ae311f225dc00e8b2700520e4c37a91d51659010600e8b27013e00dc57b8fcf11f62f0c3078e53165900de37c809f0b0200a647f88f9114a25dc014860f15c60e4c00882f3060a2ad2014c01d164e2cb4391857900222b8c1ae8d42803b00dc00e8ae30fde2cc200ec0370f5e004414587eb00522a7c00e8af70dda3a54022804100aa39fc23580c880ab00dc00887eb008a00a454f801d15ee3a5402086ed051601543df806508860d0c02d4065936a00dc008828b164a1fac5968029153e007457b8e9514d201145428d7f160e01541a08ab50afe0ccc148818511fe30ec411891d1f1e436c0bc882f0cf60e54099405b93061b4426b805b188a1d1202dc6d109ae134c39c904480ab00441458029153e007457b8b071afe1bb41a1832d00aa30ec080857f0332023c22182b90da20b941d38d2e80ab007457b86ed1bc62c5c008828b164a00a454f8e9514d200dc6bf8045150a0ccc3f58b2d052206144da88bf123a3e3c86d920b0cf64bec1c68395076e04cc0cc882f00ca2ad2022c029153e007457b86ed002200dc3f583e91966070409784c506861b5200ec029153e127c00e8265008601141ab80851535011601b80110fd62cb4594828b164a00a454f801d04ca29a454281210c1a01143dd814b00d5014613b8b2a808b00a454f801d04ca29a4542803700221fac5968b2905162c940228ab50c022c5c2468198808b016c0d281c701a233a200ec49f00522a7c01b80110fd62cb41458b2507d235fc02a8a85003a29a40908b28803b00dc00887eb165a0fa40148a9f093e01545428291051635fc5928b2b0d5a0114583854906b200743dd8b2900a201cc99086d70362069434c80790e32019c55a81d90636035c03f40678516019c5bb80cb046901fe0ec831b022d01e63f58b2d05220a2c592874b0fb6219c8668953156a222403f407387d200dc00887eb00522a7c24f8055165a2a141458b251656014459486ad274a1c5c3a587db0ebe08dc01580831569007601b80110fd62cb40148a9f051635fc5928b2b0d5a2c1c5c38b17003a1b44221857f11f64eec59440558dde0d5c0e0849d025e010c084927905d601ac87186d504b6118c00e8744805300441458b25065a06643568029160e01cc37780550da20fcc0f28e51086601aa039c32d057e2a1403c80b300e62bda059ca8500f200441458b2500522c1c19686ad03320afc24f80b31ca22ad402883f280f30c9c01b80110fd62cb414883e905162c940148b0701a635fc1c986ed0f761ef457b854900f205dc6ef808f1fb901e6838867a805300dc19682bf00520ec408c87bb00f10466534832d0d5a0afc01b80110fd62cb41458b25150a010405d81c51182230c57b88891cbe38ec2a4824080f30cb401b801103320e4c15f87eb165a0a2c59283e91b3a2a14148832707621bb43de8b2902922bdc0228ab5010607643a589b7076e01e43f48167038e0eba03ccddf0232023c05b8c71230d019e03c85cd04220114033816482931ab4267412f83821bbc1ab8223044e09bc4c68d7d1c9900de0088037065904b60cc82cd025a1f82066ce21162d030e73f8b06817f0f5c3f1853727421c040b88c50806f0a2c592803715c61ab45948055017e28b42048c4f150a2c5c06180cd07de1f7c3a5875502e22cb46488c5105220ecc3c886ed15ed030e0708d1d018502fe02a86ad156a04bc05f8c250ec205240cc412f851604bc3f087e50ebe08bc1ed8198825f01545948b1705162c9401b8ae30d5a18e4066874b0eaa2cb40978af7090615243c88b8105220a3c48d88dd1f360eaa097cb17164a00dc57185f71fbe2c1c4678a68819b1f8c1b98716806f3c345428b31051600dc57b8b29025e0cb4356805104962c5c2418033156a07640d592290e2e14bc06641ab8c721d2c11c403384964e1414583cd006504be1fc8b30806f2cc42fb8fdf006e1bb45348b1708b60b4454f8ab5160e0a2c6bf8bbb0c7216ac0cc40c3989e1f8411687e4811309746674087966206645958ae30ed208dc0438ab50f5e) (ReplayFast.packedGroup 6 0x1ee19c8fbe80f3065419f839f078210843fe811080e71d8414e406d80c6225a033c1bf2005019604582f680b7016c0c4405d81ce23ca02dc10510d9015e35785751c6d01560a08168808b1b7c5ea8f4280870264050821a80830d441da403781da062a019c1d9165100a600a8b2f160e35fc3d88961087a01ea00ec3fb166100565988041002a2a7c01b8198802b0cb4598804102261fbc0148b2d002a2a1400e8b27165200cc0a38ab480832cc4196802905162cb45928015150a007457182910332010453480430176277483f8a9f071a0edc15c83850706507c17482771cd9010e0cc8029165a0074593872316620a2c00a8a85118222fc70d88f921c2321435d8a9f034a0ae40218b071afe1f5c9f08580808700a45968015150a007459387231182438454f819909720cb2020c045118200545428ae300522cb400e8b270e462cc4145804512a639045928291008619c43e98041065a0ff418d8327156a2a7c0e392d2808b01040cc8029165a00745938723002a2a1470d90e10d762a7c0d282b906b22d8a020cb31051635fc02188f90081010e0cc8ae300522cb400e8b270e462cc41458b25002a2a144da89770af21f5c54f838d05720d641718b29283e063c0fa8ab480832cc41458d7f033200a4596801d164e1c8c00a8a851c36438435d8a9f034a0ae41ac82e7011e093a01bc3530fde0a2c63785ab0162025c20b4029865a00545428029153e00bc5718327003a2c9c0da8b310fd61d543f1819907ae2ad447b889b16522e24134402f96622cac4dc819880532cc4014802f01b629a2017cb310052116c3798af716520a2c00a8a8501be00bc58b820f0c022ad2017cb3100521fac123402995c6066401486f315ee2ca459887eb002a2a1474e812d0c720a7405f80cd156900a65948b310fd60a2c5928015150a1ebc61982ef0f8629a455a8199025a0f2c31c8b17019a233c0614015802a00a42088d7e802b00dc008801514d2355c37a8b2d003a2c9c594836100ca00a43068723005e35146bc8b1712a624b47e8402f802a29a46ab86f5165a0074593873d0e4600a430b86150fde2b8c1b080650a922ca48f5860d03de26d43a5832d0e9e1d34020802f162e120c021863d022a06444138d77007212c2017cfd10246106401740438a92120c33c8d25095a05f401c882b023d010600e8b270e4626d448f89211c36241471d86b91aee110c0c88fd126da2c5a00ac037002a1a3457b8b2900820d5c7508c7d165a2c5c2a48011008a010c3a58df70fc218e402a8ae3030a022202ac3c70331010e6a28b2c80832ca400a868d15ee00dc020834b215e31f45968b170022010c6fb8d45008b00743918b2680870f5c0cc4041803a2a7c59380150d1a2bdc594803701be00a430681ef136a2ad40208b2d0a92011458b8253008624a44a7889b10b2237427f8e3908860154047824880ab0c5c02b82cb03021adc0f34043830a152455a831701be3c4c1298929123622f442c910f09fe401433c882f1aa603bc31e802480832ca455a8317003a2c9c00a868d15ee00dc06f80290dea183c7d58ae30c2a185c58b8161030a094c0368929123622f442c83b907764824802802501dd00560208a9f00860adc00a404380822a7c05780df005218340218b17008b04347e84043803a2c9c0208a9f06ae01945948ab5006e00a44da86150c2e2cc43f7830115c62cb40c280fd0a921c8c48f8953200a35dc4ad819080832ca401b8041162e00a400e8b2708462cb400887ef15c6185430b872300860d2c0328d4503321d2c5bb83d70fd2073431c8e1680870e4c1948185162e037c4da8ab502c201b41dc83bb008623044a983fd051e0644099874d2139010e70d885d120a443c0778c8d00490106014860d1fa23a34221808f00aa007459387230d72004449987ef114a2b8c1949186805300a401bc037164900a65948029160e01143468af700b619a40218ae306ba31f40208b16808700a458380450e7a29a43468af700ba2ca402d8b2d00862a7c00e8329047a061448f885d00e6019c58b40738e7a1a342df8c7d020e09c41a580d480cf19a4020405d80522c1c022868d15ee016c596873d14d23eac3e187c5162e17441ae834b164a2b8c55a823d123e03f4594405b80522c1c022873d14d21bd430790af1f561f0c5718ab5162e17445988b25025a18e46da4045808a1fac008404596522cb400e8b270e46010c54f8029160e1ebc4da801105161fbc5928ae3072615e44bb897912fa321470d889f1bb238ec411910f19561ae411081af0886011457b8e7f00ca306490a831114d22ad48c390b91db2026c0fb83bb04e604aa022cb2d003a2c9c008828b164a1c8c4da8d7900b62cac3a58b171fa2011402e86c70a0a0ddc38b40658f5e2bdc73f8eb880b71c8c0de8d6b197205f40c180ed03f901162b685bf1fa23bcc319404380522c1c00e8b2706ae02bc57b8045008611242b6841d19022cb459280110fde2b8c02d823d14d2020493680ab2332084c2878633029e0baa02dc91f123a386c6428cab23aa2b340d2838d28c5010e0228423006e2c5c5968b2900522c1c0578af7164a15240228357003a2c9c4da848300221fbc57187231b8e383431e8b2b0e9607f402187c900b629a404080ab042628fc1759279038e0ae41b4824c80b71c8c0c28415037a))))) (q (q (q (ReplayFast.packedGroup 6 0x9cc35c916f12be2e24642831f05da26d400b8e410ef20a3c00c84ff23aa15e401283eb153e06e401d82f710ea29a405e811480331c8c5b2896119921aec4b3916f179e38ec642831f008a1f4c011805b0032064a022c72323aa15e41cb81d0802f0054597872316ca25846648b290d76259c71d8bcf04e61ae48b7895f1712321418f89b509ea005c8ea91130af20e5c0e880ed177a0eec09540178e4600545978b6512c2332459486b909ea1aec4b3916f12d6208c5e78e3b063e1f4c011805b10e221dc00c8a9f008a015c3b7857b07fa005c338861c80332d944b38e3b0e462f3c139895f17122584664831f221e073c09c801881270f9c403404ba40e0bd201dc1a5002a2b3415c83e9071a00ec583806923f1009600a8b2f1b1a06940258393153e2b341ca839716622c9400a8b2f071a26d43d8896112ce25a46648c3b1c762f3c8b78cc5124609cc0128b071afe394c22a803b089a16040768a69012620a4095833701c62262012c2b9136a0b8c1748311011e02ac534818501e203ac0128153017a3b6c6758ab4804b04cc01284ff0cf5012e5988015165e0e3457180a9153e1ec47f2896112be06941218c3b1712030c0688acd008f29a400a8b2f15c6011c55a83250572012c63782e9150a3b6c8d2874b1c322e8c0b040d1936a2c1c6bf84550b0204dc0c340c3834a0e3401d8041160d02a600a8b2f1b1a2cc45718acd078e00545978b2512321a041cc839b136a0b0416287b312c2259c4b4896b1c762f3c8b7892304e602a406187791aee13d407988d308ae0336214806a818733243408769052606743b78893112a13fc08a81f902a6085c08e883b02aa057433b40a98eea41ac0ce40a38e46023c16282c30f6625846648c850d721f5c221813e812b1bc4356836a81230a441448015165e26044af8b8912ce2f3c0d289b50146022c04a809103c629a457b8291150a00fc141895f1712259c5e789611992005459789b50dbe1b740e68489021e08743788349164e2ad4011816b032203fca1a90e681474eac36f86dd03420534098847f0a9d02260448acc80df2cac0548b3080b318641958c570f6a13f49d989608077037c15f8243002a2cbc4da87230f6225844b38c3b200e38ec6478af700de034455a805901862b8c1cb80e501da2514414803b0146367c7208db70a3a420c0ec8752814701bc12180f910a6074400180a30199034600a8b2f0f62258461d838d034a0cfc175808f019b1f4c2c040c9802a2cbc0648a9f058a1f4c6d540c995c6090c00a8b2f0f6625848038af718760bb44da82bf00b229a4157806f030d030e1768cc9002a2cbc18c8325063e2a7c5348ae300b23a7a04ec015165e2c5c3d88961187601bc391857b136a0c8c04e80130c362b8c6c58015165e0c8c17687b112d233144af8d151712258466489b5035206cc0da8a9f1a261ae457b844d0afa016408581f314d1027619187b112c230ec037895f1a2a2e2464287230afe16046c687d7089a04dc0d481b3013a042a00ec015165e1c8c58b87b112c232145668c3b018601bc4af8d1512ce38ec2bd801d066a004c6cf8dab0afe36343a58b31089a038c8a786392015007600a8b2f0e461ec44b08c3b150a00741c68393153e0cf43e985811a5a363200eca85002a2cbc3d88961190a2b344b38bcf0af609543eb86bb164a2cc40588a9f06560072059c015165e02bc4b08c3b190a030c3918cc900de257c5c489671c7615ec18f80bf0192444c1ca910f01662a7a064c31f013a0062061c61b0276475205fc95f1a2a259c71d8ff30a363abc87340bb802a2cbc18f857b03820b9c171808f071a36ac059c057165102c615c83d7067a26a418383e7039a3b3c05040af802a04a2050cb4d00022ca204fcb2700022d1a04ec0c705ee057c6d2409b80c649c204cc1330cf5025e4da80ec80f726d4583861901d9015e3e78015165e1ecc4b08acd12ce38ec110896b1046257c68a8bcf19922c1c30d8619136a406c011805b01da2f54147874d0ef20ff408a81cb10d223bc0c4854b1b4e394c58b8b2700ae01aa02dc1fd02561dcc28c8076804725ac411895f17120eec01183f6803b2c1c3e78b31159a35fc0448471002a2cbc3da89671c76334403d83df003a1fd4571857d2326332435c8b29002a2cbc3da896b1046259c5e78e3b160e186c30c901b136a088404b874d013608fc6a4809900b5026e4da8015165e2c1c30c861b0f6a259c71d8bcf012e1d34593896b1046257c5c488e3034a2a1407680f3105223640958879007206ec003847b0dc20264141876f095e2bdc24586f1007e11fc1138349156902661fa815707f9025e5ea86df01e606844c7401d9afe02242388b3116561f3c306801d0e961d843af83e7046e0634666877281132cc459587f10eaa0072041c015165e2c1c04f8c3b066233442c0807b8fa60b22009c3350f660a444b5882301060cd414887b312d6208c00b89671c76004c3e78d9e802f0e5c09a4013866a1ecc4b38e3b002e0a44647801312d6208c03d81570fa60ff200bc72905a5004e0098017040501ee13583350f6625ac4118967191e38ec148901b0112018c08280e7022a22e443688f301ca1cac1ca8e4107fa152c0f583bf0312076403d40898e9a2ca2042c3350f6625ac411829101071f4c1fa408181da1e3203fc18907f9) (ReplayFast.packedGroup 6 0xfc00a8b2f00162bdc3d9895f1a2a38bc5944031960e00fc00a8b2f00622c9c3d98967179e012c0058af7160e2cc4009802d15c606640018ab50093067c8a78b17008b1d2c20d4031960e00fc00a8b2f03322cac04482b9165a1ecc4b38c8f006234bc31583a7015a011417440318d5a2c1c0248629219618ac0d884650061012635682b9160e012402286d705d211b423280ad006101160058af7160e00b457181a503822a140e38ce900890126825846d0dae0b7c124403f805a2b8c00a8b2f06560122005cb07165200fc005804b81122cb2005cab51662012c5668015165e00b4571831f0f661d2c595800b162e1d3c3a6896b1046004c33487e9076e014c06380c1022a21a40ef81890972496c54f405392be2e2400a8b2f005a381c571400b802631ac1e887e902de01a4005404b802a2cbc0168ae3063e1ecc4b38bcf1bba2a140168ae30b9e2cac0018095164d00fe044803f165600545978b2716522cb40168ae305da004c010872300962f0c71d8bcf22de2cc41398acd229e1d2c2128fdb192e054c90381e0807f2c1c01f80530e762caa029c053160d00fe01f8053a19603ea01fc46b005a2b8c00a8b2f007e2a1419a805306861b5a029c5cf005a2b8c00a8b2f034a070c0e38a9f20a626040478c7b12c100fe3788066802702240098b3107ce015c0298acd05762cac119803b86ee2ea2009c015165e00b45718b2d00de2c5c31c89b5156a0c7c0098af70f72259c4af8bcf1652005e68a906909062e042d3874d03b5004e59883e700ae014c56680130f4e1eac2618b2a802700b45718b2d156a000c5938b3100a6015c00985cf1ffe19fc3f14003802a2cbc001801700762a7a009cab5002a2cbc596802d15c60c7c5988053015e2b344af8d1512c230ec0378b170c722c1c6d38e3f1b4a29a423c80b70bba0fec343868b007e2a14009809d0b022c9c595808f0d5a38dc136403f8bba00b457180b3007e2c9c37884d48093012454f406f8c9a2cc202ac2bb07a601541c540579662015c034c3d91599015e1f38b3080a72cc41f38761165500c6a1484b4805b2cc405c8b2a805303e44364021802a2cbc02b802900622c1c0248ae3005a2a1419c832314d22ad405585d300a612444fd8020805b00b45968057005200c4583804901262b8a016c057005200c4583804915c600b45984049802a2cbc19a831f066e2a1455a8a69056e01a2016c7f1002a2cbc0168ab5064a0c8c5348a850ba601f40344031833200a402b8311002a2cbc15c804900622c9c0e082e7011e2ff42218d29165500c60148015165e00c45348337064a01bc571403180ae00a40248015165e02a455a831f006201e457140a980ae00a40248015165e1ec44b38bcf01622cc200ec01d1786012a03cc195073e2bdca30845322a22cb2024c015165e2a1419c8335064629a45718079156900a602b8311002a2cbc0248a8506720cd457180a90051012600a8057165e02d45938049156a0c7c5718ef91599012602b80b5164e00545978049160e35fc8f8808f16d900c600a8b2f063e0c94571803114d102d600a8b2f164a01245838d7f00ae0c443d8895f1a2a02f418f8337156a29a456682b7016a1c8c5968b3107ae47a40a883090c7232d458b40b58f62258461d82551b1a0e340d280b4817b2c9400a8049160e2cbc3d88961187635fc02b82bf15c602f412a8d8d1af6090c06840bd80ae0c443918b2d05562b34598839f078e1fcc20f4049802a015c5978049156a0c7c19280a995c629a497281988093015c00a8b2f056e02a459687b112c2332405e8a6900922b3205ec057040a33d451b8b268153015c15b8015165e02a457b831104322c9c3d88967179e2ca405e8ae3066e29a4055910b19ea071c12b81a5233e110c9368599162e44f424186e104162cc205ec057017a058c59840bd80ae4b94566404980ae0c4400a8b2f066e012457140a980ae2b3459880a9002a2cbc59680bd15c607b4018832514d102f615c8311002a2cbc18f8337156a29a41eb81ff23d102a65988acd00ae0054597876901262b8c403831f066e2ad453481ff01c1024e56680570622005459780499df2319c0248b2680af2a7c00a8b2f066229a418c8ab506562b8c188805722c22b32037c06f1569015e5958015165e2c5c1988a6906322ad41978a8506562b8c1888acd16620f0415d814519da3a9c3d880b7046e257c766923c80070054597831f136a1c8c0258b29002e1ecc5e18e3b179e001c0ee896112be1ae435d8dcb0dc232145c481ad05ea0eec0fe84130032475402b84ff000615ec250845680330e5c1f580ed09ea1de2001c723002a2cbc0258e3b0ee61d2c7208a850ef200645e186bb035a481c01d8a9f000e000c0d28bcf04e62cc41f48769136a02bc4af8b89159a0ae40498ab5063e0be417a80b702b60fac0d180570c2e33d45928c6b02c1024e19e914f07ae26a404987e2809700545ff8b2e80330054597803b153e006430684ff0c3218545e18b07164a259c0e38d85008b4f9c534403b8e460cac0d78d8a80330054597801916d2475200cc723002a2cbc00c86bb1b1633241f880f480331c8c00c877912a632fc057401983522a140d2838d0e46005459783f107d61ecc4b0895f19922e2402593d11569005e00a8b2f0e462d944b08cc916521aec4b38e3b179e)) (q (ReplayFast.packedGroup 6 0x540018021165e004c54f83e9164a1ecc4b0896712d230ec71d8923002e2c1c6bf819b000e151c01786730cf61d343a781592266050a003c015165e000c5928013153e005c583802900421ecc4b08c3b1afe2cac0cd8967179e323c4af89b5000e03dc5428891003216042bf82c5041208ac0d38043085601dc6b2800a803326d400a8b2f00062c9401480210f6625840cd80ed18762eb44b4892312ce2f3c668804f04aa0b1c00c81f1085601da014c3990e560952003c015165e004c54f802100061ecc4b08b25002e2c1c48c8d7f187615fc2c0913303de066c4b4892312ce2f3c4718e3b07d226d4079882b0072001c0668042800f03cc46980ed000e448c22c819d21aa41240c58d7680331d340c5401780262a7c00a8b2f0042000c3d98961190a25a4491801903de2cac014802d0e9e1d346628967179e38ec1f48b2500620e643e887d3002e2c9c01985470ef219ec339829302b201b2019c1ef0006008459289b501e603b40ce882b00b635dc01e8af702f602542eb8a68802f008400a8b2f00061ecc4b08cc9002d00c60098a9f002a2cbc01080030f6625846428969124600640f78029005a15ec4af8d1512ce38ec6688cc907d22c944da8c05058e023c01887d70c1a18540f385490cd62bdc1148b27221e1ae405180f30b7a234ca288b1680631d3400a8b2f0042000c3d9896912462c944da87290e561f3c01b402d802a000c0108b2f164a06dc30b839b0ed600ca014c01903de2cac00a8b2f00262a7c01080030f6625a44918967179e38ec4b08cd1190a0fa45928029005e00c401681b70c2e0e6c3b8803396d63012018c399106500be2a39050805b26d40ce82610dbd00a60018b250eea4124390872315ee2c9c356829680332cac5428019004b2ad415d827680172ad415d83c100061d2c598914f0fc6002c0128a1b0cbe08cc02a40258576032c0f48b7708020d1411d400b87821f8c8a782bb19da0c3c20781e9001601c200cc015165e00843d9895f17120fa40ec82f505f2056c06e91a4802700bc59680130331005e01286b880272ca400a8b2f0042004c3da895f171225846648ab516560fa41cf8017003a2c9c6558019166206945838041008d007615c8c8a8033008400a8b2f00062c943918cab0192095200bc015165e008400987b512be345455a8003164a071c00b819706e22c5a00bc39f05722ca400a8b2f0042004c3da89691246259c6478ab500062c944da8b071afe36ac04782e905ca06941a8834f14d22a1415781d903f6305c143828d01d20262009c38f0331002e0fa914f04660a72001cb310032004c0058a690b8e2cac00187e9084a033c1c44003802e2ad40168ae3002a2cbc0258013159a2cc40018b27076e0f641ed80868017007454f8015165e00b457191e10015005e00a8b2f005a2b8c005801d153e0cac3d98961003215ec0098017010629a200ecacd003a00b4571804b156a2cac15c801900062c9c1b88c8a803b007415b8015165e00b45718a85066a1ecc5958acd12ce2f3c00c801316522cc48a7874b084a34cc462401d96520054597802d15c6012c0098021003a2c9c0018ab5159a2cc419e914f16ee1d2ca47401d96561ab4566811b0033006400a8b2f001600b4571804b0af619a44da80210f6a25844af896b18762e2441191811d8600c455a801d153e264402c808324b600a483e401d802a2cbc005804b004200b457187b500622ad4566896b1046259c64789611876006415c801d150a0a440428f950b020e3404782e9034a00cc0fd401d802a2cbc005804b004200b45718b170f6a00c455a8acd0572257c5c4801d164e006405d8355178229a2018cb311656012c00c8021005a2b8c00a8b2f00161ed44b588231d86258461d91810af6004c33489b5159a453c212815300622a7c02c80830102496a018cb2b0026012c566914f084a0f5c15d80c5002a2cbc0168ae300421ed44b5882312ce2f3c00c80b100562a140f4808d04750066025800b005a2b8c00c8b27003b00740018ab480331ad400a8b2f00162c5c0168ae3009600843da895f1a2a00c44b38bcf1c76258461d866900320184144826b04ce1ddc3ba918f0f9e315c59493ab0dc60a8c22c88d10a9500c60ad815f0b45006600c804b002a00b40058b2f15c62c5c01087b512d6208c4af8d150af619a44da87cf0c3202fc09581150396026c4348da70c36064403d839500fd00660258015005a002c5978ae300421ed44b38bcf1c76258464289b518ae2ca401887210fae016c1ca80188063012c00a802d159a2cbc571800b162e00843da8961190a315c2218b2b0d5a00c454f82b9076e2ca44af8d1512ce323c36b81a503822a1434c829103f6076455a809b10fa0b82018c579179621ba00bc371054d002e0258031153e00b45718015165e2c1c01f87b312c233440228049156a000c8c38b27011e002c3d58438801700b45718b071656012455a8003164e1ab46068b1716520054597800b15ee00b45718031153e0e4c583803f0f66012455a802312c233448c3868912be2e244b38bcf1c7619a44da80170392072c2a0874d01221dda024cb07007e0054597800b15ee1ecc4b38bcf159a2cc40098048808b2c1c01f8015165e002c57b87b312ce2f3c5668b31002616ec58b8053156a01148a74053960e174c53485bb162e) (ReplayFast.packedGroup 5 0x2ca46078017162e14742918679030a05fc53440179652002c00180131afe18340038ae30726008400a8b2f0f6a258466882c9011e257c68a8967179e303c03b8b1709022bdc2de82148017004c3e78003164a185430b8015165e00840038ae30f6a259c71d8b31165626d4005874b0eaa1094596815303221dd2005cb2b0006004c6bf8015165e00840038ae30f6a25ac4118393159a005c00c800b07fa496c131811500460092005c9b500062c9400986150c2e005c00580f310a20064308800715c60e4c0108015165e1ed44b08cd1059225ac411895f1a2a2e245988acd02fa061408a80a504be0754805808b162e0be414e80308017000c0098d7f0c1a001c5718393004200545978b250f6a258466882c9011e25ac411895f1a2a318400f8d49164e06141148a6902fe002a00cc003164a004c30a86170c2235fc306800715c60e4c0108015165e1ed44b08cd10592023c4b5882312be345463089b5109a03946a4818514d202940bf900b162d005e0018b250026185430b8015165e00840038ae30f6a25ac411895f17120e4c6308b31159a26d431c866d229e0ff492d8d49156a2e4c1dd820c80270054597802100062c940038ae30f6a25a4491895f1712259c5e78961190a0e4c63082bf16622b344da85790e420914016801700322bdc01780130c72453c55a8023165207240828063122a252c3208cb90ea21ca40534013805a0afc0038ae3002a2cbc0018b2500421ed44b08c850af21c8400b801915ee00bc1c98c61048a25a4491895f1a2a2e245988acd136a08045948013039200c68a78ab4805f0054597802100062c943da896912462cc456685170a7e08dc3398ba30c762c5a016c00715c60e4c0108015165e000c5928c610f6a25846428579048a25ac41189691246259c5e78cd116622cac4da874b0eaa10945948b2d02a61c8c39492e700ee1b7c23d90a3022a041443a80e5116e06ec06c81d9077d00660038ae30726008400a8b2f00062c9463087b512c232142bc82450e423344164896b1046257c5c48c3b057e2cc456689b5002e00641db83d707b6496c06c83f51db22ad47b6817d17263af4032851708f604f408a8f8280330afc0038ae3002a2cbc00180210f6a258464285790e42005c5988b2b00322c5c14e81d680332cac0038ae3002a2cbc0018b2500421ed44b08c850af2127c1c98c61048a334416489691246257c68a8019166100a633985a10a32080200cc1d70fc618e440386730b421da427c8284802f2cc45958acd000e01d411983d9183e1c6c38c81751b41004e24f8639053a002e10f8b16800f2ca45668b31000e2cb44dc8b2a800f))) (q (q (ReplayFast.packedGroup 4 0x2cc45958021002a2cbc0018b25000e2b8c009815317460f6c58b81d70fc61ed431c883f100e257c4b48dbd20961da45c48d15124629a42788ccf0b4219cc0158489156a15340e4805c802f2b340058a9f05722cac00182771afd004e5948b31159a008400a8b2f00062c940038ae3136a004c59688070f6610b43f187e112be25a44b58b17076e0f5c31c8b891246208c97d86750ce63b0c55a8183039204ca009c013160e2b340058a9f05720142009c017002608da00bcacd00162a7c15c8b31165608cc1ec803a802700545978003164a001c57180210f6a258461d857f12d2248c4af8d15190a36ac3b48b2916622b3428b8013162e005c55a914f0c7219cc66784fb1c4e421c88982b0802f001c5718003164a008400a8b2f0f6a25a449192fb12be2e243b48b2900162a7c59581c900c6252c3a88c95150a005c3d38019164e1ccc65d4019822a23bc095800715c6000c5928021002a2cbc3da8969124625846428c3b177e444c7b1801b0306025a00bc00b153e2cac56683771c6d004e0108015165e1ed44af8b8912c230ec0058a9f16622cac566865f229e48f455a83b705ee0dc405b801d0b722c9c2498bbf15ed002e0058003002635fc306800715c60e4c0108015165e2c943da896119a20b2404789691246257c68a8967179e) (ReplayFast.packedGroup 3 0x182412c86390d622b6c1c583850466081c02683bd08821c5c59184790e96387c5a6400d800201ac003857709d6182430682590d622b6c99c81730e3e280c1198b15001a0eb471a4015a8be14dc35882310bea096c1c3915304fe0032009c96112ce33245e786b90886040a008c127024a15dc27586b1004e2ed49d2805f09b608da005c2250005001e0088b5680072ca4566800b153e0ae45988b2b004200545978003164a001c57189b5002e004c3a58755084a2cb440383db0f661f944b0896712be25a44b5863900e620fc6428e3b179e34544918823162e0e343eb8bd525ce00a2009c01716522b340058a9f0572)) (q (ReplayFast.packedGroup 2 0x4942f98473107a00144c982330e3e2d343a587b1001b1c842bb84eb0d62259c0098bcf00be1b7428890428013000456d806b0012096427580148013000403580070aee13ac3048009168e2b6c00682bb05724c343db896115562744306928323ca2e7c58a800f123205b4578400d801a0004035857709d6) (q (ReplayFast.packedGroup 1 0x24093812509d615dc008809f000e003c30187b100261d2c1d28005006a003405040138d62517c4ce400f801600040038adb0012004404f84eb0d62) (ReplayFast.packedGroup 0 0x32d000601ac005800115b6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h52 h58 h59 h61 h62 h64 h73 h81 h115 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3312 u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z976 u52 52),Z3963,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1617,Z2320⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3501,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1158,Z4037,Z1158,Z1158⟩,Z1752,Z2465⟩,⟨⟨Z564,Z3716,Z564,Z564⟩,⟨Z1354,Z4109,Z1354,Z1354⟩,(R u70 Z1935 70),(R Z2697 u115 115)⟩,⟨⟨Z752,Z3895,Z752,Z752⟩,Z1475,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3337,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1000,Z3983,Z1000,Z1000⟩,Z1636,Z2357⟩,⟨⟨Z440,Z3568,Z440,Z440⟩,⟨Z1196,Z4055,Z1196,Z1196⟩,Z1800,Z2482⟩,⟨⟨Z609,Z3761,Z609,Z609⟩,⟨Z1383,Z4128,Z1383,Z1383⟩,(R u7 Z1977 7),Z2753⟩,⟨⟨(R u1 Z795 1),(R Z3911 u29 29),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1509,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2909⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨(R u6 Z1073 6),Z3999,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1687,(R (R Z2408 u45 45) u63 63)⟩,⟨⟨Z484,Z3616,Z484,Z484⟩,⟨Z1280,Z4074,Z1280,Z1280⟩,Z1837,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3811,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1405,(R Z4148 u53 53),Z1405,Z1405⟩,Z2017,(R Z2800 u126 126)⟩,⟨⟨Z886,(R Z3927 u115 115),Z886,Z886⟩,Z1561,Z2253,Z3098⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3437,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1116 7),Z4019,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2427⟩,⟨⟨Z528,Z3654,Z528,Z528⟩,⟨Z1316,Z4092,Z1316,Z1316⟩,Z1884,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 Z714 71),Z3859,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,Z2054,Z2847⟩,⟨⟨Z919,Z3946,Z919,Z919⟩,Z1581,Z2269,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3317,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z984,(R Z3968 u115 115),Z984,Z984⟩,Z1621,(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3510,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1172,Z4041,Z1172,Z1172⟩,Z1763,Z2470⟩,⟨⟨Z568,Z3722,Z568,Z568⟩,⟨(R Z1371 u123 123),Z4115,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1944 70),Z2730⟩,⟨⟨Z761,Z3899,Z761,Z761⟩,(R Z1479 u125 125),Z2154,Z2894⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3352,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,(R Z3987 u29 29),Z1004,Z1004⟩,Z1640,Z2366⟩,⟨⟨Z460,Z3574,Z460,Z460⟩,⟨Z1204,Z4059,Z1204,Z1204⟩,(R Z1821 u44 44),Z2486⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3775,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,⟨Z1387,(R (R Z4134 u45 45) u115 115),Z1387,Z1387⟩,(R u71 Z1993 71),(R u62 Z2767 62)⟩,⟨⟨Z849,Z3915,Z849,Z849⟩,Z1518,Z2200,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3405,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1086 70),(R Z4004 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1698,Z2412⟩,⟨⟨Z495,Z3620,Z495,Z495⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4079 u29 29),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1842,Z2573⟩,⟨⟨(R u70 Z674 70),Z3823,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1409,(R (R Z4153 u53 53) u115 115),Z1409,Z1409⟩,Z2028,(R Z2805 u126 126)⟩,⟨⟨(R Z895 u81 81),Z3931,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1565,Z2257,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1129 7),(R Z4023 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1731,Z2435⟩,⟨⟨Z538,Z3661,Z538,Z538⟩,⟨(R Z1320 u122 122),(R Z4096 u115 115),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1892,Z2685⟩,⟨⟨(R u71 Z723 71),Z3863,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1425,Z2062,Z2859⟩,⟨⟨(R (R Z947 u81 81) u115 115),(R Z3951 u29 29),(R (R Z947 u81 81) u115 115),(R (R Z947 u81 81) u115 115)⟩,Z1587,Z2273,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3321,Z35,Z35⟩,⟨Z992,Z3972,Z992,Z992⟩,Z1627,(R u62 Z2341 62)⟩,⟨⟨Z424,Z3524,Z424,Z424⟩,⟨Z1181,(R Z4047 u63 63),Z1181,Z1181⟩,Z1774,Z2474⟩,⟨⟨Z574,Z3750,Z574,Z574⟩,⟨Z1375,Z4119,Z1375,Z1375⟩,(R u70 Z1950 70),Z2739⟩,⟨⟨Z777,Z3903,Z777,Z777⟩,Z1493,(R Z2164 u122 122),Z2898⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z3991,Z1039,Z1039⟩,(R u65 Z1673 65),(R Z2378 u126 126)⟩,⟨⟨(R Z469 u73 73),Z3579,(R Z469 u73 73),(R Z469 u73 73)⟩,⟨Z1213,Z4065,Z1213,Z1213⟩,Z1828,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z644 6),Z3782,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1391,(R (R Z4139 u45 45) u63 63),Z1391,Z1391⟩,(R u71 Z2000 71),(R Z2776 u53 53)⟩,⟨⟨Z856,Z3919,Z856,Z856⟩,(R Z1531 u126 126),(R Z2217 u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3415,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1095 70),Z4008,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1705,Z2416⟩,⟨⟨Z510,Z3633,Z510,Z510⟩,⟨Z1297,(R Z4083 u29 29),Z1297,Z1297⟩,Z1848,(R Z2588 u122 122)⟩,⟨⟨Z682,Z3827,Z682,Z682⟩,⟨Z1413,(R Z4159 u53 53),Z1413,Z1413⟩,Z2038,(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z900,(R Z3937 u63 63),Z900,Z900⟩,Z1570,Z2261,(R u62 (R u61 Z3167 61) 62)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3479,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1144 71),(R Z4027 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1742,Z2450⟩,⟨⟨(R Z553 u44 44),Z3690,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1339,(R Z4101 u63 63),Z1339,Z1339⟩,Z1905,Z2689⟩,⟨⟨(R u71 Z730 71),Z3873,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1457,(R u121 Z2098 121),Z2875⟩,⟨⟨Z952,Z3955,Z952,Z952⟩,Z1598,Z2304,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z996,Z3979,Z996,Z996⟩,Z1631,(R u62 Z2346 62)⟩,⟨⟨Z431,Z3551,Z431,Z431⟩,⟨Z1190,Z4051,Z1190,Z1190⟩,(R Z1796 u115 115),Z2478⟩,⟨⟨Z578,Z3757,Z578,Z578⟩,⟨Z1379,Z4124,Z1379,Z1379⟩,(R u7 Z1965 7),(R Z2748 u125 125)⟩,⟨⟨Z787,Z3907,Z787,Z787⟩,(R u62 Z1499 62),(R Z2168 u122 122),Z2904⟩⟩,⟨⟨⟨Z162,Z3378,Z162,Z162⟩,⟨(R (R Z1055 u69 69) u81 81),Z3995,(R (R Z1055 u69 69) u81 81),(R (R Z1055 u69 69) u81 81)⟩,(R u65 Z1681 65),Z2382⟩,⟨⟨Z477,Z3611,Z477,Z477⟩,⟨(R u121 Z1249 121),Z4070,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1833,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z651 6),Z3787,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,Z4143,Z1395,Z1395⟩,Z2005,Z2785⟩,⟨⟨Z866,Z3923,Z866,Z866⟩,Z1539,(R Z2222 u123 123),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3432,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1102 70),Z4015,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1716,Z2421⟩,⟨⟨(R Z524 u73 73),Z3644,(R Z524 u73 73),(R Z524 u73 73)⟩,⟨Z1303,(R Z4087 u29 29),Z1303,Z1303⟩,(R (R (R Z1876 u5 5) u45 45) u53 53),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z695 7),Z3831,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1417,Z2045,Z2836⟩,⟨⟨Z907,Z3942,Z907,Z907⟩,Z1575,Z2265,Z3245⟩⟩,⟨⟨⟨Z315,Z3491,Z315,Z315⟩,⟨(R u71 Z1152 71),Z4033,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z557,Z3710,Z557,Z557⟩,⟨(R (R Z1346 u25 25) u59 59),Z4105,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1921 6),Z2693⟩,⟨⟨Z745,Z3877,Z745,Z745⟩,Z1465,(R Z2112 u73 73),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z972,Z3959,Z972,Z972⟩,(R Z1611 u64 64),Z2311,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3313 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z977 u52 52),Z3964,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1618,(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3505,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1163,Z4038,Z1163,Z1163⟩,Z1754,Z2466⟩,⟨⟨Z565,Z3718,Z565,Z565⟩,⟨Z1360,(R Z4112 u63 63),Z1360,Z1360⟩,(R u70 Z1938 70),(R Z2698 u115 115)⟩,⟨⟨Z755,Z3896,Z755,Z755⟩,(R Z1476 u125 125),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2891⟩⟩,⟨⟨⟨Z88,Z3339,Z88,Z88⟩,⟨Z1001,Z3984,Z1001,Z1001⟩,Z1637,Z2359⟩,⟨⟨Z442,Z3569,Z442,Z442⟩,⟨Z1198,Z4056,Z1198,Z1198⟩,Z1803,Z2483⟩,⟨⟨Z610,Z3762,Z610,Z610⟩,⟨Z1384,(R Z4131 u63 63),Z1384,Z1384⟩,(R u7 Z1978 7),(R u62 Z2764 62)⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z3912 u29 29),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1510,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2910⟩⟩,⟨⟨⟨Z189,Z3386,Z189,Z189⟩,⟨(R u6 Z1074 6),Z4000,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,Z2409⟩,⟨⟨Z486,Z3617,Z486,Z486⟩,⟨Z1283,(R Z4076 u63 63),Z1283,Z1283⟩,Z1839,Z2568⟩,⟨⟨(R u70 Z668 70),Z3817,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1406,Z4149,Z1406,Z1406⟩,Z2019,(R Z2801 u126 126)⟩,⟨⟨Z889,(R Z3928 u115 115),Z889,Z889⟩,Z1562,Z2254,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3439,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1118 7),Z4020,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,Z2430⟩,⟨⟨Z529,Z3656,Z529,Z529⟩,⟨(R Z1317 u122 122),(R Z4093 u45 45),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1886,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z717 71),Z3860,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1422,Z2059,(R Z2855 u115 115)⟩,⟨⟨Z921,Z3947,Z921,Z921⟩,Z1584,Z2270,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z986,(R Z3969 u53 53),Z986,Z986⟩,Z1622,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3512,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1174,(R Z4042 u115 115),Z1174,Z1174⟩,Z1768,Z2471⟩,⟨⟨Z569,Z3724,Z569,Z569⟩,⟨(R Z1372 u123 123),Z4116,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1946 70),Z2733⟩,⟨⟨Z771,Z3900,Z771,Z771⟩,(R Z1480 u125 125),Z2156,Z2895⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3353,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1028 u5 5) u29 29) u53 53),(R Z3988 u29 29),(R (R (R Z1028 u5 5) u29 29) u53 53),(R (R (R Z1028 u5 5) u29 29) u53 53)⟩,(R u1 Z1644 1),Z2368⟩,⟨⟨Z463,Z3575,Z463,Z463⟩,⟨Z1207,(R Z4062 u63 63),Z1207,Z1207⟩,(R (R Z1823 u44 44) u52 52),Z2487⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3776,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,⟨Z1388,(R (R Z4135 u45 45) u53 53),Z1388,Z1388⟩,(R u71 Z1994 71),(R u62 Z2768 62)⟩,⟨⟨Z850,Z3916,Z850,Z850⟩,Z1519,Z2203,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3410,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1089 70),(R Z4005 u53 53),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1699,Z2413⟩,⟨⟨Z496,Z3621,Z496,Z496⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4080 u29 29),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1845,Z2579⟩,⟨⟨(R u70 Z676 70),Z3824,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1410,(R Z4154 u115 115),Z1410,Z1410⟩,Z2033,Z2806⟩,⟨⟨(R Z896 u81 81),Z3932,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1566,Z2258,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1130 7),Z4024,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1733,Z2437⟩,⟨⟨(R Z550 u44 44),Z3663,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1321 u122 122),(R Z4097 u53 53),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1895,Z2686⟩,⟨⟨(R u71 Z726 71),Z3864,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1426,Z2063,Z2862⟩,⟨⟨(R (R Z948 u81 81) u115 115),(R Z3952 u29 29),(R (R Z948 u81 81) u115 115),(R (R Z948 u81 81) u115 115)⟩,Z1589,Z2274,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3323,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z993,Z3974,Z993,Z993⟩,Z1628,Z2342⟩,⟨⟨Z425,Z3545,Z425,Z425⟩,⟨Z1184,Z4048,Z1184,Z1184⟩,Z1777,Z2475⟩,⟨⟨Z575,Z3752,Z575,Z575⟩,⟨Z1376,Z4120,Z1376,Z1376⟩,(R u70 Z1951 70),Z2742⟩,⟨⟨Z781,Z3904,Z781,Z781⟩,(R u62 Z1494 62),Z2165,Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3373,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1045,Z3992,Z1045,Z1045⟩,(R u65 Z1675 65),(R Z2379 u126 126)⟩,⟨⟨(R Z471 u73 73),Z3602,(R Z471 u73 73),(R Z471 u73 73)⟩,⟨Z1214,Z4066,Z1214,Z1214⟩,Z1830,(R (R Z2537 u81 81) u115 115)⟩,⟨⟨(R u6 Z647 6),Z3783,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1392,Z4140,Z1392,Z1392⟩,(R u71 Z2002 71),Z2780⟩,⟨⟨Z858,Z3920,Z858,Z858⟩,(R Z1532 u126 126),(R Z2219 u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3417,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1097 70),Z4010,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1707,Z2418⟩,⟨⟨Z519,Z3635,Z519,Z519⟩,⟨Z1298,(R (R Z4084 u29 29) u115 115),Z1298,Z1298⟩,Z1849,(R Z2589 u122 122)⟩,⟨⟨Z686,Z3828,Z686,Z686⟩,⟨Z1414,(R (R Z4161 u53 53) u63 63),Z1414,Z1414⟩,Z2040,(R (R Z2832 u53 53) u63 63)⟩,⟨⟨Z902,(R Z3938 u63 63),Z902,Z902⟩,Z1571,Z2262,(R u62 (R u61 Z3168 61) 62)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3483,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1146 71),Z4028,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1743,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z554,Z3696,Z554,Z554⟩,⟨(R Z1343 u25 25),Z4102,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1915 6),Z2690⟩,⟨⟨(R u71 Z732 71),Z3874,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,(R u121 Z2102 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z954,Z3956,Z954,Z954⟩,Z1601,Z2306,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z997,Z3980,Z997,Z997⟩,Z1633,(R u62 Z2348 62)⟩,⟨⟨Z433,Z3563,Z433,Z433⟩,⟨Z1191,Z4052,Z1191,Z1191⟩,(R Z1797 u115 115),Z2479⟩,⟨⟨Z579,Z3758,Z579,Z579⟩,⟨Z1380,Z4125,Z1380,Z1380⟩,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨Z789,Z3908,Z789,Z789⟩,(R u62 Z1500 62),(R Z2169 u122 122),Z2906⟩⟩,⟨⟨⟨Z163,Z3380,Z163,Z163⟩,⟨Z1057,Z3996,Z1057,Z1057⟩,(R u65 Z1682 65),Z2387⟩,⟨⟨Z478,Z3613,Z478,Z478⟩,⟨(R u121 Z1255 121),(R Z4071 u115 115),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1834,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u6 Z653 6),Z3789,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1402,Z4144,Z1402,Z1402⟩,Z2011,Z2786⟩,⟨⟨Z868,Z3924,Z868,Z868⟩,Z1540,Z2250,Z3095⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3433,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1103 70),Z4016,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1720,Z2422⟩,⟨⟨Z525,Z3645,Z525,Z525⟩,⟨Z1306,(R (R Z4089 u29 29) u63 63),Z1306,Z1306⟩,Z1879,Z2613⟩,⟨⟨(R u7 Z703 7),Z3832,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1418,Z2048,Z2840⟩,⟨⟨Z911,Z3943,Z911,Z911⟩,Z1576,Z2266,Z3246⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3495,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1153 71),(R Z4034 u29 29),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1748,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z558,Z3712,Z558,Z558⟩,⟨(R Z1347 u59 59),Z4106,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1923 6),(R Z2694 u115 115)⟩,⟨⟨Z746,Z3878,Z746,Z746⟩,Z1466,Z2117,Z2886⟩,⟨⟨(R Z973 u52 52),Z3960,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1612 u64 64),Z2313,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3314 u126 126),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z3966,Z978,Z978⟩,Z1619,(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3508,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1168,(R Z4039 u45 45),Z1168,Z1168⟩,Z1757,Z2468⟩,⟨⟨Z566,Z3719,Z566,Z566⟩,⟨Z1365,Z4113,Z1365,Z1365⟩,(R u70 Z1940 70),Z2727⟩,⟨⟨Z758,Z3897,Z758,Z758⟩,(R Z1477 u125 125),(R (R Z2143 u44 44) u58 58),Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3341,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z3985,Z1002,Z1002⟩,Z1638,Z2360⟩,⟨⟨Z443,Z3570,Z443,Z443⟩,⟨Z1200,(R Z4057 u115 115),Z1200,Z1200⟩,Z1812,Z2484⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,⟨Z1385,(R Z4132 u45 45),Z1385,Z1385⟩,(R u71 Z1988 71),Z2765⟩,⟨⟨Z845,Z3913,Z845,Z845⟩,Z1512,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2911⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨(R u6 Z1076 6),Z4002,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1695,Z2410⟩,⟨⟨Z490,Z3618,Z490,Z490⟩,⟨Z1286,(R Z4077 u29 29),Z1286,Z1286⟩,Z1840,Z2570⟩,⟨⟨(R u70 Z670 70),Z3818,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1407,Z4150,Z1407,Z1407⟩,Z2022,(R Z2803 u126 126)⟩,⟨⟨(R Z892 u81 81),(R Z3929 u53 53),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1563,Z2255,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3441,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1120 7),Z4021,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,Z2432⟩,⟨⟨Z532,Z3658,Z532,Z532⟩,⟨(R Z1318 u122 122),Z4094,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1889,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3861,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1423,Z2060,(R Z2857 u115 115)⟩,⟨⟨Z924,Z3948,Z924,Z924⟩,Z1585,Z2271,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z987,(R Z3970 u53 53),Z987,Z987⟩,Z1623,Z2329⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3514,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1176,(R Z4043 u53 53),Z1176,Z1176⟩,Z1769,Z2472⟩,⟨⟨Z570,Z3743,Z570,Z570⟩,⟨(R Z1373 u123 123),(R Z4117 u115 115),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),Z2736⟩,⟨⟨Z772,Z3901,Z772,Z772⟩,Z1481,Z2158,Z2896⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3355,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z3989,Z1032,Z1032⟩,(R (R Z1661 u41 41) u49 49),(R Z2376 u126 126)⟩,⟨⟨Z466,Z3577,Z466,Z466⟩,⟨Z1210,(R Z4063 u29 29),Z1210,Z1210⟩,(R (R Z1824 u44 44) u52 52),(R u121 Z2519 121)⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3778,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,⟨Z1389,(R Z4136 u45 45),Z1389,Z1389⟩,(R u71 Z1997 71),(R u62 Z2770 62)⟩,⟨⟨Z852,Z3917,Z852,Z852⟩,(R Z1529 u126 126),Z2209,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3412,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1091 70),(R Z4006 u53 53),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1701,Z2414⟩,⟨⟨Z506,Z3629,Z506,Z506⟩,⟨(R (R Z1294 u25 25) u58 58),(R (R Z4081 u29 29) u45 45),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1846,Z2580⟩,⟨⟨(R u70 Z677 70),Z3825,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1411,(R (R Z4157 u63 63) u115 115),Z1411,Z1411⟩,Z2034,Z2812⟩,⟨⟨Z898,Z3933,Z898,Z898⟩,Z1567,Z2259,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3472,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1139 71),Z4025,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,Z2439⟩,⟨⟨(R Z551 u44 44),Z3670,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1322,Z4098,Z1322,Z1322⟩,(R Z1900 u69 69),Z2687⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1427,(R u121 Z2093 121),Z2863⟩,⟨⟨(R (R Z950 u81 81) u115 115),Z3953,(R (R Z950 u81 81) u115 115),(R (R Z950 u81 81) u115 115)⟩,Z1590,Z2275,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z994,(R Z3977 u63 63),Z994,Z994⟩,Z1629,(R u62 Z2343 62)⟩,⟨⟨Z427,Z3546,Z427,Z427⟩,⟨Z1186,(R Z4049 u29 29),Z1186,Z1186⟩,Z1783,Z2476⟩,⟨⟨Z576,Z3754,Z576,Z576⟩,⟨Z1377,(R Z4122 u63 63),Z1377,Z1377⟩,Z1952,Z2745⟩,⟨⟨Z784,Z3905,Z784,Z784⟩,(R u62 Z1496 62),(R Z2166 u122 122),Z2902⟩⟩,⟨⟨⟨Z141,Z3375,Z141,Z141⟩,⟨(R (R Z1051 u69 69) u81 81),Z3993,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u65 Z1676 65),(R Z2380 u126 126)⟩,⟨⟨(R Z472 u73 73),Z3608,(R Z472 u73 73),(R Z472 u73 73)⟩,⟨Z1215,(R Z4068 u45 45),Z1215,Z1215⟩,Z1831,Z2541⟩,⟨⟨(R u6 Z648 6),Z3784,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1393,(R Z4141 u115 115),Z1393,Z1393⟩,(R u71 Z2003 71),Z2782⟩,⟨⟨Z860,(R Z3921 u45 45),Z860,Z860⟩,(R Z1533 u126 126),(R Z2220 u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3424,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1099 70),(R Z4013 u63 63),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1710,Z2419⟩,⟨⟨(R Z521 u73 73),Z3641,(R Z521 u73 73),(R Z521 u73 73)⟩,⟨Z1300,(R (R Z4085 u29 29) u53 53),Z1300,Z1300⟩,Z1850,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3829,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1415,(R Z4164 u63 63),Z1415,Z1415⟩,Z2042,Z2834⟩,⟨⟨Z903,Z3940,Z903,Z903⟩,Z1572,Z2263,(R u62 Z3178 62)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1148 71),(R Z4031 u63 63),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1744,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z555,Z3707,Z555,Z555⟩,⟨(R (R Z1344 u25 25) u59 59),Z4103,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1918 6),Z2691⟩,⟨⟨Z735,Z3875,Z735,Z735⟩,Z1460,(R u121 Z2104 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z957,Z3957,Z957,Z957⟩,(R Z1609 u64 64),Z2307,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z998,Z3981,Z998,Z998⟩,Z1634,(R Z2351 u45 45)⟩,⟨⟨Z434,Z3564,Z434,Z434⟩,⟨Z1193,Z4053,Z1193,Z1193⟩,(R Z1798 u115 115),Z2480⟩,⟨⟨Z580,Z3759,Z580,Z580⟩,⟨Z1381,(R Z4126 u115 115),Z1381,Z1381⟩,(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨Z790,Z3909,Z790,Z790⟩,(R Z1502 u29 29),Z2170,Z2907⟩⟩,⟨⟨⟨Z164,Z3382,Z164,Z164⟩,⟨(R u6 Z1067 6),(R Z3997 u45 45),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1684 65),Z2389⟩,⟨⟨Z480,Z3614,Z480,Z480⟩,⟨(R (R Z1263 u73 73) u81 81),(R Z4072 u53 53),(R (R Z1263 u73 73) u81 81),(R (R Z1263 u73 73) u81 81)⟩,Z1835,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3791,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1403,(R Z4146 u63 63),Z1403,Z1403⟩,Z2013,Z2791⟩,⟨⟨Z882,Z3925,Z882,Z882⟩,(R (R Z1558 u29 29) u63 63),Z2251,Z3096⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3434,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1105,Z4017,Z1105,Z1105⟩,Z1721,Z2424⟩,⟨⟨(R Z526 u73 73),Z3652,(R Z526 u73 73),(R Z526 u73 73)⟩,⟨Z1307,Z4090,Z1307,Z1307⟩,Z1880,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 Z704 7),Z3854,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1419,Z2049,Z2841⟩,⟨⟨Z913,Z3944,Z913,Z913⟩,Z1578,Z2267,Z3247⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3498,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1155 71),Z4035,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,Z2462⟩,⟨⟨Z560,Z3713,Z560,Z560⟩,⟨Z1349,(R Z4107 u115 115),Z1349,Z1349⟩,(R u6 Z1924 6),(R Z2695 u115 115)⟩,⟨⟨Z749,Z3879,Z749,Z749⟩,Z1468,Z2135,Z2887⟩,⟨⟨(R Z974 u52 52),(R Z3961 u45 45),(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1613 u64 64),Z2315,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3316 u126 126),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z981,(R Z3967 u115 115),Z981,Z981⟩,Z1620,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3509,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1170,Z4040,Z1170,Z1170⟩,Z1760,Z2469⟩,⟨⟨Z567,Z3721,Z567,Z567⟩,⟨(R Z1370 u123 123),(R Z4114 u45 45),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1941 70),Z2729⟩,⟨⟨Z760,Z3898,Z760,Z760⟩,(R Z1478 u125 125),Z2144,Z2893⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3351,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z3986,Z1003,Z1003⟩,Z1639,Z2362⟩,⟨⟨Z459,Z3572,Z459,Z459⟩,⟨Z1202,(R Z4058 u53 53),Z1202,Z1202⟩,(R (R Z1820 u44 44) u52 52),Z2485⟩,⟨⟨Z622,Z3764,Z622,Z622⟩,⟨Z1386,(R Z4133 u45 45),Z1386,Z1386⟩,(R u71 Z1991 71),Z2766⟩,⟨⟨Z847,Z3914,Z847,Z847⟩,Z1513,(R (R Z2195 u44 44) u59 59),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3390,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1077 6),(R Z4003 u115 115),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1696,Z2411⟩,⟨⟨Z493,Z3619,Z493,Z493⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4078 u29 29),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1841,Z2571⟩,⟨⟨(R u70 Z673 70),Z3820,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1408,(R Z4152 u63 63),Z1408,Z1408⟩,Z2025,(R Z2804 u126 126)⟩,⟨⟨(R Z894 u81 81),(R Z3930 u53 53),(R Z894 u81 81),(R Z894 u81 81)⟩,Z1564,Z2256,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3443,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1127 7),Z4022,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1730,Z2433⟩,⟨⟨Z533,Z3660,Z533,Z533⟩,⟨(R Z1319 u122 122),Z4095,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1890,Z2684⟩,⟨⟨(R u71 Z721 71),Z3862,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1424,Z2061,(R Z2858 u115 115)⟩,⟨⟨Z929,Z3950,Z929,Z929⟩,Z1586,Z2272,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3320,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z990,Z3971,Z990,Z990⟩,Z1626,Z2340⟩,⟨⟨Z421,Z3515,Z421,Z421⟩,⟨Z1178,Z4044,Z1178,Z1178⟩,Z1773,Z2473⟩,⟨⟨Z572,Z3746,Z572,Z572⟩,⟨(R Z1374 u123 123),(R Z4118 u53 53),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1949 70),Z2738⟩,⟨⟨Z775,Z3902,Z775,Z775⟩,Z1492,Z2161,Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3359,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,Z3990,Z1034,Z1034⟩,(R u65 Z1670 65),Z2377⟩,⟨⟨(R Z468 u73 73),Z3578,(R Z468 u73 73),(R Z468 u73 73)⟩,⟨Z1212,Z4064,Z1212,Z1212⟩,(R (R Z1825 u44 44) u52 52),(R u121 Z2522 121)⟩,⟨⟨Z633,Z3780,Z633,Z633⟩,⟨Z1390,(R Z4137 u45 45),Z1390,Z1390⟩,(R u71 Z1999 71),(R u62 Z2771 62)⟩,⟨⟨Z854,Z3918,Z854,Z854⟩,(R Z1530 u126 126),Z2214,Z3052⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3413,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1093 70),Z4007,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1704,Z2415⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,⟨(R Z1295 u58 58),(R Z4082 u29 29),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1847,Z2583⟩,⟨⟨(R u70 Z679 70),Z3826,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1412,(R Z4158 u53 53),Z1412,Z1412⟩,Z2035,Z2813⟩,⟨⟨Z899,Z3934,Z899,Z899⟩,Z1569,Z2260,(R u62 (R u61 Z3166 61) 62)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3477,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1142 71),(R Z4026 u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1741,Z2444⟩,⟨⟨(R Z552 u44 44),Z3689,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1330,Z4099,Z1330,Z1330⟩,(R Z1901 u69 69),Z2688⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1455,(R u121 Z2096 121),Z2869⟩,⟨⟨Z951,Z3954,Z951,Z951⟩,Z1595,Z2303,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z995,(R Z3978 u63 63),Z995,Z995⟩,Z1630,(R u62 Z2345 62)⟩,⟨⟨Z428,Z3550,Z428,Z428⟩,⟨Z1187,Z4050,Z1187,Z1187⟩,(R Z1795 u115 115),Z2477⟩,⟨⟨Z577,Z3756,Z577,Z577⟩,⟨Z1378,(R Z4123 u45 45),Z1378,Z1378⟩,Z1958,(R Z2747 u125 125)⟩,⟨⟨Z786,Z3906,Z786,Z786⟩,(R u62 Z1497 62),(R Z2167 u122 122),Z2903⟩⟩,⟨⟨⟨Z161,Z3376,Z161,Z161⟩,⟨(R (R Z1053 u69 69) u81 81),Z3994,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u65 Z1679 65),(R Z2381 u126 126)⟩,⟨⟨Z474,Z3610,Z474,Z474⟩,⟨(R u121 Z1246 121),Z4069,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1832,Z2560⟩,⟨⟨(R u6 Z650 6),Z3786,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1394,(R Z4142 u53 53),Z1394,Z1394⟩,(R u71 Z2004 71),Z2783⟩,⟨⟨Z863,(R Z3922 u45 45),Z863,Z863⟩,Z1534,(R Z2221 u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3427,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1100 70),(R Z4014 u63 63),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1715,Z2420⟩,⟨⟨(R Z522 u73 73),Z3642,(R Z522 u73 73),(R Z522 u73 73)⟩,⟨Z1301,(R Z4086 u29 29),Z1301,Z1301⟩,Z1851,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3830,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1416,(R Z4166 u63 63),Z1416,Z1416⟩,Z2043,Z2835⟩,⟨⟨Z905,Z3941,Z905,Z905⟩,Z1573,Z2264,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3489,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1150 71),Z4032,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1745,(R Z2459 u64 64)⟩,⟨⟨Z556,Z3708,Z556,Z556⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4104 u45 45),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1920 6),Z2692⟩,⟨⟨Z739,Z3876,Z739,Z739⟩,Z1462,(R u121 Z2107 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z963,Z3958,Z963,Z963⟩,(R Z1610 u64 64),Z2309,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3335,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z999,Z3982,Z999,Z999⟩,Z1635,Z2356⟩,⟨⟨Z437,Z3566,Z437,Z437⟩,⟨Z1194,(R Z4054 u45 45),Z1194,Z1194⟩,Z1799,Z2481⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z3760,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,⟨Z1382,(R Z4127 u53 53),Z1382,Z1382⟩,(R u7 Z1976 7),(R Z2752 u125 125)⟩,⟨⟨Z791,Z3910,Z791,Z791⟩,Z1508,Z2188,Z2908⟩⟩,⟨⟨⟨Z187,Z3384,Z187,Z187⟩,⟨(R u6 Z1069 6),(R Z3998 u45 45),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1685 65),(R (R Z2406 u45 45) u63 63)⟩,⟨⟨Z481,Z3615,Z481,Z481⟩,⟨Z1269,Z4073,Z1269,Z1269⟩,Z1836,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3792,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1404,(R Z4147 u115 115),Z1404,Z1404⟩,Z2016,Z2792⟩,⟨⟨Z884,Z3926,Z884,Z884⟩,(R (R Z1560 u29 29) u63 63),Z2252,Z3097⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3436,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1110,(R Z4018 u29 29),Z1110,Z1110⟩,Z1722,Z2425⟩,⟨⟨Z527,Z3653,Z527,Z527⟩,⟨Z1312,Z4091,Z1312,Z1312⟩,Z1883,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u7 Z706 7),Z3858,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1420,Z2051,Z2846⟩,⟨⟨Z916,Z3945,Z916,Z916⟩,Z1579,Z2268,Z3257⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3500,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1156 71),Z4036,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1751,Z2464⟩,⟨⟨Z563,Z3715,Z563,Z563⟩,⟨Z1351,(R Z4108 u53 53),Z1351,Z1351⟩,(R u6 Z1925 6),(R Z2696 u115 115)⟩,⟨⟨Z751,Z3881,Z751,Z751⟩,Z1471,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2888⟩,⟨⟨(R Z975 u52 52),(R Z3962 u45 45),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1616,Z2317,(R Z3311 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
