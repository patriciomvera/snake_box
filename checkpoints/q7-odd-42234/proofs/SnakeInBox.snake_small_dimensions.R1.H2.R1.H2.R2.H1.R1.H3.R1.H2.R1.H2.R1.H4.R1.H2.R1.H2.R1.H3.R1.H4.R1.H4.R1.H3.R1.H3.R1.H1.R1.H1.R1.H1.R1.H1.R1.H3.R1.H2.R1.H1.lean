import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 57727649128487) (lf 136355146301546) (lf 57727649128487) (lf 57727649128487)) (lf 4765294659) (lf 1876069)) (node (node (lf 1187857) (lf 15301640197) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 7315497035) (lf 61030211084387)) (node (node (lf 3246879172297385738248) (lf 14630469649) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 105015777091735) (lf 4353854987594686316566) (lf 131407411994799)) (node (node (lf 88521290514576) (lf 128655075131446) (lf 88521290514576) (lf 88521290514576)) (lf 1548349) (lf 68725718605909) (lf 136904768684216))) (node (node (node (lf 172037) (lf 3162419) (lf 172037) (lf 172037)) (lf 8560118009301034123428) (lf 46734412161093) (lf 1062977070778040484)) (node (node (lf 12013723795) (lf 11274616839) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 6376005711) (lf 1062978719843958954)) (node (node (lf 102815008792731) (lf 100065759117336) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558553) (lf 1777753) (lf 17248919729)) (node (node (lf 55528088969251) (lf 688192) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 8523604059) (lf 563017030879117372))) (node (node (node (lf 79791760533807327459983364) (lf 3342701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167055019) (lf 56630687948871) (lf 131407143526567)) (node (node (lf 99516339658901) (lf 14630469639) (lf 99516339658901) (lf 99516339658901)) (lf 12282388643) (lf 5436465225) (lf 139104127639781)) (node (node (lf 14832345243) (lf 11274813480) (lf 14832345243) (lf 14832345243)) (lf 101717107974297) (lf 66526426865689) (lf 1007667)) (node (node (lf 125906229502117) (lf 16912449608) (lf 125906229502117) (lf 125906229502117)) (lf 35738356211743) (lf 140202699579551) (lf 572024230804963390))) (node (node (node (lf 1679533) (lf 12080021509) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 3837319128084159954952) (lf 66527500738601)) (node (node (lf 100615985504407) (lf 11274616849) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447573) (lf 14698569875) (lf 69826438324303)) (node (node (lf 14966595743) (lf 117659824472116) (lf 14966595743) (lf 14966595743)) (lf 4501284809600976371738) (lf 121510733439131) (lf 7986798679)) (node (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (lf 860289795624386718) (lf 6778806339) (lf 141304291885304)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 3837138962656239321096) (lf 139654620758136) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 14161584323) (lf 468429893160960036)) (node (node (lf 663569) (lf 15704342533) (lf 663569) (lf 663569)) (lf 12819226791) (lf 14027432139) (lf 131407546245347)) (node (node (lf 119307817394327) (lf 15435874321) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 122610110881991) (lf 140203773452463)) (node (node (lf 11208532131) (lf 12482773050) (lf 11208532131) (lf 11208532131)) (lf 68723839311931) (lf 8389369933) (lf 8389615707))) (node (node (node (lf 1220741) (lf 3195205) (lf 1220741) (lf 1220741)) (lf 8560118009301034107016) (lf 97926681079912863791333380) (lf 1892455)) (node (node (lf 7748434236364146507923) (lf 12214255623) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3557187603) (lf 14027448523) (lf 59930565189709)) (node (node (lf 120409073885339) (lf 10201235480) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136281) (lf 48934106603545) (lf 1153052362330144976)) (node (node (lf 55528894308389) (lf 15435874368) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 8523604047) (lf 141304224522429))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (lf 1053944579064430763) (lf 127008023044291) (lf 1071984270166999206)) (node (node (lf 810733705035423876) (lf 15435874311) (lf 810733705035423876) (lf 810733705035423876)) (lf 6863008549520194945170) (lf 114912791199888) (lf 139104127639725)) (node (node (lf 12684861589) (lf 119858042454056) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 66526426767385) (lf 549504032302579762)) (node (node (lf 8412526040113556504708) (lf 15301640276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705591) (lf 1144036915530023070) (lf 141304358887647))) (node (node (node (lf 647185) (lf 12482723845) (lf 647185) (lf 647185)) (lf 12684992677) (lf 120410282221763) (lf 15638257893)) (node (node (lf 118208171532435) (lf 12214255633) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163571348) (lf 414379549934633028) (lf 13503584176538449985582)) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 122610245001371) (lf 66528373178456)) (node (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 1144019320927797406) (lf 6913024035) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3227927) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 15235342531) (lf 128108474425541)) (node (node (lf 1712273) (lf 16912449541) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 14027432133) (lf 130307900137643)) (node (node (lf 7969714099905612644488) (lf 16643981329) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552431766) (lf 122609976631447) (lf 16040960209)) (node (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (lf 68723570860061) (lf 139103053766861) (lf 8523833403))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 125357547602052) (lf 4353900032388126785574)) (node (node (lf 46732801122323) (lf 524295) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 13893198023) (lf 68726792429645)) (node (node (lf 120409073868947) (lf 126454038577176) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 66526426882121) (lf 1153052362061512880)) (node (node (lf 99517145063587) (lf 17046683712) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429913260) (lf 69825364418639) (lf 140754468700348))) (node (node (node (lf 1286289) (lf 1106053) (lf 1286289) (lf 1286289)) (lf 7315234859) (lf 1035945575395639430) (lf 1908841)) (node (node (lf 47832446984211) (lf 16643981319) (lf 47832446984211) (lf 47832446984211)) (lf 252230719546621972) (lf 5704933443) (lf 16980484301)) (node (node (lf 1302559) (lf 136350717116456) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 136354006220952) (lf 15168323762)) (node (node (lf 56627600613411) (lf 16912449620) (lf 56627600613411) (lf 56627600613411)) (lf 96111964126363120197550110) (lf 51683221241936) (lf 140754603065566))) (node (node (node (lf 1695889) (lf 589829) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 129206509461699) (lf 15638257833)) (node (node (lf 7895918115861830975622) (lf 524305) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 414379549934518292) (lf 16040943791)) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 999920078253867162) (lf 66527433523256)) (node (node (lf 8486285992611741450374) (lf 128658162139236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356228129) (lf 15369789635) (lf 3211529)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (lf 128105521160359) (lf 1613893) (lf 130307766132901)) (node (node (lf 10134659219) (lf 1187847) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 15906480325) (lf 129207851638955)) (node (node (lf 7969822190145161560200) (lf 17046683665) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813353) (lf 999917878962176150) (lf 16040927409)) (node (node (lf 15235113123) (lf 136351925076026) (lf 15235113123) (lf 15235113123)) (lf 68723839311917) (lf 138553297944732) (lf 2072701))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 56629748359235) (lf 128108608643239)) (node (node (lf 46732801187861) (lf 688135) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 16040714439) (lf 15906726117)) (node (node (lf 2214830101) (lf 139648178307096) (lf 2214830101) (lf 2214830101)) (lf 66524816023593) (lf 8120901717) (lf 974931)) (node (node (lf 125906229436579) (lf 15301640264) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 122610245099679) (lf 69826975096895))) (node (node (node (lf 1417349) (lf 10200743941) (lf 1417349) (lf 1417349)) (lf 7315365933) (lf 3837319128084159971396) (lf 66527500755017)) (node (node (lf 84023517546408279781031942) (lf 17046683655) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101716973740197) (lf 14698602707) (lf 9298226494919463764140)) (node (node (lf 6375596055) (lf 102266661453876) (lf 6375596055) (lf 6375596055)) (lf 1116994424494424216) (lf 122610379350227) (lf 8121147447)) (node (node (lf 56628540137507) (lf 126458199326806) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866543) (lf 50583441113120) (lf 141304359002361))) (node (node (node (lf 1433759) (lf 14362001413) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 1053955576194228418) (lf 136904835899561)) (node (node (lf 1253401) (lf 688145) (lf 1253401) (lf 1253401)) (lf 4353683833214512447510) (lf 3468384250458863616022) (lf 17114718415)) (node (node (lf 4362346525) (lf 117659958689846) (lf 4362346525) (lf 4362346525)) (lf 855787295844221082) (lf 1810525) (lf 136904835801273)) (node (node (lf 1384489) (lf 128658296356966) (lf 1384489) (lf 1384489)) (lf 292768064666468384) (lf 15504007331) (lf 3195149))))) (node (node (node (node (node (lf 548883) (lf 3211535) (lf 548883) (lf 548883)) (node (lf 57728185999399) (lf 138554169589866) (lf 57728185999399) (lf 57728185999399)) (lf 6644359235) (lf 59930162274341)) (node (node (lf 139273) (lf 15301910628) (lf 139273) (lf 139273)) (lf 11745452199) (lf 5436448837) (lf 61030211084331)) (node (node (lf 3246879176145877778440) (lf 14630920282) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 101717107859607) (lf 122610110882003) (lf 140203773485263)) (node (node (lf 88521290481808) (lf 136351656640566) (lf 88521290481808) (lf 88521290481808)) (lf 35738222026805) (lf 6241820749) (lf 1153058409375531192))) (node (node (node (lf 303109) (lf 3277119) (lf 303109) (lf 303109)) (lf 8560081976655523119240) (lf 55530505183301) (lf 1044961022799544484)) (node (node (lf 14161207443) (lf 11275395112) (lf 14161207443) (lf 14161207443)) (lf 3691421747) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 120407194837147) (lf 102264782405656) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023607) (lf 5973401685) (lf 17248886993)) (node (node (lf 55528894275619) (lf 14362001472) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 6376054863) (lf 563017030879117372))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167022243) (lf 98531217785703672605851654) (lf 127008828350631)) (node (node (lf 702645114753925252) (lf 14630838362) (lf 702645114753925252) (lf 702645114753925252)) (lf 12282388627) (lf 5436448841) (lf 130307900350669)) (node (node (lf 10805813397) (lf 11274879016) (lf 10805813397) (lf 10805813397)) (lf 136901614297269) (lf 8120901705) (lf 811091)) (node (node (lf 6641602578041397330052) (lf 17046683720) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956087) (lf 1144036915530088654) (lf 572024230268092478))) (node (node (node (lf 918828892453732484) (lf 12080685108) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686309) (lf 12175256455500821782594) (lf 57731139051561)) (node (node (lf 118208171548823) (lf 11275477032) (lf 118208171548823) (lf 118208171548823)) (lf 101716973625493) (lf 981902380672499858) (lf 69826438324271)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (lf 105016045559987) (lf 121510733373595) (lf 7986798647)) (node (node (lf 127005338443943) (lf 125358956118106) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196298414) (lf 6778806307) (lf 3162371)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 3837174991453258285064) (lf 139654889193596) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 15235326147) (lf 486444291670442020)) (node (node (lf 1187977) (lf 15704563818) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 13758980293) (lf 131407546245323)) (node (node (lf 119309428007063) (lf 15436226662) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552530086) (lf 122610110881943) (lf 9372022478413690945710)) (node (node (lf 11476967587) (lf 12482838586) (lf 11476967587) (lf 11476967587)) (lf 33539064504365) (lf 8389369885) (lf 8389615675))) (node (node (node (lf 1351813) (lf 3227973) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 125907840311491) (lf 61029808365639)) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 14027448519) (lf 59930565189677)) (node (node (lf 102815008776339) (lf 117657945423896) (lf 102815008776339) (lf 102815008776339)) (lf 35737953542185) (lf 5973401673) (lf 1153052362330144944)) (node (node (lf 55528894341157) (lf 15704342592) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971885) (lf 8523603999) (lf 139104127525053))) (node (node (node (lf 368657) (lf 3219847) (lf 368657) (lf 368657)) (lf 1053944579064422562) (lf 127008023109831) (lf 1044962122311188646)) (node (node (lf 1237015) (lf 15436144742) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 1728595) (lf 16980484325)) (node (node (lf 14832345237) (lf 125355600674856) (lf 14832345237) (lf 14832345237)) (lf 101716973658265) (lf 136903762043033) (lf 1859795)) (node (node (lf 8412526040113757855876) (lf 15435874388) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705583) (lf 1144036915261587614) (lf 141304358887615))) (node (node (node (lf 9961593105864873607174) (lf 12483338298) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218149) (lf 129206375243971) (lf 136904835916005)) (node (node (lf 118209782145171) (lf 12215001142) (lf 118209782145171) (lf 118209782145171)) (lf 828761849185206420) (lf 414379549934632980) (lf 16040943847)) (node (node (lf 14966579351) (lf 136351522422836) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 120410684874907) (lf 66528373178424)) (node (node (lf 127005875298467) (lf 138553095848026) (lf 127005875298467) (lf 127005875298467)) (lf 9371806279240076607646) (lf 7181459523) (lf 3227907)))) (node (node (node (node (lf 1597575) (lf 3277079) (lf 1597575) (lf 1597575)) (lf 101716168335525) (lf 14161633475) (lf 128108474425509)) (node (node (lf 1204243) (lf 16912523388) (lf 1204243) (lf 1204243)) (lf 35737416622121) (lf 14832771277) (lf 131407411962059)) (node (node (lf 7969822190145161576596) (lf 16644186232) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855784546461073558) (lf 118211661586583) (lf 16040960177)) (node (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (lf 35738221977645) (lf 139103053766813) (lf 8255266907))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 1026932878448541828) (lf 4353927054535982366758)) (node (node (lf 29139004497941) (lf 1105984) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 14966972619) (lf 68726792429613)) (node (node (lf 837756402579759250) (lf 128653061865496) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 48934106505241) (lf 1153051262549885104)) (node (node (lf 125905424130211) (lf 688200) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022429913244) (lf 69825364418591) (lf 139104060407996))) (node (node (node (lf 1417361) (lf 1187845) (lf 1417361) (lf 1417361)) (lf 3288703013) (lf 44535120453701) (lf 66527500755045)) (node (node (lf 47832447049751) (lf 16644104312) (lf 47832447049751) (lf 47832447049751)) (lf 270245118056103956) (lf 5704933395) (lf 16980484269)) (node (node (lf 4228128799) (lf 138549740404776) (lf 4228128799) (lf 4228128799)) (lf 833265998702641304) (lf 16644776088) (lf 8523817079)) (node (node (lf 30239724216359) (lf 17046683732) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 51683221241888) (lf 140754603065534))) (node (node (node (lf 1302663) (lf 1089608) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 129207314800843) (lf 136904835915945)) (node (node (lf 7896026202252887867526) (lf 1187904) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 2287648496959042666518) (lf 1761367) (lf 17114718439)) (node (node (lf 2214846489) (lf 12214337590) (lf 2214846489) (lf 2214846489)) (lf 105015911211163) (lf 999920078253801626) (lf 141303956185305)) (node (node (lf 8486322021408760414342) (lf 136354743648356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 2398355985748246003744) (lf 15369789603) (lf 3227913)))) (node (node (node (node (lf 873787397950718084) (lf 3178789) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222821) (lf 46734143692867) (lf 128108474179749)) (node (node (lf 10403094675) (lf 1187975) (lf 10403094675) (lf 10403094675)) (lf 11879702697) (lf 15906611405) (lf 1071986469458690250)) (node (node (lf 1269787) (lf 17046839422) (lf 1269787) (lf 1269787)) (lf 31339772813337) (lf 972895731106496662) (lf 17248919785)) (node (node (lf 8338730055520019054755) (lf 138550948364346) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311901) (lf 138553297830044) (lf 68727664902236))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 47834058006599) (lf 131407277777095)) (node (node (lf 83417800140907063963435012) (lf 1106004) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12148170915) (lf 16040845519) (lf 16980484331)) (node (node (lf 10805813403) (lf 98967321215016) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 5973385241) (lf 974899)) (node (node (lf 99517413531813) (lf 15435874376) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 140202699612367) (lf 69826438225983))) (node (node (node (lf 1679493) (lf 10201636888) (lf 1679493) (lf 1679493)) (lf 11879686315) (lf 3246987285079943315464) (lf 66527500754985)) (node (node (lf 87421443301523) (lf 17046757502) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995749) (lf 14430134467) (lf 1957999)) (node (node (lf 10805829787) (lf 12080119860) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 122610379350219) (lf 8523800679)) (node (node (lf 56628540203047) (lf 128657222615126) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866527) (lf 1859683) (lf 17249067261))) (node (node (node (lf 1695903) (lf 14362386518) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 1053962173398221003) (lf 16712016041)) (node (node (lf 31338296188951) (lf 1187924) (lf 31338296188951) (lf 31338296188951)) (lf 4353710855362368028694) (lf 4353854988144777773078) (lf 17114718383)) (node (node (lf 4362346521) (lf 119858981978166) (lf 4362346521) (lf 4362346521)) (lf 855787295844155546) (lf 6241869909) (lf 140754200363224)) (node (node (lf 26940786663461) (lf 136354877866086) (lf 26940786663461) (lf 26940786663461)) (lf 292768064398032928) (lf 15772442819) (lf 3244301))))) (node (node (node (node (node (lf 548899) (lf 3244303) (lf 548899) (lf 548899)) (node (lf 57727112224777) (lf 139653681234026) (lf 57727112224777) (lf 57727112224777)) (lf 13356277955) (lf 486445941139456068)) (node (node (lf 270353) (lf 15435874309) (lf 270353) (lf 270353)) (lf 12819226795) (lf 7315497029) (lf 4501501009324950700074)) (node (node (lf 3246879176145877762056) (lf 15301640209) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 105015642841239) (lf 119311441748167) (lf 140203773485231)) (node (node (lf 88521156264080) (lf 138550679928886) (lf 88521156264080) (lf 88521156264080)) (lf 35738222026797) (lf 8389369941) (lf 8523849851))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (lf 8560118005452542083208) (lf 55531042054213) (lf 1062975421309026468)) (node (node (lf 12013756563) (lf 12080021511) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 6375989319) (lf 1941613)) (node (node (lf 102814874558611) (lf 10201071640) (lf 102814874558611) (lf 102814874558611)) (lf 31339772715033) (lf 48934106603593) (lf 17248886961)) (node (node (lf 29140078370853) (lf 14630469696) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 8523604055) (lf 68726725247036))) (node (node (node (lf 684626317392527492) (lf 3342703) (lf 684626317392527492) (lf 684626317392527492)) (lf 837765199746654370) (lf 118211393151171) (lf 131407143297191)) (node (node (lf 810731505810817156) (lf 15301640199) (lf 810731505810817156) (lf 810731505810817156)) (lf 12550824099) (lf 12396576851988690042896) (lf 130307900350637)) (node (node (lf 12684894365) (lf 11274977320) (lf 12684894365) (lf 12684894365)) (lf 101717107875993) (lf 5973286937) (lf 811059)) (node (node (lf 8412490009117514285188) (lf 14362001492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823350956079) (lf 1004422578034032798) (lf 572022031244836926))) (node (node (node (lf 253969) (lf 12214255621) (lf 253969) (lf 253969)) (lf 12685025453) (lf 120410416455883) (lf 66527500509225)) (node (node (lf 118209782161559) (lf 12080021521) (lf 118209782161559) (lf 118209782161559)) (lf 103915996881045) (lf 51132995624981) (lf 69826438291535)) (node (node (lf 12819095707) (lf 125356405981236) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 122610245066955) (lf 7986667575)) (node (node (lf 127005875314855) (lf 126458467762266) (lf 127005875314855) (lf 127005875314855)) (lf 1144019321196298398) (lf 7181492323) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (lf 3837174995301750325256) (lf 13624729795) (lf 486445941139210276)) (node (node (lf 1319057) (lf 16643981317) (lf 1319057) (lf 1319057)) (lf 16040583343) (lf 14832738507) (lf 131407546245291)) (node (node (lf 119309428007061) (lf 15704342545) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552530070) (lf 119311441649815) (lf 16040960233)) (node (node (lf 12013838499) (lf 12482936890) (lf 12013838499) (lf 12013838499)) (lf 33539064504349) (lf 68725718556749) (lf 8523833451))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (lf 58827831894059) (lf 112163408068740) (lf 4353927054535982596166)) (node (node (lf 29138736029715) (lf 12482723847) (lf 29138736029715) (lf 29138736029715)) (lf 3691405347) (lf 14966989007) (lf 68726792478797)) (node (node (lf 120407194820755) (lf 119856968712216) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 8120901719) (lf 1071986469257216176)) (node (node (lf 88253503491431971867082756) (lf 16643981376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971869) (lf 69825364451415) (lf 140754468831452))) (node (node (node (lf 630801) (lf 1105925) (lf 630801) (lf 630801)) (lf 1417261) (lf 963883583311200390) (lf 1071984270166769830)) (node (node (lf 30238650343447) (lf 15704342535) (lf 30238650343447) (lf 30238650343447)) (lf 270246767524986916) (lf 5839167571) (lf 15906676941)) (node (node (lf 14832607389) (lf 126455112319016) (lf 14832607389) (lf 14832607389)) (lf 136901614280873) (lf 16644776150) (lf 1859763)) (node (node (lf 1368103) (lf 15704342612) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 6376104025) (lf 141304358756543))) (node (node (node (lf 1302673) (lf 524293) (lf 1302673) (lf 1302673)) (lf 15906349229) (lf 129207314784459) (lf 128108608659625)) (node (node (lf 118209782210711) (lf 12482723857) (lf 118209782210711) (lf 118209782210711)) (lf 846776247694688404) (lf 396363501956268052) (lf 17114718443)) (node (node (lf 14966841503) (lf 138550545711156) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 999920078253867210) (lf 66528373047352)) (node (node (lf 127005875364007) (lf 139652607492186) (lf 127005875364007) (lf 127005875364007)) (lf 35738356260921) (lf 15504023779) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (lf 92919941079177) (lf 15235375299) (lf 130307497681093)) (node (node (lf 1543675923) (lf 17046683653) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 15906513101) (lf 131407411962027)) (node (node (lf 7969822186296669536392) (lf 16912449553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 122609976533143) (lf 17248936169)) (node (node (lf 15235080355) (lf 126456320278586) (lf 15235080355) (lf 15235080355)) (lf 35738221977629) (lf 138553297944780) (lf 8255266875))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (lf 129204361732267) (lf 125358017388676) (lf 4353927053985891008550)) (node (node (lf 46731190542357) (lf 589831) (lf 46731190542357) (lf 46731190542357)) (lf 92484965266054652776169490) (lf 16040714443) (lf 13429788191944845393964)) (node (node (lf 981871590655615122) (lf 136349643374616) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 66526426882073) (lf 1007735)) (node (node (lf 99517413499043) (lf 14362001480) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429847708) (lf 122610245099727) (lf 2089087))) (node (node (node (lf 1679505) (lf 1089553) (lf 1679505) (lf 1679505)) (lf 7315267629) (lf 48933166964805) (lf 57731273498697)) (node (node (lf 84022336846697872777953286) (lf 16912449543) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 270246767524872212) (lf 6107619411) (lf 139104127590605)) (node (node (lf 6375612447) (lf 139649252048936) (lf 6375612447) (lf 6375612447)) (lf 1116994424628740264) (lf 1794139) (lf 8121147495)) (node (node (lf 56628003282983) (lf 119861129461846) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 51683221176352) (lf 140754602934462))) (node (node (node (lf 1433735) (lf 688133) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 129207314768067) (lf 16712016101)) (node (node (lf 7896026205551489900678) (lf 589841) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4353710855362368127014) (lf 52232641372183) (lf 16040911055)) (node (node (lf 4362346527) (lf 12214403126) (lf 4362346527) (lf 4362346527)) (lf 102816351084699) (lf 990912328639266970) (lf 141303956185273)) (node (node (lf 8486322024707362447494) (lf 138553766936676) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 292768064666533936) (lf 15772475619) (lf 3326217)))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (lf 128105521160357) (lf 55530236715075) (lf 130307497435301)) (node (node (lf 14161191059) (lf 10200743943) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 8707854109071898132676) (lf 1071986469458690218)) (node (node (lf 10404368998033204142098) (lf 92369177608216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 999917878962077846) (lf 15906709713)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 1826911) (lf 68727664902204))) (node (node (node (lf 1630343) (lf 3211625) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 56630687899719) (lf 128108608413863)) (node (node (lf 99516071190675) (lf 14362001415) (lf 99516071190675) (lf 99516071190675)) (lf 12148170899) (lf 8781650092566125297862) (lf 15906726093)) (node (node (lf 10537361557) (lf 100066832859176) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 66526426865737) (lf 1007715)) (node (node (lf 125905692598437) (lf 15704342600) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 140202699612319) (lf 572024230805094494))) (node (node (node (lf 1417373) (lf 11274616837) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 3837319124235667931144) (lf 57731273269289)) (node (node (lf 100615582834835) (lf 10200743953) (lf 100615582834835) (lf 100615582834835)) (lf 103915996995733) (lf 14430134419) (lf 69826438324327)) (node (node (lf 10805829783) (lf 12080185396) (lf 10805829783) (lf 10805829783)) (lf 4501284810151336230954) (lf 122610379350171) (lf 8523800663)) (node (node (lf 100616656707747) (lf 136353804124246) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 6913040483) (lf 17249067257))) (node (node (node (lf 1695919) (lf 14630469637) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 1053962173398212802) (lf 1117020816129425576)) (node (node (lf 48930482233367) (lf 14362001425) (lf 48930482233367) (lf 48930482233367)) (lf 105015777091763) (lf 4353827965996922093590) (lf 140203773485287)) (node (node (lf 87045020344130017658339344) (lf 125356540198966) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 846779546229620890) (lf 8389369947) (lf 140754200363192)) (node (node (lf 22542605918217) (lf 138553901154406) (lf 22542605918217) (lf 22542605918217)) (lf 292766964886405152) (lf 15772442787) (lf 3260685))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3837174995301750325284) (lf 138555109113976) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 13624713411) (lf 486445941139456036)) (node (node (lf 401425) (lf 15436128358) (lf 401425) (lf 401425)) (lf 16040452267) (lf 7315628109) (lf 4501501008774590709802)) (node (node (lf 119307280507029) (lf 15302008932) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 119311441748119) (lf 140203773452495)) (node (node (lf 3422871587) (lf 139650191573046) (lf 3422871587) (lf 3422871587)) (lf 35738222026781) (lf 6241820701) (lf 8389615723))) (node (node (node (lf 1122437) (lf 3178821) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 55531042086981) (lf 1062977070777794724)) (node (node (lf 14161240211) (lf 12080701492) (lf 14161240211) (lf 14161240211)) (lf 3557187619) (lf 7449862223) (lf 68726792478821)) (node (node (lf 120407060603027) (lf 10201137176) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136297) (lf 66526426882133) (lf 15638077617)) (node (node (lf 55528357437477) (lf 15301640256) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 6376054815) (lf 141304224653533))) (node (node (node (lf 756683911430455428) (lf 3252619) (lf 756683911430455428) (lf 756683911430455428)) (lf 1053937981860438178) (lf 127007486173379) (lf 1071984270166999238)) (node (node (lf 810733704834072708) (lf 15301927012) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550824083) (lf 14027448525) (lf 139104127639757)) (node (node (lf 14832378013) (lf 117659019165736) (lf 14832378013) (lf 14832378013)) (lf 136901614297257) (lf 8120901657) (lf 679987)) (node (node (lf 8412526037914533249156) (lf 14630469716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956063) (lf 1144036915530088606) (lf 4686022498755334094910))) (node (node (node (lf 385041) (lf 12214902838) (lf 385041) (lf 385041)) (lf 15906250925) (lf 129206509478091) (lf 13282196222757233557544)) (node (node (lf 100615985488019) (lf 12080783412) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163571364) (lf 46734814781461) (lf 69826438291503)) (node (node (lf 14966579355) (lf 126455917625396) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 122610245066907) (lf 2039929)) (node (node (lf 100617059360931) (lf 128657491050586) (lf 100617059360931) (lf 100617059360931)) (lf 1144019321196232862) (lf 6913024067) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3211543) (lf 1204359) (lf 1204359)) (lf 3837174995301750308872) (lf 14161600707) (lf 130307766132963)) (node (node (lf 1450129) (lf 16644087928) (lf 1450129) (lf 1450129)) (lf 8781505959783715651750) (lf 15906480331) (lf 130307900334251)) (node (node (lf 6789122479188201341064) (lf 15704662122) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828762948696850582) (lf 122609976631495) (lf 17248936173)) (node (node (lf 15235063971) (lf 117660227125306) (lf 15235063971) (lf 15235063971)) (lf 68723570860085) (lf 68725718556701) (lf 8523833435))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 1026932878448541828) (lf 4353927054535982596134)) (node (node (lf 46730922074131) (lf 12483354682) (lf 46730922074131) (lf 46730922074131)) (lf 3691405331) (lf 16040730831) (lf 68726792478765)) (node (node (lf 120409073901723) (lf 125354526933016) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023605) (lf 5973401625) (lf 1153052362329948336)) (node (node (lf 95119098552483) (lf 16912449600) (lf 95119098552483) (lf 95119098552483)) (lf 851282596235411612) (lf 69825364451359) (lf 140754468831420))) (node (node (node (lf 9887797121271134814212) (lf 1089543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009387) (lf 1035941177349128326) (lf 1071983720075411622)) (node (node (lf 47832447000599) (lf 15704580202) (lf 47832447000599) (lf 47832447000599)) (lf 270246767524986900) (lf 6107603027) (lf 15906676909)) (node (node (lf 8117414157133615939732) (lf 128654135607336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614280857) (lf 14564376728) (lf 1728691)) (node (node (lf 30239321546787) (lf 16643981396) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 6376103969) (lf 140203773386943))) (node (node (node (lf 1433745) (lf 1089600) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 120410416439491) (lf 16712016103)) (node (node (lf 6715326495144419672198) (lf 12483436602) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163456660) (lf 414377900465750036) (lf 16040943823)) (node (node (lf 8191210140627843104918) (lf 139650057355316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276715) (lf 8191345281055680184474) (lf 545000433077911608)) (node (node (lf 6715398561535624495238) (lf 126459138850916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356260897) (lf 15772459235) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3277083) (lf 1597587) (lf 1597587)) (lf 101716705222823) (lf 8338874188302428700867) (lf 130307766132933)) (node (node (lf 3422724115) (lf 17046741118) (lf 3422724115) (lf 3422724115)) (lf 11215841098488869093392) (lf 14832738501) (lf 131407411765419)) (node (node (lf 7969822190145161576584) (lf 16912621692) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558581) (lf 999917878962176198) (lf 16040927441)) (node (node (lf 12013887651) (lf 128655343566906) (lf 12013887651) (lf 12013887651)) (lf 68723839311925) (lf 121510666272924) (lf 8255135803))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 1630279) (lf 128108608643271)) (node (node (lf 46732801155093) (lf 1105992) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 14966972615) (lf 13429788191944442740780)) (node (node (lf 1286173) (lf 138548666662936) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 5973385289) (lf 974947)) (node (node (lf 125905692565667) (lf 14630469704) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022027194524) (lf 140202699612375) (lf 69826975227999))) (node (node (node (lf 1286277) (lf 1187973) (lf 1286277) (lf 1286277)) (lf 7315234853) (lf 48933703852103) (lf 57731273498665)) (node (node (lf 84023517438318590189256710) (lf 16912539772) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103916265447603) (lf 5839151171) (lf 139104127590573)) (node (node (lf 4228112407) (lf 100067638165556) (lf 4228112407) (lf 4228112407)) (lf 1116994424628641944) (lf 52233044189267) (lf 8121147479)) (node (node (lf 56628540153895) (lf 125358687682646) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 51682952740896) (lf 140203706269886))) (node (node (node (lf 1695879) (lf 1089620) (lf 1695879) (lf 1695879)) (lf 7449468967) (lf 981897982156300482) (lf 15638241449)) (node (node (lf 7896026205551422750854) (lf 1187912) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4353710855362368126998) (lf 4353854988144777773126) (lf 16040911023)) (node (node (lf 35736342732825) (lf 12214501430) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844221098) (lf 999919527894007962) (lf 141303956054201)) (node (node (lf 8486322024707295297670) (lf 139653278580836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292768064666533920) (lf 15504007363) (lf 3178765)))) (node (node (node (node (lf 73733) (lf 3309873) (lf 73733) (lf 73733)) (lf 6789194545579406164104) (lf 55531042021443) (lf 1062977070778040516)) (node (node (lf 10403111059) (lf 10201653272) (lf 10403111059) (lf 10403111059)) (lf 797232803100295312) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 87421711769747) (lf 98966247473176) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558569) (lf 999917328870719638) (lf 17248919761)) (node (node (lf 29139809902627) (lf 589888) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 6376087639) (lf 68727664771132))) (node (node (node (lf 40134926082057) (lf 3178861) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 56630687883331) (lf 131407143526599)) (node (node (lf 99516339626131) (lf 14362402902) (lf 99516339626131) (lf 99516339626131)) (lf 12550856883) (lf 1712209) (lf 15906726061)) (node (node (lf 12684861595) (lf 102265856147496) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 48933972287513) (lf 1007699)) (node (node (lf 125906229469349) (lf 16643981384) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211759) (lf 140202699579599) (lf 572024230805094462))) (node (node (node (lf 1679517) (lf 11275378728) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 3837319128084159971336) (lf 66527500738633)) (node (node (lf 118207768879251) (lf 10201735192) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447589) (lf 14698569923) (lf 61030076833839)) (node (node (lf 12819112095) (lf 12080283700) (lf 12819112095) (lf 12819112095)) (lf 4501284810151336230938) (lf 121510733439179) (lf 8523800631)) (node (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 7181475939) (lf 17249050873))) (node (node (node (lf 927837191354318982) (lf 14630821978) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 1679437) (lf 1925227)) (node (node (lf 3246879176145877778452) (lf 14362484822) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 105015777091751) (lf 4353854988144777674774) (lf 131407411994831)) (node (node (lf 88521357631641) (lf 126456051843126) (lf 88521357631641) (lf 88521357631641)) (lf 855786745484361882) (lf 51133398294605) (lf 140754200232120)) (node (node (lf 57727112241189) (lf 139653412798566) (lf 57727112241189) (lf 57727112241189)) (lf 1597507) (lf 8634112179769926238370) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bb45ad877e96bb1bb454c4b5581f621642a58b550efd2d6e2908b3896af22345ae88750a6e21c25aac0fb10b2208c4308aed804600841a48aed10c92b363af8acc968319d43be4b1387862c2a411c8231672208c295887095ff0d3c3bf4acd87861f02411c87901f621641a7854b0f02032c5668865157207343288023003e208c57f4acd904621743288023003e2c4c10548238ca22b321e8c06b07a2201c4218822967b06fc33b862096430ef43e04b158da62c1e1d587ae90170eb41d5880a95fb10f43164adb8bde1d42565c3350ed903ee07d886c958f1d4c3b44abd837e19dc52fc5ef0d72188207dc0fb111a0cec5ab4a5d8ea61db2434c4a11641202e36880628fdf01ac3f7880a81f72c540658acb019e219407d886910c22da44328adb10d321a457e8b4110d921a63a08023004221b44348861065a0b42434c86d10a6213400e8af915720adc1a18b0711221f6444a87910f1e1e34434887d11120e94563847305d20b9c0c48a5d16aa1d4419b8a4b10ba04c405f81bb14bd03ee56580cf10ca2c540658b5b01f62cf455e4b6d871e0d7a59ecb3d10c22da6196886c967b2cf457c8ab910da0c5407c833710ba079444283b916da22443ec8b6896db0ee43b98853109a00745b6886907120114438843d004a007c1fc845d0522195411481bf11012db61dc83d716d12cf618a87810ca22cf4430833116d72174566c67315992cf618a878115722cf442e833710d92da65858894967b19cc59e4b678e9a1a725b2c3b90f812d8e0988576959721e458a80cb16b62d74565886c959b19e4566888495970c54190833710ca2174565877d110a194433c8acd959a22025b0c3150efd2d7643a802500421f7c5ae4b5f880a113a5aecb1d11212d6e5ab886c96931d6c5a44b5986861e025abcb1516ab008400f817b02092d4e1d287b296a304c41bf4b4f8d9a018a5a6c65b0ed52d2e2ce87530f812d2637287bc968f0e5c1fb4b458b4a1f1256dc8610e822b6a566c02500462b325a1c7570ed1290e3688a4296830c54196833710c2217455c81e50efa2cf6442876116792cfe2ee862c967b19440e681e50cf222144388881087a2cee2ee8630957b0c5455e4b3995f621d255ec77d0ca22af43378884957b009400f8abc966f07943244afd804a008c00f8ab9068607343be865104162bf44384b35857e0f5c1bc4b3389721cc2598c5bf165f1c1c3e84b2d8dce1efa595c1e515b92b863e98ae10fa92ca6144807e964f15f42e94b258cde1dea591c3430efd2c8625187bc963f16743de4b1d8b0a13c258dc38107ed2c6636e8634962f0aac17a4b158a8a21c2589c66f0cf622140eb885c962316743e04b0f8eb21db2586c16d07d1129e3e084a70f7d20564258814961716943ae87c096130e0416a4b078f161e1443483d711292c161d2837896071d5c3b64b018b5a1f0257fc20b10b92bee012802115f52bf622e885d087a07944424afb899a13b257cc2b706860c3257bc3890f3d2bd62da84730aed2bce36b806295e31bcc3e94aef8892147a565c34703ca19cc1878acb089228f2576c2a305a12bae2d087c095d3167428c4ae78b72147a572c4750aed2b8e37987d095c3170437d807e95bf16743e34add856e0cfc1874adb804600841684ad9869a1e0256bc43708b92b560df822095a71d341734ad18b6e147a567c57d0f3d2b362ee86089597213400e8ac985860b0400d4ac790a621341ea83d300fd2b16335877a95871b043d74ac1888213dc253862c957f10dc27b4abd90e210f422e4abb8de61cc255cc2b706860c3a55bc2a5071e0b3255ac2a306320b42559c49700c52ac62128608955f17743034aad8f262aae2678748952312345484aa98c46188424c86cf00c52a9e3118621093210b254dc4b915352a9612186a29547077c339864a95431bac3514a9f8ea61efa54ec6a714712a6e146807e95331f743e84a978bf2006a54ac23d06fd2a4e0eb862e9523123c3d64a8f8e9e0dac2b84a8d8fb61f52545c23306f52a261ed83d900fd2a1e2fc8750950b17cc3a84a838fb62a0637c87d081a3034c0688a7f83b2076c519ca33000d29f605584ea94f70f6c2e087d694f31f6c3e84a778fb61f4a53ac37902da15c2539c1310ae129c606782f694df075c17a4a6d819e13ea535c49b0d3529a635d869a94cf16f42dd807e94cb17d43a84a638dda1a6a530c73f084a14942744a47800e06ac5234a5f80c616442ba8a5d89c2137c00d4a5b8b22018a52cc3a91481295e16282c70035295634e86a304da123c0314a538fb61eba528c2890335293e376869c90071f6c3d647f990061fa602787e90ff11f8e3f18006949b17ec23a86a0949717ec2fe801a9493001c523c04f0fc621243fb4a458fb21f42521c6d300c5290636486c700c528fe23985bb0ad928f63a68a2294771d7c1e487be94730e5c3ce4a378ec218b251ac46f082d28ce03587e71096200a518c80300d528b608d8a2c945f0c8c3b54a2d815602a2515c2ab0e9128a620584070d35289e26d84dd00352896072851a944707943254a21837e188a50cca191429287e19789729433285c50c81bf143b25cc50dc3391279286650b8327064606fc4a04a17862a0b9c50aca1312e60cbc4ab4a13863a0c8c4ad4a0f941e284629c852d1389283e4e7852313b92836099800900c5) (q (ReplayFast.packedGroup 6 0x13a2620c381059930fe353860697b32f6447b4bf5899a13a25f7c08f01160d1c5da4bd98342243c2ef8bd90c0e243c048808f00e201bc3528c3b0ee619bc385872e97b32fd43008bef0342243c048808f0fba1df4337890b087a2abc352872f0db62f625fac1a1121e177c3bb877917ea181a61ec347061d30ee3538bf50fbe245a608c5210156304446f88fb18760fce2a583f311fd30ee489890f034223ec2ef88f70cbe2ac261cc5850f3530de1a6877c986b13342754c33855630c62668748985f07ac3274c2d83d6192a615c66311ed30a602a80510b2d304648785df034230445f4860a984f15ec2754c1f8cbe23da608cc110a42243c35286a7122e294c48d8c1f0fbe244c612c8f30ea62f2a611c4790aed30861de8aea983f3044352890f0d4e1ebc48b4c118a42307c4898c2305ca0b846108c109847307c489838101560684473833505a93046479833b18221dba610c08f01161944330822911c5307e07c81a1121e177c028885717d2032406182dd002a005c04e860b0c02243c048808f0d4a1a9c48b87df0e6619bc60ec5ff0ea1306e1de8b0a982711e42ba4c07887a07fe36e862c83fb16943de41fb899a161427541a1833a301c48981a111e607f460988e30352239c0fd82b905d602ac0ff88ff1833148460c41fb833a304c47181a911ce23cc29088ef03f602ac0ff88ff183323ec1f9c8f7099a109427641ff8a42152c47b88df02f600fc19b810483f70674046808b05d60bbc15082b7070223ac18f83bb05ee0bd406581fb021e0fcc0bd88de83fb23cc0d08c0712260674290890f062a1de460c88e7069a0d0c1a788e311d6237c60d88ef07760aac17a81cd03fe07ec0fe81d712162fa447b845d02f610dc1f981050c960e04055874d05d9306e4878c07122606844798c1911ce0ae41a788df069a238c3bc8777062a06743008521011e23dc0bd803f020a02ac17683a5174130663bc8777062a06742ef808f011606a4471834706a2088c47588df039a0a8c17c82f5019e0ee41e188ff123623ec3ea85b7155a240a60ac2ab05ed304e047808b0cf608a20d0c1a111e52fce1a182b705cd06866098c0712260674300852117de23fc2a58be911ee237c47d817b182a19ec3bc88e30352069c0d0803f066e239c2308bf30209305660389130c022fbc47f854b11be05ec47d88f717d2304c0ce8521182a23ac60b88e30352069c0d0803f066e239c230810506862fce2618bf2982f023c0458347045130563b1875f12161a1c48d4c13980e244c0ce8601011e022c32888f70cc61954471890b04521a1c1a3891b0ebe23aa606c7551819301e29088f3033a3044603890b181b194c3b44c07980e1dbc18a8323067230344754c07811e022c3288661180e238a608c6010ea61d5448d890b181e1dc43288686981f1d64475875512160c5419c8c0d91c6023c04581e5043d302e36e862e98130cf43b84c078452301618a876c97fb1e1c5fe442388461812601c59d0ad930061dd82f697ff0adc4754bfd8d4e1e725fdc4d109a629225f9c89b10ae02ac5f982eb07fe2fe615d82bd00352fde33787df0ef92fd6048808f0d4a1cca5f9c89910a6020405780b514912fc60ca81f097df1d743b0891b121619bc3434bed8fbe1eb25f5c79514552fa647b842511f51f9e42587e68ff31fe40354be78b3a174a343c091011e015402986f315761a1636c872c89030a8c17b44638d0e1a14240846297cb0e0c1fb4be38eaa1dba5f0c32f17bf0a941c182cc9577024404787db15752f762678bdb8af613a23fbc7f7009d2f662ef8091011e1a9439986f30ca218b448547e58b3a16843f24bd787021e7a5eac38f0f3d2f4e18a8b0297a3237c5e7c4cd179b02dc2754bcb86761db23f2c56d12051f8e3f287e2979310f427b4bc7872e1e7a5e2c0b7059d2f0e3538bc1884a181257ac4d915e92efe39d8bbd816e06a419882d088671a9c30243b3880e122c21943b1876601741d84bbb83120c0c1754bb98f0a1e7a5dbc0a101dd2ed60f2822697671254248861e97631bdc0f48648975f2a4423b4b7988962de25d6c49708592eae26d84491752191c28f86f70dea03b403f4ba980321124323864b0dee07ba5d3c6f70e612e96379890a974700e401e851f117d2e86029805501221b643994b9f9386198c4fb4b9d8ca200ac01688730cba198c4438883173717b43114b99866200fc0824b97972a26ec331894c972b195432b8942972713642bb856d0a3e027c2c9813294b7164c52d4b918cca2e3e19c8770971b0ce43b54b8b8a622d0a5c4c78f0f812e1e1978b02970b1e3c5664b8383ba0c3a5c0c74f06192dfe3aa8b7d8cb21da25bdc7910f812de637a864696ef19443b54b758db61ef25b9c5210ee12dc60f5830e96df1d643b54b6b8cca1dc25b4c1cd05e92d861e48b0a96b72224353888096af09a40314b398a421db242cc6610ed521361e187be90470d3c3be40fb911a208c42680fb10b22ce45b04b55839a0c3a426c823111a21345aa886d0ca20cac5b54b55862a2d52432c54b0f0121364308823111a21b418a8b5501962d5c4328af90cf61dcc07d88590196214c426801d008e045c08a814302be06025abc651063e2daa5aac0fb10b21e0459cc5210a962ce443c4823911a2d5c4114aed87860bd2411c0fb10b2208c4308b5510f2) (ReplayFast.packedGroup 6 0x34f6606890a8c7f30a426c8bd100de014c42b889b00e20154224863f0ea2295c696857708f21aec375869d032e0912612cc2911fe13645e88c250a3e34f42248ac90ea218fe31b863f191934f661484d917a2226c038844f082210343a88d270aed309647f8d3b01ca237c47d8539184a246a69dcbd118a61f6c6028d1b11f6242c3aa8c92950b215c44d801b15922a1269cc017013e308a69bc8df01ca23aa69ac78d0f7d34ce34c837e9a6334c4697891a9a630ee466f4d2f878623ca66fcbd119bd34b603680511a5702940994ac990ae226c5644d29870631d2693c06d00a20afc16181329727136428f80eb057e0b045c98475003534962f68ce49a471bf43e84d218eaa1da25fcc85711362fe43a84d1f8a861dc268ec5430ed1346e3ed8ae29a33113c00b80190822345e16487509a2b024404786db0dba1cbc35d890e9a270e941f04c5d8ca219ec62e4d118b422e22687c79b0122023c35286a70e5a1bac4874d0d83be1922685c6db0f7d342615c8ada9a0f19ac3244d058a921dc2681c4d50b3e14b427b4d01860a1d4262ecc5d0c5d33fe15c875099fb0af43a84cfb8d96024404787df19f319d43994cf78b421ef267ac5ed037e19b43114cf3877a1efa271c0150032138a678c2f701a20bd2402c80500d533be21e84fc99db19a430f4ceb867623ca674c6cb14a53016048808f0ca23012673c4d509f5339615b875099c71b743de4ce187921f0255dc6510cb22aec4854cdf99aa1f5266ec4d50b3e13ea66dc48111cd3336666890a99b3005c0988c2299af0e5c3d24cd580aa01443ed859a99a71bb43eb4cd18a721db2667c61f0c76105a666c5ed120d332e3c3879e999306743034cc78f121e7a662c78b17a9330e1918b0e99831e2c57b4cbf8eae1da429888f6997b243c376872e997714d45814cb98d4a1e8a65bc1a9041532d601f820a99670ae41bc4cb1811a022c0728caf8692045a656c2c10ea132ae2f2862c99530ee417a4ca785460b32652c3b90fa5328e2a285d8994318bc1dc86db0fa5327e0bd85450ba532762a188f699370fbc2e94bcb8a8e2f2a64cc90b192b194c3b54c8f83522aba5ffc411089d2f4602a805117a22ffc2db859697ff314c5e888fb0b3a0154028891b0b2e15745ff8c95191e23ca648c1a90c11323e04780910d761cbc375890b191e32442bc86511926244c33d867511ee238c4838537084a17742e9860902f606a446f88e7192f152c57f4c95991e324432887df1226324e29c876899231aec048808f191a1b6c39987a911e61ef43e2879107720f0c47788eb057e0de25ffc91b191e13645ff890e991f024404787530ebe1d6c48988eb12161f7c337877b0efa1ccc5f7854b06861b2c47188df11ce2efc4834bff92361e3433f87bd0db61b744858c8b17fe244a646c091011e1cc43d3872c9917024404787df191319bc3984bff8a721da43b6865117fe307c4834bff8122023c038806f0d961cb438588f30bda0cbc191875117fe239a643c78d0f7932163528604990714ec62b4c81816e0b4263fc0b718fb14fc63dc42509e131e6151874898ef14fc2744c7583520b32639cacd11d531c6212860c98df06a43064c6d8bba1d2262cc5f50d3531562a08bca98a70154028859a97a301c403685cb00aa01442cd806d00e217142ad88fb11fe148c5e8859d18a631544898c5916060adc635c8eb18d30c8c4794c599226148c4738b8711e5315647d8579011a022c036889b00a2215c3ec8c5518b2005415d82c1018e03dc62fc10f0a9d31663ec877d11fe148c2668c69120e317c63586fd18b2242a635c74d00de014c3e986a306de0912634c8ff0cd6242c47b8c678ec22f2262ac74d11f623fc29184cd0ef2153c411835111ee3154631890718b6188a631c4cd188531560298857031a070a629cc5500da01c42e2855d17a216746298c6298cb043408580a898c7242c47d88ff0a46167462c4c61802a005c2ff4c538ea223ec47f8523099a29942f68a97120e304405480cb0d0e314c62fc65117b131760eb88e298b710642744c5998a223da62bc17b0ba531463b084cd179130663ec86510cae1df44718351069a306446f80b711cd2a5e44d88570bee2a5a626c08d01160c5419d811711bd301639887330de61b2c4858653120d2f4647d88ff189a244c293875717a2023404588f31796237c6028116989b01c4036805500a231342e587d90b353136626877e989f06a41684a6d8eca29b2626cbd111f623fc266859d0af201c4036805500a2172c2cd85230fb2313c4738b23189a0d3c4758a6d11bd313e47d8523011a022c5e78c4e97a323fc47d859d0af201c4036805500a2172c2cd852318a2244c3ec8c5711ce2f44473808d0116014442b8c5901ba0d24063811898b3032c47f808d011601b444d88eb01ee1d9415180150132027c0508119062a0d4447188f300de014c17c82f703ae0ee41e183bb1216246c47787d306fe1bf41234c57811a022c036889b18ae31444898b2301ea0d3c08c4c518196314447f4c57819623fc036889b013203dc591891318a3149c2668c5098ab015402885590b2d314e4898c518eae13ea627c8df18960442626c7570eca244c1a188ea979f14a45e74c4b815630d2624c05110ae02740634c4780de01b41d28b2307c13116048808f0dda1aec3974c43884a))) (q (q (ReplayFast.packedGroup 6 0x35c25eec6fb17ba1f4a6bec5c10b7e355c6b58bbf80fe230c45188cf1176227c5df8aac9af31f745068a530d961aec35287b10af22fa4592877b0ca219ec38687d10fa616dc2df85c117ba01fc45b88c3118e359c45d4bdd87ba35cc5ee8d719aae354c6b64d6f931a262c4c88d678a6e35762678c4297bb264c4d38383054a35ba506cd690df61be43768be90fba13cc5068bdd0b6e13642c887d5174601fc0b281690aee147c65fc40d08f12f76506814d17ba01842cb4bdd941a053416583ae94cf19d43134a0d8fba2fa46b486f90df635ac3cc8767100609b436586d10e1a299c3be877b062a14842a58cbf141a35745ee88c71acd28362db84d90faa15c40b2813f141935ae15082a5054635aa6aec7670f32299c29086ed0de632fc6bc8bdd13de278c6b889f097bb1bcc2128d5d17ba27926bcc7670f32299c379897d1aba25fa5f8c265075d1c463888bf09ad32fa43ee87d10fa616fc2e08d690efa1dec290854b1af20d1c1f0827f1af71cac39886d1099135e618a82cb06a60f7403f88b3116e228c45d889f007e35d60bd80b7020935a63ee8be90fa61f442df85c10b6e0e0433786750cf61c746ba82f107ba35a403f82a51166231c4518d77865631d26bac38107c209fc39786bb1ade35ce15282a312e135be6b789ef13e227244be89e31ae31d8c2f28aac9adf35b463a832b063225ca6b6c93d1aae25344a4894f128a311e3b18aac8e3b1c745f8c4c909261eb25f4c7dd09e6023c048863f19f6311440189070d4a35b45f487d10fa6322c398890b0ca219ec4718bf1191e239a5f8c4f30c7e1ec4037806d1136311c1f087790a16140c15b830f17e21d425f4c6a5121e177c3ee8be89adb1f74279863f0f62200c3528cfb120e311448785df074a239c6b68be98e1a1dec5f481a10c1535b667d89070122023c3ee8c8b0e62242c328867b191e238a6b5cd691ac600e401d8d391155358e03f8a891ac535a645789711acf01fc6b2c3df1ac717043ea4d5d8fb6200c386877d062a1a9437986ed1aae32fc32a8bc0997f0e045e2892694cf32fc4e48a671ab92fae3b18bea9ac3234c03f4d5f82d2147a6aec6f30dda355c16586fb0df227144e688bb10ee272c03f88030b82290c3ea83a907be05a44c689770ec62fac2658d199a32147a6adc0170032345a533c6f30dda27246ab86fb0df2273445d887713961d8440186d114860ea409f898d054a1e5453389c709aa1d22533ca671ab315c42b9841308f1355e2ee85df13f135563b28bea9aa706a43034801909220026a8c9bd13161e4c6a7c2a50e91351620384789a1f10f466ac59f1a6132fe3ed87dd140d202e40187b112be21dc4054c87990e32fa646c5270ed1321e4858c871236024404786510de633543984c8797a22edc489890b120e18fc3ab85790a5a1da448b87850ca2343a5e8cbb7122618fc3ab8bd11a8a242c65f86511a36323448d86db0dd61694643890e997f2edc4898cbf0c7d35363ab8c929a97346c48d4d4980d603544038843102535165db863f09e6244c5078c0d120d350e15282cc9a730f5c1894d318ec213da629c5610ea1306660c8bd8976f314c47d8cfb120e18fc26685230af22eda697c2a314e134b63ee877a9a4f1e1c6a24cdf8f0a07f2614c7850f353096485865511ed2ffe15f8312976f310c47b4b938dd6191a1bac3750ea12b262958c62950b14bc62b4a57857e1d423d0c3890f41292e1a7854e8c7f30a45e8806d113623fc26c8c2512262ffc2a5863f0a3e292c3a88bb7060e295c485866f0c95295e6148c5311fe30944898bff0a961364525875111362f4431f851f00da2edc42b8b93121e179454289070342295a542cc53184a33ec4894a5791ee2fa432a8608949723fc5e88c25122630a426c863f0a3e2ffc47b85db14ae242c5258a850be22b22525cbd1185223fc26c8c25122618fc28f8a5712161d342ed80cb17fe23dc2a588df11f6215c44d8a4b0bde03ac04c890711d6195469887631562067466f88e705460c6c17b4cdf91fe30944898bff0a96237c17682eb07020c544798cdb82f60fda542c4d90a3e295c48585db11ee152c036889b00e2015469c80ef150a2b264838be90caa06843044a5780e2015454b85f51a7118fe47f8c53113601c452b84110c7d295e6298c2911fe13645e8885711361d4456488eb19b615dc696837106ea295c66f84491216349c35d8a4c9a4f246c3af890f0f1a1b7469787be99b723fc629889b00e2103431fc63f089d30563c88a3a97ff30944898c53185223fc26c8bd100de01b442b889b0a32145c60a87d90faa1dfc18083e117fe1d441b88cdb14ad2ffe6298c25122630543ec8c2911fe2f4426c807111361f4428b877b0c762ffa60acc2911fe13645e88c251226145c21b851910ae226c48d8c1501d62b243a885db1496243c54b8d2712161dec3ad86dd0ca218b2693cc2512261f7c6294ac99a4e336c5644c15923630944898c5300de01b41f487df1829336e2068576982b23ac5e88c2911fe136461289130a3223cc1e1877f062a23ac3af80cb00da226c60a80ef069e336a60ac75f019601c402a80a1013e350c60a88ee956b06a455a4d478f0e241c6a2c6a70f35350e66c837f0ea2350634c85769a7f1e145e34d3b8bba195c6484c2598a623ec29c8d3b123630944758c6914b9) (ReplayFast.packedGroup 6 0x290c3d74dd788e61a6a6eac4bb095a1cc2257c72b095e1cca6e9c3b91b95374623985f50dfe1a6a6e7c473097937363c28a9e9b971e143df4dc98a8e2b2a6e3c5ad138d37160de86209b871b0c34d848b0c3d37060b383789b7f1af435f80629b7b08ec1bb4801900201aa6ddc261048d36e624b8624995710f46554db78b160e7c3cf4db584f209dc17a4db38b561f026d8c5ad1b5f135427b4dad8afa271a6d0c2a30eca033c6d04dab8cf21e026d4c7850f391f9e3f3800696cf2d9c1bb482b908e20aa6d3c24106ed20a641b884b105136960c9819106ed368e3a685ef0be6091c1bb4da186360be26cfc7890afa1e6a6cec37b058a091a6cdc24306ed366615c83769b2f06741664d958b6e1f5a6c9c4d90ea12df62988b7c9b0b36143164d91941e1da26c7c67b0ef9363633c877c9b1719ec3c04d8988e2105a6c3c4d5138d36163a184fc9b07272c6908659136536061bf8377027e29525a7c6cf169d20b6424882c9aff07941854d7b85560f241af4a3b94761efc6bcc3bd12e535b66b6875f0eca27826b6c9790eba261a6b1c7570eb225e26aec9ff0eba2762689c1eb06250f962b6826d027e2a4403143e387ca01e41f14c2d8bf230b2664c0cf0a6613f265fc44d095612e43964ca987aa2a6a623c287048d2ffe3a98c5497d7017c03083ae97d305b41f34bdd8a462fd25e0c75519292efe17582e70292030a5d1c5e50e912b864cb838913552a9e5538aad805a188a24ac495099128362ee8bc08e231f745f48bff141a2e8c3888039007601cc03a8851114e2ae438e8aad1a261ec452986bb0da6290c0a586cb10a2004446381c505da0a846234aad97fe1c444658039007628344538ab911561f7438e88a303ae22dc32e87630fa61b6c37688cf151317943174a278556202e1dd82f48e3b19ec61b47119afa2fa43ee8ae11afa1f745f487110df609fc6bd867b0e2209fc37d87dd17d235f46bd871d0e5e1aec352865107ba2a241dc8bff1016355c6b187dd17d235f45ff83b915121c4437d827f07ba35ec405871d0e5e1aec6ab86a50ca2289c3b18cbe944f1f745f48d7d17fe28345d183b915121c4437d827f07ba35ec405871d0e5e1aec6ab8651144e255c433898112f6290c1d687b112ee2ab41508bdc944f1f745f48d7d17fe28345d183b915121c4437d827f07ba35ec405871d0e5e1aec3288bbf10d6256449f8a43144e0eb41508bdd0f612efe3ee8be91afa2ffc5d183b915121c4437d827f07ba35ec405871d0e5e0aac51386bb1ad9289e3ee8a27062a0c7c192877f0a962492513c1d71951115622a84530ba1202e33a89a712fa27bc4c9894b05560c7c5f5471197d235f454483b9141a2ffc3ee807f0b820f7c0b487d10e222efc26d844f0a3a152c4058d79144e19d44d3897d13de264c4978d5d1295289e5ff87dd141a35e40fa874f0e9635f45f4807f0b822d743be831506a6332436586d3110625f44f789b9125e252c1248a2703ae00fc32e819b033a082a6bcc74b0cf61df41a6886312ca289c3658d6b83661882405cd7d17d201fc0b485c10fba2ffc5df84db089e147429084cb17462834405867b0efa0d344ae896312be35a62128bda901735f45f4807f0b822ffc0b48bbf09b6113c28e854b0a420f7c54483b9101626344d089cb12ee24a44a28d5d866e34661558beb8ec629ba405cbe90fba2ffc5068ba31afa01fc2e087d116ba202c6ab84cb09d210944dd89bd13162fac4ba4cc994a61ccc1d5829e97bb355c35287ab0da2165c0a58cc905d9202e3ee857910061ec4405870d0efa0d4c1d68a430af621fa5dfc7dd0b821f4436d816916ba0f7c5f48d7d15122e8c5ff8d190a32147c290854b086e2d7c22784110ea235a452982db05ae299c3be86510cf62efc3d685791aae35746b58bdd127935ae6b58d7f1af22f744bb4d7f97ba25d26bcc425007e11726b5cbdd124135764e589e51aba26ea6b4c6db0d4a1b2c386877d069a2efc6ab8b97197e2f746b1c9cb178226ea65fc977178225d25eec7630c592efe4be89ef137227c44a587630bca19743164ba39afa2fa43ee84f30b6e13643ea87d116ba2e8c37d807f02ca05a42b885770a3e164465f4a0d97fe35f43ee8be909e60b2c50685b709b21f543e88ba315121bec03f83df02d23462506c2cb17fe1f745ee8bbf1ac600440098851118e19d4365877d0f5a294c0a68bad141a0e9c2cb8a670926070c10d87329ac735f45f487dd15c22ffc5ee8bbf1afa1f745f48a891af22834290854b0f62294c2bc86cb13c6272449784cf17992ffe6be8be90fba1bcc68d8b250cde1f4c2e085090c9a2ca601d8b2897bb35f45f487dd0d761bb452987d31ad20d94544869f00262eba5dfcd7d0fba2fa45df8d511ac62f7401c803b07ae2ffa6a8c6fb07b21f4a5eecd6b188e358a5dfcd7d0fba2fa46bc8a0d177e14843d88a530cf615e424d877d09920d1c5ee8d509afb16fc5414d519ae6311c6ab82cb00fe17043ea81691a32132c6be8c431aa135f66b9898d138e272c4bb87971ae31d8c3a44d51937626dc4ba84cf0ec63542623cd571196230c46788bb188e22aa5eec29b0df61cc25dfcd790a961f745068a530d961aec3528be9177e1bcc68d866f0fa614243be86470c9a17e401d828905fe07ba5dfcd57172e2f746be87d5150635ac5df8b9707be)) (q (ReplayFast.packedGroup 6 0x270a740c3490ef9178e73c8e4d0bc625bc73fc7c11cfb0ef44ad4e798f221e5c4f645e38bc627244a2882d9caa26822f1ce4d0bc639e44fb4827804a209c41687e30bd210a273dc807100939e63e08e77877a269a2f1ce4d1ce2178c4aa8e758f8220661de89408c1b153c3bf45e38bc6148c73945e39c9a1d9c07d8e728bc318342bc86a50f5903ee267857b09ee13ec2e880fb093e133c40c80078bc617842ee803509d230d421280b1000d20662678d4e82fb05f43f68818800f10a4003882e9ce739544d14e71929239be72a89a49cdb160c21384e894bb1f5452e4e6b92c6167c4b04e69938e167c4e24a5d94ba3992733c89d11ba04e44964e659412278471c8d4d13a529765078a5d1cc725444f9899912d639544d64139899e15ec2e885d310d21ff440c817d027213aa730c3811a85397e3308c9294bb297472ece5d06720cbc49d4e5d92820ccc4ad4e5b9cb60c9c19989569cb724ec18e893c9cb30ccc3b64e579ca6384a72ac38311b5394e3c8878f132139463c88e129c9b3934727c5a10b4a2752726c9e10b3e27b2709cd791c25392e11a869e9c9315f44f44e478b7e17040094e4584863602721c9810d4e25f2720c543128538fe3b487530eb2261a71ec167026938ee2be89ec9c7327dc33089549c6f0a1c145819a9c6b07a43274e33930626647078a089c6327cc5fe8a009c5f090c6df869c9c5b36fc34d4e2b80fa12cc714c6a311a60912713c78b0f0e265a712cd630ed1388e25b84b3082d388601e80390a3503d60b580f49c3f1e243c389e6981717943ad8c0a9c3b384c6bc8e0f0eb625fa70dc3bd079225ca6bcc7c11c1e35e270ace151c33281435389f69c2f059c0994e15940a38444fb4c119822241a219cd570865384e4c48acd12e138462ef8604955b00ac5564e0f8ebe3382706c0790b95382e015802905d538262fe85c785761d422e1c5c700f6170a703c07700e6172a702c7150e361a6a701c78b0f0a2672700c16b01e137fe39f84fa9bdb37b42a18547124d37b649a8545137d37a66f68de89bfb05ac07b4dfb8bee191a6fcc2e905de0aec0e240478116011a6fbcdf7127a0c8448e4df7866e0c7c4904df58012002c1644df3925a033c4bd4df181d60c326f7c7890f1626426f6c52d0a8e24aa6f5c57d102137a64ee852f1269370e02f81329b0b00ac01482ee975700f401d864e9753260c42b819106152df631288cb8316232a55bc1a9156d2c664be8349125d2abe17582e904d2071246dc2a51aed235e23a841691a71a6c13086a2919f1d8c46348cb84ba070a463c2ab07760c7c53748c388ee1a6a45fc52f14d922ee0d38aae916f1d545be48b38bee2eaa0fdc52303f522be2fb8ba89157149462848a7976e2fb2451c75b1631006e43d801a913f21dc457489b90de22aa449c867114d21fe44988a290af223c44f4851912e226a425c88b109521264398848908f218c423484390b6210a41dc887107520c64418830904b217c412482190d62082408c87f102101fe42b807e9013215c4044037804e00da023c027008d01160138044803f020c00f40438106010a00fc02f003d010e017804280ff214403f4013802601fa008c01100fd003e007807e803722fc00d48af9176006a455c8b30035229e455801a9147235c00d489f91a6006a44dc8db0035212e467801a909322dc00d4847914e006a421c89f003520ee465801a9063231c00d48259146006a410c8af00352046461801a9013226c00d407580ea006a039c073003500f601e801a807700ec00d4037806e006a03bc077003500e601c801a809f20940274007904a001a3fac8250fe901ae41d806a8ffb210c3fe47ed90861fb23f5c8470fd5201e42388108fe7211c3f947ff909620c215ac84910420ad2035c80900d51ff6403806a809f1ffc02747fb8ff6013a3f6c7fd009d001e3f680068fd71fac0034aa58bfa2a92678c76319e1344e3b08d8498bb1d8c62e4a0d8caa2832667c5f7199d2eae0098baa9753004c5d44ac18ec22b02068c03101a129fe0198a7e997f00f465f4cd989c2336254ec7871539337e2f78dc299931d946644ca98eba337a5ddc2c117752e860478ba096c31e445b04b198bca2c62647c7530ed5301601e8ca897630b046894b0585722c125c3c657191d2a8e3ed8c04954317e45d844c58a5a2e1a06bc03101ad110e2fa8aa0852f021c14b417d810a05f20d6c0230359036601880d881ab00c406a4429806a110a012c025085101062fc8aa2803f007c02040bb81121312021c01f0085008601080ba9bcf1e1451c449581221252658c54b19612d7e01e8b5e988b1f6c6224bad805a2eb25f7c67317dd113601e844c88a300f4228444f807a113a218c02d0861011e01b80468993024426440c580520312061c0290185031e01480c6853f023c14f4183811a060a0c2c08d0309011601b8044953700f454d40ef807203ba078c03901e103d601c80f481e700e407941f5807607d20f7c03b03dd03de01c80f6885b00b421640c9805203220e5c02b03950606046818083e700ec0f941f7807607da0f8c03b03e110be016842e886b00b421a41c9805607220e2c02b0389071e01581c6838700ac0e14d45891635121d9c02d0765379615f8d7e9bc705ec19683f69bc305342cd8ddf80c20eda6eec3b90f7d376e225864e9bb3) (ReplayFast.packedGroup 6 0x267c2d284cd0ca221b43a484f7087610f476681a9084a17840034e619dee0d6c7828e751dfe39846a1838107063bbc3d84e619cc21eba77fc1a906b63bfc2ce85a51e0a3bec7804f0580a2014c5db8f03875e1ec277dc6cb1df6275c26c83e50b26290a780c35b0f5e1eb45f58593075e16942ce87af04ca1eb42c98bb7070206a436d82a506b60b3c05b8f010cea1caa780c05913ae3bcc4974eff854a0d6c70987c1077a269c77f877d0692249436587af07022f1277fc675134d3bee36588829def1ef42d28ef71df53bf62ef89da9df71efc1de82a51476268c6408ef49def1ef42d2859d1cea06a477b4ef98a96216a77bc7bf077a0a9451d886f11e6269c4d184d907ca296c36b87af07022f1477a438b871606946a14ef5924a152c7424eef8b2621bc52145eb89a217ac3a44e7591c6217c73a859d0b4a251c26c83e514b6164c2c8835b1dde1b6c3dd894107063bcc6f1891c9de713642a585190a2e038c06f81330aee12c420684791c422904778c5fd04721a72777ccf312813bb626684fa9dd70a941c68e7f81720b3a416c82d0f22274a416c82d1cfd3ba6009800f00753b5e2f686b91dad3b9e2f786c50c493b9601f84609dc717b476bc6690c413a3e33289c09cff273c74c89449cf306a46a1482d81f627444e988fb10ee251476b859d0b4a271426c83e50b22296c41689c90dae1ebc1c0826513420ef46f187bf12521b6c2a5872f1d1e145a1f2c7b10f5a0f942b84e6594821eba610c4b31a8903ee73c80fb12de258c2d08e7e81f703ec610895513a627b47328eb3141139964e9857b099e255473289f714ba3ab65e689389ccf101428f4a5d8a961dec3bf866b069229744ff4c2181f639e46108ead1ccd3b3e2c385830fd13ab6610833319a23ab2759c33319a13ab66108e9986661dac33289b29cdf0b0c3a84e679cf2399c4f585a11d59399e73c8e670b4216ac2d489c710fa230448089e91cde278c74c8a3110023acc4968ecf179a02dc19885870b061fdc1c581a505a93b3e2d084d109a63b3a759c54b1d653b3e460887d0fce067c7674e9987961efc36d86e31d32279a770c19f034a2fea76fc0cb01fd39be2d08e6e9dbb06a4767c2a506623202733ce790f820ef44d28e790f820ef44d68e790f820ef41e583cd1dae3b6c76785210a96399a76dc57b1db3133c5e64ed78f823b561de89a09da7134426987e29da3198c5584ecf9d0a383c4b94ecd934e19ac4d44ecb8a6e267a610c94918422502764c91d179b14ec5e64ec78a86257235ac6b5009e2102762ce5b0ed5242648488c90ff13b0e33289b89d8305ec0814ebf86661daa75ec0e50a313aee19989c30cca1daa5f0c19d17c13ae6311861f04d6070a75bcbb309913ad6072830c9d6719d43bd4eb183ae302a52ec987119e26c207dce791c9a03ec52e8a0b1d5b1f045d1c3bd135d29765d18a0f14ba28244aa8e5912dd29767268e791cfe39e47268ba3141e3ab452e8e790f821ef41de86db134215ec3658eaf8e5212fc2e84ead8ca21ef475686db19c63a643b48a009d5b19443348eab8ed227ea74cc5ef0d821a6c3d68bc98f5e2a447524ba39c9a39e474c89e113a627b44b78523099a0a945e48ea9140a2e8c4f089d3099a15ec29189ff0efa0c544d8838309d23ab46a14e999c9a39e474c87c1077a268a74cc6751d3e393473c8e991d553ab620c819d17353aae3e083bd13493a667548e4d1cf23a646718c1b13553aa62f786c10f5a1ebc30f84971d4b05342cb4e999c9a39e474c8ea49d4f00640c48aa69d4b1f04751c3bd13513a8626684f69d3f148c29589b2979319ac4ff8bc913853a7633a86209d3712e42264e9989aa13dc21b8b751d2f17b433586469d2b39743b64e938bda187a747c4ab099103ee2e1835b01f53a361e683cb0ff13a263a6830c9d0b1dfc1a489249ce30d243bf4e698cde1df2732ce551361397e04480850bad209e35d87ac8bc719bc32344558bbe1d2207dc5e30772399407d8991131e167c4c68523099e15ec27b898b08aa13a207dc0fb1cd2209c481c9d70b3e278a413ce6b1d1e3a242cf8e7081f703ec3cb8795138e25244b189eb13aa279c2918827148a0a3437e870313ca100c1ef89a5119e25ea201c9030026003c008881081f7100c50780fb13e6252c72c896481f7283c07d894512be39644e740fb81f627744a38e5912c103ee07d893b1cbe25aa07dc0fb14bb2524413ce5913d103ee15284cd0e9203ec74287d081f7396407d44038806209c4e4852313ad209e7478945105a257a201ca5d139225944eb89e3099a0a9427b87490af6174446288810806127c27584e90162114c241882694bb29744e389c512be274426a82a5148a1d242ee85df13961bf44e64a5d94ba3a264ea84cf1d11297652e89491cde258a52eca5d0af61334274842512b93a162ee85df129a1bf44a74e659c9a3a3473c8e850f823992746ce4d133a394c3e04e859c9a39e474287c113a53a1673c8e4d1d0a1f044f04e859cf23a143e089ec9d0b3a143e089f69d0b148c52e87c112dd29763b380fa8bc729743ea85e31adf264c4c689910af635ba2f1c5e31d163a347428e9193a61d744e24e859d0a3a3e291853713693a364f6875d13a93a2e4fb875d13ad3a1639c8e851d1315ec2748e87884a26d2742c7390eba15ec2748e83884a)))) (q (q (ReplayFast.packedGroup 6 0x3d943c88db710ea22e41c54f69877a37644d04f6786622f12798cf31138d3d9647c85850a763d727b1c4d709ed3c2633587809d3304e43c882a51d3225041de8f090b3a16842d28949128e13645ef891d0a963c9449e8f61862e2ba2784cf5f12813a6609c8791054a001c3ef89af077a0cac5ef89371ebe16842d289eb13be136474c854b1e113d7e1de8b7a995f03942a58cae9eb30b0c160889a9eab385c2ba4e998b3a169479289de84e709cc2b6413982723a646ec89ce9e7f1ae430f4e9982723a641998f1f9bb2251274ccf3f19a23a6277ac6251d67232c3504e9589c239ba72cc6690bda1b2c3104b819402177c4f94acb81960bda42ec2c1103317f43a843cd82ce02a2139c1670ae9093e0f6864e840b03945c08ebc82731e44102824f0f820f341e583bd04e62384450894912a2251429c8acb027109ce1398f591db63c444f442738f221f041de89a10f221f041de83cb079a3acc4f488d1122239ec09c424f8b4225244e38eb313d108163c88205049e1f041de82731281173636087b284e71e4477a424f8af20a942ce85a50b9a25144a384d90ae2046c450885d11c216a42d5879110321efc1b0835f049e09cc7678a308b9b17342d2859d0af239643c882a513ba13642b8811b09ce26b4719c38306bd139e1de89ac840b1e441ad820509ce383c719893d1d6625da273c4e712a2251429c8f5489cf139c7ac8f1113060f2478f44e79d3216942d485ab1d66260c1e48319182a139c1c189ac840b081474a8f590f221f041de8f1113593a5674a89511e2225127adc6c10c493a5674a8f599b92273a74ac53b1eba3a547888f1f97be26b274ac0b7066216a41528f11111a234473a8bcd1e3e0b42102c20512a23a544a242058f22081477ac7c1077a26847ac87910f820ef47ad42059d32167477a82049ebb022404285d89deb148429c8a0f126a3bae26c8ebc840b39641028ef51dd5081672c8935140e16942ce8791054a3d6c1c1832b1caa350c16789f3033a1b2c1024f5b9cb226b27acc5391cf539d61e683cb1461001e73a80071e9f3d3c4af48bb8d6622ea7abc3bd1ea53d5672d876c9d8f3b1c3b64f538712336a7a8c8e7001e004c00888469e9f16147a6ccc112b536b62c28dac9e97150c4db4ed58afa331273ace751daa274a7a0c5dd0cae182276ace75000e3b547a089449e93004c0078f47802220927a0c35b1c063d027a2c01110ad3d0e06581029e833ca419589a09e5322e447c88751b6e1f041c5c5a90b5633142c4838b0fd23ca45184e999d32273a79fce410ed93b5673a8ed49e7b17bc3124f3b8dba27ea79cc4c10bad3cde2608a309e6b15e46624f3389121322798c97712523c944e24f2f81ca0452796c54311e9067e6a1838b033e2922795c1530ba53ca63df82a5071e09cc1ae4f2781720b4a792c4d90a963af278fc19f1e2d39f626980b109d539d66ec80068b6316c45a44dd98b0a331207dc5a91ce9001e07d800712de257c4b6879112763a544b58e7d1bb23c7c4ad4dd98f2237643e04ef38bbe25a26ecc8e710c616742d2896109b20f942c9895b1de6247c0bd88e710c60fdc1c08dd89de7239c43184d907ca296c2c9859106b63bec77989571e471b6c60a4f21816a041278fc337063e247c4ab8efb1616258278ec7b10f5e1b5c52d4e958a723a52785c17b123d20b6212845c800f20b40038a0b1e1624dc4d78f1b877a2f7a78ccecf179a3c5e26884d30fcd3c562f786209e2717b474b8449154d3c4629d8aca9e1f06441224f0b92a63c2c19589ae9e171e444a98cd1140e26bc1de8e5513ea3c2c786cb0b13bd3c2e2a58efb0ef6261433588cf13f93c264c28ae985ee1f040658ae89e071e445854d4f819613ea003c82d01f6001c3c88795140a25544d8832b13620e0c152835b1a9d1fce3f981d1003e082a6a7c897123631d44fb8ac30d8217bc5f587ad14b6097c1348a4d14bb10b43124007800e255452e832b136129767818a5d127226c45efc3831bc529764aa8eb3141226c41c18a5d13c213345ef8d43033a353c78485db130e0d6c7858aa7002e006426f8d169e1719ac46789fe94bb2974784ce5513ed3c1e26689e09e0b26c41dd89869e070a947818939016e26c41c182ce9e0725547598a0913620eec4c38bdf86921df45ef81a90cea27da780cbc512713bee2a58e7088b70b041618850800f001c22d8efb1cba254277fc5a51dd93bee22d80071def0ccc77ac32b13593bbe26c8ee103d6147c2da8ee89dc307ac2258ee89d9b3bb44ee4e858106021c1074e7b8a6e26fa730c4250cc613a46dac7431561116e0038e85000e398476685a50b3a116c72a835b1df60144029863f1e05116e1c18d43000e398476685ab0b5216941de87bf1b6a06742ce87ad0af2116a6dac3831bc63344273c2a5059e02c4468891105ee36d473d80d688b70ef41c18de308b61484507853909b224d475e898288b70ef41c18de309ce116c3b6898289cf1db449a445b87060a9477582cf040b06a43b688d1122227cc4ee84d901ca147c21b89bf040a1d2427485db08321892102c0231dc2139c261845b040a1162766c7c1077a3a1666889ac9ceb21a42e84e6199a22542003c2a51cea398418a831906560cc40034cb18cea220a2f0c537188510ee47588df196223fa003c9731dea3a143be89a30a42) (q (ReplayFast.packedGroup 6 0xe5c44d4a719f5e220c6fa8a7105423efa7d7c67514e137d66fa831505ae003400580091f5e216c7978867062e226a797c029004e3cba7d7c00d001600247d1c32d113537d653882d7001a002c004854b10860cc458ec67b10bd29c616b88770e9a00340058009155a220c53883150f0214842a588731086109405b8b1c94e321cc3a68aad11060b5c43b82a1001a002c0048a71016e216c2a5878106a221bc4128c63872e31d2538c74d155a220c43b84250b0a14dc27845298cea3efc44143638a5229b216bc87b00ae00a4013800d001600241b185791f7a21fc16b8a710efe1ea443b8d85108e2f3c42d815d823204540ae818094e30b5c43d8009001600347de887f06c615e429088771f821f7c3be8c6311062b2443942d790f60b5c44b8009001600347de887f06c621dc29184cd1f8215e4006800b001229c44218df5179a211a6fac2b714da219a631c877099a18047da887294e321dc29184cd0af21d34006800b00b60024015834910ce21bc589878d109629c444186c114b929c6006800b001213a4212884885af21ec004800b001a3ef443f8fc106c6015c02d87d91f5e0b5c43b85970b7616f403f83d90fa61c2441d88ab10e50b5e004800b001a3ef443f87d905ae1f4c37983631f5e015c02d8a710b7a165a538c87b001a0024005883b0ec20d8c7de887f1f5e1f6416b87d3097621ac150807f0e0a222c43b87950bca30c216bc87b06c60024005800d1f7a21fc7d787d9054201641dc816d1f8e01fc2e283dd10ce37d416b8c631f46210c18a8a709f8f015c02d85bb0b2d3f16226864e9f5f015c02d8faf0b2d3f0e37c807e9f83003400580090b3a16942cf889710223ebe3ee8fae9f7b0d8c02b805b0f32166a51bc43d146d3ebe3a7800d00b62a645ae87d50df61be423c807f02ca15da1b1c00d0016002443b836310fe16147d782b7057e211c662886a9f7716143cf4fb78b0a33027d7c8770012002c006836310fe21ec3a6802d0056219c4378fb71f5e216c7dd8847062e0e5c7de88830cea188a7dec2a1001a002c0048fbf0efa0d447de4fbf801a002c004867b1f7b31d44124fbb80b2015c15c834f076a36127dcc427083e29227d7c7650a46033c0bd8fae9f6f0024005800d06c621fc43788770b0a003400580091982208415c8847178e1e143ee88969f67148c728c4cd14d90d8e7db8363112e21ec006800b001239447d988469ca316943ae82b91ca221aa7d9c363112e21ec43b85231f6e219c26685a510de29b442d80570052009c006800b00120c5c7dc88111f763ef408781110eee1ec41c08fb29f7b1d3c6fe80f702c615c27ddc74f0302056c0b085709f731e3c5894fb790f60d8c44b82bf10d61e4460d886e9f6b00340058009110619ac7d8cc6710750d8e02c80570fb21ec41b182b7057e0eba1b1c7d90f620e0443d88770a46133402b800d00160024433886f1f620b5c15c8363108e1f5418b8dfd02c23ecc53688429f670a843a68029004e003400580090222043c3bc8351155a209431dcc7511050b5e02b800d001600246fa82d71f4e18ec4214fb18fb21ec43a7800d001600242ce859f148a1f544088363051a15c40b283e09f5f0c84150800d0016002407f82f7016e0eec43182b9104118ee435886705420034005800910de0eec190863b14e2006c2ce800d001600242db881110ee21cc2bd8c9e8c77219c437886b07761f643be82a10e9e00340058009148a1f5414683e100f605a47d6801b0a3e18ec2274fad864229c63b28a709f57057c3ea4fa78fb21dfc014802700123e9c2a58dfd1f53043c0b0c1610301318e1a78fa3075a15e42c88bb70f56018c015800d1c1621dc3a68a5d0efe220c290854b10e6318c43d4fa7948a1f5414683e102d2057c0874fa58b4a39427d1cd850f622edc52d4fa18d660e643d246c38d8a1b0c0314f9f80be017436c4f9d8ec213f27cac7611f293e6e21e8cc89f3310fc2208a329f2f0eac1d6806295671ebc3d683ab075a2aca5abc7af0f5a18840a68b569f2b10f47c9c65d0c61310662087ae9f2305041be4f8f86f2097c1bf4f8d99660df41428dba9f1706fc3104f89872e0cac0d486070e8a0b327c3c343068237a27c2c3d706ed291e0d18a46972717d45c9439d873a1acc3ce4f8386860c2a7c0c38f059d3dfe2df87070fad3df60b180ee9ef717dc2fc884a883b07941a3822481670e5c19682d5059a02cc0568745054e181c30486b10d6610745244f798c32186c24e4e298e9a38a27bbc011002600e273cc3331cf13dd637586489ee706a42128f409da306a47684f7181963bb27b7c5ad13ad040605b81009edb19946474f6b865a2f127b4c40d096211327b3c02f006632dc4624af38daa2bca0ffc5e503fd3d3e01a803109f93c9e152838d1e4d15fe2bf84e8871702dc276400787163d3c0034f578cde1e02763c3371ead0e462c583910f3d001e1c5800712da1f7c7634f659ebe256a2f4c1d7162d07462f481d10c5d3ca672e876a9d8f0e2c4b58e5d07163b1c4b54f1f877a336a1c5c139071637644e9438b8272001c50587df0715116621e84589b7317bc6dc85ef0c4a188438a8ebb945210b274cc4cf09d10e2e09c89551d76282209cce991e3e3a6409c8f691bb20e2c5bd85a50b3a1e4476a8f3106323ca21c5c791071e0a943e08f670662) (ReplayFast.packedGroup 6 0x29c43ac8763111e221c1a882fd0bda20944418ff71caa21aa7fbc2d700b2015c1ec87d31feb0de47f7c7d9076d29c6004800d001632c42db8a710b7e01fc02b8e3d10ce21bc16b8fef180220841ec8fe506fe17fc14382830c9a19443378c9310ad3006151831718013fce120837e9fdf0024006800b196216dc408886705463fba7f8c029004e140c28881109fdf003400580090bb617b42f7883b11161d8c7f1c7930e9132c64338cb11fc6015c0c08fef07722a327f7cdc910b6219c151886f062e00a4013800d0016002417b80cb02223fb6290854b16713f8e3ac8763111e221c17e8a449963015c0c08dc910b6219c43782cb00b20034005800910fe0edc7f18fed0a42152c6584fed9b92216c01480270222032c437886705460c5c43b8585178e1cd417b4feb8b0a2f1a17ec70705f93f8e437886705ae0164006800b00120ee41dd882106ee3f8c3eb4fe9851a0fa27f3c28700fd3f9612083d906fd0f06123837c81a71d9415183170782034c17b4e7f872a39fa100c291039a009c01586510402088c42f4be5862e0eec5f24fe3850e01fc38182469fc3219c3b284f3054621bc18b82d7001a002c00480cb01ee058c17b816907763f7e1bc88209fbb19cc3c04fd98f122f1a6e4c00d001600247ec885710ce1d646e44fd990ce0a8c4378317001a002c0048fd910fe227c5e2c39717893f66004800d00163f6400d88731fba21dc05b886f1bc60e043ef87b10f5e15e43658c7d11053f76437886705ae015c006800b00120ee41dd83c31042225c3ec87d30faa16dc2df85c11c7a01fc7edc28706fd3f66006800b0012227c43380cf0a5e21bc0bd8317016e03fa7ebc67b06a53f5629b88489fa716947d94ab5816e2ad27e8c6e110013f26016802b0ca2196c7e443cf8ebe0f3c06682f69f9f19dc3134fcd8cda2e6a7e5c31d19a13cae2d38f2a9f932e6c4434a71801a002c00484cf099a29c27e3ce0b10c5325636d87c486d30da41224a71803616dc40842fd8e1201fa16bc00d0016002416b885710de3254433832305fa29c27e1c2410d393efe006800b001237ae2c2889e992b21bc004800b001a0bf416b8857056e211c556c32f14e3334444f42fd85fa0034005800905ae215c39a87530eb21d543ab88971126221c00d87db056e1bcc43f886f108e29c43eb85b71bd62f1a538c009001a002c16b88570eae006c3aa88870eb2224c3a988970e9e1f341ee83df060a147c225807e85fb0034005800905ae215c5388c95155a1d4c3ac889711260bf43e940fd82e2032c01480270a4203f4088885a955b29c418a800d0016002416b88570e9a1dac3288aad1106197c4244c9594e20c54006800b00120b5c42b8c95112e1d4c7e08fbe99e71e446794c9594e20c54006800b00120b5c42b874d005a00ac379883b0eaa3f0c3128c9511053f0e006800900161bcc41d82d710ae1d543a6870d155a220c329876f001a002c00482d710ae3f0629c88769f7f0034005800905ae2ce63b6885694e3002c0068009113e0034005800905ae215c538884710de0cbc59c838310420afc43387590eda14f44244d8582da059c1bd4b39801600240068a71108e21bc16b8857065e0a8459c8bc510852ce60058009001a29c4423886f1672225c6c282d710ae0cbc02b8029004e3efc7e0801b1f86043c7d5c1611f5606027e1c50b01c62b5c3e84fc1801a002c00482d71606215a7dfc0570052009c0ae4d85801a002c00482d70a72215a59cc00d0016002416b8857065e1d4c788885b1672224c6c285210a4e3cbc00d4d85801a002c00482d710ae1d4c68cc32f0ed92ce6006800b00120b5c42b875307862ce401480271f7d29c6006800b00120b5c42b8029004e0adc6c28867070229c4437832310ee3464290854110b63efe08c817107ed3466006800b00120b5c658ccc310ad2e76227851e95af1bec7e14a71856e219c15c886b001a002c00483b90792225c3e987d50de61bec37c86ed107601fc44585c10b7a179443d881109aa355216bc2d714e2218c15c82b710d6219c56b8d8519622e741dc83c9112e1f4c3ea86fb0df2170403f4cb180b2015c3ef83b4973b2b5c5388863056e219c15c886b05ae003400580090efa1dfc38e866f0a96209441d884310370c9468c41ad9da6206c0d64ad7996221cc43b874d0ef22ab44418425001a002c0048a7110c60d34412834f108600fc5ce8521056e219c15c886b10de0eec18a8d19110e2b5c3a68fbd8c8e3ed632586f703dd32c65388863056e219c15c886b10de0eec006800b00120d344128315196219bc68c883a99630b5c3bd8a7110c60adc43382b910d621bc1dd800d0016002418a82a10e9e1f7c3ee887f112e380c574c75f15d1310602b8029004e046408a80e3030129c6006800b001229c443f87df0012002c0068a7110fe0b5c43b874d18822ab43bd877d110614842a5831510e6210c21280b71962217c1a3886f10ce1c4444b83c31bc60e047da87b099630a846274c41988232c277cc1d70ec618ba620c86f18820b5c18a832d1df21dfa620c87305ae21dc21286510012002c0068a7110fe3104339883b0bba3ebc42180b70a7e181435287ad1f6b15e42784faf8a9637d61a8877e988321cc43b86510012002c0068a7110fe20940d48425054231bc3528c4094e30034005800914e2))) (q (q (ReplayFast.packedGroup 6 0x15e02d82d700ae04240c0815f061900ae006800b001200ac44f488789aa3352433ce3d00b500ae18a800d00160024663884700563e8c421402b910e225c433888f00563cf271ec54b1e5d00ae0058009001a0c54663884700b6015c014802710de0cac42f8e3d00553cf618a805b05ae0c3406580e519b621ea443c00b0012003418a8867111e331c423886f06560cb442f885b110e20ec7ad8f3d10913d6e02d80570052009c1ef802b06120604087402b804e00ac33d82249e7b016c16b830d0196039443d84cd087a3e7277fc58517e938f6184810f02be0602705c7dd0ef937262ce87d499b71d7477f4cc785ae382a64ac5851a7d221e02d802700561076339841c90cf0c54016888300b6009c0158c0d110e219c42f81e50ce20892620c56d17cb12ec34d41558e0616ec3eb415382a605543e04b398612147a31dc7d70e2a1f5202cc527160500b6016802b0c76223c02c86cb14cd2b5e3ad800691170a240f8407f8a7e040202cc059112e0024005800d10fe18ec4478b39108e00b40158a6710de1a946f3405980b618ec4478059005a00ac3ee86750efa2e6c1a3888b07ba0f7c14f807f15ae375454c4b3980b60b5c014802b06860baa31dc873001a002c004863b104a3f244338d1e94e307341894a498f161e72445c05b05ae002c3e987d515ae1bec0b581f10625219e16b831506663f1a31dc00d0016002444d800b0012003443388470c7620ec3aa832f1f821db2433c05b05ae00a4015833f05d518ee016802b1f9903f62f78f5a80b70034005800900b6215c433875901fa148431d876c8943176425080ba8837106c524405b9116225c437886707860034004800b00b6218c16b802900560bac1a7884305da0e0431d8cda911703f416b80290056016c43182eb0eee21bc4338059001a002c004888b07720eec41087d31aa21f5456b86ed048e059c1bf488b801a0024005805b10c60b5c014802b05d60d3c42182ed070218ec66d886e81fb219c07e87590ec61d7c4478887112e1f7459240fd8012002c006805b10c6219c07e82ab1042222c43f874105ae00a401582ed1f7e2f5a445c2d7005200ac346c3a505d903f602d886310de219c16b802d005200340058009005603f41dc83bb0786208444b82ed07020e9443f8fbf0f3e1e9434687870d4a220c79e884a8d1b0e0416b800d001600243cf87a517fa1e24352884b10221bb43eb85bd0b7601fc7f282410ad21a7a07ec0fd0c77016c43182d7062a382a17bc581198d08063ef8b2481fb016c431886f05ae00a4006800b001200ac07e888f05d60bb41a7838119b6210a07ec86705ee0bd402d886310de0b5c014802b05da0e041fb83f501fa08043b8415b899e1604275405b82b6219c437805b112e0f0c7d3415b80ae056c0148dc910b6009c43382a314e221ec3b2886f062e016c44b83c305ee032c71e810e82b71484538887b10de219c3b28317001a002c0048b3902b629c443d805b112e1694437886707861d946e4885b05460c5c006800b00120d443bc8877104a133417a81d7110e325432485db0bea1d243c6888a82b729c443d805b112e21bc43383c30eca0a8c18b8b6880b70b2c004800d00162f944108c4102b629c443d8dc910b6219c151886f062e0b5c01480271f56044408785210eee1de41a88873104a1a3402d887f072e18ec3e987d506f20ddc25d81671fcd18ee3b282a3005a00ac31d405b8eca015c02d82fd0f620ee41ec83db0b2e0bd403f85bb03ae1f4438388868d1b0b2c004800d00162f944108c4102b600a46e4885b004e3eac087811106a2209443987790eee1484433886f14e221ec3b282a3062e016402b802d00560e041db82fd0c770ee431d82f485fb21dc266800d001600243e987d50b3a1a3417e8fb08d1b0b5c02c80570016016c03c85bd02ce165c1bf87ad0d1a091a7d5cc41001229c443d82cb00b2015c07b8dfd02d23f847f787d482b70b5c02c80570302057c0ad8ff51f553e9e4338a7110f61d946e4885b054621bc18b80570052009c17b80cb1c7a04420d2c393034a0b32129c393059a094c1fa4c4190ce29c443d8765001a002c00488570a5a31044374e3d82e206040af815b1fbd2f96006800b0012227c006800b00122f946ec887e97cb29c45f2887b0a4638f4447886f0706219c15183170fb214a43bd4e3d90de219c538887b0eca310618b876c97cb372442d8a7110f621bc262888f0706219c1dd835b0eca0a8c18b8057005a0034005800900562c5c6ec887f1f4e1de41a888250c77075c4438b9b0c7529c66e4885b10de219c18b800d001600246208dc910b629c4071807910de219c02b8029004e00340058009022205c40b0815f02b638f444b87d717ca208416b805900160dfc37682469fbf21bc433831705ae0034005800907ee2f941c08fde9c7b372442d8a7101c60024006800b00ae009c014811102c2146426c881110ce21bc658c78f0b422b32565c6710c9129c6437886714e2225c6e48317196221bc4338a71112e0f0c3af80570302372442d82a3062e00a40138acb022132c63af885b001a002c0048fec94e3372442d8009001a002c433886f062e29c4620c5210a962c3c42b4a7185ae372442d8057030232c47f887510b7e01fc004800d001616dc71e8867059621bc014802718820444065851510ee) (ReplayFast.packedGroup 6 0x17b42f786750d121a944878cfb122e1e1c61c88fa9567208c2a746898122023c03780710e5a1ccc3ee870a8d0b23ec47b868518e6176c34481a115611a263448c730ee6109434285db0122023c5598c850e5d2ace3448c730ee62acc4858bb70db61bb4386869312361eb43ad89170f0a1f943de46899566242c3428c730a421a2447f8bd9099a10f461286ed1a62169448d4c258122023c80446899566242c6398091011e152c46f8c250d1240263968c3b8d4a2832344cc730a422edc048808f0dda1a24349891b0e661f943ef891711e6161462b4c259566242c4878c3b14192ace3428c730bb617d4337890f034230ec3034685984a19443008c73011e022c2fa85f90d0a190461588e315661ddc11346858122023c029805519161a12803c75b19e5400e3d6891698e731cc47d4ffd8e161cb2639cffd176e1d2c0389003120e1f7c3ee891711e6246c47b87850b0a401c804890b1156283447f86a7121e17f42fd8809089e146c0758c72a013245c48385f50cde243c61d8c28a00f1d2c037806d00e201542ce85a511fe145c28c85a10fca104420184790ae217f404f8808a00b0f0c3e247e58e961f92801c5ef0bda3ff4048808f00de01c43ef87dd0cea245c48d870b0e5a1a94800c58518513ffe09885749ffb1dec33a89070ef619443bf85db0122023c592867b1216238c47b88fb084a2834352872f0db618240d488e7068631744754cbd8122023c35286a719793fee205842e98333fec485871111fe33ec60c8906963b102c58e4ffb8de6322a559c0530e3a07245594ff780a617e42f682cb039217d403782470c52321c483874d0702023c045806d1fee245c3d887b30fbe1f6c38d891311e6246c3a9832f0706216447788e306ee088c0f283e89fef0e5c4794bd38a5a13cc5e98ff69ff3028c07b4ff7811a022c0368ff09feb023c04581e5068a089a7f8c119022e026407b4fef8cf60d1c3be4d99874a36627f6c971133a3ac44cb4fe7861e222c1864fe18eb634d27efc01701853f5612186a09f830bac17381491f813f3615c82e71f930e841d180629f8f0aec2f982eb05ce1884311814909323f061368062908b1fbc4224a518bfa1a2c1358a5116dd3efe16282c711253ec61ec87050fad3eae3398ad89f4f17cc3124fa389c216e409685709f3b138426f88929f2f126c0a680629eef0e9c3d74f638f621eb41d48a429eb71fc41d687b09e7b19c4797c1e30c91108e35884229e3b23ac008800f0026224a78cc5f10be6224a714c2bd0bea0aec5cc82b7057238a420686470c9e3bbe33881ee9dd3148c7324ee18146380276fc8df0022004c007884298db0a8c3b28c6c85eb0a8c18b82f49ccb05e42c385d29c8b1d3c185830f02d203c2062c09d01892ace047808b04461de410f440188023d8a004c009156538f60048f969c5f00247bb4af380122bca361c0090d8538b60048e6496af00245ab43e580120f92710c0091e39381e0048ee09b7f00247744d8180123bba687c0091c5d331e0048e4480eb002403a4c4f8012381a5dfc0091c5901ce00480728073002401c4077801201da01dc00900752eae0048e20807b002401e4b9980122eaa5a7c009169d2dbe0048d80955300246df4a5b80122efa521c009148529660048a5a94ab002455440638012018a520c00914a91fc60048a4085ab002452c4043816e05ec00e82d5020a3c643f8804296ab05340a0837a963b12642174a4789aa343a44bc48b08ed0da612f8368910704fc099487384ba091242dc1410269215618e8b6e854f17d437e864e80b70ba4176834d038900b62d285d08057109c20f8a46804f002401d803905420a8c15288931a72208200ec1a3054e0b42006c0cf01fd002e05b884e80130074006800b00123f54439401d805a220c02d800d001600240158027003a216c1a4834510a9218e2fa87011f85007602d8027005600b4441800d0016002400e886306860cfc42a488f8dfa1f4a00ec009001a002c00e889e90f719c459b485f853e32fa00ec00d0016002400e889a90ab215c41287e38cc21dc200ec0b7005a220c01582d5005602dc42f87e3003a13b2427c663109d1f8e016888303521d1c168401d805602dc016888310be06a4213841f05a2215400e87470fc613ac2c387f690bf217c006800b0012016c0138347111d0b561c981ab05a921de2dc851890e700340058009113d21be2bc8bc6834f0a540d3820690d71d543b6486781da0c4a427c1a9189e1d1455847e3909e007415482a70fc5009e0058009001a009c424452981962d5216bc17b01fd009e006800b0012009c42b802d110600ac08440298ca21dc2013c00b00120034016888310ee00ac01388970052216c433887b10e6109416b887f05fb16145ee42d7801600240068cc7108e21bc3ec877d05ae21ac15283830a510b5e3ec805b07ae0bf2014c027112e002c004800d198e211c02d887710de00ac16b80b702f600a476f830c80af161471e402980b60ee41eb8bdf10d5009e0058009001a331c423887710de3cbc3be8027108621240bd80b717322c72013cf2f0efe21dc014802710ce015c43d810f0196336a797c00d0012002c79787df10fd3cbe0058009001a331c4238877192a21ba71ecbc50e8e2f3266ac3d70fa52c063c78b00911f215c015802d110621cc084c65f0ee1)) (q (ReplayFast.packedGroup 6 0x7225e8cc1f12262fbc61588e290b31944047808b10b2244c330865311c6242c19f8bb490b323dc32a866312162fbc471480981020bc43da806f00da20243a9875b0eba244c485843b168a21641f38bd118b92d16037806d00e20afc15b88ef1e363d4242cc08105e210ec47b854517de238c01f833702f63d0c01f806f00da01c457c83131ea2073465b48538bba18ba404c859077a23bc04083b9057e06843a8806f00da01c440488ff10a613645a24809857e0684037806d00e2169465487bd122e1e3c3c68403121e2024121837f0ad61aec3504bd191fe10ec0bd8bd080af0cb402b4b4599ee100a42ccb4510b20202645cc951ea131760d08a5697f30adc7c14bd180de01b403884d9080623ec2d0853b113315ec2e94853834201bc03680710f22214a42cc1a100de01b403887bf19e6214e3c788ef08061fae26c8a568d0b244c21cc76b0ed2148429686848447148c66d40cd86722162040c8eb0ebe088c471831f019a1b94485808108711b963af85dd0cae2a4a040c0cd010223ac3af83c319161bac69a890e819b033448580810db6322c37247738d4a181a372c8eb0ebe088c471831f0873216448940cd91d61d7c040822311c60c7c68a87df19310206475822311c60c7c1e187b50122023c48b878517a22fe4396872f0ca21f843b9866f0eea242c47b85dd03ae317437286e70ebe0f0c44c808d011602044298aed05f618c415682af019610e408b87eb11be03344024c5d8cde31744854bd1922e23ac11188e3063e1d7c300805300aa1b645e88c999932244a5e8c8eb0d4a379c47383c30f0a2fe4036806f0f6a0fa4048808f17a21cc4337890b11ee283447d4bd180da01bc03886a51962100c3c28bd105761e741c083891b3623ba5fcc75f1a152f46404870f17a22edc0d08051002e11d42b686a30aea0dd470b4bd183422fe2111c8eb0c020684048808f011601bc036805300e201545e886db201e244c33d87310e5a1f7c36c822311ce0d34113901103ee38a4658840320271d44404c4e109be2022111c75f0786088a808c08f011608a40c48226a01f23ac3af832319314036206844e9b9b13743a84c99983e1daa5e8d00d122623ac191875f078601bc0368601034201c454f8dcd0f8a34d4679878f122e16742d2890f11de100c5e886bb11fe13642b6857108ea04c440482430d3a1bac64c500d91d61d7c1e18bb71a6a1efc4878785122e402e3ef8826844723ec047808b062e0a8c17a81cd0446089c0ce83511902237a5a2cb4511fd402633981f7043d3ff61cb82a3059d3fde2d68c669a2710f46894d4b86762c0a0abc7c102ae13ea2c7c39b0b1b163c3cf44218b1a10842744d478f0a1f0269ec3490f0134de1c087a29913024404786f319113486335877c999b032c57c4c8783220dfa642c4df0ea129ce2708a7298e7138426f80c3101231a60dc82ec989b1e2c1c4879c98230e641fa4a9788ea15b2511c66d14451f9620487508d132cdc47146858646313419d8d3711fd068647d8689120e1a144898c1f0a721dc40d08c7312162a5c342891318d223ac4798c4d0676037446f41a180aa01c4639890b0bea17dc23c81a1122e1a245e88c110b3a1f946a54c6b8cbe1da2608c68918e6242c2fa8c110a42241c3428913011a022c037806d00e2321446f8c6b190e043c666873b0eb223ac1a2834111c63d447fb8c74999b148464288df0d1231cc48585f5182231ac342876d1225321e639890b152e23ec34289130196037406f88ff1ac63bb2635cc7312162a5c3428c6b1225321634280f90aa52f4e175809914b52c3e0b985d295473034489486b8822113a10cc31304320c32344c685122617b448587550d12194443546898d0a244c2f6890b0eaa1a24435cd470ed11a262f685ef0342245c34289130122023c037807115461b2c7fe41a18342348431485ed190d1546098837c8343351c47d81a101561a243a5806f00da01c402a85510bde17c423c856d02b6100a2a8c585034202ac3428913120e307c27587390ed1068634289130aa2237c67588fb0d0a244c0d0805911fd1a1e21288f683431a14489868903421d2c47d85390a321db4587875511d6242c0758a968aa302340d088fb0d0a244c29c808b0232044418a8551152e21ac485455183421a1448980df01ba2f4c47f41a18d121d2c037806d00e2015429081a10bde17c423c856d0806154447d88df0be217cc4048685122617b448587550d0e1db4635c08d01160c5408780dd18d51a1e055815a8aa31a1c34280f90aa11a1e0388689034217c434289130bda242c3aa85f31012148434388df0eda17c42f988090bda1a14489874b00e20ca447580eb1739068629086851226241c0d085f51a791a1e3a580df173906863cc8687120e176c48781a1187d1a1e483868512261944329890b0bea1a1c3f08ba08d131a1448988f70d12196432f8ccc8d1323dc3448c851235351e47b86850a86244a642c68512261d4c68e46898f321a246428d21921631ce63988f6990b014c02a85f50bda1b62639c68512262e2e32c85431a411a1e2fa85ed0d0d1a2634488f7171631cc48585f50bda351c4874c738d0a244c2a186511a412e2e47b86890ca21a144898c73171623fa639c06f00da01c42db857d080530962988c668d130244047872d0f921cca342c685120e) (ReplayFast.packedGroup 6 0x151c62b4c178a7a31aa484c7651bfd2216442890894771e4451d4aed8ebe2bb2607c7651a5d2f8e3ac8fca978b0cb45e241a5865606921c8c78b07212f6625d8e2a9177195c45d4ba58dba3f825d0c6f71e792d162938c3496031d745804b438bf238d2594c7911c1d2c763c88d7a957717f47ea4ab7857e3e1248dc2831e1d245e258900c8c2b185458e4369832e0da2439c18b10e5244e04f8f7c920f17d47bd48f780a200440078013107523ce1958ab691df0e5c39d8d7691d70144008800f0026226a453c051001e004c0088b988f4b0d241a289470eae254231fc051165114a60088dbe88772744505822313bd068629c877081230f2458b400d82f60032028c05111ed023e00a81b914b501b60818529041501561cb805280a310ec0284053862e329a028c06d122e18fc489805117421f7448d8785011e024402989070cea1cb436d88f3114e068402a8cf30f7e23bc1e1806f14ae23aa3b9c1ef0c9510ee31f891300a22e843ee891b034223cc45380550eba1d7c475843b00de2d143a8463f80da0144048808f0ece1dcc328863f0fc21cca3b9c8f30a861e9231fc0510122023c3288659174a1cb2036c05100a6241c67d89130a8601b448d880315762d0c31f406d80a6241c67d89130ea601b43b948e3878601c60eb82f480df1024216406d80a6241c67d89130ea623cc2a18051034201bc03680710ca219944718f8b1a323d425dbc2c50ea12e8602989070122023c67c4b8f8d5a1fe2485c5050ef523fe226864a914f229c02989070342014430f48a780a6241c45386751225237e15f83d70615229e32888a711fe014c483867711be239e295877091bf238c19c88f2914f014c48381a10cea19dc334891311c60144453831506660cf419388e711be23ac15b80e511f618940c48fe6914f014c48386750ca2229a47dc2b701ca0d0418748a79a3e244a028c053120e1a94365805090130adc52d8bd3002a3f9a028c051122d1e963b88053120e0cbc19c88e711c61da40df8c0e81171e1458940519216022c40488fb0b0a01440298907034201bc03680710f36367c3d2873508060e044538cd112260d3c6398750914f014c48381a1114d242e045880911f616140298907034201bc0368071062a367c3d284030702229e17381b9202521662718750901323ec2c2808b057223bc3c5879a811701c4037806d01163d42343c5a9169110e61a582ea860f0f0c17a42dd864e1daa046c19303dd02060c9875080a710e4040891b0fba014c48b807100de01b41838f5105ba022e47d858519ae23ca029c081123610e434388df188a014c57f8c1911f5014e21c808112361c4447f88591216311402981a10ea21a1c46f808d011601b4453880911c6195c5ec8e711ff20442453c053034231243a8480988721a1c46f83f386a2363a183c05308720b7434388df069e208c47d865111ee0c1c175819d18e10c1e21c868711be0fcc57f42dd88722edc35282dd114e400a16ec43901021f7448d405388722edc040891b00a60c1c16e88090d4a1ecc48b87dd114d202602982b911de020448d84390d0e237c4048aff0fb2245c62688f290130c1c1f9c0ab0d0e237c21c88fb0a420fca183c68711be10e4029834f057a0c1c046808b00da043c08c854b01ed014e5c78439176e020448d87d90f621eb4352807100de01b47a883070c02014c02883af058a072440488e3170e21644854b8f8872020448d87dd122e229c479807100de01b47a8830711d60a843008053062e0e5c62688ef058a07244048c7511c5202621c868711be023c045806f06a24024114430788721a1c46f8601011e022c0298349056e0b0416188f303922e3c183821f1012238a5c7c68711be02340458051018e043a342c18b038910e64798913171e1a1421c4ad184861a72342c68511e62e3c4898755121632743388ad08d0b23cc5c789130d0e237c34287590eaa23ac4858ff5193a2b42342c8f30d0a2e3e60f891295a32e3c4714aa389b22b42461c1dd0615229e0408cbd12351a1e47d853b1546230c48585dd0d0e244c675865317c51a1e040891b188a229c60c86a50d0e34b2551c8fb1186242c2ee80811236245c55187dd197a2e84343c6510d0e18125d0c08112361804048808f0e621bb45d04aa391f614ec4618aa312152fbe21e87610c61243e00a890e9187230c47b490f8312296a17cc2a305f1230e46180811236216448988f306763412461c0811236197c48988598fba3222404c06f00da01c415b82bf1ea239544774773992623ea344c2a31901020604088f28bc7195c42940818122023c04088090db61a2442c85e317de242c2ee87728bc7238c47d88f70d1220242f1890b0dba243c04082f1193210ec47f8b450db606840388055141a1a9460b84d909b6230a60bc1a10ea1178e04082f10d12326421d8859101230ac36d81a111ee00fc212845d086e178a3b9c67b182e1cb40ce877299330204404868918561b6c64c890b034219bc323843711f632de3ae85a51d4132662d288fb115623da615cc2b0a5623da615c2f10876151447b468992261d4c3448c2b1215317612a825907f930ae32984388d13244c3a988090db60204344843897a316a479c46898342194433086889013020440488598ca218040298859183e244c5e8890b0cae238c1a38c172022))))) (q (q (q (ReplayFast.packedGroup 6 0xadc75a83df07ba23dc2df89a901ca23ec10a8ebd0a3e148422289bb007607745c8894c842b2f6c1a082b70eaa1d5c00a80dd017a0c3c18683df1f5227647f384dd015242ac10a82ea9f530d0415b80dd061e0c345ed83df0c7e0f7405e876703ca3ea4856c0470a9a0452855c10f027606027d4c4dd1c0e16fc28f4bdb9f520d0415b87550ea61d5c4f089ff1d6a23ec07281ed03d62f6c01d84dd017a02a4711c16507cd2f6e3a9875513fe07b43ab89e101ca1ce42fb844909b6146c28f89d30a4205b431f8d811c462f6c4f64fa986820adc3aa87530eae1ce485589e113fe3ad447d80e503da07ac1ea863f1b02381c4f689d31f5221442fb84db0a36147c2908e2317b710645ed4fa991f60d0415b8eb507aa07b470381e501ca137405e851f0152011c0928fa8a1570d0415b83d711be0c3475a80e101ba27640f68d7f03d614a401c84470e0e17dc85487d31bf616ec25990ab07420e8c09a837f1c0a091a855c341156e2cd409a805d0182091c177869b0c320712854c3d70fad429e15e82bb10a14296266875d0e913f463718fd0a14335443e986f91af51eae3d590a0a1470e945a990a185d20304521509f83ca0c3a84ec7850b0a1e7c02c83ed16151c96392871b04dd426e2b8856d025211b4031509989be138441d4dbd874e36f284bc3470f0142563aa875912fd424e19f82b71f810ca6194892506462482194c33b065225ca848c933067626aa847c7950f262642715c57b1c55423632487d1211a1f744ee508d93460ce43388946a1170f7480e50898f621eb4843c6d11c793c7e1c08f1e847f08fc00850858e121f4a841ca110ee142063d9907f87520e9c031507d8f621eb41d48af2a0f71f6c7b1507987ae237c3eb8313068a380274dc6491d36192a83bc74b0e0e1f5c25b864ea0eb251c19c89a2839f0c7c15681cf15d941ce18a876aa06b0dcc81a50718dde1bc4007506fa0de17ec2fe8824a0df1a6c35082870dde3d1a567c5551bde2b3a836d06d1296196c4f7506d8ca619844a64f9793ea19844a9405180a23e5a7e0c0511f813f360288fcc9ec701447b14fc780a23f1a004c051001138f60288e3c9c5f01447174af380a22bca361c0510d8538b60288e2c96af01445ab43e580a20f92710c0511c41381e0288e069b0301446c04d0f80a2343a663c051198d2efe0288bbe80230144008400f80a2003a009c0510025391e0288e46969f01445a74c0580a230125b7c05116dd2aa60288aa8916701444594a4380a2290a52cc05114b129560288a54808b01440224a9b80a22a6a031c05100c529060288a408fe301443f842d580a20b5242dc37d06ee059442d4a7f89a2134c53f4b4d8eaa2d32835c0510a52003c0098011007a1932834c6bb0d3d30fe2ef8c3e843f014410f506786fe419609f8134a0c70d1475a50618be217cc42b505f80a238f43d7826b05d93d1602880131e8902b605682ce9ac301442dd85bd1ac141763538a0ca0b71f4c6538312a0b301440df8f8b0c4612647e050578be617b40f94fc980a23f2282ac26920a705341da4f4980a21f4c3e88b3102da0f747a4505180a21fc434e4f4780a2004c7a34cdb80a20c3c3258cdb0c91413e25a904d89b215dc551856d209705046df5049813203ba6e0c16d1b8132462ee8c90a08f1d343258dfb051607ba822c52b18cd410e81f84e109be21fc3c28850a0831cfc2d28a6ca07f40fc505878913d940fe3c2878f13d52ffe4e489f3134e27dc5ff892ea07b1a8434d8287048940ee0288011001e004c41050378d3640dc34f421f808a087a81cc0510dda2efc34f87d3206f17f481ac285048940ce02885910b2638f47164f5b80a23d6c3d6503182960ba2817cca912d93e4e0eb8f92879b1d343a5816b079940b6258840d08ed40ae00c8471048d40a63398648a04f03ac1895025836638da811c2c7058a211a810c44d203f005c078501d8e121f5a563c6530a722b1a6dfc1631b7d406e3348648a03304a41be501783d601da80ac6dd12d1404e3ac8a2ea0230f7c1ee8f50a01f0a64397500d9c2225a2074c0e900e540260b480a8a0071a9425f87289ff312a47994ff5941a25727f0c00712b13f563c28acc9f97109433186049f4b07b43244f99896e18fa7c2c5851a4d3e06134837694a3014423a846d025204c40318a5100e93df636e86e49ef714946334f438f0a1ef279ec47508993ce63318ee4967f10f459f4f138caa2cfa787c9590556255a71ac48d08f138ae291859f0ba1383e18b832b127937fe0b483e09be315dc2b681410265379e02e859a9b7f027c0994db992b6255c48f89591b370c846c7c3bb1ea535ee028800f1c5d33c61d985770ada050424b859a883f107c6784d77979a24da697c1e106150b5e05b832d05ad34660a483b698db13346364d15868e0dfc0c881f099f30f7467c4cfb8b7e1c0c3e84cf98e0a1f4a607c317181d33ae02880110026003c43f4cdb82d22a6a65ecbc51239329e145852980a214a264ec0510b82391c008800f1e3a00ec01c8312805707e40154139859604e264cc75b183d32263358f12886719fc2194c738636303a0ffc75b03fd31c61618df08b33014409e80628b2b165402f859880571ed40034023804600aa635c0351f3131261528f80988b1d747d24c2b8d7236e209cc7b50271307e3c68ce29833) (q (ReplayFast.packedGroup 6 0x1d544ff89c3042a25bc4d8832f03ca255486fc6651a3d3c8610a875312de26c4197852113863c843a9875513fe1d5c4f090df0892116c284850d042a25bc4d881e5213e0c4c1a283b91272438c5ef899ca1c7112c60283d307aa18da86fc75313861d4c86f89f70a4208544b789b121c30cbc08450dda1a6437286fc7530a4208544b789b1065e1d544ff8a2312aa2dac4e150d5994e192a511c5ed14452dce5b9851aa19b17e432786f50dee0042682c4490c9d309e07590ae963719b4567c1b3154d087e13f872e842b1d543a98757042a2b3c49c89e113fe087c58d85151656309c4aa4b1b959e1d4c3aa89ff1636391c4aa82151a0930263328c089a0b24e4613c33d21992c6e3a98215159e24e43ab89e1043e05b4682854706121d544ff81ed1b0227b40f282ff21aa437415b87391636191c2f68aaf0156309c4e94b1b8ea624e42a38b1b12a934163a98acf043e435486e875513fe1d5c4f0821512720adc327864d0bee194442880eb061e0c5468250dd82da12ec14690db801e004c42850d5843e1d4c3aa8acf13fe1d5c4f081eb0bf243545958e470a2a434c32750d58ea61d5456789ff0bf207ac10f875713c20adc4aa8dcd138643542258515062605b40088285033606740dc89f70e6e2ac44e950d58bf207ac32790d3176205ac5ed50d3897605b414680109b9b19944e1421f8ea61d5456789ff0eae278410a8dcd21aa112c4e190db043e25543328acf0ea6434a10fc1eb067e2cac0d881691af609fc10f50db8ea6085456789390eae27843aa89ff21aa26c419d89c30a92112442880eb16563c865b5895482ef05dc79050d59b9a1d4c3aa8acf13fe1d5c4f08215127243444d8833b21aa21442fb84db0a3e145c184852121b300a432550d796e6147286ac7530eaa2b3c4ff8c2d0ca2434e10a893913620cec682cd05138530262a48c08a1a303ac26e851e9b9b1d4c3aa8acf13fe1d5c4f0821512720adc6e690d101d642bc3a880eb1c8e255419e84db13a621442a08029185943465d8851f219f137426d88509b9b0adc22490cf06262ec43218dcd10a1433e15b80eb0a2642bc3a850cda192270a5edc6f50dee35ea58dc6511811099e398872904ce0a7a567c2b70eaa2c6c1ef8bdb01da17041898acf13521f5c747c5c101da0f7c03c8bb10c8a3ea428f84dd00e52b3e58d83df17b6170454682b701da0c3419f87551d1e25344a986f314f6365449f8acf12913a3e10a87671bda3a3c58d83df17b6170454682b701da0c3419f831300f21d5485486f303e227f46d2819107020dfc09790b89d1f2c6c1ef8bdb0b821d5474790cb13293a3e3aa8b1b00f20f7c5ed82b701da0c4c186833f219e3a3c86650cf89b2365437981f1032a3392866c3df0b822794865c6f30fad43263328d049d1f2f6c58d8acf07be170454682b701da0c3418a8e8f0ee1430e3798a76a17f11d481e4e47856e0cfc6bf4d7d8892112c007803c964f07ac2fc80110e0e376a58dcb2707ba0f5c1dc82150eaa1d5c58d893113b226a44ca88f7067635f485f4b1b964e0f741eb82150eae2c6c49589a31c8e1bcc3e8859d138a405c2dd89d50af6306280bc013001e004400d4e4786761d5c4c783b90f9a346c7a989de96372c9c1ee8b1b1c8e1f2c3e6863708963ea428f874b09ba405c3274637a0d6229c31b874b0a3d391e5718b2707ba08542ce85bf0b6e391c00788eb00223b7c2018c19218315ec44f4b27856e2c6c18982150eaa1d5c860859d219224c44ec89a90b7e16dc2948ca713ca0a0c0bd85470eaa1f4c3ed89fd21862c9c1bb50c98b3a07b429487070b7e16ec49589d50fa61f6c4d189df0afa3062860c2b71636430418950c783da381c28f50c58ca219945bc89b4a1872b3c4ca50c18fae422e37c8ca6963708543aa8bdb01d6422c4988547163626a40bd90c10b3a16dc4f285d30af6272a593c3a5164e27f2860d0bd21512c6e84587551352422c5ed80eb16361d5485e8d9513ca26543e987db13fa2b3e1c48ace96371d5484582151262032c15b83b9060226a40bd833b0a8e2c6c17480ab01fd2c6e4d4833b163542fe7a989fca17b1bec37c8e2ea1771c0c3eb50ab856e0cfc697508b97b603ac85890ab215e193c2258515211635ea85cc735216736b43cf50af8bf217dc01c50ab97b603ac18481ed1efe38ba846ca5b018601740e24de99982263a5edc7570eaa27646f48bdb134537a64da8651056e197c33289d7128e17b419f905897b71d5c10a892b06761d9c6f48770972312ac2264215856e1d5c1a08bdb042a2e4485580e101ca42c48598e2f215e01dc0f585f90c92193c32884b7136a423485a89c4a16f06e417550b58a7a1dc2857d0ab01c2085415b834117b62e448598e2f088e42ba859c1ed07ba0c2a857cb910bee2f6c85580e12162193c0f290aea1631c1c3848d7aa15f2e4485580e51bf619443ab894713460ce484150ab972208545ed8341056e0c3c186909f03da07ac1ef803b0c7e111c7d490ab0ece42b2855cbdb17220d0415b830f03da08540f5803b061a0f7c31f84471f5242ac3b3854ca1572f6c5c882b70682427c18683df008e03040c081169f53391c26d851e972308541a082b70eaa1d5c4ec88fb13962e4426d803b03120bac05587550eae276426c89e50e7214e46134b918eaa1d5c4ec8bdb0682) (ReplayFast.packedGroup 6 0x44a287c0290eb20ce449e832f12ae0ca43a989871ac642540f181df0a1e1d2c3a685f70c86224c05e80df0152147c0b386458b7e14a2287c0290eb20ce449e909503be078c338832f12ae0ca46b18753130e1bcc3238d7d1e42170453d80e309ba02f415e8d1b12e202a44c28389025a42e210ac759005242546b18753130e1bcc2f686690c92191c2248215062a0cbc19c8957127a41640ef82bd1125085610a80290eb2347c4ba43018d4a28e210ac0291ac642543a98759130e1bcc2f686690c8e11244ba8665127a0c0410a8956860319a42f681bf154d08563ac80290ea6261c84a86f31ac617b43348b7917423c7453d89710b82346c4c283890c8e112439d82cd033a2a9a014c7570e6a085418080290a1e19144b089470de62b8c4d18f491f121f4c3ed89df11de275c33486490c8e07b425b90170b7a2754841c57d178d23be3ab82150c8a2584180850f0de6268c014894715c63d247c487d30fb623bc4ef4f898de60f5c1ee83df131e405c25b86470cd239544eb4f498eae085432289610052251c28785ed13ae06a433085f513b62b8c18086f306661cdc30386a50d4e277c3ed8a530fa60e041dc83dd07be0fd480b8291095a1cba571c3010a1e1d5c3228029128e08544b08d1b13be268c57185f50bda276c4eb86610d4e3e22571c757005219144a3850f06021bcc3eb83dd07be405c8628ae29c5f03741ac4ae3842a2b8c4b04dcd82ce0afc1bf8dc104be091a571c333210519162878029060208543ac86450b8216fc57187cd0f92144c64e874d114d144e2e085bf164e07b4289874d05823c84327451383da0c4c289851516852c9e161800f03da409a571c6450b7e170457180eb0586003c1ee905a95c719142df85c10de61f4c7a483d707ba40442a0903b164e229c47585ed1caa20c2322c6451b9a2b8a322c01521a219141ee83df1af9191686882c30fae19148134dcd9c5e1f5c80e8dcd17623c8428f8fa90e9e00ec1894e2f87ba0f7c3e58b271afa38bc03b85f721620c243274e2f9c5e18da872c2c100e543664b390d78e6a2f1a780cbc713512f861bf8283062529de19981a08eab1bec53b450f8eaa08544b38029129a0ccc86f89ba80531d54014850f1395219e37c90a88f4b0784189454187ba0f7c009450f860200a428785410eae27122a0c1e50a820d7c3d285f9164e0f743848bb10c9e145480e47a583ca15041af851307ba35f45f087a50c9e19343a585f7215e194428d889b0a420cbc3b847a587ba35f45f087070026227a2a0c1e50e9a0b0c1608f210c9e1c2416082c30e9a07943278dcd1f52227a287c21512be00a618082150eaa1d5c3b3802912c2259c0f285410f4a17e428785128f4b0c0410a80290eaa259c0f28aca8a830854014875712c21d544b382c30582211c2248f0080531d5c0148315065e0cd42a089a303ca2494072830f1e0211247ac454180520cbc3aa89a8805300a43d287550eae2764072893101961d544d4854105ad1e963ab8755005227641808867002e1e9486c844f21ae16fc54189fca1b343442e08be0a1af1d5401483010eae27644338585002e113c2df84b9215233144ca48678eaa00a43ab89d906021d9c43383df0b82435c41d84db0a3243648318552a1b31d5c3aa89d9060217041ef82bf132a376454689fca1af0b040ee835e90cf00a43ab875513b20c043b3873910ce20ec26d90b107ba078418883451262154c28c85b7179a15ec4f250b1802611147d4486785820774189830f13520ee41eb8345132a2f7c49847a585860f740f090268a1f0f7c1ee8b271afa2f843a688668053079418090d700520f7c18980e7215e2b2a014c50f0eae26d486b81e503f20c040148313061642c43d280f1002e19c4326844d096e1f5a014c7570a7a079418083dd202e1c1c01485ed0212275a014c53d0052192286bc1e506021d3456550cd87be42d6070831095971bcc5654c1988ea1a6a287c50f1831312605b8989189226ba60ccc1905863c04790c44900793c063388a3c9b9b03b48584c1983ca0c043b3835f0a260f746be8be110ce19c43254be1a1a216fc00748678bee1d2c0f290af17560c3c1a285528a270d7c1899027216242bc68280388a1f079418082c10bf20d7c59383dd20c61c2432486510ee2150429e892686bf0f7c4334301842a1d543a987570e7627844ff896f06021d3c86789d303d60d7c1878313062a144c28790e3136226741c18be112aa0d147804be18ea61d5c4f0875513fe0c0486781eb0e9e0d7c18783151b9a28b64e990b51385144e3a9875513fe1d5c4f08301219e07ac3a7835f061e0c54189874b0c96193c32890dd21ad0d7e3a9875513fe1d5c4f080ed0602433c0f5851321990c063a9875513fe1d5c4f089b11e420d7c07280ed12720c040f68e070a52145c2da859d13da30642bd89d286031d4c4e1835f0ea61d544ff875713c203ac85780e5127203b410a896f13621d9c2a48301145a112c2248d7b08b60c2c5d08358945b1d4c3ab89e10eaa27fc10a896f13620d7c07590af065e4362180c0eb215e0cbc18283010052336a1afc7570ea6278479085190eaa27fc28d844908b64394189816d089608544b789b1065e28b41af8850945b17e400883d3050a26745f0819a86bf0ee439d8735001e0f4c4ce8383059e28b41af50e58ea6))) (q (q (ReplayFast.packedGroup 6 0x244a612c4cd18493fb64ca8fed127d469e01490f7141146966c89110a22b3644015c999141200ac4a84e6f8916101c2164aada3324484308863d155a0f8c1f3807d22ca351488a87b30aea04fc7378132a34709bc03151a1a2a6268288ad1210cea44528cfcbdf126d457e8af8a06a33b00a43b55115955a46641f3827f051a01f48bc9114a24f0adc5e9830e955b448433a9127224218443e791990b7618fc2db917f0c9e45e46a287cd0c7a19448928a0f23361d442ba80a5233a0b2480883dd0a8223ac5568d60a33b1844672821f07c1466e26f84e10ed2215a8ccc07b1a8a44da719c2a51c65465e4e8805913bd46564e989b113c225bc5049193865e01628c8ca0b0eb627f28c7d16f0ed1449e31e9127231e137c270916500e60f828c7c5710ada05946a2918b80fa0f82893d1210c2218f41ef918b09be13848c49126a31b13648c5c7510ae215b405291889f2b075c7ca51899a8a101c03b5187856e0baa80ad01512cd31ce6398936a30b261c18e896ea3071b743e3518180521db25d5c5b50026003c5d5517f880a11328beca030dba27f28bdc34b05d145e624884c89d571da475589cf137e31444ee51779756313a8b6c0391fcd448689083b30862137c205857506e21d4250fd1691919284e5098983062e26b2509ca13143d45ae4e98c93141145664d0832312ed454e646853d136944861d991370c7a45ac89083e7076644dc8ba8dc322da15ca890c3b3226e454c328912122b20ecc2ba857309be13642708c4ea2430ecc8ba84191b8644828bac5bb0ada45ce26f84e100ed448689085750ae6004c007863f19d61d2c3e7884b1062193c2194dc38026003c6e1842e9107220c3d95171a2e21e443c68996a2e326743ca8a04a2d300a48b48a08a2df00a44fd875b141145b63e687aca2d701e41d9863d22ca45642ba5131813644c28b4c75d13b9459e713899b0f2a280a8b2c4df09c201d28b1c73b0eb6272c4a689ef12ce2ef4498516193ee274c4e18a0b13fe3864506515f8052324c4e8515da222456e0148f28a2b310c421a80171b85455e248872ea2ab017c03083b4a2a71014218515193ee25bc4aa89ff1c322e1a8a7d13b130e1d8c4ff514d836a09ba8a5c7c1141144d6284844ca1ef00a43af89828c7b18f400c913521ee17cc30d914b002204bc0b685731a8a11b4216514b858a0a248a4c23d0335451e1ec83db002144f64f78ba513e1440e881913ca28b255406689b0a26b18f489a51439c061e444cd5141851a0a1434e513f8f822554504896f066625544ff8b4d141144f688d8a0aa2771d6c3af897ea27314e44e95111a222282289ac019086210b42f9861b00be122c89a913782da05942b95135802a004431f8133050a15d43a7819aa2670f7c1ee8010a26304f4099512f80ba0922656c5f319590206040864e8c7b006431e8465085944b608a81170286031a892c029224a2772895c4d90a2d44a64c784cd1319449e89385728adf006400a84d9224e15ba31ec07b0c7a01f41f3863d00f6006400a9121224f04cc02f842ca24b00a43b089faa24716144e451218b7615ca88fca05141610cc4fb511d8c1210cc4b481a9129d385670a8a0aa1ff43fc6ae89e0a2371e143c68a02a22328045d289fa9e773cec50050fd93e21b744f7463d803218f4581c675086118f616280190ca243dc2f9861b0cee19a421680610916124455d911b0c7a16d425d8a0f21fa2d4c3d98365033607345818d5d1d56441c6058a00a20f39743b84b03941e28244f08e5d160543f603e911694ef1da4504463da1ee446c00c842d09162aec02f86690c3617cc16280150ca243f42b9863d06e60d9c36d819b2222073453b8d5d220e444a53bca0914ee274a88dc5bb0df243f431e511980521da288bc29f222b1f84397511393f6272c6a689d8a22301f403d82e705da030c1a083e8a21f0d34173510d93ea27f44a98d3b12d9442e50585a513bd44262d289d8a20f302c31989bd087a276a6aec75b1ab9355e6ab89f10bca27ba882c9d30a462782880d10113c1440e3c287871409440617e89d2a1ff1d846ae50fd8be60b146c950fb8b4a277287cc5f9176d43de00c8430a1eb43d4291852f125143d64e2853b125543ce87987650ec62762879c9790ec225fa31ec61b0be60b1400c842d091612442b984bd06e6114431e819aa1e300a44c1876513b943be1d48062a1db124421650eb825205241be50e980c611b45df50e785721a7435e8aa920333f2480c50db82d2058c1bf50c582c6027c07b420b83520cac1054a978052194c4294a7792de2f8c4c381eb03ba27fc4aa865b14ed05ce26f8a9682b31d2c2f6851b0a3212dc435410382e6174c0ac81028c5f075436f862e99a300a466850b98022436a346c2b90d19425637786f11af53e26397872904f6096c33b829e9e932fd427484cf13a9358e33b90589a3f1bf43eb4b1b8ea20aec15e803c95c71d3417548ef8bda2c6a3acc1bb05dd1d5e06f851e822717b4336864880531d64014811312e51d4e14481ee8c8b25f432f89748a1f170432242158e72310a089c02902261d6410a897d12ea197c68f41138ea61d640148987212a1bcc6b18315065e0ce41948957127a19c428786490c9a1d2c3a685f91e4202f406f80a905d60ba40dd813f0226346c3eb83670769044e2e085090302) (ReplayFast.packedGroup 6 0x374430883050ca239bc7fd869b0d420644377823f032e487c13984d922de338290fd21f24ba0c4a620c473188149760b5857297cb11cc5f2525b8b4a263a8c7ca0f231d49664b79257865e26c292ac2b7067e0b9a670ca0f14ee450c71f8ce0a4a726844d78eff134537464018dd0a47f04fc91f525194da24ca6e8d21b1ba1493e4c792431989486e2de921aa49b0e5c4c4524186aa043a883c43d1f25374621883050ca2490426c84e1141e441c0aa917f1ba24494925870524424592925c7691e89441e26c84e10e9e132c30d84190ca219a433b842d00be44948b38a0f22aa441c3b48999140227ec4c185e5145549264e589c5208a26ca883d1df220e281c4fe89df116e2702883ca0f220e491e4e7858523b949069208430a48b25dc66189a0a48716144e252418c2239bc216857500be48fe6958750a47b26644a889fb135a233c4c15233a46625da91dc2ab130548e64538b43173148de04c8038a46b27744e789831f6624d2919c3bb134148c61ab8aae99c3266487d8ce1130548be34d82870d4148b64ca8b2912fd48ae34f807d048904b60968072a1cb0b0c8724dd19a3e17d46e8888f0b7a1f24153869d0506229a914c1bb05cd489e3288768843b0ba410e82eca44b0aec543522393120f0c4b852218bfa08fc34e5219824604b490c8062a43f058c0968313032201ca717c313061638bc01c41fd9362268c8a181fca43b001c7948998a4370c1431d52199de201ca90bc9df13fa319c4e04f0f9ae63c3a90ac9db23f22c2a909c30d061600e40f38d7aa4230f244bb520f82ce44c25bacb750e5d39de73b899297472e8c4cd5209933226b41de9110a3f3265c1de89aaa39306a44b651ad801e04ca86ec1a113992b868dd879f1a4e2b82182c3050cea437289fc2b923f10ea690487cb09790c168e4830509be470c8d190dd0c360ea489f8a59074e48042058a53235a0fa2900c28504fe09ba89fd0dd0cd20ea424b83052392101c20284df2386468c900916f220619dc30d83b90b3604a40a585772366167489f43c187a60afc1e0520189be0f649008013095a48362bb81410b35470e205840709be1a848a08a2906e615dc0b691c2a41727244eb8c8d13e548261ec85bb0025481e2a18974a40b08ec3505203897a004a900c3d907b6004c2dd86f9097910be33b842ea3ff0fa48d1c16d23453bf677e89d6a3fb18443a851fb974a44228fcc2c5038d47de6bd909508e61a7a639cc731309373e2dd87031b9d47d650089ad23e725ac3c38bc6a3e316dc89551b3857246ca8f7c1691af547b652c83a71c410c161d490dd0c220c148a091c9003218f45ec816d002547ae654898ea3d3156c3e7869a8c7b137c31e51e7864e2d328dac7511c120af4039463d802e11d431e4305a1ba19d4182514b800e267288ac9d31d5b3ab44b74305a3ce46d40b683050b960fae03e83e6860b479c1f5916f22e243748e48405236a0ea42ac859d0c220ee432883e3060a14843b4914a87d7479c86e91c9080a0ea48da86110ca219b48f49169222a05b42ac8d2507d6172a8f4c16d0b6a18fc009828d0c9d479e8e491b502da1f342dd801322f2087a8f2c9d1099a277a8dac3a92392005c26f91b4a3c726344e9813912bd47868ea859aa3bf0bb41738341018547764e789dd137e14948edc9cf17ea27728ecc0b709e1475e8b7876aa3ab052c0a682eca3a726748e8ccc512dd0fae03d83eaa39f0cfc8c351cd931e033c49151cb851a1f428e4cbad0751471e1a082e6a38b0d048c351c38976004a8e0c16902ca01cc16180a8a37f0e3c1c4895aa37b39746fb89aca377264c66089a6843f0a3410f43eb80fa0faa8dcc985135e27f44678952a36f04441a951b5880e18f28d8c2c1058601da8d7c52d13bd468e03d81651a8a15da86ec3a91b87125c21a43059b260c1428d4aad9c7a345a31ec63d0aed287e4e889df191a281a31ec14102ca04ca1d4ca1f1b8646bc308863d0b9a0e9c1d4836500c6122c350463da34605b46e18a1f235e18448a091b50c7a0ee473791b1097643740098ceb0f0a19d455651b5a35e18446e18a1f23461f3c8d8869d0aca0dbc56d51a39b86287c73791a2a3673f2417651af9b86287c31e83b3226e3ffc8d191af236212ec0098430a3631a6c34f874b06e615d28d7c28d145201d28d1c56d0ae61d2c1b986a0955b003c7a280291559370e50f8dc30c22450431e91a302da2f640098ffa975713645d551a3943e370c308863d02e63fea890c16500e613842b84ffb9cde44842164dc38c7a287c1d991371622370c8b9856d17b212ec7fd8061206d370e1d98dc3002615d4217874b2243018481e4b11851a392c81b4aad9622214250fd1210cea18f4890861b155a468c50f519990ae227c646801aa31b29cc8c4856c943f1944308918d2332287c1f451a380fa0a1413f91651a8a3ffc2ba807506ce04a421591a2984b003c2598ffe943f1844328918d143e16748d686110fd639bc7ff88570cd230928d6c2bf19093ffe2708ffe984b227c00d8849184a20ea50fca73231215b426f84d910ae227c50f801aa31b0f641eb918d0b6e358450790f10ed146361eb83d9233229cc8c6918921e245d40098f45202e323444f5185a34e28248c2876a980f28044df89fb13ba179460351ab940626144fe8eb112a546a628f85170a96)) (q (ReplayFast.packedGroup 6 0x15d41b587b28533257c0d4894482c30ecc26f84070aea04a42058719053216dc13985bb00262c0c2028017060a194437d816122be19c4507864f050607b487890c52416318c1bb838121ba1da45fe8a0698c71534878920b008e283c15082b9018e04448de8769140e25444b58c631359457e581865122be283c892920b0ed228044fd89bf20ba273a581c42b00c608cc30d8b02a53b3f241bb42998fc20a62943c983078626b261fc9a7159a25f25bbc1a9187d2dd60f0828e85330ecc203840b0e32137c2ba812904e610141828b750ce20a6415c8b771f920e842489287188147f650e919986460c9c4a04c4180260a7c8ab4b7788160ddc5bb827b18812dde00c9199048d0a665ba83b309be101c13985750252102c5bb8671060a0a641b5c36b0ea10a6600c81c70816101414c80630922295c8fe92878dee499e397827d0c9d47f600c8013233707bc93342998816466414c8c4104dd4666009915704b60ddc15f808d24cd2dd68b783b3080e137c2ba827308161c645bb91030b3a1064328867d1c2a4664009917905362dd28ccd16f2545455e25684bb0e5d41be4d58acd13013106119828722ae018a5bbc12909be194430d8669085645bc03192a3002608cc581c29904de0dac8fe471989be09cc620922f0025159e3ee8d5087672c0c1d9442f978a227a1bac3750d410ece182928716ee1c6483783b30ca2159c217848b254141be55d8569227d38de42a88929a671d342b48d328acf4a7433e86770c36184438c8b77253a159c94383b3060a19448cd8e37058a090c6d2819a9c6f310471b916f20de15a490d8378a0df3ffc139906f10ae3afc4234e378dda16f42db8e37244244948cc519b8c221c645bb929d0ace4a1c1d983050ca2466c8b792a70ad244fc56d921b858e0afc90d52a78aea4a961b686a0a337159c3088c41250e1bb42de8e370d3a488403a836915b544fe162919a9c6f16f416381311fca309238cc5670ada122c21792a707662ddc9438567213608ec2b8812f0ada11cc94e83050ca2334c8b78e3706ee2d9c89f87189c6f29cc5478269254a17f46638e3700214a9e9438b770ace426c11d86110d3a186c95387198e3209ba953cb77250e159c5478adaa54b3ca442b4b7796ee10c2950cfff10ae211c01492a10ed52dde2b392870c222edc5bb52a38b3a16d47554b77a50e159c8c68c211ffe215c01483050766211c5bb92a1807200ec18a831d0622224a94fc12f06fd4a763348430a4d30b1c3a85267896e12ec327524b858a17e42cc81e9002148b611b819aa4373b1442b45678ace10c2909c9f712aa34ec4b745678cea159c21851c9a392254a2b3c56709b215328f5c9a9078625fa2b3c66909b2283c892865124ce39bc3a78566a337090c1bf513d92fa269c1e1913ca313269c35389aa87672eb494382b9076610c43088d930cea15321d9c3b3086145262c289cca1bb28044d5894f0672437288bc02919253df69098313068247aa5c6c9cb128a27347be8976876719d430d8ee307652a5626c8ce48b33452400843b38c361844943830507663ffc5a982b90ca219dc21680610922159c8b78a95171a13642b685b50b321c2c71b80748b331f847c491170e5e166403a4b8da2de49a254acfff1576215c44d8b8d1049159e182922d224a283c90d8611250e3ffc18285670ea1166613e819a8acf19448cd863b0b76159c54a924a87670ae424583b31f92186c1bb8cb3236604c42cc823b046e46228f5d1eb01e1383603e8e0ca53735b4709529983da0c2a94bd2371fcd4a568d58a0aa52701ec898529193de25344d48e5512cd4a3e4638984a51b252c4d388cf12f94a2e15b8343230e1d440c78aaea51326a41dd897ea50f15bc21852858f1648fa2b7c6750add4a0e74f899b131a3bfc4c74e9f9d3e26d429b89c4a50349fc4e55243a486277a93fc58513f949f617682e7069e030a93dc8c7130549e65048b0b13b949de4cd8a0b13be26bc93ac7910b4a2c82935ce030f3e46fc4ce89591a7e2622926c76b0672300a2b7cbad0add48fe3cf91bf12b22f1c4c4522da3e2365425c844ea3bb46fc92689589ba31da48ee4ce1998226b2646c0e11af5300e4a38c8d128915be21886691ba2300c2b78ce09b2333cc4d64ce1a41228222b7cdd1086215bc3d9916f0c2219447378d9109b215d4139923e980710c42b787ad0c2239bc702456f8ade10c433b866919c23744328926b24e249bc9388e6f09b245bc8b38c03245a338c939c94f23ce2602938ca0913fe25548f38986a4df2804603c95113f63ac44c1456f9ba210c4603926b060a186c334867709b245bc328842d0ade16d4227921d00be0adc93783410aa6455428d80eb23bd49be15b8eb5101134ae64989d28adf10b402f8e6f09b215bc2b98dbf1a56147c189844f00fa07c2936c98b077a267a930c9c313c214c4930526b9ba210c4334916f0ca249a650792679d561da490f4eab941e3aaa751c7c11d4647e2932c5291af60c42751c6dd1d45498e04f8038980f33846e884310ca219a46034f059e0a2672930d16f14ed301e03d8d4523d6113c6038ae789b22b9a603d16f141e29dc3b48c06a4bf266c2c2898ca4bb1c2c88b4ea39d4626528f5c16b23d5487e87d8a08a3d7058c2b94f079e0e274a7fdcf890d3907f60fe8cf323d6266a670c4310cd2) (ReplayFast.packedGroup 6 0x12742ac875085bb17bc7e18ce322de004c007882524ba17bc3f582dd1e392df62f78fc319c645bc5be8a4d0d4215a475f816d227e486c1bf4ebf8022003c7a88ebf1049186e5f285ef1f86338c33b81610c36463c92082b90c4a06e492652418bde338c7e1918f0c4a04bc2f7819d1196293435092a708da070c03182c5227e43ac86d83d502be490434452a784d206dc1be82c710ad463e0078f448c372f942f781610ca2463c31281b9057217bc7e18ce322de186c926925da4ba1da2926cadb09be1384039461b89b2186c7338e3ea31f2f948b78651249a463a92ec0110026003c80b853110913efe15f8fbea49b17bc33b8161244e14845be84d919c6293422785169f871bc47e14f819f02070a8a9c9170a3d34ae0098d7b1739338e23986ef0d352f965f28c639a5628223b5cc630ed2300c3b591530666257a5f2c65122de440c5f2859d192627ec6718a00a41b1b9c400461b8fd617c42f9861b232b43448d051858ca245bc649511388de01da755c46f0025379e0308de69ccf14e47554da38be217cc03a8da297cb399c5078be513f6273c4df89dd243e31425f2c65122de19dc7338be49f13311c7c44a77941e45bc53b910322de444c7948a01243e338a733c67702c2194426c8e6714e615b42b88917025246148ca8625234310d428f5195838206e4031846508d2122403a925ca30b440c8b7851f0a2e154c07291851d8b3ca44fd8a01135a260c36e884c9ccf136433b86511cce0ae43a885f10be6184c8ea859b00c236fc0988435007a147a733c579220645bc7948a071b8726b45e3896a9b7f15dc2468fc9185732cc1be8285048d1a264e7895112d6260c49a83190d112f963b4924d234107fe8b7865117ca07fc4ee4be58ca23ca25b1c5f10be600ec7174b4d93fa254c50389af06722d32556c269076d07fe8b781ff1e5227ec21e89be8c37245c5b1803c8c2313642bb8131046e08cc01e8445060907fe8b78f2903fe28222b7c26906f510d62f885f3007107fe4fd81ff14010c1626f8013025e15da0b0c161092e10d433481118222370c0b0424b935a0e5c4b5411182c22f9408883050c7605849068ec50ade36fc30d8019080e296400b859309be04442bb813300f2092c6158a4d04be1eba125ca0f22de186c308865104962ab467287691ccd2ab624b8d17155a1c940044e67a41246526dfc1611d8a15bc203920d0b26137c08885771b7e399a950ce1b1e0949060239240a41b3b142b7840709be04440b0849724194a764a389d913b625e40eb8a8899c333844cc5267805227ec3b189829d8b186c0888161092e39bc21684df080a15dc0a0812f00c6499c1d38e210e461c547628724a4cf058424b8e6f022210b426f920ca48f25140eb8976a46b28144b48d3f1355480e8d982b904ba4a728bcc6ed145145ae5038ccb1401457e2f28630a01f150c4de4ec58466480a712c9170a2d385e33584349ba3097c3504cab8ec232aa603c98b131a31444ca4111822205845f2c4970cea10d21d9c98b128626ec4ba88c7133d04460b08497086a2f946e8830502c215740888a590766301c7088a8b22e21674334916f1c2e3a8c5044e179ba219a48b7811107662f9418281610aba29646038e11151645c42ce8ea31ba219a4695d16f0ca234aa545c3a71515301e6e881610af2301a6e8c161022229641d985bb0b7a1f6c8bc80130df6403a603ca0f083219448b48dd08223058424b843502222f942db83b302c2125c2cd814d081615742ce83050ca219dc334916f180e457c8b54c078b6e32cc3f58a1f943e28046038a08943f45bc7624115937614f44e5411182c2125c2cd814d028e052c5f283b30aba15642bc84350b3a385c20580170ca2186c33b86690a9a011c8928a1f022a459c91f8ce505de37f40888356822b011c2a68a0f0b3a46cc59a8dfd06aa045471292349c2f10d432886691c2d48767208327240d44765038a011a4e27ca5f2c3b3081600640b0855b092e19445148a4d17ca48bc36d8e110026447481e805d04be166c70287aea23b283c2de91690b3a08ec52c8a771e86287a852c99d201b33044d843b3975a05861d984df080e05842b64f559336277c4c289d105564292708c5b50b72004a637c58512ed2fb68068e1118de253a0b0c3b3080e2fb40b0867509be005c21a805f1ea931064cd9191000d2fb60b08bed02c219d421a80610766137c2038273243a15d4094840b0e3219bc33d83050832458462087eb19fe194489e8d57223a4432620c66f0cf619d400c86510b9601f41238cff188148762dd85670025454645589de9c63272485289d698830edc1bb8c4122a24432620cd57057e443488e913c82c30ecc20384df02c215b2441ce31140d05861d9840709be005c0b08c410aea09cc441511fa2de4872649c76919263aae2a189b29c2f45bc7554c4198820ecc26f84070b6e058400b85751c2e017c21a84190ca219a450791250ed2491c5034c418766058426f840704e6102c38c8575002e385c950805d080a447c33887e1188201f437b917924cd447e8b3859d083219448b78ea3223d4a8e18a919ca543167432886690cee45bc8af920b9412274c4d88955067206828afd1671d4543764cc8a07139e43167db89ac9d473a8c3de4c6393f626fc581c9cf06d722ac4ee416182c20ecc205840709be)))) (q (q (ReplayFast.packedGroup 6 0x18a318c035006618c2517ca59213528b6236849c8b1b0a54608439f873e1632342c25d0d090fde21386b10c090e561ca83f6943f252c549897c8edf424c8aa92548c5b0ce419d891c8b9b287c501402b805618b450441ff83fe1732316c67712aa26c419c8651145917360e08a590b990b76635862c83ff09a436085ef037238f4236903c805700ac08886cb05ba1dbc0ff85ef0c4a07040dc8a59207a17342368e3c83ff07fc5174a95929e260446389aa945f00ac36582dd241107fe01586cb05ba1dbc33b916f0ca207fc8b78fed152a25fc51789a8952b386c5d292728edf00ac36582dd0cee194488f41ff8ed2284429084d9152a07fc0ac85f10be603ac8bb476d81ba00e23b5c2b70c4a0bac2f885f3252d185e06082ee8bcf179c31645e9828215da0ffc5211dd637b2015c1ff02221dac2f786b9005617a431281c1037240f423a90a720c221422f4ca0b0cee282435c811112aa25bc4ce838f054a17bc31283331b2d00ae3b586b90bde07fc088802b0c4a07040dc903d08ea17a43b788568bd30444015876b0d7217bc31281c103fe06e433b916f0ca217a454a8c03037217bc0e086b9207a11d48eb8339113613842f78ce48bd340f423a916f0ca2185c30c876d0bd220943b7c4e119f917a61e483270bd11db684c8cfd107518667ce8cfd1125185e30b8c8e805707fc33b916f005607fc33b86510c311dae3b5867722de19443b68a0924e2498433b865120e61dba50fcba317491db63b581ff0cee45bc328876d143e26644fd8a0114ef1b746c84a1f8cee19446478769062a28443b7c2b709b233942f885f30c264a5c571476da4de38fc90e8c8e8c2f24fc19389708223185c088476b8ca207fc33b911e8c3345bc64787691fc20ccc72041ff85ba186430786b90cee1b345a7812922de19440ff876b1f9232cc1dc8c9322211dae2ce8a1f0fd645bc3b54689a50e28220ffc12922de19440ff82b91f9247546598571077213648d241ff8ca207fc1dc915c83ff19440ff87eb14ed07fe09486510d1215c426c81fe8d1304a4881916f029a0de453b874f0aee38942908ec5141249643b645698c7616dc50791250b7a16ec2ce85590c2617cc2f8874d0bb619dc328876f0d122d8c2b4837f048e0a0c18980cb0ed23b344e74569826215a401d8f7c96c701747c783a10262477a344c63b0b6e283c89286510af23ca41c086888edf16dc50791250ed227ec4a889bf1306441c4ee4727851e2702344c76922d515662f985f10e9619dc328855907ae1c9c2dd86888e4f0f6c1eb83d9001e4932344d26700ee04c453985770af22d3448b8689141e47d472e876e8d13499c55191f101be14848de876f23e9156633b86510c7616ec2de85f10e9a15640988f8f06f20edc02f814d0ad711e47ff45598be617c43a6807516c61f22147c585136507ce62982dd02c219443128559037207cc1ec83d707b60a3c1b6cc2514e50a3e88987c883e7058431285590372070415c8c5305ba1a247e482df051e1c8c24e81f316fa0dfa0f9cfc908ca06e4098812f06da15ac67281f2851f0b74147837f048e3e248b284890ae90a3e098812f06da444c0f98d5124c907ce33b865103e61f2437d8075051e11a43938f788f93499c78e8f45145e23aa344c2b916fa0dda2acc1610c4a0674629867705ba194446585590386005416287c9155a04a4875837f07ae0f6c3a8926706aa136407b8a0f215a1da434447c9858a058490d837d0e4604a43a880630ad612722acc67711960b74328826304d206dc2a88ab703e6444c926863b24821f24147855906aa38dc6b0524d87b20f6c9265113a22645d2926cf1d11ee3d148f38f46a483232c55b92670aa219442b7863b02ce455c2db8d511e3a3d147a38a0f064e1dba7cdc5bb15013ca6794837898a719dc16e81610c4a490438a8c53057207040dc924d05ca0b7c95492ab07b20f5c1ed87510996137c26c84e1213245cc7ce88490072006c8568f9b1dbd4aae15c837f0aba1f5a954c2b916f9314e33b88cb1bce070c1628de118a60df2920c1610c4a15e49518a07140249040e081b9249a4a9e1c08ccaa547194492ec0291925493615c8c531855490633b82dd1196379c0e18de124370b141be837702520f648a38063053e1be4263872e9e53157431d42dd82c20b7479485ef0c4a3afc8f685ef0cee1c54465869ca3db47b43d6520b87aa0f4c008506189c21d4271bc07700e601d442392651c6d3ca6328867724163ca42f985f10e9a0b7433b865124364184098924d24822c12926ca0112a227ec75889831816073471792418772444290dcf290c261d3416e865124360e9495182e6a43719dc90d4f29a482194416e916f141219dc0b086251d7e3ca2920c67722de194492089fb1402254436e878d1d62260c3f590fb0f79490633b82dd02c2189475f921b8ca2456a2a8c2c70aa13afe5a981c114b115660e1826904c6232c1bb856f057e04bc2ac4dbf857204c46df8a7297cb137c2b8856d025211a40314b7d848e45943a84717826229cc1bc8577029a186e246859a8ab307cc147801285bb2f942f78fc319c619dc0b0861b05ba463c097816d227e1c5c15c8cb31f1e156238bc16d0c4a15be465856f03850b7630d8be50bde19dc0b0865116fa0ae431281c103720b746e0855987463f24874846d0e2e) (q (ReplayFast.packedGroup 6 0x3e6a2f4c47323e217a451f520980024a8c20f83d907b6463c50389f30e36273c6ee91db9f0a28026eecce30e9611cc7948ddc883f4a8c00091df083e18ec3aa8d60883f4a8c00091df0fb643ac4ee89cf099a44944cc89fb13e617748de89830556107c6b087cf158228043ca874895830a14834855b104d107e00087db237a260c1dc90eb0ca244442bc8a59162a25ac5098a0f13f617744ee89cf099a2664155891111a222348ed8ac1083d40ce3ed9032a3eb1bec3e951f19552338a8efd2a321b9475e3c58fbaa37b0f7c1ee8f9b231d416e15f83d72142416a8d6c011002620c28d2c3d70c75461689489b8a2d7005c23c515d94e645366f38dbea2574524501400d935e26144ef800d126d44a64f789c918a2275a88fc995131e262c8948c66984746b40098c22a2231f443868802a1d7136487550fb9f3643ea883c3dd0fa543ee3e8863b21df1bec1ef8ceaa1d716dc7b28f9b0c761bec69585b7217f05a40b29081a2a615da626d16715c2497c89191490d4e31347c289a0a0730f646638074949346fc5245035a06616ec2644d1d80be018468e50338dda1f4238cc5fb08ea1c62807c7511a831d2c0988d410aa14026699863a9efb27043938f7c9ef31f4c7cd91329ecb16dc3e84d1d9a3a018a46bc4df11ad3bc64ef92431bd337a44d14e8d9042330444d4e6587b6451c0098d97801e227a6c8c0df00713476236903898c71f3481a8576804702c401142d58fe2164c16a87b0983f164483f87ae95170a0c0c881f694ef1e443de4a2d826201da40fc5910f5920764d4832f12cd205e26c82b71d7a23ec75a85b50b7218fa3ddd0331eb51da60a1814505d11c964918925198224da30dc72f1e661a7a1fcc5b50b720fe2308c6bd1ef100060008c6289cf0b1491644338aee052c30d43f9a01242e442882410aa10e9e162837c86d70a141bc42978af21e8a118c4cd12ed06be0ce8ab081272aa43788e4a80d70054061402b98c249a2000c001230a28044fd916f0056167460f402b8002461450089fb22de00ac53b89988057365c0158001230a28044fd916f183e01ac50089fb243e13642b68917174a0ee434482bf20c6154c895406b939e28044df89fb14b22e941dc809309ce2664035855d0b6a16e4545918e812743ec1b5406b8b2241fc52c83b90d12136415f90631f1e0ddc2a985630c22145a000c02b22de00048c2806b08661aec0b08093035e28b439187ac835f1aec049908080d7365c8c28001005645bc21986bb1e5206bc52c8a2f14e61d2c0358856812729642ad855d074e08ec902874d06f901ae3d682430e2a1a72000d18521f646144fd802b0b3a1aec6cb916f09b200040b985710ada11b448b88270e2a48648048857013e147a000c59d14b206bc4cc8d910b3a29640d789990f2216ac2d4824d0b22244446886bb03f21b6c3dd86e71de21ff40358817103a207c14b89ad035e2664126867f0aaa024c4b582a507060d741188001070638cc1fc81790239024e0d7899909b2155471e8b150376495439289ad130608ac11a82ab06c20d7408d838715ea15dc08e918f08ea024c03941af853a1aec79483a7035d04de4c782a512c100ae8b7813700561da47468a068ed300ac09b865122de3474328916f22061ef436e900f0ed130ee69389f891870b0446148539eca25621cfca0f1d6a37b2015c137005645bc8c289fb13e6281c4e78785073e25ac3de87c10db6214c6ec89989833078429448538772273c4df8537141a314435289dd1c7e30621cfc9cf073e10ce4cc8f5f13590e7e5038785137e1ef43e086db0772324c35e85371832314471f89dc826f00ac3289185137e04dc4e78a0113e6281c2128432873b16243588c28826f461409b8999139e281c4df802b13e627ec48888d1111a45bc32883918bba0fdc50686b3072104de8c289cf140e00ac4f989fb12222344446916f0ca204dc4b585dd0b5216ac1fb8785073a0e7c3fb88010dce214c13a87be97f713c427480b917f504de8c289cf137e00ac4f989fb187646144df802b13e6273c50389fb0bba45bc32883f7141a1acc09b4c038d7e39921c8c7850b5216ac1c88c030fee48343df41af847615440d78856826f1674794921f0b5216ac26c813708da37766ee8576a14f267c29e89a0a12701dc23c50098bfa338c8048010a0e700642fd90bea03310944d050098de248820d7c1af047209ba7f6c5fb08ea234a7f0c9951f1333044d44f7d931633044cf4ec59d8a27227bcc46d15753d1e2368f458296018a68ecd1d13751c5e16387172012003a794c5fb08ea338c7e183049dd704a42bb4ecd857240640314ec58a7a1da2732c3a1053a08ec0dd826e8bab39942e887e9093e20dc2ea4e8d93f62804720c6dd1e85306666388570bf6306271fc4d902620b1c38b8af506fe16e4120800e998f17f41628cc69c6f0b1c38b4e2587aa0f4c8c745d5946202ec0ba85d49bbb2aec09888569b7b33044cc4137940e1e146498ddd1222234444686db0dce28c43f4813700c6166c7788a7310ad365e015867c841f08e48a6401f803e083a649c2b91f922df2647c085010e0fea629c00f1e8d30965be8dbd21dd304671e87b298070e447464835906a02ea5bec37906ee04a454948d78bf6235a5b1c7850b5216ac51887e90b160e6c3cf41d583aa1b9c4294a938476) (ReplayFast.packedGroup 6 0x1dea611c65d12951dae88592168b9b000433a80010cf61732386c96712be3fd44b245cda5ae1734000876b148a1f643ea828d0e2240cc3868a83008e444452985910b260e0461183e11bfe057c0b292d9018e317c3bc91b698bf317c3bf52d9802e138493d8576984740441ef85412266308c6bd903b001e1d3c7f382a51062209418a8c748ed7000433a92d88c1f03ac7f341119c42207c71e408f8cf204441a182b70c1e138426f916d056e06e404790b70ed6030457952d9800219ec00092d925c6453c96b92cf256215e4290854b25c34b9497092dc977b25bc4aa8bbd12714b66000867b25ae4b6494852e7934e264c4b289f71e3624ba8ecc42523b14b960038994a5c7000433d92d725224b640008f2509b24b5c2e692b10fbe0f942bc859314861ebc1c092e313ee1d6c96e52e38a422b5c970873b0eb625544d88939066e31d2970c00715ae263449f898b124610945de874709d14b6696b92d8a5bf2e1c4ae52d9a1fe4b6296ec99312ca04e44fb52db93863c1c62152d9a296001c95d52d78002173496ac7df162a29648445087a10e1ec2307c6790686183c67252d393fa26549408cc4999b0ee46664ad792b22b5c4b752d1970e2512967c4d90ae215b448b91a8a59b05cc26c856d0ea2245c2fe851f21a200e2965c99b14164a7649b89af12da48ae5d18bde95fb17f426c904b0a3e21ac25c922a8c272bf494e45c78be6171a307c6130c1e1daa964c8cf13094b1e2668cc8a58b0aec04752c380722ae295cd237155d46b6131826505d93c361ef8ca71af62ae277fc00f2359173678680010cea17345ae89ff132a19ec77f92b92562001c2a59162a5732654000867b21fe001a948d29113293bfe78689fd0b9a000433d86752586272c00089bb0a6e19d44f784251dfe2762786c0010cea17345ae8f0d13ee270c4e984251416267433d89550b0a4ae44b782a5071e2ef463a8bdd12720c644f08f25130d4ae600085cd16ba3c345058675133a270c33d89b113a6161429b89f7084a255410a910109e2231c26c80ab2516261a786d2b9000219d44fa85dd133617345ae91430eb619ec0038ba31e1a3e0c7aa92c3a5621de446b4f0d89b23c32763c94713463b1c49552c19e1e1d2246dc9471346236c4b041af835e0b9a95fc18900754ae600092b9257617345ae914323af475c147c99f051e33028ebd2bd07120ef458591d713894af64d092b513454aee4c7898d256a262a95cc0010cea1d6c2e68b5d0cf64ac43bc88d7000e2b4e92f926a91af13647048f8311ae245c2bb856d0282379c55483b5038a2b4c81e52b189b24ac428c4f8386863e0a6fcc5dd1561235e26c8e0919e2147c8d488d7209615c491b846d1bce166c0a68df8a56f448c8dd4f839c120adc94587511fce17ec91b4bc39336282c8c8917d19e626ba0fed2150dba07f240dc2b718162e940e683b91f05173600086750b9a27bc4fc89cb1f0a27f22e6c0010cea2f0c8b085cd000219d462643c98792206a95ac5a511554ace87d8ca8952b2a544cb52ad93424ab44c65211a4222632958c517122e412a947d01512dd49864de86dd138543f687e89f6a1f7273436e89d2a1d7266c4a9928f135d2f0e00087dd0fa21bec3ea8f9b21d619ec33a8651178643ec93083df2266150481d800f0712475c44f4bc38db64acc5e18d5725612f0e6ab89f9178627f2959d0f30db64a72958d0f315fb2bf41d952af93424ab64bb88c71289207e36a881ea5572a0c8c74bc393de272c5e189baa4c3498431d8f9b25530f7c475504b8ada412c2bb40238172008a94bd125250f30c44ee527b896a11e2939ca9513f1473e0df91ce9a2f00642f88d16a4e326ac1918980835b07640d6526f80b2268a8c5c07b231549a61ee87d6a3bf09a409f8062a1df25dc4ab8bcd1241413e608846d0d353ec64b285dd12cd234e3a58a590abe234a6eec8eb07763c726ebc1bb24a92c0e1a080f094d71c0c6eb47c98972413a2b4c47311a5156687787d4883f290412f83b4822f057c0b4811683e711b4535400180024a8c4fd89bf03e616742db8b0283e7000420f91df0f924a8c2ac856903e61f242f786ed0d7237722b4c41f254600048ef8f9b0ab300043e4871b0e2a15642b485ef1bbb3ec4794869d231e090c8f645598e3600043e48ddd0ab1477e95189fb0002477c2db8a0f13ba16744df8c51139d477e9518999083e19dc4a889fb0002477c3ed90eb150626b4892926924f543164e790c5133140d681a89faa4d3498431d83df231d49861ee863aa06b499c93d47c98d9640d20f9c7c903e61c343e847c98ad200048d286510be217cc6a891ed0f9115a600091a50ca21c6c0f985f10be615a48f683d90f93003c3e4455980021c6c0f9874b0be217cc2ac915d00ed47b61ed80731c6f138471b50358fb647b2671c5ef19c53fee50892089a3b17bc37686b91a3a40d47fd524d939649fc7f0524194224462916c5851395489e09f83b4a43b12342bb521b931a491c58b8976a41b3d441c7903aa0131bb435c9008a41300a491350098bde450434e88730c49107e000841f201241ee3ed907b1eef29643698f76a0134a8c000841f241235848048a01140e48344f95009a0121c6c6a8500984821bec1ec8fc320121a7a904c001241218ea906cf85139d48269518001083e0f641ed918f2412))) (q (q (ReplayFast.packedGroup 6 0x2d7454c87dd0df61be42ac87d50efa33ac18a81651a86345c0ce874b09be2a9a062d24d167e031487f8e03035a1734935900d03fa2672806c5cd035a2cfc93580c524ea161487f8e0303fa403293ad0ff1c0607f44e9526b8bde1ae430f86211cde07040dc903c967f031456991b7167d06ce2f786b90c3e188473781bd036640f2062c5cd018a34b43ee8e810a9d03162e680c5087334b43ee8ab2852f06fc21c40c5835a1734062925f131225644b88397052e17bc94184190c4606740294297a2ce2f1a062c1ad018a46fc3c585cd16ba2a643ee86fb0df21f543be83e106a2059468b874b09c2137c75b8073154e06dc14f87330d4a1b3414b8d58a46706e455352279cde486e91788730d4131166198c450ae1477e2c28cc116c3268c4b98b611361306e4c689c51342306c4e951b78b0a49aa897d18b0fad10be9198977134224a41909190818b1f743ea8a990df21bec2e680c5217e44cc2a083df202223ac76f800f054a10ba062c7dd0faa06b42e6877d15321be437d8b5d07c2057c0b280c507631f743ea85cd0efa2a6437c86fb16ba1c740fa83b10e961d3c27084df00e606e452a912f03350ec60b291a30ae215dc24684790be21d4416c8622818b459c1d891bf06a6345c3a584e109be031403981b314aa18840a786a5052d345e2b88577091a11e496c8d16a32326847a98928a17f0d0c3be5073854a3daa818c967126226ec4a6800b8662002a763c3bb1d8d0c6e18b831b12493eb64d08929246625dc4e28ec785563eb2622c5771bce123482990310b3511664ca89cb1352259c97a8930835b06b43ee87d51f362a6437d85cd1a5a2db42908c4513fa27444fa855913be43cc22c89c0988b06b45ae8c4c96db136485f8d2a851f0f7c80b41ad95fa311414781ad0e7646448a7875b1e4a0d0c8db41ad851e06b44cd8a0b135e2e8c5b6896d188239165ef8351126d2db64cd8343069a26144638952835b311426c828f035a380c722900316da274a722c343259d311614790ff15fa49dc7228ec70b0a311400392ec988b0d1c1a88c449c8b0c541a1834d069e311492f858524350a3e57e9073051e391439d9191229e1d6c79291b793a63d864d892f112dd391683984d9051e39144cd8a0b135e2e8c4b682a522862f7c49b8f250a963d844c24e45851e380c7228e0320e6136414781ad20062db6701898d1342257c15283bd0ae2046c5b65073a1fe49dc1478e031d8e400e2c2923e9d8f3b1c701898d138a306c4d04ec79c0639164e989b11fd625ba59fcb3f25dd0a3e1478afda49a27f2147c1ad15fa0a3a69ec99f20ba26aa619c39105d20bac8aa91de95fb17343c0854b09b22bf4967428fa1fe49dc147925f0b0a2cfe87f89d3134249d4921428f8b9a0a3c3c04afd856e15c43a8839115c60ba494581bb244d235e15b84e109be391495f8a5a851f148414792db13390a3e14792ba88b317742128655167e116430286db20050e4604d813d018506b62bc8de720a606b439a90ff2322453c792923f068646da0d6c1ad0af23e220d6cd3d256234f46f38c3320a615e43bb854b035a26344cd89931316417450689970d4a0e449758958872341cc26c8e0910420af41748751246e454c57e41ad9a7a152c2bc81ad25d63d320d6cec725ca15e40d691bb13e906b66198de720a634f43bb854b236e3b1c16585210af217741c8889111aa26bc4e08937130a109432a82ab064213a446b81f90c0a2ac457682570359235e3bb88d723550e466198de720a634f43bb854b236e450c763857919820e426bcc2a10e8e4bca1c8c86d11e222c44cf8655072235e28dbc2b705d2052c061801721a203ac638844f15720a2403d83e69d8f15e496b4d3da36e15e497785cd1a7a31143c08343068e001c56b92e3131d311676390f525de311496d4d3da36e173497b898f133a16948a18d3d1c394bde97b834f06a2001a97bc5cd0f014bd61528bc49e9b3d344b651b7a36e14842bc828ea5e729f417452f1978a24e2977d2d713194bae97592ed933a266c8a1923ea5d749ac8cfca0b135e2e8c8cf52e1933e31fc492428fa5ae4af496b828f23c3277c8858f5591562702619c5790b9a1df4619877b0a963e247aa873b0eb646448a789d3136224e41a18347178a2b5a7aac5790efa30cc3bd85210a963d5426c8de725c226344ce899b132626244c5892320ba28344cb86a520e647841a68f0f178a25628f0c9711326379c49f83530dca382436d81c510421ca415e849323c14b867aa831525c20d3497589b11e0a24e45ef896ea5d7386c93592e9926e26bc5ef896ca5c3486c97092e5a222282a970d2e1130a254c1e48936a5c333044b989410792249290dd23324353d561a1834725c130ce87f8f8925ca3b1c87f8f8918660d4487a8f549867001c1a78c32a5cb3a041a18347000e2b5c4c7898d25c72f3c49152dba01a282a622cc45130a277c8858e51126d31166228cc116c2268a622cc4512f13d5696b8f55257b4b6c4fb4f559f124b5c8a1828f13ea17747aa428f851e3edc95e52d793a24ad666089a09f1326547c489fc9d8f263c4ce899b12e2022c4c44c33a56a3b1c4fa8a0b130a277c2ee914318653b1e8068e031c362c2c76352b593a6271493a89a0a36f4aec4ce51119f6e26c27fac98712ea4ad44bc4dff8936124c3994c5f8a9e) (ReplayFast.packedGroup 6 0x2a5635c9140815b4514056859d05962a540038d5507e626bc6cbcf5f14153556165919f000e1f7c7f7867b21da45c470e9006952b451405685bb0b7a1f7454a867516ae1df44ef8f7906a20d247134a95a28a02b46cb859d059635547aa83f3152a268c4eb88db8706236a54ac59d015a0a946cb85bb0b7a1f747aa84cd1f5a23ac37d875507ba2b043a4879515293eb674f9185115639544a14bed884a2fb27aacf5513bd35563ee85bd0b7616747bc8fad134623ac26686fb0eaa0f7456089731aaa26aa7d6d0f50a9e34b433d918507060a947b58e5512393de64d7893719d60e0c6f186fb1949365e05689a113a22d5c4e48d9713422d5c4e487df1caa25147f78fac96af19d45ab4d979b2e0fce3ef83f29b2f39544a24c07931a148c2ce8c06998b005c00c82c8815b02b44c7898d09af1674455898a815b0a943c580ad09ae30c42c4c799248633044d144d78b3a26840cfcf5f13a502b605685bb0b7a37643ee86ed0fa6067c1f0827f092a19ec95644958e561254398419f8dda33e47bc85411b2d02b63cc80ad1de2067c3cc878b059648fc895859d1932274a056c7dd25b602b4927819f8f160a9461840ad8cea1df418a878b054a271426b80ad1d020d4495740ad917221d447c82cb237e24a42178fef198a25142c58589015a067a26bc4d70e914b6e3cc8c4ca50f02e42c384eaa28b03144e789991bb203141658a07018a266496d89cf20664a1a2eac0350ba90ea623783a891af136446b460f802a183a5d5c5b91755144e1ee85129b9b05b46e641d58eb60752688c0291a21409e16190269ecb1bf47b285f5111e2cc43e885c10c7e193c45382850d464504247902c80870cb402145d59cbe1752875c76518610fe62db83f89c4f1d84875471782621c5a1d4c3db07512b867138ae08c1f0b0c3074ec580523b12615c2b91855428e01491449a9714b46a545138e12144a040c5f9010118de6bd86369b9b01e46e64a518572428a348c69114a1417e030905e993b16fc64e4f8d85723e32901c75b25c517a62dd85e89e1b0a3478641d58cae0752890c061240541360b691208b330b142cc48ef803223ba317c5e50c5d3e4e3b18f9285af14ec16b50478032411a154c5b7209902b615480aca08314bc8204c178052305a6c0c1ed1b012f2e0148bca902f0d0440b409380ba024a81cc705207146563a59194a3431d2c8d0463d8c7a05ca681c0291a053c460148f10985f17e461750258be64092523c52b148d033601480cc9c0f07b47034d0f8bfa343a62ac02918a94a861ad92a094270b2c5095135896e44d285bc2bb216d40ae03e902aa2871ed48a14d5d8f6a3572811c2b920453b862888ee0912f101c44b405184da01421fec085010e0ff278ac6c11e29169e2d381750ba54b8e1e286e70f894b6e89289ad1412487c7af52d98dbe076c5445011950640445465287818a25ac4fd8a010bca1e5489282a5250d46f63ed91bd15194b5e36587ac99c71ae4671529d8b0a4a1294ac9c5134213144af526fa4de26b2941d26d133e25745ef8926a4ef17bc913c6c10c3e489c310500793c2267449c89b11d8e261a5dec42507650f965de89f6818b03142e687df200e0f92876c7df200f49cc41343e5818a1f7c2e6900709b249cc1f24b578fbe38843658b570f5a17c452c826904ca299c8768732a00f03143ef85cd200e3a0470d5007818a1f7c2e6900724e61f7c3d683e50f62290c36884df027e1df42b98d5906a249ec03e84a904cd49ce2c8859314b2290c3d7926b84ca4932803c0c525aa1f7c2e6900709b21df41f283530b22164c52c829d1486493639984af0991401e06285cd1c371f7c62f4c019342257c5ef892896af207c3658b56978727c463a894e835b255c5ef8920818b2f0c0629007018a06b42e68bc318020d341a1926b16da386c4fe89c1252a19744a94e1b8b9a06b46008bc3068603149358b6d24e60d3c18a8e1b249949ce93989889c37386c8dbc9b112723c147a950078eee4ac2600cbc3200e1ddc60050078b9a06b40d980c50ef6152c5b68e45988a4a74705cc4508b246dc4c6927713412db63e887d51f361bec5b64c018fba30044cd89af12da282c6208ba31c8930065e180c515fa136428c80cb18023c941a38c4515ae1d6c09c8ad29803453c8db898d1342257c6008976988b4b5c4e94bc39c164a0c0d685cd24d62f0c2e681ad018a1e042a592831c1649ac26c900713123114939c997133a26544b8911187862e92803c5cd035a4a0c705926b200e16147c485cd035a03143c0854b250649ac26c91111c36311615b8c449c371d6c0228eb324e6386c5d251118b9a06b49418e0b24d64444803c98d139626844e990fb200d4a0e06285cd0f02152c9418e0b25ae46dc94ed29d13354b5e4d8896f1416267497a8938a577113c5515283835a17344c689cb1342382c4e981b324ef0ef45d289cc9c1717347055275837e49527e3c1b91f8d41ce24b861ea01b169464c41b383661e0a759c1bf069a345e7e381f78452089414d81f68f0717bc35c861f0c4239bc75943b186a21e0a0fec31b0642247a062c0c5133627f44ef89af0ec2345c06281ad03fa2a643ee86fb0df215641d88cea83fb03144ef89fd0ec226bc4cd81fd1a2f282c8858f5e83fb03144d781ad0b9a07f259fc38320e507f64cd896d0706)) (q (ReplayFast.packedGroup 6 0x159c3ee8f9b07a23eb481cc5bd0fa930f615f8c3c9f63318474a4dc98772372260fcc1f0f593e261ed8f769a3b347416381311fc93dde097913f00f216f473291ec9e570f641ed88ea9ccb11d41824d1d8e0a090481c85fb18db11d435143d187b239920ecc767015a0764166c7df1eee3d8a0ecc767015a34740ec82cd12c2256c4b6896f0f0a022c5858ca912ae0ee480a82bf08e632147ff81311bc20de2166cd1d210e347416687851f123474166878518da49e43b380ad06b60f42642c4730dde2984552807687a31e142c28f010a4616143c283d11e562c2a636cd1d059a1e140ec8767015a272c4d092b31c4e11cc37782bf154a298403b886f1ffd076668e8767015a32142e58e0d02ce05ac0b68d1503b2255c4b0895b12da022c4b741d98ece02b468e8c851c1a172c0b3816b02da34540a8859d21fe31b44ef8a0b13fa27444d78891122a27d42ee8fb1130a446c0ec913f0af2410c1398475189e34661638dc11f1e34640544d15857e0c3468a831298db0b343c28f890f0a478493c878524a20d6c1e8c785192a16c445888f1161632a413c8c6d07a147864e591e9227e389c15f830d06260d1c0f84c859a3a1d9c0568c8512c2256c4b6896f0f0a022c5858ca912ae0ee436d9015057e38dc6638a61108d321668e8c85210d07661e18523099a39f406982f509ee076c0ec508793a247844fe4c859a3a0b343c28f89190a34741668785210e49e64d39123178d421e3c28767015a421c928c9a925022f1a8f8c7c10f7a0ee436d8cc6a10f1e148438c95161632a41dc86db18da38dc663897311360afc5304c859a3a0b343b380ad138a272c9598e27057e29843c28b0b19520ee436d8e37198e227a530c5fb19090b364e989e1136227dc2c291f114c2270a011c9d3220a16144f08c35123223648808023059947c67f589d29a3b1d9c05685670fba3e6c68e859d0b7a23dc7d692e3202d34763ee85670faa0f6c68e8ceaa3d34acc843cc95210d477e69f89dea293442c64c8a02953b2a748a44eeb88e63bac8f8519fa2062f1a8a2d10313a6282c70c8c38a1d745f488587bca18b32644f85087a01a26aa81acceb0a5235ec80b8785062616945b24fb193be27444c282a321d53e269218f4d978e268a79fcceb11d6405c0458f1c9e0701e409785710aee12346f08de70b360df40a587171d8e11e400c82469d8f11d412180729c4f27146cbc9a113a225dc04589d29a3b1f742b387d516ba451c1ed800f002620c44258deb1a4d345e18f8aec833f1e2c3c88a0a815b067c4cc80ad135a28243c883bd24f11eee0df8d16815b067c056896b0f762b4c5034c6ba06a2542603cec712692d864fd8d1d13b92b4e3ed8b1514b2214e84388028f77067c86247378bde3cfa0cfc0c50b3a02b40cf873710a6272c4ca89a915a6259c3dd8a95a4fe3e22429c853033e02b454a47bb8fb21eec0888d56952b17742ed80c50b3a2a547068be9180e4b548a28c6b0cea2d841a182b717f23f1c82c81f096c32d8439b91df1b2d31ae4fa8fb7134d301e4af8c6b16ae3ec254ac5e5018a16742dd85bd180e47a43ee871d0bca176c7138f0313b62a5480b4f038fba19d469688230a421d0c2ed8f03152a49444c04f039e3a29b476f4e278bba4a32603c5db1f6225a454a8f50833f02b40cf8967135226544e592d51f6e27f20cfc19f10a52b06065822290a7263c60380c48877380c70e419f815a067c062859d158243fc21d92d50b13214c4b7443b9c1a2fa487f859d18d6389c57c80cb08762be406590ff0b12133474f84fa9c4f4a8471389df1e06282a713c78b0b1230c4155897318de3302635c96d0b0a3d32560c0c50b7616f43ee8c6b25aa25847a891f50df64ab45608f0f12ae467c4b44c6b8fba03142de85bb18d61c748f48e270fba1c7421c867525194a764d792c912a547a69568d7b0a522ae2713c7dd23d2389c4ef51e98f1647a437687d307c209fc142861b0d4a30e2942c78b187147a63008c4c98d74a744b6419f818a167405689a1138a257c3b08c6b033d475e0f881bf17a545164d089d3018a16744e287611ebd31ae06285bd0b7631ac7d650aba1563e0a635c9c50ec21f748fa871d07ba4aba0ecc1d918d502b605689cf13ba45144fd859d1a3b22ac4df4c1b95821d5239ec9b11ed624e226bc9a71ed624ba056d1450b3a02b439b84d7132a1cf44d491e915a73d7c4ff473d89ae4b4a0d9c6750365135e26b85dd05961cf44c98b5715a6266a607c8730d391cf626b85e50bba1cdc39e82cb181e2d5c6ab92dd0cf643b2607c2cb1836001c33d8c0f036637645014c0f93ea475c4fb44d7981e16f42dd91e91a3a135c4c74d1d8fba17942ee8d1d0df647d413f92ed250a27d2976c67509294a162c282cb250934763ee800f002600444258d1d106147a63ee85db16ae355c37688270d7647a43e94c0f8e8616749244a95952a47d2056d145015a26542ce89a9181e27fc87f8f5e981f27642de85bb11ee26544d48383054a272c6ec89fd23ea0ee41ee897f181e0c5c4988b5707e627bc63a894ca5c722ac9274fad801e004c7d640ada28a02b487f90f30ec216ec2de9017255b0f748fac7dd23e9493e0078013002221228cfc79521d5401e1a88d8c9f5b004444f40ada28a16740568f79931e2634291911e9eab0e0c7b54d558bde) (ReplayFast.packedGroup 6 0x3214428807500e640d275dc00d0ece02b415c90611d753cfe4fe89f51416254c37289849d7f15e461a8d96908704c427082b900f6036c07a82e50aa2370442140f58262138405480f50e2d036e05e80db01513aee3b380ad001a0ae421c92d51a71318e63189a09d2b1bc412090e681a326bc06889849a732984642885100ea01cc79f4a2998962b8a422c46d1f91210e09884e10572426c71b857706ca11b47a282e888733a54530803b2585023e006808f0cea10e240fc5bd23d9179e1728f710151023e3b380ad001a023c15c85e70cea054442290f51452207c3a585f10be6210c0988d391f1e1b3c0e08de707424134900836c908717cc2f88f1910a2210c2d28e51113d34e615c8dbf026203d461582e10151207e15c8d13103e00640dc8a5500be47541d181291d9a32cc11e83e900f611e489b481f9a26440c40f8c789a2701740e08a5498f33f240318129185528a642286750a9e1e0240fc6cd0c3e28a4366881e908b00342f381510ece02b40479103108a26844e98c63962625da422c767015a003436286cd0cea0d3c7e385e702a221144ff8a05130e17945148627037e25547ca89c29453122c21584971ffe2142422c767015a003433a834f0bce054404791030f0214842d2884514522c4c4d44a298b4a2c4c628899e908b25fc6288974903f187c245842b092e3ffc4498b131135054633a8767015a0d0c3c0854f0cea0d0c7e3881f0be21d2c15c8845037e05447f348458d8a1b3433a83431f8e471453380bd092e313c8c6481f86860ae43178a571d2a3f9c26f80388bcf1d9c056800d011e0ae42f781110cea338c3c186b91f8618840dc81c10bce324c7e4806323860fa46e0807309c202fc38b45e788da10ac24b8fff10fe226c2f388928d8b0d3c315462f8cf20d3482c462b85723f247e682e90382030403145e781162142088c5ef06863a5453086750d723f1c7c5916c811f0ae408883a5103e128c04785e70f4e16442c98a591d7e49f47e684e1026215443ba8b05046647fc31345e7874a2d4c57986d50dae04a47668b051f1a08f41f4816d00f63562047c4a3074a0ae41a1808f1f8e0b9c75f8af302523e32251c5ef0d823afc0ecc62502c21882006c767015a076400689a312c2128c40f924313be0e5c31585ef1a3a179c1ed90170b7629ac23987030fa21b1463c462b9996276a2f3cd1d02aa3ddc80b44a3801a25844d189e10946490c8ef44a396ae076213bc56306f5034e1e28ba4801b07643b380ad001a26a44b380d3103e27f4940839704ee332c4fc42778bde347413b83db11ee16ec381856908e61f443518aa52132318a13bcd1d02aa3ddc47b40d3935227fc5ab89fd250234fa006c767015a07640068b5723d2034c4d78d1313621b744d585e70f05034e3b380ad03b200345ab86db0ec247a43178a2924f2211413b80d30b3a2a6213bc27904ee0bd2069c2a30b0a148c3da8761099a034c7a784f70c561d243c384a2908b2a642dd85bd0ace1ba629480131af63c747df8d388947397c2e884a3108a1ba2514c6db0ace1f7454c8f9b0b7a33aa317d1e90ece02b40ec800d1d7628a4317896e94531b6c64a90150bde1ae467187831f861a6c34e8f5114523b1c81184e115b53aee0ec800d16ae1b6c505867522fa337c3c186b91d75344e2b387dd1f363cac81c88ea98f32a94351917318c52bee7c782468ed7282c02b89388bcf106417e443fa4e63d8a16ec2bf06150346505910b200900368f481d90ece02b400680d105ba250432e899e85bb19444cf88ab0b4a26c469687dd03a3401c2a740d1899a03444d885a5208a267a068c52312b6207c4d792530b0a10645e7892505ba074429188f110da1d841a8899f087a22ac68986330b46073406888df12e507463b0843f0bcd054606e8434801b0764006902f001a1dac8f4400d801a47a40ec8767015a207c93c8c7902a2254c32e89c082a349e43b084cd00ae0bf420c8afb0ca234b43ee87831f361df40a885db0e961d342f885f319561e1c3a481d1004d32ae4de865d129d2bee2b387dd1f36494476f400d83b2003481791e9001a1dae26681d90a4618bc5ab876a8c5f161417e84190c5e1e0e33a87368c5f1e648cf400d8ece02b493c8767015a076440f927f23d2003431786750f0627046558a028c5f0bf420c82dd8cea34b43ee8f9b0efa05442ed874b0e9a17c42f98a37109207460988c6482a3188c30f8eb911962d3c8a382c502520dfa006c767015a076493f91e921ea2bec40f8151126e159c3ee80b7065a0b5c7cd800d019633ac1eb812f1a2905463b0858500ae0bf473e88dd123a106433a85670fba074439b8f9b12663b7c2f2862f02a20b7293fc1d924fe4abc817c96f16ae40ba957d27f03b247a45ab8523099a1dac33c858505fa106439b919ea4ff47a40ec8767015a207c63c92798ace1f747cd8f5124a316f4877c3db0fa931e663c87dd200d31e687a8c79126e1f7405b832d1fde003263cc6790ec213342c2805705fa10643ee87371fde24cc87785e50f0e31e28f4c767015a07648f489ca9c4325141958977248e0a8c576458b82f2162c2e9481f8fb2388440f907ea3d3257c4d083d116ae27441cb867523d21b6c87d85ef0d72338c7e186210d361a747d6819d1d8e014c2708a5712ed47a61e889d316ae478665489d087a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f144b24be5926e25b44fa8c7f138110fe3ef843e975727bc4fe850d9f0a27e202bc433207200345d58347057e19ec26c87eb10f21e042ed8c612206143461e851f00ae2f4c0ce81bb036231e401c805f17ca030c2bc82e90702335c4f78c3b13f9335e697879f19ad34be4e489cd1366195440d4cd793ea270454ec6551561015e006903917562a744e589a91262259c02b89fc953b003433d83470f022a7461ec3471a5e30f254ec00d0fd619ec1a3878110f210cc630850d20722eac26c851f019634f44d089c9139a27444af86a7153a335a69ed099135e34f44d35099a132161484dcc291a7e48d43538964808722d447a887112ba010c4dc5099926e0b5c4b650398fbe3fba5d5c347057e2e0c5d544338cf600345ab8433202a40e44e98a0b130e3d840228eb29ec33d844b7506f8b3a368e6d19061a3d61f026bac9371aea25b281cc00d0cf640545ab8433008a3acc81c904d939626a44bf893112ce2f144fe5039801a19ec80a8b57086601147598d9c9d773aec4d9853b124d3aee29b85451251384626c8e109b3b00341ba8d9c9c23145c28c89171d750dd626c85ef0f061ae47378fc306ea15dc2ba8e11175936765ab91031b4616746ce4bc585462f126d1cc9920dd36768a78b57001a136496785791bce378481c83b91c6e368c6ce87510a3e454c162803d0aee10140948b4f0c3d40e688187bf174a48d48be4d33930a2f1c4ab443389b20afc1a387eb1a5e17c42f983d1026203ac63880a907aa34cc1b685b5086540d649f89930dca25c2817c34f10c940561a88864a01b19e47595005a506262a40bc81701ca0d24307912c9fff2b7431f8af898db26744e9896f054a0f9260cc50b18320c3c188874d05820b0c1f38285051a31b403a4fcd801a13648a692ce9b3b244c21a80ef0ea201e40b48d9c9f7f091c1bd4d8d868e363271ac5771c6a15c27b0c2a31ec13dde1dc8ba4987b16d42dc850b0a5230f2286c50d10d6104461e81dd00ed3dc629d80429a5f0afc1e98d2e9e8b27e4372894e9e4b0c5c18f893a89030c5c24040c98262136460f80eb07a602a41bc814901913ac64a08eb1135537162c98a5915e6371275dc9130aed3a5613581ca9a731dac4d84d33858e03ac1e983d50a520c3a65ec26d076d2e0e0728b829757152c7928eb507a62eaa60fc2bf1e4a03941a48eb50b6a482c7f342d585aa307a649c7a920fe11b47ff4879857e1fac1a38a610bfa0f44638813101d60f5457a88438c7e0c3a1e8c03900760c3a13bccbd128106be13b920482a3177432a81ae81b711cc8b98574811f3adc399401b8252166a006c767015a023c00685670fba3e6c9289016801b023c4e2801b13b60f444ef800d1f0a275a006c08f13c2006c4ed89d9134600340a880da8bcf06fc88743d1a5aa003206dd11112f1006e04789e121fe268c00692d513be006c06d83d08bab1b9c21cc78516c62b321e8c97913b2275c4e288bd11fa21e480086b10d6603d61e187850f7e2b343738b6281b71d9c0568611057210e43a58f451f05006e0478767015a003496a82b90bde044433a8ce30f061ae43088e951a26188480b812f07a2006c270884301b60b8c07a43d18856470c649408f8ece02b42f3808f139627341e8900d13a5023e00692d5011e179c3b380ad0baa159c3ee8f9b24a2003c0088ceb00263bfc7c2884a8bab34cc047800d25aa179c2ea8ccd1a7227bc4ff8ebb13f13336505917d1e7d175600692d50bce440c04785d51999312e2ce8c988bab440c29185d5189534ce00692d50bce3afc69989cb13a643ec8f04ebf8fba1c72699c08f001a4b542f38d3313de27fc4fc89fd1d774a046cbc6a7185134ce00692d50bce34cc0478d39a20634e461c9103135e282c58989849a73148c2ea4d33801a4b542f38fef0fba440c6998ccd93fe088c6668b0a9a67003404785e725aa3fbc3ee867b15b214842ea9103189730e48a48a0a8bab43fc62584cd1a66386435386b10d6616142d289ab111222ac90185d509ed34ce88190ff21d6282a625c9f713ea43f465441fb83f627d23bac2e506f9179e3b380ad001a0ae430885e71a3a0f443ee8b5d14c23e6c2ce85bd001e23dc45588488c230ae42fe82431d2a439c3778011025e0df43088fc88bcf003496a808f0ece02b415c8ebb0e96179c7c18d39145238343b380ad001a0ae404792d51d761d2c2f38f831a7234cc8388a2902620fa4007836d1f1e0de4256857900a20a7c397872d1b2e1dd474f8c4b155d34ce51481310e960ae406d816d079a43d469980ab1d7e3ffa514c1310e96350442285768bcf3aec3a5800d25aa023c3b380ad0572300c7a28d390262179c70682410aee11b476645e78ece02b400682b9011e4b5475d8f451a7204c41a6867b0f02148487f8f7107d20db471b83790af216746cb8a290e96179a068c7bd0f0a03427b8c767015a003415c808f25aa3aec7a28d3902620d3433d87810e96036c2a74f458bf61d2c96a8767015a0ae47a28f7107a642aa7b8cf4f20e20d342fd82b9001e0db42398f71221e2b8c02892370d3e0d9457c4f719e9e003c098874b08e615dc25690710cf60d342fd82b91ee21544174868f246e1cb41088ab89ee33d3c007813108e615dc256836d20e219ec15c82e500a202a48fb872d06ca08445fc4f4f87aa039c57c4f45a1fe) (q (ReplayFast.packedGroup 6 0x99439786db229e452c003903513290b2626c87b10f5a2fac521813f0aea11e400b8019082a0b246c94375a29e0dd42118c410876452a211c67b20290dd662291431c39024e0d9914f001a010c06285b90b6a1f7c87688270cf629642ad8093000e40ea0d9c043001a06cc211843f06ea313462043758cf60dd221fc4230366010c062859d001a1f7c81c8efb18da45c48b18ea2884706cc0068043018a16e42da843f0baa010c620800d008e108c622845922c62b5c8f1858525d517562dc85b50cf60d1c60c8780887f1f7c35d88270f5e29642ad825f01261a841f385291af61d3418941b3801a010c33a8b5703660dd40218c41001a011c70584238a96205a1bad0151c890dae5c689c884ef161430240c98be62eda059c36b06f9015e0eb8aec8087010c00684d9059a015c15c87510166032413b842313a626c4505893922c2161475d817b17ce0dd2211c2cd04ee440c064800d0086015c059914f09b20ae43a8842320de003426c802b01660ae43a882cd259e38446f3843f0bfe063c0cc8a5b1d9a1ddc3bc849b09261436399872905020a7a21fc415082228a2211d06f06eb17cc2f8800d1f9a00f48d04277801a010c02b80b3229e136415c82cd06ea03d453088610b3a16d42dc8277084627fc4e989c310a227dc21f90b888471e1443c84231352267c4d3889b087e23aa211c785084641843c28acd12fa224c78e843f941a41c412086a50aa2211434f4423959a25d213bcf3f10fe33ac36d82410aa23f2435e846d0d3d0326006804300ae02cc26c82b90ea2176c166854b069e1e043288675019233348b0913d171a09dc16ac9a91d6225ca13bd13d0a1a44f413b8423141a0fdc35386b31112233448685d51e8909de4dd926112861b944ba40c98572136407a8a6110c22abc05e91768167136415c8751183e0d0c3078809031e0f442f8928b0d0a0e443ba4057859a010c00680571416274c4d8895512de16140598c1f0ed502ce50583970656261c1518c7513ee0dd46658a0480af0b3402180b305aa032413b8ae90086015c4d488190cea367202bd14f00ae0f0c64a928f1a6a25a2064c2d501660b348818043001a0afc3f5843f139626844e6895f174a0ee458f8847026203ac0648d14963f27441cb8a9c908f17c42f9889e887f010c00684d9087e26a44d7899f135641744d385f10be6226c5f28b94887f440c021800d09b210fc7f5896712ba25a482e89650be217cc4238b1f172b04c40759080887f25b44a989c1126e3aec195803f1ae90b560598043001a307c21f82d515d3272c4e6894512ee0fe44d9443f935225cc4cf894113560fe636e85e50cba3be216ac043059a02cc0068c1f229e440c8378043059a02cc0068c1f04ee16142a584d9259e145c28c8de7122e037c2bb812900c6126c24b909b0cea10d430f427793fa254c4e0865d235502ce021800d06ea0b541fc8433016600341ba82d515d210cc26c8819087e16749678de104ed20664b989251282269c55a895a84ef37dc5e2805704ee259c4ae8819141a1a94794427785460e5c63a827695d310cc57480b3939621d447c88b91342272449489b312be0a645ca80b295d3003415f8a6109b203d45748b1f192a2f962dc85b5057e23ac064889a963f16e42da82bf1ea203244234ae9801a0afc53087eb09b203d496685791bc2350440c8d3f113510ce4e8893712da27d44a9800b13810fe616a800d06ea136407a8043183e0fe43c284330b3a10fc43cc9a1159a25da21fc43f1352267c373c941134e256c5ca81a91bf110fe3c28acd0b0a34ca219c00d0a96136496785170a32379c48b80df01c6425401c85770bf604a487443f993a227d44e0842522190b563ef82d487271a9c4b440c381da35ea02bc5851a7e255a021c4330cf6003426c843f008627fc4e9916113ee270c50686a500ae0ae456c834d1c12405443c886114c2142c022885107f207dc09882e50151015e33d843f0086282c4e9843322c2003480a88791ec2261a021c67b087e10cc00684d900ae010c15c8ad9069a40541c991030056296c0dd81b118f2017c06182e907021b9c54ec79f1b5244ac3539122945313648d485768dcf27f44d789852222280a1c9c04509b20ae43a88e0914c207dc0ce839310c216742da85b90a162a7457486e7113e28a47d64ae9857220ec51488f68dcf3f543734a9d8572226c4758a29826202a4120877490c30ae453084d91c121d445148c8500ea01cc69546e78bb625f454e8974872721fc71f813114522bd42dc863f19d60a6c113404380ae453c219867b087e00341c9901500851ad615183c3062e2ba2211c97d12ea390c5064043a09a010c4d089cd222225da021d14f1d76440c0fc800d008615e489592cf0dba2c7a021d103229e010c2114605a46a3e1484d89a6884726bc4c2917d10990e4e33d843f001a4054826867b087e003480a839310ea23e445c89a1139224a44bb89b313a2257c2ee83c30caa1e143df80b30dce06ac21184388727003433d9015087e3aec33f81f9072616140214393912224dc4b689f5135e26144e0891517ca17741e18655084a160c2c38de307261ad4302481981ea408c80788468087010c4d392e112b503d6162881880872f142ee8c3b0086195450683f70d6634fc47288a510c203d44ab4c3b9a7e247a5e2c97d125e) (ReplayFast.packedGroup 6 0xb34006866f01a217d42fc85f70e9a008c1b685b50076003c1e98b26807717e42fb90af0076214444f8075113621fc55c8c8a86db172c7068c4f096e12b425d813106da193457d8de703ca0a7c1e080510e59241e166800d0cde03442fa85f90bee1d343a58023120e04c45c6807d0dee3834059856b1826193431f8a2c9827145428480a905c21e022b5cb6d1bc215aa483c5ed0bf217dc4838851113e20c443f85851b2d2ede52c8de0971b0fa457d4a2d85062112139c07900e60b1c57d4231954200420f4c68506f90346011859d001a19bc1668c7f046200641628aa1002216e4097816d02d637041bf913f03d22ec40c886db0c9610dc13984cb1ada03444f0910509ed03466b680d08a47148c60c427399fe37845b68c1284630034011866f18fe0b342ce8c2319fe28b43758b930b3610dc8748129171a16e46128bc508ea09cc74f8de11b820afc6b68c791c4e35b4118873f0f0a3062118c231159a32dc4d1423192f208c427b4b8d97862e348354a2d801a19bc6118cff059a008c5168079025e30945e28bb7081a09cc6f38de1048e36125dbc00d004628b403c812f02da16e46e68d6d059a19bc6118cff184a31fc2ce86470c962edc36d81ef0aea308463180d1228928b63378c7f178630f45e2800f145a211261ec66f18fe005c61e4c7f896e12ec3234c7993c23c1c27b4c618932385a61ec5cb1e422c7a612c16b02da346257dcafb06fd2e3638082410d46211423a803c953b0a0413e8648945b0a0c143864889af27245c684d68b3708ec35f869c8047003416680230e9617e42fa8be5026229cc47f85771bce01f4232859a91ff04c461e8a72804700343378a9d145a2a84011807b15ae07ac1f44023804600343378a2d058a00641668a9d07722f0c905812f184a136447f844d22060b1433786470c961b6c0c4819106fa0e041d18a5518c2282c70c879c98c335b488187be91ff28b454e82cd058a00343378bc3184a13640978023003230ec47f837c8a47148c4e84c3b9bc235645b6c05f1bbd008e51682c5059a00343378a9d0c221bac5c982431a1e318432484370d3a04a490581df0d4a1ae41be8c3b0702132c26c8b6d136225bc4c38a0b13ee3c94151802296db2db47138c791852148e29189de98f330a460c4b6da48636a44e885231ada442c27b4a2d801a19bc6118b6d0dea2ba43238577088e28b25b6c2cd153a00343378bc302d20f540978b6d22060ee461291a30aee0b1c039840d0c8e411c3258ae70db635b463187bf2289318e3378b9b0c3e084c387877c96db0b34006866f16da45cc7754b6d801a2db45e1459b8b36091c0a6855098c311cc37f8aa498a312d42588c2e846f08dc1be4c3da43a336261dc2c5001a33fc612801124963a544314c2599fe3c0a611c4df09c22f125b6c12f0bfe01cc2708b6c97872c7c31f8a9b0c912db60068cff0ae215dc6f0848d08ea166c5e2814b058e02cc38b4a9d801a19bc1668e37153a13645ca8b7921f22db254ec2cd1c6e00343378be5178601f437a8ad70c8e111c03b82c5198e077c0f581911b4a0dfc0948381086e19bc40b8cbf169e1d442658a9d183f274c4e1895513ee10945cf8e14953b440c74f8a9d18311c9e63189c483f73a7c0fd84eb09da10943934c199ada442c27b89de83f707ec4eb4be58bee17e42f68907113e21fc7c28830978700343378b6d00320b145508011025e0dfc47fc19111fd03ce079818502dd2db61668e37001a19bc5b68bc509be2f0c5db840d060a15dc37b81290c92166c13e849b09261cb25e2c03b007a192a5e1c56d0ae204bc58f8b99881a00f25b6ce370c0a2db43758aa9114e2e64094916515c92ede1668de7001a19bc325864700761bdc65384df048e04bc67f8de106f528d62238a34972f004c008843a972b17dc2fc843a971b2594151897c94b7274c4e18a5b12dd2db671b860510c6004c008803d16af435491c41e98c9207a40c8929f20d506be2c8907f14b2164c3f8823b035d2a3e4b08bcd12551b26364874f184a1b1c23687b3254a15ca364c751145e2a3c36487b296a30d1c6f24b1f8c96329c3234ae9896a12c43234ad78c9212e43254a618aee04c41b888490ea1296e4fb8955001624e2514d2611375243665e8376911309842a8488188d2127243cc0b30aa20b1403a48618be217cc03a48498be217cc03b4845858e2d42421cb971372308c4f7483b9c42257a412d2bd13a52066132837c902f0a7c12d826506ed1fe600c8eb88ef31ae42f78fc28eeb31443b5d03113dd1b963a0878d178625a2118c23112f118162ff812f1c6e44fc03945ff80f201ec732400d801a010c2db87dd16d90b4e05b82d28bab43ec4e543f990a22124412884b10760fe444944599112233448687f8887f220446289050ff110ee01e80390a3d10560ce8f4086eb03941a488431d690b2662692ca83670f9c93241118536078411340c5a36e2672049d29d1335010e088914f01264b5402180c50b3a06cc8a18e128367267497289d28223024c96a800d008603142dc85b50b3a06cc088917105922bf48b0875b1d450b2615b83430cea3f1c3c0850b1fcd04460068043018a16d42dc81b3056e13640888f82836719ec56c850b1ffd024e0068043018a16d42ce81b306ea2d5c3ef8093059216442c98a5924e61324521867b0f5e))) (q (q (ReplayFast.packedGroup 6 0x446432c899f198625d26b0c9850ad626ba5d5cbab1ab330348c0897d0646269a68ed1310ae12d860508e1c91371bec3eb488194aa06f403145b7960613cc507807900fa028480e836d0e120f7414488810b6e2d848b3889b139e281c69e8c3896c301e403e8d97201d226e88c86511135286e1918a1a9607028437d8a7895ab0adc1858b0306250e161c287e89103005c2fb85bb0c9d1e563ca84548b7b0c8c66845bb89be10346f845b78bda3f12050c5bb0b7a02842db8a2d0019218633585ed163d16de2de85bb014216dc80b8fad1ac2220467588610dd240ec7db88ea90c321847d648818142220254acf5115ba314a440c5bd0b76358447585bd0b7616dc80b8fad15a6464c7a8486191d615ae1918058863b0c7402c40a190c202842b591f48e0317d433987008ad700342fa87050b7616dc2b548618b6e283c0508d1d110202b4430800115aa2d844c489af13522a5460dcdd912b52d862db8a0f110221840508d1d015a000457e9119230219641978e9512b92b562db80a11a3a360c0564a959d2a4462430c861014122062db8a0f01423474430888121b928767db8a06910302842fa8ba10e0a44648c08651233219240f68a1c90c31c143ed8c1a8ad70a2414282a71e7a1a8a050c5bb0df6028400691f50fba19bc0f0c27f092905167c289f28277272c60689c8814316dc0f08ad301423bc42db813b03c22b4c05080ad028a353454a8659133e262c7db89c0814304ec2db859d0ad62d8409d85b7141e02844ec8b7f136902862b581e105720f642db813b0002283c2de85bb1542016418a8fc7014221141bb837f10c201d47e4855d1d6e1b34215888081430f64507828304f6237c6c28ad501412a8688c88b79c4e26ec3aac65f13dd15ae2db813b116d07862db813b03c202b494a856b1c2e1614722456b8276000437d85bb0fb6125413f875483c304ec2db859d116e2d842db8a0f0b762a842b581e0954325846d489a283c316dc09d88b7141e1bec6ac8059142a0afc0f09078916f273c0a2c9c5139622dc4d9413b8b6e051433486fb0bda19240f685bb0b7a2f0c3aa8b1f154245945d08a0f0b3a45fc72d875117360ae416c813b085e36144ee89831ca224d2217c42f1319396e2dd85b70b7a051433485ed163e45fc5508ba11d7110be21789d09bfb268c66bccc312f105160a28ad30b7616dc66b8dfd13e6252c4dc86651d8937f65078e2f1bfa34bc88c4e2f939e26844a28339230137f68ed8a069aeb46044e749079f0a281a2b5c01707b204c416387550ad602ca0a2c5b7141e16f42dd890722ca335c0a28d7491b7236c4b0413b808e16dc2a685bd0b763fc40c0813b0286017c0a390ad0aea45ac6fe4355870639e20a2c3d90eaa051415f81ed14ae17dc7174145941e10c41aa80a10866161472d911c8143011c2a68ff1030204ec0a18145215a02841bc4cd78ce2335a218c9cf134236a44af40a1814237f2029c38100a5102e2058430a01f01e403e8d1f0bea2f0a390c72104f61a727ffc16508d311a42bb4fd5848e2ada7e6c3db0fad3f0e836919c83cf0f740f382c106252dd614d8b749f7f01ec2398df09f4f284c50a896a8f4b0f743d244698962103471a413380be11a403981329f3706e47d34f458bda1d4272dce5b23013d060cc87509e7f280c2ef89f49e5f17dc2fc80749e531884396827b10e53c0e7c4918e9dcf05cc2b6857108da048c55492189d9b07047734b5f90d62d7c30f4eb18a864602755ceb70e593a5671386590cb617bc35c8f8b128539961a0830c9cc70a740dd82289c8b459c91f8e169c7f011c0874e379c4e44620dbc5f3036e1882713c6530cb226e270ec6fb07b21f5a70bc9df12da384626289ae9c17303488c865f137537e614e822904d61cb26efc9fd181a27d26eec34b20b136a6197918098a316dc03e844b19b243446284d9d862a46026cbc6fd0bea365c23a844d054e18fc141888f0e361a726cbc5f503f63814142888e9b0b0ca48c0489b8fae336444d85f7178535d67318d599cba460244dc7d707c23364144889a9a8317dc2fc807299af1c240f1864919ae193251ac5f7146a004a444c077026215dc25484b10c9a07bc14e872d04da2222166c5f7059934f650089f30d4e281a699ca15230134be32f8661128530f661e89ae9a570ae48d983a104ba0df268cc7d702ca38d42bb840d1bf53366383912e99af17dc2264ccd8fba39a265fc6f3153132de1ee908499170b045434c519be23aac628909298f30cac48e4c63801e004c01b4c619bba40ea61ec99b130a0eec61e4c4f808a403261ed2e91335184e3099290984b3e5421e8743199128b63378a2c8e031c047974c19889a2c7a609caa71d72070c030842c97fb07941a38cdb1afd2e36574840d163d05860068c6102c12d0e8468aae83f71c0435140f3801a03445a1807b0b7a0f6c09792511a3e1f6471b881f003217e41628a8706f20dfc26584d9070230ec0c5819107462fe4079834f089a0bac32580ab0cd607ec4e689d117fa272240fc12f07b616f403c807b103e2bec26f82b90ae230ec6f38fbe96870344006866f0fba159c7cd8a2d8de641aa483c019002211343848b4289af135c4b2489b889a1932428c76903010db61ec901c859b1c1c223864681a3003401180d10bee17e42fa82cd025e05b413942cd920e) (ReplayFast.packedGroup 6 0x11b422882fb12d511468da8e3d11a6413c3f8814f0182301a17dc983135a43c42fa8a130556202c0e68fc4851f066c0a280a1051e0bec38181550fa218f41df84310e9629ac38f84511b9d10c623987031f7e28fc2bb8de7024e2aa481b43bf88e617d422185691c0a246c32442fb814216dc0a283bf028a0bec2f7828f0336283c05092450862173457e8cd30c7a13144b98be323ce256c4a086b91f1513168c08315142a0c8c7e386188883330c4c24431828a066c17d85ef0b6e1bf433486b9181e188217dc0a10b6e051417d83bf851e066c669863d22660f7c6758fad001e161474642fb851e066c17d8a0f1ab10bee0cd81450b6e028468f86fd0fa218f417d844d17250bee2fa86fd0ce21c6c226869d054e0b360c881ee8493028481941db9a3e1bf42fa83df114d06be89b88d30aed066e0a285b70142076c0cd8f030e0611cc552917322ea15dc6f381290262018c16688568337066c8c785ff07b606bc7e641db828a16dc050828f0492076a166c5fb03e5092617883d702aa181437441db828a02840ed870308e62a948b985e90aee1d340988c8483b7076c1ed85b7141e3c746618f2a83b70284669814483371c0c0cd87d0835f04bc89f81af00e61a5442241af835e1b220cdc473154a45cc8ba8a2f0f4e08ec34f4145851e16dc050819b049202b40a2898321520afc37c918f059a04bc61d8ad2828b283c12491250336273c14789dd135a27ec2208a01140e2444468888d028a18042f287870b0a1e7c3cd858f0b4e0e6435683bf25b2076c36f87e90c6a20dc41e843d0176199c2e8831f09ea0bea166c2b9140e28044e785850b6e463c9538ad284930a3c0cd89ad140e273c2c28dbd0492028414790cb0336273c2db83db231e22240a24249851e066c4d689cf140e16148f98a008337066c44d80a1059a173421885a3051e283c2db918122320c54124807b098a2bf4606865b175631544d38b8f12812eae32d82b700f602842e68c4d1f8e45cc6728849171e3f9c06e891c971f2eac0df8de720a6495256ac0bd239d13162628c1b131113168c0832f12b225a48df8585199509265079181062a459c6269003056e3f1c1248ad51c2e0c2c8eb830c84930f7c2a0800f07a1066e44d80a1059a173421885a3051e283c2db89df135e27f45c786f90fae46046068c55098a0ce44fa893712da254c0cd91cf017a21220cdc2b719ca344c8b9824903723f1c17f819a97570adc19f9059239e1d2c68e4b8f851e26bc4ef84310b4616dc67583df18aa131449b8e1712d90b36218828f1136168c50782cd241216142db86f301421f5c1ef906b22ce31346cb81eb22e6349491f48478bf22aba166c28f0b46283c2db80a1135e1bcc90487d707be33ac166918106760cbc19c893712da254c5958b610ed910c6147889b0b46283c05089c5134210c42e6898123020cec19783391252257c4a282b7108d260662689d0908f06fc6ee91c5017a211a218c9a10de6352c4948981086238bc5958b3701ba42ba4c0c6711c5d226e2d182f1051e283c2db80a121520f5c15f86f90dd2207c097837f0322367446f45a3851e168c00089811de2283c92284cd17562e3c8b38cd912e6161444d86a524de13a491f9199083206fc3134cd9998631bc631ccc112e12e3e6b089d09303283c4c08dfc95a704bc1ed83789303168c507828f000202849228ad3171e26144b9898118de1e1c5e389570572318c8c08d851bba286a631c74b1e3217cc8ae4b8f941e0a3c2d18001248a2b4c2db80a100b20c5450a832923323f1c3dd82b91bba207c631862b0e96119473c4ad395a615ac4c289811f0a25f2569c9af1f3a26aa2d3c78719961e6c2d38399171d168e50785b70142168c66c86f30fae0f848c091190ca234643a58c230c92077c8fe45a3941e168c6fe48898cd23b122d1c0a10de61f5c1ed828f141e16dc9228f3d0ca241ac16685a315a639922d1cf7d0b4622247cecf85134d22263c385b70de602843eb83db0ca241ac1668cc318de25f45e3866112ae24f45b08f9d00ee22246df4f7d93ea197c4e04f3d941e4462762c2cd15a717b467f8aa70372308a2d1c9ab19862602147c28f0b4602848de428f8b4616dc0508ec515a62a34541828e9d8b2a3454192a895a7168c0508ad3098a40422c1c5830fed39e63a88e790aed396e12e82468b47396c2d1907b01593a5692892aa9cf304c442445a38b4627144bc85bd1345168e50785a29ccb285402c45a3a48a01645698a14888311042d14e5b8142346a56ac00f0a522b5270bc2b71c2d38760f281129c2f038473245a38b463a826c1c0ab0d192d862fc81df15ad2c0e4df842513e516de05085b7001a1c2454c489b987226ba2dbc5b7135a2c0c4e78a070b0a028444d83d91b7916de2db80a116c22c0c6c1870524d23bc46ca87d11c2e355470e8539139626844bb89c91ca3194c8094e458a72263270ecd830e0a16dc5b08b03014249a47788d951aaa1f446ac8e178bea403c38d91409b072c0c5b080a11cce1bec9348e171b0535666ac8afc9c2f16dc5b08b031de21bec6ca82891cce365c88c8c4d1efa197c4fa4d978bda406a66bc1bb05d92d862db80a107b21bec9348d951346283c66b45b7814213cc2db8b611c3a02b20a2ca07028a28025b0c4f30b6e2c0c50780a116c21bec9348d8395fa)) (q (ReplayFast.packedGroup 6 0x1c3c06086c51b2e07bc03c8e0d01ee043c0b885bb0dbe39342e948a78c32361a16cc4c50bda19bc85f8c370efa1dcc202840f17360b643a8489b9256315c4d148899b6225ec4e389b7125a186466448579386261c4f08f07199224e240fc9c1126e4b1c4e8462fa5422c5a262c5ed0cde2f1415e862f10ae131485f87731722113440f81ef15ad207e54e8ba68ee717b47da80ee898b215c2f6866f178a0af43178d130fbe1d4404e80a3098a2d3c031861f0922222440f86f50dee11343b94889857a2d641a1854f05d2229c7a783b4898b19bc2f6805f098a03bc387884b885a187a262c7df0cde17b45e282bd0ea2138436f859510ae1f747269043014e028c04e84cb0c5e2224453818321ea053c1d1889b05d60d0c425929b0989229e1a788511c7d226e2ca8183029e0b7c2a78f08898b278426289389113215c03d844c90cf01f414f486181de1bd443048578cde17b45e284dd19f9212e4b98c63130921163af87be907b17b4337861f0dee1bd47c58d13080a10ac009864b008e018c0f78b5906860adc3b4883d0a9e22cc076816d15f120f6070883c82ff03840bf883d8182043a417c71d0e1e3e2a40fc6490e5a2a740f7480b8cf62b623e4c5a112f5163e51d92230f7d160e3c6878f13cd08de16282368ad348a403142d3819e1d942978cdc835727dc4e981ab182e28220d5c46513a627dc2c782d30352068c0d589550fde274c48c88d9112a3c1c2678ed313da15a42a58939016e31f42c3858285a727dc4e984650b1e1f245588b9f0caa25544ff87ef0e8e3c1c26789ed01e615a44ce854b127232041698315071e2fdc50547ef89da13a405b858512720fcc50547c98e86177c2748a050af216148058a0a8f2b291c4f6473d81ca44b238fc1c100c51c260c48e9a8dd31d3c26d92bf05cd1b7e6d689eb0af62742367c9651db6278a364c6730ef91b0e2fa86958ce62ff2333cae908f110a60b585c480071fbc41784cd1dda13dc6a480030851172e3a6874f082d17162e2801b0b9518f63d7849b0b2d18d62df85168b9b18642e684ea8c33133c26689d48bd31e2461c45cd9b5a15ec4f545b7853e09ec13f83768b4f023c03e82811d6e1ca2047c4af011d168e26789ec8b1f14dc4e945698ad23f740064569868e15a406889b1069a25bc4c382a313a60d4449c8f55133915a61a683510aa327b44b789391db6274a27ac73d13a513162798e4d14d911be2f786c30c4a07040dc903d091a018a234c9a30a4e2682232c9d31d0627da228cb03139d10ee19089348863070431043a99af614a454a43718cda3e2a1b3c6ad0d5e1fea1afc3d70fa90bee009800f0022212a154c941067a2492124c7090fa1076e20c86510c4d06be2f68b1a83371bec883418f979a2492050c4cd0f29006e050801b197e00320aac013183105163398c368267475493e40ad881a1132015c00f1c6a37c4007813308f1006e00d89cf015a281c2c2802b19c102b6050903301422a0c00d80ad0b6e02848c7843b15190206747835e8057006c2db8145010200ac6718f02805702040a280ad0056066a040c145003602b42db818f1e061c0c2398af502aa2a94094813106e6020442b418f803627cc0c78a008337006c05684d90b6e02840d7918e831f006c4e78907028b006c2db80a10fb63a5200dc0ad09b202840a281db00361f246ca818f0336092455191951a010a3e367872c849302843e48d9509b210c414785cd00f616dc2588445095637c42b68577209646c46f38bad024e2d3c3968627053e086c108830e8337006c05080ad028a1f246ca818f03b61364218828f04922a8c072819a84931f246ca84d908620a3c03d84b104910a3e03d84d90896314423282a8831f02840568145051e006e0a280a110ce051400d8ce3015a006c0ed8145005700ac26c80a114c2032423782fa81df17b4334864680370514056801b0e0611cc57a8155154a04a4098837300ee02065548a4c80571be46ca401b828a1be405680a109b20d9c28b8aa3028a01ec040802b01de041c085852103b636543e8801b058a1d440c782eb1a65006e03b911308de0ea42bb84c700350d9e0ed8145015a136405084b9096211146ca857706e20d9c17d8e670ea2063c50b9180810302b426c81db014233c40a2807b0b6e112c3838a3501020bee2db80a100ee29cc6f382471b7e2edc2a8428f8f92462c6ca42499f6237c20edc0a1150605120cdc553256105160ed8145014216dc05684d9051e066c7c4824919a5076e0a280a10b6e02b426c828f03363e2468f85f503b618f473391b51a65092631e81692575066e1248145814216dc05684d9051e066c21d8d950faa11442e6870f05f603b45518b5f015a02842db84d9051e0bec0768519087611440a2819b1cce26042a98e171c6e207466842fb815a02842db84d9051e399c17d80a1015a16dc26c828f087605143ea8d9508a2066c733870f0b9a2d7c57e91190ca64adc4fa4451814202b42db84d9051e432c21dc4d902d205942348aa285f72b9c0718d84851f003c5cb419b815a13642db80a111fe066c0a28b97035f04bc40f80191c69066e1ed9147002610ea0a2c0a1151902b6050814503360a3c05686fd0fa20efc0a2819b01420a3c0568999139e16dc4d68a1d0bea26b40ed89831a3e463c0b2815f0c7a1bf44cc89dd035e) (ReplayFast.packedGroup 6 0xd0c2978387136225cc00d8765019e33744d243878a5e027c62b43858bea33fa190c9a713c632c44be42dd823a0d341a187990f6a0a4a08ec09f199a2fdc16e8505023a20f485285a1134a229c4c8411d8046027c6668bf70a0a1dcc190811d22060b644d88a0b0f42267208ec773064219bc04f8bf7004614147ab82dd205e4bbc50a89f5138205c4501811d133626bc290821519e5047646a89150b5216ac29086e3146204742784361870e0e1208ec815126e266c5d188d51122450c2aa8521015e02d408e84e90e8e3c5c1178360942b14143b98321013e008c570432189b219bc19048a7813e33023b9cbf7199a0b74885809f0a0a1dcc2d290a48ee72fdc66682dd2216027c6f4850585ba2fdc6668f57013e008c0798e4d0a0a40fc3b9879b107b282c2d089ea8ee70b642d0817e85bb19bc7ab8521013e20f416e89a1138a40bc62b892885bb19bc04f8f57199a20f429082dd1362278481787728a0b19bc5c985f50a0a33fa16ec023013e3d5c5fb883d0a420b744eb8ef101e63a1c7a442dd8cde008c04f8f5717ee20f445387850a4240bc16e8a15084a269c62b892e942b267c62b892685bb40bc27484f10e72133c05587c107720b7470982b715f235fc5fc8c7117762d0a16ec3b9057203cc17482eb021e0e846bf82dd0389229e29089af13be40bc62b8936907b008c5fb809f107a27440b88bdc907b13cc0118ccd107a1d743378023013e3d5c29088a715c22e4c21b8a1519823a844d04a159326262c564898c914f19bc3c2809f00462fdc3cf83811eae148450a82b905d202ac06080bd17ca285c61a88a6942f2e4c3758d0f17322efa50ac4f30a9e3d5a16ec5f903d6336c16e46378c6e24da46bc75d09fd1dce62b89388c6f26bc50a89848a1717e46a08f2f00ee41aa113ce3b1415027e113834317ee333415b866f16b215e401186df0a16152c444877317fa427c31b809f215d22263a584df184607ac74d47738dbe03cc15b834316b24a2c083830f15f21dcc0f68e228ee71b7c07982b7068615e41878af903da2fa42b8450b844e0d0c5fb86df01e6333415b866f16b215e40118c3311ae18dc44487730a1616e46c0830e911315e41138343056e2fdc36f80f31866235c2b84099955e02645a14773856e0d0c7068be917f22be40f592b9002e380231bd09f0ae215d428584b30851089e011866f0ee60d345fb8a1d0dbe13640798227189a0c865c984491111089e3b9834d17ee19bc50e8a170dbe03cc92f82ab1d7e067c2629015008a15e449b89af14160c843af8acd0f7e167436d8b6917ee19bc11390290c9a0a6c5f2844b1f4618da50ec773069a2fdc75f86df01e6497c50b8a1d146b282c8858b28943b1dcc75f834d17ee1b7c079925f033e161439389d2942f31bc4c24a159416442c8208acc9303282c2c289d2920f167465f48ff930a27ac16989de90a717dc2028fbc8ee715e426082930fbe4222260c57900361f7442986de87f71dcc14982010a422fdc18a802303d24b54337902f07f6269c4d0890713490fee1fd892111fe24e21fdc1d3079f25dc1fd89d283a7131426089ed118221f44bd89e3120226444a489b70ebe0aac331842509d22c5c0e783cf1dca3c5c0e98f368983133c0bd84c10b42174a260c46509d10a4e3b9802309821b7c81f88d3052626c4660879b133a1a9416c85f50dd633fc34e8243219d0a4e36f80230cde40bc1498925134e26844d2853b120f133c621899e852719bc8178293124223fe658892c852719bc8178df70dbe008c0bd829312ee1f2429d85d285270a4c1fdccb1138d0a4e1e1817b0a7632c456689e312921764480887d118205ec4db84c31f422d8c14983fa91a726bc4c28a0b196227aa260c66f00461dcc81788af09b203cc4449103189a245444888d5126e254c4d7898513a2282c4fa899b1e7e14ec19081cf0ebe0aac3a4862f079e3c5c0e98a31138205c42608f38911319bc5c985f51c1233f401e48579d7613a23b9c77301e6008c0f4903f1c9a222442b89e1159a25e242bc0230ee603cc0f48889207e234c589897712fa261442b897491a7008c50589d308ca0bf2453c9c91a4e2732444c9af134e26844d1899f10af109417e41e985721f7c7b183a50f5e290c8ea814103d11dce3b985bb25aa207c39f8727099a3bc23b9c0230ee60d3c5fb8857107a282a42bcef1228613145854773804619bc2a782011de213143b984371726440c5858c1e8ee713143b98e03161620f62329100905f275c4a389b51dfa3f2a40fcf07003616ea3b9c9c1126e261466489de8d8b10947a4461986fa0ddc0b28fe881ef11345c8807d01ed16ee45386191389131678292a1244510be721898485b33864505417f93c627ac35389e682e3270421289f482ab177c7e5410f92f60f0c4d240f78dea099a011c023037219bc00c85ed154d008e2f6866f098a008c5ac8343056e2ff407b8e971b2e1124202844703da153c023861f02aa05fc5a740f785b21314387883c804713140878449098a043c2028cf505b217b4337861f0e1e365c0f786a50fbe1f7421b80f71eae0d3c70681710046215c2178985103e277a217d001085d05c674f8d6d10ae22244d1897919622752087c5ed0cde03bc417877281ef0b6433784c50a9e1ddc74f87dd0fbe005c2f68cf50c3e1dcc0238b4f0d9a)))) (q (q (ReplayFast.packedGroup 6 0xaa5b4c26b038901d6336807483bf17d4247902d03bd2d7e2d089c296af27dc2d089e2963f3c8432780770c7d2c6e27084df00e52bf62a9851880ef05b46af40758bda4162039c07300ee01d401541df8d16191a01ecb1b0dd619c401e87290bea3fe434d403d8ce21bac2fa87e10d761a7434d889f0c8e2ba40ef840d007a2bf4030891b058e1d44867844c95fb19c43f086bb0bea1bac34e869b113e191c0ef8ba115d200ac58f81cd14ee261c50489b1064600a40318afd144e267258fc40d007a17d402f805d023e40b448d8c230b26324c2b882c71b812c6e35c89f714121f0c4e14adf8dd6017c35e872d09122182091c1230ae929de0f28671113d23de37b86f5005523ae2d689ea913f17d47ba48938f6a393472b487f9256251c4da89c50016275a430c5f5177d216e5038f43141120c62be8fd890430d0475a48118a4246023f2c6cb16791856004861519c91f164d8801b1349030e70e80c303ca288c54d8169061e112487247c38cbe2b9a007c5c10b7e003a2e4cd8d0cf238742f68bfd057e1c3c3a68f590582262433c86210c3e06f42028407207a288c00689ab1352269436e875b0b4229da17cc03100660be445442798f7a09e43e0452987be00aa248d18b0fa612ec3ea440380fa0fa21fcc425124d0ea61a182e882671f7c09942618fca187a099c26101e604ca130c3a50f5e1ec424d82fb057200541308e2d00c63e3404d905e84c301740a5805a82670e943d787b109360bec15c885b04c2018c099814b0316016a1c5c3b906c71f1439a87c285f70ae41d287af0f622b0c57986d7028247540dc8c2a85bb26d449389b306c625d20d9c17b194500de2d08f5e802719845bb400f801e314c013918f0cb600da008c6c10bde3bd2007c027231e23ac0fc8b1f0026004400781b3112636a41d441b3804e463c4758b1f1985014e1d29274806f2c7c88c402b804e463c58f8b1a804f493c0088013001e227c015866f001a100c01b883111ee009c78e87630cf6314c475805310fe1f7c0d985791ec6231c41041b3899e2c7c6214053899e014a015c0110026003c47580271e3a00ac3ef87dd19d642e46f58cb11022003406882dd241a2ee2015c1b30056100c0098011001e00dc418889f084a133c58f871d1ea21df41a8838b1dbd00ae0088013001e009c78e803d0a52006c00680d1217219345c9864b18c245c43af86db0e962b7c01541b3802600440078037106223ac0138f1d18a60c7c0d9881100360034068885110423d447878d288367004c008800f006e06cc4184053884a2c7c2c084e8806f0044009800f004e3c7401e803710c219d447b80531ea23acc248878305f60fe42f28c530cba141436d8ef887f3009c0098011001e1f741fc44918022004c007889f007a2184006840300a63d4433a8037004e3acc2488ceb0b02133c58f8c5a892319d43ef86cb0b9210b424880610a191726313877d05be1eba029c0110026003c01e8861001a100c44f80530af2160443f87df25ad014e0088013001e227c01e8861001a100c26780271e3a19d44758b1f0b9221fc3ef86cb09d21064313819d00a61eba2e4c0110026003c01e8861001a100c3c48bc711d506ce44f84cf163e35a201dc66f1725009e4758d7b0a522ae47a880130022003c44f8027217200ec3ef8c9519d500ee0088013001e227c01381b3068e35ec2948ab91ea22d7c76f80b711d60cb401d901716ae00340088013001e227c6298d7b0a522ae47a8803d249e213c77f8675182617248d04b5798a63d4476f80110026003c44f80b7007a2184418884f249d00ee0088013001e227c0138b5f1dbe35ec2948ab91ea200f45b4866f16ae1d3401d831307ce2f3c2bc8f6296d30044009800f113e2da405b8b1f18692da600684030022004c00790c0804f35ec2948ab91ea223ac5af8edf0026004400787dd20b6009c7aa882096bf004c008800f069206cc00d8a2d0fba100c47b8efb249e227c80b83d18b3e22aa0d9c0130022003c1e882bf03652d0e18b8ffc963f0044009800f113e14dc9274b1b91d6004c008800f2302330c19c832f0752224a401c6cb10052bf602e823b20a12b9e2a1911885270a4c569c34d02392b26469800d01a24b2c7d588d301a24b2c149800c95470d446c546378c6e277a54ac2b720b129b60b88e9913d5141624a850504cd037e07180df046200e23abc6470e961d5c5ca4a4d92ba2c942a5892714c2006c5264a6b98fe2c7c0b5851a94c3270c4ae8927200a0344526cedb136d214608e809f06860fea0afc34f056e32bc75a815f10a128fe33982b71656309c5fe4a3b974a279a50ec5ed1f6a3a5a061ca230892079433685ed15ae38748138bc505822ec481280c2942f261c4f089d306c624e250ac3471b552246028814d0bf62242453c051029a17ec3128891892e101c6e88062902b240400d89188ee71e243b947a18b4a167c3b9c987003625ea392ce97089217b43358c890312084c60943878f3204741a68343070e167465f82928a0b1324030829e870f0b7404f8505070e26c40bd85d30a8a270a1c3c387013e008c00d87dd0e4a27544f18f651a4e279a392c66f013e34b429086f30fba367c3528eae870f0e1c282c11d069e0b7449c866f1a5a008c4978799013e349c392893305722d745c98a65081e44d21c3c2dd023a) (q (ReplayFast.packedGroup 6 0x26544c58a0d1319039e0e987df0ef614843be87ad148605043698a590b4e1aec028857902163a0416380e70e760a2c3888a5b25ba170c303845b054a2634005892285171f7c0858e8118bd039e3d686bb0da6014452181410fbe1df408582c71d02074c3bd828b0a9d00e6073803892d33a44756875d151d0bfe74592dc85171b4c52c85a70d7615e435287df0e220a2a163c2bf06f20f541be83c105fe23dc0cc8648851714842e192e7028f0a2c30382c7028d181e4a0893b127e3c6c48e45c3949a26ca0a3c14708b50b1e3a185df058e273222dc963123e0f962d08ba2828f198c6a9410b83a61f7c3be87ad1486051c0a086d314b2169c35d857902160d4a163c2c712d224ec0aa895c858f3b245e6893302aa249a145c3e513a5042e3bd85210efa152c085845b0e9a1d3c14590f9058e3ef40398447092a1b6c37988f71c9a35b42e1816f077220942c187c688b7116c00c85f70ea2103c7de445b88b6181c3a585f918ca01ca303c75109c63ef2145c74d198a116c74d8647051602320e9c7df0ef61df418a87ad0da629642d386bb14861a941a181330e3a208c61981d28643423c4cb879713cd074e290857910a2074c66c82a123aa0674190899d0556261a190c8431aae181c19041d38b460dac26789a503a624b22d1c5a313a533668a78d5722e21d22669c78d2305299e7b789e28f5b1f7c3d687af029a299c935806294cf1f7c0a6806109261434539871d075d169e3ef86750d96169c3be87ad0f5e05341328063092e124c533821b0a19169e36586750fbe1eb46ff924c811f023c2d38620929f253c353894a87f30fe449448a78576229a30bc34b0c2d18f631e87b0950f33ec67c8d65005509a64b08e6b0b4a006c4b74011802209a20c9c193150d332e6638bc4835f11240d7489982f62262664c0190be648ca130c42b0c49037606e843504c201ca657c16d0b89328e1d68af2852319e461b420d83ae083477c82910db612542df8a98992739344554c858f5a3a943d745a78b4e098c14f4c7b8bda33b2631cbc514ad318614f872c98a70aec15e807298a31be40154c45818230ee1a082e88daf006c2cb446f85f61b047ad8ac30012053423740bf817e01ca218c6d7086130e65d9850c98671c442a74c278bda3ae450e8c13088e45fa611c5ed178a136c9194c1f8b42271a60dc5211a6210f44d94c19897617125edc94512ee491c68b4b91938e27144e58a4713652cce33a90be9523168464c4a5d869a36aa38fc71f05cd29265e28750914f0ae415e903d080e01ca43cc5ef0d723a72134c5ef0d822b0c3d6814d00c609a44538a5c8d8f19cc80a40118d8e1eb454884970021152643c80b3032e14ce163807288b711345c88b32821314cc22d8a4916a20d1449c834714120c544fb89c30a9204225a8c1e50ce235fc84f816919b62f6c85785f90c9a03ac06e8b91008a37e40e48224949314cc22d81e50ce20cfc5958e47023a336c50490af01d603744f089391a9626c2299c1e50ce217dc299833f056e336c72345338ce207942fb864b089227844e189f712de26c42998a090a623062299c67103ca17dc32488f713ee14cc1ea899d14ee40e450582d9149114ce4d8896f0ce207942fb864b089227844e1864911ee303c49c853318322d4481c8c44983343845044c0f868a42d23fccad70c963a6c8bf87f88ff71bbc378802a8fe7195c3fd87f31f71301e5e28f44880701ec2014bf785720df25f2c6df0f352f7626789d097a71d2c34e84b50d41147637f8dda81eb0ae407a8bd30bea1d445e283a704860e4417483430a3903d615c807d04820ddc1468bdd05da2f8c07a8751038a2da42fd80611c9603cc23b4be38e96136c26c848f8d3a1a8c247847697bb0ae41c880b297a70ae45ee8bd305cd2f7615c83430a3a1a1412182ed178a1d442fd8073246e026c1bc8bdd005621ac03b4bdd80f60fa42df8cfb12271ddc28c451d86ee0df45cb8165122600ac2df870319f61ddc28c851d0e9612c43514bd38d0a0ba41c8837c978b137426d807297771f443e98d5102da00aa27ec4f709fa167c6f94bb987a63fca5dbcbc713610fae03d83ea975b15ec4f64bab85a627b251eca3d213d2e9e658897694e703cc2ca87df14e52e8e62b895a972f0df41bb816507d129ce07985790b2a04cc53983cf0cf62e5c62f4b99934625cc7d98924972f03cc1f98594879f40e43888b97079e26825cbc7111f5e40e45cb895b134a3b6c4924b9797462e5c6588acd0e7e2e625d1c97b12ae3b6449046cf8d9e24ba543c4e3150d2e664b18bcd12592e5e4f684cf22292e561ed83d900552b962e0802a94e703cc2ca8a73138e16842cf89d30e222712539c59d01e6165453987d10faa0a341ed8a83005529ce07985950266393453989ed12de3ebc76d893894e703cc2ca81330af21684517ce4d12c626dc29b8a2f1df6363449691d916ad28be4db8537134a043c1f9892d016e378c1c087af0d9631ec190417382e629cc0394779872e0bda2e6c5bb1d3e17349244499856e0d0c7f3807902d207c45fc41079f8e0adc8c3841b1fce041c5e9441b8bda2e6c31084991f8102be267853f02b613a421080b5015e106a38bc4df15c90e9e12183a689c317bc67186b90ef2166c34d869d005643a476384e114e628bc0a58716971f33845034b77a336) (ReplayFast.packedGroup 6 0x2c45ab83c1079a1f244c343cd879a16844b743cd808619ec2ee84250cde453c16a85a705460f344aa878f0e910f361518f2503ae2bb49094057929225ec4f289ed134a015c4b142d58782010c337867b0e8e16ec38885a3079a116c16a83f3099e25ec0eb8d1713490fce16a80430cde0f0422d85bb0e2219ec4d085a30e8e2f6a16ac0430cde0f041f985a7079e19ec2dd87110b461ce432887df1df60b540858343026620240ce8db5138e13d64d0803713190b561e0804307e6169c1e7867b079a1d0c32881a91562010c33d83c10fbe16ec77d82d50e22168c39c89c709af26841658ebb0b4205ec8f18f630af2174a22dc9e5099e272a1f9c9b7099e26ca1e7c9e3099e27221e6c949099e251216ac929099e24b209bd21113a502c6021866f0cf6169c0588711229e04dc4b2894b12fa269c4f788e313ed04de021866f01621c4409b82d192fe26a44ff80430cde0f0465889e4826f010c33d866f01621c440d282d1026e250480c8d3a826f02c438882d1008619ec33781a505aa261c09b80430cf60f044bd87df1ec615e46b38e2085ab010c33d8e0f0cde02c4388914f0b4e0b54232921285ab0a8c1e18a6f0782010c33d8b8512910b461e0896f12c6255c658895a834b25744a1899f12ea26ec4e1805785460c6402b413792e6255c49e8e5512e102c6021866f078216ec924804305aa03e4337867b0b4e04dc45a8871137225744a188f5133e25d44dd82a3063234ec21381a9034a39fc16880b10fe504de0218e9f0cde169c8c287df026e3d8c2bc8e9f07821b1209bc0430cde19ec2d38f79026e0ecc1e492911156236c4d143c993264a344f741ad835a275a1d9c3b3137104de09b89c88783010c1b5c66f00190b56021867b06a61f7c306419793da2524496899112f60f244f2413792be268416a89448217258c267895e81cf21fc4b040438fbe1dec3be810b0f5a039c8448f630d76169c02181370a960d240cb896f13ee26744d88e5512a9065e2d387df0922051c0cb86db0de6355c87988430c2504de2a785a70e2231b2021c7df0ef6042c3d680e721123d8c35d86a50b4e1ed4021854b200a4b9c3038137124a256c4d08edd131104de303866317da0b544af404380861f7c3be831501ce1ec41c0908902161eb435d85a70dca1ed47b186a51c360d2417f8d6d06d604dc1d9c95d1316250c72a899e86d70f3c2ef8139132d04de09b8fcb0e4d0b5672a898c80871ed43ef877b02161eb452180e70f6204fc8448f630da21aec2d384c51d0239dc93687b50a9e181c16a8201008613642ba8571096611e42dc85f717190b5616a892512b6002c4d042d5877a25644c68edb124506b64b081ad128d08064d283bd132106b6739898e826f2c2c4a3410b826e132c3d68a430fbe039c3d88f631fde042c26286bb07e6422409f83810da206b42d182010782155c4d289631bc624b2100c7df01ce3d8c84487ad14861ec47f7810b098a04dc35d86d1027e132c0d691710b461ce43e040a9815201ca0e9c3cd1a8106b602185750ae212cc23c85f71ab504de3d687df01ce1ec47b18fef0216131435d917107e6422478783810b4e04dc0d6875f25820f3c26b85df135624cc7b589cc835b25cc0d68970826f13d44b7410b8fbe039c8448f631fde1eb435d87b50e22207c00d83210fbe124478785a705a9039e3d686d30fbe039c389810b0e221f4c3e8819704fe171414f8a731fde1242085c7ad0da629643ef836b021629cc7f783f30765042e2d387ad0d761b4c52c836b01ce014409b810b03a6080487f8d570b76116c4f68fe31409116e6ab85bb0b061d22100c2a10b6e3c3a085c10b026f1eb435d86d314b20dac72685bb01ce1c4c52181410af21f7c734820110a23a7c14f827f04fa09ec54e864d16aa176c3a5874d0bee142c21b832118ca116c39d84f7026d116e4b48748879f3bcc4b2436b8fbe1dec2a581d30f5a1b4c52c85790aa2116c1b583ce88b71f7c3bd854b03a61df407387ad0da60a7c1a9807d00f209fc0858b271e5e2a721b5c5790781039e3d686d314b2169c2bc87df0efa1dec29081d301ce0fcc539834706d60ecc1e783c112de274c2d184650fdd0f063ef85a1145e271a1d9c5bb1c9a35b44498a1686d71eb435d86d314b2169c0738a730642074c3ef877d068e3c3c3da871106d6207c16ac147032e1bcc6ab90f30e91065e3e9816d0fa1051e01585c50df62a62073c7df028e0dac38880e703a61dec290877d0f5a1b4c35d805114861a942a78349092a1bec01587110b4e1c3452c87df032e272c96889c8832f43cc3da881f0af2065c3ea83db05aa13a45de8902832f16740b6819705a90dae6ea8a8285ab43cc41783b311564a420cbc14116aa0de40cb8246828f1eb435d85a701ce074c3ef877b0a421b4c52c85790d4a042c8a78843028e152c2dd8e4d104a1c341b5858308b60a8c1e083c305a9116e7fa897e8783355c3e38e3109d21094514414786a61df2085c7ad0d76169c0e987df0ef61b4c521814114b201442bc86a51d02042c8b18a5a8217148408584cb0e8e168c14583c10c0e051c96f89ba87830afc1bc837d14ae06641e0410b8a42296c08582bf06f20ee414585c30b42116a2e1c9e5136e28344e3445b88b6272c66989cc88b72984506845b058f2f34498428b8d9e2722085d2dd000e))) (q (q (ReplayFast.packedGroup 6 0x44cc2d6891f124a0cbc66889288b5b16b47888c5512b516b64af89a1065e2a0c2d642d7978a0394962828b01da136c26e874f126a273c4b582d713322cfc4d642d780360bc41eb8ba905ad16de4e88789138d009e4f5859f13bd003e00790ef004d16c66fb892512820c944b945ad93a246444c64127824e01ca0cfc19f1c06266a2d3d13f21a62a92299cadb058b0b14299458381ba3f9a2abc0e50692011c307815f225915463358e81200e19ac2f68823184e3a9c3fc441d8032112450e4375869203941ba874f16e22f121bac3490a963af4512844b083a05b42a8874d06e91076638841c8aa3152c512844b1d7a05b41ba8a9b05820b0c58f450b97862b5c63f8309218d135e19b8ec0883b3c8428a8bb087cf05b45e14133826624844ab832d12e50b263d0897883c70d447ee40d185920d4400686730036034426b81e30a16107459b83e70e9a35fa0f1c67300fa078c814864d0bee1b1c226450b8036034400682c900160f2436391451ada384c626910a89af0b24006801b01a2002c1e486db0dee23dc20e84d70a0713642a580e310ed135e6b6858f228910761a886730036079416a80e1181e28f45f48ffe839319cc1a38c8b008a10745da82630391130632482170e610b2622d800b00360344164445b95a6003202bc2bb00ad10561a38fdc87f311246fd43f38b4a175a1e4c3c90036002c88143e593561e344d843c980160a521e0c3510d9109263ea8b2f04920ece1ed802a852b387c14a8a0283eb0a240fa43318cea34b2145c28b178a1d3c1a483311706011a198c54b09ba0d2439e41378cf204da18dcdad178d0a2e14584d90996002c18d86df207e0cc44d08bc713a10cc6005831b0dbe35dc005831b0dbe40fc5e3818e86371b7c48f896312be25bc29d83e485bb3aec5e684e907f224ba16bc37f20ca0dda16ac74f0e961a5215ec2bd124a31e448f42bd857a0cc41968940857b256c19b893a8517002c5e284d905161f741689133228e0b542818b5d05790b563bd8fd70efd0b462df8a80852b1e4c4f5418f831e2682145c2950b7e0a2a15ec6df064248fc61e4295852a0a2a14cc9a1124a31244ad42958b8247d4015423f978a08fc5f1428b8fba1f520fec7030e0a00aa0f4d133089630ba0d6cdef247d01065e28673121601020d2cbad13a5065e33c900d069a2a5209bc5f3159d04ce0fe831b12b5039e33c9015189d02c606582d680af0adc15e8f211f79010e4d8875d1345007e2fa888f0dfa348c0b685c509222f6425b8c2e8017002c1e080430cde015c388801f0266274c4e389cb1342263460f878f0eb62c8200fc7df003e015c77d871100160f04021866f0cf6169c4e389d31252257c8b184d680af002c1e080430cde2e4200fc057003e002c021867b0b4e1f7c4e489b3128a25dc4d085dd1f2a27143888c971076274a00fc01f00af010c337800b1395007e00f81330016010c33d85a7139226cc4a289771252263492385dd0ec60c947ca8b17138a1c4409b401f8016010c337867b0ca2007c4d98945139624a44af8299248e0cc465a401f8016169c4e4400b85aa010c337867b0b4e002c00f80570162039c14584c11d76065a073c00b00861f7c0cd80e70c762a0c29440e780161f7c02b801f0e220b54021866f0cf6169c2ce854f16460b4407340b180ae007c0058711008619bc33d85a70fbe07a475d854f01ce1dfc1a9835f0b3a1dd202bc00b0e22010c33d85a70fbe06940f480570162167431d8a8307b6051a0d2c01f00161c4416a80430cde19ec2d387df034a0b7414a81ac85bb0f04021866f0b4e1f7c2ed8d57104e1aec3768bc90d350a5694882950db61f442ce8f7a852b194451b428b8e22010c337867b0ca2169c058859d15322d7436d8d57035a28dc94841a5803e002c38882d5008619bc33d85a70982069474f819798860f2200fc00b0e22010c337867b0b4e250c4cf89bb136a1d8400f819713160ecc0d288c712e906963ef8b1521120d3c38883c1008619ec15b819b0f560a7c64284930e5e1be40a38f0d1c2d065e0218711136a0f044db867b0b4e1f7c0f4859f0162015e1af8349057e0f5c186816b2141007e02185a700161c441e089b70cf6249c00f81e91db6257200fc043136a0f044db82d50cf6169c3ef83b30a9e167c59182dc80170f04005899f136e007c4938ebb16be226200fc0f900860f0400589b713861e3c33789bb0b4e26e44cf88f50cf6250c43882d50ca21f7c5af857b00ae07a40d2895d1df606a44da8e9f09d216c47748427003e02ec715401f865620dc41c87e90fea0a5400f4057933e26ec3ad8f5f1315002e1e087df001604cc02b828b13da08047298197192e0bfe58589d4832f0f0409980430cde279433d8949084a065c1a1841510110a2e00583cd00af169c4d389f70b4e04cc4c983c113c6010c33789ef0eb600da005c3c10b4e1f7c02b82ff1df60a2c3ef805705fe3bec1e080430cf60f344a48963001624b21e6c57b1acd0bfe1e080430cde19ec32885a7079a0bfc4b789f712aa27fc2328c90879b278c4a489e51ee6258a17fc0430cde0b541e085a70fbe0bfc7b18e9f1c9a15e48948e9f18850bfe021866f05aa19ec2d381ad0b5a0bfc7bd89671352253472a899485a33dec3b54057808619bc16880430cf6169c37385a7008619ec33783c100ae) (ReplayFast.packedGroup 6 0x93c3528829185e2f1428d86d30a3e01dc8c4879903da18e431f850f095a0b6439487e10e2620bc1c9424f905230bc5e2851b0da6147c03b879910861dd44a787b10a16193c127866f0a1e1f8c69e46d3985e03ac18485f70c9d146e4148843231230bc5e286a50f32212469e87130cde0e4c1fc86470c9a0e3c09280eb1d121b4c0f6851b102e1ddc39548498f3220a44218775129e437c3d848438ce20794326483b8f621e6442148379eda34f2414c7990de60b6441b8d3d11ee20a43e480ed0f62462441d83931656210e4a787751ed920ee3d88799106e34f42a18da8906f1e6437982d90e260e4c8c4882f992a1f1a414c7990de60b6436d8ca8904b253c3ba8b6a8a5b46243cc8d3d0a5a208637a87990eea0cec1978b6110f61dac1c985f70eda2caa40fc3d504e51fd647b863f0c9914b629691808f5b2f1c2be817e8eab389c3aa477f8b7216d401544af8e5612bc385438f871e0d6c1908fbb0f8d1a9e4f786a713f103de35285ed001603dc217871303a60b64149c75d000d074e33787dd196e1bcc65f8af10e520f7c2568a2c81ef13cc00582f10eca03dc3ee8293000d03de2f6877f0ed617dc1ad866f104639a45928007021a03dc3798cbf15e2124432681d30c7d1dfe2f6800b085e366c8c443cf8e920ab405742058ece1e643bf8205085e1eb46fa89a70fba003416c8cb102fd08163fa877f069200341028349079d08163cc82d921fa3d0c6e5859d14ce0ee410247ad929e1e644f7842f03ae1eb23fac9ef01f21e643b1875b16321fd23d6c9ef01f21e6469e881f16321d8c3d6481f8f3234f43bf89ef13e2003440f8df50fba0b645ab8c98903f27bc3cc8d3d13e2210c60587f5879e0b623d6c9ef1aae03e41a8834916320d3c4d38843143e0e4c36d90fd05ea1f74652477f8a42152c00687ac879f1f7400683cf13de1dfc290854b12061f2463387b08fe7006c006843501e603443f7c00704191f8e7b682d88fbf112422580ed046203aa2d9c3450b65037e224844b01bd16ce0728a3d213e112409241578b66055a3e4c9db0d4e275a3e3c9cd0d4e27223d8c9bd0d4e26e23d6c90323091e8606589df235e33723bac775062a1e844a989af06720c7c1958d3d085e25b408e89fd008e27044e8800d0f5a1f7416c815f1c9e45423d6c9d1192e277c01388aa8f431dd418a894f0f42269c19c831f065634f42178393023a27bc0238843137200341e787ad0efe325c29089d71206319a3d6c9ef1aae1f7487e815f146e275a3d0c94f0eea0c5435389ab06720c7c1958d3d085e0e4c08e89f91956011c4de87a10772273435389f9001a05fc3d687dd05b2057c58089da8f5b325c1e889da8f4327e46ab8bf9058607345f789da8eeb1dd44a7876b066e46221c9c39312c91dd64a98937066e26ba3b5c9330d4e24ba3a1c3270fc51cf639e816300291cf69318163002d1c9e66d830a8b5f16bc1e387c0839328fc0e440c3868e030a37bc4b3195d083610689590dee2624005899b0e0a2f1a106c20d00160e1c4cd471386860472386c18903851bde005925e8aaf152c2ab420d801a26444c6870d0cea08344c585370e2642fc3ee899d0b421bda389c98d001a2644005899b0b021c4a106c98d001a26442bd820d00161c4c4cd420d8e7a26744c5898d0a6e00344c8899512e21c3433a87dd1d7e208c49f85b112461c9c32e803f0dee16745ae89970bca083239ec98912e2003465889908e4f25c4491898b131a14fc4ca8763001a2644267898f239a33ba390c7dd1fdd1c4e382923e8e2319ec84b470d801a35ba369c98b0bda264c2fa89970d4e0c8451c8959070e1f0c4cc43218da60c82382c99b033e006c6f746f7899e15ec274800b13360e1c4c58425132619d488f902f1246315c4c440bb804a20a405d46e98cc24462373c5ab161d1b9660689928da7006c8b846cf981a2652364c5f70bf248da08fc11f0151115e229845709d11b1e3ec87d28aaf0dd42ab45238f6a148a13bc7b504ed1b162d288d6877f1bac1df4695a276368a045c08b175518be178862e8c27006442943fb95a60fea307cc53257104de00c81368c1b1364444428185021c82160c2c1170509ce09582728c0f0adc62245c78dd6218221acad310a10b5e15f8bb885870adc41041358dfa3162092c2c1026901ce0928072823f047c039412b825601ca075c0eb00e502f605e8072826304c403940a5814a01ca053c0a700e5027604e80728137026c0394135858601ca051c0a300e5005e00b8134802b005409a40f1802a03c2063c2b7018e0b5c2e085bf0c7e10d216bc2b7018e0b5c2d68435861a31c421a8ce48b8726646608a068b5b0f7c31f42d7818e0b5c075884919c9137649b89531812270216bc18100f64b1415b80c70a32431c7f38ebf0aa5060615b80c71042039447d83df07ba42c428790c70b8e07c456a8072818f1d2c3a784dd178a136c16b830f061a079c95f83d72266143c06386e90b5a2a0c8aa40c7978a1d3c16b830f061a170c1ef84dd03ba0a2c06381811c7e006c30389e9139e25ac76d89348c0f37b415e91808b871d3c16b830d09ba0c3c5e2913309b64afc3a5805f0b5b2a9c21686250e360b4216bcbc509ba1d3c00d80ed05ae0f5c46f819120ce369216bc2d7178a039496280ed09ba039477085ad217a1f5a2d6cbc50772)) (q (ReplayFast.packedGroup 6 0x371c4e240e981d2047a13ac2c50ea106ae7268c6680af015c4e1800b034e19bc21a81ab141506ce3f18e02835725bc02b89c3035644042f684190c461fe20d3c9e113fe00343ca405780ae274a062c00b1415015e062800b1416260402b89b1034e03cc81f8bc712de19d481741a79362002c4c08a0b02ef3304106405793ee002c4c089c300ae00340bb405792aa2e7c005898108ca38544fb8a0b1386015c0bbcd6713d9015e079805723a20832082cd6713ed040e106819f17a903164e989c3127213cc4aa8919112a23644d8800b1416260406282f1020a27dc5cf8465020504164aa833702f6274c4e1803f0a8a19d426b8105019602dc4b7871306860adc6648fe6818b25540058981141624e44d8833713a6270c4c38f61086a27fc00685a3018a0ae40bb867519922f1456d8a050bca31dc0d984531f2505de4e988291385040e19b817b007e15140bb84d7020a040c22e8ee50ba6025406c84a50986203c40987e90ffa069c13a858c9053119463b482582ca0052410ca41074d207e34e86a1096a11da3f7c37707aa0f4c01547eb80c2126c28647e381e640fa3efc99f196225d21b6c07d00f217141b646c7948a0f9c36347c9817a02a22ebc59f0bad188e31181891d711f1625b8a448e4b1c9432442f387760aac17946438572190c7a246a78ec60eca333ca7d155d1076335841c8b9719ac749409f9b5a003404f854b0b9603cc10687c50f3226043538c6e8b9736b4079820d09b200343cc89810af219cc0e48c6f02c203442f6813716f23adc791816101a217b45d0867316f200ac3bf8d9707f2322409682110ae61cb4366866682c319cc26c85f50e021bac5bc877f1dce00aa02bc5f51b26314c02b8475089205842e547c59b5a152c3e287c78e2600323e2c58512521e644c08dad01e608344af8f1b13411ec6375869c8393030c0e4403d8c021d9c71c8653007a27fa3d6c7ad016615c42ba84b300551eb60978a748eef167c2d287c48ed73ae4311861f03121c3c68346438cd6308a1d4c2b7075118363e887d307b2142a1a9c10b12b6247c4b589571e4a24ec864895c82170d4c4ab810b199a25bc3af860d0c86258a353c75f000d190e003824e8c1b256c1a9810b12ae3334306410b92b6255c085800d12c60d4c33a877d0fba1836658896e82170034085896312be247c4b2895d0a7e35a209ec13d0e7914b60538c1c887b0a348f7442f8bda19ac3798acb1d2e084c8bf8b9a802311bc00840af8b0202ba1e7c92d016e271a1d9c1d7144d0e4e3398b36871f1be416cc3b30fa903de07b87b0840b0f1c6d940f78f3203dc1028d3d0eaa2b9a007c7dd0ace0b4400742058f3218340bf87c70b020e3c321842f0ec60f245ad84cf040a1dac296890501ee355c46289f10d5e0f3a102c7990c8610bc306817f087a1f248c4854b040a0e4c16c8afe840b03dc10287990c8610bc8c486a70c060152353d189071e03dc1028655087a1f242a587990c8610bc306817f1aae18240d4894f1bea0b663ee8cb105b1190e353864307261e64306817f0792420c8c446a78f3218340bf843d0f920f248c485210a961dac6d6817b06360e4c2e9859d0b420b643ee90bf234a4b6a321c7990c1a05fc21e87c923122c8c40587dd008e0b640af85a10afa327c3b5443d871e10f43cc852b0c1a221c0bf460d81ee0032298c5811acd14b629f8c428a2b194c862450b8b7e2b921efc0010e510e3e07b86a684ef1dd48ce424f81e6083207bd1890f3203dc21782770de60b643af86db049e34f41e4884c84ef1e641278d3d071e0b643e3843504ed0e3e3cc824f1a7a19bc35287dd0e520924106838f0726333441183df0ed509263ee8249095a2eea1efc3150f3203dc2178d8f2311093e8c4879901ee10bc66185430f6103de3cc83df05b21ec4285894f0eea20dc3cc850b07be0b6412787c90eba1c4c3f785150cde20a412787c90a1603dc2fb8dfb081e295a07bc66f089a30bc323864d01ee07b4106881f0055145638983930cde142c8c483df0f320b6412787c91052145432380f7041a03cc0bf851b8afa34fa28ac7130cde142c12787c90f320f7c16c875d0f6210dc22384b709621694003852b1b5e08340bf860d0aee43e4098450b849e1f24414867110f6210c3a685f7089a14b4389834716a10f7e12787c90f621a943cc850b07be0f748c4802b03a634f429885150ce220848c045158a621e64412450b8d4a074c3cc801b02fe0a5412787c90f6234f429891890afa2f1c1c98e471049093e4148799049e1124092850b0a2a0b6400d817f0afa146c8548ae08a370bc42898c9c8a2b093c22481250a16146c076831303ca253c32187850f621e6428a8713072646241c7820d0fd61eb228ac12501da0c3418a85148a37142c1278449024a1ec43cc8e0706260c2c3ef83150cde19c469e8f6d129d14563cc88368a17093c22587990a2a00ac1ef82d90eee093c3cc844b0a2a00ac1ef83d51052146c0f285050a161f8228dc24f0896145401583d501da1124092851a8a2b093c224812510521a943cc81ed07ba09fc16c85150eee19243ef872b0e960c3c48987e08eef1e64338883b0cde34f228ac24f07a607b422481250a2a146e18783150f621e647588d3d0a171c4c106838f0725093e414879910861dd4127864d0ca219bc8ce8d3c849f) (ReplayFast.packedGroup 6 0x148a024c04906a23332024c6730bea1bf403487010726012400d806711fe019c33986fd0bea0e4c32481cd0e02012400d808513aa25ec6d08ad312c5021603386fd0bea0e4c3808049010a0b244b989790afa2a12042c0670e0201242be82d3010a241c44d40858a8a26d2033c6730dfa17d41c98647086e1c0402480690036019c492892b125a24dc2be8085178e247a042c9210eca24b426a84371f56148427e406780ce24b43c4893680cf019c4ef8027130a033c297890880d3191c3e286c680cf1cfc39a878913aa24b429784fc8093142c65f40138026012448888f9001a24042bd806711e9004e03487b50026238402489110ce6021c48a808511ca0cf456c40858092244400988e1010a23a420a8069010e24543da833c810b23c40348087122a02141e18317168d021e024800b122101a600988e1009224443398919102a01a448a87d9078230dc46e810711c901a647889190092244466680491222004c4708315069a106c4724067810a022429b85d880cb1d2c5e281890c41012647a85430091013603980628093460479688f1064623a4024891900360cbc472833b11ba013447e82c311f60f742d6850f15061b7c7ae404d8092205404280890bad0126042808900920fcc47e404b8f1a1f02024c8f1065e239419188e90676237400988e100d2019c032804d0092012c47d81e5110a446432c88f48027021c488806500ce012c0348049009a004c442865b0861021e043858c820f3b6c47c408791e2004c25088e5020e23e4006890105ee0c7c474833711ba0c5400981f907020fb41c48bf311da021c1eb8919160223f40ec818911f5041e25088e500ca019c025806900920134009888503f20ff4647838107120ee447682b9010e23a41e18919001e1f743ea87d31b823062043c2b917e62fe40c481f100fa0a0c3f740838686041c5ac40138026239447880831222002c25089148027004c0418911069e0472009c1a71222021c0e580130ee1021e488854711b9020e0e5919d0027004c23088e50106244418a811c81070ccc19388e5056e23a2009c15100262444025804d00ca019c03480490349004e025804d00ca019c034804902a210fc009819d010607fc74240838cde0c54025804d00ca019c034804902a210fc041820304d604744724083862a0544009819d03f2021c0418209039a11642fc85f7038e2abc30780bd1572237419288e888b30c543c0852101060224325843708be23d20a8c1511222116401188e508c30cac478445980462394005891511e2106e1cb83fc82a323d43328013033a3a1419c88f08027012c034804d00ce0124032815108b2106c47284a31222168c48a8013120a128c48886691736072c20c84a3122223d404180890a8611822d1c41b11ca128c4888333009601a402680670092019472c843f0352198474244a38946163600589148947106c47288f109430e5c19583fc8837106c48881a78016069a20dc04b009a019403380690092106c0d2c1a5087d106e79692091b3a106a22dc0f70f3510c67969118867b148448c8e5f1eba169404f88fc82a323c40a88911067246740e5c66511e9069e1c3891482a3069c48a838703962394034806700ca0134024804b1dae10fc0a8826b039a227a135c1a9010e020c10481ff8cc623d20e5c5f503f2232c0ff81cb04d61ec2113c6b9067907fe0fc88cb02a21cdc30e85f51cde1a820d3c8f1034e24142fa81510d82187c78a800b12220ce41138431114e07fc91383a516a6125c47c859700b2052c47e84a51e8907fe25181fe844f07e40a881a7120a17d43608f1511961ec20d3c00b1222069633088f1067246720a8c1511e5a48220a8c66f1221041625085d2818b27dc01e911680af031402b800b13a6041469c880b12dd041602b8aa3018b04142c680c4820b270c4b78105034a05442a7410592de270c08281a58a9610d40d3410592de270c02b804508b6015c4b7834d13a627b40d2867b086a1eec082415192de274c02b8a3f056e27fc006800b02a20e04113415180ae25bc1a681510bce27da2c6c799036626045db445388a6160e206870f080a333a24dc8d1111a28ca232c5ef149d0f9e63f83e6867b17d43d841d9856e23ec4458eb48003006c0ec800113a600346688a0883b3006c00081d9141233444e941d98036015c2f686791b8a282c01185790b0506f6162837c8003006c000896f067a0c540de8465141200342f68d210e1e26c41c98317130d06f600d800112de0cf42bc849b03b206f452c8a0b0b0616345044583803603cc8e9449b803617b4232800d1411119600d800124b10cf602b895506662822000c3150036119485b849b038206fc52c805712aa2824193833d0002168c31189871272014416d84970c3e17b42c1449b95c60bbc02881d888cb0c5400d84651412047400644658296006c3b387e3037207040df806312aa126c24b833d000224e4232861e8fc7052c18a87e305ce1d345a781d88fc7006c02881d90be217cc05e879592720cec4d84623862a006c2d18fc900a2415457181d88b470c5417482ef056e06fc4c3832712a9163600d9256800319a400044c38ce20002252c74f18d22f12232c5f10179089e81f82270f3e282a091cb1b029a052409184750151117694c8c8d0619114e092875085e340fc079819e823f))))) (q (q (q (ReplayFast.packedGroup 6 0x27e33a89a50022015c0f0855113d60f3c4b1877b0c6227941e1809f199233045e2820d05722e94319cadb13cd0f3e1e78b428c631d9c0438011138e015c4d289eb192a0e1c4b145518c6215444f24631a00e25244d2801100ae07841e1875f03ae0bd44b18675104507860f08533801627aa0f0c1e112f5028e051853283c319d485f89630022015c4d28c95138d00464d280110792078400589eb071e0e24311438f841a159c1c787d08aa32b142a5855083c307842f6866b07ce2bc2311c6df0f3d07864f2859d0cea188c28585bf0df607848fa46238cea34b44db861d93aa14842dd8c668c1f0f5c3e984bb255a416c0b581671a2900462f786b900222a1c30e8b5c8023183c35c85ef12f60044376826a8c1f17bc335860f1a4500464d2801113d6279431187d10faa1c0c28083db041a366c467892d200e2522311c6b90bde187637687d30dee1a6a307c3e7111d18263b380868bb301f403c85c48baf138c70445ad891a40dc3e943ad82960eb417445a38bda1c24310458d8fba2cca2a3c37f05062bea2a2c12501d63f9a29fc7dd1532141425682668a7b0ae45528fc900b514be52389be8a5301f437c8c608a4706fc7e7451b86961d62287c6ff0d4514062e2802b23961f5227fc50d249a219c26444c1933e256c4a0865d004626a2217c5ed199a1f74379842f01de12ac2604303824a0c0c054426380ba0a3c1318a5489fb17b43b544f987ba14a226bcb7911ee3e9401544a38bfa1a82250c5f10be602f222cc2bf08b200aa24dd1fd230111ae4c289f508c339444fe445f8be21d4222cc3d515f5048e09780791f1e0de457d8123076d10fe50489f7152e27fa21cc0c90a6609ca218cb1b026215d220fc6af0d5a082a20dc9dd243e167c00d89e88117022c4d240119d5219e4008436185a6082a009c013093505f6009817c815f004c1b0402f805e004c0574003805e004c001436780260d9a20ac02f002610e21fec02f00263dc21f9c013005e2d8a1f6c013005e2fea1d8c02f00263f421c9c01314fd0cf60178f16866700bc769432780263b3a192c02f002639d218cc02f0fcd0be6017801314610bce017801310090b4e009802f10010b0601780130ff90a4600987ec809f004c027421f80261fa2105c0130fed080e3fd8bbe83971ddc4d141a79a5e3b0c4a541a593a23cfc0b886088343434c0a24161943646720a2c72f043e0a7a099c9eb138224dc4e884cf02e231da083c7d306fe059c60c410392fa24f47e5897482030e947c8863c81cf48ec4cc407f8d4612cc2474041999633fa01ac1070e0900ce3b38a0f230100c63c28772805f00c445088b9005e234407388c90ce222d429e918122320c5432f88c50bda22c41978323114a2a544544031805e23440188665116900c601788d1006222e401781a111a100c619c88b0805f22d401788bd006200d4295803311b2006c46084d50b3e13e2019c02f117a14ac01880350d8900be01780350202231445a8161113a00cc4508663020622e2019c161113a039c4648033116a00bc018814500820724452813300fe22e20b0c0e7119200cc45a8101118a0dd42a58c97115222940d288a1063205820d2c673076105863318f668067002c08088d501ce23243ee838711b222c445287850a36230401988a101a221bc0b04033820223140198663116900ce4588101118a039c4648387114a00cc017820a820714fc4164101820222c407388c906ea227406188a1116a00bc018854509ad04064548101062a040c45281a511b21d7c17c41a59152040c08080e7119219ac2f686f30e49040e080831501ce232401980311162190c17988ac8203039c4648101034a2304079801b1172002c46a85850205069607388c90cd6219444e88b901ce232476d810180462292073c20301ce069445e81cb116a04043b188a91b1a228477d889d0a8a00bc01881a683972314080875b11b2006c46088b90af6359c45a4101858204040e588c48203069445e820301ce0b0432888b9005e00c43be877b116a0c54290854b0cba2274450829102022292160c20301ce00cc01a86310bb617942ee88cd118a1ae431986db0cea21e4395877d0436023a135c7d30fa2450428542098336142a101c8d1171622d20ffc3450581039e07388d103fe196445a41ff81ce234488c85431169039e3ee88d90eb6039c4628033006a2cec0e5c6551169071e5208243083d039e0e388a501ce236400d87d91182235441888b081cf071c073875b0f6a069445e8033006a19d4003820d1146233435c873710f2232c2f7869d0d421bbc203889709b214ca0e3c8b90cea039c45081a5117a00bc018902f113a14ec0d3c4d71161039e0d288bd0c52002c33c88d5034e23643ad81c7114a039c1a68a950bde003446688c10b4239020e3c00b11aa069c46c86291172003446085811162002c69f88d4834f069445e800b11aa18a400d88c111621e242be80c7178e2292063c679202a039c1a681bf018e449a004c1bf0012189a0d2c1a5118213543b08031006a167c28041a5803623642d28761006200d427f852b116906268cb8a0682a32c6c09380a882430adc0f28e47067e2cac66d86c905d1041e6f7879713d5033e121823b025604842358062811301e403d87ef172d021e00589e8810b23ac4ef4069982a0b243de4067a3ca) (q (ReplayFast.packedGroup 6 0x9f62f68bfd166e288c16a85830249080601380c3221626bc50582f11599030e13e8023018624dc4b68201059b26bc01382cd1415080601380c3126e09f4011896d0402022a061c27d0186009c5058375130a26bc1798cb101150bce1ba841d0cea17b45bc80230a0608c4609427d8cea009c505827d10ca0d244d78985196200344f5427d926e26bc0068027107a09f2061c027084624dc4d780c313a2003436f883d1905030e01384230046030c61e80f311a50b36079922b04190aee8e78fe684fb1b7c64189d0818f0a0c166409387ae331a013c9c10126277c295801b002213540139217018e3afc4b6809313be1f7457883b90e420f0463940c7818e270404989df0a56006c00884d5004e485c127c6f3197e176429f40c79382024c4ef852b0036004426a80270cde485a049c7dd0452024c37c86fb0056142c3ea855907b60834063867b2371031e106822913fa26bc3ee801b00222f743bd877d0dbe2744290854b126e093c4a980c702e213a2127c31509d602dc4b683430d4e2612099c6df0265024e11489fd0fba2a6416887d30c1a142c27c827f092a19ec04942298fba19bc3798b25044a2a6416885c10a121fd2112c7dd15e1031e0638225004625b2112c679044a405449b801b00223b6c4e840c78cf2089480a893713a2006c00880c71db625b2112c01b0022274426789c10a6e009c90b8679085d080636f8ed913a107de2ec87d683c301e41ed8afa83ab17c426d8cfe83a317c4203861e838f0aec63441b38d9a41ca0d5c5f504ea11d428781fb060901a603480910fba39320d4c13f0e7904f61c08389075208341eb8b35027a2be20cbc4bf093901a60e5801b00ae1e14079820d032e0b246b681a90cf600341c38269060e01a40e686db113e044c06841a981e608340cb82c9003635b40e580570366001c1c381c6832f03cc10680910b3a065c0d5800d0cde1c4c1df86eb0bea227c1348fa503d600ac58d8f351dcd065e0e5801b00ae03cc10683bd23f6065c38981d0832f072c00d805701e608341de80910cf6003416a8a7703ca03440cb902908a6192a0cbc1ab0036015c0cb91090bda03420cbc01b174a015a048c59d035206ac5ae8e4d049e06a40d58197039602442ce8b5d00ae0ef485f82691fde06cc003832b168e173c86b4091839616740d481ab16ba015c7268197059235b40ea81b30e3a09a418b8091001907562ce81a903562d746b682c90396015c0cb831f0122071e46791088123227c0e68090835316740f08e4d02fe08340ea82c9039606a40d98cbf119e071a0f0c1d50592072c00d805707860784134838723f507860d482cb03a107560cb90bf03521e1c2ce81d11c9a36b41af923e83a3006c0798057041a001c3ae8e911bb225820d4cfef0352006c33f8d6d001a1fcc0e88ac48353167472681a902fe08320d4cfef0592065c0e583bb0efa0c541a881a91ea624aa0e3c1a913b106ce0d489468357276c0d4c5a50b3e015c00d8010832f065c1b58e4c832f167400d80110f1215f433a8b5d08b505fe3ea87d107b61be42804137888a362208ec76d061d043e40382f2807f17f40e340118022002c4f5810f12c6269401f83c902fe28e201fc03f1292043c4b189a50022278c0d4800b13d6022c3ee86ed0fa623cc10683d700aa25ea087c9a5021e083400589eb0dbe3302087c9b7021e279404587dd007e25241ad8d51071e1674285860f13aa25ec612861d15fe24b2087c00b070e27aa07ac13f05ad022e4e380878ece021c045409f8ebe0812045c05713d61b7c045897b0022278c01f894910fa269469f896307f627942ee8657117607541fb84148117027c30489eb021e24b429d805703661b7c4d2808b1982258c1068343023a00fc4a4801113c6279432b881b13ce2f5c07a410f807e155a04fc76713aa26dc043801113c6109417e89ea807f1d9c04386df138e00fc496809f1f5e00444f189b7084a14dc7a4409f8c1227ac3ee89a500ae027c4f28ad31a7e258a04fc7dd00ae269433d860913d600fc49689b71a7e258c8178c9313a900fe29989b70f3200fc4b1853b0022278c43e8ebf15a6269402b903f13ca283435986550bba0fdc0bd875b084a1b9c5e884f1016a082c16983c51659022e05b89a5065a0e5c2758747059d00fe05b801113c631f44db4011934a004401f87dd00ad01b62a58a150aad00fe00887b50c1240fc4f5808b007e19d404f806d0046258c27e8419021e25ec1ba89c705fa2752087c75f01061efc0e686db1b2d01b633a803f011625244f2810f205e21944b1834900d9043e3da8609207e00fc33a82ff013f0ee4087820106920afc43289c7061a2b044ea40838ebe0bd2038c8cb1f0101b63ad897b021e01c201fc08b129224b419b86090f6a05ec4e386df0a7627ac64a8963086a2794041819d1982083415c8675136e332401f865d013e0d0c036409f8c1227ac64a89631982083415c897b021e3f4c4ea8ba5178a18ca041c6750116020c43c810f1475022e30489eb0f6a19e409b808b12c60d340df809f008a0894114827d086a21e473189e503ee065c4f3875b239e0adc92a85f10dba0e4405f83b51b960ee457d409f8116258c52e8521136e19e43da9015004627542dd81ab13c9022e4e38609192a27aa008c767010e154449681e1002227ac04f808b13a9) (ReplayFast.packedGroup 6 0xaac6b889ef129a3f2c4dd40498086054c10687dd001e325c75f8023010e16c4024893125123d4c4d440498086003c75f87dd192e021c2d88ebb02a608341658585011a176c0248973124205ec7a98dc90ba501263ee876300920ecc0eb84c119422c5a046c675001e010c3ee81531d7e023c02ac6a5250a0832024c91d1b1e2502007c0870086012400780550662054c2a58db880ab030c085800f0092010c19886750a9602341518043003600443c484cf0b0a1d2476d818f00aa17940ce8a5f1265042e0118043003600443c485851e021d8c046c0870086006c00887890b0a04ca007c0430092054c011808d0b0a006c0088117010e003c08584cf02be0b743b184232521054e3ee81439aa20b4428582d8801f0a8c6b9800f12fd045e3ee801b00221e242ed8d570dda183413591dd1971042e021801b00221e24555408d8086006c00884cf0b0a25942f0895c8093010c00d80110f1216140248f4d12c10126024808d0187008c021801b00221e2418d89a8811b0124021801b0022291c021801b00221e242c28bc7133d01260118043003600444b38a4712b9008e3378023009205f40438043003600443c4858508b6006c37e85f5011a05dc3244023804601240a9817d00d2021c021801b00221e242c28117021501260a9817d00d2021c021801b00221e242c2804900462e645e380c28093010c024814282fb08a4021408d803607dc32481ef011a21620bbc1930ea5054e02187dd0782010c3378d2d0a96093a09ec5130a150346369851e810f021c0218585003600443c4879b0d4a074a043c0d1027a153c043413d8086054c0be899f003604f41cb895c82a7021c29080d100d2010c0bb8153230905f6021801b05ee00420bbc043003614c4008415386921f745a04087808601b406880430fba2c8c034801b00221e643908e71057a43d4043829881a3010c3ee80d100862a1c0a1c01b00221e242c2845a81a3010c00d858d00da16140d640878b0a1de478585d280db1f74307835e8087161402b80d10eb601b402190d91351010e036858500ae1e64178804302a6168404380f3247d010e0a1804300da16143cc82f1051648fc179845a82a7050c02183750cde054c036858500ae034439c85ed09ae2de403c80ed1d76316c2f6866f09fa3ae42828bb10db60e2a021c06d0b0a015c068875d008634fc4b0415380da161402b814301a21e64178867b1fde054c53b827d08b505c616a83750391054e3ad87391aba259c80a82c680db015c068875b02861c4c00689e50b4216144d48d5d02a601b40b8415380ae03443ad81430e26161439c815313dd05c6641893082a71c4c2f089ba81a3050c3cc82f100ae03440a9801102e2148429b853b0e22249c2ab8e9e82e316842c287c10ba60fbc17b403b969200ea0a9c58501e605da068c14300ae054c043800d01e610d410680070b9203420a9c555099e054c1ad81430f320bc42c2879f035a0e0415b817082a7133c0a1879905e2161410682bf0f3e0e040a9895b02e30d0c17480ab1d9613aa0a9c58500ae30a43cc82f10f3e09642d084cf10da3b6c6db899f0a6e10842e9815302f9050e0a1808701e600343cc82f10b0a10d491f414380ae168426781430f320bc42c2818502e213a420c87830d2906160a18057099e16142f486a50b96106427481718a6e1f7a0afc9751ace25f20a1c58502be050c043415f80ae1e6417885850b4230fc6b387de82871e64178879f001a03cc21a91dc8267255c5e38972822f2f1c5cc40c3923e25847d98956811710d43ee8ccd0452292c59240859962015a033c143030900ee2d7827905f1009e033803b056e078c02380c302e227044e88027086a27f40af883d22a100ee0458067007629dc099403b80ce021415f80c300760dd4100408580ce030c1a481e3008e00ec145854b01ca3ad45128ebd061e045c7cc403b811605c44e889c1004e282c4ef80850eba14944558ea113fa10dc01d41e380ce022c361813393fa030c0b889c113a2009c41e88ab0846277a061c171018604ca045c9c113a2022c4ef8525004e05c417f408b8116254c0b880c3084604ca0d2cfdf1839022e03380c313ea07e40d2819d23920d0c04589df062e155c404408b93a2009c0b8808b099e019c4e08a0b0a4a3fdc38989fc834b030c4fa89c10cc606920b8c00d004e030c03380d102e203cc1068a0b08660dd414989de81a3003453b80d082e31f1c033c027130a078c033854b02e203cc51a820c80cf030c4fa89d1130a019c4a98937156a0c1a033c02711a6019c17e802701e610d461e42fd801a05c601388d280cf078c4e089d1004e152c4ef910b00ce22ac4fe406783c6152c29080c313a205c433991e5004e282c17e8b93086e019a17ec9d10186034436f84e883c70bf4182832b03c6254a195c0271416261419580f3011632c44d7432b860e07e40138a0b130a1d7c10682cb000d0c5e0138434860f25b40138435060b27444e0853713a2009c00682ff8116133c06189f513821b7c62142fd804e2b2217ac86905a620d2179c5f514ad0b3602788388403009c62040c3804e030c1008637126e19d44ef89d10a9e2d644b68bcf059a1b7a100c0c313be270429580270cea282c3ae8201130a3a044e882f3086a09f427e80070832266c07986df17e90bce01380c3210d))) (q (q (ReplayFast.packedGroup 6 0x8cc5fb400b8122002c013800f0076003403491e300ae02140058027001e003401d820d0ebe051c4d08e91077a0dd4600406980ae02140058027001e01a43ae875f028e05c44e2406980ae002c013800f007608343c5800d12be26841de8ed518023c6c7af8b0b0022167403484d91e62152c35a400d80760834045800b004e003c00686df256907f600d801081e715ec6414091801600ec106801b004e1b7c00792b480871d34021401f9eca007a042c00b004e003c01d820d134200346d68cc080b7062c72d403b81e600ec30082250792002c01386df08b500ee0fe87670076080402d8085003616ec00587dd004e024400789c9138a306c198405b8492272a01dc05b03fa00ec0428225079201a434a41538036367c00840858492268407980110076051c0a9808485171974605426781ee367a0fec1fd0493003c02d41fd83fa19bc3798cbf0fba159c5dd824904ce333439884b7042e19320fdc5f50482218c0ef81fa844b08940a9800b004e003c4d080f300221e2436f828b178e257a145c00b004e03cc36f80110f122f5c0058027001e03cc2dd80690076051c4e288bf12520d3c2eb82b905d202f42fd8cff08260894005802701e600446cf86a514c508960058027001e07f64d080f3002200ec042814682ff1d34145411f83fa3fa2051cafb0e7a017409f8fd4813305341db406d832206846d2405b8016009a01dc0f30016009c007805b00760aa44af403b823e01b4079822505320a4c01d82bf068612640bf901f01460262154c02700221b7c7ec411f8016009c02d80f3044a003c01d80110f1217d41c386eb0b3619bc4af8fa50c8e0a7c56f902d06021a6a036c06d00ae002c01380f3044a0a640078e91138a047c008834905523d5c3378521172610dc6d742a98692002c013805b01e6089414c8293001e00ec0088789057e3f9c070876d0bf61d4420984090ff6166c3c1869b038a1a9435e8a391f82257a02dc00b00b6009a14cc00b004e003c4d0800b004e01b402b800f01e61b7c154800b004e089401d82bf06860e1c14c854b02fe141c56d8f828533002c013803b070e0d0c11282bf16b22c8c2ab86750e361c540bf81770131089614c806d87ae08940364299801603cc14c42a99a7e257a14cc027001e015c4e680110dbe016c69f895f070e2a444e5429389c62172145c5fb0d1e01cc1be403b80160d1c15f828b0cf600ec3898b510bee2ff201dc027001e03cc36f828b139221d44d080110f1201b44e58057183e0e743cf8fa10736087c3ad803a8517009c00789a101e600443c482bf0c46003c1c083970bce257a142c9cd1932272a137c20d1331080602b8a08831f0a74137417f856e0c3c4878fe682fb1ae459e41778bfa2b42095c2bf14ae29942fc85f704e603ac8638312821b039415f8ebd0a3e11248718eb506262ec408683030256381a008c01113d226940be896302ee0c541918339067625ec4a4892d031e0adc0bf801113d244643288201011a37720c7c9a5002227a40be8963037e063a13ec2b71c7a181c2b4426186820adc71e86070e3d093e0f58aaf178a2bbc05e42378be617b4250876d06820aea114c74d18a60b6c13041338bda346c09990c282171bb43ed810b0fa5063e0c789e2840326dc4f1801113d2305c4e341f9978a090c5e941f7956e42a4120850a83c704fc00a41e182ce078208ec1e3023905de008817713d1078e2fb8541088e193a0ebc2b70bea0e145e281eb048614743f741d394e22a5a090c3a5024107261a08b0507221a320d4c2bf0fde06860d4837e83272a4c40f40cf851a05b425d802a809b090411d80cf0056119c815804c831f063c32f89b6831f00444f49117138d06160d4837682ff00447a589e882fb00444f4832f02ef3d2c8c0415f951a2a0c27c410787ae0afc37c8c190852059c083414792ee003c0058984828b0adc53241338cd20f9a08bd1571505042e1ed83d900561be435d8a8309661a7c1b287ae820f373464383128207346c3798af1108612dc27c4101a112006c17d83a50572294c31e87ab020247541a5868481870c541948a95015b18b4154408f9292006c4aa408d89422b8a043c0c109422952041c61102e5016e00789a080ab0f0c041404995d202b2021c5f90bee02f44234023890a13a2007c0430fba003c0248023066219d455940238092021c01190f30086003c75f801b002201546ab80f70206023402d820c811b1e242678a2a80b7015402480430fba003c00d82b902fe354402d81070fa630640b38afb09c63d0202dc04900861f740bf800f05723afc00d805501ee00443c485850f321f3c5dd84ad00b6138c3a88199011a06847cf88251a6e0df2046c05d0742209411b405b8092010c3ee817f0f9e2eec256800f05723afc00d801100b6018404680ab236646b45b4872e811b3a7c0ad405b8092010c02a80690046006c3cc808f001e0ae402180f7003600443c485851a6e016a02ac04900d2010c00787dd0046021c00d879916ba1bb43e9816d028e12cc02a86bf15521af404685d717b214f4047c0ab0b9902362fe85fb017e14f48c5405596ba12b425987dd0dda1f4c75f869f22ae096c0a2404980861f740a9804916ba1bb467d850b0fa609fc14280550c350126007804302a6083475f8023010e006c0088789099e01246ab80f70206) (ReplayFast.packedGroup 6 0x32c8c0800b003600444ee841b19cd00d600582bf00360f5c03688df062a00040b5850b01e20d040198e491b8500c600583d7057e006c0088a07005200c403490a9006a01ec11e81910a161e84189403587ae0afc03f83130a8e0afc1eb807f062601a485480311406006c01a828306ee04fc00b80a70016281c15f87a512a60f5c18981ed13fa196c0e680290bb2021421b915e810b002c15f83d7061a0c545b98a06806b0afc1eb807f00d242a4018802b096e12b40428377027e03bc5a78034810b01a48548031005612b415f83d700fe006c1238dbb00ba00d400b80a71e8901fe1eb82bf0036028c1eb801b00fa06a414188df062a05c2034c03107ae0afc034807f010a3f6c57d408580361cf402e813f188e2ada03fc3d7057e422c189406980620f5c15f801b00d201ee1bb81e306fd01a6018828718a100c61eb801b00f601e4018816b02c606a4854855908b2016c0cc870f0e2a1882018c3d7057e0c4c01890a91b9a059c643403180160afc1eb8313039a281c0148a030db600c413981dd1762254c4fe865b151100c6379807b057e00640f0855907ae0c34189807903e21c3c31d83450426009c31384051f51000600082950036440a000c001207e1bb4018403d80161b6c0e98a068063002c00080110f12281c018803d13e9014634e804d0d3500d6186831303e2086410b872c8063002c0288031000200443c48a07006a40fc2f7869d0d3609044d7806921522614191807f178a29ec01584b1102218d203fc00b000200d403480110f12277c4d78a07207e42a44c2832300b216da034c001006a01442f7869d0d3612cc44b80690572189430f8677119501a60058001207e00d402885ef0d3a0904285869b096617141ed8897085200443c489af00620134503837900d225b431281bf05ca0b7c5e590ad126d01a600580110f12277c7088a0680a31ae4005800100221e244fa8a07007b1f0c4e04031800200443c48035207e024c4c28aa50032090c2fe848f00fe05dc35c800b000200443c48a07135e27d4018871b03be1182018c00b000200443c48a07207e0b446918a110109000600d819f000204bc01882c50262090c2fe803d0d462dbc0bb869108e6482c1f4403d8036067c0a880008063006c0cf8001025e00c43fd8fec8063137c23a85fb0036067c000812f0252018c018856d0ff607ca018c01b033e0004094855d0419000600d803101161e1410084df08ea00042ba40318016006c0cf82c5013200c42a4837906fa0e9c11d8b1b0f5a00fc0158af5141e00f408f403f963605b40b485771e8e02a201ec01b033e0b1401883a716361eb43c282010003000401cc0c513a500c600580990036067c0188fc9074611b401f843100a2124c0f987e10bea0f7a018c01b033e026401c8785040225bc0348177028e1ae401889f7007a2152034c01b033e026401c8b6d00d20b14047817301b6062416b802b02da05ac091418981b605cc58d801b0f0a25bc4d882c50e6a00c40c48063029202a4065816b005609041bf83b90901062600d8785040208ec136869d0bde080a047c0390f0a0894034c01b00721e141009259003600e43c282010132067c2aa8fc9074626c4236803f06720cec1918431011e24e44c3849303e61db403440398016026400d819f058a281c4d7817106760cbc191893712da26140a3803916361f220b8c00b140e05c48c040398016006c0cf8099028e0b5c503876d007203ac49b802b13be036c29a811e828f2a9489f847324150266005801b033e0b143a086db028e11b423986930d2e1a2c1bf837d228210f406783811f9200ac1ea8fa7031215c40a68099155a06ac05480ab044a1e14167896c844b006c1008001040727dc01e919c8357002c0c4801b033e139c0e682030f0a00040d5843e8407002c0e68fa70e82282c4d78aed130906260058fa7003613640c48785006208044e989e10ad626c20a3c01b033e051c2bb85731636090c2518051074d051e005801b033e0b1436d87350b3a12ec2d38b1b086215e4067837f06f209043bf885b142210a405481470f0a37844d89181017a0cec49c408b88ea137c2ba808b02e3002c503853913a1054609787fa823f022c00d819f023e04c42b18aa4823f002c00d819f01160b14503811f00be05340a580b316fa0e9c0a8802b080626bc3b68bcb126d047e00d819f023e090c2fe8820823f002c00d819f01160b142bc873f140e00a458d811f08e62bd42bb89df0b3a051c6a780a8823f002c4d7801b033e281c01582d70881022e00d819f0bf611d4101800b023e277c26f84750bf6006c0cf873f140e00a438b859d011605b44e8817106f2224455f841681171c5c00c808b0b89047e23a85fb0036067c11287170b721dfc12082d7245e1a8c028811f06f5089623a85fb0036067c101c129025e080a106caa90e3105c60058a0705720afc4b6831d1309022e00d808a828f002c4e88a0713be02ac5a2408b801640fc0cf8a0b2236281c03e8ce300ae022c048cf972481022e0058a0b223640fc2618a07033e01f402b8b1b08e615dc50884b719c627d40058a071726021660689fc80d3002c81f8b1b033e0afc26185fb01521f840a58aa90e51015e58d877f15ea3bac2fd8130807709041e98b74804f002c5038937135e0cec65d89de801f1bcc421400d8742)) (q (ReplayFast.packedGroup 6 0x1cb2024c6ed0fae00d4042806d007a13e405180490a3d028e00f86ed0e962f145e9869b04720266254852880930ee40728049012718b47e1408b801600d401e867c8093002c4a88935066e028a01ac01f0dda006c045817710c600d453d850b1afa024c8548eef054d00d6005801f0dda022c0bb85f500a2218c09a80850002006c0248f690ce20a9c0f78b350702026401a8a0681331bb400f81350bea3fec024c0490c8d022e005801f026a1bb42fa869d010a01b400d809912360a0c0c88061205a2e4c328867103de029c50791190016006c04540a78a162f1459c87d68133002c042806d0036227c328925d0117281c4cc8e491981007e00d86bf0116026400f871b03be227c48d84428133002c3528085007a006c00880991cce006c0088d9f1bbd028e0058a0713323d4c49a408b955201b401e86ed0036028c0538a7b0286022c38d80931cce036a049c5f50125029e00580a30d7a2aa450880a70e9a17f42fd868f02fe01cc1bf8fc907ae3e9c8c040db998603164be8c0d12fd029e05386a5010a006c06280850146284401e8dde818b00045f240a78dda006c1b680a70c8e10dc05186a5010a00040088be51a06277a053c6ed0ce21c6c66a87d117761f4c0b684b3154a2dda051c00b0d4a021400d80110133367c503409383f62de4015408f8a161f346d3408ba15207dc07a850a80db002c03689ac810b1aec52987db104e021435d810b0dda006c0a683af04ca097c08b90510bf62ebc83440858d761f6c08586ed162a1ebc7ad85ad1c7901fe4d3865f133d01b601e8069934e1f0c4cf405d8ca6445a026c00b0652260c21d89ac807b01b402e803d00d2284402683d706ca0dbc03dca1923010136005806d00f6017437686b902ee17bc34d804d00d201fc39b86250cee011c2b78cb305be0e8c172854d02b901fe37686b90bde1a6c00d8897096642ea03dc6ed0bde1ae434d806d021601740bb804d0482006c2ca807b0fae0f6c1b2836f0056060c56d847108ce02740a7819280f7006c034803d142217bc37686b90d3612cc44b92090e6d01b62f786ed0d721a6c02e8ff91e52194492e803c80d300f42f786ed0d721a6c13580691ff201b414092a30e5901b628586ed0fae1ae402e85ef0d3601b4737900880db29ec0bb824100562f14285806c80d31ae437685ef04d61f6c34d805d003601a43eb8d5500f60f5c1ed817706e60d940158183178a11c425884670a3e16540c99049029d01ee37680690fae355435c85ef0d3601744398e6f0c4901a635c86ed0bde09ac01e869b0a160a040058ded1ff24824396403d801617bc37686b9003600f449a806904d626b43ed817b140e39246f68be700161bb4034803d0d7217bc13587db140e006c724869b00f601fc3968669122e1f5c73785532012145c1ed81f9047d01fe00586b90dda17bc13587db140e000402e827b04b60a7c0be8dc280f7006c24484a90e4601ea034c5ef0dda1ae4034869a80f7074423b403d8bde1bb435c869b007a01a600589bf003600444ee841b09aa01a482289fa80d303bc3348048807b002c2f786ed0d720174115801b007a09ac4c189ad0fb600045038e4900d2142c120899901ce0eec1c4835c80d317bc37686b90d361f5c0348d5504de0f6c0bb802b178a01b623884b11b22147a034c00b0dda29e450389ad071200043cf405d8d72119201ec00b135a1bb400d8a870fb600045038e49007a42a457b8998807b002c54387db140e00043e682c31b8500d6724879e806300c41eb82bf003600d403c803d0626079c14181ed06ee0dfc296813f002d00f6018801b000200f4072805d0dbe116c49b8bcb135d01760058031003600445038d3d1b3d00f601a801b00fa0f5c0d48287011d00d615f83d7010a0de41c0803100f60afc00d83d7006a00f403688df062a01a40cc875100ba00c4045807f0055022e83b8fc2810b0afc00d83d7006a00f4036806903321d440c581630b321be4854850b09c501761eb88c3068a3b8485482bf003601b403481990316017403fc0ed09c501ee005888280bb1be42cc403d95f601fc0c24035806a0afc1eb8031061a0cfc18981dd00ba085c10c803d1b9a142c08380850b8901767cf8dbb121900f615f83d706260794018801b002242a413389f5007a27f201ac2bf07ae0c4c00d803500ba064403d837f02ce42a4387835e80bb002c01880351f3e1a9415f83d7061a0c54189801b000207c46dd86f306ee42a465e83810a163e1c36f8d750f3a29b201ac2bf07ae0c4c01a8751032a07c431c85f70c8209cc854906b095a205c396403580160afc1eb830d062a0c4c018803503e236941c08fc3110500d615f83d700362ec457d80a700ba091c1bb813f006901761eb8bb1057e006c02e8035802e078437990a8806300d415f83d7062600c46d28ab7050636ec123806100ba096c15f83d70626022c10c88810e9617c421c802b0df242a4042c4ad0e5900c60428030811f1764854408b83e21bcc0778669215212dc6e6906a810b0e04000801b216500d61eb82bf003600d40d08376806b00d41eb82bf003601fc14390a90bb203ac28885f114ad01fe57d824700ba1cf201ac3d7057e006c034823d006901a686d807a806b00c401a90a900d203b46284069801600c401a90a90de63a7c89282bf00360f5c03688df062a) (ReplayFast.packedGroup 6 0x8ac3238c7f0ea2103c226422b8cd203dc115416b856e0d0422e8c7f02d61944334911902e50b6e4ae80570a860b66070918084131f6c104815e85ab286c04c831f01e9010e2f6804285a717e40f58726851323ec14482c285a330344d442c786424852028c17700a1040e3ed810283ff17c40ff42bd8aaa165a00ac5550029005e2aa8016855715542ca42a98aaa138a14cc55508f50a562aa847c802315d400842938ada0042140c571002104b60968010826304c40084127824e004213fc55b002109f62c9801084f7158c00842738aba0042094c129002104be097801084db1594008426b8ac20042134c55f0021099e2c8801084cb16e4008425f88e6004212dc5b50021092e23a8010849311b400842479636004211fc4d9002108f63cc8001178d08de00c85a282af1d740ab423386423a8a08bc7db022d08ae26e8084844b05742c7421d82ba384a10dc677110102ee24180ba83b30d040ec421989261faa10bc78f0b5d084e0308d2a841b428c1004203868209f20ffcc53046d07ee2fb8d0483f30cfc54a40cf868a033a0fbc6f31b2d07ce2f6837083cf11a405141e39c8a09ba0f0c81d007d077e938809a83bb424404d41d39f2e0212067c0e503fe2f1406740e183263974070832f03a626a40f28335124a00a418a8a770ce2044c2d986f311ee072c92c83e516ca303a0e9c0e1065e2e2c4cf41ab8ae60042070c95d035625840e980e083570c540c98e5d12b60cec48f80e503fe2f1406781ab1039033e0f2909f06221d3409284491a0a033c28f40e192b639740c984f304d203845c589670f86259447b8e1c83a713cc5088e5d0326079440e8b7f12b903860c9832f0676247c0708315219a0c44197802903260f542c441ad8aee00420d5cb8b12b9044e33881e51086044c59b84110e9a2d420d4c4b9194e1c2c14683128343147c255844e83331d342fc81ed0bee06620cfc5f10be603aa0ccc0eb0625065659480988017002c79d419380163e9a0c8c00b08350626005923081cf002c073418580162bf2009c00b0025060e0058b8082ff002c228417d80162c0a0b9c00b1a7905c60058e2482db002c94b416b80160e7a0b3c00b24cd058e005868882c3002c125415d801643da0a8c00b234d053e0058a12828f002c8b74137801645a2091c00b2159047e0058ef6822b002c2a6410b80160d5a07dc00b06b103d6005895081e3002c44640a3801626b204dc00b1401026600589828117002c3f040858016281a041c00b137d01f600589dc80ef002c2a9406d8016273a02bc00b12d501260058934807f002c4fd403d801627ca01ac00b139e39ec0058035140e273c2c2801b0402000401e859d0b420044024803f0db61fec5c78dd30c0900fe0058001140e00d401e800b003608042d080110b3a00d450389cf0b0a22340008bc719821e7c4b5826f07320ae4041861109c2379c4f9839d07e609c402b802b0c0a04bc2ff803e8093002c2c289bf0016006c8b78739042a13a44f984190cd21cda01ec00b139e161401e879f0016006c8d3916f0702092c1c481d704dd00f600589cf0b0a006c1008cc104de2b343e091f113060ee45e282bf01f600ec01e847f1f760e041258b7d05863424008804917fd00f6005806d111a082c1cc879e806b002c50389cf003600048b48a0f083600d201dc20504f20b4a01ac585003608043e08c9b0f3d007e8c08c0d065e259200dc01b002200f401a801f00763a7c71b800b13ba002c297406d82f2174a024c6b11b3d00ee00589fb1422002c4fd89bb0eaa446200fc0990dda007c0458177178a00ec0a1807d006a01b4042803d00ee01242fd9179026d01de00d86df057200045ca87d700ee11aa024c00b0dda007c0458177178a16fc02484ab0a2e147c6c885528093006c04285950092022c04c8c030dda007c0bb8bc5007a09d404d8063017e3f2415c91b305d2087410d872c8137119c205849c8133002c045803b00fa00f47d3919d1c4e002c01a807d011600ec7d38093822a4602045c03d010a00d4045807c811f1f0c4ba408b80361b7c04591bb1cce382a045c9f513fa01744e8403b80921bb4854803b0a1501f600589bf0016006c0428a071c9200f44f980111ace273a03bcbd7011d01260058035003e021401e80010dda006c024807d00f2488403b808b04822d9c34e869f07021d342fd84771fca01845b6809b038a2b8c36f83151f861e7c503408b801601dc00d803d010a01b401a808b0132028c16180930b85028e00580a312d641b48ad40a3835a002c503899b13ea0d544a94099810a006c36f408b811647f47e1408b801631ac4cc40778016012403e801f0dda00d401e801b07b2450413f8b110bf611dc244867d0e59012601a806d0dda142c3eb804900ee2e5427c808b0ca20584005923c81171bb40248077003e006c045902d00c21224630408b8dda00d400f886b0d3501de0058035003e00f437684b1095619f434f872d04b614a2024c00b0dda142c3eb8035003e02140368001007a022c024817714f642a45ca8bc50a3e01dc3a685fb24c648dc6c8818324620d4c5a680990d3e12f41b2823b098e018c437814e813301dc3a6801f0dda12a434c872d103214a203bc01f0dda1a6c2cd80988093022c376850b0fae007c02483e1231601dc5f1874b178a08e434d829f1e66)))) (q (q (q (ReplayFast.packedGroup 6 0x1d0401e86a505960a94151826f0132013c100807d16161ef41dc86db001638743348ee3046e01c2027c7db02be041c66a403b809e210435b4021832201f40518741013603c435786ad0b16107c148880d1fd616142c580f9007602641578021186900ee7db826f0f321cec3a0809b0062080465486e10075034608e806c8143064464c40918e761d0467b4079826209ac22f401781221cec036809b01a2080435586a901b2005c1658ba5027a00fa00bc6a501361aac300817301a201b4050809101b209bc02b8b53002e01e434680ab0d4a2d4c2bc87470c0205f427740898f1a34d4371819480f309bc02b83a50542180404d82010f1a0b8c03c805b028206d4044833f038a018415e826b02621d442fb81b0811306d40a080a30402026404480631962099a044c0a3040244840dd83e904e202220dac141002a06d40e4c26700c5022604c82af055a050439d860101e2071403082bd039204c200bc0a104de18040b986a516a60e9404d86ab01a201b404880d90542080417382e9075a01e402d83910112074c0318267002e005405e405b97ee02cc02d41d381320abc15682a105d20b9c051873b04021e34078825d036a2e5c05e827103930ffc18c8195840a129c17c408985420eb41d282e70af21e34044826700c609740da8bf7048e09cc6bc810f8a423af474f40898e762baa03cc07900b6022206cc2010136028c1e383c50e761d1c3c680d901e20be419382dc81b31b842d487bc813f0e946cc8b0507220ba4176833f0d0902463008173014209bc036809b01a208043c686a5013e00fc0a3800b032a134c266807d03a60ee4051816307860f141e382bf03da012475d80d900ae0e946cc80910d0a03fe0e4880881b305ec19680b701fe1a1c08780d883db0394831831301ea07342f141d381360344100809f036106560688201013e051c04d878d08a9027e03682f100da026c06882010f1a177c179860102e6028413780d10d4a003404f83b9047e05ac0b1400d847e2d4c15c92250ea209f413385f700c604c4109800d017a1b2417e8184813f01b4068809b013e015a0bfc2bf17420f4c0f680fb061504360a8823f021a0bf41e9816a827b028c02b878d01e21efc25380d70db61b8c09e820b02260e520a7c73905b9035e3c6820507621efa04fc11d0d561aa4078809f0092028c05b832d1cfe320400e820b0c060ccc276409f823a08043c685df01e2020c04f85870416035c0678ed101e9035e0a8814f0e92139400e8332813f18040bf808301f213cc3c680f11cfa08541f684f1034602e4730829101ea204c06780990146120404f80d6815f0124058818481431804036809b01a208043c681730d561aa42ef80f103a602840c885a10b5616a4057805704560b940ca821f05f208b413b874905be054213bc5df09a209dc027883308c509de1c6835c843f0c9c10f82b31e4e068c19e41958f1a177c37187b70e9217ac2698194845708040fdc147001608aa0cac0f105f2004c10f81a31e4d02be100809b01460ef40d8820101460ef40c885a10b5216ac2ce878d0c0206540a880af18a6342c22480991bf607ec33881cd05aa2c5a057c099047e489405180f10ea217dc0c481850a3e02f4054811b025a35f413882f9015e2c720c4c23f0ea217dc9128d9124c61b24140818904fa099c71e8cd700c5065615b82768143026c300817301a201b40e9835b0bbe0ac40ca80a100ae0bdc17f82319c8e2cac33881e507d603b421e823103f603aa17fc0a304020d6c35280f5049e012419b8c830af23c7c3d942fd84ca096c015424f856e0d04161828911f603945f4824e85ef08043c682f380fa04dc61840a1832a080405082e505bd0bc6267857b05b90b961de80a2814301f409b80a085bf028c5ef8e550092033c07a42dd8bc2020a159c0b909de180c7934195832a0802158c09b01a200fc64c8200853f1e3455541d38136074c100800b0e7608ae67980a283a70a9402b82b106b6039c159873b0542080405181d3045509de2ce8191047e1d4491281e98bee07a2115c3bd0f1a3d7c6798205094e16740c886e3002608fc1ff8751244a07a602180eb0309074e39d803683632e9401f41a5961601f20bcc293241e00420bacc211a8a4a4c140416b94ae04ac2fc81990bee096c0988458827b05e40ba83608227015c18a814f023e044c07a4123854a0ef43c683630d060d72068c06d01a2047629b8082822f039c3a440d183fa133c06840f7807e22ac04140d183fa15ec6218082814f353432887290df2306404ec4f91c2d024619f82b70f66495417483ad03622f140d240278e0e04f2007c6a505b6003c01384f907ba020608187db022e2c1c14f4027a186003e00d802715e213e43838b31165e12dc077817301ee003c048402780361a9416d80810f9603440538027013a05cc07b887b13be27040e9877511cd02761a087cb09f20adc0fe8d2503e60aa408e83090246027422380ee804f1f2c06880a709f21a94013813d81de12ac0f986691a2614a2053c3dd09f2112c0f480a70c9d03463e587cd09f21d2c2f68043004e112c068402781ee009a021c5f90bee0adc1a0876d213e010a040c01b05b60adc723808102d617b41154081827a3dfc3eb901d010200aa0b5c2db00361bcc0b587d6845705cc07b81d304ed05ae72382b702d6) (ReplayFast.packedGroup 6 0xbe01e86690bda00ec017859d0b4222cc11f8274805f1e34017403b8f6a01b43c6807d032204dc266802f8f7a1a043a440258042005c01e801500da1ed404d80f1027204dc0a8802f004a161424385870075009600b803d002a19a40108025002e0054002809b0f6a04e409b803d02a200bc07a85ed00da03c426b82651166028c08f8383059e02e402a823d0075015601e86a508fe212a017c2cb0bda093412a86af04b2021472c866909ae070c076818d05a62ec418a83b907ea028a012c09b0b42028c1c181228043005400b803d0d4a07cc02b866d0bda026c051802510f602640108648804b00f40f9805700da1e343da86db11ee1bd401180a303ca009413782bf02e2303c18980b1009100961de8bdf16160124067807c804705440b18d348043073402a401580da1ed40028017007a026c352803f0046009401780a1012202140458585002a0a6c9538096802b01b43da81470016026c01f80a1007a00940488085004216143c68dcb0772058c15f906315f60e448e78014804300f433b8020812f19dc39984af0e560a34143837b06ee04a43a68bb30435024611f8c4b0cee008403c8129026217c40e8861f0436125c14940798cee0a040d6827d04ce074423c927b00c612a414e828e80d71e643528579090e161c3d9838106ba094401d402f84de0014012809b001601b401f87b5028e00bc26984d119322e942d485ab0bca1e341e5832500261ffc1178462804b026c01f85e50f6a051c14f806c8047002c01f809b0f1a005c01e802304de02840128a91047e0afc52b80c90be2067c2a2813100d60a0412d82fd02e22f82035c23f0192295c2f88131057e067c054807305c201ac6f040258f6a058c0124073847e0afc52b80c900f202cc17e9195122e06b2038d07d0f5e01ae133907e805f17943c68748804b211404c40238f6a07ea010c5f31ad500560b0879e800b005402480a3004603d419b802102f6005c0368ebb000a015c05b8c5d004a121c24284f0804b08040518c950e8e03c401d85871799001600b803d002a3aec03687470d4a00bc0dc80050bda19a430f8419004a01ac04240258e8e13a42bc857b16a6091c69280e6800b0084100809b007e2e940108201001600fc00b803d005e070416580151d7601b401180f50146012404d80f10d4a0ee41de826f004a0014042402596a62c140a08091039100161e183bd0e8e1ab42c2806b09d602d404b841f06ce0ad44158005030e0a2c012402f802e00f400a8ebb00da008c01082010e8e1d1404d86a51dc600fc00580730ca2020c03b8ba502c601c4042806b146e106403e802f0c4901ce01f806d04021a94313841900d602145d280718402028c1dc83bd02c603fc137406b8b0a13a2011c021040200540518747002e00f435280230cee01b475d8c950b0a015c0df8c5b0c4d00be0cf81588047005c04280a3002a01243a3803d0d4a01b40118057054a0cb405b826f005e06740358b090f6501be13e81c8805f015c0368049005e41fc3d9806b8af22f32017cbcd0af215ec33b86270c4210ac245874b0be604c40084023802a3aec0368017010a008410080a30e761d1c01e86a503e606fc005802319e609ba011cb530d1a15e453e4021802a0a8400b803d0d4a008404c80e70546015c01181bf005e02145a983a50d1a475436b839100d60184615402f804202641518057002e00f401181bf03fa00543a386a50afa19dc313841910ae01b2011c02101320a8c02b80e7055a00540fe80a30542026c0858023010a15f435686af009205ec078806d1d76056c01780b5059a0412011c3a505d20b9c1c8805a804307f401080a300da15ec0118799005b00c4660826e80470824042402183fa005402480a3032203cc036401580da047405182a1002e00f404d8021002a0804011857b047e3d1401f8ba507720ef40b1906304de039452b8cad062617c40f8828302620dfa011c017005a00541008021007a026c352802300de093412a825700e201ca05dc23f1e8901ce3a386a509d2106463d81b080e31d1c15083b902c63ad483180e505860c5407a8313039a1c3427481db040d008e3a3802280df0804051806f0e761adc06b883e80df03c41dc81630586015c3a39287007500b600a80210146005c3528585047a1e6404582010e7600f404d8057005a00fc005806f02c6372a037cf77058500b60f985ed0cd2344c5bc8eb70a1900560108017007a01c405d8057005a005c03880bb00ae07f43cc82ab0af600843a38745054200f4352803102b613a40558419052e3e6c0ea8d91178a02a403987510132050c07a801503ee00fc03787cd0a3e10dc7c9808280df3e6c5e281d51b2207f4890806300de16742df85d1052a065a037c7d70a3e1be44354015828607f482b80c719fe2f140328f9b0cd21c5403781f514f6017c00a837e81771e646ec82a304de00c404c40718042005c01e808500e2015c1518209013101c606c802d81ce0d040c040218e761d1c1508017007a1a9403e8191004202140388057005a08040fe857b09d613a427d80ab0832032c7cd80bb01ce03661d28ce881770d0400782ba805b00840388057002e02140c8807d0e761d1c35280d916a602ec2bc802c81b30644051873b1ebe09ba05dc4f7093e2d4c2bc84e908ae100405d4071802e02140c8873b0542)) (q (ReplayFast.packedGroup 6 0x133403e87390306026c002820101460034034809902c6132c03684cd00fa489439c8201007a028c078859d0046022436d833d039e03d433883f918a606240c2834b02fa012c0ce860a8097314c05e82ea8007017401e809b000a01b410080a30006057409b800d00ae012c067810d01ea3954137404b80ae08fc0518049015e3c6c12d82fd04de05c40cc817e801b08fc01e806d025203ec15b92250ea2096c13285f70c7e03ac56e812301e9000e006805d007a026c03682010146000c11f8095013e3d7c02581f104dd025602e809b001a0422001c62904021e3401e806d014601f40848057013e2b340ab82231d421ef47af804b04f210dc36d86e104de0ee4160811310860afc065881301ea03e406a8003012a213a084c20100d2028a006c05d007a08042ce8191047e00340ae87b9025204ac1028056801b01740c8823f0b3a00f404d806d0402028c0068057013e04ac13783bd05bd027e02b82010146058c04c81930546094c736813c801b01740c8823f0b3a080404d878d030604a4006811680d31e3456680991ebe012c13783b9013d017602e89b113a627dc29c820d0b7a30344c3810913fd017603481cd00ba00a40f48211139107a602e81cd03d200a4108c53903ef33440f0c57b0f1e1f041f885d2839b01740e681e1135632644d441e1839a0174014828503ee315429c911703c241b428a893104061b441338b53046507de14281f704150736034805d039a08444f8878d187e2f2c6689117125e0c54070865100860adc3a882d3048d08460e6821117961f0c6689117062a038432882b705a6091c3a88043124d03ee11f82b702521d440cc82fc8197088c75080cb086e0c3442180fa84231f0c2de897483e30ee40b541cd83d2272204fc2bf074a027a090ce67181901762d0805c811f399c8c0405d811e04844d089a700ba26a2090c08f0242038466880e103e22722090c08f0242073445b911683ef14e460681f683bf077c66841f78b7a25fa0e6c9cd1392272c329901312ee2e941dc83bd039a2632047c0690242167404789c903ee272411f8129041716f44be408f8242167404780e10415023e11f8129011e082e66881e98f8626ca090c5a51422275c0908c0d221104862d289c503ee16944e281cb0052048492d8cf30396169436d8cd10676056483a8207125504862d289c519a2056483a8671024104a691282b703d21d42006c23f244a00341d28a4302523e3202cc0e100b1081e021887a80df422458a806e8153099c054420585be09ba07ec6c10d3a1a6c4658e6f01f907ee7ad827d04ce38f471641f781c233420fac3a50f5d01c683e807104fa2bca0f8cbc1139507868c0801f03c107be191898683db0c8c32240618fe202d40308c1083af0ee40b181cd8572073204fcd991c8e027c34291c68237046c71940418bea0ae41d281d719fe01045e282430c31076e6298f9b180d075e1d281d6808333fc0208bc50806090c5f141d5899e109c2bf40b58fe202d20e9c24719c9042e60388ef038e06e4060810b05cd0736161809e838307046c1406b848e01aa0e4c2bf21b60c4a0e2c9ff23d62e220e1c7db1a361bcc0da86711662142c14d8494836b1f6c5788d1b092232ba0d9c0cf009104ae52b85f9025504be65880988257295c09585f707a60f540758d7d0a3d0046124801101ff03fc09787fa832f0ef492d8232832b47ec119418783fa0a6425984b5225d05ee0088c21050105ce2d0823282db27dc60689fe82cf2a4401f416193620ce44aa415b8756146a0acc19103960c8c164408f8646023c4be406980d2028a0aac2d523fa028a091c1550105041e5358516820b1da45a740ff825203bc687813081df092c2fd869a81b317e468640c98896032206bc74d0bf604c41be40c9895a1d5a059c5f50dfe02ca05ac0b50d3502e634d859b016b092403140b384be1a6a058c5ed16f102a61248292812f04a40084091a0fe0de2035c131050100ee33485ed11ee21ec0778fa522fe111c42f4025868218aa010c0190bee11245e28416802f17b433484d6802b01b42bd80099906028a002c0a30136008401f85e5002a08040fe8793000a005c01e86a5004a02143ed880319d2053415e802d0412050c04c826f17d6233c07a8677001100b60b6806c804b026c3cc8015040207f4036857b01460084002802d0049009e1a08fc703b1009603684cf007e17943c981670e91008600b803d0bda005410086a5004219a477181f70de603bc01284ab1d6d0096131872d04221c32010c017007a005410086a50596003c0f985ed0cd23b8c0fb86f3037207bc0138a9d1d55005600b803d0d4a00540128057004200ec0dc8ee28043005c00a802500ae00f401086a5056e314c02ac5ed0cd2184c30f403b802e001404d878d00da005401d826f00aa1a9401e80d10bda19a430f8419180e2fd403e405581e2161404280a3077a01aa01dc017004a015c00a806d007a1a9415c8ee30372015401d85790b0a2d4c0424055899a301c03e403b802e00f400a85ed0d4a19a430f841901a213a4036402f85720e945a9805b0366050415e4025802e00f43da802504de00542f6809b000a19a401d8b79005e054426b82bf02e203b45d88a48805f005400b803d0cd217b404d800500420094137803b00da00bc26584cf04ea22bc459826509ad) (ReplayFast.packedGroup 6 0x2c03081470402028c029826f077a2dec03082b70d7616740c8805f047e38f460887511c1209f42fd80eb00c614646eb81d900ed002e00b820102a2058c005801116f609ba008c0030d76004400186bb01fe41fc1d3824700460054586824101ae450200ad07f06f608ec01787b28017005c04c800b00ae0a8c0c98151007a01b410080f1000616740c885a90b56017c11f8015007e1774011826f0f22007a011c6bb01fe41fc01d81ad0476092c0de401582a2000c35d86eb0bea008c34e869b04de3fe4003867117420364396829d0489002e00b816302a20804001800b002a09bc3c88039062a055402680550f82017e2ce8191047e02a202ac1fb0d7638f4608827d00c60a740ad81bb041e0b9c0c780bd0e9a2a2c1258e05044100e600b820100060054137879102c605443e080170402000c00a826f0f2200f4005803f0bba039c04c815100da03c42d485ab003f1d241c9862e802f000c014801700a6007c4d38989214e0154168401f800600e4001801700a6007c1de8e7703c60b6402983bd03c60184367401f80ce14e4035801f00d6019c29c8003002e334419c833b00de1e44606894b00be24ba037c0530dc901ae033853905b2019c29c8003002e014c03089950f22460419c833b129a24c402fc2031696092413386bb00be06ac3fd81651c2d018635d86eb0bea051434d826d04d2017e608805f01521d2c03040678006005c02980291392263402a81211395015635d86eb0bea29dc34d8007049205141348c1080a71aec07f80530023099c12480111576091a029c2d7057e41fc1d3837906fa091c1ea823b0056018c12f827d012d00ee0548281005f09f403140179cce005c16c402380061aec37585f50d36092407780ff10c605dc05c82c520fe0de4586827d00d5005e0058017003b0b444d340178016036a00ac6bb01fe0e945a98bf704fa099c549400b80061aec37585f5016629a4077869d0492314c71e8c1104fa09fc13d80b5017208e412e823507c60bb401580bd246e019c0b74003802a034400a809b0402002c0b3801500da002c2bd84cf00061b2c62d8c7a8017005404d82010f1a028c001800b003a09bc1de81b10402005c0d2401d8016005404d82010006007401f80710141007600b803a8017005404c809b04021e34051800300462c4c566800b00fa167400e40159cce015400180151362274c88c918118aa1944070816100a624e200ac02f00aa0054014800300de44648c080e100e605cc15b831500ea267c332894080e700a42d081e080df00a427a405383fe07e2017c055000600bc8c080e100a60582017c01500de00bc03989ab0af6168468885d307e24602039c5a100522a440fb89a880df00543c780290b4200bc2ea87bc805f005400186cb1cb219a42f6802f05b10156733801500aa01bc02ec9b100ba274a037c4c51a21015602a800280b32e9c4d040558d9646046c2831501c20554528862b092e148a00ace670029012e32d8944802b00a400a8a0500aa012c190899723f20b1c3e080890b3a01cc003404b8096015600a81df1399012e03d82d880771b2c01d8e58803b08fc365866918f602ec0588d4500a9005616c80150006012c00e801700e201bc04a401d802a012c00e800313c201e404a806f00b102560b0918080df01bc3658b3d24ea473c291874b0f52025203cc015003a278400182d90d962d4c2bc827d04ce2d140e08062802b012c00a808905b101ce11f80030d9619dc039874d024a187c21581d1043609f41494073847e000c36580790cee005c0388cad0ea217c40cf91950342049c09681a90e5a0a745f8806304ce1eca038c23f195a0afc52b85f1033e04c4038806b05fa0f4c5f0407180e21ea403940898006005c01486cb0112027c2ce8232813f08fc672819f03fe0612044c3a500e62d4a00bc23f0176005c092826501da2bba00ac2d90006012c00a802900f602240e582328113012c001801500f600a4044409582ea05e2044c197032901ee00186cb00a62d4c133802500d302b48c0403b98f617b43348a57048e07ac0db818b185a192401d8c050391012e00e804b136201762de898680970b64025878d00ba26a436e822500060ae41d2807a80bb012c00e85bd12fe2e2c4ba404b8006012c16c40559cb206342f686cb052606b413e8267014a086c02a404b8d9607cc24d401da48a26844e98003002a175416c878d00521ef42d289c5047e33940ff8bcb1251005672c85ed05b206e40e9400380ba003400140138402168400a80490086033c47d824f03d6318a006c06d05e200f2001c05d0402026c001803f0016003474f823f00463aec625810e801b01741008003001600fc0a3803d013601b405180690996134426980a1001a012c02b808901a632642d485ab016e0cb400e801280d301741008003001600fc0a3803d0136001403680a3014208fc0258057001a01a4044c0491896039428f84371e26020a034c0f1016e2e1c276842507f9012e02e82010136000c0a3803f0016028410080a319e634d40eb826e801b008c100400380ba01b408e805d0306026c002806d0146000c2658739099a01f4006804b00d209bc095825b02e205aa034c05704020ef40038bdf0365012e02b816300da00f410080a302fa012c0d1860a80971ce4078833d0111003602e806d0006))) (q (q (ReplayFast.packedGroup 6 0x34440bd401d811e008c00e83230189017e0f789b080bb41d429381e706722512028c00b056e07fc029401f92620cec4d44019811e007c00c800d805a0ce40064019811e007c0b0801920ea490401383390cb626a2013c941213a251200cc00b011e02b40ec8289058600641f58be900a2017c02e9209004d017602e805f8afa078c66090a680a3039411f8b9c803f007c00582b7011e0c5473391190ca201440299275037e17c401e803f085a189a028c0510ca64ada014c0291a8d0176836911880b746040058cc90bda14845088bc5035e041a02cc037187213fa015c00b15521bac2fa867117422de406c83f91c5200ac5e280bf01d1015e00582c311f607ac31f80bd2381015600585ed1a25014e6b1800a809f013c4dd8665129901469168fe080430b2c005401f803e0082025c09319a2012c8ce40118b020042027c65b0cb2250a01acebb1b09007e5c5801e8003006c0004003800600d2018c00300610006000845a8093000c3ba40418006414a01fc0030edd00f600191548077000410e403980022a7a01bc003011500ce0018984805f000c042402d800626ba012c003126d008600189fc803f000c4e0401780061b62009c0010f35004600087a2801b000c4a9400b8006002c051808500ae01b42c2823c8017038404740098cbe26ca000c0030001001e45b925c8007000c00580d080070034001800705b607f4004801b19d2200c008809b029a02643c982a3057a2fac0998017007e17940164011801a000c6748803029a006c00381fd04120af40278bea801b000c006800b9cce002616c80078012001c06840098006002c1048007001200fc00181fd003e09bc04c806d002215ec26780a3119e13a407a84190d96148a004c0110006002436080128013001c001801103fa01b42bd80090015007e001800b002f1f6c0a14011800e000c006c00d03f9002e003806d000607f403e8017003e002c008401f800e01b403e819101ee001c00880030322028c08181fd00da15ec15b84cf01e601241a0804319ca0aa43334017807e0f440414011800e020c003800303fa01b4267809900fa064445f8049115600fc3ed81010369001e733801700220adc00180072302446418a86511f8e007c0568fe704c21b5406e401f8ca20adc8e7927520b205243a58a430fb6185429140178022001c005c6cb0015005615b833f00e9004e2f786fd026a07cc34e80c7054e103473781db1ed1004600391811b0a446418a81550ca206fc0438ae30fc90026004800303fa133c27484eb083202ac0088c0718a600840c386d5091a08a43d94011838e328c7cd40098bda000c1d282b905f61d440048c07094a1e9c0a58f9b092e1b5a004c3a505722d4c0858af2800f000c00d800303fa001c15b815f0fb608248448009134e27244eb8bcb125e0d043d583ad057a124c053400b80061f6c0cd90c3010213e2004c0070012305c4cf80030fb64224104815f056e07f462a91812232303418a8651075a290c15e849304321ca408186f9183202744984009800626840668c0d128a040c4e54007800e269c10589c8800f000c3ed8007000600244b98743128244640e18653135100260019181181a055419181c312fd001e84483a5057207d452191d50282016a001c003000e002c0048015014601b408e806d0402005c01e8011028e396453b88cb044d00463c785a1006e09bc2f786bb0f7a1f0436d83b90022004a00bc57b029e08041e6857b0f1e168410b82790ba2075417a40159cce002416c4013857e014404840118bde337c33b80fc80130044036811d00160adc00186bb002600240a3813715b619a403280168027001c008800b0012051c00981368013001c00882010146002401b826e8013001c008806d099e15ec10085a100160adc1d284eb001202ac61d80488023002c00180112272023c0b08abd14ee05b2008c00b00061aec00889a1214e445c8c08651002a269c2f792770c3e030c5a984970049005656386e9135229dc4a040119cce023c19c800b000e000c0398945157a29dc09d400b800e004400a80070022399c001800b157a126a005c151000e007c005802f014600dc100402fa542344402e4023a40e0c8c853401f802200560c9808e8017001c0058011814604bc100400b800e002c2628d111339002e02e800b0572000c35d8b53000e005418a83ad057a12342e38010802b002c001800700660104008c78f02a2016461f8ac70389002e02e85a1000f000c005801100a6005400f802f004604dc003803904dd008e02980228073000c005801100a60054070801f006600be11f8ada803f014c2f786bb024a03bc12586f10d42486c1b48f150e2a2b0a008c003001605440088015003e015c0c980a3040209bc1c181390cee3c540ce8d42803f000c0058011002a054400f8007004719dc93b401f92e226242de898c802f1bac6cb40158bde1aec23792771c0a09247378c111d9a00ba005c003002e028c100803d0016014c13783bd002a015c011801f023e03d453b8038803f014c137838304020ef400f8039828e2dea011c0170402028c001800b00a609bc1de801500ae2f7c0248791007a16740c8823f01ca147c01c811f01ea29dc011403980a609bc1c18201077a1e4400f8023922e046c0d6401f80a609bc1528a7718ea03d200ac0170006) (ReplayFast.packedGroup 4 0x473c93a81491fbe00f40df803f085a148a000c001001a023c016833b00490036010808f0022005c8fe800d03fa0074027800f1b3d0076008808f062a008c8fe8017003a060400540118016008c0478315037e023400b81fd00a219dc59e803314aa1a9430b8381002245640474023811e008c00b801b0092054c0064023811e008c00080328047005c7338aa100161bcc1034001802e07f42be8000803b017488c401983da01fa00bc08f003a017c2628019006e00a4005808f23fa19c4019804d062a005c03a8cf51f8e1d3c6298405004e008c28f4017802e1b6c01c4017801619c41fc80d918a602f400b803d22f5005e33880410e621ca414e802b002d010606484c88077069c92e402781c6037c6c888f71bf500760058019011e0c5400e803b015a010c15b80270cd201540238059169e041406081150231009e00e8a11011e0c5400c803b001a41d40b0802706721ba44d3403b80160adc33881e51c8e2cac1f58cdb02d21fd40219020803b002c15b8019011e0c5400e80ad1d6a0a2447d83eb17d207ac5e280e515de015a00ec231001500660478019098a017c00e808f00be00a60ac803a80471674014401d80460072019c02d064600ca011c00b011e01348fe83150cee2af40df808d19922884689808714aa0bbc5e2813f0082)) (q (ReplayFast.packedGroup 3 0x3400d80310069001e0068007015a012a003c00d1d76361492e8651000e00840068ebb008a008c0008019003a005c088839115f646041dc8795003e2e940ee400d8002004400d80310032003400791fd002a19a402d4015800200340088019003600c400791fd0095002e00a800a80472af400540219992002a00ed1cf0015006615c800a802f0cfc00540118016003400082b9001e497402785ed0ca2015402c86cd0c560c54047400f80160d2c0df808d00a50036006803a801300244e4400d801a399c88c801923010036733911900160d2c00082b90ca222dc6f281e50086336a000c08f001a02b402680010016) (ReplayFast.packedGroup 1 0x1c00080a300da000c2c280050025001e0178001801a3aec0348007000200340058034800f497403f800918aa4974006892f0cbe249a000c0070002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h48 h58 h64 h96 h100 h106 h112 h120 h122 h123 h125 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z958,Z4159,Z958,Z958⟩,(R u1 Z1644 1),Z2541⟩,⟨⟨Z315,Z3925,Z315,Z315⟩,(R u71 Z1146 71),(R u6 Z1915 6),Z2701⟩,⟨⟨(R Z551 u140 140),Z3997,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1354,(R Z2196 u171 171),Z2845⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4072,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1481,Z2335,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3553,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z999,Z1704,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3945,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1216,(R u7 Z1967 7),(R Z2751 u125 125)⟩,⟨⟨Z609,Z4017,Z609,Z609⟩,Z1381,Z2223,(R u120 Z2900 120)⟩,⟨⟨Z849,(R (R Z4091 u96 96) u106 106),Z849,Z849⟩,Z1512,(R u48 Z2385 48),(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨Z163,Z3817,Z163,Z163⟩,Z1045,Z1763,Z2633⟩,⟨⟨Z459,Z3961,Z459,Z459⟩,(R u121 Z1257 121),(R u48 Z2016 48),Z2784⟩,⟨⟨(R u70 Z668 70),(R Z4035 u96 96),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1404,Z2239,(R u57 Z2925 57)⟩,⟨⟨Z889,(R Z4111 u100 100),Z889,Z889⟩,Z1540,Z2427,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3907,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R Z1825 u164 164),Z2662⟩,⟨⟨Z506,Z3981,Z506,Z506⟩,Z1307,(R u121 Z2109 121),Z2820⟩,⟨⟨(R u71 Z721 71),Z4053,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1454 u157 157),Z2309,(R u57 Z3013 57)⟩,⟨⟨Z929,Z4131,Z929,Z929⟩,(R Z1581 u96 96),(R u57 Z2496 57),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z974 u148 148),Z4166,(R Z974 u148 148),(R Z974 u148 148)⟩,(R u65 Z1675 65),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3929,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),(R u70 Z1935 70),Z2727⟩,⟨⟨Z560,Z4003,Z560,Z560⟩,Z1365,Z2201,Z2850⟩,⟨⟨(R u65 Z821 65),(R Z4077 u96 96),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1485,(R u48 Z2343 48),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3633,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1003,Z1716,Z2594⟩,⟨⟨Z417,Z3949,Z417,Z417⟩,(R u57 Z1226 57),(R u71 Z1988 71),Z2759⟩,⟨⟨Z616,(R Z4021 u106 106),Z616,Z616⟩,Z1385,Z2227,(R u120 Z2906 120)⟩,⟨⟨Z860,(R Z4096 u96 96),Z860,Z860⟩,Z1517,(R u48 Z2390 48),Z3200⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3866,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1054 u69 69),Z1786,(R Z2642 u123 123)⟩,⟨⟨(R Z473 u106 106),Z3967,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1263,(R (R Z2059 u100 100) u112 112),Z2788⟩,⟨⟨(R u70 Z676 70),Z4039,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,Z2243,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z896,(R Z4116 u106 106),Z896,Z896⟩,Z1547,(R Z2432 u112 112),Z3245⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3911,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1100 70),Z1883,(R u120 Z2674 120)⟩,⟨⟨Z513,Z3985,Z513,Z513⟩,(R Z1318 u122 122),(R (R Z2138 u58 58) u170 170),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z729 71),Z4058,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,Z2317,(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨⟨Z937,Z4137,Z937,Z937⟩,(R Z1585 u96 96),(R u57 Z2503 57),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3425,(R u65 Z26 65),(R u65 Z26 65)⟩,Z978,(R u65 Z1682 65),Z2570⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3935,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,(R u70 Z1944 70),Z2736⟩,⟨⟨Z575,Z4009,Z575,Z575⟩,(R Z1373 u123 123),Z2209,(R u120 Z2888 120)⟩,⟨⟨(R u65 Z830 65),Z4081,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1491,Z2363,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1027 u5 5),(R (R Z1743 u100 100) u106 106),(R Z2618 u179 179)⟩,⟨⟨Z431,(R Z3953 u96 96),Z431,Z431⟩,(R u57 Z1234 57),(R u71 Z1997 71),Z2770⟩,⟨⟨Z625,Z4026,Z625,Z625⟩,Z1389,Z2231,(R u120 Z2910 120)⟩,⟨⟨Z873,(R Z4101 u96 96),Z873,Z873⟩,(R Z1529 u96 96),Z2399,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3898,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1067 6),(R Z1796 u100 100),Z2647⟩,⟨⟨Z490,Z3973,Z490,Z490⟩,(R (R Z1293 u58 58) u154 154),(R u57 Z2072 57),(R u120 Z2793 120)⟩,⟨⟨Z686,Z4045,Z686,Z686⟩,Z1421,(R (R Z2273 u100 100) u106 106),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z902,(R Z4121 u106 106),Z902,Z902⟩,Z1555,(R (R (R u48 Z2456 48) u64 64) u176 176),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3915 u100 100),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1110,Z1890,(R u120 Z2680 120)⟩,⟨⟨Z522,(R Z3989 u96 96),Z522,Z522⟩,Z1322,(R (R Z2143 u58 58) u170 170),(R u120 Z2836 120)⟩,⟨⟨Z739,Z4063,Z739,Z739⟩,Z1466,(R Z2325 u125 125),(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨Z947,Z4148,Z947,Z947⟩,Z1593,(R u121 Z2522 121),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,Z986,Z1693,Z2580⟩,⟨⟨(R u65 Z396 65),Z3940,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1193 120),(R u70 Z1950 70),Z2745⟩,⟨⟨Z579,Z4013,Z579,Z579⟩,Z1377,(R Z2219 u123 123),(R u120 Z2892 120)⟩,⟨⟨(R u65 Z837 65),Z4087,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1496,(R (R Z2378 u106 106) u112 112),Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1037,Z1749,Z2624⟩,⟨⟨Z440,(R Z3957 u106 106),Z440,Z440⟩,(R u121 Z1249 121),(R u71 Z2003 71),(R u120 Z2780 120)⟩,⟨⟨(R u6 Z644 6),Z4031,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1393,(R u48 Z2235 48),(R u57 Z2921 57)⟩,⟨⟨Z880,(R Z4106 u100 100),Z880,Z880⟩,Z1534,Z2421,Z3230⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3903,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1077 6),(R Z1820 u164 164),Z2655⟩,⟨⟨Z500,Z3977,Z500,Z500⟩,Z1297,(R u121 Z2102 121),Z2804⟩,⟨⟨(R u7 Z704 7),Z4049,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1427 u96 96),Z2303,(R u57 Z3003 57)⟩,⟨⟨Z913,Z4126,Z913,Z913⟩,Z1575,(R (R (R u48 Z2461 48) u64 64) u176 176),Z3291⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3919,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1130 7),(R Z1901 u69 69),Z2688⟩,⟨⟨Z527,(R Z3993 u106 106),Z527,Z527⟩,(R Z1346 u155 155),(R Z2192 u171 171),(R u120 Z2840 120)⟩,⟨⟨(R u48 Z755 48),Z4067,(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1477 u125 125),Z2329,Z3098⟩,⟨⟨Z951,Z4153,Z951,Z951⟩,(R (R Z1611 u64 64) u160 160),(R u121 Z2529 121),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z960,Z4160,Z960,Z960⟩,(R u1 Z1656 1),Z2560⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3926,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2704⟩,⟨⟨(R Z552 u140 140),Z3998,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1356,Z2197,Z2846⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4074,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1482,(R u48 Z2340 48),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3610,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1000,Z1705,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z409 65),Z3946,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1220 57),(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨Z610,Z4018,Z610,Z610⟩,Z1382,(R u48 Z2224 48),(R u120 Z2902 120)⟩,⟨⟨Z854,(R Z4092 u96 96),Z854,Z854⟩,Z1513,(R u48 Z2387 48),(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨Z164,Z3823,Z164,Z164⟩,Z1048,Z1769,Z2636⟩,⟨⟨(R Z469 u106 106),Z3962,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u121 Z1258 121),(R u48 Z2022 48),Z2785⟩,⟨⟨(R u70 Z670 70),(R Z4036 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1405,(R u48 Z2240 48),(R u57 Z2926 57)⟩,⟨⟨Z892,(R Z4112 u100 100),Z892,Z892⟩,Z1541,(R Z2429 u112 112),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3908,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1095 70),(R Z1874 u5 5),Z2663⟩,⟨⟨Z507,Z3982,Z507,Z507⟩,Z1309,(R Z2112 u106 106),Z2821⟩,⟨⟨(R u71 Z723 71),Z4054,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1455,Z2311,(R u57 Z3014 57)⟩,⟨⟨Z931,Z4133,Z931,Z931⟩,(R Z1582 u96 96),(R u57 Z2497 57),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z975 u148 148),Z4167,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u65 Z1676 65),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3930,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1155 71),(R u70 Z1938 70),Z2729⟩,⟨⟨Z563,Z4004,Z563,Z563⟩,(R Z1370 u123 123),Z2203,Z2858⟩,⟨⟨(R u65 Z824 65),(R Z4078 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1486,(R u48 Z2345 48),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3635,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,Z1725,Z2606⟩,⟨⟨Z421,Z3950,Z421,Z421⟩,(R u57 Z1229 57),(R u71 Z1991 71),Z2760⟩,⟨⟨Z618,Z4022,Z618,Z618⟩,Z1386,(R u48 Z2228 48),(R u120 Z2907 120)⟩,⟨⟨Z863,(R Z4097 u96 96),Z863,Z863⟩,Z1525,(R u48 Z2392 48),Z3204⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3868,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1056 u69 69),Z1789,(R Z2644 u123 123)⟩,⟨⟨Z474,Z3968,Z474,Z474⟩,Z1269,Z2064,(R u120 Z2790 120)⟩,⟨⟨(R u70 Z677 70),Z4041,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1415,Z2259,(R u121 Z2942 121)⟩,⟨⟨Z897,(R Z4117 u106 106),Z897,Z897⟩,Z1549,(R Z2433 u112 112),Z3246⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3912,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1102 70),Z1884,Z2675⟩,⟨⟨Z516,Z3986,Z516,Z516⟩,(R Z1319 u122 122),(R (R Z2140 u58 58) u170 170),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z730 71),Z4060,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,Z2320,(R (R (R Z3074 u58 58) u64 64) u188 188)⟩,⟨⟨Z939,Z4138,Z939,Z939⟩,Z1586,(R u57 Z2505 57),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3427,(R u65 Z27 65),(R u65 Z27 65)⟩,Z979,(R u65 Z1684 65),Z2571⟩,⟨⟨Z368,Z3936,Z368,Z368⟩,Z1168,(R u70 Z1946 70),Z2738⟩,⟨⟨Z576,Z4010,Z576,Z576⟩,(R Z1374 u123 123),Z2211,(R u120 Z2889 120)⟩,⟨⟨(R u65 Z832 65),Z4083,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1492,Z2365,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,(R Z1744 u106 106),(R Z2619 u179 179)⟩,⟨⟨Z433,(R Z3954 u96 96),Z433,Z433⟩,(R u57 Z1235 57),(R u71 Z1999 71),Z2771⟩,⟨⟨(R Z627 u69 69),Z4027,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,Z2232,(R u120 Z2911 120)⟩,⟨⟨Z875,(R (R Z4102 u100 100) u106 106),Z875,Z875⟩,(R Z1530 u96 96),Z2401,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3900,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1069 6),Z1800,Z2649⟩,⟨⟨Z493,Z3974,Z493,Z493⟩,(R (R Z1294 u58 58) u154 154),(R u57 Z2074 57),(R u120 Z2794 120)⟩,⟨⟨(R u7 Z694 7),Z4046,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u96 96),(R (R (R Z2275 u100 100) u106 106) u112 112),(R u57 Z3000 57)⟩,⟨⟨Z903,(R Z4122 u106 106),Z903,Z903⟩,Z1571,(R (R (R u48 Z2458 48) u64 64) u176 176),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3916 u100 100),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1126 7),Z1892,Z2682⟩,⟨⟨Z524,(R Z3990 u96 96),Z524,Z524⟩,(R Z1343 u155 155),Z2170,(R u120 Z2837 120)⟩,⟨⟨(R u48 Z746 48),(R Z4064 u96 96),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1468,(R Z2326 u125 125),Z3095⟩,⟨⟨Z948,Z4150,Z948,Z948⟩,(R Z1608 u160 160),(R u121 Z2523 121),Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3488,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z988,Z1695,Z2583⟩,⟨⟨(R u65 Z399 65),Z3942,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1196 120),(R u70 Z1951 70),(R Z2747 u125 125)⟩,⟨⟨Z580,Z4014,Z580,Z580⟩,Z1378,(R Z2220 u123 123),(R u120 Z2896 120)⟩,⟨⟨Z840,Z4088,Z840,Z840⟩,Z1497,(R (R Z2381 u106 106) u112 112),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1039,Z1751,Z2626⟩,⟨⟨Z442,(R Z3958 u106 106),Z442,Z442⟩,(R u121 Z1251 121),(R u71 Z2004 71),(R u120 Z2781 120)⟩,⟨⟨(R u70 Z661 70),Z4032,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,(R u48 Z2236 48),(R u57 Z2922 57)⟩,⟨⟨Z882,(R Z4107 u100 100),Z882,Z882⟩,Z1535,Z2422,Z3231⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3904,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1086 70),(R Z1821 u164 164),Z2656⟩,⟨⟨Z501,Z3978,Z501,Z501⟩,Z1300,(R u121 Z2104 121),Z2806⟩,⟨⟨(R u71 Z714 71),(R Z4050 u96 96),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2304,(R u57 Z3010 57)⟩,⟨⟨Z916,Z4127,Z916,Z916⟩,Z1576,Z2488,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3920,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),(R Z1902 u69 69),(R u120 Z2691 120)⟩,⟨⟨Z533,(R Z3994 u106 106),Z533,Z533⟩,(R Z1347 u155 155),(R Z2193 u171 171),(R u120 Z2841 120)⟩,⟨⟨(R u48 Z758 48),Z4068,(R u48 Z758 48),(R u48 Z758 48)⟩,(R Z1478 u125 125),(R u48 Z2330 48),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z952,Z4155,Z952,Z952⟩,(R (R Z1612 u64 64) u160 160),(R u121 Z2531 121),Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3385,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z967,Z4161,Z967,Z967⟩,(R u65 Z1670 65),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3927,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1150 71),(R u6 Z1924 6),(R Z2722 u181 181)⟩,⟨⟨(R Z553 u140 140),Z4001,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1360,Z2198,Z2847⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4075,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1483,(R u48 Z2341 48),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3613,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1001,Z1707,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z411 65),Z3947,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1223 57),(R u7 Z1976 7),Z2753⟩,⟨⟨Z612,(R Z4019 u96 96),Z612,Z612⟩,Z1383,Z2225,(R u120 Z2903 120)⟩,⟨⟨Z856,(R Z4093 u96 96),Z856,Z856⟩,Z1514,(R u48 Z2388 48),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3825,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1051 u69 69),Z1783,Z2639⟩,⟨⟨(R Z471 u106 106),Z3965,(R Z471 u106 106),(R Z471 u106 106)⟩,(R u121 Z1260 121),(R Z2034 u56 56),Z2786⟩,⟨⟨(R u70 Z673 70),(R Z4037 u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1409,(R u48 Z2241 48),(R u57 Z2927 57)⟩,⟨⟨Z894,(R Z4113 u106 106),Z894,Z894⟩,Z1543,(R Z2430 u112 112),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3909,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1097 70),Z1880,Z2667⟩,⟨⟨Z510,Z3983,Z510,Z510⟩,Z1312,Z2124,Z2823⟩,⟨⟨(R u71 Z726 71),Z4056,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,Z2313,(R u57 Z3015 57)⟩,⟨⟨Z933,Z4134,Z933,Z933⟩,(R Z1583 u96 96),(R u57 Z2499 57),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z976 u148 148),(R u65 Z1679 65),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3933,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1156 71),(R u70 Z1940 70),Z2730⟩,⟨⟨Z569,Z4005,Z569,Z569⟩,(R Z1371 u123 123),Z2205,(R u120 Z2886 120)⟩,⟨⟨(R u65 Z826 65),(R Z4079 u106 106),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1487,Z2346,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3642,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1019,(R (R Z1741 u100 100) u106 106),(R Z2615 u179 179)⟩,⟨⟨Z424,Z3951,Z424,Z424⟩,(R u57 Z1231 57),(R u71 Z1993 71),Z2761⟩,⟨⟨Z619,Z4023,Z619,Z619⟩,Z1387,(R u48 Z2229 48),(R u120 Z2908 120)⟩,⟨⟨Z866,(R Z4099 u96 96),Z866,Z866⟩,Z1526,Z2394,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3896,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1057,(R Z1794 u100 100),(R Z2645 u123 123)⟩,⟨⟨Z480,Z3969,Z480,Z480⟩,(R (R Z1291 u58 58) u154 154),(R u57 Z2067 57),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z679 70),Z4042,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1416,(R (R (R Z2270 u100 100) u106 106) u112 112),(R u121 Z2943 121)⟩,⟨⟨Z898,(R Z4118 u106 106),Z898,Z898⟩,Z1550,(R u48 Z2436 48),Z3247⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3913 u96 96),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1103 70),Z1886,Z2677⟩,⟨⟨Z519,Z3987,Z519,Z519⟩,(R Z1320 u122 122),(R (R Z2141 u58 58) u170 170),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z732 71),Z4061,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,(R Z2323 u125 125),(R (R (R Z3075 u58 58) u64 64) u188 188)⟩,⟨⟨Z942,Z4139,Z942,Z942⟩,Z1588,(R u121 Z2516 121),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,Z980,(R u65 Z1685 65),Z2573⟩,⟨⟨(R u1 Z370 1),Z3937,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1174,(R u70 Z1947 70),Z2739⟩,⟨⟨Z577,Z4011,Z577,Z577⟩,Z1375,Z2214,(R u120 Z2890 120)⟩,⟨⟨(R u65 Z834 65),Z4084,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1493,(R (R Z2376 u106 106) u112 112),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1034,(R (R Z1745 u100 100) u106 106),(R Z2620 u179 179)⟩,⟨⟨Z434,(R Z3955 u100 100),Z434,Z434⟩,Z1237,(R u71 Z2000 71),(R Z2777 u56 56)⟩,⟨⟨(R Z628 u69 69),Z4029,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,Z2233,(R u57 Z2919 57)⟩,⟨⟨Z876,(R Z4103 u100 100),Z876,Z876⟩,(R Z1531 u96 96),Z2419,Z3211⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3901,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1073 6),Z1801,Z2650⟩,⟨⟨Z495,Z3975,Z495,Z495⟩,(R (R Z1295 u58 58) u154 154),(R u57 Z2076 57),Z2796⟩,⟨⟨(R u7 Z695 7),Z4047,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1423 u96 96),Z2276,(R u57 Z3001 57)⟩,⟨⟨Z905,Z4123,Z905,Z905⟩,Z1572,(R (R (R u48 Z2459 48) u64 64) u176 176),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3917 u106 106),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1127 7),Z1895,(R u120 Z2684 120)⟩,⟨⟨Z525,(R Z3991 u100 100),Z525,Z525⟩,(R Z1344 u155 155),Z2188,(R u120 Z2838 120)⟩,⟨⟨(R u48 Z749 48),(R Z4065 u100 100),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1471,(R Z2327 u125 125),Z3096⟩,⟨⟨Z949,Z4151,Z949,Z949⟩,(R (R Z1609 u64 64) u160 160),(R u121 Z2525 121),Z3359⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z35,Z35⟩,Z992,Z1696,Z2586⟩,⟨⟨(R u65 Z403 65),Z3943,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u120 Z1202 120),Z1952,(R Z2748 u125 125)⟩,⟨⟨(R Z602 u5 5),Z4015,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R Z2221 u123 123),(R u120 Z2897 120)⟩,⟨⟨Z845,Z4089,Z845,Z845⟩,Z1499,Z2382,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3794,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,Z1754,Z2630⟩,⟨⟨Z450,Z3959,Z450,Z450⟩,(R u121 Z1252 121),Z2005,(R u120 Z2782 120)⟩,⟨⟨(R u70 Z664 70),Z4033,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,Z2237,(R u57 Z2923 57)⟩,⟨⟨Z884,(R Z4108 u100 100),Z884,Z884⟩,Z1538,Z2424,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3905,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),(R Z1823 u164 164),Z2657⟩,⟨⟨Z503,Z3979,Z503,Z503⟩,Z1301,(R u121 Z2106 121),Z2817⟩,⟨⟨(R u71 Z717 71),(R Z4051 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u157 157),Z2306,(R u57 Z3011 57)⟩,⟨⟨Z926,Z4129,Z926,Z926⟩,Z1578,(R u57 Z2490 57),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3921,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),(R Z1904 u69 69),(R Z2697 u100 100)⟩,⟨⟨Z534,Z3995,Z534,Z534⟩,Z1349,(R Z2194 u171 171),Z2843⟩,⟨⟨Z760,Z4070,Z760,Z760⟩,(R Z1479 u125 125),(R u48 Z2332 48),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z954,Z4156,Z954,Z954⟩,(R (R Z1613 u64 64) u160 160),(R u121 Z2532 121),Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3386,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z973 u148 148),Z4165,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u65 Z1673 65),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3928,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1152 71),(R u6 Z1925 6),(R Z2726 u181 181)⟩,⟨⟨Z557,Z4002,Z557,Z557⟩,Z1362,Z2200,Z2849⟩,⟨⟨(R u1 Z806 1),Z4076,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1484,(R u48 Z2342 48),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3632,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1002,Z1710,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z412 65),Z3948,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1225 57),(R u7 Z1978 7),Z2758⟩,⟨⟨Z613,(R Z4020 u100 100),Z613,Z613⟩,Z1384,Z2226,(R u120 Z2904 120)⟩,⟨⟨Z858,(R Z4095 u96 96),Z858,Z858⟩,Z1516,(R u48 Z2389 48),Z3198⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3854,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1053 u69 69),Z1784,(R Z2641 u123 123)⟩,⟨⟨(R Z472 u106 106),Z3966,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u121 Z1261 121),(R u120 Z2040 120),Z2787⟩,⟨⟨(R u70 Z674 70),Z4038,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1410,(R u48 Z2242 48),(R u57 Z2928 57)⟩,⟨⟨Z895,(R Z4114 u106 106),Z895,Z895⟩,Z1544,(R Z2431 u112 112),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3910,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1099 70),Z1881,(R Z2673 u56 56)⟩,⟨⟨Z512,Z3984,Z512,Z512⟩,(R Z1317 u122 122),Z2126,Z2824⟩,⟨⟨(R u71 Z727 71),Z4057,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,Z2315,Z3052⟩,⟨⟨Z935,Z4135,Z935,Z935⟩,(R Z1584 u96 96),(R u57 Z2502 57),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3424,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z977 u148 148),(R u65 Z1681 65),Z2568⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3934,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1158,(R u70 Z1941 70),Z2733⟩,⟨⟨Z574,Z4006,Z574,Z574⟩,(R Z1372 u123 123),Z2207,(R u120 Z2887 120)⟩,⟨⟨(R u65 Z828 65),Z4080,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1488,Z2348,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,(R Z1742 u100 100),(R Z2616 u179 179)⟩,⟨⟨Z425,Z3952,Z425,Z425⟩,(R u57 Z1232 57),(R u71 Z1994 71),Z2762⟩,⟨⟨Z622,Z4025,Z622,Z622⟩,Z1388,(R u48 Z2230 48),(R u120 Z2909 120)⟩,⟨⟨Z872,(R Z4100 u96 96),Z872,Z872⟩,(R Z1528 u96 96),Z2398,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3897,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1065 6),(R Z1795 u100 100),(R Z2646 u123 123)⟩,⟨⟨Z484,Z3970,Z484,Z484⟩,(R (R Z1292 u58 58) u154 154),(R u57 Z2070 57),(R u120 Z2792 120)⟩,⟨⟨Z682,Z4043,Z682,Z682⟩,Z1417,(R (R (R Z2271 u100 100) u106 106) u112 112),(R u121 Z2944 121)⟩,⟨⟨Z900,(R Z4120 u106 106),Z900,Z900⟩,Z1553,(R u48 Z2439 48),Z3257⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3914 u96 96),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1105,Z1889,(R u120 Z2678 120)⟩,⟨⟨Z521,Z3988,Z521,Z521⟩,(R Z1321 u122 122),(R (R Z2142 u58 58) u170 170),(R u120 Z2835 120)⟩,⟨⟨Z735,Z4062,Z735,Z735⟩,Z1465,Z2324,(R (R Z3076 u58 58) u188 188)⟩,⟨⟨Z945,Z4147,Z945,Z945⟩,Z1590,(R u121 Z2519 121),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3446,(R u65 Z32 65),(R u65 Z32 65)⟩,Z982,Z1687,Z2579⟩,⟨⟨(R u1 Z376 1),Z3938,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1186 u56 56),(R u70 Z1949 70),Z2742⟩,⟨⟨Z578,Z4012,Z578,Z578⟩,Z1376,(R Z2217 u123 123),(R u120 Z2891 120)⟩,⟨⟨(R u65 Z835 65),Z4085,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1494,(R (R Z2377 u106 106) u112 112),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1035,Z1746,Z2623⟩,⟨⟨Z437,(R Z3956 u100 100),Z437,Z437⟩,(R u121 Z1246 121),(R u71 Z2002 71),(R Z2779 u56 56)⟩,⟨⟨Z633,Z4030,Z633,Z633⟩,Z1392,(R u48 Z2234 48),(R u57 Z2920 57)⟩,⟨⟨Z878,(R Z4104 u100 100),Z878,Z878⟩,(R Z1533 u96 96),Z2420,Z3228⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3902,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1076 6),Z1804,Z2651⟩,⟨⟨Z496,Z3976,Z496,Z496⟩,Z1296,(R u57 Z2078 57),Z2797⟩,⟨⟨(R u7 Z703 7),Z4048,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1426 u96 96),Z2277,(R u57 Z3002 57)⟩,⟨⟨Z907,Z4125,Z907,Z907⟩,Z1573,(R (R (R u48 Z2460 48) u64 64) u176 176),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3918 u106 106),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1129 7),(R Z1900 u69 69),(R u120 Z2686 120)⟩,⟨⟨Z526,(R Z3992 u100 100),Z526,Z526⟩,(R Z1345 u155 155),(R Z2191 u171 171),(R u120 Z2839 120)⟩,⟨⟨Z751,(R Z4066 u106 106),Z751,Z751⟩,(R Z1476 u125 125),(R Z2328 u125 125),Z3097⟩,⟨⟨Z950,Z4152,Z950,Z950⟩,(R (R Z1610 u64 64) u160 160),(R u121 Z2528 121),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3550,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z998,Z1701,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z405 65),Z3944,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1210 u96 96),(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨Z607,Z4016,Z607,Z607⟩,Z1380,(R Z2222 u123 123),(R u120 Z2899 120)⟩,⟨⟨Z847,(R (R Z4090 u96 96) u100 100),Z847,Z847⟩,Z1500,(R u48 Z2383 48),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z161,Z3810,Z161,Z161⟩,Z1043,Z1760,Z2632⟩,⟨⟨Z453,Z3960,Z453,Z453⟩,(R u121 Z1255 121),Z2011,(R u120 Z2783 120)⟩,⟨⟨(R u70 Z667 70),Z4034,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,Z2238,(R u57 Z2924 57)⟩,⟨⟨Z886,(R Z4110 u100 100),Z886,Z886⟩,Z1539,Z2425,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3906,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R Z1824 u164 164),Z2661⟩,⟨⟨Z504,Z3980,Z504,Z504⟩,Z1306,(R u121 Z2107 121),Z2819⟩,⟨⟨(R u71 Z720 71),(R Z4052 u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u157 157),Z2307,(R u57 Z3012 57)⟩,⟨⟨Z928,Z4130,Z928,Z928⟩,Z1579,(R u57 Z2493 57),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3922,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1144 71),Z1905,Z2700⟩,⟨⟨(R Z550 u140 140),Z3996,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1353,(R Z2195 u171 171),Z2844⟩,⟨⟨Z766,Z4071,Z766,Z766⟩,(R Z1480 u125 125),Z2334,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z955,Z4157,Z955,Z955⟩,Z1640,Z2537,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
