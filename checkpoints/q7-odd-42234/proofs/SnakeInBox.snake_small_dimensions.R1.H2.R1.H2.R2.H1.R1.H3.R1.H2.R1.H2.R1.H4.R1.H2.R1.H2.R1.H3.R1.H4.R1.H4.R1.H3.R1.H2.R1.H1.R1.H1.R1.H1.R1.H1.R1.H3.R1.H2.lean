import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2474032 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 69826438324271) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 3375481) (lf 6644129827) (lf 6644129827)) (node (lf 139100906021037) (lf 139652339056726) (lf 139100906021037) (lf 139100906021037)) (lf 119311441666201)) (node (node (lf 647215) (lf 17114833089) (lf 647215) (lf 647215)) (node (lf 828755251310133384) (lf 17046741118) (lf 828755251310133384) (lf 828755251310133384)) (lf 1613893) (lf 139103053766813)) (node (node (lf 30238650343447) (lf 3277083) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226791) (lf 15435874321) (lf 12819226791) (lf 12819226791)) (lf 58829040083011) (lf 15101305041)) (node (node (lf 4093878299) (lf 3342667) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136309) (lf 117659958689846) (lf 66524279136309) (lf 66524279136309)) (lf 8781650092566125297862) (lf 7583899689))) (node (node (node (lf 873787397950718084) (lf 7584211025) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 3359103) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638576148511) (lf 126459138850916) (lf 34638576148511) (lf 34638576148511)) (lf 1794139)) (node (node (lf 663569) (lf 3195139) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 1572999) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 53332690034767)) (node (node (lf 7896026202252887867526) (lf 3162411) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 864788446912544912) (lf 12886147096) (lf 864788446912544912) (lf 864788446912544912)) (lf 129207314768067) (lf 1876069)) (node (node (lf 14832345237) (lf 3359067) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297257) (lf 125356808634426) (lf 136901614297257) (lf 136901614297257)) (lf 1008921229322190992) (lf 13355938164155175485482))) (node (node (node (lf 1237127) (lf 1892535) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 11275378728) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200686117023) (lf 16912449648) (lf 140200686117023) (lf 140200686117023)) (lf 999920078253801626)) (node (node (lf 10403094675) (lf 3326217) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 917511) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 123710025195727)) (node (node (lf 119309428007063) (lf 3408183) (lf 119309428007063) (lf 119309428007063)) (node (lf 33538930286629) (lf 12886278184) (lf 33538930286629) (lf 33538930286629)) (lf 13758980293) (lf 7449927779)) (node (node (lf 12819112095) (lf 3195235) (lf 12819112095) (lf 12819112095)) (node (lf 34638710399003) (lf 16644571256) (lf 34638710399003) (lf 34638710399003)) (lf 1531274456545771540) (lf 68726792478765))) (node (node (node (lf 630829) (lf 16980484285) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 14630821978) (lf 1384489) (lf 1384489)) (lf 12953526449) (lf 53332555767837)) (node (node (lf 117108257235091) (lf 3522835) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 12482723857) (lf 3288719399) (lf 3288719399)) (lf 4899528773) (lf 9371950412022486253726)) (node (node (lf 87421711769747) (lf 3211583) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (lf 6375989323) (lf 6913040457)) (node (node (lf 123705863954585) (lf 3178861) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504365) (lf 123159530176596) (lf 33539064504365) (lf 33539064504365)) (lf 1540282755446358086) (lf 1135037413930598572)))) (node (node (node (node (lf 548883) (lf 140203773485287) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472885) (lf 128657491050586) (lf 139101174472885) (lf 139101174472885)) (lf 123709622493337)) (node (node (lf 1695889) (lf 16980582625) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 1187975) (lf 32438613270563) (lf 32438613270563)) (lf 46734412161093) (lf 139103322218701)) (node (node (lf 47832447049751) (lf 3277089) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 917521) (lf 1450033) (lf 1450033)) (lf 58829979607107) (lf 15101206689)) (node (node (lf 6241394717) (lf 3211601) (lf 6241394717) (lf 6241394717)) (node (lf 31339638497305) (lf 126456051843126) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192783) (lf 1925227))) (node (node (node (lf 303109) (lf 811091) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 3473791) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672815) (lf 138553766936676) (lf 69823216672815) (lf 69823216672815)) (lf 51133398278171)) (node (node (lf 1712273) (lf 3293443) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 14228185172) (lf 129205167022243) (lf 129205167022243)) (lf 8412634141899923931268) (lf 69825498701911)) (node (node (lf 18143619768341) (lf 3309867) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187619) (lf 119856968712216) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 59930162520101)) (node (node (lf 2214846491) (lf 3178845) (lf 2214846491) (lf 2214846491)) (node (lf 101716973658265) (lf 136351925076026) (lf 101716973658265) (lf 101716973658265)) (lf 6107603027) (lf 130857723322570))) (node (node (node (lf 79791760533807327459983364) (lf 25233924152) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 12214902838) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200551866543) (lf 139654889193596) (lf 140200551866543) (lf 140200551866543)) (lf 1810525)) (node (node (lf 29138736029715) (lf 3260685) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 16912449543) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 140202833862871)) (node (node (lf 7969822190145161576596) (lf 3211577) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464596172608782372) (lf 119858042454056) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 6912794663)) (node (node (lf 14966579355) (lf 3342691) (lf 14966579355) (lf 14966579355)) (node (lf 11584834534455804051482) (lf 117661166649416) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 121510599237829) (lf 68726792429645))) (node (node (node (lf 1679505) (lf 69826438225983) (lf 1679505) (lf 1679505)) (node (lf 3825541157) (lf 15301910628) (lf 3825541157) (lf 3825541157)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 99516339658901) (lf 3277077) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 13422362641) (lf 4228243499) (lf 4228243499)) (lf 119310502125765) (lf 1585320401457348688)) (node (node (lf 120407060603027) (lf 3547567) (lf 120407060603027) (lf 120407060603027)) (node (lf 30239992635415) (lf 123157382692916) (lf 30239992635415) (lf 30239992635415)) (lf 7449862223) (lf 7584145449)) (node (node (lf 123708011454621) (lf 3309935) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860061) (lf 14227996756) (lf 68723570860061) (lf 68723570860061)) (lf 12617996332616565440534) (lf 1957999)))) (node (node (node (node (lf 1335429) (lf 140203773485231) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 3219847) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905971869) (lf 139652607492186) (lf 139100905971869) (lf 139100905971869)) (lf 136904298930377)) (node (node (lf 1433759) (lf 139654890193120) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 11275395112) (lf 58827831861283) (lf 58827831861283)) (lf 97926681079912863791333380) (lf 9298167940976811344076)) (node (node (lf 87421443301523) (lf 3178789) (lf 87421443301523) (lf 87421443301523)) (node (lf 11215841098488869093392) (lf 16912449553) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410416455883) (lf 6778806339)) (node (node (lf 10805813403) (lf 3424597) (lf 10805813403) (lf 10805813403)) (node (lf 11511308765289750265880) (lf 138550679928886) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 62128917192777) (lf 59930565173323))) (node (node (node (lf 1351813) (lf 2089209) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 1089543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691405495) (lf 136354877866086) (lf 106115691405495) (lf 106115691405495)) (lf 12765570287955624935450)) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 14630838362) (lf 1417261) (lf 1417261)) (lf 43435608825923) (lf 69825364451415)) (node (node (lf 10330320810210796666888) (lf 3211569) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3691405331) (lf 128653061865496) (lf 3691405331) (lf 3691405331)) (lf 7315497035) (lf 13134568224772871192612)) (node (node (lf 2080595991) (lf 3318163) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184553) (lf 14228652116) (lf 136902151184553) (lf 136902151184553)) (lf 5839151171) (lf 130857655943338))) (node (node (node (lf 7379382255801213173892) (lf 16711884985) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 1572997) (lf 100617059360931) (lf 100617059360931)) (lf 106115691389105) (lf 53332555816989)) (node (node (lf 29139004497941) (lf 3211535) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 10200743953) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 1269787) (lf 3440955) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608667668) (lf 128654135607336) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 61029808136231)) (node (node (lf 8191210140627843104918) (lf 3424615) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 126457259802696) (lf 105015911211163) (lf 105015911211163)) (lf 120960776315028) (lf 139104127639781))) (node (node (node (lf 918828892453732484) (lf 1720444884026638398) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 15704563818) (lf 101716168335525) (lf 101716168335525)) (lf 5033746499) (lf 123709890978005)) (node (node (lf 6641530511650192507012) (lf 3277079) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 14362001425) (lf 7449600047) (lf 7449600047)) (lf 972891882211819716) (lf 1585320401323032608)) (node (node (lf 120409073901723) (lf 3342661) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835849238) (lf 12080513076) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966989007) (lf 8121098341)) (node (node (lf 8265006124671624741008) (lf 3457393) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11658900734477227884572) (lf 119861129461846) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 123709622509781) (lf 62129856929839)))) (node (node (node (node (lf 1597575) (lf 1144045712696983726) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 3441021) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298010295745849426076) (lf 15033303136) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9150593986187843240136)) (node (node (lf 1187857) (lf 139654621561024) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 12214919222) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 9298154428528259072156)) (node (node (lf 118208171548823) (lf 3211559) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 92369177608216) (lf 106114751783085) (lf 106114751783085)) (lf 129207314784459) (lf 6913024035)) (node (node (lf 10805813397) (lf 3408215) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297269) (lf 116560715481146) (lf 136901614297269) (lf 136901614297269)) (lf 123709085573325) (lf 13355938164705535475786))) (node (node (node (lf 188423) (lf 2089191) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 1187973) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372719) (lf 136355146301546) (lf 106115691372719) (lf 106115691372719)) (lf 122610379350171)) (node (node (lf 5570224147) (lf 3383707) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 15301927012) (lf 7315234859) (lf 7315234859)) (lf 47834057990211) (lf 69825364418639)) (node (node (lf 10330428900450345582600) (lf 3473717) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638579221) (lf 139648178307096) (lf 31339638579221) (lf 31339638579221)) (lf 6241755205) (lf 15369535652)) (node (node (lf 6375596055) (lf 3440993) (lf 6375596055) (lf 6375596055)) (node (lf 9150418326558640242840) (lf 15302393956) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 1744981) (lf 62129722712141))) (node (node (node (lf 630801) (lf 208915598770236) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 14228168788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953559225) (lf 68725718605901)) (node (node (lf 83417800140907063963435012) (lf 3326223) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 12080021521) (lf 15906349229) (lf 15906349229)) (lf 8486466157489772093574) (lf 8265145767599913156766)) (node (node (lf 50031738707987) (lf 3244349) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366442524820) (lf 139649252048936) (lf 103366442524820) (lf 103366442524820)) (lf 5436465223) (lf 15503777959)) (node (node (lf 10625473221738958618640) (lf 3359083) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 855787295844155546) (lf 138551887888456) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 139104127639725))) (node (node (node (lf 385031) (lf 17114718431) (lf 385031) (lf 385031)) (node (lf 101716168319113) (lf 16644087928) (lf 101716168319113) (lf 101716168319113)) (lf 13356277955) (lf 121510733455565)) (node (node (lf 7822230220957885309060) (lf 3522841) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040468655) (lf 15033171985) (lf 16040468655) (lf 16040468655)) (lf 972891882211819656) (lf 15101321433)) (node (node (lf 981886983952629915) (lf 3342663) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855785096552431766) (lf 102266795671606) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714443) (lf 8120999977)) (node (node (lf 3422855203) (lf 3424627) (lf 3422855203) (lf 3422855203)) (node (lf 139101174472891) (lf 128657222615126) (lf 139101174472891) (lf 139101174472891)) (lf 123709622509769) (lf 69826572574799))))) (node (node (node (node (node (lf 155655) (lf 69826438291535) (lf 155655) (lf 155655)) (node (lf 87650737709102135901454371) (lf 3408249) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139100906021021) (lf 123159932829786) (lf 139100906021021) (lf 139100906021021)) (lf 136903762043033)) (node (node (lf 9961593105864873607174) (lf 17114800353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 828759099802173576) (lf 139271) (lf 828759099802173576) (lf 828759099802173576)) (lf 46734143692867) (lf 123709890928845)) (node (node (lf 47830836387863) (lf 3178785) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452263) (lf 15436226662) (lf 16040452263) (lf 16040452263)) (lf 58829979623499) (lf 15101304993)) (node (node (lf 6241361947) (lf 3457359) (lf 6241361947) (lf 6241361947)) (node (lf 31339772715033) (lf 119858981978166) (lf 31339772715033) (lf 31339772715033)) (lf 1712209) (lf 8120770601))) (node (node (node (lf 1089541) (lf 7584210993) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 3383707) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705591) (lf 128658162139236) (lf 69823216705591) (lf 69823216705591)) (lf 52233044189259)) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 13422362631) (lf 102816082649251) (lf 102816082649251)) (lf 125908377215173) (lf 69825498701915)) (node (node (lf 7896026205551489900678) (lf 3195179) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864788446778294416) (lf 109961363914776) (lf 864788446778294416) (lf 864788446778294416)) (lf 981897982156300482) (lf 6778806341)) (node (node (lf 14832607389) (lf 3391835) (lf 14832607389) (lf 14832607389)) (node (lf 106115288703145) (lf 126456320278586) (lf 106115288703145) (lf 106115288703145)) (lf 1008921229322158224) (lf 131407546245323))) (node (node (node (lf 1368199) (lf 1761463) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 12080021509) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911309487) (lf 17046683760) (lf 105015911309487) (lf 105015911309487)) (lf 122060556427418)) (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 1106032) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 140202833862875)) (node (node (lf 119307280490633) (lf 3424567) (lf 119307280490633) (lf 119307280490633)) (node (lf 33538930286613) (lf 109962437656616) (lf 33538930286613) (lf 33538930286613)) (lf 14832738507) (lf 6913024071)) (node (node (lf 14966595743) (lf 3228003) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487979) (lf 16913006716) (lf 33539064487979) (lf 33539064487979)) (lf 1531270608053633044) (lf 68727060930661))) (node (node (node (lf 9887797121271134814212) (lf 16980353213) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 15033171973) (lf 22542605918217) (lf 22542605918217)) (lf 12953460897) (lf 68725987057741)) (node (node (lf 99516339626131) (lf 3178773) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 12483436602) (lf 4228259887) (lf 4228259887)) (lf 5436416071) (lf 1843297)) (node (node (lf 102815008792731) (lf 3277119) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772796951) (lf 116560312827956) (lf 31339772796951) (lf 31339772796951)) (lf 7449731147) (lf 6913040425)) (node (node (lf 123708011454623) (lf 3309933) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064504349) (lf 125358553464916) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446358038) (lf 1067481769849749676)))) (node (node (node (node (lf 548899) (lf 131407411994831) (lf 548899) (lf 548899)) (node (lf 93469629776035) (lf 3506553) (lf 93469629776035) (lf 93469629776035)) (node (lf 139101174472877) (lf 14630649946) (lf 139101174472877) (lf 139101174472877)) (lf 136903762026697)) (node (node (lf 1302663) (lf 16980582593) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 10200743943) (lf 58827831877675) (lf 58827831877675)) (lf 55531042054213) (lf 139103322218653)) (node (node (lf 84022336846697872777953286) (lf 3293473) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 26941189365801) (lf 1187952) (lf 26941189365801) (lf 26941189365801)) (lf 12175256455500821782594) (lf 8302034753247350751392)) (node (node (lf 4093878293) (lf 3342673) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 128655075131446) (lf 66524279119913) (lf 66524279119913)) (lf 53331750395977) (lf 61030211084387))) (node (node (node (lf 565253) (lf 811059) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 3506559) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216672799) (lf 139653278580836) (lf 69823216672799) (lf 69823216672799)) (lf 52232909905947)) (node (node (lf 1204243) (lf 3326211) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 14362001415) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670170696942895236) (lf 53332690001951)) (node (node (lf 31337759301653) (lf 3457325) (lf 31337759301653) (lf 31337759301653)) (node (lf 3557187603) (lf 123155503644696) (lf 3557187603) (lf 3557187603)) (lf 5436448843) (lf 55531981545509)) (node (node (lf 2214846487) (lf 3277149) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280873) (lf 138550948364346) (lf 136901614280873) (lf 136901614280873)) (lf 5704933443) (lf 130857723322538))) (node (node (node (lf 79791760605864921497911300) (lf 2040025) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 12482723845) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 53332555817045)) (node (node (lf 46730922074131) (lf 3293453) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 16912539772) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 123710025162911)) (node (node (lf 7969822186296669536392) (lf 3227961) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11363464596172608782356) (lf 123156577386536) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906513101) (lf 61029808365639)) (node (node (lf 12819095703) (lf 3391845) (lf 12819095703) (lf 12819095703)) (node (lf 11584825526706189451290) (lf 119860189937736) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 119311307415701) (lf 68726792429613))) (node (node (node (lf 1417373) (lf 210015244632158) (lf 1417373) (lf 1417373)) (node (lf 3825606697) (lf 15435874309) (lf 3825606697) (lf 3825606697)) (lf 5033730115) (lf 105180088500219139439820828)) (node (node (lf 117108525703317) (lf 3162391) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 13422960712) (lf 7449468971) (lf 7449468971)) (lf 114912455614601) (lf 1585320401457348640)) (node (node (lf 120409073885339) (lf 3178821) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835947558) (lf 125356405981236) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 100949364644900102929465414) (lf 8121016393)) (node (node (lf 123708011454617) (lf 3342703) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570810925) (lf 136353669906516) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881991) (lf 62129856929895)))) (node (node (node (node (lf 1597573) (lf 140203773452495) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 3375485) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697964) (lf 125359358771296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 123709622395033)) (node (node (lf 1695903) (lf 139654890193088) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 12080021511) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 112713432342723) (lf 8265136760400524181660)) (node (node (lf 100615582834835) (lf 3195173) (lf 100615582834835) (lf 100615582834835)) (node (lf 11216124826914795126800) (lf 16912621692) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129206509478091) (lf 6778806307)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719541) (lf 139650191573046) (lf 106115288719541) (lf 106115288719541)) (lf 101553310987325458780586000) (lf 59930565173291))) (node (node (node (lf 1613957) (lf 2040039) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 139269) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691405487) (lf 138553901154406) (lf 106115691405487) (lf 106115691405487)) (lf 12765561280206010400794)) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 15033171975) (lf 3288703019) (lf 3288703019)) (lf 47833655337027) (lf 52232909938719)) (node (node (lf 10330428900450345598996) (lf 3375413) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840803) (lf 10201464856) (lf 3959840803) (lf 3959840803)) (lf 5436448837) (lf 130307497435301)) (node (node (lf 4228112411) (lf 3342687) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184537) (lf 14362869846) (lf 136902151184537) (lf 136902151184537)) (lf 5839151123) (lf 1941613))) (node (node (node (lf 7379454313395251101828) (lf 2072701) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 13422362629) (lf 127005338427555) (lf 127005338427555)) (lf 12953575609) (lf 51133398294605)) (node (node (lf 46731190542357) (lf 3244303) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 10201735192) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 140202699612367)) (node (node (lf 32437673631771) (lf 3506491) (lf 32437673631771) (lf 32437673631771)) (node (lf 101716973625493) (lf 11275206696) (lf 101716973625493) (lf 101716973625493)) (lf 8707854109071898132676) (lf 13208364209366475784230)) (node (node (lf 1318945) (lf 3457383) (lf 1318945) (lf 1318945)) (node (lf 855787295844155546) (lf 128656283091016) (lf 855787295844155546) (lf 855787295844155546)) (lf 118761551593620) (lf 130307900350669))) (node (node (node (lf 253969) (lf 1720444884026638398) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 917509) (lf 92919941079177) (lf 92919941079177)) (lf 5570617411) (lf 123709890977997)) (node (node (lf 7822122132367603810436) (lf 3408153) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 14362484822) (lf 11879702699) (lf 11879702699)) (lf 7969930299079227113608) (lf 123710025212113)) (node (node (lf 120409073868947) (lf 3162439) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579116744491030) (lf 136351522422836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040730831) (lf 7584129097)) (node (node (lf 1335331) (lf 3482023) (lf 1335331) (lf 1335331)) (node (lf 106115557187765) (lf 123159664394326) (lf 106115557187765) (lf 106115557187765)) (lf 119311441764553) (lf 69826572574823)))) (node (node (node (node (lf 1335443) (lf 1144045712696787118) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 3473789) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808193998979228) (lf 136354475212896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9150593986187843240088)) (node (node (lf 139273) (lf 138555109933248) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 12482723847) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 9298167940976408625308)) (node (node (lf 118209782161559) (lf 3227943) (lf 118209782161559) (lf 118209782161559)) (node (lf 106114751783081) (lf 98966247473176) (lf 106114751783081) (lf 106114751783081)) (lf 120410416439491) (lf 7181459523)) (node (node (lf 12684894365) (lf 3424599) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719529) (lf 117660227125306) (lf 106115288719529) (lf 106115288719529)) (lf 123709085573321) (lf 13355938164705535475754))) (node (node (node (lf 319495) (lf 2089175) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 10200743941) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115691372703) (lf 138554169589866) (lf 106115691372703) (lf 106115691372703)) (lf 121510733373595)) (node (node (lf 5570256915) (lf 3178761) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 15435874311) (lf 3288703013) (lf 3288703013)) (lf 56630687883331) (lf 69825364418591)) (node (node (lf 88520954929301) (lf 3506485) (lf 88520954929301) (lf 88520954929301)) (node (lf 33538661834789) (lf 98967321215016) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 129757741613220)) (node (node (lf 6375858207) (lf 3490145) (lf 6375858207) (lf 6375858207)) (node (lf 9150449853405433495704) (lf 15436611686) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 51132995624981) (lf 62129722712109))) (node (node (node (lf 368645) (lf 208915598639164) (lf 368645) (lf 368645)) (node (lf 8486322021408760414342) (lf 14362001413) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115557105825) (lf 68725718605853)) (node (node (lf 83418980732527781374738436) (lf 3358995) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 12080783412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489704943750) (lf 9371954918371161194654)) (node (node (lf 10404224882845128286226) (lf 3277117) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101167217803412) (lf 100067638165556) (lf 101167217803412) (lf 101167217803412)) (lf 6376005711) (lf 130857387475110)) (node (node (lf 10625756950164884652048) (lf 3391851) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 103366643761306) (lf 139651399532616) (lf 103366643761306) (lf 103366643761306)) (lf 52232641470535) (lf 139104127590605))) (node (node (node (lf 647175) (lf 17114718399) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 16912449541) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 139103053766869)) (node (node (lf 1237015) (lf 3162395) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 15033573472) (lf 11745452199) (lf 11745452199)) (lf 972891882211803272) (lf 15101321425)) (node (node (lf 1286173) (lf 3539273) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 12886392886) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 6778593321)) (node (node (lf 6644080675) (lf 3506547) (lf 6644080675) (lf 6644080675)) (node (lf 103916399665325) (lf 14362214486) (lf 103916399665325) (lf 103916399665325)) (lf 136904298930391) (lf 69826572574767))))) (node (node (node (node (node (lf 286727) (lf 69826438291503) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 3424633) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 125358956118106) (lf 106115557138605) (lf 106115557138605)) (lf 123709622493385)) (node (node (lf 1302673) (lf 17114800321) (lf 1302673) (lf 1302673)) (node (lf 828759099802157192) (lf 1187847) (lf 828759099802157192) (lf 828759099802157192)) (lf 46734412128323) (lf 139103322218709)) (node (node (lf 47832447000599) (lf 3211553) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 15704342545) (lf 16040583343) (lf 16040583343)) (lf 50033081278531) (lf 15101272273)) (node (node (lf 2214830101) (lf 3490127) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136297) (lf 123157516910646) (lf 66524279136297) (lf 66524279136297)) (lf 53331750412361) (lf 13282196221107966115880))) (node (node (node (lf 73733) (lf 7584194641) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 3408255) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705583) (lf 15301738596) (lf 69823216705583) (lf 69823216705583)) (lf 52233044189211)) (node (node (lf 1319057) (lf 3227907) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 13422878792) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 53332690034719)) (node (node (lf 7896026205551422750854) (lf 3244331) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 116558433779736) (lf 3691421747) (lf 3691421747)) (lf 1053955576194228418) (lf 6778806309)) (node (node (lf 8117414157133615939732) (lf 3440987) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703129) (lf 128655343566906) (lf 106115288703129) (lf 106115288703129)) (lf 1008921229187940496) (lf 131407546245291))) (node (node (node (lf 1630343) (lf 1144050660230742198) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 12080685108) (lf 96218610196643) (lf 96218610196643)) (node (lf 105015911309471) (lf 138555109113976) (lf 105015911309471) (lf 105015911309471)) (lf 120960977551514)) (node (node (lf 84672462880915) (lf 3195149) (lf 84672462880915) (lf 84672462880915)) (node (lf 90673421238059478307651620) (lf 16643981319) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 118210990497987) (lf 123710025195679)) (node (node (lf 6789122479188201341064) (lf 3506487) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638464533) (lf 116559507521576) (lf 31339638464533) (lf 31339638464533)) (lf 15906480331) (lf 7449927751)) (node (node (lf 10671579287) (lf 3260771) (lf 10671579287) (lf 10671579287)) (node (lf 33539064487963) (lf 17047224446) (lf 33539064487963) (lf 33539064487963)) (lf 12544200348022960848916) (lf 68727060930637))) (node (node (node (lf 1286289) (lf 139104060407996) (lf 1286289) (lf 1286289)) (node (lf 2751782949) (lf 15033475168) (lf 2751782949) (lf 2751782949)) (lf 7121298999747529801888) (lf 68725987057693)) (node (node (lf 117108525670547) (lf 3195157) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 1572881) (lf 7449485359) (lf 7449485359)) (lf 12101424440460528091144) (lf 53332690051153)) (node (node (lf 120407194837147) (lf 3309887) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638441930775) (lf 117659824472116) (lf 34638441930775) (lf 34638441930775)) (lf 6375989319) (lf 8121098343)) (node (node (lf 106113677893785) (lf 3342701) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860085) (lf 126458065109076) (lf 68723570860085) (lf 68723570860085)) (lf 1540278906820018198) (lf 1135037413930401964)))) (node (node (node (node (lf 9518817198302440767492) (lf 131407411994799) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3539321) (lf 1351717) (lf 1351717)) (node (lf 139101174472861) (lf 136354072559706) (lf 139101174472861) (lf 139101174472861)) (lf 119311307448473)) (node (node (lf 1433735) (lf 16980385985) (lf 1433735) (lf 1433735)) (node (lf 32438747488291) (lf 10201653272) (lf 32438747488291) (lf 32438747488291)) (lf 55531042086981) (lf 139103053717709)) (node (node (lf 84023517438318590189256710) (lf 3326241) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688749) (lf 16643981329) (lf 62125695688749) (lf 62125695688749)) (lf 12175328513094859710530) (lf 6913040483)) (node (node (lf 6241361941) (lf 3375445) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119897) (lf 12214730806) (lf 66524279119897) (lf 66524279119897)) (lf 62127843418185) (lf 61030211084363))) (node (node (node (lf 1122437) (lf 679987) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 3539327) (lf 125906229502117) (lf 125906229502117)) (node (lf 11732412989545260630046) (lf 128658296356966) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 12765570287955625001034)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 14362402902) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172895966150788) (lf 69825498701903)) (node (node (lf 31338296188951) (lf 3522861) (lf 31338296188951) (lf 31338296188951)) (node (lf 3959873587) (lf 125354526933016) (lf 3959873587) (lf 3959873587)) (lf 5167996997) (lf 7315693637)) (node (node (lf 4228128799) (lf 3342685) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280857) (lf 139650460008506) (lf 136901614280857) (lf 136901614280857)) (lf 5704933395) (lf 1071986469458493610))) (node (node (node (lf 110512261243017) (lf 2039993) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 12483338298) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588483047582) (lf 53332555817037)) (node (node (lf 29139004465171) (lf 3326221) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218155) (lf 17046683655) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3359035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363446580124630417428) (lf 125355600674856) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14832738501) (lf 61029808365607)) (node (node (lf 14966579351) (lf 3424613) (lf 14966579351) (lf 14966579351)) (node (lf 11584834533905444192282) (lf 123158724870216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 121510330671253) (lf 110016382146554406048989228))) (node (node (node (lf 1679517) (lf 210015244632126) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 15436128358) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5570601027) (lf 105181121531399715726917660)) (node (node (lf 117110136316053) (lf 3211543) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 14227767313) (lf 4228243495) (lf 4228243495)) (lf 119310502125705) (lf 12986944728738600452128)) (node (node (lf 102815008776339) (lf 3195205) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579666835947542) (lf 126455917625396) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448523) (lf 8121016361)) (node (node (lf 8264866511433774596240) (lf 3375473) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810909) (lf 138552693194836) (lf 68723570810909) (lf 68723570810909)) (lf 14967054551) (lf 69826572574827)))) (node (node (node (node (lf 1204359) (lf 140203773452463) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3391869) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 126458870415456) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136904298930329)) (node (node (lf 1695919) (lf 1144052860462039232) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 12080701492) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111478853827) (lf 9298167940976811344028)) (node (node (lf 118207768879251) (lf 3227941) (lf 118207768879251) (lf 118207768879251)) (node (lf 11216124826914660876304) (lf 17046683665) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 120410282221763) (lf 7181492323)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974313) (lf 12886425658) (lf 101717107974313) (lf 101717107974313)) (lf 101553901283135817486237712) (lf 61030076801099))) (node (node (node (lf 1105927) (lf 2040023) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 1187845) (lf 1368103) (lf 1368103)) (node (lf 106115691405471) (lf 139653412798566) (lf 106115691405471) (lf 106115691405471)) (lf 12765570287405265141786)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 15033491552) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 69825364451407)) (node (node (lf 10330428896601853558792) (lf 3391797) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959840787) (lf 136349643374616) (lf 3959840787) (lf 3959840787)) (lf 6241787981) (lf 15839568068)) (node (node (lf 6375596059) (lf 3375457) (lf 6375596059) (lf 6375596059)) (node (lf 136901614182553) (lf 14631305306) (lf 136901614182553) (lf 136901614182553)) (lf 6107586627) (lf 62129722712165))) (node (node (node (lf 237585) (lf 68726792364093) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 13422862408) (lf 127005875298467) (lf 127005875298467)) (lf 12953575601) (lf 68725718605909)) (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 11274616849) (lf 12684992677) (lf 12684992677)) (lf 7896134315035445444742) (lf 140202699612319)) (node (node (lf 50031738724379) (lf 3522875) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 136350717116456) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 16040911047)) (node (node (lf 53328528793625) (lf 3178857) (lf 53328528793625) (lf 53328528793625)) (node (lf 104466222637226) (lf 13422690376) (lf 104466222637226) (lf 104466222637226)) (lf 120960574849172) (lf 130307900350637))) (node (node (node (lf 385041) (lf 2089183) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 1089648) (lf 97318121824393) (lf 97318121824393)) (lf 6644359235) (lf 139103322218715)) (node (node (lf 7822230218758660702340) (lf 3424537) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702695) (lf 14630469649) (lf 11879702695) (lf 11879702695)) (lf 936859236700815496) (lf 15101321437)) (node (node (lf 837756402579759250) (lf 3211591) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819308727) (lf 138550545711156) (lf 12819308727) (lf 12819308727)) (lf 13893198023) (lf 7584129065)) (node (node (lf 2617548835) (lf 3359091) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187757) (lf 125358687682646) (lf 106115557187757) (lf 106115557187757)) (lf 136903762043093) (lf 62129856897103)))) (node (node (node (node (lf 1597587) (lf 1144045712428351662) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 3506557) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (lf 9150562459341049888920)) (node (node (lf 270353) (lf 3162371) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 12483354682) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 1826911)) (node (node (lf 6715326495144419672198) (lf 3309863) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 100065759117336) (lf 106114751766697) (lf 106114751766697)) (lf 129206509461699) (lf 7181459491)) (node (node (lf 14832378013) (lf 3490135) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719513) (lf 119859250413626) (lf 106115288719513) (lf 106115288719513)) (lf 123709085556937) (lf 13355938164705535279146))) (node (node (node (lf 581639) (lf 2089143) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 10201636888) (lf 56628540153895) (lf 56628540153895)) (node (lf 140200686117047) (lf 139653681234026) (lf 140200686117047) (lf 140200686117047)) (lf 122610245001371)) (node (node (lf 82814444134824463330082835) (lf 3211529) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094042157) (lf 15436144742) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 105784551419033653416149022)) (node (node (lf 84122774184073) (lf 3522869) (lf 84122774184073) (lf 84122774184073)) (node (lf 33538661834773) (lf 100066832859176) (lf 33538661834773) (lf 33538661834773)) (lf 7315628109) (lf 129757741613220)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 15705047146) (lf 1531963) (lf 1531963)) (lf 51132995510293) (lf 68726792478821))) (node (node (node (lf 368669) (lf 1711436585126035516) (lf 368669) (lf 368669)) (node (lf 8486322024707362447494) (lf 14362386518) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 12953559217) (lf 53332555767885)) (node (node (lf 86321931657363) (lf 3391763) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 12214255633) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 10404368998033204142098) (lf 3309885) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366241058964) (lf 102266661453876) (lf 103366241058964) (lf 103366241058964)) (lf 7449747535) (lf 7584145509)) (node (node (lf 106113677910173) (lf 3441003) (lf 106113677910173) (lf 106113677910173)) (node (lf 104466155389082) (lf 117661971955796) (lf 104466155389082) (lf 104466155389082)) (lf 52232641470487) (lf 139104127590573))) (node (node (node (lf 385055) (lf 17114833145) (lf 385055) (lf 385055)) (node (lf 828759099802173604) (lf 16912523388) (lf 828759099802173604) (lf 828759099802173604)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 30238247673875) (lf 3195163) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226795) (lf 15301640209) (lf 12819226795) (lf 12819226795)) (lf 1663051) (lf 15101321377)) (node (node (lf 2214830107) (lf 3162443) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813353) (lf 109963377180726) (lf 31339772813353) (lf 31339772813353)) (lf 16040714439) (lf 8121098313)) (node (node (lf 2886000675) (lf 3539315) (lf 2886000675) (lf 2886000675)) (node (lf 103916399665309) (lf 136353804124246) (lf 103916399665309) (lf 103916399665309)) (lf 123709622509721) (lf 69826438324327))))) (node (node (node (node (node (lf 286739) (lf 110620845065368920025317422) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 3449251) (lf 11476967587) (lf 11476967587)) (node (lf 106115557138589) (lf 126458467762266) (lf 106115557138589) (lf 106115557138589)) (lf 136904298930389)) (node (node (lf 1433745) (lf 17114603713) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 1105937) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 123709890928797)) (node (node (lf 47832446984211) (lf 3244321) (lf 47832446984211) (lf 47832446984211)) (node (lf 8781505959783715651750) (lf 15704662122) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979639883) (lf 15101272225)) (node (node (lf 4093911069) (lf 3178833) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136281) (lf 125356540198966) (lf 66524279136281) (lf 66524279136281)) (lf 62127843434569) (lf 13282196226605524254760))) (node (node (node (lf 172037) (lf 13577312605488510795824) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 3441023) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 136354743648356) (lf 69823216705567) (lf 69823216705567)) (lf 51133398278219)) (node (node (lf 1450129) (lf 3260675) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 14227767303) (lf 129205167055019) (lf 129205167055019)) (lf 7822338331541218279556) (lf 53332690001999)) (node (node (lf 1253401) (lf 3260715) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 117657945423896) (lf 3959857203) (lf 3959857203)) (lf 1053962173398212802) (lf 59930162520133)) (node (node (lf 1302559) (lf 3490139) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 12483166266) (lf 136902151184565) (lf 136902151184565)) (lf 5839167571) (lf 130307900137643))) (node (node (node (lf 40134926082057) (lf 2039929) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 12214255621) (lf 100616656707747) (lf 100616656707747)) (node (lf 140200551866551) (lf 139654620758136) (lf 140200551866551) (lf 140200551866551)) (lf 122060489179290)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 16644104312) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 123710025162959)) (node (node (lf 7969714099905612644488) (lf 3522871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661720085) (lf 117659019165736) (lf 33538661720085) (lf 33538661720085)) (lf 14027432133) (lf 7449927719)) (node (node (lf 12819095707) (lf 3309923) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455804051498) (lf 116561655005256) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531274456545656852) (lf 68727060930605))) (node (node (node (lf 1417361) (lf 2089087) (lf 1417361) (lf 1417361)) (node (lf 2751782921) (lf 15301640197) (lf 2751782921) (lf 2751782921)) (lf 1597507) (lf 68725718556749)) (node (node (lf 117110136283283) (lf 3227925) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 1573009) (lf 3154468903) (lf 3154468903)) (lf 114912455614661) (lf 53332690051105)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307680279) (lf 119858847760436) (lf 34638307680279) (lf 34638307680279)) (lf 7449731143) (lf 7584145481)) (node (node (lf 123705863938201) (lf 3285391) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860077) (lf 128657088397396) (lf 68723570860077) (lf 68723570860077)) (lf 1540282755446259734) (lf 1135037413527748780)))) (node (node (node (node (lf 1204357) (lf 140203773485263) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971885) (lf 138553095848026) (lf 139100905971885) (lf 139100905971885)) (lf 136903762026649)) (node (node (lf 1695879) (lf 16711950529) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 11274616839) (lf 58827831894059) (lf 58827831894059)) (lf 97926090784102505085681668) (lf 139103053717661)) (node (node (lf 84023517546408279781031942) (lf 3391779) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62125695672361) (lf 16644186232) (lf 62125695672361) (lf 62125695672361)) (lf 113813212455107) (lf 7181475939)) (node (node (lf 6241624093) (lf 3391829) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 136351656640566) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192781) (lf 61030211084331))) (node (node (node (lf 1220741) (lf 203416228479026) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 1105925) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11732696719070832476190) (lf 15435956326) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 12765570287955625000986)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 14630469639) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1630279) (lf 69825498701855)) (node (node (lf 84626873552489231146975240) (lf 3178801) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691405347) (lf 126454038577176) (lf 3691405347) (lf 3691405347)) (lf 6241755211) (lf 7315693605)) (node (node (lf 6375612447) (lf 3162463) (lf 6375612447) (lf 6375612447)) (node (lf 106115288604825) (lf 13423345736) (lf 106115288604825) (lf 106115288604825)) (lf 6107619411) (lf 129758144315562))) (node (node (node (lf 6198790635083801870468) (lf 16711884985) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 1572869) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 68725987057755)) (node (node (lf 46732801122323) (lf 3162383) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 17046757502) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3391803) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464594523139899412) (lf 126455112319016) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906480325) (lf 56631493189671)) (node (node (lf 14966841503) (lf 3408231) (lf 14966841503) (lf 14966841503)) (node (lf 103916399583387) (lf 125357748158536) (lf 103916399583387) (lf 103916399583387)) (lf 120960776315076) (lf 110016824881924623227781164))) (node (node (node (lf 1679533) (lf 210015244501054) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 15704342533) (lf 97318121824421) (lf 97318121824421)) (lf 6644342851) (lf 105181121517887267174711324)) (node (node (lf 117110136348821) (lf 3227927) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 14228267092) (lf 7449468967) (lf 7449468967)) (lf 114912455598217) (lf 1585320401457250336)) (node (node (lf 120407194820755) (lf 3227973) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437233557518980268054) (lf 128654940913716) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027448519) (lf 6912811049)) (node (node (lf 8265006124671624773776) (lf 3408241) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11658617006051033448476) (lf 139652204838996) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 999917878962077846) (lf 62129856929871)))) (node (node (node (node (lf 1335431) (lf 1144045712696983758) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3416479) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 128657893703776) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 136903761928345)) (node (node (lf 927837191354318982) (lf 139654889996480) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 12214255623) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907571876035) (lf 9298167940976811278492)) (node (node (lf 100615985504407) (lf 3309861) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318524526761) (lf 17046839422) (lf 97318524526761) (lf 97318524526761)) (lf 129206375243971) (lf 6913024067)) (node (node (lf 14832345243) (lf 3359063) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974297) (lf 109963645616186) (lf 101717107974297) (lf 101717107974297)) (lf 114912858317001) (lf 61030076801067))) (node (node (node (lf 73735) (lf 2039991) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 1089553) (lf 30239321546787) (lf 30239321546787)) (node (lf 140200686117051) (lf 15704391786) (lf 140200686117051) (lf 140200686117051)) (lf 122610379350219)) (node (node (lf 3422740499) (lf 3547567) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 15301640199) (lf 4094009387) (lf 4094009387)) (lf 56630687899719) (lf 69825364451359)) (node (node (lf 10330428900450345598984) (lf 3424565) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482805) (lf 138548666662936) (lf 1482805) (lf 1482805)) (lf 7315529805) (lf 15839568036)) (node (node (lf 4228112407) (lf 3408225) (lf 4228112407) (lf 4228112407)) (node (lf 9150449853405433594008) (lf 15033958496) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 6107586579) (lf 68727060930667))) (node (node (node (lf 368657) (lf 208915598770268) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 14227767301) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12953575585) (lf 51133398294557)) (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 11275477032) (lf 15906218149) (lf 15906218149)) (lf 8486430125394151096454) (lf 9371954918371161194702)) (node (node (lf 50031738740763) (lf 3178813) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442524836) (lf 138549740404776) (lf 103366442524836) (lf 103366442524836)) (lf 5436465227) (lf 16040911015)) (node (node (lf 53328528777241) (lf 3228009) (lf 53328528777241) (lf 53328528777241)) (node (lf 104466222637210) (lf 136352864600136) (lf 104466222637210) (lf 104466222637210)) (lf 990910679573102740) (lf 139104127639757))) (node (node (node (lf 647185) (lf 2089151) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 16643981317) (lf 97318121808009) (lf 97318121808009)) (lf 6644392003) (lf 123709890977949)) (node (node (lf 7822230220957683957892) (lf 3490073) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819243183) (lf 14630920282) (lf 12819243183) (lf 12819243183)) (lf 972888033719779464) (lf 123710025179345)) (node (node (lf 981871590655615122) (lf 3227975) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 139650057355316) (lf 105015642742935) (lf 105015642742935)) (lf 14966972619) (lf 8121000009)) (node (node (lf 2885984291) (lf 3391859) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187741) (lf 126458199326806) (lf 106115557187741) (lf 106115557187741)) (lf 119311441764505) (lf 62129856897071)))) (node (node (node (node (lf 1597603) (lf 7584211053) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 3539325) (lf 125905424130211) (lf 125905424130211)) (node (lf 34638576148527) (lf 139653010145376) (lf 34638576148527) (lf 34638576148527)) (lf 9150593986187843141784)) (node (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 1572871) (lf 129204227498147) (lf 129204227498147)) (lf 117111747322053) (lf 53332690034775)) (node (node (lf 7895918115861830975622) (lf 3457321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 797232803100295312) (lf 102264782405656) (lf 797232803100295312) (lf 797232803100295312)) (lf 129207314800843) (lf 106993846205060452603936802)) (node (node (lf 12684861589) (lf 3539287) (lf 12684861589) (lf 12684861589)) (node (lf 101717107875993) (lf 123157785346106) (lf 101717107875993) (lf 101717107875993)) (lf 941365585509941392) (lf 13355929156955920744490))) (node (node (node (lf 1122439) (lf 1892567) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 11274616837) (lf 56628540137507) (lf 56628540137507)) (node (lf 140200686117039) (lf 16643981424) (lf 140200686117039) (lf 140200686117039)) (lf 122060556427466)) (node (node (lf 10134659219) (lf 3227913) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 15704580202) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 123710025195735)) (node (node (lf 119307280507029) (lf 3359031) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140480991253) (lf 102265856147496) (lf 29140480991253) (lf 29140480991253)) (lf 14027432139) (lf 1892455)) (node (node (lf 10805829783) (lf 3162467) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399019) (lf 1572976) (lf 34638710399019) (lf 34638710399019)) (lf 1531274456545771588) (lf 68726792478797))) (node (node (node (lf 630813) (lf 16980484317) (lf 630813) (lf 630813)) (node (lf 8486322024707295297670) (lf 14630469637) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953559201) (lf 68725987057749)) (node (node (lf 99516071190675) (lf 3490067) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 12215001142) (lf 3288719403) (lf 3288719403)) (lf 44535120453701) (lf 9371954918370892693662)) (node (node (lf 10404369013426501156891) (lf 3162431) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 846777897163456660) (lf 12886376500) (lf 846777897163456660) (lf 846777897163456660)) (lf 5302214727) (lf 8121016421)) (node (node (lf 106113677910169) (lf 3457387) (lf 106113677910169) (lf 106113677910169)) (node (lf 1548349) (lf 119860995244116) (lf 1548349) (lf 1548349)) (lf 47834326425623) (lf 1135037413930598604))) (node (node (node (lf 647199) (lf 17114833121) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 17046683653) (lf 792726454291169416) (lf 792726454291169416)) (lf 111063963566275) (lf 139103053766861)) (node (node (lf 47830433718291) (lf 3244315) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452267) (lf 15302008932) (lf 16040452267) (lf 16040452267)) (lf 50032947060803) (lf 15101305049)) (node (node (lf 1946378261) (lf 3195211) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813337) (lf 116560447045686) (lf 31339772813337) (lf 31339772813337)) (lf 16040845519) (lf 8121098281)) (node (node (lf 6644097059) (lf 3252619) (lf 6644097059) (lf 6644097059)) (node (lf 139100906021045) (lf 138552827412566) (lf 139100906021045) (lf 139100906021045)) (lf 136903762043081) (lf 69826438324303))))))
set_option maxRecDepth 524288 in
private def p2474032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c42854dd387560a126e8c0d10695247e06a891e9b9f230c0314dcd87022b7a6e5c881162d372605380a506f60e04232843115bd371e42d8d1b9a3621226e2cc671409370e141824f15bd37062d38dbf81aa17026dec88715cd36ee1c68848991721b420e83d4913f227c6454db9896e17826dacdb5141536de3b88b0a9b6b22d42e04db381aa0d2a4f4c083100e235c4d889e89b630a2c148862f0c5a05540ac85090a06321a63ecc7d0a1525f6507897c882b11ec2a084ac8827105403584129b5f216c50988b9144231ca6d6c39b1b57093c1414cf3881a33ca6d4c54b0a8e1cd26d3c54d094d1dee3bd8da716861dd45e74da78f021dcc5a64da597ea1d745fb477b8ef630926d1c389008e04e23bdcbd50ef62d4a6d0cda117a21dec5a74da18ec21d8c5a14c958d0232526cfc3af03d605326cec40906b1366e12282809b331ecc39a4d9788463582681cced1405332645c89970bc1294e681837b14ee33f451d80fb145e00a40138cc9106e20d441988311096291c52d8a6b14fe0c941b2837d147e293c447888b14c629ec5398d61144222e4499834f07be0f94525876714a601340a6845708c60f541428283040e0bec12f4d7b8cbe21bc6b9c8571a43339c5094cc994ee33f451d8a43106a20c44258a5b14fe293c4478a6314e61aa46644d0394ee340c6bd8d731486293c4428a7f14e61aa40148027106e20cc5238a6b064a1fcc6904d95896e1aa46b08d9399ae17826c8ca071335363e11582809b1b326c2f04d8b9446265a6b9ca4f1ae633f451d888f111622145318a7b14fe29cc3548d8b19930eb44198cc914d6295c3f98d2f192e21aa6c5c60f0c2e295c5298d2f0cbe16444c88d550dd1332651a802301da33241ac8d6785aa0d6a680c1d3029933f66b38a771a02041467e8a469b13020c216896391aa279c4b14d878d1a21926c2c029004e33ee1928cfa8abb156c2ae49af941e26ba680cd6714ee340452d4d8386361192691c02b004e348a4d9c3f306ad23664d988ad810622b446c4d8187ca0f226bfc5910ddd359e6b38d729afb16bc34f862e9af7298c6bcc88f149d263e4c78a17136d35de41685c29aeb24dc1e488b112a135ce41a8a5a9ae3200c4354d6f864a0d326b6c17307b935ae632885a99fb210467e4d6989461cd26b3c105106e291a632cc65126d359663289909ac734bc52b4447888e0f5a6b0c6a910dd357e4218a5a9a07340c52d4d5d90d6356e67389b49ab300a4013802502720d44479c93511e5355e18080969aab22c44dc4c97992e28826a9c6ad0dde15762ae886a926b285c49a49cb942e272a6a8ca0b1a9f26f447b4d4d89461ce26a5c7fd0ea535263418d47893e173a6a2c8b1140923ee50788fa9a87073c2264d4190de15a44364d3f8106057446888fd942223f269ec3f907ad34ee354884919d221ba69cc5e10ace21aa69bc7f910d534d645c8a2110dd34ce1ff83d69a630d5439d4d2f8056009c48f4d2d84561cda695c4a500e1247e2d385c2916722cc48f4d298d9a147c3234d278932173a692c7dd00e1348e32f85c69a430d344998d1f917228844354d1d91fa28444764d1b9406346650b8a149a2f22bc50a885a999f00ac0138cce9a2b207c42b4d1398fe24ca688c43718e9343e351886e9a1b33e41a44d0b932621b2684ca011091341e29086469a0b19c432148b7916e24f2681c83514ed340641f8cfd99fa29aa67bccf7131d33fe45c8a2110d933f63b28a7299f70d3467cc93519ef22bc67aca03109133ce2058070932733a442448b5916a264a678c34d19df264c4de893a99db285c4c74ceb90da33a65008ce794462882672c22b06ad338e24b802099c3193c42d491b93fe246a66fc3c7129b22e44a64cdd864e336e01480270699336625184fa99af266c5038a2699ab234c4bbc9ff12ed334e38a882e99a3128c39d4ccf8b52170a659ccb31269249e4f38926999b0c9c1f2834899971c5c2d8882e999317442e98359034615340384cc7880a01c2662c46b0a5a142c2488cc392fa283c4b54cc18e721cdc2a784a6997f0aa43d84cbd8e1e1ed43cd4cbb8e1e1ef43cc49d99426288c4ec4cb982d605cc0b88cb900420a7415180710a22025a65cc16b02e2145428d80710532025a65bc545059a01c265ac4810b7d32ce50b8a02996304240838c6c995f2cac06a8b6893a727cc4e94cad818e1702655c0c7069932a61eb8ca7839e190a652c1730c85328e21a83d6994304141b64c9f891616fa64ec23d06d5326e64b899699331b5436980969147228c06788a10019325e45c898c990b003410b8c84992b19fc0384c938f561ec416c854500e132464688c8f80c6323645188c4991722740064c898a421eba643c00d190b018c44e8a0f1185320e507889c9903280463fca23127d31f64be8a0f130d31ee3ec87d700e131e628f8c778da618fa63ac3f307ad31ce211886c98e3130c637c51b08fd31b611f824118d7003404188a114222342634c8d10105319e42b8c6591622862631c0e70ba5318610e835a98bf2eec62ec765177d316e2518c5984561ce262bcb6d0eca2dc2629cc5118a62dea62acbe50eca2fa2629cc53070a08ac5a04c5386f60d5c628cb7b07022d7a626cc4d189f309c618875d187d31366268c210eca3092626c75f0ee230ba625c02f0182064c0ba808500e1) (q (ReplayFast.packedGroup 6 0x19247234ce3843e338a766c76717d13b2e4478be09d93147423f4ec78b5e2f7a762c5130a3a01c401083f71d87059c1eb4ec189421cd2649c3dd07aa065464947e186f60e045b183f308c91f7e3ef806f0fc125ce50789729d7f0cb421183c89d7b31cc5bd4e85943226e43328e8510b53aee2158eb98d7621ba75bc2ff05591a2e347868d00e11a26344868b00e13ad635386ef0ab21782759c35b06ae067c0794cc199823ac6019873893ef27dc4174eaf843e1cda6abc0431aad327e2d48c9e9d5b0c9c1928b789d5717d42e84ea9958e025a753c83110762ff264ccc990c853856386870f185937766ee8e151c153a9650788ce9d4711ec2924ea1905e38542f04e9f805e00cc2ea4e6d9bde39b45874e99895e3a6274ec083021623544f388f09d370c9c1a44e9981f61792732c14d029e02fc0924def9bde399274bc325194139967328b0a9d271ecc42b4e659d0217644198e651d262c0c3b38e7315d53a564188b169d2720cc5818e650c161d9c5754e918c163362746c7c31d193a3e6b285be9323281c4c84e8d89163a2e2df8c6798ce2642744ca1910ad273650389cc91eb281c47a4e6580ca01a4732869a9d0f20b42e04e8195e63a044f64e43883a390a742c1870dd5251e4b489469d07289c4364e8195e639de73b8b0a9cc71d7c3b58aff15d617cc7314e7f908e224273bc83f1c69050620e8adf014e02942118ae315ce0fe423281411ced39f606a85c69cf71f0c42b4e79875e119273bc08515120474737c0c307ad17262e48aff1cde36de6db8b0e9ceb08541a64e738152028c544808909f213ec24a84da9ce333a44354e6f9bde019403486971cd21724736cdb715fd399e42b8e67143139ae5818e638ed6398a730cdbd162d172603280691cc21a5c2e48e69961e39964478ae68b931724730806900ca1a647328b0a9ccf281c4cd85e09ccb1df4731ccd915d539866fb8e609c4b02a405187651c4a13e2730ce6115d61724032806919b21a4a730cdef1cbf39345874e5d84562b6a66cc0a90146336272dc9f313e139660a78ad29caf16bc34f8e55896e388471f85e08b931bfc2e44e538fe612dc701cd9310d532c61b68cb106d5234e46980828b932bdc03280690d261a5c2e4860f161e18347284df989c61ba22e4cafb0c922b4c2e48b0f0c1617d45758af30d3e16bc58585910dd226e4503899b1be3382c6f845c98b9237e458b45c98b92192470185f31ca339345754e0395f61a8c4238af30c3e16bc7018a071372289c7284e038152028c4cd8e030bc1394635186e910d620845854e4f810623544f3890903b139363be8b0a9c9326e43784dc3871e370c56b49bb937a26ea723c7b710ad27664ec879a9c8b0dec2328c529c8703ec1b64e3d893a1cd2716c73515fd10f621e8ae69ad716bc7054a219ad60d2245cc9971172284c42d48b19c7e1baa21ece2d087a22be4428b0e8c731ecc39b443d961638f45898e2d0c922b9c4578a2115a6390c50288b1143218e421e8ade8c7318e45798b0b1c7a2c4c5738a2115a6390c50088b9132e28144588a191c5a1a743248e0b0b5e215c57b87b30f6e18dc726443d814e029421e83931c91390e05380a310920e1c1c78e449beb390c56b4a21915e2b9c5858df5014a028c07683a5029e183451048af8dea38b43248e3d16262b6c7238a03115e285431c8b0b0112021436c863710ae1ecc3db8e4d960e21e43d44e4b87ca216a724ce4108c9391e5738b0b014e028c42483810716391656f8ad70eca390e6d68b029c830f7c42d4e3f9b1626d271ec6391bea0224042867b0d0a1b62641c00d1906240a716c6391bea022404286df0ce21b82510c77d15d518e631c89ed906a2c3a44aca21144627b2364c81d0f5118e63648089010a1bd436e863910862b7c7168b171bea1a7442388951c7a38fc22984591092280445c8a2110de108c1eb8ae29c7f37d44218adf1c7a1b247168b13162e1a743248849014e02945008a03117222bc5108a1510de216c20e83df08c938f605280a306f60e041c38adb15a617dc71dc0ed029d38e6690885a9c6f34844354e358eca2c0a719c43115c538c6375885b1c5f34644db4e2d9bea0224042867b0d0a1b72364c6c900ca01a43678df90d2d38660a8862e9c1f039c1ae4df59616383c6fa8e189c571dc457f4e298fd221aa713c7f310d538962668b0299ab33540414df59bea20fc5814df58eca37d2711c0d5069938862c886e89c3f289c70eca071285274650389d09c37046c0a64e199c1e01a4032869b0d7e1a6270bc1850dd525164ce89bd128938564cc8a1713ed384e2d384b7091638462f08c9b0b7d383e044808500d2019437a86df1bf21a6a6aacd55140936366c68dfc9c1b362c5004e0b820a178a704c98d020a22e44cb85e29c0f381c1a54dab8b4e16fa689cd1306d90e8605380a3074236aa703cd8b126538163f6886a9c0712bc27a4e01883a21ba6ffc3b115cd37f62d385c09bf707543774dc3814e028c1bd83871b8537e64408ae69bef22345734df59bde2c3a6f9ccf906a137c641b8ade9bdf222c5734ded8fda37ae354886a9bd3029c05182849bcf16c444f4de58cbe215a6f1c7b310c937863de88589bbf16ac2d68c869bbb0cb44174ddb87362b9a450ca11114137661d78ae6992332440414dd7864a0db26eac7a10f36) (ReplayFast.packedGroup 6 0x285c50a874904e22aa457788811026202440a8bed17ce025c72386490c9e2f7c0b88c989cdf20cc3a44cd3809a053a3a4c7491da132e65068848933708a414249978e6a1cdc4cb84a1045201c23a4ced316fe2f94138842f076222144478bef17d22f843ae8be3106a39bc76a8bdd063611745b186a91bd6207440c8a270ae615f4503894313361d2427c827707aa1e9439b4749864a185c592837f020a179c3a4836e93e3264c6f54461812e058c038427197d211841388bc70efa3b92461c4a10fc909c67698b7f11862fac1388be90ee22f8c293846114b22aa422e8f3d063a0c6c57783d707aa20fc4f8888d1e2a0ab465c821f09421ce24f8cbdd17d62fbc5f48aa915de29645f088910d523c7c4248be713b728046738e04918720cc230ced316fe09c422e8be91e7a2fbc230831d061210bc5768a5717ca31543b3875d17d62f1c5f1888b111e20d476a8bed17c22f745b18deb064a289c5128a29140e285c4f989f9142a276c4f88ccb1d862f9c3db871519a6391c79488270f3216bc33188c30b1225f42854ec395522bbc52c8f4500e2265c3d988570c9e2f7c671c16b07ad32de3d38644932f1cd439b8497043e3b0c01042719db22fac1388bc7126f1df45f4452786f60e0478742719da62dfc76c8beb15de296413883f907ee117c1fa87e10a4e01c2383ca07126d149e5f58bed07be2fa43b88be31e8a2f9c3db893e84e33b645f5852706f63d345f4877117c629645548f3d17de10bc57783d707aa1c1c4468271132e20fc5ee8cb9109239c403684a10d3a1ac439a8bdf0aa232dc31f4cb980e21f940b3873519c61cda4cbc3d5059a3cfa138c3d507ae0aa415382a1132e1d6c1388f450e7201c424b816700411c1e76c8beb17de10bc5f08849140a281c513886b0d5220fc5ee45279db22fac7698b7f17d21dc45f18ed516c60e042328f4d14b22aa479e8bef085e2bbc1eb83d503223b6c44686fd0e0e1c0c3848ec50a4e0b343f284a109e23d0426684c705462f74010884902e639c43588bde8a4f0f541eb8f3f00e212842a984f10aea32e426385269e7f08a439b4ec587aa0aa415382a1132e3cfc76285809db70f545778f431db63d24026824d04920a1411482ac9e9b3b647684f4b942e276a76ccbe91e962f1c3b38ed89e972fa47378be30eba3b664198be49cdf22145f7888b17da223c5f0842f15de296441a8bdd1bd6289c5128a07142e24dc50a8e6f07be0fdc1fa885900e21ecc7604e6f876220d47698aa91cde212c76c442f885e2fa2468ca07140a2122462cf2d0ffe020c4688a11118a3ca43e087bf00c53d26141804d1db510be3f48aa915de2964217831b063a117479e8bef0fe61fb45f28be710662fac3be8771178e2f8c78acf150fa601c41eb83d502ce0aa43d38021132e3d1e24b847e9e3f1f4478ac7ab0e6e0aa4137875b132f132c2638f14885f207c7698b7f15de296421783df07e60fe41fb845f07ea2d8c5f68071064a265c5f787ed17ce216450c8a07126e3c7c3be87710fc20d245e38be3041a1f4c250873c9e3f10bc1fc8bed103e0f7c22f89971e3e2fba7a2c7d30f52150439a4f1f8fe62f94772c83317d5265e7698b7f110a2fac3f0893f90923b94501442f8fd23b4c5bf83bd1e7a2fbc3f987ed17ca2f9c7a18f1f111e2f745f5893f06f60ebc1d18b2516c636ec0828325085d24fe3f48f3d17de1fcc5f287ed17ce3d0c4478beb0ee22f8c78f8bdd1da62dfc1de84651daa07ac5b18b25064a0e046dd8105085f2804511893f132e0dbc217836c9e873cf45778a5910662fac448877117c61f4443287ab0f52150c1508071032e0f5a7a0c4cb1e7f025c0de83d69e7b22145f5883918a93cee0e483d69e7316bc5ee4f37819204ca79ac2a107a93cce0c6885a9d4b3a940414f31859a0ab2797c2c106913cb63328f2b87da216a794c85910ae0fb41f5866300c53c9e17882ef06d53c962158f238d5e21ba068c0d107da0d2a790c18d06953c5678a80969e3f1fcc41f8be49e2b3c541eb4f1d8afa15d43d448cb80c626c44654f1b8d623c662d785e09e2f06843854f1582da0082789c7b710b13c463278bde9e1f3b545b14f0d9a322662785ce051e1334847234f0781f60dba467c6a90d72020c46a88cf13ce283c48488bb009604d409b80d103b52286450800c9e0b193c723442f846a17642178bef1df62112217caed154e219c41c8be9085e2f92646c31100c63234498496f93fe25ba170c2e305c20daa781c2a707a93c0610687f692db28444b64eff940e266c2f14efb8fd221a477d4efd8182064c07b4efb8bce12bc3ad4ef9840e08ca77bc04d02893b6676a8b631da62dfc192888f15de3b645928edb06fe258a76cced515522964026814b1de60a140cc845f043e03dc00e8ed88ea312bc27c442f885e1d440dd85e69deb08241ea4ed99db20082779c04d0c2e0532778c64f10ad3bbe0828b249ddb08d413e4eeb99ae382a774c04d09f53b9e69088589dcb285c50a88589cdf119473781bf0249258e5778a5907be0fe41fb83f506922fb4038820d094221643fbc7b30e791fd62ce870a885f1fd43fb808312c610ba771c20d05093b863518edf8ffa21aa76ec2a907a93b6e1eb81ed08c93b6606083d69daf125c39a4ed5845626ca769c841106e3b4662a8bea83db06f40c881ec9d9f))) (q (q (ReplayFast.packedGroup 6 0x29266328858948b1ea451187e6942f081c50b4a3d842a333251cc6370cfa288c0384a3781ce28c61ad835905aa08c2508ca1110ad28be290847e94471ea416687b0942f0b241174a11973e193c5ce402194ea0082507ca5d142d281e52c8a10940b294450749ff9492281a4feca7d13fd27ee53289fc93f329e44fd49f7950227e24faca7113ed27ce52a89f493cf29144f949d7947a279a4e4ca6d13ad271e53489c8938b29044e349c3949a27124e0ca61138526c62188d3c92cf28e44e0403f946e26c2016c02d007d00d651880348047008c4b345278062281204bc2f30a4d014e0168052809f00b40274051805a0142024c09b0091012e04d804a809300dc024404b806e012a00cc019012d005e00b8096802b005404b40219586008250bcaad004128465548020941f2a840104a07953200824ffcacb004127f655a802093f72b1c01049f9959e00824fbcabf004127d6552802093e72a5401049e7951a00824ebcabd0041272655c8020938f2a4401049c5953a00824e1cab100412706544802093632a1c010408d811a0082045c08b0041011602280208087010c010403f807e008201ac0350041259e5178020811f023c010404180820082031c96700c500364b3800c921b259c48648c192ce2302041c9b1010522a64d888a8921726c4485490f93ce243a464c9e7119122ae4f388aa914f279c45348e193fe2382452c9ff114926f64ff89d6929727fc4a5491593fe2452477c9ff11dd239e4ff88e6917f27fc45f471f94221c7a4bfca1112fd248e50889229227284448948e594222392496ca0f1259257e507895e9243283c49048eb941e23aa4c2ca071309268e50b89f68407285c10140bd942e02f24d0ca171345253e50b894e9307288c4c148cd944623324b4ca2313410b164b482c491af25a446b495592d2255247cc96911f123764de88dc91ab26f446a49a7937a269a4cec9bd133915ae4f9856a91b727cc46d482f93fa20ba4dfc9fb105d26164fc882e930727d4417471f93821c7a496c9bf0e3d24ae4e4871e921f271438f48e193861c7a46fc9c70e3d15ae4c1856a91bb26142b542c5925a0b1246dc92b0589080e4878202817b237405e48d791c202f246ac8df0179233646d80bc8107235c04148c991aa020a031c8cd00c5231e463806291572324031400d91560032454c8a90019229e453800c914b22940064ccb9a9a2f52636c03b18d933164248c1a913b00a444e4cb98e2a352a64cc3b51de50c4e1c08d84821b00e4086409f813e0c4a18ac09f0629076604e81d883b702740ed40db804e036a188c09f062108660148218821f00e4087410b8072042a121c03b048512fe01e84be898300f426044918056124250ac02b1989123e015848e8b2702842c94049804a01222cac0a10b29012e012804a81b3009c06c4a0585923be24efc3a71365149e05385268b4b0e8c76a40338066369a2d1c0a90b45136e02284da89ab011426a44d9808a136226bc04509ad12ae01984aa80a700fc02945a1815216922cfc0a90b4103c6054859e805f00bc07840f5805e03d2079c02f01e503de01780f6863f029c18f4323814e0c8a0f8c0a503e1013e01f804e80a300fc028411d8082047208fc041023d048e020812282430104090425d8086097212bc04304ad04960208124894f00cc25340f9805e03e2190c0a7064107be05281ee84b7010c12d425f8086097a12cc04304b112b601984ac895300cc2544233806208ca118c031046108be018822e83db02940f64963805e3bf24a1c5411d451056019841491ef087411382ac913b1c3438b8719001a086444e8a0f1221149e163832088c301340a6427197d211845f5827108622dfc21b8bef15522bbc2198435012e10744b18be1111a2fb44a1883f17ba1dc45f18527109228145038a2713be21bc43687b30f6e1ac43f488f717cd277e50c8a2710ae21bc43686490d3a1ac43f68bdf17ce265e28f863e92c711845f5827108a62fa42188b7f086e2fbc20e8943107e2f744b18b63070234ea4b1c46117d63b543f0494388c23b4249ec51f0f5d11867658be904e210c45bf843717de10744198be50fe620d45ee86a910e2289c50389f912860ec45548aef086610d404b855515da295c553884b08ae1d745f18ed516c60c946658cb106fe2c94732804d08c124de44a886c91ef2f7c467c51f0f5120561b588139c3e21b23f0c77117c51d2602684f888c31d9c5e3427184e22f1c7668be5106624dc5f5442f93e6277a138c27108ba39bc7698b7f17d6117c3f0842f17c60fcc5b18325197225a449e8d1b12c510be5f5877117d109c63a48e6f17d62fa43b88be304e22aa45778a591026221c446842f11ee0c6c18e8997102a0f54230821f1e6120564cb8461102910be5f78ed316fe2fac5f4877117c6149c3a4842f075e0e8c59288cf16c511863ea87a50fa6202c23083d891ef221c5f78e6f17d63b4c5bf85270e9210bc76a846516c607ac59288cf907e2fac26e826115da295c5538bdd020a21245028a0b1ce2281c4de86bb144e23dc46788c3885221b240ac99711861ce2409cbe11da62dfc7378beb17d21dc45f1852715522bbc52c8849140a281c513881317de22444cb87d10fb61f7442f8be700e2381434e86a317be05ac32148139da62dfc7378beb0ee22f8c29388491406) (ReplayFast.packedGroup 6 0x824155458b884e3d32177cd611e1e2892172c849140624d47ca8fd9141626ec5008ce7041e0d1c7fb8427084a21a404f426d8b4e300204fcfed03b23b2a024c3271092280c49a834d01aa033c7ca8fd919b6282c4dd8a0119ce2824459894f10da21bc35786ad05ca3fd47528c691176240c4978dcf11fa3eec0ec815d0de20f342c5858f03fa012404f826c85cb0b9417582ef04da0f340ae878311fe22fc024500385120f2a800c5c30e46260a7ffc36d171d3fee4d185c308de237a7fac849140633b47fa434790922804673886f0d5a1abc4368a03126a3f644a78ced041e00a41938ffb129e33b4109820f042a00a4193865d1f76377c4658c691346200440282eb11be11bc1e383470b853fee7f98ffb0b5616fc7fec46f13453fee45388a51202234c0ae82eb07993fbe1088849140624d47ec894f064e3fcc7fd83471fdd3fee4248a0319da36d42e38fb1091a373a7fccea518d2373c7dd848d0b8d3fde4248a03126a3f645008ce719da21ac43686af0d5a10947facea511a631a46e78fbb090a22947f9c5ad019e36d2242c5ab090a16fa7f8c327158a2c347f8893318fe25341b68f49016a0f227f8c3271fb20d2c0678ac5161a3d247f889409e930db47938f4902193fc64a78fef87923f241e34fed920624147528fbb1fd715743744fe98fe62eea7f3cc250fda308a7f2cbbd0fda2efa7f1cf5d1e7a1baa7f0c5ab0e3626127efc29f0f553f762d385e29fb7169c4c24fd9864e0f8c06b834a9faf006400a80429fab0d2c0bf83c89fa71e6c29887a09fa323f4491829507963f3e057815c9f9b1f5439d4fcb83b21bb2337c063135a19ba7e4c2eb1a7d3f1e2bb89429f833f041e44db59b6a21227e2c7170e3231aa7e1c7ed18e53f064aa8a2c9f7f30543f98c189f7b12042e14f0f842a3c3a7ddc6610cba323a7dcc38b1f2b0c9c7ca4fb78fe631ca6efc20f0426377a7dac64b0b520c9c1c480d51b7e26344ca8969116e18bc1e0834a99e30e2406a8cf11b7d0c2e23b8a25134228b46d8871d0a06141c3c888a1113e373c63483e104260c2c1624fb388ee1c3c38988a1001a24144c081d90dda14ac2ab850c9f6316ac2d6889e9f5f046c0a44fad8b6e22927d5cb01157632427d4c4df0dd13e9e38d8fa58b6a268a7d1c1d90de13e862fb85ce9f3f19347cec58b0dd13e6e10687369f330e2c4244f978e721cd416b822e9f2b0f8410983489f2725cc4b54f918b6e16d40ab8c6a9eb7169c5138a2b132236447ad8984999333245004f8f93761ba27c6c7f31f1735747104f898b860d347c3c4811f0b083439c4f838b4e394a7c0ccd710d53dfe32585c09efb2a44211837d047a387c7374f7b88460db27bcc7150ffa3dde4d18f75944a21aa7b9ce0b17193d8e006889f12f2238c2608e210ca219347b182131b9d3dc607585d69ebf127423f4795871633744378425084e21ac41488491402282c6c589bb0bc2178c7ae803d08ea1d2c2b38f6111a6083c47088a50f2a3d7a7b7c427084a32427b6c3270b5e268c512886f137e269c4ce8983126626d47508f610bc53dae38789a29ed30cb47a04f6782b2321a7b2c8a111da042a7b0c1b71eba00f4212886b0ace232475288e912123d8c31786eb02aa3d827b1c3270ca219346e783e1069e3a6c056838901b53d861e081d907123a6a7afc0b50c69335601e842510d6159c66a84c09ebb028404e86ee95ef2bdc00c8015002e27027adc9bb0bc23d3c3744f5989223d5e00689709e9f11d42ac85c10b7e033c26f85331e9d3d5619389a29dab3b540ad4f53835602d40be815a9ea31c343898f1e9e9f12444b58973113e1c642604f4d884a3a727a4c8ef11a53d0e5488f419346289278ac7130e221c3401e85bf1bfa122c0678f149e7b0764794c8ab12113c7e01e855f1e2b130400689789e1f0c9c676893513460d3474d87110e26035c06783e1113e373c32e8efd891a16fa77cc70d13453bce5b3869f16c93b9648181d89db716a432586e90dd61574464890903b205f40c28ed98c5e17044c889a49dab23f46344ed392fe1432766c5af0bc53b2e3758d530cba3242762cb4107162d7a761cec3070a0e2c5ad4ec396760e0459e4ea39d463ac460186b117e53ac635186a917e13a8e60f8c010d3e3042737c32d06d5399660d864f1819369e2b8857b09f136165a08775177d352e1548c929a7b29dc60d8ac5161a30fc59a86eb0dd2075c0ea8d3b8b1e16246484acf97f22fec5fb87eb0f352b2e077840706b12b1e08285e695872b0c59e838f16392b0e1c3838516312afe60f864f18212af617f830304152ae65c78ba91522311a55ac0950aee1ec451182aa95632ccc597876716452ab60e68122955315ec26d4aa5982e193c6044aa195322e5254ec42316f52a665488b7a952b2a445c68e0517152a063f587988f7b2a0461b87bd184900c60188eb09523108c4374a8d8afe207436dc0910dbd1b5e36d80930dad2a263ba877f184d2a1e051805295031edc3e18c2294fb29e4587807094e3127429085d50f52288c32287d3189529965aa8ba916e629346134a619826193c6024a5d965204145c14a5997e2193c5f94a119422296442b4a398ba606842e7443d887a19e451c4a5990b20f945b4864f16cd295618f82d3058e1eaa528c47b0932291251bc01b146d29361f287c3147a)) (q (ReplayFast.packedGroup 6 0x24d46a78cdd069a083c8058039006e04d202dc05b203621ac857cb53215b1fcc855c841169d35565a1877d16a5016e02d8d5521532fac853c77f17d135568538b0d1aaa3d72853c86b05ca429661f87f3108230c2851c3cb21430a1c3d542e590de1094213838b1f7201847cc8a03141624d44dd8cdd013e1bac37481d9120a2b042c78c8e80b71aa402d884317b9016e02d82e5213b028404e8b0d1c931bc46aacd551f31016e02d90a10142027472442e58d5218844218bfd14b62aac024c38b05ca012202dd0a1213a016a850cd451f32405284ec6a9202601861c5884919663f6202dc9b90d52427402d806110862ff4555838b20653ee61c58fb8a13b109435486ad0d5e210c52d8aab1d4a42745fd509f9a763e8a84ecd3b12063e8a84dcac50efe2b0284cc3e710b20ae41e35097884e10946344f7b865a3dea84ac86f084a109c42d88570dd23fac1f385371921424e306904093cf2b6c00a8019002e279a848c5670b15423e09486eaa11b13fc3164f118cbe3c42845c94f01653b967ae8feb0dd63a940c28ee4a1131a8c7f586e918d2323c450852b0b6a18b2843c19d029d421632786a31c963484437400d8a1a26040318a830019420e0d880b502b9420668d8e4aa0ff06cc81b502f9a36392c3248cf907ca2fbc3bc8c2b064e0d2c06385d5094634fe3c18bda816702bc05983cb13460ba48274cdf95f2298c559832707ca26ac50c8a130e0e2534673834b079221b44378d4102fe02bc81781b51a7d26ae19383e51c96216429e8cdf0cd6060c0c683c913530d2c38389508cd719ac45589aa921f14f419383e50cd626a44d689ab11f6018c7ca82b90f8224cc1e5815d000e002405d876d121e260a83ec01713891cbe00380af069e1cbc10c507ba0363b0a83bc07d052941c630785f51eba28ec46388ab11ce2404838506b869e02bc06d4d5f802e27e2689d015171d011e7ea832707ca392c42c866319be000c4378a27144a28ac47a8707129e26ec66d8e9b06960f241e3820f015e3d7464788c71196011a001c847064e1aa46af8d1320f2000a689ca5319b6344c52340038d5e0f9442c8cdf1c96198c7ea832720d622ac0018039152e24041b6815d1282253c1e44d5f8d52357c83b9079906a2bc283bc6a91faa41ac83ac84315553f5619383e51fa9011e81b898911ce24a402343138626291a023c07d00fe06c40d480db052a1edc3778137008e1652839c849158941c681d80db02ba0d3c0d8820f0bce178c23988a49fab3cb450c8a130e0e25347ea506f95da295c310832707ca41bc4378a27144a1c1c70e8d19129e0db472583c90362198c81b506f8d5220d45ee506d9e5a31940684fc98d5a1abc19383e520d628645098707129a339c1a583c9078e21b40648fc8a0d71ab4357832707ca392c42c866319be323c4658c6913c641ac4368a27144a1c1c4a79037079141ae19383e510020bac3fd83c70f9a25443838a3c99bf0c9c66f4f9d8cc63e7282fc8ed120a31a40ec905ea0d3411c5a650678bce178405c810aa0cb031c1a75063815a16cc2f15061991e414c634505f8dde3ad42ac85b30216179a82ec7fd1861416e109834ea0b3031c82bc269069d29c65f58b0f14f2309c8258a7101d603842e787ab13f2129414f8070a0ab20dc54b4501884a109c19383e50d5a21a44698c69114a323c7e885010f7e1c6c3cc45f58bea183c59350538d5a3fac2ae90518cc63cf4377504f8f260a5279bc027004a33f409a410f884a108c21383270d5a1aa437388c918d2356448088f1191e0ae41e5815d021e3cda826c83716fd410e50c8e4b0cc619241f288591e5a289c4a88425084e0c9c66d8e9b1f2a0d2c8219037041e373c0638aa707962484755829515561e3c6f5504b8ba22faa824c93b1a9e04d2823c7ab208b285c39b5043944e254472586631e5a1094213832707ca3a6c7ca9037041e323c46583cb18d224a43568295118a21aa819c425084e40ca820c4a30b9d40fe74d8f95207b083c643503b8b6602d42f150339092280c49a8f95191e31a43569032a07312742e75037864e3e541a588ab015e24040ae5033944e26e4482903318d13ee667c8fb8a06b1ab4819c55d03b21bba818c1d91d6940be19383e505d60f1c4a889550e0e287c74d8a3d10b2083431c8c128f2f0c9c50c8a130e0e26144a683c9078e08043cb829500ba084c0ae80cf069d409e19383e5205a35045138a250e0e34644a78fd91f2a392c1e48667204e23ec6e7502d864e0f944648ea5120240b472588590cce19a46e78cdf9f2a0ae466f8932a05b0c9c50c8a130e0e253481383c8a0571e5c14a502981ae0d3a813c3271fb20d2c812c0cf02b9408e06b9021869e17041078feca03f16b406785c09a731ae469c501d8ace17826c9c6b91b2635c280dc6a92033210c5a3501787160c9c1f28a031402346449a894f1c9621647dc8e9b1fb20d2c29e820f019e16ec6e788c7114a260c47d89210e36057414a83caa02b1aa4809c84317f93fae3568fea890b3a942428c68a02334ec374500f96e21fcc5b6500d96de1fb45b8500b9d4a31a47dd900b1fda36d2805c0d3019612166e784851141402638987111141401e3548fdca00b30643f68c169fef3eec6df8fed8b5616b44504f4d836a075c373815d0b5a33c2087c0b5021d3b2e24087389167) (ReplayFast.packedGroup 6 0x33443683c9079a0f8c17588c91212427c678c10f17f639bc41f88db847a30ba066c6a90d5a1abc211842510d2425c4648909019a0b965bd88431765033649184fd1d3e0c9c087909f07c63a6c1a583cb041e031c06682950baa22843c4854112861c6c044879919e6378a087cb8d013f210c5fd4037806e016e5a58c1b00931dfc60c4037864e016c024886f10d6109c212803715aa2a3c5a48b55168a16a43258b531c0a1fe484b897f013e0e3403cc0d51b6900de4378425084e21ac03c8389006e295c5768aa717d62f7c6dd8fb91406282c5f4893513761fe46e89097191e34ec32686e8806f21bc7da8cf1181a198432e803680f342a443780790c96198432e8a5f155e2bd4606838b1f323514819407990de1094213886b064e01e46068ac5161a30fc70287f9212e25fc04fc5a91db626e44db8991130a26842df862d08de14b428640799f320b94030ca0b13763d72024c6a30d5e1ab452f8aaf15ea2d245ef8c0d00f23ee47cc80610092282c2129097137623247dd890903b2302c69d86f080b7016c087809f16a621ac3f98b4f1522210459e409f813e236c8544d3d8fa2219246dc38910de1094213886b064e198432e80d5006e311453b8ac5161a30fc70287f9187231a47dd83e104260c3c7ca8939126624ec45a8d3d103e236a69ecac514ee1fa414382890f563fb43e89001184d00de06a838910de1094213886b064e36ec7dc8a03141633b449a89bb19ba0d347ae8215041e00dc465807b1ae21ffc6ef8ffa813f027c854448587c63c820fac1d91a761bba04fc86b1522198404f90a5171d027e4378425084e21ac548838b1f723e645018a0b126a26ec66e8f5d013e2a5c56088410fe62aea087c649064e1a740878b55168a190c0a886a9168e2a3c51f8ad50d5a1abc0fa886d090a25446a2884910863b0a242c3cd07920adc1758fbb18d107d6211901b1679043e0fa90a907121b9c06a810f01362c3409c8d511f31043e1c486ad0d5e1a743248621064e01e453b8ac50c860544087886d187e1fec6348fbb07c235d47ca410f80f22b1453b865d0cc20e2437286ad10d2425c7dd83e11f2a30fc49c893312760c3c72d894d1a9e043c41341f58d521ab4357869d0c920c9c0fa8aed154e2fac5ee838b1f723e645018a010c86253c63f815117d2210c5bf842318e639bc79383cd0fda08dc634834792460a520fac62103ea0d1c586877f16110d1e35486ad0d5e0d1c53b8ac5171e108c1be8c731fe20f847dd8c690ff630fa1a3c6ad064e0e2c7dc8f991406280449a8c7f19ba3eec7a68423152e425a0fac6a9202607d44218af083eb1aa4356862107163ee47cc8a03126a33747dd81f520ea01220fad075212d016e31083bd00b607d45488ab9167a2dfc56e8d3d05c907d619386af0d5a1aa41a38ad5147e2a3c5aa8b45167a3b0c424842318e63fcc5018a0119da24d463f8f491cde3c9c06a8dbf18d20d340fa8fec868f1ab43578621064e12141c4834715da2a9c5f58b7f1b763ee42118c731406280449a894f18fe37441b68e6f1e4e03f411b8c6917d223f449187ed02ba0a541e6434787121ab43578621064e035480a8079188a29dc5628b8f08460d1c63940798d5a1abc01b842500f1121635486ad0d5e0c9c2428aed154e2fac5bf838b084631cc4248a03140224d463f8f4906da39bc7938007001202b405c823d18d22fa47d1c34d13461fb410a871e890b427435486ad0d5e1884193848514ee2b145c7842306fa31cc7f883e307c230fc3fd8ea51a76240c0ec86f11372264470e901f1e91121619380611f32280463f84851e9b012401c803b06e62a5a024c38b1f32280c49a8cdd009112161c58f99140624d466e8a0b1376351435686af0846109454b8ea520662e34481858f1f45016e310832700b612144378427084a34f456a8a3f151e2d545a2838d1b7603545018a0b16a624d44dd8fd906961ba41f08d3a9a7b21bc2128427071233c452b8aed154e2fac6dd8fb91406282c5f48935137637448084cf1871221bc212842710d60c9c06a90151e9a29dc5628c3f0ff2425c47e8d3d07c2084c7ca8cf1126616b47f6894d05120f2c02e815c9a7b2b1453b838901aa40540938d3d137226443838ff7041e0d327a6c38901aa40546dd8037141626ec7f544858c420c9c35786ad090a2d5c56a8a3f151e2d545a2838d1b7603545018a0919da24d472d85c71fb20d2c1a6848107c208345a98f4d10da1fb47f78b51169a400e3e8873a9e9b1ab4357842510d2425c7528d3b191e24bc29d8311104d121624290a89ba30c9c1f18dd0890b0e2435686af0c420c9c06a9015201621b403c8c4514ee2b141a3cc3f0ff60d1c4c88707203e3e547ec834d041e12121a3c69d0c420e2406a901500f229dc53c8b0f158a254435786ad18d2400c3f483270fe61fb461c834702f60f8c63d90a1078d0d1e61c8ac50712035480a8c6911fa26e44a88a770c420c9c69d86f1068e0d347a6893b079a22d41438ff90f561f446134347924623f41938215041e0a547f68ff7079a26340ae898300121c7a03cc0d507121ab435783271b7600dc5018079126a0d1c1a650158142027404d86f1027223d44dc500b8d5e1ab421280372029400e19382b107c2084c64a8cf10c863fb40a89002806f03541c483271b763ee45018a0b19da)))) (q (q (q (ReplayFast.packedGroup 6 0xc9c6a98beb16aa289c3838fd91f2a2c3453b8a2b137638741938e7517ae38842c88fbb0dde24140ec842703560db476dc841171d39d639f8a270e0e3f647ca8b0d158a29dc512832709ba20fc5fe85a71e1e35565138d91144a169c2f08f5b13463eec23a8975920a25d47b684c09aa72c345628a77144e1c1c4c880d5069a083410a8c271d96312e2e385c30cba377a55cca271a8a3e6442486d79d862d4c3b290aa8ad700dc5138707064e0ef42b5869d0d461aa436b8b55188a30345fe8d551db60e2461f8c4b0be63ed236bc037144e35147b08037144e35146dd856b0d521a8c34e8707064e0ef436b907b16322d245a385f7189515ae01b8ab91cea31146a98b3516aa3d8c61f40ad8ca202b2282cc8f1b9e31a444f87f90a0a15aa7b8cc390e1e309a7b6ca2b1376289c6c8807f20613ca637586e9035607642c78f289ec71e045448bd709461ce4306873505ae217c3ed8f7114f9354e5aa8f631aa630c27b1cc3f16aa1cfc1c48c0d161a2b1453b85b9145626ec5138d910e0e2894193878115122f5c251883f0e6a1ce45fe87d1041a16bc61c8f6d069a178c2f08fa70e3a03240948eb51ec539d601b8a271a8a39d47b0cf9916ad39d601b8a271a8a36ec73a86d716a6290456b877d0ee22d0c5a6860d09461ce439a82d710be1f6c7b880708daf1b5c01b4e759f322c6255cc037144e351455c8b571f32311255cc037144e1c1c193867b15722d547b08b35187e3e8c5c7837d1cea3ed27d1c03715723e8a73ac60d0ba241040638e75184d3f2e2c88e2103121bba7b0c03715722d547b08fa3171e3df47904fb58f022f5a7d1cc3f16aa21047c8c76918613d8601b8ab916aa0e245138e1d064e2ff46a98c3110822e3c2118ca09aa71da461f4ab98cf6289c6a286d71b762c645a9877d0ee22d0c8498b4c8daf289c6a28f98806f00dc02d40ad82aa18ba01bc3bd015a21ac01b90a515711936193893513420d3c06d800902b214ae2868634806f2244056886b152200dc8578b3c890b072432240378efe00da1e0cd3b1f9500de01b80ad090a0f044378ac1071610942138a911f32280c5008a0b1a8a24d46c589bb19ba3d347ae90330a56232448481d90c631bbc29a86ea8a572e3443585671aa6076448188eb20ce027a1e0c38b10de10946dd8fb91406282c49a89a1137633746e88f5d0efe2b047b08c0b0dae425c647864d0dd214ac316863107823e441078e9a8daf1b5c6b8883f185d3d867b08cf10cf617cc8208ff09ec319ec6dd8a0b137628046c58a03126a0e2c437886b064e2fec7b085670ffe354c2f3812906960d341ef8215186e34f46124f6197f636ec50589bb1eba33c484b867b071636ec501893519ba28046c58f4b024e0c9c7f884a30baa031c7f7834b069a19141ef83bf041e13f44328d3d1ec21ecc2f18c3710521e7a7b0c0ff114216c44d1879588ea1782242c38b015a21bc01b85b9064e3e8c3bf8485181621242d78a031402282c4d189351342362c4dd879519ba17842f182151ec13e8e1c58327077a19ec3218fa31b76280c49a8c4b0efe049c7f785d51f6a187c2518ff18ef230927f7c193018200ba7dac5f319e1018603088489f471dfc1c58327077a2ccc4248a03126a312c3068cf09e9b21bc2128427064e0f8c0668ee5069502b635480ad17fa35544368c3f0fe63c8641f8c309db71a8c60686a917fa1a746898b3506fa17dc625893318fe0dac41f823d186135563548bfd084635464218b8e815b1aa40568bff1c921db45ab40ad815a0e344248a03126a1aa4351869d006e0c9c1de8d5116922d1c62585f31aa935460568037071a212450189350d46354474fc77f181535461c6869d064e0ef462586a91aa235d63bf8bfa9aa317cc3bf8cf18f062f52625c67b1d3e173c2e886430c7e031c0c980c102ea11ec2a0834b012602141ef852518f62192056c037112202b432486a90d5a1abc351832718963a8c5578af516922ca442185f707163e645c185d1140628042118c73018e24d463f8f4906da0dac1a68f27000e002405c823d042a31a460589a30fda1c7a625c6490d521a7419383bd0c8618fc0a88d5107163e646788a0315a22bc449a894f108617dc56e85cf0ba23afc2a080c718960f7c1a68865042a1f7457e4d518d3a190c0a8863f1d3e1aa41de8ad720f62d1c58c8849108617dc5018b3d0b9e17444a78ebf08f6150407580e107be05d4432809318f61492678c6a9064e0e2c7cc8a0118fe35441c58f99140624d40668a0118fe253c7dc869d0c92190c0a886a90d5a1abc2dc83271aea21b41e682eb18d223944918cf10fda0a54003820f01b60d326bac77f090b108c08740cd864e1212056c6a90d5a1abc35183271aea03347518aaf1692210c1c58f991706280c500842318e624d463f8f4906da39bc7938007001202b405c823d18d23e8c60540cd8d5203345ab8bff07163e644218a01172231fc2118e6f047a392641f8c32819b35d434e867b0c8618fc0a880cc9aeb028404e8e4915a9033635486ad0d5e0c9c0668a3f151e41ec5a388491086280c5008a0b167a253c63f89bb18e63c9c75f88c907c60f84484909f16a50336354832707163e645008c7f019a354601c803b15560dbc4218a96819b0e2c7cc8a03126a337450589bb140231fc7a5894f1f721aa435686af064e) (ReplayFast.packedGroup 6 0x354c77284230cbe2dfc5f487f310822f9202ec1f5143a26ec52c8a1319ce21ac19383e514321c1c493894d1ab201741e080d720ad0f0619383e50e0e249c212842720a6393c375405d90d60c9c4938425084e2fa470287f9212e232449189090782017441086ec9ab319946ac4f4d83ea28744dd8a591426339c50c870708463e5482a8f4c94b32bb432f8a589e9b0f9419387070696249c7a6886b084a109c7728d598cc6197c7b787f917d107d6212842707ca392c79688590cc6197c52b8aed154e2fa43e38f6f11561fe4484886b145626ec0fa4d55884a109c1f28327071241b46aa8a1914262874383894d12d2339c4dd8927199a0d2c7ca886b041e03540648aed154e2fa470287f9212e3dbc7e8865921113556193838920da10941f28e4b10b2198c32f864f14ae2bb45538be90f6e1f1c7b788cb0ff224a44358a27144a1c1c4a78d1d999a41fc80045f58946174a280c5b10bc1011e5dd8edf1779000e01b82ef0006011a087c8351d45000e35486af0d460f941938501021e17d4373837d00063f5450c8a130e0e38744a6834b06da0f24057810d1a3a420a087c6a908461b9c0874cd5906e2e02493c02700520d3a373c7691fed140635786a307ca0c9c1c4906d0bea14040018a1914261c1c4a6834b199a3e541e483c70192083c0ae8901124e339c43687fb0fda0a52280c389064e41b41f284230dce392c50c8a1b14261c1c217894d19b60d2c6668f950192083c82a86a90d4641e428046e790d2108c193838920da1ab41f286630dce1b946ac8c4b20aa24e684b8f6f1ec20c3c3e389391cb6209a625c83715b91e56064820f0a0117d6354883517f5011e17783e5006e0c9c1de80470bea1e546258a27144a28ac70e8d19129e26ec7258f2d1422198c32787c714be2bd46e788fb19aa0f2484188371aaa2e0a66ac6630c9e2bd452f8c8f120a2abc213842503e9312e3ca886b0fe62a447fb803694b3028404e86ec927721bc2138a9119aa162c2f44795806e0bbc0238c0b210a108c7c845f587ca0c9c1c4906d0bea24ec5138a250e0e364468c834b19b6392c06380c90c92198c3278eab155e2bd452c903f0b621e544c2493b8b7221bc548886b1c0a1fe482a8425084e0c9c1c4906d127623d43838f371f2a34ec625864f1f1f392c71786e898972bd4625493b943224ec7bec64f1c9517d6193838920da0f945608a731612302c32790851c96109c2128a1914262874383896919ce26ec1a58ccd1f2a03241079088808f00dc17783e51f1e3e8c5138a2514561c1c6c88d19129e26ec72588590c92406c3e1804715162adc30790411ef9011e1f288590f8e392c33186491e5a18842dc83270bea011c1e4907120b217422fac3e510b21f1c72586490cc63cb419390310bea4042818c4250846109c1f283272062404269dc0a11a7540c63078f5d20be28ec647501b864e2ccc30790118ba2031c82b834a9f472a444358fa320171fcc7fb405d80ba0c9c0c2817d069e40061e5820f05293fde419883717113e3e31080370b720bbc1f28327071241b47c78a27144a28ac3838d19129e26ec6668cdb06963e54725804710b2083c06380c90c92198c21384251d563d7481b8dcf07962484827829513461edc5608bfb0b6240fa7c7c03705de18847c74fa395223e4641b8b8c9f1f21ac548886f0b7220dc5c68a4715ba2a5c70287f918961c1c49d4f7d8f022a8a625c389199a083c7ca83e5064e0d2c212842720da425c69d8f611fa2198c7c78952927710942138327071241b41f289b914323d7472588591d4a410c33187c71276373c6a78f368ad71d8c61242ef806e0bbc5ab888b16810bbe01b856b05de312c4198c331efa2ae2787c5a70bc1312e3548f0e85df222c6258fa3177e2ec47fb82ee9aab0df41b642ef9f220bbc1be8975906e2dea177c975144e1c1c7ec8f95153e2b94527832709ba20dc5bd8f7d177620fc5d985a705de35527fdc47509813e8e7d18bbe9fef1aa47d9c83517653e164208bba98970c9c1c48bbf1f46289c3838dd1176203541c4870719b62a7c5728991069a312c24082151f0a2ee27d1cf911ac221b43f98833106a2fda7c8c83715393db63b48bba9e1f20d45ff456b806e15ac7878c4110661da46194f6392d226d27b0c3891ba23e546474f0f806e222c5da86a3106e2dec7be8e7590662eea724c56f0b3d25d63c08bae8ad700dc19389750ad639245138e1d106e2e441be836b047a20cc6194e499ac22ffc4368c410fe639222b5c67b006e222c2b58bbe9aa70c9c1f0905a92eb00dc2118975157320dc5c8497591162efc33d856b8f021dd45d78bb9090b182c820430b890a18fa01bc03710a6224202dc65f210100de02d80370ad62ae45aa8c451aa60dec1c48f0f187e39d45f58b0d158a29dc5aa8a2b137628944d0832712ea30342d4864b134602b4316862f09fa05640ab830b1f6630e461387d1208a1eba4bac73f0c4220fc5fe8beb144e26444ba8d018cc2035c6fe4975966a2fac5868ac514ee2d5451589bb144a253c5138d910e0e0c9c5fe85a70bc23f744d1847501f634044ba88fd21063d841f0821307960d3c14488a29ec33eec7944d0189ba164454386191a021bba6a9c0370ad62ae46a98f0f8d522ff441f8e749aa7354c73acc3f1f222d526a9cb5517d630fc51387071fb2)) (q (ReplayFast.packedGroup 6 0xd2c0fa80c7166607ac7d78b8d08462a445138e1d04ca39ba7d7c39d1f5d42461c58b0915820f941938ccb17d2169c7cc8a03140224d46c58ce7069607d47ee90630bc221bc548909110d5332e3bc8c25199622dc50f8e4b0c921e0c8208bd499970e2c3bc8c25199a08343c18ccaa16b22d44df50b38b4e2d12855d0ab18d142c633885d091b3236435e50aba012260a833d0671b6642ac4448bc2a15f11f42ba84d4a157419c4478db2a1531c7445250a590d638143f98c2ca0cf419c5a0906716ae22346d950a18902427e06385c2a13b1094847c7fb10d934963ed8d24a11306ac0ed5081a012268a83fc4a501e141ee01e80390bc941e638a89a2a0ef018c4c55029864e0f8c81450758c1219c431f870b0a3e14640785067a0ce36ca838c38b178141be302906d8ce24102833d06720d72f043bf8bbea0cf223462290658efe310282fd055209a373c82dc6630f8a215a826c66520430fa442d4db39b662dc4810904d167541664dc8e851f3a373a82ac3e720a71f1c42c504f9b2226447ee81291bf941363b4883316d9411e4c88d91137637f48478fdca0870b0442c50338f822162818c10b0bc540be11e8e6ea04336cc5b98ddf9bbe2cea80dc7d1208d404623d85410951377e3bf8b709b67000c6d98b592022311c6ef837d1d9720dc5c94ddf96b2377c6158a4d1885377e5ac9011188e377c45b8a1f1d96392a7b0c2230e6d3b2e5ac8c1f0cbe2fbc3248c431d96182c80a4ecba08240526efcc1f20362fbc32f8e4b143a26ec50c832707ca2d640fa8fd9199a083458a8acd14fe3d847658ddf18853b2e4c88ecb0b7d3d865ac865f1c9628644c88fd91f2a0f941938a1d1376364470e81f5162a29fc5e28c431ec23ca47ee8c00a0372d646218ccd041a353480ac78117b5404660f838b00b640ba6d9c003189236cc800c88b17893f2645f88c69bbf083c6ef8fb10b1e240c7e44fd599562d627e4c6f1035e07627d1c5a90b7d3d8659c8b15159a29fc7108f290dd61ba45ed81d30b1e1804455890903b206b41b68b93073a046c0a480c7069a377c2e04f4d8e362292772ccb31f313aae25985009b67000c6aacb59188e32ae3bf8c428c9b128c1a3c5f30b9d0a261068caa821f19ec2e840378a5e1e72001c003006e0a2460e83e516962be4559832718320d1c3268be11aaa21bc6a0886d1b66284c4a683c9036a043c3cb4db38fda305c3f483e510b21ecc3e19047182535565f083e515f2298c1938a27144a1c1c68c894f1c9621641e483c72132195433386690f661f0c45588cb1826347648089290e6e08341a780cf0b7605744c2807d19bf0804827464d8c9a0df4177464d8c9a16e466f810f8c42043a4d4c3270c92189475583c9018e26a2326c5b907ca2be4531832710de289c51287071a32253c725885921320f241e387b30f8a1edc3e181830cd6231c4658063182618a4473892913022614100829501021cdc1068ccd07121932187c427084a3a944c386670cd23dbc3e3830f0f0231962c9882694b30c9c1f281f50846199c3348f6f1aa6033c2c58fdc8a0b232c49483e5064e3472258c3e5126622dc6738a1f10d6392c42c87f90cce19a43e38f6e868f00dc00183468783109421383e5064e0e247b080d1199a0d2c84b866b118e083c0648587114a12c4282434788460bbe41b8b848513222c5db405d98d21fb41a34003806e0c9c177885307ca000c56a8a8f05122d1432f8e4b1432284c4c8894d19ce017484283c9078e21bc6a0886d036a0bac34e8c6911fa2d240a88b450c86191c2a1869b02f6407c0ae428980060bbc01b828916a642141e08d61127320d45a349279a3225021e0cb49147e2b541f28327144e28943838d19129e392c796885907920f1c84c86490cc61ecc3db87c302a20a1c46388ab11962d4448a890112521eac32186450af20f040ae8007015e08641a743c1834e01f436f82951d5607dc8324289800600dc02ec423106e2cf2001c2ef006e000c02e908507ca0c9c14483c10d5e1ab435489390cbe392c50c8a131c3a339c436892720f21e5a493c03900760dcc82a4797864e284c4a683c705d60f2450c8707124e020c4648c69125224043cb85ad1fda05741079028927342145ef904d06fa3f5483743c187ca0c9c4378a27144a28ac3838d19129e26ec4938e4b1e5a21641e4909914b2198c32f87b3118e2fa447387c317c61cdc106906a851342141f28327051221bc1e0865f03ea1e566328e4a87830e241e0832720da421452b8aa71f910a261c483c1064e41b41f28a27144a1c1c68c894f124e07d46668f951c9621641e483c717d2083c33187b7119640dc494907683eb0e246d9405d884601740fa8795209a312c82a84230d463e4419383e51c9628643838927142625344c886ad084a109c84b88d311fa24e406780d702ba0f2c6aa82891fda22944c28d5988de16fa6aac3271c960f9421380d70d5a1094464890914321c1c4938a1d1376427a49cc92720411e5632f904c83eb0f941938389078207d4553865f01aa392c372cc6506950f06576865f01aa40520fac327071241b435183e503ea392c50c8a1b14261c1c217894d124e33341a58f950f2907d6193838920da21a435686630cbe1b9452b893917d101766aa8f4d084641540fa8a1d1376284c673886b14321c1c212842700ba) (ReplayFast.packedGroup 6 0xf941939027206e3f0484e426b87ca0c9c4a68ce7079242746a081b520590996059877f08462e3c27f82651432210c3838bfd0d6202cc3bf8389166a0994509894d1436396c50c8bc103d6108c5c78869161a2b1453b869d07ca0c9c606884317fa1ae418788b70b4e260c451826b0f8a1f1c7b782692051228e2d38ac5161a425c6068991084a109c53b83270b061c2c33b867314fa0ac4478853311ca17147f0871d114523c684b832720463dba472c8fd064e017c29985c5019e3f440ae8201079509ae1358826861f2c345628a770dc60c3c45bca8917d641b47da4265961a2b1453b83e51c96216482a87c30f6e30e44788265184d13fe059877f161a2b1453b83e5077a299427f88b7143e392c42c90550f6e2394478cc0d0d6a2962472cc3904cb19245e08423171e2c345628a770d3a141413289528a0b2fac825864320da3fbc0f5907489ff1dfc2118b8f07ca333410784ff142614143c7c6b1202514164a683270696031c7ca8bc108462e3c2128427161a2b1453b8c0d21622fac0fa8fd9019e2cd40f58faf17fa1ae42d3909713063f4438d88a089ff3e542118b8f161a2b1453b83e51c96216406687c51ede099635c901281670f9419386e3187e2b045398b0907161de47cc8fb91406280468c8935129e339c7258859019a14f446589e30f9a02cc1e3878f10d902ce5018d191c960f9442c853d126a0e2c066894f0ef2109c2128f6f0d6a405c4874053a0ce0f941938db320d6014c132877f14ee2b1458684ff10de289c51287071b2234644a78e4b10b241541e383c90f661f140c18c8f1b9e23b447d850507120df459a85fd0c122ff45f580b321063f7227fc77f161a2b1453b84ff07122cd430985fd0c122f5c5fe8beb0b4e23945138a251b2234642f084b52121239625885a7084621ac70287f30ff2354c84880cf1432162c77f44ff8efe23941e083e5064e2fac27f81f517fa17f459a43c18c0a3ed2132c3e5187e2b045398b0907161de47cc8fb91406280468c893519ce392c42c886f10d6033429e8f6f11961ffc4f187cc82af289c6c88fdc80a7419c1f28db304ca014c0ab886f144e28943838d1910b21ecc282838b06fa0f02282c3bd199a1dfc106873714c9055e211815707160f066a88bfc82af10941f2832711ca336c1a58f95018e055c5128d19129e1dfc7258859161a192406687c50f6e141432a904a82af21ac3f9877f1e422ff2029cdb320ce09941f283270dc60f041c5838906fa29dc5628b0d166a07ac029886f144e28946c88d19129e392c42c9055078e0f243d987c50f861edc1438183191e373c61c88ed11f62484059866b21061eac2d385e90f5e15e44c28475040224b414a873f05ba2072059cd910b5e055c0ac8985021608042f48475113d014e1e0838b07122cd45868ac514ee0f941de8053126622dc2588ce7143e21ac7028e4b10b241543f487f9187219243d987c314b229c46064053884e0f041c58389166a2c345628b0f14ee0df41bd83e5064e02cc5f58053144e28946c88d191c9641543348667115623c482b893b8b4e033c81840538b4e0c9c4358e050fe61fe46a980c7019e053c2c5805309ba424450c8d91130a17a423a893aa123392c82a89529aa7425c1f283271aa60d3c107821512a6392c50c8991130a1714237871e92a719a43338f6e81670f041c58389166a2c345628a7706f60f9419383bd0b72254c6069091144a34644a78e4b10b2415432c865b1b9e22ac49088e904d20d3c06d8007016542462d7886b1c0a1fcc3fc9091018e052407d85e313323464725905514b1424684b83e5064e354c1a7820f042a29647258a19142626144b4871f08ee18b252cc6590cb63dba4a9c5b907160e2459a90b10ce2031c07585cf069e083410a8c27094a29f44a98a251a3218e442c4953984e21ac70287e918721f5453843c187ca0c9c4728cdb06963e541e084ff10de289c5128d911a32253c3bf8e4b07922c345f586690cce16ec32a8dcf0bc623ec84144ffa12229642d7895309fe289468c877f1c9619545f544ff90d61fe4666820f1f2a0c9c1f2834b19b6425c3bf8beb1fb2033c32a8f6f1142392c27f8ee5942625a43164a59884a3e541938cdb07ca29645128d19129e1dfc7258859161a2fac33486670f6e141252cd09112a621ac3fc8e05084a109c666820f1f2a0c9c1f2834b19b6425c77289990efe2fac7ec8a591fa2392c845c955143d3b9619383e5069634644a78e4b019a3f42472c3e5064e24cc45b894d19ce287c437886b1c0a392c42c90550efe1fa43fc8c390f661f1453b8ac5161a3dbc0c190a287830f9419386e30696031c85883c110de289468c8e4b0c9217421e0c32707ca0d2c0638ccd041e3e5466d85b9077a23945128a291a321dfc7258859158a2c345328c0d0c92033432c85d71b9e22ac251892111d22f5c84583c101b523962128ccd041e3e5419383e5069616e4526886b1c0a1fcc3fc8ee5199616bc4728953212e42463bf8ac492a71dfc58648e591ca248c14a908d079625444a98985134e1c7c23b8634a11b05640aa80da9dcb21ac3fc8425084e33341078f95064e0f941a58cdb01a2032466585af1dca284c4b4877f158a2c344698f6f114a19648464ee587ca207c42c4ccb8efe3032132cc3f21222fec6658be91dca0e2c1f28327199a))) (q (q (ReplayFast.packedGroup 6 0x2c6406380cf03d63ebc0ae86b1168d1cbe5478a3f15aa0f941938e4b10b2415445186670cd222ac4658c8f1202245c45b87071a8a21247618843168e1aec35c8c69213a28944a783c90e5e057245bc951144e0f2484e8d41036a31a23c7c0d51b7632cc1a546e7816628fc56a83e5064e21bc5138a250e0e364468c894f1c9641541e383c90caa199c33488ab1196240448b908309623b0c7ee9018816702cc5aa888f1681162e0fb82b5052902ce5a28a8f147e2b541f283270dc60804437909d10da35043f98b4f016628645098707129a0f1c1e481b511a6245425888411d8512c63b8834903ee0f0615a821881672a3c51f8ad507ca216445187c3169202cc5a6420187ca0c9c5138a250e0e34644a78e4b10b241541e383c90f8a1f0c0c188ab119619ac47489170c522614100821906920d3c1c6908c80bb2d04447805c80f71fe425a8e0280bb2d4c5aa805d00f612c41e08b45151e28fc56a83e5064e21245018d19126a42441a586b901aa2d1c2fe8b18878318141e0407b90d2108c59e8425084e2d4c5478a3f15aa0c9c371807b071a210c5a386b90d6222b45a489790dce2d142d39091143226446c88985078213743b2878f203e36ac2c5846f0f2f13042f2478fa122284c4a68a1b1cb628643838425084e22b44c5909711fa0f9419386670cd2254c2c987c7104e0aec159871f869e40941e546e796a60f04836862480f701ec68d8423167a2a3c51f8ad521221ae480c407b87ca0c9c5a2807b168a2a3c51f8ad507ca1b8c725885920aa1f143e188b7169a196c5a480b3a0da0f0202ecb5516a6017405984b1871a0c3e58c8613078102ce1f288491406280468c8ce70166216202ecb5508462cf45a9805d071a0c3c2588a1319ce42b443544b1951e2b5451f84b108462cf421383e5064e392c42c90552122199c33487c30ff2323c465886b11da245c51390191b22169c49d8985069e13fe0fd8218861f2d545a98b45061e284c6738e0516a20f0427f86258ee22d3227fca4115ae13fc6b486870d061f5403844ffa0820f063be8b42861f2d145aa8b5307ca21643d987c3169a1df46b48b4285cb3e6c1a7405d9682108c59e8a8f147e2b541f2832700ba2d14258834b018e035458c839d03d63ebc0a48b4701f609962d385e31c1a212202ec3e5064e017403dca190e0e0d243b8820d0efa2d346a68b4280bb0f9419388590f661f0c5a6881f10d6289c3838f9b0691014e8338db300a613fc02e83c11af209a43ba807b06fa0c3c1f2832704ca0b9450c8a131322253467383c7079242744368d41036a1fb43f9879718d218942d489850402356438f42e580f60df4132830f07ca0c9c725885920aa228c33386690f6e22ac6478dcf12020b9435d86b90b4e31a484e8a27144a26144a783c707921b9c3c742e5911e0b92187cd7904d20994371826b144a402c436426b87ca0c9c68c894f1c96216482a88a307921f140c1866a80f709a44708d7907ca0c9c03d88f111c235e41358933061d09ae725866920aa199c465892907ca21643db8655064e2534673826b078e42740028294861f29341f288590f660c3a03dc07f00f6020435a902691c335e413483e5064e1b8c47088e511e328645098707129a339c6668f95078e0f2484e886d041e06d43f682951252099404148e587ca392c4d586b111462a9c4d48aaa91c31ad46a08d21135522de33586b51edd1416013802514a6336c8248a3a89ff0f9402e83c110de289c5128d1910b21ecc3e1850509fd1e3e0ae80090ed224b2373c707041e08041a785bb130914161be86e689ff1c1c187cccd041a1cdc18743c180ba108c373430f911e2ee2134c88f15c909964478a9e8167207c435405d911e2efa029d06707ca36cc02980b30efe29dc5628b0d00ba09a4187826507122cd430985fd0c122f5c5fe8beb0d761ae41468a130f2e33fa146c5a707ca0c9c725885920aa19a433387c30f6e22ac4638c8f120231a484e8a27144a36444c2894f078e0f24146815d210600242f284b711c10c3e3bf8269161a2b1453b83e5064e1ac44518bfd143217f42f88707166a07d45f542658efe09a45868ac514ee0c3c509826b04c90c3e3bf8269161a2b1453b83e5064e1b8c72589ab0cd2199c135893303ea0c3c59a86bb0bfa2ff2134c3e5064e09a450c870707822fac0fa8b350c263ed2134c427161a2b1453b83e5064e1b8c725885920aa1f1413290910cd21ae44558bfd121217e42fe81db17ae2cd406a81f511e6368a132c3c117d50176059877f04ca01741be8b8f0f1e02cc3bf837d171e2c34562869d07ca0c9c606884317fa1aec35c82691426253467383c910da05443cb8d0517d509a66069071161a2b1453b83e5064e392c42c90550c921f143e187b7184e30e428286691156323c4808c69213a09a45138a250e0e253c1a790250791017613280b30efe2c345628a7707ca0c9c27f86b50d6e228c50c8a130e0e25346738ccd1f2a0f1c84e886d041e0172451c6b70d6a0f941938e4b20aa189432c865b0792323c4aa8c69145a427227fc0b30efe2c345628a7707ca0c9c60684ff1432284c383826b06962fac06390b089ff02cc3bf8b0d158a29dc1f283270dc6392c42c89ab0f8a19a4135893317820d2c0fa80c7166a07ac18781b50d7606e41e48bfd12a23ebc70e8ffe861f) (ReplayFast.packedGroup 6 0x18d431681b303063b52890c5d50e660d7288fc3e507d610b44af8dcea23b3e7437486eb0b0a061c648511b95be005c00a801913fd446603189e50f99354e6a98642a22f2b4c00b8019002a275a834c32520d144562c7865d21f9444e0cf802ea05f2fdc8178b9a8e5f11a4280400f801e1cba642c00f19090c3e007830e9a4b003c6924d1d801e34724d5c00f1355228e00788a29faf003c7eb4d4b801e352a046c00f011910f6007843c8117003c0454041801e0102047c00f011d010e0078042808b003c022468b801e1a2a344c00f0d11324e0078c929d67003c7594cf3801e33ca64ac00f192901c6007807098f7003c63d5111864a260a887c54f0951441e358886aa2031504291506b85a20c82813c77f0ee2271411589c69917008444589f9191621048354c8b801e220444580210812022c046808f1916113c8139107221a440440d800f008601143ad906b13f14406007886513f2008404787af0a864404291510d85920aaa883c409221a0d5a813d10d08120d5c007910d111627e4204808d12ce0b5c1ac9107138e08ac692831f03321192645c00f221a22044fb888b13f222344fd80210812259c4d983591916289c4c8902710ca440c52081931a4a442a813c00f018e022c4b38649034244044e0817707b60b243459027140d44060078967192a08b48804c8b801e022c4b38c8b10ca0684887841d1ac221b450787f3107e2722887c00f1a660f540bb82c91929322e8818c8b0fda27d2886c88b13f200841d1877f1389442e88389c6a213065c0bb48e18ab62382883c7710041440e01087d1220544161ac835d075608c2881ca052202222c4fc51018ee2271a645c00f011a3cc464550ff83fa090a87ec6a90dd124ee2468487127543ee2f285650bc543e61088329069943de1cd83788267041409947958f2a33327d7c80d1f5d43d60e2811ea1e71ac470250f1896e43be2d7869f0bc143b635c8d70a1d72864874cd91200d438e2d790e2a1cf1ff443650e58b0613d2871c6b10bc543863f487aaa1bf20b46df50dd8d6221ba86dc5af0d3e178a86cc65f1b55435e3ae8020a1ab169c2f250d38e2e1c6445250d18c7e433e2bf87a8a19b076c0d7c1ad035e21ba865c64910ad078e0f1870aa1930cc42d689a2a18f1ecc49f50c5820a3f72861c3ff06b9430632a885aa17f16a432a85c091af033c46b50bd8cbe392a85dcd411e9142e615383dca16f245410c50ad860a113281ec2a708920f72109c2132079428e35c84b50bc142463f6886ca11b06fc0924e0990de350446c4a798d3e382a53ac5a91b821ac47044a6d9332364468c89a1144e00c642d83df0021003e018800f14f229d44198a6c94eb1d7453a50898ffe3a9283ac42b06da06e44375071815e056a829c3eb20a541b6215810106d941ae3b289c89f83212470685e480270dbc11a8efa80231a8c437862f083a05441eb400f802600440078fc0a0d31c3475050678cce215a02dc38100b5415e235850a9f833f0401050498212178a1f7c8ab12b60fba81bc983140140c61ef893ea05b0fcc1ea4f23884e3c8a813c5a90b8114d629985351b5540960c7818b1bf9408e3fc86ad10d540663f4887080f71ae403d5017826a422409c500b8d3e38827ffc3e5127d3f46125843906f137166e288489f831dc40184fb998d23ed62148f2710d93ebe15387aa9f2b19ec2ea47279a321c9c42b4a698b7a0d32393cced13461c9c2df4031806229a2790c1cf03920f62762c7110e26227a524ca490695381e2d380d51c0e382a72ac14f029606fc0f74e498b4e3952701cd5b1c41368e27b8e4909f535e64c18a129ab3169c7058c9b1b7d354e2bb86449a5717c42e84d1d8faa1f4c0384cff820e2292677c3ad198f03b41ac4cb3897612f46354c85881e10440384a7d88f2136a538c2cd07b529961eb82cb07b9293617381fd052529061eb83db05fa3cc251fc82b069128b6296848e935708ac3ea87d306ae0d6c0cf807093532bec00b801513f5254e3898329130924ee1088c8492730fac496c7cb10b1244e38983291345239601e8c8f11c9243e63f898306da0dac38b80fd020231b2479c34b19de1702478c3a5136504760e2811c91cb1594470c1bb18d10bb61b682ed06dd12ce2d884b30bc922de064832b0695228e2e885d3034634aa397cacb198d1b9e02684f68963127c1a3430f802e0064020428d8d6a35c2135c4a50e69080635a886a816716a4317405d864e36cc83383e500a62b5451f8a8f16a601740598201061e09ac5aa86e70c2a17ec308886f213a21b46a08b19168e2d0c35d86b10fda0354041828d125228645098707129a0d3c2c583c6861f0f941938a031402351468c8ce71c96415443786670cd2323c45b426b9b760c3a100ca8f147e2b543718b450c12181c58c8b551b760804501826b10dd02ce5478ad507ca0c9c05984b116aa1b9c437909d10da35043f487ed16a21cbc50c8a130e0e25341e383c9036a232404189011252162c1a79029019e057435889388e5f0f9442c87b30f8641a2373ca3f15aa0f941938a27144a1c1c68c894f1c96216482a83c70792195433386690f661f0c45588cb1a3a2d32258c0b3151e2b541f283270dce1cbc50c8a130e0e253467383c7079242744368d41036a1fb463488fd1226248c258858b1d8a3b0c1c6834f2052)) (q (ReplayFast.packedGroup 6 0x37646f491b09c9b03b46e9c3a906b537366db8aff1b9a0e847354dcd9b6e2bfc8d8822b1b9a172c1ad835d06f640c26e6cdb715fe31648d848af87422c0c7318db715fe12748d88c591b6e2bfc24e88af0baa173c00e83a1160601940178dc38c1a45a2457cdb715fe12741d091b1115e1ce4739860d15a6397467dd0cb15b72b6c50c48af874245a458143a18742370c5758e4d115d2b6e6a28dba87432c5c8d88db715fe029c0518cfb15c6373458783a115be46cc5488a251a32453c56d822b1ba5453e1f288589b9b46c46db8aff014e028c04380850112447c1bd8285050608ac1278dcd13cd447e8d88db715fe24fc7ff83df15b62b9c6fcc22b1bdf0e8c1ab4cfb8b922c5c6e191b11b6e2bfc05380a50146021c04280891bde20fc5798833161e085430f914f15be04946ec8285028a083411580c713ce0e0467d4def907e2c5c2e48dc315d6021c042808915e61b7c88f8def15ee16bc2e48afb15e61aa45758857143228746c889bb1bf217826f7cca51bde397a88fc5c915f6021c04280890c92193c6528af69b8746c46db8aff0b922bec04c8087010a28d40448e9119b2128c8b684cd161e183439c8c59095e2bcc569820d13ce370c6dd8a03140234647998ce71b1620e458b86a910ae37ac6b0893f0bce2b1c33182f1036e447a8d8cad723622c3c8dac77f161546ce2e48afb0d5220d457951b195ae36dc57f8e9115d61e0458551af950a0264402880318d146b61038230a3570ffc43251a98c1a17428d3c2a90f55469600d80f6a3470ea430680ed19a54686192836e915f22bc573519f934626627dcc5c915f63cb41c68a85013228d449f885707be198c8cd8c8f15be0c948368fb8a337029c052839b08621192496c3e7125936de8cd8db6a33b0074017519b90662c0c3ae8b0aa32337945774e678d52169c32f8e669cd3029c0518285040a0a0a715c2850506081411944d788fa135a30ec25f04f517267348b0b0c3a2bbc8c88aeb0c0a17248208e2aa3331a748cbc99310d546562d786b11b71464e32d8659191d294624e8a50a3232b9c4478e5ea31f006c0ba45c98c3a2bbc33885c8a31b21bc8c5c1b70bc536f68298c909b5b029c0518087010a0224424876b0eee1e0c1bd8b0315fe2b5c6d6828515be08ac1c089e68c3b18746de861315d6185472f4dbd95ce36f458b888f161e085474051898efe2b5a68ac98d1322339c50c8d1510d5461e334885aa307199c24485be9c4b02940518065029e053405f80f69c2318b442b84fd0f661ea26fbc837089918767348ad30c3a0e1c573918115bd18764238df71626384433486491c4a169c56985d90b7202a405288491402282c6738d8b1a9e460c56f8e0b0d3a1c2c30e84dd020a43ec3718a8501322b9c4438b0b162e45448c288d3119222fc48481db026e1dfc02551858ff6230a8c1cae7230337d4585515182061aec2f14df5814e028c3b2877f1be940762b4901c9a73362c6738d389cc308941ae4e119c222c2a716c80510d938467308e2d23022bac71285a715a602a40518e35161e37bc308915109f613e424084af1c2138d64248dc31c6946063be8e689c5b38942d38df71626280c6768d190b7e215c24087b30f8638b2712ce251cd145fe5138a251322346412a85bea2fb12046cc517b9aca42fa8bcc7c322bd38965858af30efa2bac2fc8e24a2ef03cc1ae517595a60dec1c6838f15b6339456b51738a4218fa8b8c04b0271046e08d81449aef0e343c780d51aed45be2d48f7ea2db02a405184a309e945ae0b983daa2d31dac57551678f92215a8b2c65910ad3cce49a8d1907da3ccc1a85077a0ee16528b1c76516153a2e32f87b71d1545863b38b02a2bf195442b515d8cbe391a8adc1730c8945664d18941194138ce19283271c662b7a8abc5af1e8243728aacef504ad454e3248db4a29f029c051824f073e0a0a736c4290ff621c272cc4810e6939460a7814d017e049212ac4811b32215a10ace51229e3964736915115fe2c0c2ec80a9014601a427c84fb095e11e425682551092280c50089351b1617842f3882d01f608545698ac710822b7a10ac0a50146021c0428089028e053406380ed13ce0d3410a8dd915ad454605480a50d3a1aa43858afa84ab029c05280a3010e0214044837b1b862b4c0a6814f017e0494076896704aa279c141838b15ad39668a78b03015202940518cd909f213ec57784af0902169c8a88999133a33b450585c31092031c1bd8dc31cb145462d3914f160602a405280a30bc2179434e86a901f62bec38586490b7e33b4501884906f605346e18ad2a29f176439f80a9014602243b5914915d545362ca86eea29703b42e8514989f229f427d51478fa6126c3d4857d08fd45162189143032631d28a1c39306b145062068c7aa27f0ffc1ea513d8f6a1e6289dc5c10672212289cc2a90f5d44c61ad8357033e44c289bc357226b0fec1fe8070a2670d6c1ab87370e72067c2a7913185b201c24d5cb0313561cda847c6a910d617842b384c085c70b8c847512f90ae216c3e283e91b9d44b61eb83dd03460b2c038512b87560eb4027512987ee05ac0d25127934e28aa892c305089e024c40d4fad8aa2068c03845b58b6a3eb2891c19102ed3b564d0862d016621bc2b181b3015e05fc17888c911a631a448088a52012056c19989a28c6b) (ReplayFast.packedGroup 6 0x25440c46918d2201b434a4adf9eba3ca2029c86700a524ee014893a95af00f4659405d866e0172001c8670005143e287914695a70dfc7034ab5813a393a51aca6b1f5528b6387913c939311c478f499588ee3d42470c57f156922ce05088e08b930e6c7e844d788d628b210ac2b919bd050617d88b2823b15d426b40a9840e4432053c0c30239029627b856f09f5028e0328017002a00644e4409980ca005c00a80191409022606190f4810f01946ab4085802e3f5a034cbed1892401c5ff406791f22652032c06501522c3a032cae71c662bac6db8aff0b922bec033806900ca2bbc66c8e810c1a33dc5798ad31b5a2c2c58387e51c6a28046738ded1b9501965738089010e021410a89e7161601941c08b0280cb172457d8ae71b6e2bfc8da8ad700ca2c4c0448087010a08544f380a70146026451a8ae30c92192c32e866115ee46044248a03140233b449a8ce7014a083414287370e720ebc6d6848112862b4c6bb82bf119622044ae863f162e0fc434e8a94814b02240438085042a279c56f83251b6e2bfc7198aeb161616e4052834d0692388c06383df15a634f41d78e2511022c1c77b8b170fda05044364ae396162b8c581cdf515bd2b8e6db8aff0112021c042821513ce029c0518849140628046768c7f15c608341428739075e120473e8ad295c724d40448087010a08544f383251c662bac05380a519f60d341a48ad3018e0f7c1d78ef71c861192032c5c915f638cc5758089010e021410a89e7014e029405180650cbe1ecc5818a03140233b468c893518fe340c5718adf064a37c456983af050a0a0c1068235069a031c7838ef69be302240438085042a279c6db8aff01aa388c6e4c5c7041a120439e4ae38112021c042821513ce392c5718e412335340e2e48afb0cbe02240438085042a279c5818a031a32392c5718e411b912c0e0448087010a08544f380a7014621241bd838105062b7c1278b0299f724d46768089010e021410a89e721be388a67bce3315d636dc6b48afe92cf128c2ea421595ce08540548b0f1b6e39cc57f4215842a0dec6db8aff00ce01a41ab8737081236b43f240a98b922bec41a8af315ce222c5898e69131a362c4b38db715fe38cc5758e9115de20d457985a70152028c2f084af19f5085610a88331b6e2bfc7198aeb042a2b9c41a8af311162c4c734898d1b163a445778cf700ca1ecc39a85a70152028c0448a7d19f713e430b8df115a533de10a883515e6172457d89678d523a5210acb0f15ce38cc5758db715fe172473b8af319ee2c5c10a8e890946125c5778cfb0c36169c4b383a5109208946818e6a99ef2c3c73b8af315ce22045898cf71cd133ee5878aef15e62b9c2e48afb014a028c10a88490c3628041d280df1b1633ec0a24b03a2c62c0a7dcccf70b7d3a062ec8e809d67108c7374e99818e0d62744cdb715fe1ce4739c22b23122c2a734c0650f6638cc5758db715fe1cd473484a315dd39ae6db8aff0e7242841ad4e699b6e2bfc2e48afb00ca197c3d98e639cb236aa72fc01b044a3aca72ec65f0b4e45fa719ce5f161620cc8b04dff8d5239c26f4cced1b55376e064834c9b5b36dc57f87b30fa236b26e6c6a90bce335c6b0402f803600ba6d6c0651625217600e81748237180427d406580ca2bbc2e48afb0cbe217408d8af31b5a2c3c5858e891b6e2bfc4c88dab09021dfc62c8ad69b5b2c2c08d8af300ca2bbc2e48afb0b4e197c6db8aff106620c45818b170fe62a168bf8dea93db28648238a1c823727b4573885d00ca2bbc2e48afb0cbe36dc57f80a901462a1450c89911a8a212408d80c70b8e12046d68aeb09f61ce4300835522e9046e1bd8db715fe0294051835b04562b5c1c7838515a6046c56f4a858b922bec032919090bb2a14573806515de172457d865f10ae28744dd8a19132221741bd8089010e02144f3806515de172457d865f106e2b7c1bf8ad31c4a185c301888515d62bcc58b8dab0d523ea47334cfb81f6401a42ec37b0112021c04289e700ca2bbc2e48afb0cbe02a405280a3161e0e345698ae71c4a217450c89911b2235146d68aeb0c022bcc2d38dfd1b56031c24081451d3213d242ecae70b922bec0328aef0cbe392c42e8ae307be3722633c65f18cd2a160328aef0b922bec32f8e8919f62c3c0448087010a279c0328aef0b922bec32f8db7150a28d46e68af30b4e20dc419883115be2c0c58b83250d52399c4c28f5b1bb31d2c6f54dcd93da33ee0328aef0b922bec457c65f1b890e861f28a48820303541bf834a80cb019458791b1010e0e8405380a31bfe0a0c734883704bd01962e48afb010e021403280891b9a279c4578ad31b7633ec5018a011a32339c7788af7020200bc7f78859229e0f7c5718ae7194a0f5c34e841d086e21bc58b41019bb2172457d88af15a6022404380851b9a279c1d08b031b76280c1c68d191e5a280463f8ce72362029c0528099146a215c42c914f0cc60f7c1f58ae315ce323c232919b083a38cc21b8adf06da2c5c08091af10d937668d88ddb0b9222bc6db8aff07422c0c0448087010a37344f38ad319f62bec6dd8a031a32175425188470ba2187c5008c7f19ce0e348d883b710762c5c88f885915c60fac7dc8dc38d5a35c2457d1b11bb236dc57f88af236237a410f89670742038458180a50146370c0a74de9a362))))) (q (q (q (ReplayFast.packedGroup 6 0xd5a928cb9b0b4e2e62927c7151779488e9118be2a49b0e94663505da0ba30e2925cc230ffa3082924c3ab238148e65ec92391881491e1d58356a48b30a4619876316ad490e6248bff0d523072912d22517e9490660a86a917ed48fe615923d8eba30d291dcc4317f61aa460c52398ece30ca91bcc1f17b62fbc61a865f1c9148d661784b717a948ce5ed8c430ece30d270ace1518461c546105231a4623002745ce8b187d48c660f90d917dd3a2e61c8beb1d16306a917cbfd0d52306a916cb53184a1de461f522b863a0b6a914c86507f22262913c771185148963548c12a447197c609522186ae0d741d480f2a35f2ff48d78bf4a43f2dc43be8b60a4372dcc896cb710ee22daa7e2c16b033e0f6a487c90f130610a47e24c6d98da0daa6bdc2c3192110f6150921b00e205ac69482a705521ea432386450f661a7435f86d1192a10f489691ef00320054581841d140e35ec4fd521b854e0aa441f851924361ea43e985510c8a05c40b980190146435e86b89c6a437146415086cd2436472490ec5510f51486e28c82a1055234a4366857d02e64724047854d08fd48668658e7ca42f0c042265215838a030c092442198661954603441f883e1084634521384560e8c1af51ef802e47ba908cd5312861912907c49309ea14fc23f520d80e2473c8e9520b843a381a904c54d239d481e3028f1ea40b087c6605203844e0d7a900c18515693d9e076913c82ab05547b351ff882a13d2024c049169547f61f2914f21160f228fdc8fb02b5111e0a88446a3f3192c6df51f787ca3c4a8fac6f90dea173a8f9c31b04f5134e2698044a3e310c41eb51ef802a00644fb51ed901a202c18751eb922a231a8f4c5211e9d283e00c8015002e283a6f1c6491bc5479e3bf8b4ea3cb1544038432185060a041678320a3c701c425285cea3c301b40cc80f10e15477e68c8ef0a3bb0b3c18f51db8c123eac2e851d9845a44c439d51d7899217ba748cb5916ee31646154d5d8d8a3a42376cd5d0dd9475617a831ea113200484451d381d20d628e8c6550c65473e203840500e147362d4864b1b69472e0758070a393190c31f816b0a3201c2658ce1d130a1c5c65851c79446050279ac4011e694716590838716f5470e3f98bfaa38308741ab51bf91162ffa8c9c2250e750f0e5138a251e9626141e1879a94b3280c5008d1919ce42748c98a590ff2080252cc42720aa2964752912ea3272804673909d1406346482a886f1a821adc7528c69232644ba8dec2a5002d46ee3b28bf6a3730f6c0e38176a36f193c00851b587ee0fd403851b390ca100e201840100e146c62818c90a35f1dc45fd519b91022eca8c8c21f1a9946264a78ebea30303848d45175a2ea2d343b68c20a2eb1d7c3bc8b4ea283306c3258c0c80cb01948a04fad80ca3eb2895c065225544b6032912ca2630194898513780ca44da899c065226532160328c849a4b01946924d1d80ca3472451c0651145352e0328d4a802f019400b401580ca005200cc06500311a2e032868a8d1301943444c9380ca324a679c06519e532560328c94809f0194027405180ca0142038c06500e131ee0328c7aa2db0b0c1f7510987b60f540e39108a2d3169c81b8848a2c716ac2d68c6ca2c3019404280150032005c022875a9c370e7c70d514780ca19f433c8070a27b17dc2e9419b8336331a89ac397001f03b40074153918e054c469511f85aa08ca6afc0650032357a754c0650da61b54754510d80ca1a2c3f250f580ca08ac69687390a9e44c286fc99321b9432e0329134801f0194663835b001e105e16a81a3082d428607483a506b141f60328c7b0f5541de032801920f941c63b28bbaa08f2e245c78fd78eca2e3279dc1cf1e7512b600e801b095a01bc1194fd18ba2175430284a89f570194341868700e13d4633c86449e9f1ebc3d482ff05553ca60328017002a00644e14f1585fa0aaa788c88516e22ddc4198b6d0fe620d45b28f1516c2223c4458f1116d22dd43ae8b6b1e3e39745b14f1f80ca128c82087350e7228e42a882d700e13c563b38b709e23223c6f58b689e0f1aa47294e978aea11f42914e95803e14741564e9180ca1464038867702ca190a744c21f15793a063db8b6e9cfb05ac1ed4e77883a3582739c2a10f5539ae1c38b5a9c2718cc31681b520e11f2e0e580c4891b197c3548e130b4e289c5128a2b1322364468c89bb1b5637f42f0885710b643f4246818b097a1f2c83b4e69876a334a727ca2518e5390e211832d06e53906088808a9c6b38dc42b4e338eba2dc2712d04f0dd5381e12482809beb108c6f8c9a3144a21ca4f4cce712d221bc435862d05e2158c4f44dcb96ba0cb45ad4db78d3e1ba26d6c5a71aef35e442b4d57974e2e843ae8ba29a07191c31f819702e933ee035869a99ef2e9c3e18ba099bf1d843ae8bd499b32dc45b68cb38ece2d82187c065002a0c3a58bc75d16a52c4e7888be10caa300a587c11501ee053a585c1f10c8e18fc0cb8b078a921a6a0f8c56d0a7e167a0f7c1ef03e20664026814a9607019400b8019002a27f257fc4db15f713dc27c854709592bde24084f695e701341424aef86060216032808495d73c4442b4ae790523d3a571c5a71e29014e13080528f1f0e343c7405d90ce0172001c33700052b4e1928ad290330dfc74b481780ca064c0384695902e) (q (ReplayFast.packedGroup 6 0x1db459f53f7a29e2d7a749c6491d254f665b0838116f928165b1838116fd275e502920d13ad4d560458a05011a0e4c9aa50e181de4f624a8c951144e0f1c436828721c14fd61f28327078d4fce1c5838f16354d5e3389356a7e314a403853ef87ca36ba9f6d1b523e14fae96f886ca7d30fd49f3c2cd07a94f968a38642a5ab339c69a924121ce4b529f1d1ab045a32529f0d0cb07ad4f7e290847f0f5215f49b953dda2720aa4105851f0f560c0c40e53db9ae621b29ecd1470ba94f5e321863f02d6145403853d582e6329453283d70c8e451c96281a30a861a6a638cc71011d4f4e68c8f12a7a30fd477a9386a79f0e949064d5f802a357a9e6d2651e054b1633992c4a0670fac81953cb87d6216a9e4c5cf0baa03b430f53c785aa451a67dc06f19f54f161eb83db05fa0ab29e1c2d5083528c61d38a30a783489461553bf803205c432353bd953a2f129ddcbe10b222f1a9dcca2727354ede8659362a76b2d1411e8b7ea73b4aac164939ca767011402085eea76346d41ec53af931e36aa9d6c60f22954eae2bf881aa7531b043628018a74f2e1432f8b7ea6f34de460b53a597724e8e3b88bbea7432fac2d38bfca73f04148d0539da1960f529cdcbbd1c0a2efa9ccd0c516414e5e4dc86eaa72b169c6dc539396f60e145a053918616434417f8018a71f2dc45fd8be927022e346ac8b32a71b169c7bc538ba5be21aa9c4c63f0c8615040b58070a70f0a741055385a5be38da9c1cc430ed22d62783cbd3186e3c1c60b49d98f6e27647894f4d9e9a234a9c0d36517d14dfe14e8070a6fb0aa41ee537b87e649329bcc65f17cd4dde0b886c50c8149ae9358016a2ef0fcc4789176a6eb44e404793738f520bfc40e5371a00e2fda36dc0950db54dbe3ae8ba0a5b7289468c92daa6db3f7c908894326d7024c0ba46c985fe43443645369a6162f929b3d31317fd4d96620865f18314c2e9858c32a6c70d741ab83ad01e54c96992885aa5b74b6c42b53618d7e18fa9afcebd17294d767f4886aa6b701745af5359820a3dea9abc60922954d56042830f06f14d0e54a934317494d4e7ff8b76a6a32e9c02e8b70a69f2e9402e8b6e8187030c0204e819d022dc29a6d24126054d2e5d58b9f0cbe2e629a3c1cd268d4d269178c46a68f0714320426d84da2fba9a2d30510d54d0e7028ba6a68303ac2e850d18a3e434299fc29b06320b6a99ec041008643da867c51f219d4cee5cf86a917353fa67f48bbea6730e541ab53378e9621aa99aca8d0c7d4cce28f86c10c7d4cc61e381b302b94cbe5fb8e0b165d4cb65fc8e0b16614cae5f08bf316d2247c595532987960f241748294a64f2e6c9898e4aa64b4adc5ca53238f6e2ef2990cb7d1b722e2298fc4b70e2a4c761968ea0a6372f945ee8db9178d4c66071929ea62f01ac0b4808d05554c567ae8af8a6272fcc32f8bdca6230cb45c7530f865a268a949d29316f102fe05f8040a61b0cb45bd530b8cbe305217fc7a905fe1eba984c381071a2c72983cba118e62e1a982d3030fe62e345488ba6a6072e8c5488b88a603086c13d50d7802a028c00b90d6a5ff091410552fd971a2dc41c0834aa5f72ffc5f68b75123e2cda97ccce71b2d4bde048881ca5eb2e9c7258b7082df05bc04552f38f86453a978c22706ad4bbe5c3875d17194bb65dd8bb90eba2efa975cbad18922ddc974c3e507954b9e8de87aa9d5b05940b78ead00e13f7e31f92e10c893ab67ef808a9b973ab46e552e588462dfa971d211021e4b860e48174a11b2eac2118b90946f053c51b908d02954b7e96f87f30fda30b296fcc2f0ffa30da96ec3a706b10bde17e82f705b54b6e5de87b7177d4b665c3838116d54b5e15087aea5ab2fe43548c16a56311340e792b0814f029c2f752d397fe2dd45c88819166d4b4693282a10f561ebc28f881ca59f023c40e52cd8f5e4b2e1e88646a5932e2c3db8b8ca5374a6c60046378c6e1ea42bf881ca58f2ea47258b72a58b19dc03852c39c964b065b88e4716dd4afe0d081a306b94ace04992b2a57b2e6c0828b1ea577473c90952b997322fbc02e8b62927b0a7c49e8016a56f0f945af52b5a39e0d62959c095089d4ac604981c71286191a957c88f17854ab61969168a557432c1ae523fa47e310a4cbc99700294aa65c38387165947de5d48c39188a30fc8fb8b72a54f1dac61a52a590b6197c5f38f1317d147f619391fca01b40345bb52a38a8211ec25352a19752311c02e8b72a05f2e048178b46a53f473c1ae529d9756312402e8b74a5372e6c02e8b64a5332f5c6188767187d4a5e07180c49e6f3cdc51d5295987a1edc6215293a4a22e6c7058b1ea5232ebc5dd928f8ece2efa946c7151e82439a945cdb31759337666e8a4aa5132e4c1c08b76a50f11e426a52858ee22e9a941c3a906b14a061fc8864a4ff0054010527d98a22f0293dcc2b17b61dcc6215279988649de3b88c4682eb03040ba527592aa20ba745cbeb188a2ff42d38e8aa4e7030c0538175029d49c63de8858a4df36cc5ca45eb8bd61352934c7bd24d230a2936c30124d70a8c105526998761ed4620526790de21b491d87f32481499618282fd0f55498e6d98d5682eb064c0ba52619b662eaa92fcc2924bb1dc46204d81864e360292dc14b029a066407b525997d2169c5fd5237a46e300292bccf310c949568e792538726) (ReplayFast.packedGroup 6 0x21b4512894f1a32289c1f28daf0cd2199ca7d53058b4e197c354917f260a37aaa55cbe116c62dfc5f483e51b2e1fcca6e8a250c92253c75f81510c8548c66d98c1f17de2ddc621865f1c9628644c892311b8237f42408b39018e1cd468e81e51cd252a63b38bda9cd3185c73452c39b964b0ca878ba2a5874b0ca558bf6a5874b0c5358abb17ca4da4a888c14a5874b0c5f08bef16c62fa45f394a91bd60f946908f12a587169ca8a92df2a2e289468c907926f24b0aa8bcdeb18e62e12a8acc1f252a30f438a8dacaa27221454e551196da30d45c486a91eb6365aa87cb9f173649445d6950d974a542e3548f78a9574d9c5c08b65180252ac9f74a9d978639ec54e8bbb177e4adca84c76916814ade1d590f4953b20dca848b950c424adc5dd8bbf1762293c5728bb316f62d7c5e28fe90b4e2a7475e8daf144e289433486671a32253ca7dd053229e373c47d892129f5542644194fe9f0f26447b28f871b553d9625b85a70e0e36444c2834f272a179438b8719019e06e47b25507977e54163b38baeaa074a8ca80c2ff01521ebaa7fc831112d3a3e7479324a49f493c4c24e7b9cf653f644792eca9f738741968ebf130a0f1c84182150482390aa7cc41509e211f42ba84daa9ef12bc2c184f0a9d70dfc59054e9a9d630ca73dc8311cf55146609934da8a2305273dd4e9186639ec5098ce7269953d661a8a6b17ee49042d38dad0bc23fac571534d906a30d441b934ca9e731245ff924328d953c63ae8c2aa9df1d74a6554e9906a53a4a76cc2929d71d7462054e9a6de52bea5794b2a897512c5f154e79eaa28923b0c7611771539616a8070a9c703040c980f2995b20b465683588ec31d845d754e1880e06841ac54df8ede2d32a6ecbed17322fbc6d78b7ea99b533461754db9b662e8aa6cd0b50b7d535e4458bbaa9ab2f9c5fc9007182d534e4458bbea9a322145dd518982a24622a67d35118855336a5b8c24a9971d9c5e754c98602097a30ecc410fe6312214dcc250fe630aa04bc5270536025c30e52f781264bdaa40d481166d531e2a887e6a98b4c1c61554c3a5be1fac61e54c18ce2181c2e754bf910a2efa93fc01724fd52f64478b94a977223c5e254b9911e2ef2a5bc76117a952d628c86730c7d51ee00a947aa96730aca58c75d18854dbe9b78ba69e133c246f654af906e52b45338c2517c6304c911922517ea2e1c3f985a7152238d46d78a2714561f1c1f48d911376382ca3954ad90ce5124a25875d14e62c2460c923b295a2e3251bc0ed075a183c51b4043840a010aa56c48d152142ce8598b46a5cb4b945cc54ab98021ff45fc54a997ce1ff45f754a78ce651f2a52c37d16e5528e1c1836ea94308a416d549f91022f026d6c65f1b593f6e7ed8bfca93b325442f822d0e7534c62ea90e11a4a34c4432549b8ee22ee2942d285174152661a48b5ea92f34f432182d5032a01c29e9d3d30b9d52565b5870d16d9524668e87a30cee5242a49c7c5190d233e40788cea9230594320548f8e2e12428f4d17319f647a29ffd32716c947a6290917327fe47a27e6c2291f992a0638a8a80a91b147c511548b8a3e2912a44c1c103960532a43c1091bad4ad61d192b4a90b10149784e7b985e30849b48e7aa61f49649878b8ca43b146490e5483863a1192a40cbed17fe37045ba547f88964f540455477886e51da9dacb99276a39bc5bf502fa05e2d1c1c28b809e53279c1f28f28a8fb144431f547b802e00644e35479a8f22f3a9bcd379187551e66108be3272a2fd2224c4491a9602329c8c521272151de224844b0131438603590e0822b0454020547581d646a2a39cadf1fb951c61509463191227daa37cfdf0ba951b62d38f74918323044b8546b9fde4842a34d2571131519e0f8859f0ae61ea2a32cb5d071a2c7aa31c2a122d5518617d820904bd3dd67aa8f74a8bf18342e7545d81d642c2a2dcc7b10c90c5e3ec8097062e41f43d78579103932de0b58cb724315166432928301d231eaa2bc41d227d51561138070a8a7382c5c954518eba30628f9cf67288e482492649ad848a47ca336c063135a19b2a27c52704f5375e1c08dd6a89b0aa4105544b8eba2fa2a24c75d17f50de61cd843106f1511e306914aa85305ac322857728520f5aa22c2fd07ad510e0638dfca883169c5bf49a9803226a2a1fc01b01e550f6050809d0de150ee25b8ac6a87346d4a0d43fb87f64bc2a1bc857229e4d2a8f4c01f23d150d610d829f05b5374e06f8dd2a867146489c5431940e197c4fd47cba7aa1f2c00a542fa43214643d75219a43201c2a16d1391dba50ae28c91b49bf7018c647898b18d216546fd425984b20de2a14c433086a357aa13d14723915096865941aa0ef005483b5423990a2192a10cea5283f1bbca0ec9870b2940863349020a8370f5c1ea816b283145168e78431228a0f54a0cc2a100e1505e64a91c8a82b14ec42b518787da461a8b3c66322cd46b616491aca82719a4812885a8bb7158482b44738aca176c23984bea7a717543068fee878728941e193d2a823131402251d980de4762a07c51924ad503607385d4a817502c1168c951a79502e16a87d1044a321428c8f4ea81308b464a8864a80f2e9c6398b8ca80b1b143215403885e28a2a00c6690cce373a9ffc647032e34729fec11300814fee964838516a61edc5a853f99746))) (q (q (ReplayFast.packedGroup 6 0xf0a897d055225d499e43392669a63527469851d18cf64b8a850c407214142562d491d091af0cac46b4c6d86da04240838c6c9ebb3d7484a4ed5804e3b526fdcf5d1bf544767ae911ca8530fdca144cb7996e01c23e5c1730f952b9e01e8ae6a6730e4c99c49ab845626aa6c9c4bd1b254f4e33d93d2a4e7071493952e3a5c6541a86bc01921ad10f641d843ca3c306848f04053866e014aa48c6c529214d560479354a73b01bc9ce531980da4c629b6c5cd26d9481600f92049b6f192c6db43a1864e0e8246bc5ad11ad5176304945ca8eb19f4a3a444990221122a61c73f29854c5e0b59316a5d30c9c97451f98b5247e2886c5512219541e33d85ce8bb714b42ed5503872636722f5c57b0bd53a5604a8e94a0af14b482b5123837a448a880c47b22013eb616c8fac9af30c9c32f8d791c9553e61d78af2a9df169c6df86e90de21aac0ec54978fa21cdaa36c09717814cbe435874b22d13e0e3548ede932f02bc9944097932e222441a899711162eec4cb80971116541a6d2cda519be2f8c9128f83179d4b3e3e892318e6a540c39b4097a462549c4cb8097062e4cbc1d694f9192a218c42f835906ae037c164822119121eac04692cea65f265ca99952711162efc41b8b95277a3af49338be517ee49045c48a270b4e36449974ebd97622ecc3f98ebd144e3644590953716f5025ea999527132e48c4445946d012e49be4458b951fd21f4439a8481111620dc5d88ebd144e2ecc4c88d912a6a247c5904097812e49baa36d533132e222c5dd8bbf17722e543f9870d17622d7c20acbb717661aa4a3643178fa2502c39b4097812e1f4439a8737094208a464a9496812f0ed430b8837009a222ca7c867f0d023254431885f062e50d4a33809709f610543d75231906a20dc4cb888b1776265ca93888b246254345e292df075a54a4a9e94ef2a8243d4a918ebd144a3d2ca9f5541a9de5434a94954104561dbaaa0c63f25461ce2a9fc63f09fa2ef454087b31d82508aa77c9972a4e222c4449231178a4b7ca9e952929de53e630b863f03e253e2a9ecba7186e501c38a930fa61e2892a86c9971112222ca938dcb178a54344cb888b1776265c4458bb3132e222ca938bc525be3af45138dcb1762169c9275231906a20dc918553b895e4392a99d5272002265a918c9971112549c9189533175948c64cb888b1766549c4cb888911164ef45e29267144e36445d885a72a720cb4a9b9231165d54e64458b7aaa6f04148038bb6aa6b2da458d8b5b020a401a7b9d25917f62ccc91d8f72aa672e7c5cd9251174e2c7c5bc8ba50d523bac6f65531a65e2e22a86cba3173e2e6c928950caa5715143f15529aa56265c42f8c952a5254be11687368aeb15d427c552d8eba2cb2a58d4b1186954aea94899710be3254444888b2a4e1cdc114926eaa53265c44592ecaa4f21f44cb4eef9dde2f724cbc835132d5496a6d94cf1b66548e3b48b3eaa43387c7bd533984564ce4a8fc45d05091dbea8f876f0ece2d4aa8fcbd50ed22d0aa8ed51b04560a14140831b04bd39ee5d7876f16812a763b38bd893af1d9c5cb4997953a223c73d8997153a0e9c4eb8c33188243d4a8bc76916ad33566d585c311c6198406c49d79cf62a744cb888513ae2fdc9b38bfb180233548f4c7f3173631cc5128d1910ae1ecc69691d98ed22d1a4ebc83713ad27ee3b48b4a93af476473d8a9d132e528c4eb9305173d275e8ec8e7b153a265ca5189d7260a30524ebce7b153a265c1d394a323b2543ca8981270b4e546c3f99517144e289451589911b2234644dd90552a32298c5598af9170a0cb483c8985182e1c5c38c951d23d2275c4fd86690cce02ac643551d8ece2f328ecc83723b1528e1d394a29bcf16cc6f3551b844a44caa8cd0550cbe1aa4691904d28e5544e2d3951317462e7c5d38b79163e1aa43f98eeb10d5544e2d39513182a2e24920932f19ae365aa89d50f0fe6545c5138a2b1376544c1968b1d170a4e9c3548e24aa27289c6c88e1d0b4e26148bf9305274e2cac21181050bca54463a78372aa1f4c1460c54a397ca2fa487a920d8ed22d128ecce7b153a265c1d38885186a2eb460f826d17de310c5c9865f065a5454a518b392a1647a44eb8a191322436424091d90e6a1f4c90649d790b6215c1ef87b306b20d5c39a80df045a089425089d6aa1752a461a54a3865a2c545668a7f020a542c4a090f516b208f4a51550b8cbe33b468c89a31bfa417c38b87190196227aa7dc54d0e69265e41b8996a9570c9c2d38e4b22fe28649338deb21da26444c28a6315662be484b901f0e2e1c644504f8787ca0c9c5398ac127022f547258f8714314b0e22a8282a4c34da45978d659c9635946e052319656542c5984b25986a48c4a8a4997953a223c4cb481397ca2fbc5b18b7f17d24b9459287f3102620624cbcdcb153a39ec39092c3175630cc53d8ac916222fb460e8bff16ea2e442d38c41110a3124921861d24c253cc6cb8f79211a394c1d88719144e3d6c61d8bd91c3a3644324881900d2178459b80fb0212041c56b8617009a326416e925b03be265a961ce7b2a264b0c5cc8b9f17364c145d652c3aa264b0c5fb936717f62e045b28c010fe64fba961ce7b2a264b0c5f28c15260a30d2961ce7b0e42544c9618a9d0c4248c4a5585a7260a298c57c8b8518322da4a6ec7f30846) (ReplayFast.packedGroup 6 0x2e247b4930289bf137c4458885164a2e6c5428b98964b20dc4458885012e1a745928bff17da30746248c410c3a2e4484685a710d636545138bd91b22382c59b8cb52a2d2c96442888b164a30045fd9367170251248f48bf4964b221404b869d164a3694a514e2fa46e310a6d2c5a71b4a543c3f9886b144e4c144c28e25865a2e126d2c5a7183e2e4c32f832d1aee45f4a6c4b25a8a252cca56944b170e169c1968f411b2d2a664c885c089bf025c34e8b5d16ca2da45b8888516ee1fcc4358a27144a28ac68c89bb111636444c88b6316ea546432f8e24808f2eec26f87150e1a20ac41480970d3a02244188b5f112e2ee418b8c3d008e493c51344df97762e5441b84de93e743a451344df89be22e6a848bbe9027037c07489c51a4a3b5a26fc09710621a7426f9505196a3af45e244df98864c3c9ae44159c5e3882209ca99144e4c344c240898c42022434e841317d62ff453b8b0d18622ea42d384df0d8a1b043618d5f188e10544468c45187e1fcca6e805d10d62e3c2e48585944e03ec77f44df88262ea46188bfd17d6022431084df0e1a1c546138c39082a204c36d85850fa2433c9b98637281d204e60d85a7175229dc34e83371102311432f92c71f1e3ab450c44df8826306c5d48beb17fa169c6189523082b2f04209c089082a137ca5e888f11122eec34e86c3176220a4360870d0e2a104c5e2935d1772289c6c8881317fe4e545ec4813a6ba289468c833727ee1ecc39a92a326e630dc5fc8e5317a5104e34e86c3066e104c41586c10c222f149ae805d144e28943838d190dfa1bd437d881317860cdc1f293f70f661cd439b84a114fa125c1068229043e13e41a78071005a031c0b481a490271c345dc44df882a52f404484150d861a744478bb11766169c4f944158112105440994d710262fdc5f28c15174620a434e8337261630cc5dd888529b649847c78e4b196a28645e889911b22436426f85e0902720ac34e870d1d1e3694445881315362e6c5258b99173e2eb49a58f5b10d61fcc5d348139d1e1a744098c0117f62ffc3f98e37264d204e4148e8f1b4a1c3419b8db310261c6438b882b0d3a3d5c0938cb511724bec5928f87237e306297dc829189231047298bd89f0f0cdc592865f260a52ac1b087f31f0d3d5e9928f57183e307441b95129eaf0cdc99293ff14f62b246248c410c3a2cdc729886b144e3d6c4c88d910cba4bec803849101fe3d5a9ffc337164a197c6b294ab0fe62cca409c69d17ba2fbc5f487f310d6289c6c88813263522e6614922328f20f9445c53259852488c6b28b2c9b4b2e546d28bb2a4df1f44a4b8f0781521eaa6d2ce8f066e36cc41487150e1a225c9378cb51b4a4b3c7838c3c9b4b30ac6d28c24a4df0cdc5e28bb924de2ef28dfce5317993a3e442887d17621a745ca8bb317861c345db8829066e197c9928e8f1f1e28640158ead9322364457385e0882b022434e8415157630545f28a6b17ee2e8c2d383271776534461a8f55130a26fc4db8a25143222d4a94888b26163d74619441581121a7419b8415110a3ab46008bfb0fe621ac5128d1927fe46fa756c88528a63ab44458a85974e2e7c5d687f30b4e2eac9a58a8526dd3ab6a2988850d3a222c2d3946d1d5a3064a868c1ea8db1874a795453910a0cdc5f48767178e4ae4409ccb5066e20dc4094ead8b4e35e2750cdc116713a266908a909297514c59c471f802a00644a54415972a2ec438f841493e727cc5e24cb58c2e01346d386df039a070c64c49f3a9ce4d7220acbc5177e1fcc20a4955802a006400b89f28e3f1c7c43e8bc29297005c503482f8a96167a38fcb9517622ecc2d38d79176d0ae62d884bb1d41022604b8c3129de51b415c8c3f175218843868c270e2a223462283e518721c6438b832717fa2fac2d38ac5161a29dc19b8887188e4a843f9805329ba2e3c04481270e3e1ecc8a78a1914261c1c67390ed213a21b4213909711a622844a580cf07220d2a38fc3e50e3e18842d38b0d14ee53745c7882f0ece2f5a417d17303d60e6c309804d0e16334c6cf859b022e02fc1878e8925cd1c7e2d386490cee4b1442d8d1d0452286439e89911969022619b92a117522ff459a8d65296a19248b993330c8602242e4881d1abe3ab40b28d1c857351b4a77888d012e51b4a778ba9064e2ff45f585a7186231141f28983105e2614509893312aa1c7c4438c4710b21ecc15c4951863a08a4a7c471f866e47da15cca2717520f941938ac5161a29dc19b862110b24b1c8c390ed12a2199c7b79097084e0b0415c88fd0e3d54ce16a873caa4f128403847418e82209a2adc5690ab6209aa77c09717d62ea46188bfd066e1884a93870d0e2a309c61c946d0b0a214c44087d1292e4b8c6d98735094208a464a92568b0b30fc38a8c390e1a309c38c871718362b145868a77188a0f9432f885b0b0a286450e8d1d132226ec0bd90d9203e3d9644f890312d653bc29985910921161632f83e50e321c5c38683270b4e216c6b28a19142628744c88d91129a26ec86c9529203e120444f88a511421cf4481896b11fe0834a77853315ce12442f28f650b0a420c20f8d80aa4f025c5f58ba92a4e51b2a94c0d70cc21702a93cc1b17fa169c61895239af2311461f8881188e4d24a86c7f31ee94b8e62292cf184d3b562d48ed4918b200446243c38f6e)) (q (ReplayFast.packedGroup 6 0x30846178b89064a1f0c3938de5133226dc5128a19132253d2209d2ef161630945b88b0914e612342098dea96171aa432f87f30eba37ac5338ab716d61c7e1928f5a8adf4a3c034c399110a0e640348847008e169438f856f17c91c7e1cc888b108e011c03485a513be08b41d383f306b21c7c3a780c7161632d46dec9fb183132d632f8dfd131a26446738a1910ae4a54658c6a927151d3e619951718811c7e06383f30c6e506c0388817083a10d421981a105de2c0c8f789a90e3e197c354886f192e37f2177c51f0c8901a61cc888500d20e644458847008e2c2c177874e961730546178c35185a30cc9b48f0885df0e64445806916162da45318ab315f2306460f8c17183a0bbc3db87150b4e0c949468f79130a35dc21584290d72286433386691b79055e0ab8ede96172c2c5bb8c492a2a0c947654b0b8b4e1c8496f86a910d6289c51289911b223464697907b1616197c95292c11bfa0cf47ad4b0b8d52169c5ba8c3b1ef20c9455c4069873222144238047073201a45f2874f84e215be9068be880d30e6442380470c6e46d444588370e4201a45358abb182a2db461a8b8926d249041928f5b24ce1074a0d40698732211c0238637236a506c2b780690b4e0e644238047106e107421a84330e9e2ddc60f8a7f159a2c546218b9316b247bc32f832506fa08f42aa836b1962250450c8ced1346215c8c39053203e1c5c38c94928e9f211c0238399086610d420e856f0b4e20dc3a7926716d2298c5598af9170a2d2c4d48a27064a0df42aa8cb08e9f0e64034874f083a211c023863728711d3e32f85a722fe499a34dc16b1a3915be0348847008e0e6441b888b161618dc8da941b086a10cc12f856f16ee307c5c9874f23de1a7434d456f908e011c1cc8b0b00d220dc44592c30add2c2e154821f1cfa38bc9ee456f8732222c42380470ade1a7431b91b5283610d421989a90d37147c34d456f98321fcc1cc8837170a0ec42d3888b10d6289c6c893951c162f345958617009a32d42b782f516161ccc27c8f1d14f94b0e2d3865f04aa1aa48bf8999136e178c6f585e10dd603ec3f9923503a632649c74e7d8fa650ca717cd1d236a39f234dc63f0c8e05ac34d474f8762197c7178d591672013496140698b4e0e644458847008e20dc3908b75183a29ec624924316222b24620861d17220c94729886b17b2289c7ad8e1d1b222614324865d0cc201a470585e10e2e1c643a7810702122cdc56b88a50852231c1b582b123920df465a8b56a48f08ac923530f97ee1da45fd530daa122eea1ccc39925d94c1619888a499bf5334982877319be2f42982d4cb18414bee9c18c349b1b169c6c64df787fe4beca318f35011a022c6fb52fb992a46ac3eb8cb6a563512c5f2528fa9d230a2930d21d00e10e664188398a49f01b403587e4a46f432c038816b278927de8ad89f69eaf1da458c43999eae211c0238399112d47a61d691be8c6f1f4c28c82ff26e61b2431b850f0c8e05cc9ba51bfa19644dc1ac822d01d201c2874c7d324310e661ff887d21320e64653885f0d0232549f1936302e645ac699829925621cf2653c3ff235634943ed87dd02d648646998a410546329c2264399a1320ffc1cc951b06ae4f8c692816b148142663e893e30e6d3d5e7ab8bb2a11b18ec1ec4f579eae2eea834c72f207b0ca47ac4f579eae20c47f48bc49f1f1ea47c3d2a30e693d5e7ab8a27176e37ac4188bc49ed329941564f5797624bb44c88d9111724a3c5db8b5f0b4e2ebc7b48831178a1aa480385e101f612bc7ab4f69976e169c5908dc10cbe2f0c43e8bc50d52382c4ba4f57876a013430b8c990dce13e40f784a10126167a2b7c04d0dce13ec2b78f439b52167a460c04b1182124277fc16b07b93b5e19289849d7b19840ebc1d70dd53ab65fd8bf71c4e3002747c44b1d1d1126224817320793a3e0b8937d01221b54a3f8e378a424efa224c811054e112429087b08e8b285454046c390de21ac20e87e91a95104e35485a70e8a41a204bc88f172a22245dd88370826025c71b8bb117661b0c5e193bd0d3a4d74512894f1a32289c6c88e1d1056426438c8717149e2a7c5728b7b177e3a3c083889f114a44bc3338669118d3a3e41485e90e9e390a209c837012e1a7471b8bb11766169c2094e37812e1b0c5e248e1865a3d0a023c8e1008e02245b98c4d186230fc6d2cb250ed22d5212ac65f19da346412a90d8964b0e8c87a4a85a1ea2d52470c0471781137e115951b05eb0a1414082f504bd011e04480970d3a011c26f88291056222c4708c1517ca2fdc9858c33110a30d452a8ced1a321c9c86c8de522fa308252aca25106e4c0a470c04701122a141d384df111620a404b869d0e1a1c5444286db164a2ffc6248c2918762a3430e92fb10d6289ca8d8f451b2223848e786df039e070c41b8465172229547058cb5166d2c96044804709be2a1441b88850e2a1c346d28b9b17322e7c5928ba09b4b221404b8a8d11161b6c38a869d295e36946008bfb26ce2fe43f98e350f661eac05487369b4b528c04b8a8d074e2c9460f8c172a263d148e78357045a4f3a592c097151a1b6c1d3951b260a30f487a8a5511c23d1436f91cf039e070c2324a8589be222c4148b6516c62da4a4a8b750cbe45fc4428b77201e37aa26fc0970d3a137c5f28bf70b4e221461a88371746) (ReplayFast.packedGroup 6 0x206459c439987322fa2750cbef1d423002802cbd50fda2f4a7f3cfe718551f2e78487ca860b0c1440d4aa98fda1ed438787098f32500c436469597922f345ea8ded17a518de6df8b648c2320cc07c448d96d60c945c343998fda2f9a1b4d005183d0c8e0f884f4860f19fc2018c950d0231ec150839886072f8c5fa8c2b244a3c3a12dc7350942100a07cc0f9110601a2090d43900de19cc8e440f9906a025e034809700d2223c97680f9106e096c181944100d22224183924f0242432c3f293f7059a45aa090c069288203e4090883704b60c0c1838bc5083a1844339859d0942151427884af0c7e1a749f58a27144a36444e88b7b17760c8c11e8769197230da191cb4721662d442f48cb906d241e2181c06911120c8c181848d21961f9c0359463276d1236339851926ee42b422682fd0f610c8e31b83030faa4b1490c82a70f4e4ddc226425ba5da20dc09080f900d251043088889091a1a5418383230b3a128427d804f04b62f12191d0cb27ce1f92183c7370e6a089411684a1246d096e034861123d20eb4036806f0ce61674250951b064650cc39a84f104b618fc3d98aa90d3a4ea418382870e1141ae617869b186d1c2696f886b144a3d2c5dd8bbd0d371c543cd448d8c6e5092181d26525a2113496286c52391048607c92b725d903e697688370242107403494410c22222407c8bc3178a0c0c38493eb0c9228945df93851a32113404a82fd264621641ef916b2956007c93684db1e12088c0b580710b3a12842784303883a0c0c93287b31a3a05ac78483df09190a8e11e881481f301a44449441106e048420e82a317861a6c5e287090c924e14226812305fa41ac0b9916b01f20312384d2db27d51a6e0348121083a20dc444944105462f0c34d92650f661f5468e92c502d6190c34e8f0907be3b9ca29469b80d2048441b8303889a1b1418187d527c512369ee885886074b4496293848547184402683b52912113404a82a28243048497642a38c2201341da91490e123942090c069288218444448303091a013c090809522921c0437d8ca505450486246830300d22224a20869b106e097409080990d824f54a3f469b80d2222434d448d860601a4a208837091a0244091906b02e6031407c8f08a0d7024404a906b011a091410f926aa0d7125c9c792c527ae1a745e28effa6ba35b65138d9114cb2ec45d9939916f51236a208069106e0c0c444869b0242026436093d50dfa1c0c10f924f091a1ce477a84a1270e01c2381ceaf0df91236927848c8dfb31c424b808e82432224362817127aa04840e8870328091a6e37e80990d821a6a37ec6c51c6d0c0e034888928821bf48359495012a0c0c151801d02e63c2453283dd083601b4962852529250a8ea5582a307aa0f7477f816b091a1cda181c095054e51e418194a31ada52aaa51d4a31db952ae7cb84970119528e77f926aa92b20dc12e888920d6026436093d528fe1a6e28f869b0cee5114962547fa92a52aca51849709421ccca3f808ea947528c39c54ab8e6e528e50b83d4a92b525439c8735249e4f0aa4ac4970942023c77f873728ff4e1c3f24eff942e3bfc9e153278fe62052835c171264d1bf641b80690c2201341da888920d6024472886fd27aa049492d506b8642097c10f8ef520d60a126d0cda128fd524e1e78644a8ff2f3ca6f8c209dcf3b9c4375479854e324a9dbc2d7276d51b616b8232a8a72fbc6008b9316ee2b4c59c544b994a0a8c14c93d7011951268e784050a321f4c7a75445854234743d7544180d2223c9485433a71e1cd4a07c54500e14ffea208b8082030c940805375965e54b4599469ba2e632949ba869b0c814fde11693b6a7c74b148e453dd9426339c7f4886ca77f3eb439b538f8e720b5c39a538582e250129b4d2ef171138de71b817127aa4df40454e378122024c71b532794ca4b14a024e3396da38cc5b5532580da01ac3f3530f86061ec2966d38510ad32465338ab715fa3242961c5510fc94a9602694f90506149c102911f07a948365ba8b91064a2dd45c88b37211b0dfc7114f1d84be0a0a125c24b05053c26a2283da9d97035409c4e7d80c625c42484e2f89f213dc2a3859e9b0b1dbc6178b4f0f022f426adcd85177132d63778d5b1dbd03e60cf80f898cf0c945af4069906a01a2585c681192a349479f4acf9c724d72246c2d908350e6684692d680d30e644428069091a25965fa944917ed126e24d8734891b01a41cc8847008e12342d288f6891b01a41cc888b17ba4d9c4238047091a2d92372c6e510b512365f98c0111162ffc5fb8aab15e2296c1de8bfb091a2fe438a87b70ece391c50c8a1b142627442178ce7159e381493382e90d5e1ab4469808312ee259421683251306458c2398cb8891b222c2468bfe91ef4c3c5a3448d8c6e2fcc6009439083a10d42199267141e289428f8d191bca1ecc86792cc882723dc8d64069873222142098399074e211c02383f306b2031c034888b091a15be9589451184230bc61993690f86319c6fe448d80d20e6420992b128a20e9c423804707e60d640638337077a123432f8dfd131a33b44c88ce71b1626dc50c856f0eba215c3e4923b1432197c42d88571fba4c545298e8522d915be615829b1bd512361cc888b00d253b2209c399110a01a41cc888b28a24ac42b78837247e197c2d3841316da)))) (q (q (q (ReplayFast.packedGroup 6 0xf540b59177189942a661b8b8d16e20e04854558d90ea1b54aba88390252315421b93d508923134ac483f318ea0f540b59177a2ee089411682acab135624ac5c849142a411aac4ca031a321d9482455878ee2304aac2c32d109245a45018a010e361c7468c8c7f1b16216c42b904d10f20f9c3df957eab072e041c08b64a5832e341c08b70a153197c2d388491b6a280c5008a0b004e34646c589bb22ba4b0442b90d5287a2e341928ff301ae1efc3e09169118e1c6c85455818ee2308aab5c3812ad53d9619385a7109245a4501871b0e3a33b449a894f1eca340432e957d019e170c1a583e100c625c43be8490aaff231c6e788a52ade041c176557d913e22946e788ff05160f84abdc15d07953d964248a0319da340450589bb1fe63d946d550a7a14e2d123a2c7670f6e1d121cac39521e955e6240957784561cf2abac6d5113555ce16482ac8d4f08ac1d48356897b12f4353557182d6349286ac03d00724354555556f9d4a227c08390faaadb1dfc5a046a78d4e3c3a5a1c77d0efe2d0aab5c32522d15526312922ca95755246124625951218945aa547f9d4e554461f4ea98eee2f52753d4ab28fe2f5a224c875089220e407c444988923aa475355678eda2d4aab1c6490b8152ae3b894aa9d533aa4224883b02593aa641c844910762fda50ac38118ad112616e88750c42176436a88391d5230c402384490d57311461c8beb18362c3456285d9187e2854745915d0f6e1a9c3558a1b115a10bc4c090571501512602684de9d5321d436a88391d523154a8a9449107a550c3b28c19174e2e3402d825516e2280c424876d06f6556e87a8b52aaab2d4c87a8b70a89330545d18c2f186620f45c4805b04aa2db450188490efe0dec87a8b4ea7ef36ec597530b865a1c9a83dc94328653aa675486d5089220e4626907b0eca1db46209365186e2d4c5df930b0b4a280c5b88849070247fe41e8b8ca0f730bc824877f14322d3c6a28849177616945b68381107a2e22824cc15185e30cc8ae8c2c9d5320e4ab148798d56412236ac83911022eec62e8bc08da707c48ff4129906204a2367c885013104a636a86d302524fdc75486cf0146005c00a953c8d9f21e4094c831025110fe01c8e9c825320f40944319974e1d945d141298252112436788751072011ca79955b0252112436788751072011caaa8881087e204434e95670b4e0b74ab4865f2aba21248238c4d06f60e041c38c572a3609547a29449133226dc7878fdd20f61ba437581090ab2074c55a846502f60c64038555d8cbe169c5018a01141635146768d8b13763a146fe8f0f1fba41ec37486eb0ab25572ab4cc410eca30caab3c12908921b3c43a8839008e559660a87651831556e09484490d9e21d441c8c55008d04a6aad88852ab61b3c34e88750c4220e40948c311102285661c8c4517d62ff460d8c3f1d161edc8ae87671432286c6c8842f1e1e2a043ae84bd142904a63678129107253ce5fb812d8eca2fea094c83910ea556c16e869d29e61374ab1956502522c245608c19186e4e046208c2f189a1db45a9930b133226dc5018fdd1e1e1bac3748849097a06ac09688ad156a262c02f8594a617169c6768d1920f237f442d80c707be0cf49098c568253537c3b2877f182a30cc9858b4f22ba286450e89911b2235144dd8dfd1fba212437580c7025203ec1bd81d31dee2cbaab2c8812ab5558e43a8c54aac31dac617555f8efe2d12aaec1ab02522ad2aadc8750c225552aaccc5d185d555e3c18b52aaab2f045df883920e1554e9d28bc0aaa32f543bb8c24a7774eec5f4554f982a2f845e6939517e555365f08dfd17e5552e126804d04fd55263bc8b52876f09fc140831d076d551e1dc8464a73f2ffc59b8b7517220e349cf4d038126147c681553f87422e52735d3091cd62c6aa59c765014521d6a5988312a8e20c441c88752a7e31348709433271e451c31f554789465452a9fd4b32a7e128ca5e554591024e92a9fc875296652f4a9f945eaa871d946205541845209f2230c3af08c1517ea2f9504aa7f4e3c8a3553d8eca0082a9bc60d1e3d54d66208b7107ca2e9aa68d4d1174554b662b8381171107560ea8d3a99872b1c59a44d789ae330c82b45338a7214cc3745523898e11faa8cc04f09e9545641c8c4ca97b20e4a5e551388b2117c728550f893e15149e986449d1f3a3c6af550d8f6634b2a82c6431fde1752a77d4d729dd53d66f389a2a96720c4a798c3f106253cc5eb883929650ae638b82b8a9e7535c41c94ef97a21df461754d78eca535aa4fc831293d266e18e899aa9db3494038886505aa1cdaa73c3a921e9537e3b28c2ca9af1dac5ea54d196da0f9461954cd8eca532e3be8bd0a96b52d405154bd90623132a5ac76b12a952ce3b38c30a95f1df45be54ada38a2122a55c77d179d21e636a86d310f1528e3be8bd8a92b0fd418c8464a927077c73c547f8ee6309aa31d1b507a9514e3be8bd2a883131c2785403849a1d6a53eca7d1c5d4fde36986d500314f9e44288b8a7bb03842e953d79fbe17429dbc60b1e3d4e665de87eb177522e645c8bbaa70b33047cb822f00de129a9bbc7b30e6a49a2991c80d0f614b6e5d38e6f17194b465fc93791b1921e643c91608b3f15242cf4e399c7221aa90ccb8127fe1782859cbfb24b217827b4cf6907b942b66008b771726) (ReplayFast.packedGroup 6 0x36446a293ab1e1e2124257837b0eb643d41248b5b26120134191830b0c8a1b7c2b886fd09ea05a425094ec86473f1c19147038efa1dfc3b2870313b6102466a88131bf22d3a409c4090d3a204c4248a0119ce31fc6c593431c0a34c2409c40906f60e1ca8d90f51632204c1ac4cd588122d0c62c85a524263f1c5858fde93b71d943bf877d0e061a7466a8c2d13b6562a66ac69d1f2a1c8441f8cd517ce2dbc1c08325109228046738c7f1b164d0c1fc8cf899ab38145138a2b132236446a289bb109228141c083872b0643545218b690b4e401c88a810706c626147f0871d113e3d6466a4f95a7b22f4c7b2c9db10911c0e02d8c3516b22c9402d8bdb25122ddc4248a0118fe362c3814d3197ce1a7467c883f29aa0d9c4374cf98d3a016c41f86db17f24eac2d385e1095e1d6c11a8f3b06d61b7c20e8ef507ae05cc37e4703864a016c5f78c1f187a2c545668a7f0e421a74310883f0db609b46008cc327561784257875b046a0dac20e8f65175a0fe479d83d507ae455477a86df02e63cc43814cc384da21e460041ad835a06ac1b64c7188261a7402d8c71189230ec7028a271a8a2e443bf877d16ae2f64251884918b2330a638c4130dea31c434e84d70efa33e45c58b5b16fa381478f8a270c1a3514984884899f3330c4248a03140224d46738e0516de2f4c192828899870e041c393d92a6e2c6a63bc765186931c602d8b9308261bd426b928916ee0c943be8bdb19f20a22337c71b1345135e33d84091a6221947e392111a4a1ccc1ae816b1fbd0a26251873905123e52266c7b90f7619ba209c6f5082631144468c3900b6311c61f87ed184e1a747028a251e9628b4513870f171e313439f84cd17d61dcc864883f17d6364453b8bfd0b4e3c3c4c2832f139113366138c3900b6311c61f869d1c0a28945138d91139a2e3c75386250ee620fc39f8c3900b6311c61f87ed1e9628b427e867b061616e465e87b50e1e1a7431086db0dbe4eac2aa857b09ae1d6c3988249041a07dc26684091c1e31c424a808e899b2ff427e867b0c8a29dc5b993d3064a12544d1808f0b6646044e48cc28827497c26684131899133644686f488271bd434e805b18ee42a46218b8d184a1de43bb8b5317aa104c36886cd099a419c18d824d28061fa44358a271a8a21241bd8387050601345994413984a30dc387805b18862fa434e86db24b22fec4708ba707f255ac5b883a31e7626cc36f8413044e08748b58c95246e31c42a791aaa25f362c92c8bfb0bc60d9c4c150a98d3a016c75386250ee21df46158c23170e38145138a2b1a8a26ec42492d9070e1024596804d21521b3426686011c5d42a61bd8d9113222f8c6098c2b1846299c55b869d17ea3f742d39115020e0d8c4c28fe10e3a3d6484f835898ef1bd463b883f0cf62e34612877717aa41c43bc8b5300b6310c34e86db1326363a838c38707022ccca238b709b1f19ec02d934310de48a420e8ca7074626cc209913e994f19eca8793e90fc531de33d869d00b63a9c3b88c2b184638145138d45109223465c3838725b2511c59646fb8856521a37acbc10dea556483886f5977e2f0caa986f5178244bc3bf877d18ee1afc36086c50d3a42a49a18a271a8a364404c8a6516822ebc424824d009a0dec6c78c508deb554c897805b11321be437d86f50d7e329c5e0869d18a21dfc3be919b27723144468519b8d3a016c1368c0116b22f6c4248a011b1617844a584af0e9144be02d867b11321be48fa91d1094a48440b594eca153016c5e24c779132016e02d888318ed419e00c927ea08f2c7c0808b5c9d1f1efc3e088c69c6f2ebc3be8bbe93eb006400a801713e9340e5a0838f164133ee3e2906698f31df45d74c7780b6221c5e0883900b6221c62f487b910e21fc5e1405b9062016a43bd4fb00e121d695f936280b720ec02d47e18fc22fa23a2c4810b8d1b563be8b9682533a9caa8405b90ea04a402d86d48d57147ca4687b11a06006c155405b907a016a224c0c71ded016e41c94f310ea1aac09484492a2a1d1443d883918aa21dcab28c77208e016c3b2876d18ae535c5a98d2d04560e8c68e87392a364c6424b802098ef20e418c48cfa0aa5004897487b907221d462a954310ef30546198ba31712016c5b68255140621241bd838513562d3a3a2c89b0893466c41e86ab025221d422488810fa20c5ca4b87351b96314410684811092280c6768935176236ac3248d3d07be5262224c6ab08922024626444982521aac224926f2a8904a63558449025221d443b87451d1e203c28f8c770c8e33ec0b5926090ef1aac094887710f6233c28f92cb0f61233ea3b88778d5621dc40788cf18f23eb490e941a90ef21dc09493d50d5638dc22488390032005c745d53d014521de09486ab0e8b505c43b8f348dab20e402346aba1521b5443a8621107230c46228c3917fa2fac60d8c3f1d161aac8ae8081143610bc3ae8744a15320f485451778eca30da854c83929e620e48bb86d510ea42a29b2d4f9040a097a854cc550632169cab494df185e2e3462693651612306461b8ac114e61c5419690a92b0a35dca6c87b32af24feaa6fd5692aca3134ac494df299a457450c8d4510921d94823837b070a0e1c5a79449165d45de41c94f310ea04a436a95751072315421b93d5089255a4ac68c19086e21d485483f318ea)) (q (ReplayFast.packedGroup 6 0xf4c1d7804d2416044430b8c590b92044402683d30c1a184c62c86d32a45172688589f888c701041d780e903ca3bda1e9c3af21ea33e408842fb875e01349b28282822301040268d9f08c638bc0208461009a0ebc0a580df1b3e2bfc076811115f6118c0ef89ad18e20114263847d160e448c00c85c9063612bc0e980c722920bd4141951d0b06089c1aa808715de0bec03883d30a961eb46268e15110a3a8c4b2945126d24ac42d3856f25a232d498e8bac960f18fc583914898e317bc26293b288c72bec02091d708c62bfc02684cb09f2165c7b24463812a010423081df075e013463888372a26118c9248f1c98e3539c6264afb809a369c020846103be01341d7814b01be367c36c89ad282201341d7804108c2077c6cf86d915fe31c457d49ad843a26b400b4afb809a0ebc020814b01da20fc421951d15f531c636c801f0032172441f82f5241e515236fc4c509861b6636c805b0dbd04466388041009a0ebc0a580df01da2bfc0888c8b098e222c671804d075e01040a580df01da2bfc0888c8b08c2077c2618019063653e2638c04d075e01040a580df01da2bfc0888c8b18e23d960388cd5844e0c74a7c4c71892613da57fc3af01d229e60f28cd286ef092c66a85c0849716a42d38bf0827f561c60c4111843a10249104041822204fc1d7804d0082024c08c811703be54748d1824b003e2bfa125c13f075e01040ef8cd301d2031c8d181190222045c026951d012645240e281cb017e0ddc17a84f7044e0d54257847d00e216742a4854b268e0f5ca8088651c2a31344428ea326d24ac44b285a71b1a4c749a5404194f2044409f83af009a03b406f80e90276010405f837709ee130c262830f024a0c6c1254041803e0874a8d8d9b002e01042648afa86ef02fc24991cf00e20c741bb4111827e0ebc0268de302220c3c2658c7101be210441f812482230ebc026920b027e04440e581df0116334c26380e909f213dc2a391cf1cd3520c0384de3849a376e18d82829b4b132c2cb84f49b1f36744484d31a576128462c4cff9816306486d8bfa827f04fc53c48d18c961a7c4684cf98c2e3132671c22b18993356589864b181d0dde653828308ca0ddc12f4ca7812a024418d8283010e1192638c3af009a334c27c84f703ca151c8e7920300e101060208125043a091c1404a79875e367487a8c711cd2334c3098a79190720e44484c71875e117c1ac4a799cd231324edc771188524ee08881df1ded23761c6832b1bb523465018a01141633b46c589bb1b5643bc37484812a75204e058818b190d1bf61d38aca833703bc1d6860f0336053a37ac6e318023a8c72444d78b523042266c359226e03bc16b8070896b24ec2e1441396f2453c5ad43238b5e29e2144d25f006e0a24191413d827a17ba191c323107e3132191cc2500b6310c33d93a5111a2e3491d87790eee2d4c5ea9071109228046738d8f2686512c2199229227e329a144d581051219ec9d2888d0ee23134753883f11a248947b2428980b606263b88c2a806f1bd42098323171e311401b8beb00b6311c61f869d187238145138d91111a2e3c25a828900b6311c61f869d1872381451589bb1452396c51389d11c3a1c1c4468c1b0fda2c345628a77064a062461887150ed23f6c5aa86d10d9a357c16e831b099a2cd41bf810120da388c1ef82bf1d7a34ec26b8de30dd1135e69d86e9104e197464644cd8c0201341d78e2f050612bc11a8752896b2fac02d8c47187e1a7461c8e05145626ec4468c1b144e2f5c3b387810b2238846188b550dde198441f84b5164a2dca25acc4718720c947f08d911c3a2b1453b869d0db62ff49d585a71fba204c7058985020e076438e8c8285132dcc1448da518610a265c7869d00b620fc36d8bfd2756169c7878e0b095e2cd43ad83a529ce546c12b418980b6311c61f869d1872381451383251fc228ac4dd8a25129e364470e8991111a306c5868ac514ee1c84310883f0db62ff49d585a7222a3d6c7ee8813134654a432481070e3a55f45d494291a4a48a201bc05b188e30fc34e8c391c0a289c3838c45111a16e433d84d716e60c9437e80370c1a2cd41bf8288806f016c6238c3f0d3a30e47028a2b137628a472d8a251e96289c70e8c1b0fda2c3453b862117ae1d9c2c88c310dd21bbc0c484cd104e20fc36d8bfd0c3e4eac0938813096a076418682df120a00dc6474813834e10ac08486df06e615ec381c2350eb512d65eb8ac50d3a016c5fe861f024e2ad42aa84b50dbe237427e830a8dfb19ec02d9507021e4744908922903263492191c4130dea0c8c6208b8d0dfa1c0c500884906f60e041c295548e07223460c805b188630dc5c68ac116121a746738d8b1dbe4e2c435886f1e4a1ffc40088ad11a625e441f90b3225e1c0c38d84c08e07362c5398ac124b22fec89785e31d561c7467f46fd86461bd42098c4100b6310c5c6869d0cf6135c5b883811326223402d934310de0fe4914841d19c63492191c4130dea1a7402d83230d7e1c0c4468c4918762e445f68bff1c0a169c6738a27140236444248e0b0efe0e0437e4703a0de2234a51432388261a7402d8323189230ec5c88e05144e3514424877f07020e1c37ecb5716ea539c59b432398e2104c37a869d00b61d943bf877d0e062e4c5c58b7f17122cf45be8e05107e2c2c51386db1702) (ReplayFast.packedGroup 6 0x1b3c6af86af08561bec4389261141d38a674589a90d9e357c98e91ef109228046738f25263a107471450bba63a38a68f78e8b13520c947144f29a63a47bc3fc90669c531b3c6af8849140231fc1b5836d19ce280c00c8017002a00fc01a886d1ac235043f48f4922c202e4051874d134510f688b8e8b13521b3c6af931d23de21245008c7f19ce280c4f3801700320054022803f006a0c3c21e841d10da35844378d4124fe1fa4507869d0d5e446c2f79161064a0dac7a485f701461d348648a06887b4c748f78e8b13521b3c6af8849140231fc6738a03129e24d44f38019002e005401f8035267a446c1929075087a270c7948e2918e6108c6cb834b015e42ea21ed117075e006400b8015005a02141ea843d055a4d8e18e82c904f538a600c8017002a270c7948ebe887b005c00c8015267a446c4f3912313824c748f78e8b07aa506c2948519054226a43678d5f109228046738019002e00549b194270d3a1b64714843ca6c70c944248a0119ce31fc83a8a031a323cb450589bb007e008c01a8a07286222bc42d87b307d61ea483087e911850c1e183945aa2473a2c4d486cf1abe4c748f78849140231fc6738019002e00540168035061e18843518d0f0dba21ac20e82f1267a446c19290751522270c9b19117075e4ecc4fe83f907ae448c0bb819302894ece3518a0b137628046738a031a32193c79693ab9fd64d9655a86eaa6c71b3c6af88491402339c351886b0fd2362c5018ced002e006400a8045061e47e41918a07141e17bc8b085f329694c7698e9066a4df1c5481b4e8ba4de283c3678d5f002e006400a883f1d154c763678d5f0eca20e4051526fa63a221c8f749c7938e1b3c9378d5ea63b4c743678d5f10ce005c00c8015008a0214010881b0eb652ca98ec6cf1abe409c3678d5f25a228046738017003200540228085263a21043ad89c122361fa4436886b18e6107434e812113854d1e3bb89c6a63b1ac43678d5f002e006400a8045010a4b445008ce7210221aa367c6cf01313e0687186b11f014c662d793188d9f1b3c44789a8a6331ac472946cf8d9e005c00a8019004247bc41980a30fe620d437191ef002a005c00c931912aa283c3548045005a21ac5138e2f1b22185c41b931d222e382c88d531d906a283c00b8019002a011401685a7140e182c7175319802e005400c802110661d9c05152d1909227164e2902781461d9483349c586f6006400b8015005a021498c89c50502008481389e707024b4298cc019002e00541c292d1908227fa840c7e90eb51a16302868520813da60838367210139ce03582a120f928363ea8e7290e7283c5008ce710e61ae44354873941e280463f86fb19ce27d41928a030cde0e0400a8017003200fc011803510e60dbc1b58107085231a4450871d134617744354873941e280463f86fb19ce27d41928a030cde28341c08015002e006401f8023006a21cc414871d25a231a445081071bae3dec20e89c31ed2054446688d7018e0324503911710d61ac435489c113524c3e30490b0a5a3339c46148738cde268c2d792d118d210a417685dd10e519be2d8866ea5a325fc7a589a31baa16cc0fe88a0a1af107400a8019002e01140428c9305424b4403885190f5234743ad90d6a5a31074036943901314aee5078deb0fd24aec4338015002e00640228085108e4b2e3ad8844a577006400b801526aa4a5e20e927f90863584507526f8ee2419a930c7f3107e028a3fac6830fe948de5f7865f18913b5676a886aa41348242e951dda3ba1192890c82d071a0d2a84ac0ef22412c1e2a6835d257e1734349457d8afa13e24fbc0c701da17045f749e587460fea3e6d39113ed1e4602d8c0a89172bd402d8b148163346467685a92182215c2df82c3031614ec6e788ab00c623a44b889e5091602c406c833d246e2c1c4d140b1801202c43938490891733b42d485bf0a76268424584830f9a48dc06c80b1015e268c3c89094a46f33b42df853b203e2bfc44f5221801202bc84a80b30ac2143290ec6a90d3e2e4c02d8b82a427153434b520f8c0e42c2905cc490d46303a6f4cde91331480e3278bc2957f2afc62451f597e62ffc3278bf0a3af4e9c5c851d197e6169c5f051a399ae3c3a8cdc6b11e1d09b6136805b1d8f3b1c1258bdca3034ef45ca515594ba2fc2763c24b1d8d45065e18655176105860b09296a25f312430e886aa21728644d28a91149e2b9432785af0c5e18b4859c85710b614c40c0916ca1530ec444b507190be3cfa7cac40307ad3d9697880709e3b2d643ba8c42882b193c20a8ef099f3183c9ee4651845a01c20ebc65103ad338e60c8c151c4e307a66acbe3180a192c6094cb5984a1d7c6174c719626303c60e864b17d92c1e762871b0f992bfe48983290f9a2bee38e89a295ef12bc57b4aef9fce53124fcc141261d12b60e686d888c72544a93444197de09b42e1423385060a0418e8232808701341d78de30082115422b828329f20214a4481cb0882185c309860d028a224425682331276118c02189ad898e125c27a493b80e2349476044ad80d608a407b84ad0eb213d2369c771171917265f5914104961702231c3af01ba24ea020c041075e118c06f8ef708be0ebc23180df06b1118e2318cd500e20f4c1d7804d2416044430b89ad18b21b4c26385c8935b128424985c88da7))) (q (q (ReplayFast.packedGroup 6 0x3da463449c7988a38e462349c5858e0c7a4e1c01f00de153c7a749c193262a424d4cb9b065a2e024c7c0ef00e125d6302904092ab1a8c79281212239095e6738c7f152217747bd4205840a095a462d0dd19ae438a43ad147288d21ce85f8bb090a32f1402d8bb48f5b22847f684690b85175e4b48a12899b451ca37412190d60bc443740f39726441c5c040458a9e173a019c095089900b601685d70e7e0484079801d003621f44458889008a0ffc92384cd009e20d44288f0907ae1eb469e87d1106e212c2268735012629f401948518242133444480450bae1cfc1ff9247009e03cc0b380c11a4a0d648d588510d2615242a684fb1b091eb61ff83db278a01ac03782cd0d2646aa2ebc88b1ce9133607983ff01ce383c1ac822d10a21a2c2e8412181e6007400d887d111618440908ca522b650346fb8fc681e703cc016445b96562e147758ce2860f2f7c5f48b7f1dde1fcc7c040f3860e03cc8d587dd0fa20ffc22d804529c64f144268e5e860f0ffc183445b81e646ac1ff802d1a4a1f6c07784cd2186214421ec7330bad0f3e2e785d10a9e205a079c889008a0ffc42f8121221203cc34582c9160e1cf401640f390ea081c16480f303420c1e426835881e703cc03894fb2209048633d8610808b0ffc1d6835901be0d5c663861101d2026410383cf059201c4444888b10fa20dc18388351d4610f404882ad18f6145c3d487e910d60ffc1d6835901d2331c30880df01320d5c10382c9111621f441b843d01220ab463d91ab0c92222441a80c70242289c4c883ff075a0d640748cc70c22037c04c8357040e0b24445887d106e10f404882ad18f601c48d5854d0e6a192444488351d8e3a8c0638044887b05dc784844d07ad0f3e047808d01161b3a04cc3ff01310c1e445887d1789048651389912a9901160228bdf1bfa2fc2022ca2b137628944d08a2713220ffc1d6835901d2031c1ab88890c5e05441ed8f09235a081c16482ad28b201c42a685490dd2011430b8ee8808b17049dd402d90fa222c44483ff176e2f1401683ad198e0d643088bb1018e2ed432586a30b5220cc7f4886b1532289a016c88b005a01145da4099a37244fa016c3ff111622245db887d178a2efc016867b235602641d584cd0a9e20cc2e7860b252102664458d5a808b222c4448bb710fa2f1459086a3013201147d94099911621f45e2886b10663fa2022ca271b220c8c4ba402d977218445d88bb50c961a8c2d4802d175e0114374858301322634051cce712d2004204cc5bf0b82120406383592256214427d40458b52192c4db89b51342339c008402d8c9638844c78c9e80471f0c7784015802a4c748f740158d9e357c96883070146011400a89fd1082446c18380a30d9e357c41f887280331efc42b40158d9e357c9688a0119ce27f4435869d005a10740118099060e028c00c8017002a20fc5078deb220e26a409089c0810b114c4d940458d9e357c9688a0119ce011418380a310da1fa48b040458132008c4f383f300321b3c6af92d11402339c43383070146005c00a841d08b61fa4435869d107e4aec1ea8a0f1352441c4e0881b05424f8a011c02320ee006400b80151386011420e80530846279c9aa89fe808b006400a80170d9e357c9688a0119ce0c1c0518045010a420443643b78a6616fa187c385047a3aca183c02320ee1b3c3b68d5e807f055499440358b5e1ac431a85e108e21432011c023013100b63678d5f19d64b42011c019002e00541838023138616944e340238d9e357c74589a9263a47bc00a8019002e0c1c6458b0325a22804673843d223600b488b83871e4a31fc5018d19007e008c01a832d18e63c9c7948ea520be419a016c6cf1abe4c748f780150032005c18392d11402339c21e911b074600b40208955061e270c63987e90eee51ec8b0951c861f0c1c0208955002a006400b86cf1abe16949a343078d9e357c4e289e71d1626a43678d5f263a47bc00c8017002a00fc01180351092280c5008d19126a339c63f9123138210f488d8325060e41b418789c3076e0fd41fc91b507be2c0c2948349020221647968a070f660b046e783cf13ea2314436886b08521ab475243cfa28e1464a1386450d3a0f3c43587e90f590ede00c8015002e3a2c4d4931d23de279c89186cf1abe21245008ce7087a446c183830f138627044fe83b713ea38a441f8dff141d38a63678d5f263a47bc4248a0119ce21b498e881d21ad0ede4f3830713fa006400a8017263a47bc89186cf1abe21245008ce7087a446c18789c3024e00b4042878910da10741ea82ad05920eda4fec7e908b71b3c6af9161204d0c3e3678d5f1092280463f832520da339c501894f126a006400b8015007e00d46398f7b0846374473787e91e4e3504634916111fa248c051908321ce08fc1e68ebf056e0a52183c9e70d9e357c4248a0119ce10f488d8325002a005c00c8a03126a00b41878085222e0c1c1d783df06920d2c10680c704f6116c0a2443d9d1626a498e91ef0032005c00a929726790c1e00b8019002a10f44fe9117075e279c89189c10d9e357c98e91ef10922804673802d010a38a41838c7313860f549b18c95055a34f411943079d1626a498e91ef0d9e357c4248a01002e005400c8e290042498489189c10fd242ec3f6842313ea270c6498307262e0f5a930cc7f19ce) (ReplayFast.packedGroup 6 0x2614470841d144a26949b792a508ba0042088cbbf110a310c41a8bfb0d6216bc5b88837171a18844198c2f024e2b0408893d3276e223c6208be9162642a460c825519be04244db8a251b260ddc375856b82424802088cbbf0c2e20cc6178b71022215ac5a9521d8ec62d4a854cc1917f62fa48038cb11331321e317862d02fe11ac6434e559106306266fc6a9131a33b44c88ce71a7226dc7428ebb02424d92658cbe91816310460c864f16122b045398ced01620dda2bad1470b9e1744908849f102d0fee0768e5487570eac30780ed22964a0c9e3835a85a3184416883b507560fec90794c10ce251aa1fdc10f00b642a4168c61110660fec08782d11b36016c41a896528a249a466f860b112e15d432488571426339c658923e9b37043c90e45758b9e174424f9211092a205c0608fef01160c74026821b0509106e3b3877318410b46168805b021e18441fd88972492212c1ac808f01ce19e4693808a87f720cca7e4355a022250c2b6804d0ae90b4630894592982483c338936d242205c406082d126ae0eac1aa83fb21964e2424f84990d8201440458d9b00290b463089459021e5304907867110664844447819f1fde4f0c20d83b505a20a140269290a8b30f7c02d8833021e49a4a28945910b2284c673883524d22594a378cb1185551be42c8a1319ce32c4a585459821e20cc90ecc29021e53a28d8d1b116f546ce5c2921d1701456e8ad8c429c7f42445de4c6187563182087c6111c7e46cc9b6884b021d38fe71f91b39096541a71fc67b11162efc908816b1c7e2ee43ae8e749c7f129469291b286031bbc71f8e0a84bb0c0412e4e8d988631245ed8e8d185551563b38bcaa7ab1b8c6d9928b299e2e5c9ea8b9ca10b108c84245d78bae18ba5a0cb2116be0e245a0480f901e204400a5149a2922fba85ad1f90b5242d28d8d4eb16bd141e28391b0a8972e042d78b82a86330042d78c10a5cb4b945f7542993320c8aa0bc0c50115411e5bc9047173150465d6832716ed135e26b8beea81b2fdc3588c06a807127439d511d8aa23eb488e540188ca4fec16383d4a7f70c7c17983d483ab1bac0ea86e8a7c714840454ef396ca3bcc354805b16ed251608283831c1625147bd49f393e637b2724c69f1c91421e0749086a7bb449c31753d58d463e329e9d3b31276104499e53c5839e1b629dec0e9072e0d629ddc497098e13dc41f861aa773038c04553b38fba54ba9b1d4e306b14d562bf86d8912b225470253478ca20d5a99ec3ad23a54c762bd81cd00294c5e88085790f554b466ae830a940f281c5bb4ee59dca215a95dc70d0e26090a94bcb33171a2fec93fc105118900ce0498032a4c31eac2bc87ae94bb17842f2869f14b9496e2a685d2a173110c85c524781d6068c2e851e38c1e0eb4076814aa3732fbc8bdcc4310664edca855161988620cca85515ba02a2d6237ac0f90dea45263258c10993310747ca41ef8c2e013492d8c99003a07bc04984db1c5d2f3e5ea8bcf0eba2f4289fc3db07aa071c226459f8b3e4522897c7f3220d44ae3518e34a24719f407c511d87ae4fa40cb8070a237181c81385d12072445e072808aa2130fe41ea508d864a4232652d173194a022a882d12f1865440e6c889911d8e553c1bb931aa1af45ec8af50bb85520f6a83bc805084a21b2833cb8515222e7a7d2c7171f49318e263849509e1078e36581e2895312a4631808aa04f3eac8f14f69837e1c2a7b2c7370e6a08b4794c4a500e13bbe07786870ba13bae59c87ed16613a263518e889dd3202c406801485fb3c5417e8e8b886a0052737cc43188e326e3be8bda8b930e8c20483590b92010444580e91a4a51fa2e4c85f111a22044458409011a0e8c420883f06b22c941ab80c729c60b5c10e85c90c8a190c2a2952b0db615dc55680710a4200540b091028b9339bc60d8b35171e2ff42e48c0d19360c8a737cec71d46134c7148a03140233b46738d8b10de1074699929325ca108c2e08b830c962e12714cd5f10921dc4707cb8d1bff0e1c5994df78ee2357e954884889a72ce45c98c0117de0e1c0828264811b0e8c047854f0a8a1544a06808d08120d5c10e808b2a4611fc269888d11164f22645c7ed187d13b6602877118150236047854f0aa2503462c8545074602341f98c8b049208741ad8e4d04161f7c3d288330b9e20e47ef8841107e357c14084ed0eb5322e046808f0a9e15140459523191603b41aa80510746547a046c3a306b20d5c073821d1bee022e045808c9bef20cc047854f18b20e8c66385452a4615441ac80e706ae087423f84d300a2378c26880150fbe20e43c481a7095e119c29488410eaa0c2c3d880a9086a0f5c0a88df7188e2ce46088b93180204142d783871f8137de0948b0d158a30fc5eb8b35181a2e3c5fe81050d6216bc8718f8100f626643fd88ad1342260429549e79402362c6738a0314e62c246128c0b171a2b044f38bfa9abf04a4675408f87462b2c8e78f64811b023c04680149ab72aac5788a5b17fe30045cd8bfb14b22fc2675cc47166a30345c78ba917fa1ac42d78eeb1521335e42b86b11d11322e1d18359256a3eb42a785d4960f05943224b038caa2fba54cc0ef0ba9283e0f5861308c1281e1368c011d42326c4a549ff97de195460849fd97d6195460649f58d62303a4f3cebb0b5e1ac486e90e30242)) (q (ReplayFast.packedGroup 6 0x220460c8c430672192425c82c7053211940e981bd03da005409388430aaa2fec91d86eb137226d46c88ce70bc6048417a886e897319244168c950d16302c5f486a3016626944c88d4522750ce61938ba7064a2e344408c43111a3064218910907f2219419c87d10767210462643398f660a1c1928b8d186e210461792df20d610bc5148f83013d06162ec86e30d3e1e4491d41138bb20ecc306925917d213740938113140628045058ced1b1626ec19c8b8d10f212e402d8c0b0d3e192c6db90ef1bfa1bac29a85590b2a06140ec890d131512e61d9860d17d2044c5008d8b14a20ce45c681070bb2496443c86fb01f6282c4dd8c7f19ce280c49a8ced12ba1374371812716122b045398c4324762a447878ba7097a18c45b883252a523184325865d1816242c1d7804d10e233e475a84b903a607640a28903120a031cab7896d0b8643e42484cf996122b0455a942090e310a47938870921719245b88ba707f2176492c8be902222c245608a7316a631b4063890b10ca34949164c6d869a170c397821298c33c3c6d586eb0dd21cbc0ec8559120625cc2604631822230fc02083a516a6367406380e91b6a19248d58d251fe112f62ec86e324760ce45c6811314020ecc3068be9022230fc6c58f0f24b221e437d8a0b137631fc5018ced09ba049c25e84bb0c622dc402095668c631764371923b18862c245608a73064a54a463684291d4a2ad44c3863122990ce61d9860d17d2044c5008d8b14a203ec50589bb19ce280c4ae85d924b21b8c1ce833900822dc44408c43247639dc78790f7049e30bc76f8c3718c22e9c1fc89b112c63bdc0e981e50dd61924a2d4c61a66e3d52528c6e30bb2401c67f805b18850ce65a98111187e1db40abc841185d044e4ae83b3022230fc424837b0df62e34089804108122d4c9de83570ef23094116893a822717643718111187e0ecc306895d110248ec62188490df62e341bd8be924b22dc47cc8b53108230bc6268951127610340f281131dee258c0d089b11a7a2e9c61b83271ef1044e0888c4d185e03ec089900702ae29444cc8c37067233b4ab18d3c94a330bc6268f79186e525c3e8821f0e6a28de24b808a92bb0ecc3068111187e1b8c2ec812712ba016c6588a0310921bec8ff495d8dc6044444846fb822230fc1c2838116a601045b844a99402557467381208767044461f8bd52aae044437185d90c320ecc2b584a918860ecc08886fb1b2e289c6a28a36920f172469646fb94a20d842ec86e3095248ec62183b30b72044461f8ba726f62dc41c08325146e280c5008a0b126a339c63f8d8b13761bec483490b83ca44a2483c111187e2dc40938b091582048448392fd069a0afc0c383f112ae2574752890b2069061e0c3818f0dd5241e0909063120e063470b490781b6238c4738ea5120e40d2528c5d90dc612a491d8c4307662f540888c3f024e2c245608a73146e280c5008a0b1a8a24d467389bb1d0a3aec0908a911f3a41845d3937b16e20e0419283eb1e5e24fa254c3b317aa044437185d9024e2c24539805b181616bc34f88811882193c2b58a37140628045058d45095234644d08d8b13763bc442d862f19fe1bac1618f5311f6416251bcc3f109251fc1c08b710edf0234696456b90822e32254c64f0d3e16bc5018a011416351468c8d8b13763a1442d88791f3e1bac1f38f3c87672f540889561187d0bd60db8e9c8223534c41982f501f2302c0888bd5185e0ecc4cc883517f612dc8ca90ef1caa310a1d9cced10660bd407c8c0b17d2310432a85a9024e2c245608a730162170217acbbf037f222c6208885188612a40df8b71106630bc41b8b8d02222f5441a8bfb111e306417a84a50766302c2d7864f21e242144cc8d910ad62e9a1d9c4a90c1e0ecc17a849d094a221441a888f247604445ea8833185e2fec25b81bf18861d8c0388a3705ae0b4c68e8c372716289c4e8876f1dda32e251bc7371ec20b5411482c9011645ac9a8476381d619f42e8456ba36a268451380108953183c2e78a3905ea4e3c8f28734837f183c07685d3022220dc0cd81bf01da0eb43078e4d198e3184113808b0932491c03841bf8c1e006c00e8cf91ba6452c115854d0951066e07683ad150e066c0df8835146e129466394e506b506fe8f183ad0c1e38ec0df8cf91ece049217ac833185e309408894b684674044119426f8c9e44aa119ca51221e1ea2088cf91177e0444605883301f251d41d993b7184a42a45b88c2f0e1a16e45848ac114e60d84192856b1a3224d44d1876316a6223c41a888b18322fec6208f2d0b6216cc49c92010466459c4634233809a2dc40938ac114e6239c45280db03e60d3c11982f5299254d413792a4a403083410894f9114a0c749f888c68ad72efc0888c0b106603e4854856b16e142a61d9887501da10141ac456b944a0d845df83b31066044460580f9276e309402d8c43185e0cdc3b18b53111e013441a82d1183248ec9338bfb1bd64d1420e87e90d8651e412f823282232efc0938833185e20dc5c68111110a310c1928621158229cc445888f18823064351864f240230949db883517d242a45fd925904aa04247ad89b71b261bac66f856b06ed48064198c2f243a20cc617870d0e422efc4458c41111e306432783b3106e2e34088888518861a8c1928337106a2fec2d791571346) (ReplayFast.packedGroup 6 0x3d41288c311a3603143e88c33040a03d461887b310b253445dd877f169e0e8c4d54251818a03d476880f5040a0a9402d80f509a61ecc3e8805b040a03d42758d1d04a21f5496287f30ab221b45128d190eca21648a78bc107be2dcc1c9951b06b2038c9f18fde8ab303d402d80c50fa2188410286e309d61fcc68e82510faa4b143e98427084a1d945628b0d178215645098ce710d61a748b9859511b217640448b730726473c2f5d51b27720d622cac0f521da404a2accb0d14ee2b140bd8cfb20aa3dbc4218bfd0b4e364a275c76518890946152825109a71d9462342518eca2e3c196842304a10a963b28ba884a31d949938c4681e30a9400b80f500b603143e882050f662114128820b044a4a74950805b299e03c43b294d081e324fc3bf86d6802f03d406287d5258a081402d8d1d0fa61f443d993610d7e4ccc6ae87a70c86005c40b81950322224c42180f109aa13ac11284d289d7082c94f825d23aa551a26ac21f25fd03c644993cf0bfa1c2c07884d3075e334a269d29d25423b0ca67841326a62eb2209c41309731dfc59f441380ba049659d876d16d903163e880f50faa081468e87d3018a12e4269851f0f4e1e8c2ca883f002e094c00f801b00b64b143d9884104160494112821f253a4a8495c875b25363b0c2d384af09aa15644248fc10d3a280c3218d19102e064420981050bd6184c38584eb028d17ae95e8b1b00ba2ce22cac4d30faa3572269c0c50faa4b1410284d30b2a17ac36086aa8bd70c2c00b4595818a202ca48801689a70a9499144b9818a1f549628d1d266612e458382ef85de005a25cc7d5258a4ccc68e945d20de031400f8d5d0f4e1e8c00b82530972173c87095050bd61d6a25cc733041503163ea92c5040a347425c945d099a022c0b480e51a0a34ac4208aad01891336290849d099912e607a87d5258a081468e84b9011645cc29093a90d3a1afc32289f9101a05440ca81910eb6210410287d50a424c8c78a805b0fa612bc2ca84d3188e2ea45f58bfd171e468c54844d385e639144248a011b16486426993cf17660dd45d844d389a62704949459588f212bc10287d50a424c8c78a805b0fa21ecc2878dcb05e60a1c7cb8e451092280c500894f19ce362c975921913822a8473c92928a1f143c62244b98faa4b149998d1d02d203d432287a30fa208143e987b302d24b1432186c5002a016c35f869d1082165407180c50246079c9e794e7034a46041ef8631272612e2318cc451dce311a25cc6c50d7e1a7449f84b88b2b00742ac875b049a3e5c95092b925363b0c24085a71092099450180fb19da427c0624559895e13542ac8b75188a2ffc5c88bed07020dd22acc5590766143c1ba8f0f06f64a246288ec3133236446f18d19144e01342098a9128c9143e5b98c471752143c5c743b397322d8c5f792e5076515665b28c0117022e6c287c42307670f9477343758b4e332442440f58faa4b1407a801b2236184207acd1d06ea03d441980f901de483a1bac7d50fa6205c907861085df46f499140f58faa4b1468e86430d3a1afc41b883301f2517490780c7040a016c3e887b301ea20cc447917b16be4d148c091b1144e54fc70e92d2840b1f5468e816b040a0bbc308914706ea5174907911b01ca444c85d42ef85de1a741028d1d02d6016c3ea83dd0d7e4b1436286c1002a0a9c32285210f46324c85c8fc5010e0ecc6218c4718024a24287808b018a03ec0918265261e2fba287d26b043e12f63bf8b5887670bbc1ee86c50d8234740b587d5258a005432287d31e1246d43e8869d07662f0a25ccbff01f6048c132930f17d90f7602d87d111210ece3d987a707ba0f6c20e83df1dcd0dd61778d1d02d61f548a386451aa61e9c1ee83db1f8a073c45185ed0db10bbe68e816b05de42ec02d87d10faa4f9430887d3236a224a177cd1d02d6341c3ea87d1194a0ecc0458fad03421f2a102cd1d02d61f5425c87a70c8e1f5425c87a51a3a05ac3e990cb1e12016c79d80151a520dd4177857b0b4a4514a7092bf040a0e9c96544b9a1d250ba1bac05b219e1f4c68e90cb284a32dc0d0835906ea00ca1d9cca50a3e191c0cb817300e2143c04543398b4e34e217ac5a71f710b1e3098601183225745fd4289892e510204cc1eb0c261c2a010c88d058e2dc404c840906ae36741448865187e00846128c4d0ef217245a94021987e08941158d2516a603a4071876d0f06013c0108c2f27762f52144c2c716e210241ab8c3f249a2ccc1448849070e0e3c5c68b5304560eca144cc19058e2dc420480991b3a03bca2d8c371102310c5008ce70512302c351886b27161ffc17a8d251ec90bd61d9883f13cd0a26a2d8853187e219469283b3051102661638b7108120d5c61f888d01321a2c978822d295502665f482c716e2367432480c7187e20b460c8e871b6a26346768ce712d226dc04c8881188502661638b711b3a10241ab8099174e0cb45c681a10c9230fc4168f231fd60ecc116822b192a01c45a98c0b0a520e3c3c186a3015a048467c40998c92031c61f882d111a220460c8c4305ea10c45c6809917d236d41c2838716a62ccc2d28041025102660d0868b0cf6039c164809885eb1924416910918ea0b240a88c950d16302c5f486a31db10b1e61f882d16122b04193832506562e9c5c683f9086226c48848151111a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac45da42a3a6ba289c6c8816084a3044459941dd818e42fa0c8c8370fa2005c9f380330f6606446c281dd276e0a8c3d9801700661f449f388b903220774447883504a10a8e61a8b7718222d645c98bef0caa0c941be8857124e32720eecc4916ea30cc5c88b570c3a0a8a0c8c8b927ce1f4400b80330faa34743e9841d089a0f7426a845b236a3b749fd8f97270a4a8c23c92fb0322213423241918b4231c43d981d3032207749d882a70f4a1b3c2c0869d09b2215c6208c3317b23e3460e44d99426287467389bb0dd6338a26ac88f1171116e6388db329b64f545cf43dd889a107445c93e70066005c3e887b308b6223c41a928b07ba4a72266c65514e9116e68e87d3236a3b741eb8f9702ce28da226d3b71b090a8e192837d054510f68ec8bf687a3007c26d43a19b722f2a17ecb6707422e720b0d5312642178c6dc81051645038e343911a806720c401940698b7e2ec2019c83701c601a43e991e9002e347441a803302c22f145da8eff03831ac45d9416181de1a1c303843d255500ce07187d300d247a43e890cb05fa20d45e180171d461f5468e87b300660f5c1ea8197102e059c3d390952556022c6388ec70e66215c5d9847f1432116c2578d9114b900ce03480e30fa61f4486582fd106a2f0c00b8d1d0f66107401984d5054e1e9c1e8844d039607040b0808b09b24aac07784cc89b31f445e180171d4634743d9873308fe12bc26c93b70d2231c412881a517662fbc0638d8c89ab038c20e87d300d21f4486588351786005c68e87b307b6065c84a84cd84a22f1217ec2a9044a3b74936913e81c701a43e991e921961f4400b87d51a3a1ecc37e83a713be397c1ac8733018e038c40b888f01160f6c1eb8c710f4e0bf441a847f1d46130c8818a19144e215c8824421988231245ff8c33181e4c645ec423b88422f92034c7d1002e34743d98835106e08ec3248fad03424afc1ac8733074e213c8c08bc5147203945e1806927b61fcca06423b802e1f5468e87d30fa21ecc42691310e662a6495b8837106a3b1c11d93cf111e3a8c63884cd10ae0f7450c8c011b22252a266cc4917562e445ff8b57128a2cda1eecc711d463b1c128934522fe4b92128d26718e235ca11dc837106a46045e28bc300d25034a8480e5906e20d4088804680d320dc41a93451dce289c1ef8d91267a2992023d2971815005e68e8017008e039411d80692246438407787330ba2213c1ad423b9066039600b83dc811348dc60f404780b61f4400b8205008e210412880e5188a02245ba40e5808e081442080170f6603945c28b9f16d2306c1c08ffe81cb1f44023823b0faa0814420914700b6005c68e87b301ca03ac3b191a90bee133428784d52b064f64628877d0225143e623922f0a1d13564248fff14022ddc5b292f916b513365d386d51751039602d8205002e039494592a11b6612e49a840e58faa08ec8a38047002e0814072821f049220fc39c820b09461e9c30f93d681cb1f54102823b099a451c02380171a3a022c07285d50ba2128c41f861e890b197c6df42519066011a11dc23b008e1f44128848510663112242c05b090a20cc62344858f661f441028017286e284c6738833175212145488eda890b016c41f934884a320cc5b9423b80b6005c3e88e7e81132eac6248b910702270441f9242808f016c3e880171cfe016c3e88017040a1ecc0238c41188630fc5d38b71229e284c41a8ce7247620dc9a240478112016c3e88017040a03e40238beb188a311c5d48c3118362dcc3f9865f07ca36bc6a8408980b61f4400b82050faa1ecc8a38891106a016c0448ba3186630d4a6892411dce108c7fb4089890a016ca548485153a02244eb4169953a30ca078c42323f902263f984850112289468c914f196502264358c73106a20dc8d940178faa005c68e8205099a0224045816901ca341437c90b0811334743ea92c526660224062801509aa03c2062d2c525a102263d38b072379005e00b80f500b603143e882050faa34743e987b3047602246208c3f185e2e9c5fd925904a2533c5b8914f071a0c9c50c8bbf166636444c281e90e86535c2f2861301f61182128c37b2ab60e3c5df93cf1665022611d837b002e03d4062820504a230c40448b730ed22a12128c23b06f6005c06287d1040a34743d9876517462f946198bf70b4e1df43bf8bd1169e26ac62b8bbb229e0e340f48a19165e26446c8861308c2334c07d80c70bca170c25784810dcd08ee00b80f500b603143e882051a3a05ec3d9825100761564768823b23762ff211dc7b30fa234740bd805b040a03d4062801704a200ec2ac87d5258a1b8c3e985a70b2a31146238a77161a2ea461880890fe62dcc5e091cf047617ac4358a27144a28a46c88d191cb64e5467d9055191e24c44c486311b26164a318c8270ed20c422f5cb0d14ee016c623869d0d761ae48b98ea5119e284c6738c73171e0e4c2f5423b847609045aa8b8f045649522cacc771092280c6768d2f1402339c68c85a7007634e43b28ba318662c0484e8cfb20aa28d47b78eb88ab329cc2ac4251802e03d402d80c50fa2081468e817b0f6609445398ac10ab32c246208c4317d230fc6178ba71a36216442b83e70cce373c4248a0119ce41dc5fd83391ede3ae475240178faa4b1468e93610d7e005c3218521054b05a40454251818a) (q (ReplayFast.packedGroup 6 0x9545fc46f38b7216a473c81111a6e20dc6ae89fb1d5a1edc32a8e471426339c87988350de62d940798715222127ee6ae811110664adc4fd8eada55e30724fdc5b90f6e1bcc986888f13f53a062d48d370d46192c74088331d5a4e2c8bf8c3a9d032dd4740826e9d5b04443718833256e4e2c5128d1922ba545c8244e9d911620cc7b64dbd9b7a305273cd00129761dd2724c6111d451dd68b08e7916ee39245098c3d0eea2d6474e8835106e4edc5c98c2b05a20c94387943113053a765f78c1f187a310c62487b71cf22ddc41b88350de62e4c6008715064a36b23bacc49187a310c3db82610eea30ac9db93830de539e66218833186a1da45ac92b729e13926a5d8c431cf22d6480a8e4917de4edc419923e9cf339248008c49183e2fbc6219161276e30ac1688023182139de08180ff18d5392661e94bb2002392272ace590b7d392660f8c4322ba31226f4cde91e1d39165d985af176934de4198d369c7716a483c4e17931a362c8714dd3a2fe43726d7c83325bd35ce60587ed181128c60638a309abb52e460b4d53a4062ed26a8d4c3186934de69b92df2732354444294c29aa3221461a4d37a5be52fc621461d8c3a30ca694cb85183e0da46394d07a772505a682cca91e12190c3228577002932a60b88ca8945b1fb45164cff87d6410c51f4cc9822232de61f94d702ad32ce79883d8993b24d45018dba91470d6c11688a306b1214634f86a910a1265e06d8007132d103e345840f0d1608b41ae868b045a1a3c69285cd0e75321e32793ca98a308a413f4b3b8cb6231a583c3df07ca0f544934aff8b5e456257dcb2901aa2f7a571c927111e4d6a564cfef0ba51ace2d786b30206178a1fdc15101650f161d483fa829703840a541878d3e193c5018a01141634646c589bb10b60b0c4d085af0bc6061c375943d134618bc0d580b71b9e0f148fd4a9d8cb63caa54cc84919d2441a542ce1f1b2d29ee32a80b08f1b1e343164a699b66249a21dc32f15f510e635d918c818710e421d80148037030c0e2801a8187030c0e281768de720cc07c8835106230d4619823b25be503471a452b8de6173c2739286806b28046c58a03134216bc01a903b001214aa52ecd19230d29561c0832520e929463958a68946f1cdc7b2822d044a038a493c833124d019e2e18067026927e635c8d36924f249c5ca49ed8c9639224ebc20d2119249e4eb892693cf193c458c69f116243c24f1c69f0caa27b401149d797462e9c4eb8b9901f2278c4428bac93c72e743f986a310d6289c51289911a32268444581a983522eaa4ebcba3110a2eb44eb8b9d174e1a8c3f9886b144e36449b78835276e2e5c8788b9a93af2e8c07c8ba726de4edc4eb499d933a3f724d5c67b28d11bee6738eba8353292c2d4864b0b82216c0c585bf10ae14ec57082c31196278c6e7897d11f62a6c317862d015e11ac37d815b12ba06a472386eb136e2bfc8b6495d8b5218bc316922102b601fc2864927911e2e7a485c2290d11034e33480d31b69213e413877d0b2521364248a031a32199ca0a82f490271abc0d786ea816333b405890be90130cac067834c8fdf247412146d38da62e1a3e6cd1d1ec91c7e0758d250e6a129424e871f00e11f2e8a7908b27e91e962f98f1e8f231e743cf87f10fde3d323a1c22d09424f3a38fcf6101c11bf630485d120720382311ca810c46215a37dc027190d1b3e3548a548d931aa488546aba65e0dd21bbc5b906ed1a1e6978ae282c317640b04637804e204a318c05b0f9917ae02d94708b43016c9ef417380b61b2204bc05b012d04a6423812881cf20243d4408b81ce022a0b3c167011505b60b6808a81bb037404540e181c2022a06fc0df011503de0b9808a8183030404540ab8156022a00ec01d01ed05de00e81768037006c0bb411f8036047a2cac655168916068a08bb48a1f559c61744eb965e13663b28b3287671d94ab3416989d63102019c0171a3a05ec3e887b3006606440b4883507661364957850f0222223c5e28bbb0fe62ed45d991410d6238d2287c88f106e2d7c5d88bc516f62c845da8bb3228229d2183cbef17ca0c1c5ee44d98f661f4468e817b002e00cc0c88169106a220c1d9c3b329fd13566078c1d0d3e2ffa1d9cc710e42221475188370a1e215c5098ce71d5a135413883b289ab3a8c5098ce719c628744dd8a191b2226446388ec71b5617842f184d509b21cbc2998fa9035612442acc1d9121a25c2287cea318e229ec5648b7517da30745ff91050e3e2e4226acea318e23b1c093850f10ae284c67384d517d22fbc7138be48a1f520464b910489ab3a8c50c84d91322413c31b42fda4164412151d20d17d905a641a93b70b72005c3ea8d1d0fa20a8c088860f01d620c441b85d123b63a8c44b81690c921ecc8dc88571426339c9a29267083a4472151d3b70066005c3ea8d1d0fa21ecc26a888f0d0e181c07185d1079e20dc44180c7033e42ec8d8842122f654fc17e82a30b5e2d9226ac837276e005c3e884d5177e2edc5d98bb50b5e1a7c0b08d9113722ebc901900a89ab4edc00b888509aa30646018c15179a2fcc98c8c1e89ab1f4400b93b7110a108475187b308b6193c7788a19142628746c88ce713761ba426a8c012862252a26ad3b710d620846178bd5232a2fea22dcc0b28aa301a226c76716f90a8e5d982a307bb) (ReplayFast.packedGroup 6 0x3a065418b0d00ee01d4039805900aa015c49a8d1907ca0c9c1a7820d161220cc51a875d15fa18e48a74a8380b2015403a807700ae01cc5418c911a32453c6e8c7c316110b9606382e4950734648a78a3315da1ecc5414dc59f363332541cb091ad228f63be8ae894673464725865f15f228cc134c269161928ce49a83e5064e28cc2d385bb15e20d2c421838115b928ce51e832707ca195468c914f0f6624d467689a31466033c1a7820d0e522bf47de873c94670c9c4d18d19229e01d40398055129e28cc47f892502ba08549744a33864e268c5418a3300ae24d41f2891509fe3a6c1c08add1b8a229438c8d4c9b8b1c5c6a6c841160113fe39484fe947b1954029848a83eb0e241f28327199a08340fa88b7147a374481f8aa7156e1e0c6a68aa29a7f016c557446d88da3ff2585c4911f261302127cc4300b6093c6158b0b24ed167e02682fb012a167a585c05b1886093c61588332479266e07b83da89a71d94621424f80b6093c61a899b09a603e473c9147002e3cfa269c05b09a6310a4cdc05b1c91093e02d8bc500b6266c5858e81049d2c2e69f949c849f016c448824f0c92016c9628675045a312439b87b3002e39e46e28c469337016c5858b3916ee3a1c746867b228e22449db84d7076201444cd4e8d80b62ddc5858b391d0e3a3464a8d3f271d3a3602d861111213a1e127864900b619c4743888f188d3a1e02d8bef01aa36d441f826c9cdf3ebc00a4b0b80b62c2c724c4d71aa92c2e02d8833161639244a892c51121392602d88331cdd15465ed84178efa310a127c05b1c92005c1278e79188d093e02d841716ee1544585824e9c93016c20b8b770aa21cdc1148c95228e18441278c468aa3135c5ac838b188d105e1bd85511d0e08b464a8e49082e3eb4a7d4e87a77e0d7a740d2b709ad15460d08e81045a01c42a894fa9d030dec1ab805b1f5a1cf42a691cf1789105e72490cb1f5a473c20b87369c930dec1ac424f86f6016c19b838d07162f149448b3916b2211c02d8e49258a08a44a8831d04fa2f6c12792a69c93016c4484d3f992a016c33a8b0b2766135c585928b192a10043ee873705920f6c02d8c4716162d6464a87dd1ec203dc24b8d3e867b0cf47434ca382e2328a350c5890d421ba22d0c5212a46168211bc23706dd38fe2f98f67068e174c51c804f011601c42628e489b5f10cc17f851928711d3e3a7873686170c2c36c863e9adb1cd49c787e498db03bc6924c3b8e260ccc4c14b419156231c48088a508d6384a55fcabf10b6312200fc01f088928c616a819f00e11d3e10f822900e20a949f2437790660dda2c2ca271b220f765d983dd14c90dde1bb804725d90dde44783a7008e135c44588350e9e20cc41b80f9256225947638ea306ee4dd412886171462031c96e83f308be4d142c2814894632594751856f1682389a1bbcea312ca514426b93691c1626646c88ced144e0ddc9a286c314612d2e1c19358968331c47638a251a32289c4c885c12a9a2fb45ef802317c51d3e26b8047111620cc07c8ea324d231c4966928e808f135c023865300d21bcc41a86111066223c41b8ea318e23b1c3a7938b144e28946c88d191ee6391c9968b8a917304144f9419184a22fa46058b8d099a2fea034c6110ca601a41d3951b1066064439b8735045a128424b91cf187601c2034c833032201a232bcd2122bd194e41988b8838307045da435386a64ee468e8736887b167425084fa80d31cdc39a8a170942125c2224047906a135c02386111ada36bc444888b0e4213747638ea3087a2d040348e3f15f2298c5598c0316962f845958bf316d232bc8838f810ca6195c51380ff13221c1c6c88c6d20d2247a71fcbb10c962ed221ec6111112222c21e8e3f176204443258e9d169138fe71f8110887b222402386111ada044421e8e3f9d3a2d2a6b6d4970fa2285c39a93170f5d10f608886170c222224751888b09ae4e6c5138a2b132236444dd8bb1192e20cc21e4c979b56120437494f71e1d0c5e51589bb144e36444c88dab1a5e4454397901f207a3d6a034cea31d8e013c0348c0317c22cac5f98b69220e325c6e0406990d6325c4358a27145636444dd8bb30dd217842c184af09ea12040344047805a011c18b810e808f222c41b8889005a225c9e9883509ae46040238ea31ada38fa44bd4970fa2540439a91010942125c04a80a90889135e8008e8122b639e474687370e6a125c25093b709ae285c308844489af456c74093b70c2252ec8ad8e81276e2fbc7468735092e128439b822d00e208949dc8c490112120426b85bf1322286442d83df25ba225a746ce811cf220cc0c849e393c63042740cf1d1855359e1d680f910ea03b46b38cc69c9315242794d5d978a09b45f78c0117b6307c621888b189202247468255136e392471046f597de1bd461a48a381da228a61dd3b925b92c4e1f286e495734f3440e49fb81c21742222c7ab0f5e15e4291444387aa111422180148dc3025404886e08de72ae42dc86f318762ae43798e791aba16e4419888f01f220d45898c031d6227ea6aecab90b721bcc41980f9176930ee3088c0e95732ae461d888f276e2ec261dd3b717c12ae673c81111a6e4edc3088bed17be2f9c3db826e8de739e42d486f30d46192c740883313f62ae461d8c33064a3de24fdc11127164b3451288350f6e))) (q (q (ReplayFast.packedGroup 6 0x7d41088de11506265c42192fc83eb1ecc10687371849057605d802900fa0a6c519894f126a34641f28327187e2b045998053229e216c095838d0f1e034445b82c10a7a22ac463866b03ea240448a8dbb1bc2086450081f719ce0f2c791815c83eb34648a783e510b614f405d82c1005201f4519894f126a0c9c1c680d11156232c3359119120224a46dd8211265228040ae8ce71e4500161938a33017600a468c83e510b6453c29e861513460b0446589290dc6253c49a834b0b7619ac0958629000a2a9c0fa9328825702ec68c914f05820f9442d853d005228cc2da8b3a819b05140a48613150d02ee03e83e5126a3a6c14d8c3f071a2ccc1c08b8d177e0c9c1a78d19007e214c42d8649077a0cdca6780c706f602ec9c081eb019a0b1c66940cd853601f465b40bb8ba21834664407d807e0a6c519894f126a34641f28327229e216c78990530f6614f43e1807d0b7202ec310865b019a3a6c1a78027018e323c45588cb11d224a44cb838d02562b146238c271cca35a431c8bd717fa16bc03d90971189033605d894f1a320f9414d803f1e26414c42d914f0a7a28cc32d8029119624a437b8629122e0c9c19b83bd134613fc130877f254102ee03e85b91a320f9401f885b229e14f48298a33126a0cdc05d888300520854130838b1b660334371866a842b02ec4418d19229e1f0c1f2885b20a63c4c4a7892481770ef419b88531a320a6c01f914f0f661f0c1f2885b0c9201f42dc853d20a63c4c519894f126a0c9c53b8c0d23ee309c95093911ad21cdc39a82e5041a1294825834f0e9e063445588cb0cd623a449486e3132e049c2f6861e80fb3464519829b13fa29dc01f8beb119e248447d9187188e1e4c1f2885b229e253c49a832700a602ec1a785bb019e01f44d18215079127f63c98d19007e453c3e1905307ca3c4c42d894f110629845f78053124b02ec0c192e90dee07dc85b8924817700a468c914f0f860f9442d853d20a63c4c519894f064e22ac46586151202245c49489a304321bdc05d89fc94c3220c0148d19229e1f0c1f2885b0a7a414c7898a33129e24d41939187119e232c47d8921122e1bdc03e834b0716086400389fd83ee4cc203ecd19230e0f9442d914f129e0c9c2dd80cf134605740d9807c910734641f2803f10b6453c29e90531e2628cc4a78935064e0cdc74d834f071a009c0c688ab1196231c48088e91252265c2dd80cf134601f410a8acd251221048698c34842b109421382152af501f69fa8d8100fa08523c9cd1907ca0a6c01f885b229e14f48298f131466253c49a83270c42430432d89fd17de295c55388ab1196231c474892900a616d474d834f071a265a2dacd1907ca216c32d914f0a7a28cc4a783270b6a1e4a37bc3e5064e0f2497482e90b1500fe68c803f00b61bdc1f2885b229e1ecc4298bbf0b021f0c5dc8d6918f11e4e30a89a28def0a6c01f8bc08c73192469589fc807f221c01f41f59a32453c2dc87c107ca378442d86490a7a1b8c5198935064e336c666834b019a19ac0638e8f1f4e174448a86090c72001454581f5043118e629e8a33129e0f9419386390b6a268a31cc71d0f8218e2295c6f70a551dd65628a7718d518e64a78fa70f26220a2dac6290b6a07dc974403f87ca346442d914f126a00fc666820d00b61dd431c8a60807f0f9468c8ab119c2298c559885b0cb6016c14d8e6510a6453c29e8a33129e0c9c1c08b851072210c60a8c1923ea3e9478987c70b5e232c4d189290e3200fa558c05b1a320f9442d829b1cca20e460389fb8eca302a3bac05b0ee9220e0aa83ca8eeb34641f2914f0f8630646708c0a85371dd4441829b0bf634648a78ab10f86304c7be8c048c2b0b048f584fe853717ec14d805b0c291dd62fd829b0c2b30ac68c92f3188517ee14d893510a627ec2fd805b106603e4303877500b603e43078b3907ca00cc39b8837041a2e4c1bf8e9a8bf70f9414d89fb10623464676885318222afc30385fb0c2a2fbc32a8ea0956330647be8c0a93f70a6c49a8d1907ca214c1938831229e216c3d986490e6e08341a780c7178a1744447808885370a6c4478e810536181c49a8d1907ca0cdc5df914f10b61f0c3d98649177240e46e2805d106e1cdc8d8821f13f51b6e1bf952115210a6e519894f126a34641f2914f10b614f414d92f31272378460c825114e6338433288cb115620dc4948901171a3afc211837f27ea333445b858b00fb01f40ae429b9a320f9442d914f0a7a1ecc74085b9146624d41938833053630545318c1318324edc8298bcd106a1cdc5f9820d069e063498c866a853720cc68c83e510ce216c324914f0f663a0449a8327077a338414d93b7000620d422d82e50baa129424e8ab10e9e1cdc54686db1e0d2ac67408d1907ca216c32493b7106e0c9c49a914f0f660b942e8860f25921cdc1068e9b06fe2ac2743c76717a50a6e68c83e510ce216c3328ce11466253c6108a67184a0a6c789905320be23ec490883707ca0ef45c393071d7e108c513908327ea3874721823f04820a52740c6111a323a045da888f10a631c47254e819a320f947408bb110a6216c4478c709d0334641f290c09507086427f87c3158253d45fd4a339d02031c5418b0d106e2b745848a3315da2a0c58689351a320f948a7885b0f661f0c3248afd1b8a0dfc568860f0ba1) (ReplayFast.packedGroup 6 0x184586809d014216bc1348af90dee0c04625431180c22c3426b84df15e2018458683b115a2184407c8af50c522c543588aed06222c4432a807300ea015c03b805500b228d420b8ad5013a02846db88b113722ba44c88d910c2e013486c8af71e1d18a60308831161918460308b0d00e601d402b807700aa01641d88a3516121d743b38afd276e2ba2301cc910eba2c2226fc061106a2c321d8c061076109a6030826886230c44030c05700b201cc03a807700aa1be45848631046a184456e8603082e2b543148ad9064a1ca4580877d15d221245008a0b18fe353c1b780fb107e2bc403084df15f22b445078ae48c532b94584841715aa18a45848603082e2b5404d809d1092282c3be8d4f15d204e40638d308f2717cc2518a388deb103c2ea84a5190a0d72318c07300ea015c03b805500b222d4572863115c2105c56a861115ba20e458a883f15e2180c37a8a271b2e2be4584888d162221243b88a0315fa28cc5928ad88c631e4c20e8ae5086610d421b8015162a18c45748b090eca2c04265875b0dea1fa474146f59a8a1bd23c9c7931a9e265a3c9c793132f282c37a492582ce01c23c9c07700ea01cc02c805500ae1e4c58a8839116b1ca451a4877a4de212226fc61115ba180c04d809d09bd1be637c8c908f2726ec03b807500e6016404e80550142015c572879315f21bbca1e869d0dee1a8c3248af115ea20fc321816b0c7e28d443b93e9281d21de31f864302d6105c56a875f15fa1cdca19822927111e4e3088add15ca180c03b807500e6016402a8057111a2c444248a031a3224d43c983df07e6216456c87b3064a0d2410687371ba232423c9cae5111a2c441eb83d5161221dc88e81970f2521de20b8ad5111a2c443b88afd0b4a0f5c43b83af03d61194a41831b112e2bb44b188b515ea44a46548071002a1b04a3e48b58ee22bf430188491406346445a88e98caa16a48af917d0b7d225e30491db110703ac813487795b2184456e8603013602745688fef026e04e408280d515e234ac57647938c92180c4248a031a321dc47238afd160a0a8443b40618dee180c030475183d60e6c3098a0f009a334c4a88117087a01c40cf81a1194e00542cd8da701311ca63b28b088df31dc458446f78d3e1aa424546f58c06212231cc22b0bd5180e584863915b20e043018adc8c5318a45684639882e2b54584877115fa08ac1bd91328c631df45844629808228f2308cb090c071d946a645ff81da393411391da8bdb0c7498045eb8812494a2dac6a32715105e039807500ae01dc02a8059082e28d43b48b088a7b12542e744df820a04da26bcae5111e2be220bcb090efe0ec64198b0c868b525c1a293b30fa21cd4a8088970a824a8c3459422868b4264a054311961a222c572417590da21ac0dd815d02de31a457a910715e105be55791071555057635c86b517e103161718310817739241d88089188e02ec75783ca817702ec1d88089188e276c39b8c2a8177093c1d8815d175a03145bb803f14060f94a088e492722214c0448c472a0214646218891068a01c4152816f02ea190c6dd8b39075e02ec37c8cd317b50d160448c47045206220bac089188e445c06e8bef0f1e2ce20b7c089188e07946dd8b38818b39241d8824f272205740448853018a05bc11395010a32473c03893b9054a06940f4889082df093c1d880c521a239241d1939110a60224448816f23de0bfc28c91cf06be4cfc9dc8070818b39241d8824f02ba214c10e8089112203140ba8416818b0d1420280c4882f4b9c55e91ee82eb147c3608641294e05d4a80929e82df05bca0243cb93b630aa0aec15d0763005c1d5cc2b011249e21a2c21d1bdd05760ae942d227236bc21a851f23dd0576429808911220d1417292c501ee0574a158d04868b0fd42f542e58a424e4496b92c4858f0e8c4d942158c0a35220fac0711f56351a0c1c9192575038e39a8737094a087c11480e300e10226a5d808882bb44e43184089906602246218c35296230ac9db94a8811320d44198c3509ae057460f80890c2230445f78e791886300437a8bdb009a400462494f10066095439a8999094243bca33875082bb20cc59c883509ae18447518c1f229239e462190011892057461580331a5a20dc503412b876a03b4663914b0756174c9239212811320cc044860b2465022609586170bfe0224615900118922ce460f8c43106605766008bef01f2278a044c4d72002312404492b716ed04ae09586031ab904ae5e2888b00a2135c5e283b1189249ec0448b77267220cc26f4089811220d46ae408990a6182c2ff861717de02241368c01167235945e28ea1175a26344c886111b1625a450c8c111d4618bc55f894b02a20f7c8f840bb882e311a01fc03f00fa0014621409f8c1217f49d04005800a0a6c03e8c3e800b34648a783e510b614f40ae80bb005201f45198935064e0cdc5608053025607d460c809f0b72461c0028615068a268c97e884324b1027e03e8c1918162b0419b8d19229e0f9442d853d01760b043d980291466253c49a832717d219ac304818d03064bf4974809f03ee085461282e5216108561608029129e34646f087292652268c49485b30b6222a20fac07d00a60cdc68c914f07ca216c29e80bb0582057409380291466253c49a8327217a3cb445588c71196373c47489151252)) (q (ReplayFast.packedGroup 6 0x6a61368e7f1092280c6768409108e06a4324927910ca30ac9d987db279d06a61d289f71b39050e01c81211d0a4eaa04dcb9d173206a45cf4035806e137c01d804109ba026c75183a5024e3b1c4248a03140233b44d08ce71cfe102401a88f11b3a031c07481430512192412b954c85132194692886f235a515a12bcdb500222f7a0a1cc1f229227da01ac849141626ec5008d8b140626846768ec71d4600d45ac8c1f182245245f78c01175a02ee05688790eda318201ac03900aa282c4dd8a0119ce2704437886b0242419c5d38b9d17362e6421587f90fda22b488a89810069026e1d2884701da363a01bc4df0076010426e81eb0c2600dc44680bb00de14a42ce828901321a74370831f02860e9419b88491402026c67383bd07e60b942328257083a21bc4ff42e5a0ca2d5a12bc8491406346467682568513223405d859d0a5200dc30981eb09be00ec02083a5066e137442386490d0615344248a03013633b468c83bd09e212bc225825790b6215c12781dd214d093e6ba8b4683bb015469784e48177184c8e7924d006e07ac26f803b09ba0e944248a031a32026c8df83cb01762f745f88bfb17fe45e45fa40bb909228045018ced1d8e1f8427680391a5e339c75d8d8b0d62438c24580fb185207740a4409b9402339c5018d1919da356c12780bb01f60524063809b25ca43745ef409b98fe339c697833901362e7485f8baa813700e402a8ebb065a2a447da86b101363a944678c0a849f015468c8a7f182231245f78c43175a19548608cfb05ea41543b8832d07d211b473e40bb9b1631fc7bd90e3173900de30981eb006e0a2444693570dc6137c01d8041109228046738c7f09de095c00a859b0e160b9405d824f1d7626a483a42e583d600dc30984ef008200ec26f86e326ae0a248e7888d04ae00542cd870b0c9221245018d1919da0e948df8611018e0b945ff8dfd17d918461af8149235a48541ed42e5a58a192400a88570f661ef428f893d05ca03dc3234257a39e069c65180bb90922804501862900aa00e46c58c7f19ce253c31083a5065a02ec7bd8fb508463acc12b8c728177015401c832d1a3229fc6248bef017630041368c43252a30f467d916920aa215c42c866f0e3a063cabf44ef8c2607ac01b888d09be00ec1d280911ca207ac30982890dc601043088b59189202ec12780990ef213bc6b68c2a8c23015401c83a5239e184416e8849140231fc6738a03129e1884314832d1ef63acc2118c7320ea095e07d8d411c120524464808304ae03a44808929130601c40ff82b12056179e1e383cd0302420a01bc4df0076211c34e86c10d8a00542f38037111a31244e08bab07e610cc78145e7874a1b04362801503d61a7426f803b0082179c4248a03140234646738a9110d61fa431883df239e0fcc42c8cf71e8a4d0a318c6110c532cfc3bf8ba68c2310cc1ea82f308c9179e42380411aa91396812916c89bf01040b78b3c870b3494a04403b80760e140b742898b3a19cc385416f8efe2e320a1c0ed249a10148ed403d8d8e1b2c00a403b808200ec020803d074a0d5c1ac8225045a037c9e78b530eca2d3c6d489ad02860a2201ec03d239e1284390804108122d5c1f98b3f080e0f7c59e833702de284c6738ec11a3a2d4c5a88765169e3f0c41c8e9082df12846cc8858807b010401dcb4d0ee22d4a01cc4df158a2a7c2f38039007600f454b8385070e2a3c0208a8a807b05bc4208aba807700e426f8ac502de2aec549838110822a5a01cc16f1576184401c8ab3007a00ec50040398bce00e430284df158a2b042728771156d13962f38f1f007100f626f90728077362c01e403980722a9c0b78abb1402362c41f90d480732a9c26f8ac502de2aec560883f21aa21243b8899f156e251c54f8841152e18a454784e5159a137c562803b0072390c1c08a9b0b4a2a4a314c4df2135184641f8aaa8bcf137c5628aa30efa2b02272c16f10722aea01ec039007a179c86d86a91a7e2b3226fc16f10662aea0b7cac109ca05bc41a8aaa82df05bc56684df110a2a7a301ccd104521a2a26fcac50eca2b020b7c03d09be2abc2d780390d6217a46c88a270bb205bc3f98ac08a4f01543278ef110b618b431782c30a62060488c44df9582137c272c7651589137e39f80f909be181c3388ac10eba1d9c55b90411545137e02d8acd15661aa426f8d91144e389c56044df80b62b3455986a9007200f42f344d7865e4c12245c0551b163f740838ce7067221bc09083672155112e6228bff17da312404d8374882f0a94a0b43b197322eac8608b9c8623112c1ea82a107ae058c038883918f621f4188854d04d10c460b1945a86033bcc5b442698e6a3132098c2a9054205b40b1851700e1028680f81071c2d02760ef8e4108c1026e4fa8bfe80ef31cc8d9886a80eb2604286407388ba0a0c1428249223d0186293946d0f55016639c84791981015e3338efc804b01540128fc90095015602b805500b201cc03a807700c22c341d88a3504d22bd407c830101362ba48378602813709a457a8061161a0ec407c83012982120490780c70622137c578807300ea015c03b805500b228d404d809d014212dc272897b11f204c40828c4a86030ec4134848b09be2bc4039807500ae01dc02a8059146a2be437b9315136a339c6f587f3161109a618884df15e2) (ReplayFast.packedGroup 6 0x8ce11982d10ef508ce1b388331062514441a896501122f3c04b80f9070a08cc3079375020a4bb40b98d570846373420d923482e720d4419809710620ec403785191ea247240b9830b151a15ec2a78cbf0baa31bc06043b1906220d44199439086610d400a948b0a3e4cd21c2c83101121aa441a8833012e03e43248679070a365c493935d1c0250e21c2ca27145636444dd8e21185e50ec128423386ce20d441980971062173c119901126690d9e41a8833012e043c33d884b2a0e40440b986450fb20f3a07cc83701f254e45c840f9906e03e45c6431f90961742181c74f0452087c256863d00e2445ca0b42f381164db44188837227e49b41ea40f9906e3fdc97780f9276e113207cc831011220dc41a8b811fee20cc07c8b7f17064bbc5c6912f144a09545c2888f16f50b9633880968513184ca8c42579f56263c7e842379f5634aa102c5af0d62251205cd3111751026e9818c34806f311c5d48c31184e2e3c38688e0806b00d441f8035006e08148e781eb0c0201041d291752a36026c24b938f0171081601b803503d601041d2859d22ea128430091752a3613c4262809a81d3077c08c8148806f00d441d80368173474c038409b81be04540a4403b80aa00e44a7832d18e62a442118f7b1f6a41d42b48f49010602e405a892913463afc1e682b7205500de73f8037074a367401a8409074a0d5c02080e9070a00ea01bc09b006d06a604a92b323b9026e02083a5006a36740748d25007720fc8ba4037806a47cc20483a510ca367407486930a9a20fc4238268806b00d4440803b09be00d401b8041074a049c26e8887013502ee06f83588137212450589bb1406268468c8ced00b631c465880bb0352026c1f98d11086e05441ea81dd08ca074c3758be10166300a0eec2f3138906a602a88491406346402d8c711d8e0cdc26a81a914b62f745f88bf31b6a4304575818b19f645b20d4c84914063464676805b18e20cdc12b885b10ae33ec0ee40bb80aa280c68c8ced18e23b1c1de832d035202ec26a885720aa0fa43e2820504ae34bc11b425797be1a7c5f0420580aa095a05dc055077a06a41968a0b137628046c58a031a3231c476380bb10ae41541f487c5040a095e52d8bdd046f018c4b8844a840b33b42f18d6300aa1f140318adf12e2112c5f041a99406346463883b110b6135405dca0b137628046c58a03134233b46388ec7181e2d5c5ff8bed0176307201bc0ed0c1a49348e7849f0ba500d601a803710ea1014926403780aa00e401a803709be00ec02083a5024e13740d482571092280c5008a0b19da339c63f89bb040a08dc9b393791d760a247da866f05ca2f845f68ded0d5227c433286630ffe422455a941e85cb015401c8ce718fe3ed475d8d8b22d20ce42d38d2f0e3a1c5445688d312f213bc4524289a6f24d9c6c58ce7105a34e41728be105123072172c82d0d5235841b385e28513015401c8331065e20b475d8127066e34bc33482e508520d9c7528c690bca238c06c87ac846f212450589bb1402280c68c8d45051208dc196831f07be0fcc42d8baa840b212450589bb140634646a28a0109ba08141ef91cf07e61464181828910b608dc1968baa86072124501894f0c924d2c196842313820f2434e81510c8108164248a0b137628046738d4509ba13941028bdd17c20a243548d9710de4d2c20e8ca30d86506c1eb8ca501ee1b7c2498a2e840b1374272831f1d324d9c4248a010672339c75d8a0319da34bc2d38d8b09ba170c24085390c220cb49a58ca30c620c0c10287348c630b742148121002a21b434e851f0fd232fc652430380aa00e4198832f11a631a426b87ad090e0c0a308c05500722124500833919ce3aec5018ced1a5e169c6c58c7f1f6a45a42368ea5115a31a44b589790922402438684ef820e1e5a272c849141626ec6a28a010c920a2418fc849140633b46568237807201544248a0118fe339c5018d1919da41d47da823717e630745318339109a216c42b94131af508de02a8039109228046738c7f1f6a41d450589bb14063fac75288d318d225ac477831f14b62d1c5ff88af089616b47f6810d046d112e67685bf0e4e11b429d8490863f015401c88491402339c63f8fb520ea282c4dd8feb1d4a25ac5018ced22d243f42d38d2f1b561aa4237853509161242144cce717ba2f845f686fb0d52050a12bc03b09be00dc01a81a909ba10244248a03140233b44a78ce704ae0a24324885f192a0c7c2258bdd17c2365c5cc444b80aa00e463f8ce7081218841d28cad20ea3ed4225842318e63dec6a087e911921eac48082870bcd112e02a80391b16339c9288b9b173e34e42df86a9115a1cbc2f086ab12f2130218fc8f105420884644899a85131024850945a84af00e401d8035006e21245008d8b19ce102426f81a9074a095c5fc8be714de535460b8d970b4e04243548ba511e2367407483850916308a12bc041007600d401b8849141626ec5008c7f19ce280c7a5840909be06a409384dd0512095c172842908560c7c0248ded049d0c7e5fd8c1924762fa419c865d0cc233e2172d091247621ba144c05500721884414882d23a2496483a8fb51bda408c3f690911f862f74456841d24a216ac4c083d5050e375212bc03b006e06a44248a0119ce280c67683a504ae031c6ce42579b6a55345f48ded17b9)))) (q (q (q (ReplayFast.packedGroup 6 0x46045d98889178616044508b5f14ea2c847f492ed159e38d402386f307be2c1c3d9804d076a4f34a308320914b22244188089106a2ecc3588a4f1cea1d8400b87751d8e03e44198bc30b0222845af8325177e3fa49768acf1c6a37c402383ed07d61ecc3e287190e2e1cd439b80f105aa125c10f80aa91431d843ba883110664bb495b8376913b0b54078476190662eec73d87611f66227441a80170eea3b1c07c8831011220dc95b83dd176a2c845d88b5f13321ac453a832520f22b4c3248581177a0f7c69e489f856203c244ec017106220d44198111177602245da8bb326322eba442cc331852303c5ba870d0b5e3b5a3bac833111e1dd4976487d9f5601140384775a76e223c419929089af4edc4198d8486e304141c18370807300e426b448b8072122a02ac0550ee9185602a861490eb015488c485180aa3cf2425c03900aa2d0218bc039062d1eb601c805514f51e5e01c80551ced1e4601c80551c111dee02a80390f21141e02a80390a0d1de601c80551b111d3e01c8cde816300e402a80b08e5300e44aa41d580720752109c0550072084a31bc03900aa18da393c03900aa3b5225ac055007212d237cc05521651bde02a80392af91b8601c80552afd1b7e02a88ce8d970154747443f80aa10fa355c0391bcd19b601c8f588cd70154646466580aa537231ec0550cd90fbe02a83ee8c6b00e46fd463180aa00e446c441f80aa00e420f4155807201540aa461180723b12303c03900aa42222fdc03900aa243a2efc055007229620a9c0550072054a2d0c05522d9167e02a91628af700e402a89e88aeb00e402a86348ad300e445944ef80aa2b5a272c05511c9137e01c8fec89ab00e47d8449380aa3eea226c0392011112e01c80551fe9106e02a80391ff1105e01c8055212d101602a80391edd0f2602a866a876300e402a9060870b00e455a437d807234ea1b3c0391eb90c7e01c80551e910c0e01c88a885e700e445342e58072228216dc03911490b5601c889e85a300e402a8c68859b00e402a88d28563015401c8ea4853700e402a88ac84bb00e402a88c8810700e402a808284670154455422f80aa232a031c05500c505ce02a88c681eb015464740f180aa373a071c0391eb5030601c889c812f00e402a8db0802f20d44198097106220dc00b82e5241e530430380e324224db40b880f1079e0b6416b82cd07aa03d481c888f0182485c10540f5a9820b4412e938701ee12546d040f1906a20cc04b801729820b9407192110c0e483c44780f1032640e48138f61018103c641992ec81c720cc00b94fd002e20cc41a82e52666025ca60920f1062022407a84a501c61cdc51b8a1714621eac40e93cd15c5005e07888351066025c00b93b725d903c641a8833012e005c07893b71062222c117829b1b66249c0b980f1106a20cc04b80170c1608cc117888b276e20c414d8db3124e46d4651941b0866005428f841d011219248a3948d25ae1fa43d993db24890a6e11788351066025c00b860b046603c49db80f91062022441b8f1112ca5144354829b228e0c742cf9375020a1b6c49391b51946506c20e84331032005470e948d144e406214dc8310112222c4198835012e005c9db80f112ca5144354860b045e3c4407c88370b9e17440b98fdf124e4d1428f8423144e289453e8e1d05360134969422f906a20cc04b80170c1608cc047822e846719e46a3422f906620d404b8017276e2594a288d6726ea03c4119892701f220c40448833045e289c70e935907062d3c58b8b4c846720d4419809711164edc1f989df02e64b748d691470b9a0f6c16b82210b4203da117c83101121aa441a88371066499c9a28deb083a277c3f491ad1925043e5db8851176503c641a8833012e005c9db8d9b106202244198835021e025c00b93b728a22594354938b144a34645138707139a1f7c93482d11a6e182c2ba806f1c2a03e40788e3324c64bb471a8859064a46d432485cf0ba234142408495018e030414e8b0708aa0b6c106834d0e620df45a640f1906202244198835021e025c9db89650d5249a4305857500de4bb41d391cf1c6a0d641ab86490442173c24a808a802f20d441980970466005c087822f05aa1ecc16c82cd05ae48e4078835706ba0e9c9c7849d05e503c669b80f9106202244198cd901e20f6c4938c730bf62892078c8311066336407c808902a20ac40788926856320c44198cd91a6e02241ea841d27b619241588fef063d0ac602a8831011220cc41a92d5142621641f693eb144e274470e8d3727b619244da80f9064a0ac442381270c1e04442e8903901824e1c11a837314a60c0c1b38bd117ee490460a8591021241421b3d28d19721d9c2ef8bc886073a1c61642d584661cd411782330e6e08a416a82c9045a20cc418808906060f6c493805d19b10c0e41a8833012e08cc24e822f0e6e08a4111822d106203dc534422f802e08cc41a8833012e451c11787352422129440b831e845f005c41a8833012e451c117921110960f3a117c8351066025c8a3884b0b9d005e11988351066025c00b873706ce451c9c890d106161464038822f01de089420b82a5095a4f92117c8351066025c119801706ce451c868830b0a324e4439b830300e220c41178a69284e05ac9e2937c86cf08cc00b8737106208a411682c904460b54644899b14d1) (ReplayFast.packedGroup 6 0x3c03a800d186600c40228b3700661082022cc1d0c1e185c6388bd91f1a3102018c1c1005a003460e8075001e0cdc4188017106a3a8c07c883300622f6417e8a27145626446c8888513764edc6388c9717d900ce0e0802d183a20cc61985af01f20c94191899919da47e45f693b71df230a2018cc1d186643c46c88a2705f9003603a800f1062005c41a81c11d4603e4044800d016200c42dc860b0c1e2c8c5958a3b014100c64188017008a01d42d7808901f2003c192883503823a8c7bc80b1108e00cc0188a53020e036c897825081b7289c51289851a3226847d2871910ae216c31682db07da0fac29881728063003c4188835002e0704751804501f20c9404480750b5e3de4019800d106600c4a288ce3276e289c5e68d91096e17a2018c5af01f20c944188089210a249c06d89a3137e261451289a7143200c206dc5af106220d400b81c11d46022406d8999144a37642f440db8b5e20c400b883503823a8c07c80891a32268442d862f07be054400883d7144e107470e8d910b0100ce058800d00ea005c0e088330c922a9432785d10b9e2cac075934d182600cc81c84a5088a038414f807081630114007807501f20c944188017106a07047518089020a0dfc2d785e31f0226644cf89a3128e1d341b74047864a16bc7bc837f020a049c19180470a0a3e044cc870d0fe634644d08526808b003c03a85af1062005c41a81c11d4603e40448833182a193c8428927008a29b47054045906202240e08833182a01d43278a6b001a16e400785af002e00b441a8ea301f22cbc30780a117a24edc61081bf0f8638d477292cd0fd213f43d48a23148a531c02240a18c9e02844cc8d911a3226e4513885b190e1ca2050c3250c9e011c2d78eab2146436c43c80a1144a28ac68c89bb1e5a321c7cf8fe28143041c1928d61024203941b282cd0e0e239c16d81fb147e0d341f680da801b003c03a85af01f20c944188017005a20d40e08ea3011220dc4198c71001a02c45358c1517ca2f440238a7501421d3ca948c9f1b56460c071846f1ac23aec09080e50e0e364485190db059a28d41b282db07d607ec1a440e59372050a058cea3011203942d78d9301622f8498d8bc71b22279c6ca8a271d0a06bc2148384816316bc0b08a632a9e2f344cc8e530161058605085af1b260c9415c80470e9e348c38c870d01c60b6c75d812105990396044812714ea0c1a023c5af22ae268c4c2842b133226dc51283230285003626e81c1002e00b4638800f00ea16bc07c8325106220d47518089106e20cc0c8800d0e421d743e192b128a215bc5358ee51b5a399c0678994801b07040168831002e31c400780750b5e03e419288351d460224419800d14d630545f28c2101c629d49c5874f0066398a006c00f106e20c40448017106a06440e0802d09ba31c403a85af01f20c947518f790fe644bc71a8e39144e289451587b30f8e1f141ef83e507da26446c8898513423e944dd89270e3218bc316876102a2011c39a83d707b63c241388737092e10d41038317015600545318555001901d60078831002e00b441a81c11d4602244198c03180e01d46388bdf08b6137460587f30eba0c5c4354075802e20cc22d80171066301c9db8c050eba302a007c017001e2d9c00b8833180e20c4605845b0eba07bc602400f805a070407c8831011220cc2d780e5001e187403a81611f7e0c8c12883a10fe6183c5974161838220c400b88351d46022441b8833133236444d08a27268a338c1f991b680eb039401688311066003c30e81c10b5e005c41a8ea301f2022463880751c1626646c88ced1ac60c8203ac833106a20c40e0802d01ca005c638800f0c3a16bc75180f9011209443f98a6b182a08ec5f2874f1b2217048cd80c700ea4b741f986ce801f07040168831074e16bc00b88351d4603e4044883310d6289c6c88161186630746dc832317b22cdc1e98617001e0dda1d0c02d074e20cc0079375256e135a007d14b26f603b492d800e82c320c400b802d0112070441a8ea310d6289c6c88a250b5e03e44238f811c163c6c529825102c201d467780ed0c1e48249d64075934234646388e4710ae216c317862d0f8e1f140c084710abe018c03a416181f220c441a801703823a8c705883710664dd40b081efa56e04469db804681cb0704418802d16ea20cc5b68b69011238cc8078b711bd61d9c5128b61276e09545b1402d911603e4072832d124e00b463340e5906220d400b81c11d46022441b883311164d745138d910df23b1c4c280e507ba211c0448ea326ba289c6c88ec71766178c52980fb130a28ac4dd811103de4c6caa785e10742192c80586a116c2289c4c8868701c50e861d08c0683df194c1da81ee81cb20d45d98833177600b42c288310112070400b88372302039441a8ec71d4620cc9ae8a2b1376289c6c8899101f21c6438b870d0ec24f4c5db8d95175d1d866098cd517c6299c60289ed200e44546d581070cd9161641a8017106e20c40e08ea3011220cc2c2935c8df3222c41a8bb30de720c441a801703823a8c044883326ba289c72289851b222eec3868db917724edc5d74581aa2217a2179c2f3120108ee6038c3304760c864d28a19144e18bc3168a910df1070644787751762070400b8bb483831d843ba801701f220c40448835106e20cc452841d0382)) (q (ReplayFast.packedGroup 6 0x1c7c2e845379fae2e221b3c9b91432289c74286e910ae216c1b385370b411b2668c89a11c211a1e47e80ae8ca738ec5f546519692016c5ac4001801200041d646358a7621d2311c6230cb2195452b80f48c47297c5ef866701e9121e5ef86690cce346452f89a30c2a216219dc6690cce24d467685c3069a0d2c52881fb07d642dc0b941f9801a30345ef80d519da170c1c689350b8219a433384851a32297c8298dbb01ea282c4828d4f03f218d4241833b004a405a19dc00d199507e60068c0d17be035467685c10cd2297c3338d1920a605cc48a85c303f2002c243877f043107e606a8ced0b8219a43338d19071a24d4829817312de2454078833b069622dc0fc82d4867703541c6893519da170433385c30676268c52881fb0c46124231ac38d01aa388c46e835106520b541f580f08c471e0c10c461d981600343be8c0c8c2f07ac1cb83f30862500203eca0300fa177c5b3460f864a0bb2301c8871869174e69280eb0ba517be6198c1515b63bc200ccdbb071a280c505893f13e2346479989bb07d620043ff87ed003218d22f6c4031a7a242ca4b45c9941626ec5008ce71025006633180188b2f04843bc45858cae437200ec01d02291606787901f132a15ba1d6c3ad092115f650c8e8520a651ca2b7cf0f1a5e2b9c6db455f945626ec7108bc9062e2d820bfcb6101aa2c8a057c0af02fe056a2aecce518b212848e7453187d21012293c98d12663e22283c9991b2233b45138dab0b82121c393416d82da0f5a282c12105a108e63fd8239102913ce2ae82b12839135e5428f7a899f164c031898a89330e14377446f988a30e461f8c310e2a1fac4ec4457a72621221bbc47b0e690bf649182d08573061460c42098f6e277450c8622839f0b5448841c5819e035c44e417986061fba09ec1af070904ee44582fd28fd007e440888d111617dc15c801f02f21a2c346867b10c604f409d928b26a236cc36a92a0827b0a8496b8e73088a147441f8ab8803f17dc15c8881111a222c0e2922907f21a2c346867b003e0a8409e80e1022a0f5422b8453029104f62fb8495098a133c89e946706ee04f4279417985722204446888b2452071209dc3af027621942e785d108ba33cc24c854101c21ebca80820904f904ee1d784d711022234347868b0d1a007c431831d02f2173407084cf039e005436e926505fe520c74b813b0bdd073e08c9493039e17bc41f846e899f133c7644179863a0ebc89e80e902f2141423d88430f5e540441f946104f9141608a941689cf03ac0de44d78cf61d8c9eb945b0a3233ca1e2c4090b9221921cfd34924761dc49e041c591160bf4aa4947f075e010430681c485fb2204446888b0fa2525c39a84a5093a33cc4d584451a7a0b2434541c5809a22344458c4d1bc601cc0e284fb18c613e424f84cb002a02740ef82490bda472c66941c5838a139c2658da3105e361a0e2c1f11c5e15cc17e91c70eb5007e346868b0cf60a7c00f41bd875e29e20a6c04d0752421c1e2414b837a07140a640a5809a0e7c26b8071014a1254167824727fa052a167c281059e0a0a26bc49f0b2e13ea0e1cda7095a1b640e1814c896f192417a447d8ff20b42237c47d099e4dca208c09501221b620f0c1a108220d620a3c1e11c82051a22dc9a11331075e1c193591c3e3f0a056c0ad1ec6075a210ccf324550f76147828b0a0d0f4e34e86411d450ed64bb82cc875b018c4b843a7843614321d0c97d01e10dde79086dc86b719343c98d250c050c1e04585d085fb202c3d842b990be4d0463d4185830a2fea128c5d5094a473a11dc85f0c05086e4bf82d083df03b41d4822b06b507061698c50837f194492a41a3845633420cdc0eb0349064639985d480eb34dc03a416190824b7a0a1c0950736030c6c1412b94fe29ac3fe8a6e8223086c18e827c81f3087416340e5831e0f2206dc75f1abd02c661c8b6f07022e2a050c7bd10ad01d66458c3880d34c24686404781c621ba022c3f9178100ce3e087bf01e100c660d8bfd26921a7c02d8c0c805b246c16640179d862d54a528b8e801f0894478400d805a00345e1800d03822edc0188127001e0704418802d001a005c41a8ea301f202244198a4f176a2eec6a985af00662ec43a78161217e2d7c19080c7075a36441ac90f107be2ebc42d8617143a26ec64b4033801a003c07c803316be0c9437940338062183c01681c1002e20dc8a58cef01da04ac0d185d30336127c34b4031838220c40068835005a2f0c00780171d4603e40448833108e00cc5da8031176e193c5dd804716bd00ce0068b2080630cdc00781c11062003400b80f9011204145da8bb721b6364451386c8801f3ecc006c831002e00b441a81c11d460224419800d17e62fc45fb91f517fe003c09380311a322684128896500663b1c5758e470c5a3e343d98bf909fa2f2403487a926e6185c02685730af900ce41a800d10662fdc007812704a225949db87671791003e41a800d001e2d9441a802d106202240e08bf3002e47d44198bf71d462fec4b28f8d256e04445e4400f801a20d459381c117e6005c4198bf1001e00c467691f917ba4edc4b240319062022441a8017001a07044198bf71d4628948e1886a801f20c40448835002e00340e08bf3005a47d44198bf71d462f247c68bfa801b20c400b802d106a070475180891066) (ReplayFast.packedGroup 6 0x9fc501807d1a3224d45ce818d20a6078a0c6c4c102f60fb442d8859230e06343d987c317be0d44602820d0e76283479441e384960f4c1b586db16ce297c13f8a031412280403e8d191cb6339c63f8d8b173a352c23a87b30f521eac15385610372216c1ef83d702630a9c1508131002a144c74a89248373297c3e280f1135e257c47580f5126a130436d8b670dc6192442a83c90b72078c040918502421a7435e85a703f206e459483491012026419482d5021612cc5e541e38db62d9c16885550ff2350400a8175085a078c08085fd1651158615382a1001a30340d38a55002a2e0c2898e95124a4fb223acd19001a303437188570ac21fcc3fc87fb180e1c04333847517bd1c060068c0d0db62d9c52f80f105622954311c841170515860068c0d14be21ac436862301ea15844c4808105c6213a311c00d181a199c5ef836d86da11d4603424b801a303436d8b6714be30243db83b904fe35cc5018a09140234647a58e5b19ce414c7898e47212238141f683a105d215843338bdf0efa2f2c3248605049515860dd80f101ea0ac4498855b0efe03121d0c79b0f3a1c6c29785610742142a125cc09001a30341e986db16ce09fc3b28a031402301c6738e050d3a1c2c0f5824b08eb1dc4602877d00322f2a125cb2917be07e441f824a87a7003460686db16ce160c4468c0f110e304413f8a031412280468c8e5b19ce1c14380905307a630246b987b71e26391c3b888270efe0fb4602877d018a2f2c49890410c450f4e36d8b67111a303c4438c11001a303413f83d3140634648298a011b16339c23a885910ae0fb43be84ed179620fc00c884117e2188c7638b8313f210e43a6d18505a10f4e00683d3181909fe260827e88eb1ecc3e187a9180a15b4880873486d71b6c23a800d181a221c608888d181e107436d8b670dc6297c605876504fe280c500807d19ce31fc5ce886d10de350421887fb17060c9483a8dd706d60b343c8891b0bba268c0ff877f04851ca62198e8a8db7302c0068c0d0db613b2393c1ad03b51b6e0068c0d0efe1df45a48bcb0abb0e8c2ae460b911a303a2decd27060d14963be8bca89cb427415886de898313045a4800d1d3e3032260c47508a22e0c27284c088a300342288c0c89cb00346068387176a0104594414d808218340a6944688eb11d45b344c1801a30345e5877d181512d630481eb009a139c3fa82cf00e111d60068c0d07022e0c228cc0b0eca210460343d38eca301a1d4c3a928910ee64438c1086db00343b28c0c867f062c1f74213807e33d20dccbdf0cd208340068c0d03722bec594827f140633b449a85c3116e120425a8c050fee24fa0dcc00d181a049c4248bdf0cd2199c0068c0d14be280c5008ced1b1624fc1b682c10b86188c19f80cf11da121c8b4821308ea06e4787436d8cd2199c5008d8b140624d42dc85bd06960ca4195893f0582188c07888ed05aa11a439781b99f8206e4085433b8e320b6a185cc07055f00344fd8c0c84ff00344248c0c84f330d402d8c0684c721245008d39109a227a09ac3251092280463f8ce71f6a280c49a8d19134633fc8c3836f06da04d4593884d1f82139413241359092282c6a78a03126a0c9406a908d1b6a04d4131833a80cf006426e8bef107e09b45c98b39180204145bb80d50112311c1928e6b0e7e149c63f8d8b215a0dbc307894b21f617940dd82cd123625dc260800b08d2090c133806684e70ebc06e81448333092410f871f08a209fa00ccd6900321f443a6404f90b2284c673886b00ea39ac49f40199e3e182c00c8839240e128c9c7804f1ad244344b39191222e24ec448401980323c7c30684a3009e31646b4938f221a259c7f791912a464674139830b1d6e15e41ec8839060900660cc841d009e128c62c91911ad24e3c88689671e3e18347f7860b240e1e9439c820d0f66137441c8841224a09cc88b8071286624ec7a883d300320ee4508852484e7013c2518739098e1ca4139875a83333c7c30684a3009e31646b4938f221a259c7f791910c16481c3d28739041a1ecc26e883910820664038943312763d441e982ae8333013c6b484a3271e44344b391911e3e182c90387390616445c0cc8729113209e413b8464855f006429282af19d639ac393452597222dd45ff8b371892041436d43b99432284c70e8ce710de42b2185c19f1f5a259a0d4c69d1d46451ca2f404f907221043d28f1f0c1635a43a68d2509464e3c34585d50fa21f6c306804f0e52481c39c889901de0ee450b819914623fbc34583db03524a2c00b852506160f4c675899326851d3678f860b240e320a394d207094635a44d695230ada20ba00ccba9175a2d745d58ba517362c7c5cf8a4b00311c9e3938e6516e61e545d44727909224fc50183df1a320f54508471f843e381a37cc1cd1ed11bce2e785d1093e445c0384147809a09fcaa58249002a03840a346dda03a1fc4168416f801a1df45c740ff81fe18340b740ff81fe05be5be800d171e1df45c640ff8de620e45c4816f167a17cc02d944b17022e1458e8b830e3e28046c590db01fe1be45c28b811402362c8778a031a3246cc26e8b910dba3bc45c387b31ad11c7e0068b8f1b761d7c5ad8c5b170d05be006816f171d1be64408b7a8de7221c5bd46dd9406268468c8b85148e2e443278ef10c5a1f244ca81868d9f))) (q (q (ReplayFast.packedGroup 6 0x4e9c42b40db81b6212429b8387165d08c603893b9253e4ad4118400595220014512400d801a4172329c00d0ca502c600680b09063003493e4017801a005a1cfc00d073d00c6006803088df003423740b9801a02e202ac00d00a9027e006809e806f003401b4269801a09a240ec00d1ee100860068020902700344e3480d801a51fa400c00d1d4d189600686248ffb003497147f7801a3f6a3f7c00d27911f2600692988f6300346274793801a47da3c1c00d258d1dd600692a08ec700348d74761801a48a23afc00d24351cf60068d128e0b00345444619801a18621ddc00d07751c060068b548dff003460d46f5801a29da379c00d1131186e006861a8db7003461c46bd801a2e3a344c00d187d188e00688908c3f0034622461d801a226a305c00d17ad17d6006861e8b7700345fe4573801a33122b0c00d17d514fe0068b728a7b003459a4525801a2112282c00d186113be0068c2689db003462640b79d9a16bc05b903b137e269c31744c18b5e35da245c5d10baa17cc8874487801a47145e0405b801a016c00d8bfd0b5e00c46228e650c5911d6006954882d330cc006816888a31eac09887a8888b0a6c4f542af8ebe1dac5b582af16c1110e0068bc0885b003444943d3801a382c5fe41038b5e0ee44c2810313ba0f4a1eec05b00350f666c8836687a71e6c1ee879885fb081cab9429385fa0a4a1d6c3ad17610f26431868b05420f621dcc5af233e178a1d6c64b176d0e5e60a937117c90116a4f80890d46006c006869d008a2194ab8864286fb249c5d440898112311a1b6c5090a0622720aec68b02b90dae106900286a34f343d787ab227e15e4221431f8baa1bd42528733284501f6277832b00f90c2e1cb8c85277a4d1a01dcd41065a00ec003831e8037006c5da42af8c1a17d2107c85f041d09fe432820f8f560a8434541af86560b6a00dc2af180e20e4605827f181e003400d8c0d098221245018d191806416c1578c07003606bc6018c110d5e09fc60786db16ce003460684c11092280c68c90531402339c8118f2d14be03d410782d0835f003400d8c0d098221246018c11141626ec5008ce710d60c2c0d788210ddd0c2e006801b04fe303c60684c1109228046738c1102421b6c5b38a031a32414c6018f2d141626ec52f830b06fa03d433186e88617003400d8c0d098221245008ce718063044811850484ff114413f42f9824210e4168427f970600346068c0b06da0be40068c0d0db62d9c1578381109228046738881182238146048a0b137609fc5f8801b18061bec6c58a0319da27045ce83f914be2f7c76390c51a020c2c6028d3d0c921df4630430b870221242458a0083bb07742324307a1fe179a17cc01b04fe2204751427f855e20fc603424b876a11ca0fcc60d02b9078e2148e2c83730fcc1ae8359074608c200dc01b176905d6150868882bb14f437940cd8a7a0c1a03ec5b31345006e1dc8c0b00fa1fa40068c0d0db62d9c52f824b111a303c26081e30f861edc3e387c5180a30241a8801b019a0abc603880b10822e0c192817501ea0574685417582f60fb40388a2125ae0834880873c82bb01f44468c0f1816078c3e18c050f6e30240068c0d0982092c0fc82af180e202c4208b830852203400a81a705a21dfc3be8b491796283c6b4883f01f62f7c5f8815d04c90336125888d181e078c0fc86db16ce01f460587e90f8630143e287c714be03345ef827f1406280468c8ce7230e21b407a830b0fd221045c18429107e05d2066c06f00da1824813401b8496223460781e303f21b6c03e87e918161f0c60287b718120d443e287c70dc6297c324801b0b7218241e4903902f603340379026819b5064222401b8496223460781e303f207ac36d807d18161edc60487e906a20dac1de87c50f8e219c52f8bdf0cd203d413f8a031402339c6c5886d10d606ec066801b236a119417c81b90ae6207441f8175041f4614311401b80da006a066c00d181a302c4468c0f03c6092c0fc83af0efe2d2200dcc0b0f8a1f1c52f8bdf0cd203c442a86db16ce01f426087b718121fa41a8836b1406280449a8ce71b1621b443581bb075a0d2c2dd8bdf0db62d9c26089350696033c063834903d601f452f89a3090e083c16a826108ce1c5c0668c07003647b49be8e40875b01f43f4886d14be302c3e387c501ea258436d87b718120d441de886716ce0c945c1842d05ba06e42b9853f10824dca0fcc6db00fa302c3db8c090fd21f0c1a8836b0f8a1f1c0fc8b2900fa1b6c5b386490dfe0f4c1d68fab05424b5c1ec857922022b221d6cb29098200346068a5f17be2bec6dd8db5140616ac30e8ced1a32171c8c383ac87a719240068c0d0db62d9c1ef8adb10b507e60068c0d0db62d9c60587c3180a1f143e38a5f16520f4c5ef8afb1b76280c6768d19126a07e430e91870b564484031885512e212442e343d39816003460689750a490dae0068c0d0e521d944058c0686a3302c0068c0d16ce2e7401f8a250eca31cc3118c0684971ecc30581e39816003460686db16ce297c260877f0efa1d942768b491796301c420883f00322e0c5f88ec717be0c940f1884903d6184c0268a0f075e3944500893f01f6069c63f83ed07d60bb413141e397be3b1c5c184c1001a303452f9155026906361928fb480fb302c30586db16ce297c12588871822) (ReplayFast.packedGroup 6 0x192433d868900ea1a8c234938b145626ec41a823b0b43388430544698dfe1a8c00c8f8b0c150d1e3da87b308860d1c21fc4ef10ca09ac679436d91ca20da1a3c37d0f6a13bc345840f0a7e1ecc79f80530e010cd630580190a090cce41f803084a31a04485423da9c60bf20d8c5f309460d1c8c98a39081e38fc0378620816f02dc221410b8f761ee407840ed866e00c42dd86ff01121d84702864904a102de3da84ef047a03b405b88cf01720df4193853f073a0ccc19683350ac2049c37f86f50812540c2f5830b018e089405d846705ca210c47685bb0062042c28a867f11d5042e416864b1bfa26346c589691fba18bc0d8810a816f02dc35e83250a7e1ed4277823d074a0fcc3d9800f0176126c8df40b781da158411e87b50dfe1b6c3d98843006202dc46783dd0112210c2dd84ef07f22194324867f0d120c2c702853f04a3157c26e8316816f03b42b086ff0c9602dc4d8888102a2022403a890e816f1bfc07685610c9608f442180310b760d84093882d10561b6c37a861f107a1edc04487ad133226dc51280b71fba04847f58439087d03b611e882d0f6a13bc37f86db0dea1ecc234825101da4dec29f832506520cac35e88430b7600c42d088650c3e20f43e0864f06d916863da84ef047a11a407683f9119d094623487b509de08f42d080ed86fa02e4193839d0a7e331c07682508b430f740448469047a1bfc3d9937b0a7e0c94194832b0d7a1cf442188dd144e28946c88d190b424a0430f45a18b761ed427786ff0db61bd43d98f2d1ad200cc3058eab05a911a611e87b509de1ecc234867b0cf216849bd853f124e0c9435e45a186fa02e489a83270a7d11a611e87b509de1ecc234837d01720c9c1ce89250a7d11a6324823d105a1ed427786db0dea1ecc9bd853f064a0ca419586bd108616ec01884691362187c41e87c106db35a43c6860b00660db416a862d08b63aaa234c23d26f614fc19286bd108600c42dd8649105a1b6c0a8862f134228944678881011243cc344423d8f6a13bc48a86bd064a14fc11e8469081e233a234c91501721af4192853f0f6611a211ec9150d7a0c9429f80b90f6608f4234d1ab119d08f62b0853d122a1af43da84ef01720c9429f85a50e020fcc37f86db047a187c44080890d1211a441f88b90b7511a634483d98ed2141211ec6490ac21ed4192853f06620cbc196853d09de1bfc36d86f510a61f043df864507ba02241ec883f0a0a003411e85a10d5e1ab423490e7083a10a41eb805529c6119c73080f688d320b45138a251322274468c85c10b7e32e442d84690c6d16863df8edf1c7228ac2d089bb1d790f6619286ff0dea16ec01883d92189245648a88ce92933fbc2ea85d1127b128c42185f4926713f431f4927886219e433e91b527da01c41ea82c9053a500c07b492595963d923c6c61f105a2a741f68a13102625a43c649158f6a13bc3d9891506fa0c9c29f888101120e4c20486ff10ca01d4324840f03c215840df8cad0cfe26343518d1e922b1bfc1fc8431136221941ea8151032e07b43248881011201d448789150cfe39a40ee491587f210c41ea839307364112487c82d0d464f74435490b8cfe01c217ec3db1e120bf247ccd4105a11b4637f86a30b523de2366c6d10d9a0052478c3e301e10e261c4853c87231bd426f84d5129203c475e83911fb11ed639087b491d718fc970801a91cf3f1c4a1936b0c8523963068d4691bb1bfc36d85bb1f062366420850491a72d0c6788b52919f232c30f47b58db61a243da84ee91971b6c3db86888d9319542d486c89193369400a48c7820e0b9245bce41002922d641c88748adf1b6c28292df0e2a37c222cc69f0add0c563588458818b031418a44a98d5212a2458c431116111468d384508d3317fc0a6469780d65112310c6210d2d1a4e31086988d23188434941778c4205da322c6210d21148e31085228037191400d463f8c7e006a321c643003503de07b801a854b0a9400d451b8a36006a33cc679003519f633e801a8d031a0400d463b8c76006a0b2c165003505ae0b5801a82e305c400d467b8cf6006a28ac515003519fe33f801a8da31b4400d46c58d8a006a360c6c100351afe35f801a8cef19dc00d46758cea006a339c673003519c6338801a8a3f147c00d46cd8d9a006a288c51100351486290801a8a33146400d48b387ba188a2b7c64b0add212e013884a8def19544ae4507864e1bda22cc5af0a0d06361c0818c847310a411c407388b201ca458c39d280122be32a9220915b4bf4344453187ce14c2052c60d014915c61de93448a5715c429548aba73e187a454d28506f913c681785ba83eb18140fa431f881e0c7a210c06f0841071601381c485130a24278479799fa1e5a453d3f70a0919b618c837c805700ac33644e78c1a139a30ac0290c2915062a089c28feb18143fa42a988665252098c2a902610c4e18986f489631a34258424f849e16ea27fc2c109fd22963ea952e8da71b4c35e48a18fc2158244fd5650dfd226eac185ba9133497c30f4893a8ca0df2448d3d90c15223e96c84ee911728142b04889a5120222024c0490dfd221662a856090eb315c29f46d78dae1c02373c4970dcd2156418884f98ba3e12320c6410035191e323801a908f125c06e8ef6908b141441bc7670c1520d634488338a0a1da438045379722)) (q (ReplayFast.packedGroup 6 0xa0c2cd804d0c26367c0f58245002a046427b847907a2097a27bc017009a20c43098d9f0d7a0a0c2cd837b03d6091400a84c5049213dc04e84970da5131635e92c1096b1d945c44245809a0912141ce6b002e013441886131b3e07ac1bd8283096a0916048824d048a39445c4811525de131437344b5809a184c6cf81eb096a073401e8e50896b184c02681eb029e18dc04c81a108f2097c9b49191234911e630981eb009a20fc12484c7013a3942141c613009a07ac0a78d9f05062e2441f8de3059e13e427d8e51111a4c7437c84b50342153434983468507184c02681eb029e0a0c18e92ef087a13e414084fb00e2087c23c80dc8c6f184c3a445598d7a0e2c2ac84810d7a39ac445801710620dec960877d1122013427a84af1e1e36346c880c713721bac3b281d30da62e2477b84cb1bc61c7c4d688b68ab31af4735888b002e36ac6f4898d19da12bc6c589b71fba1ba407d858309c6224402684f50d7a39ac00b804d10620dec96086d30eca0ed438f8b888a6705ac00d438ba5820e2c275c77d11210e2e44592c10eca1dc4447838b2a5913667a08e0487171b8c0f88583002e39ac026885506f61c7c26c83b5071513662ec86e301f64854275838123661362275c5d9242a03ec77984d99fba36444dc8db70dd2192400d43b5809a125c13984628717013438f86e303e22544a9182731b5201c211dc04d0e3e254424086e31fba3c3c07d84af09ea07c411d8da500e2548c139423b8dc63d0a0d5c5330dd21bbc2488661035615620a6c4750da60e041c3875f029a2cb43b88b32841316bc88381210872423c80e83b483531da43b2870082d319c44ba40ff815a03fc00c9207025a21245008ce7076630d46179241214904b619b838b0dad03fe00c8835015b006425191910f4a03fc342823b12ce031c6b48c590e721ecc692820d222e02b409686db0a0a1a2429f85bb00621c543f58443110202249c58a27144a1c1c6c88f4b0f3213f47af834d095e20b42f0412d815a03fc11d896709461ce41068c59018e0064342812d10ea21245018935069a0c945bd883d0de504b6056919101fe08ec4b38d691a4a445c233817b09461ce410687b3271e316406380190f4a54dc3428853110221d46f988491406280450589351e96339c6a7834d1e6e20ac193832906560b6c4ac83f1056e04b461e86370f3504b60d4938a815b0064a9b84a318b202b462b838d09d502b600c87a52a6e03fc11d8967094631647f78d690f66173c34286db0a0a1a2429f853d0b761bfc38a87eb06fe110c35e8881136202244498f83144e28946a28f4b0f3213f4056801a81ff03fc78f410390ea36ec26c8b2e81ff316c07f86050c4503fe1ee80190f4a22d40b480ff0206191410485af0259191600c9537185a30bc59788490f6e280c2f78d191d9e25d2104c10301fe22d4104883d1fad0826192887722ed040e00c87a5116a54dc0b483dd0db61414344853d0b761c542d7883d0d7a0c940829079130a26641048ecc81ff22d4a9b81030a7a0dfc41e80fe820722d441e9308815b0c9c30288a709b21bd436d80030d1214f42dd86ff00621fac2d780ad0e2a040a26cc38d09b103fe07f8f1e8c6f3544621447b8a2a11eca99807086bb03dc32143478ce619dc038433382e20f5a05bc37f0a79011e34e86428007110c00188cb111a187a006c35906ba08ac1dd400380060224465949f0c3d000e3da80b70db60d1c2b0800d000614fc31b84ef066620fc3d98e590b76169c6d58047131918de37f87b30c92197c30f88650812110a001c00d068e158436d88670f6a1ecc001837d11961a2430f883f01d90a3e39b8735142e15344318691032e0f6a023cce713061e2c435400380061ed4277800d0f66232c39a84811e7e187c4338689068e158436d828f2122289c4c8804706fa1d84324854d00e23e8c34040478db61a243d987b5068e0034465861f051e13bc39b87b91a5a14fc05b80468c4320fc2dd40478db61a248488a270e0e08342b09029144a253c7f086ff0dea210435e883f0b76011c2d389f30212041c325843b0a0d108624b893b04e7079413943c790821af2147c56110ce1a242778d2d0a7e1b6c42086bd107e108c076837c808f1bfc37a85bb0062011a006c00d0217219c379400d8f661ed427780b7068e20d4310810b001a0fe443281538d0219fc79f8070801b1ed427780b7068e20d431086db0ac21414234810b0b4a14fc130800d0dfe187c0a9817d90861af20a9c7150dea054c51290e71b863c94214829b05620b444c08033230e0fb406b8a1914361c1c7f08985085e0d3c26f81f71ba9054e32f87bf0f821edc37a8ced1a3241e48c380330d9603d426a89bd02a6439c6e18f2508520b420a9c23f0dea289c51589d1137632e43c384e309c2171c37486f101aa1abc428410b8f6a13bc05b8347106a188400685050ac21b6c1be86370d7a110c467871518e62894864894f144e26147f08e1d08461bfc37a86890f761ee42108ebf078e0a3c14884d505b6042c0a9866102fa1912210c4230f660f7c43286810cfe01c41148421050e0f340c0810b11f613542f3823f1c85191635685890dd918de05b83470db61584282884308d1188636d85050da21582234c5bb00624e321a3c347119d0a4e1748292868f110c3da84ef0dfe1ecc1a383f910ca) (ReplayFast.packedGroup 6 0x221c37f883b05bd046e026811a85bf187c1ee8ef1143a26ec50c8d911322193c04e853f06fe14f419287210b76402c2d7860b1aee54dc22c888a80b31ecc41880591102221c04e88b50702187c34483dd0dfe3bc450e89bb05be193c305900b0b760bee41f86ca85bf027445a838106fe14f4192883107ba1c8400b9537111620e432585a9009a3bc450e89bb1436396c50c8d911322025428282fb1aee0c2422c87410b76160c264860109f1016639087b3013a005c418837b11120164371838b0d1214fc192837f0a7a0b7c30595371116132c3e88d25016201d40f2885f061a16ec0188ded0b4e27cc18b8a27144a10ec07d81070cba26447f08ef70056427a186c04d012a20fc26486010a0a0bec66984f91b4e0c244b185830ada209c320865313dd0b7e02c86e305be1f4431142df80b20e2c04e853f06fe1b8c444801710620dec05880750c461a242c8853d0dea155404a80930f66098469287db081a05ec0f286370dda21b45138a291456364472d89bb104e1d9c184850508ca217c22780450a0620a438e883f0b76126487e88790dde178c186885105be041c297877a893316ec43c84988a0718dc0bd86f50b3213f43cd82b305be19ac28185328ddb1f6c3d984230ab20df4184885f104e011444a4637885e3d2c51489ef2122209c18485588b331c243cc85591e960c244f7882687174b041c584ea89971b8c311438b8b3205ec960809d070e0e047358059111215543d98831002e139c445838b0fa22dd432f8de51426287467389bb230a3c9443a8385107e3bcc375438b80b239ac4188599002e139c445804d03ca4b0404e838111120dec058876516da132c41f871f16ca27cc1c580fb108e13d22ccd2c1013a0e04735801710621d945b6877d112201344a884631b4a01c202cc09d002e0164735838125822da42cc86371a3a02b4275463780d603ac8ed459986f620c400b809d00b20e045b48e6b03d64b042cc80b11a3a13ac2cdc04d0b36184c6698da71e2d1666445809d00b20e044188b69111a2dd4735888925821e2492786370dda01c49618599013213aa376ce6b002e20c44a884ea80b3222404e801710620dec344853f0dfe0dfc29e81eb00b2349468e861f016201d437685050de2222c31b86f900e24b0c2cc8099106d1be638a87b300de0c742ac93db0e12192432a89328de3141468e8689015a20da376c8891a3a01d40588d250c3e20c404e853f06fe14f40f583250d121ecc00b837b0dda01bc18e95410ab208d4124886d27b6289c51286491c3a34641b98f1307da1bf404e853f0dea222444586670d8e1882376cd1d0162349430f8831013a14fc1bf853d03d61a244448071258616642a2854f04ea222c31b870b0bfa1b4634485bb04ee18fa363c5a7064a041c1b2886d144e28947f08d1908760b54342d05301e119162d383251c0a3c2c5138a250cd236447f08d1908763f748298107113909de35882768c6f1a7436082778caa3c2a13ac6090b9d016637f8831013a14fc1bf853d03d61a2444480930f66005c1bd806d00d61914184888d0fca187c36385bb00b239443048613013e222c30582750a0a202c342836507a21ac487186c9133109d637a93190cca19dc360851f0c6d0166026827704ea182c02c86cb8ece141202cc80b0eb6225c02c46c790621bfc446861f013a14fc1bf853d03d60c9444485550bfa1b1c41f85050fe61b2c214842b07a208dc44585a922be195450c8d7713221c6438b901f00a91b2e43693db1452192472d870b0b06209a322c831111a01b403586890f661f9430f837b10620274036853f06fe14f40f588890ab2005c32286858b7601ac34246938a3e18fa342c09d0a7e0dfc29e83d1112e16144454645812a20fc17d88448c6f19040b5837c8ab310742118465236a0df204ec09d171914de038816f82d6190a04ec09d02de22421e8c34704bf147c360863e846f409c0758236848b0fd41fb9026827b146431f409d8a6e1af4735809d002e0f445c4883f2366226c12283df25822e1412f888909ba2d6c1c688310e42254400c888b098a2e448eb8d151c7238c418b8d010ff61fe409e44c5881a24ea1e8c6bd0eca4b02122c8310d7a39ac12281e503be005c026837b0a6e2544231807107a2131200ed1a500390916122825f0d7a39ac04e8017106214dc4a8893b0c4514de35e847985064b02122c6d30d7a39ac4188017258201341bd8ca708f212d435e8e6b1062005c273888b258202745c2825f111201341bd883f0e3e226c1c589ad01ba09cc12280fb1c8227cc00a80b123da13de28f87a888f31af47358017258201341bd87b30eca2e2438f86bd1cd602745c28831002e139c026883f113646cc9ff838b135a0374139824501f648542f181a513321a0468c853687a3378c46442838ee2223a12fc6bd25821d9441c8b88848b02745c2801706f6334c30686011116226c8d9864b0ab10276418809d110e2e4a04ec6bd0506166c00b804d1062184c6cf837b048a027408c8ddb0029027612286bd002e20c41bd82830b3a184c02681eb029e367c44d809d04be4da43738281043e02fa12fc04d0c26367c0f58e51039a485407d814f0eb60b3c3f480711f020684321409d802e0134309837b106207ac72886bd25820a043698765043e2e24263809c848b005c418837b0d7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260c41c870d0a090246344883f0eba1412030c01701d200f4418837b00c2223404887b080cb1c343f98f7680c320c400b809d007a223c074888900c21a241bd84ed107e066400b803d09da20fc01885bb0dfe222404e853f064a223c418837b017a33b44d1881d0e4631ec03281e509ce222c6d585c30c92031c77b9215034906662dd804d0b4e16bc2b0867b09ce18342e78c7b03860d5431f40bd933228947028d610db60d9463d900709ce1582030c6ff009a137429f83250d121bd43d9837b0c3e1f7c3d8883f0b7600c405e8dad0ac218341268a2510d6365c6b087e906fa10746a58061050a0c743f3854b033109366d689cb1a32268c49c885922ce3cb42d88063068225c42478730817b00c42dd875d0dfe137419286f506f620a438887130e4609346768d1923be436449c885710b2459c796856102e619241a1860d05b6070c321810702a202f2126c829133228944fc8f251ac239b4166836503a325dc7fd85e88333153c27d40e9807a11e2048c83f009a07ac3098a0f1ca252240e680911f5a520ca6340918e1601cc2ce94830fcd01660b590bb034a0374290801a807b005c04e803d070222d45bb809101d2403c96088311cd6347402c837b033213ac0e3c04d0c26378c38f882f002a26b472082728333005c4188e6b03ca0dec08c80bf809a334c230871f017e131c373411989d64b02074c091013a00f41c088b52019024600b8091111603a408c80ad112103a6048888b007a39ac00b88311a3a4b0427384ea8123027401e8381002e22d45bb8e6b00b21ecc418837b0b7202443e98d1d0fa24b040f28b750efa2244026808716ca03a420e836508463e045ae91b5194e0656199801481d32d9402688b516ee4f6c2c286490cbe2da43098a0f1ca248540e686428123027401e8381148622d45bb87b3016203a404892c1105620b41b1832f066242443848a271b221d943be8b6d139220fc2f28b6481d304640748890823300f43be92c081d3027401e8381258203a444d883f0eca2db2074c03d1062005c7358951009a02741c088b516ee0d9405892c113e62da4309843d111a1f92048c017013a00f41c088b501622ddc735805910620dec9609091144e264470e8d910efa2244026809110521c545b68de30e3e005440d81df01d203ec7208373098e1c0a074c83f16ca283c77b8b690602031c11d85c2812302741c089850b4e226c41f8874810f1804026838b0232053c00a801d033e329a01ec2df010e188c043861f05be1a24444809d0a7e0dfc29e80590f66005c418837b03d600f400a831b01d228940ca8465083a42440488d1d0db506561bd88310f6614fc04382df0c3e02741bf853d03d6016401e8015002e0c6c0748a250d12222416c819506fa10642118090832b0b7c04388890f66187c1ef8859143a284c50c8fad06f620c429f809d06fe14f40f58059007a005400b831b01d2289416e8689064a0fdc8da8d1d0a96151405890911c0a0d94215869d0e1618242fe809f111616ec69c89851fc209dc38e864100aa054406788d481d3346401f885906fa0f7c2198464812321bc436869d0fd21fcc282883f1bc609342dd804d0eb61ac485786770c7d00f604e853f06fe14f441881eb010e187c16f868911120c9402c87b3002e09840d38199007a0f7c42c8a191426387467380910fa634748da819506fa108c3e5886f213a3edc6a0869d059a074448d80fb21fe0dca048c2df010e22243d9861f007a0f7c42c8a1319ce0b647d6809d0a7e0dfc29e883103d61a2405887e51c0a152c2a2869d0e1618242fe86d1111500f64188017013a016429f837f0a7a0b7c4448689010e187c0cc81eb0f660deca41803d1a3a01c405892c30a96153c0488a251a321e4c199915f04ea1582048cfc31c0a0df434e83330e1643cc2fe85ba807b20c41bd809d0a7e0dfc29e81eb002e016416f88890d12021c30f819901221ecc0ec8a25038e17f401e811923c203a20e3c5bb038e31cc88382b386660df20ecc09d0a7e0dfc29e883103d6346401f885706fa19240b183330336457c44541c782f6069c37a87fb0ff20b440e38a251a3200fc829885706fa03d432c8332838f16ec0e3842306fa058c1eb41c790de437434e867702ca190a0ccc1a7064a1ecc20e872906fa00fc1f2914f23fa1f2c5128ee7143242446a0909d1f6e1c1c36d825d05a2141468e8901124620fc0bd858b0b760d3c3588fce810f20c444687d105be016416a8305083a2224418809d0a7e0dfc29e8d2503ca01d420686890f661bfc417886d144e28945148a2b1b22253c72d89bb0332182c2c888270ece141442f883f0dfe20c4394837d013a14fc1bf853d064a1bd42dd803121fa1bbc0e380870db21d6c25790af1e3218fa0e3c41d106207940bd81a7038e07640cd8903120a222c47d8493200e36dc15985e68333107404e853f06fe14f4192801710620dec02680ad194e222c00a81190b7600c42d3856f0332010a16ac2df11121f440588831013a14fc1bf853d1a4a079403a840d0d120c9437a80590e42005c130837b111a119437f885f06120c6c00a84c90b22182c056888b008a289c5128d911fc204642dd8469200e169c3c2810708760b544ea411982320e2a022cfc310d601141be44c98f66209c37689368717180423042df906222043d986891062) (ReplayFast.packedGroup 6 0x16a4348806503ca06842828ef7107e03ec2dd831521b510fe418827319e6037400b80b7007a01fc44686ff09ba1a2429f8127013a0dec39089512a6e2204038888b111205ec0f288650c921a040d086a319a63bdc30080fb0b76436c18b8d9102324e5a1c5c09d01ba14fc19280b1103a13621c0d461289d0bbe300804d161e0e2a139c06f00da01fc49d883104e601bc00b80b7007a01fc026837b1c56117443242739062220444480dd007a01fc44686ff0d12027429f83250c921a3433f85490a9a222c2d486a304e61414032873509dd09ce06e86ff0d46222c05b8017009a00f441f873509ea16ec44784af062a3c3a03fc0dd106201fc1c0827283930a0c28c8f4f003618fc0e482ee8703037403f803d0702158422486890c1620c43b9843e889301fc06e83810ac21a2401e80170d163cfc40043818892222406e868900fe182c01e809d002e11ec1c086810cfe01c43b98f3f09dd11f615092d70e5218ec9d8447b8d4616a43258e21137226dc4da89911342339c2df862d1c0a21ac15784890906158c76943818702112403f803d002e20c423d807f0b72112444480dd0d121b8c305803d013a02c403a877309de1cd4022876110ca4a8c512837d07be462400d447b8b721b8c3b082830b462194679840b0a32154c7a78541240a12aa23cc6610cba0fc4119895a88d30a9c40887aa80ff01fc224c839070303743e442758c161dcc344407f81ba00f405b80171112188c03f87e904ea01d21aac4230f9509d6406809f8f521cd495183651e7e3eaa03fc6231112037430f860b0d1214fc37a803d016e027400b883106f601fc324880d013e0d9444586690caa199c07a835508d209d44364355802e02dc01e83651116037430f853f0dea0274418837b144a28ac01f837d06e60d54058869d0d7e16ec363899c84eb187c32a86690d121bd4130841d084610a4215837d04ea1a744358a251452346472d8cfb0cd60dcc001882686cb18242e88f3f110509d632481eb0dea11e41aa86550cb6158407a82d10c1209d42aa907f0e150d561aa8f870c7d027e3b3850503d6187c1bd90530f8e286450d8a131b22396c673886b10da31cc34e841d06ca0df404f8827061210642ac8465070201b4224409f8b06138c385809f0bfa17942dd447983d614a433391b50ac2520c44b4469a30a21ac2b4886c80ff188c06e860b0d1201fc40080dd0c3e222434484690ece209428283811c6911a62c6858701ba027429f861f27de0df405b88310dc600f400b837b06e602c40018e471e164f6c50c8a1b06ca10a42158d91085e0a6c318898109c612cc2f2850b08c320a43cc407f81ba027429f861f11124fbc1be80b71062188c0f5860b0d1200f400b837b0ece20343b9850500fe02c40018e471e164f6c50d869d083a396c413830908ca15641fb8419070219cc224c63f08f60d7220cc21f049209f203fc5050c3e4fbc1be83250dea1e241b9838110d6204c71a8a27144a0fac1f687c5134208cc031890100fd105610f83d18492513203fc9810a0a0e0441f85bb0b5e18b4317898508ee1434495807f0763001c0ad43818d62188205ac0b50c650dfe18e83f5054252821b9c1eb06ce1ca41b983f529050dce0f5834705fe14648da805900e10bfe17f80150d8a18fa1b3c51f0d2e0f420b6cfaf234e1ea428f85210a321ca400a91b502d90c063fd847c855f4614792847d10d504668c28f2510d61fe41c240dd81ba0462141c80b09ed08ee15787a881bb02741c08017060202dc418837b01ba2da418d875e81bb0c0496080dd1116006414140dd813a0e0405b8017060220fc5b28ef310624b0445a8b7701ba2dd4521812706f6169c32f87710e9e0d9c4478dab1b2208ea1b1c04d107e184ca448e50863707ac30980be81c313846d540dd813a0e045b880e107be00f4432831b013a0e044188017016e00f406e888a8603285404e42af8a3201c20dace51039a072c3fa807100e6520a0acc1b505a21e440ac862b089a2612070c301002e02741c0803d016e11e471e8eaf01c20abc5b6801911221df45b843559c7a3abc1ae431b8d1e0d52180c017013a0e0401e80b71062222c960831b16ea03763be8891060202dc00b804d013a0e0445a8b77007a20c41bd88750ebe0d5441f89510e3e13140f28b650e6a125c1da80dd01f648547c0868103490c0645a8b77201e20fc5b2875f104222344a884c50e6a2da41808865090219249d786e886ab4b0404e8381016e005c418877d0ebe22444a8893a865f19fc3b0431b813a0e0418d832f16d10cc667383391d760b42197c0b7106207ac00b809d07024b041bd877d1122184c43a80bf0ebd00760f5861319a6283c00e859b010d0c6e00b809d07024b0444580b710620dec371865f0ee2216c4478a19132236443be889110ea20fc5b283010476436201ec03d016d0c16214842b07610b7e26085ba816f027473580b70a7d0b56084810700a909ce44686fe83331ac42d787890c3e1a2442b8e351aee3b9450987e90ff61fe438884fd19ce291475d8529074d018630f860b0d121bfc0188414807b00f4030880c81d3235c17240918b5e192c7ee85c101f61122030c83100c222040748831007a018444386ff07ba027429f83250d12223c30f80230122284a05ec5bb00b600c42c08dac81230f7404885bb0b5e)) (q (ReplayFast.packedGroup 6 0x3afa0e5c3dd0dfe1a24044867f0a0a3e0c70285bb0d3a18fc2a2876106fa3f0c0be41c38a0a1a24346836c83831bfc77080888327064c34688e5101906d6037806d28b631ec1fc81c8832b1a240448ded144e261419283c683271f6c135414b91020222085cd0f0cf6042c0a58cf310de21b46b0869d0c7e146496f883f02c9052e0a5886e83031254a91414f8cf62194a2d87d702d614cc2bb87291f29052e687867b0d3a1aa431f86430296053c0b2883f27d5059615c909117f1053e33d945b1a7a064c80885d4829719ec43286430c7e052ca2d8d3d0fb2147c29087a302ca064c15283cf002a175424584e924ce094c3ad414b89fa4fac00c883f244a0ae45548bf8823303bc6968c59094a1274038808b04920702073c5a90c96395206ed1c1011502dea8088eb06bd02c628c87ae813b0dec0468cc70e020e0c29e409188a231d2040c3f3050601fe7d787290329010e3588004807b14843d44037807e393a00bc0dd0086022441d803706f620c400b80b700fe03740218089007a221c37f83dd0c3e222c32a86890a7e1bd409385bb0062016c85f834310b638c468c81d31332024202dc98d19da26446c589b70af900f606e8043011201fc05b88310c1a3c7c44380dd008602241ee80370c3e1bfc344809d0a7e0c9401e888f0f86008c509896900ca0f7430f86ff0c9e0b7c02d881d0e1a13f407385048087037401b861f00fe137404e853f064a1bd405b801710620dec040800300ea046444787b1103a20fc2dd80430ac201cc37f8deb049a2892039c60d09ce20fc02681eb036a283a021c0dd016e005c03f803702321ec441f85bb0102207400180b10c3e1a24026809d0a7e0c94418837b008609dc6d689850dfe28640f5861306c61e4c72880730665046606e808100ea000c05880370c3e1a2405b801700fe013404e853f064a20c41bd8951015a222c0a58f0b1c0a197c32a8a250dfe34640f58613087a04643c98e5100e246d421a81d882972544026853f0dea052c2dd803104ee169c0f58613087a0c6c6698e5100e21414a44819f0cca0aca0a5c4dd0a7e0c9437a883f0c0214140a586ff03d6334c04381a105dd052e38a915d0cbe1abc3568a1927b635dc2cf89d10852092c65c411983d60d1c043c30d010d020606e80370c3e02dc00b807f009a00f4418837b01021a7408c8649029635a4445865f0caa1bfc1b981eb0c26283c93986428297046432480810d3a037405b801700fe20c43d8883f0b7600c43588a0f242a190a08cc0810d3a037401b861f0d1201fc29f86f5016e027400b826110620dec08c888f0f621f0c41f88570b7600c450986b10d721aec0f58613141e339c66980fb242a461406382d1059a246c0a585610ce2190a0a5c8fd10ae286470e87071322284c19285a71aee171422692bb0e562334721834f0302057a08cc081006e01fc06e803d016e027400b883106f635a44458119107e0c6c01841198e42187c344886709ba14fc37a837b0a0a1fcc9f7837d0232188c6b48951009a07ac309843d06e601c4897859b010e16ea08cc325144e28944e88d1920a6461c67d885b01e205cc1a1897312de053c239882909aa08fc3a940818f12037401b861f0d12219c03f84dd013a14fc19286f5007a02dc00b883106f604642ec883f0c021ec428287211e3e1fcc445886b144e28944c889d11a3200fc829918719f603c40b988fb124225cc4be896f02961bfc32f881306860d040a788290b56135411f82030ea60a5c04084be829f26444c2948f0b89052e1be89a10f120dcc2d486551f4a1bdc2e0411981ba00dc30f8689016e005c03f804d013a20c41bd85bb023207ac3098a0f1ca2072c0e6814b0c921c2c2ce814f111e1ec43e18073290601c427381d91116289432a8a9100b20df20a7c07f016e184c06e80370c3e1a2429f86f5007a027400b883106f60c6c78f85051116169c32a866506e60df20a5c07f016e04643098017009a0dec41881eb1ca2037401b861f0d12219c29f803d013a052c3e184ef06363c7c28292f711161fcc9f7886b06fa289436483728297046406e85bb006e187c344807f013a14fc192803d016e005c418837b10ae38d450987e90fe6339c2828a9106360df4447819902d9046606e85bb006e187c34480b7002e01fc026809d0a7e0c9401e883106f61bfc08c860d2a6e223c3d887c31bc6070c0a58857033238d450987e919ce05b4548837c8297192432782830c86052c00a411981ba1bfc2dd80370c3e1a2429f80b7024e027444585a70cbe1d3c2e09529068638c442d8d210231010e2d380650b7500de418803d04e633cc43280b7002e01fc41880370d160c7402182c929f1010e4188017016e01fc446803709ce10fc447827301ba0dec02181df029e1c3440e907d1dd214120a7c0dd1062223437f80371102222433d86a30c9210fc344809d0a7e0c9403285bb0b5e455c4c2838b11c210744d2837d1c320f22032c83f09d9010e306804d029e17346d1403790622204444888b087e223c418827301ba005c05b807f111a1a2404e853f064a0dec032843f006e20fc06e87b0806f20c400b82730d0201c418e8867087e33cc05b803d00fe223402680dd0d120dec2dd80310b4e0e2ca1a8043006e0e0418ad26108f9010e0268de30506519c00a80432925019632486ff0d46) (ReplayFast.packedGroup 6 0x408c0da87e919e62194a2d87d90376004c58e8b81061a07cc12483431df612bc2808796861b0a9488b8495155a505a009c8491402362c63f89c1257a004c5cd415d8be620fc2e893451fde011a0a6c02f101a0574139830d029a264a0b7c03d02de0f14292430d807a05bc1398297049621a49a283c50d1a023a0b7c03d0962023a0aec02f04e6005c032807c829f4d0c35183b680fb21245008d8b19ce0a5c125886920ce11a4369402f807a00bc4f2868b078a13b2017c80d04e600f400b814f00fa19ec3b0802f0ebe21245008d8b18fe339c0ae8b8d17f62ccc15c810523422b1c9c5886b046a12bc840415d90922804673830d2b0101f61398017109228046738a03077a1374032829704961d7c1b4807d0ec500be2f9802f0ba1053e01e83f902ba19ec0a7816f28b50576139801710922804673880d02ba0a5c12587e9083a13b4260c03d07f2352c107945b22120f5c098818102cd057601e83f904e617cc0ae885f025620fc3519564897f2e3460c8ba70957108c085446993820b7a1ffcb8d057227045d343b79a522e7a1d6d3f30dad0ea63be876510922f443a88102874f00f41ccc4091bf10c6e1d7831a86eb2d447e18b3c85e3241c01e426597d22f741cc9107144e35143be8849178e1dfc5a288410aba005a103cb8d16e230bc1928ef880a7014c2288eb2836f2fec3588be9040e437c1ba826505e2159c0db840087173814516869d12650d7e2d48f38861b3814848869d083a18fc9f4952a81e70bcc1868df71402339c07993430d622fe2079c7ed01e50bce5c68dff05e503ce7e180f2861b2eb45d28b7917364af43f68f8085e7310c5c68ba708460c32139c88d007b00f422140d999da02bc80f82f2807b317c1d3873f01b200f442a82730e420f744248a031402282c6768d8b13760e2c2d4883f176e2efc0ec8bb286770c440d6c6a5035a1baa188c8ed05a2043430742c99f4a0cec4d141d98c961a842df869f21de402c39783b7161507160e287250699036606c8442821f2f943b68b4481b300f441e93a5021e0d1401e83dd071616a49d2810f0fa20cdc1de83ff235611a4164831118a6525c324880f002a21241128db50f5214742898a030156031c27e8071134200340bd812701b2238c47d8e12821f043c41d803c821f12ac01e83dd071616a49d2887f06be2ef45bd8b95021e2ecc5dd8715065a377498f916916422ebc1d481d886bf0eb4255838b06be4e9401e83dd07fe314c8e68849018e280c86189a104560bf40a88d7d11ed12ae41c803c875b0e9c5db435f807a0e9c1ee835f07590e9e43f803c851b1a8c2d48a031402282c2e48ced1342339c2bd89bb076e16fc3168121051a11ac1d34495891e190c34080708927137c16843b78cba0eda057c5a919da02ba0d7c1af134502be4d085c1015e02ca01ec03d0de5123e33f813c86270c4c52144499a5e296a1a8c2a106a1100e9568bac879305c43628642807b00f42214391974601745b6437797ca2db43c78b2e85974b7c685403d98be20fc01e844284b714d4267420795322fea01ec84f04e600f40bac017090e539c0ec403d807a110a04ac59d0942112201ecbc5132605d4139825b0fa24d7c55087e90d3a1ea43d5803d292e3d141bb80a9012a148a01ec7d10f5619d41e482cb007a081ca4b417584b609cc3e8817507221cd4a4b84a1080617b450b835084b709cc1c88bc51fca2ef45df8bb31092280467390f326be424420e838104b5122e3f8901d0dba0b341728977020e3fec2f244898a7218f212dc25b0791120e404844c88e72e9c5398b8d25b60cb483a859f134511460ff824286db15842dd85a706d9112628c855282eb0ffc8d5817506a111160b58070887f1b1400a403d8fa200f411d82a50c8510f635d810904c908ee63d823a8803111440343c98cea21921c8ce3708850e2e1af8bb087033494430837b82d60f5a1b6d1510a790d8ea1f94e314810d7e22182731c6e006462f427f894618342e941af865206ba0ddc521030104ae43587e904fd01f617888691b16339c4d085af1e3606ec69c82cd12ee0024847873f0e96492c095891300f9002600484710ae90d3e28b87a8868709243ad428b8bea3fbc14585ce868305ac14585d50b9e03ac2fa419f9fde0f6a017c5cf093e00bc7f7819e863f05ac69241cb863e43748dd419f8806072c538886482bb1744017cfef0682067c200802f02b90d06a2d90bb00d60572199d2610a450c7e62190dd17f50c366128ba7186e2ccc5c68bfb065a1c3c57f426b84d6174216fcb1f06462e6a164c311101e39ca159c993052f441c43586a317e50a2e00d8fc70c8509ce9d2844284d723ac47385ce84a720341ca88d2849b31b418f424b9a1e43745f942038bea17420ecd393088502761b080170812027443241bb8376462a0e6c7351e7e1294345925683971f8c038868b0ba2067c43241c38d7a0df405c8df4812f223437f80970d46072a04bc6ff0a0a1e2496f81c30ac2000c37a886b144a26847a5869b050e072c2d4864b012e18bc1be815107f20f6a0e5c67f039614fc20481d910c9072e33f86890a0a1e2400183dd0112072c5128f4b150213f400d81510c7e1a7496f869b145626ec51387070dfe070c2b087150a5207341be876103b31f6c27641cd929e1bd414582911eaa014c1c884d511e2))) (q (q (ReplayFast.packedGroup 6 0x66c0ae8ac304e6264c1e7c5b51b79092e0ae8013036b0064469419b8276004a0aec013007a0e6413080130e4209cc429801703360c4c0ae81b51092280c5008ced126a3d2c673824b08d21a8c35486af0d5a46cc7798bf9164e2f740b284291f861fb406a8101211a0ac414d82bf1222260423c82190b8e1c740fb85db0f41092e00b8849140624d46768313170a2cac1b48b6917e64cac5f082b301aa04048468dfd204a0afc24441b582ba09cc0cd8017002602b44248a0119ce06d2103c013015a09cc01e81cd0fba34943ed910d079e0d0464c824a82bb09cc0cd8017002605744248a0314022684673813b0fa200f479f820701b60944967835b898a34f2103c7d1007a1a8c14b835f0fd21ea47a284fd19e618b43248d3c82771f4401e8d690275066e00b80130336081c41f92df06b621245008ce70b6a11a434e84730eca2e246398ba288e70c7c239822904a111ce18f885f0e6d0c7e01e83f90c860c7c4324469802e212450589bb140231fc6738a03126a11a401e435b907e004c1ad94ee88d34d0c54a84ab04e1083e7029452840f09cc5b48b85064a2cac0cd8c17002e004c1038be1109232bc5018a0119da24d46738e23076e4244106841d0e6e1ce424085c30b520e02103c01304e60d6c0fcc77d1799066e00b801302ba20fc0fc8849140624d40cd8765110a525c5c48b2f01aa08346b7419b9402339c5ad8b63201e31cc0cd41f9807a0d6c09d419b87b6036c5ae415d802609cc5c28b2b16d232743e8803d039a525c4eb8be08027004c276413180822032094c03d0862442200fc03d086226c479a9109054e04c40b8816b002a31ec03887a90afe123a009c841007a004c094815d003e09cc00b81f907fd0576009803d02521dc45c3801f174209cc00b8765184220fc91289c08257057433d85f704d5007e009803d0256309400f80351d51007e0958c25003e30dc3878b8d007a0fe4009801716e20c940cd8be922d22fec0fcc83f1969066e5b88475186e09cc60c8c25007a0ebc0cd867b10ca07e42a787770fc62f5418e82d715e507e633d803d1f42173c089c11317f5066e1928c250e1e13b441f8bfb109216bc81b401f802600f4094812b184a004c06d80170f1209cc60c803d0336007c5f4864b051a21220cdcb71002e2e345fd82b3109216bc5018a01040e339c63f86fb1a721cfc0c68400825700f4009812902561dc400b8c2304e621245008ce71c0a489441f84b0825711d43b88b870026066c00b812a8337004c094803c825709cc06d8c13077a00f4095827107b62122095c273182600f400f8bf5056621243b287e90ff61fe45008a0b19ce362c37d89bb0d461b0c01e83f9024e007c095820f18f61f640bd81e50336059c0fc838508ce35fc1048bc8825300d4094441b8d9a0c521edca0119ce280c35180ae8027004c23a40af8c963c9415788fd015d0c362d4864b014505be01e83f9005e1a0433f807105423cd41ed845326c504fe33d802e80ef1acc3bc401384e60c340098e291402339c9a1807705720476a03807d907e4b7a03bc013061a38a45008ce70ee22bba009c30d04e6004c03e8077184a2e345f48b3318320ae45d38423070e1ab441f8849185e280c500870d19ce31fc239407780fa0c3409f8273002637dc5008ce71b160474032814d236601dc7db87e902de4902183cfb71d663dec1968423060d047635186b1170a2e7c5f98fb7107e305203ec30d00fa2e345998ba7070e270203ec273002604a409f830d00fa37dc5008ce708d2362c673814d00ee15c43f4816e80fb228403e811d1bee37fc369411d940628045058ced19ce362c4dd906708d2192c30d811d192e2e0203ec8491402339c03e430d807a04fc1d18273002609c40f98d9d018e538c63a841d01b616a418686a30d622fcc1cfc83f2ac90c3601e886f144e13b44c89563078904fe1398013002e0c4c4248a031402339c63f830d027e4d0c1db8aef0d5e1ab43f08771092504fe186801304e6005c4248a0b1376280463f8ce7140624d4676803d077a09c409f841b00ca0e7a249c935002e30945c68c3716e22ccc387832501aa268c0c690f9092512c63b28c2088370c4c00b84ab184a2e3461b8b7116660c9443880d50f1e41b47118ebd10d60afc3ff841a89570c4c00b88531c0a2e2c5988b6f064a21c43c78e231d7a0afc0eac47903a90c360098273002e21245008d8b19ce04a426e830d027e01947b9814d213a01dc79190230fe60b344bb839f002e21245008d8b19ce280c676811d16fe2d6c58e8b8127fe247c397908e892b0afc23c407d80fa11a641f9344861b1e240098273007a0ef4138830d01b50c56349864302e20052186c017109228046738a03027e192c35185c9051a02bc43588fd060107ce01e8409136608f46ce41b58efa1a520b7c03d074610241e2868125e208ea0a6d33b252504766c58ce715224a4a053c63f0c86047405340db805e00f4340867f18f601c41508314805f00f41fc886528b614cc28f87a70e524422009c03d101a00bc0a6867b002609ac2f9815d144e35140b783c501b505be00b884882bb09cc9a183b7236612ac99d4013829a19ec017880d04e605bc00b88491402339c25f815d00261dc4912401384e619ec0b7801710922804673815d097e362c6e5803d20ce4d14435812110de) (ReplayFast.packedGroup 6 0x474026883f1092099450088d119ce38145fc416f802e050c1398369073e0aca0a1c01f00261f440a1814f908253bc0a6c03d12a2013475787350842125c9fe414380261f4401e801f075e02a400b8143029a25440268eaf0e6a131449d8421092e34f40f28e41022a1924653835f002a21249308a0101460aaa0a6c1430d46005c00987d1015221245008ce710d61fa47c74143802e004c3e880a9003e09cc01e8be100fa25440268eaf0e6a13142108481092e34f408a864905ea2fca054c143007a007c05482731832044c3518013027602b46648017171a21244e08a01174e339c2da883f040d044e2fb8112815302a40a1c01f0026234c00c827f094609a2087c273009102a600980a9020704ec08740a9802e02a43518013027602b408e40c38efa4012054c013027602b403ec27303f1007e0098273007a01f400f8c19015210242f58393045a00840618251049a21044218d3d185e061492c8f79186d030e00f8b33002600f403e80a90c722d4c1c79503018e09cc60c91cd049a2fa2054c01f00fa004c05480c302864d42061c01f020602a41398b3316e236ec5008ce700fa004c058816110d6210c15c40a984e6007c60c8b3316e236ec5008ce7140633b403e80130d4647e44358be90276058200fc07d002609cc01e814d003e18e4a8185eb0726538c112822d0152094442088430036190c2bb84ad0822030c12c40a980fa00f40a6801f2a06538c4d880130bd608b411280c7072618e413980a900921a8c0a7886b0efe289c5a2899122dd053e3f6811f8efe2d42054c03d08121f4469e8f4f03c2150c348401f84e601f4009801f01520eb46d988491402339c08f814f02c64d3c702866d107e4cea0b1c03d136204a40b581711a4a1d84128863b05320a7400a80f709863d1a0a7c0a911a5050e01e89b1025205ac50b8d250e6d047e139814d01520eb44248a011b6600f425c83f900921dfc1868b448153007c139814d00fa004c0b0814f108202a444f88750cda0c9c442811f071a36ec3c782cb140628041f083e3077e109c21289351e96339c7118cdd2046112c20281fb0eca3f4c616411f8eca2cba054c03d07360fe421889b1025207b40a19483055a24ec12381631086047c87b401f84e6053403e80130152007c05881659b6612e2058c01f007a0e6c42080b1292e08a40aec25106b502c63e88051016234f40a0c2510d0219fc7e692a3094e1ea49b992f70afe217432340b1807a33cc205845d016214640a0950104f502a600987d104e6053405483ad1b660a2a054c0130fa201f401e814f292e1cd411484a1092e131449d8d3d032e06744d881432a0202a4199414f821601f20a6c013049a040e0cd807d002609cc081867b029a09ac0a783ad02ba4b7c8cc867b0c863fbc49e85d482bb210403e414f802601f40cd810e829b19ec01e8949136104764248a0119ce083a081c11d0d46066c03e816110d6289c6a288491082040a08ec19b00fa004c1398049021f02b4085c84129dd01f60098273021e2e3460c8b33070e042c5f488491402339c6c58f73029a01f45b8814f03e604720a7c03d0812339c186814e80fb09cc60c8387109228046738c371e4a282c4dd8c7f14063d2c49a8ced17d229cc0098721020242340c6815d00fa31ca0aec2bf01aa47e442984791b7e407c7f585c7105216ac15882cd0536255c4f082db13020fc40fb905700be1f3c3cf414d8216043c1398b8d16660e1c4248a011b163dcc63f8a03126a33b45f48c19002600f43c4812516e210241d38d3d16a61924146816f107e2e9c1878c2e824b0354080908d07be11a2085c013049a043c139801318322ccc01e8b711b76280467384bf02160fe420e81250cf621941bd8d24824b2ccc5b88dbb1402362c6738b8d02760c8c2da883f17f5043e009827302ba2b0c12588491402339c6c5810f024a0a5c20781f326861aa40a6883f27f21dfc1ba414da68605348d9842302c907ce01e840903e6114c1e7440f807a102460b83b7212210741e7c3d70702538c3b0939d04a10a5e14b883f079d0496087824b002604940b78344824b004c01e810f0fa2057456188491402339c24486a31a1e21ac20e87e901220d12087c273049605745618849141626ec5008c7f19ce280c49a8db3081e1224249810f0d52093a087c48904e6092c0ae8ac31092280c49a8a0119ce31fc50589bb1b66103c249869d0826004c41f93f9063e192442f810f024a2b0c4248a03126a33b425a84ab01aa372484644ab9eae2cba249ce0509562f9a244c27302ba0122209c40f04e605740248ac31092280467386a30efe38145a8440f849605741398db3158621245008d8b140624d4009803d0fa2103c24482510cfe123c0a6815d049609cc6d9803d00261f442078ac31092280c49a848904a219fc247883f0825123e23e851f0d2d122669e802f07be411a234cd3d041a19243a29002881f004c3e8824b02ba09cc6d98ac3051721245008ce705161a8c43587e920350a2e1398b2b16d22f845cf80d50b52454c3b0424b8026092c126c40f007a102412688648497057456180130336092c234884919d20a2a234c01901fe21d2145c24b033609cc0ae8ac3109217d45008d8b052e19ec14585d0852f0a5c1b487ed1dd62e2c1918bf884970574009824b0cf61934469424b8496)) (q (ReplayFast.packedGroup 6 0x2fe09d80ad88ea007e4218013015a158404486ff0a7e1a2401e86bd107e14143f984ed0fa202fc017837d1f6e289c4c88707019220dc01e801f12a20942064c561024a14f205fc6a308f621ac3058a2713221cd475791f9092e14f408a83b4815b04ec032403b889a03d406482170699004e01e888100250086440803c8027004c62184bd004200f41cc803b0026310c4208c76815704ec056403b8026310c01d84bc815300f41fc8d2510be07940b581a48077004c6218c77002e004c5bb8273015221245008d8b1412396c501894f17de00f406c83af01ce00ec61e8b93064a008460f8c4314fe1cfc08584dd12a2013441f893b098a094438f8de3180209b4661817b03ca219405f87b3038e024c0878bad0806113c337843b0916119418488270b06163c4d680ab0a0d043e2998577063d042e00985508207127415240e781b2049c009803b187a2ddc5c9801700421c841398c4301ce02a425e40e7864a307c53f8bef0b5247343258849019e280c5008a0b19da3e9c21d89a318fe362c4dd82e508b21a8419d40d98026310c25e801316ee2ce46dd8a03126a33b45c98021188602a45f7908d041a31dc59c8b7717de035439c883f09021102054c0130076008462180ad193500ee0098c43097a00ec01087d100262ddc5c98325002e09cc60f803d02762fbc4248a03126a02a406c89510252047206cc02f02764b3a054c849140633b4073403b8042004c5c98b77167236ec5018ced126a049409d8bee8043004c1e5401f807a0ebc432840d08be0bba009c03d0026007c010803b2a0617ac18582250fb6126c06f403b803e008401e80350076234a02fc03d074a46fc3ed832e8077007c01e8021006a004c17894ee8043007c0098273007a02a406c803b073a017c60c8021020630dc4208843185e061492c8f7882071f44017935100fb0534081405f807602a4009827300fa289c6a2810b02c6017c6d98b5d1f322cfa02fc2730026007c05480d90076017c03e8a270efa043c6c8810b02c628ac4dd8991007a0e74093872112a22104026811b0eca19b443a8c2d064e3f84421924117ee0e5c2d38f0f01f612bc49d81e5028a031c2e1848121ca06aa08dc76517c9043e3e8802f021e21040a69524821f00bc5cb81031b6501f601d80a9002609cc087816300fa36cc08d8e2710820e4208dc843267501f61398013007602a4087801f007a2544420825100fa058443588430eca4902087c10b0075043601e89b102d634940a9876082071f440178841028201f601e87d1108234f44218cf30816103428c823b26e64bdc9aa869280bf09cc0b7803b81b202a400f8127002609cc00b807d18322dc45f48b8d1092280c5008a0b126a339c63f89bb1e4a063401d81030c92094442f8ff31fd60b344778f3f16a6043c26e805f05721aa4086883f11b6468202fcfeb0dd21bac279805f0709043e03e8013003e03645f48b8d04e630645b880171092280c5008ce7015224d450589bb18fe0634093803b0206094442f8f3f11a5040e60c8b8d1e4a049c3b081031a4a3fac0bd83850dd61a7418f403b971a3c945d394070846365c01d410396e22e341928c1914e6005c01e8853077a0fe43b08d2503ca05ac0d280c7115a12541a6407d802e264c087807d0206047c6f6877f0eca093c41f8b4e821f043c03ec103002e0364054801f002609cc01e807d02862544128812b13264d0c34e86a902921804321863f12c607c40de8463023505265c08bf91f862e6a095c0a9003e00f4009814312a2094402683af0206005c13983f90ec2349442481e502d6280c5008ca7034a24d467380c702562e2c5b78d6f041a0a1414084551dea32ca0a1c103002e0364054801f002609cc01e88491402339c0a193430d3a53bc0a783af0c8618fc4b192a32866079441f8619242a05220a1c0a90026050c0a7d07104a1050e00b82731092280467381030152004c3b0812b28a501f608180170152007c0098273007a305c03e895104a215cc5008ce7076e1d84095d091083a0e02081c0170152007c093801304e600bc0818ba718320ffc5c684230bb221244e08a0314021abc6738c7f0076501a081c013015200bc06c801f04e6040c0b24129807a0f7c679834909420daa017c7d1007a00bc128867f091d040e01e810312a2057208ec2511a79040e06d92ce81b3007c00980a90cf6424c4698013027602b408180a9002604ec139801f01b2005c4c9812a81b319ec3b086cf1a4a17dc1a040a9803e09cc01e80a9023a30645f486a30b5204a461b80d9073a00847bc815681b3192c2d486a316e229cc00b8b8d109227041928a030b9210ec7d380d8825309cc08e8c1901522fa43258b71003e004c3c487d1051a3e644248b53029e005a08ec0a9003e004c139811d1b66050c46984b9007a0fe4458812903ca285c69287610e7612843484143833a02a4139811d1b66005c0a186a3109228046738e0517160f6c5f3419d823a004c469819703371d948f341978fa2406c39a94971016128424b8a170a461eba0a1c27300920476054801f00261c841398143023a05840b786a310d6289c51589911b2226ec0cb8841009a1a8c3b28be50b52192c0ec86eb17ee074c3008e1a832f1df43b2884117a105be420889e823b050c054801f002600f400b816f023a264c2da411d8d46) (ReplayFast.packedGroup 6 0x17c0548887088502a602f80890ac214fc2778689015628940548a190e0e250437a883f0b76169c4fc88410d7a0c9483a9185130a0b4439284828153000c30f86f5230e02a441f88410b761af475d89f90e9902ae001861f0dea346449a9187127233ec078883f108216ec35e85a7064a268c3088725101102a649c8cfb01e9017e02f84ec812f16a4164405f9142017c04b8b6b010a000c6149223182630944248a031a3229748298cfb015220e461540a99402339c81185c9192246144208b86812f0214001806500be025c459877114e6306442491cd1406028e06a87ac813b000c31140978ee22dc202fc8a100be2ee49d1805f910e13b4001875f010a017c6148c25185621045c3848d008a21240018c2914ce280c5008d1919ce414c67d918501ea0cc441f8bf4810b210400b405f8ebe20fc02f40658006226202fc849140624d468c8ced1082019449c86d30ee2017cab58bfa80cb000c92e405f905620a4389871100ae0712022c3ed0cd2035c372403d87da19a406b88f2805f21245008d8b19ce10e413140219b1631fc67385a7109a0ce421c80f505a206345bd401f90920c4c3d68a02802718fc290835c80232f0c001c03d111a007c00180110026011200fc01f0022017c010802f0689008600f801100be0d1400985610dfe007c0088021011200f402f85a9081234f432487d10146263472a405f8026007c008802101121584001870100ca1af401e805f06fa1a243b487810a0a182c9d9893b107e01b42dd8031279e169c4a2853c80bf004c36d80110ac21bfc00f80210d1202240428151012e017c0f940978c961a8c05991271c09021601e84091a660bf4042401f8022004c00f8003008b1c0434487690f020cd200fc03d1102004439080130ac214fc03286bd064a1bfc37a80030112025c00f86890b7600c4022864b08f6038c305912f032e141204bc0130db60224008853f00ca1af400b809d00261a240018701107e0f6203ec5bb0b5e1bfc7bf856080cb004c0018689108220ca022c013000600bc3ba401188ea000e01e80130296004403280130b7600f400185610b4e011436d807500fa1af404b850505e214fc00b888d013b0c9400985bb0ac2169c43387210dea1a2437f80311bda27cc5138a2519ce038c0848107020a3f844a7843b0a4e192c32e86610a7a031c283837d015203b204bc065002600f444687150d7a00c40e18f790b4a0c9429f407d80262364009803d002218e429f80450db6000c2b0872100ca16ec38a807d111a1ac443386890dfe07043b3864b062d01f6009803d002218e429f804500ea01942dd80030ac2169c433888d006204347ba837c808b004c001856100221c8403285bb0d1200f4429888d0fa21bfc01880450a0a210439a8eaf0d7a02b480390c501f614f41da860b0ffa11ec06d4045802200f44468065002600c437f87d1000615842dd80450d7a02b480390c5272a03ec29e860b1d5e0ed439a404590ce004401e888d00ca000c00980310dfe158439085bb0d1218e429f80450c9644bc98c8316808b1f4401e888d00fa02c2001c01100ca004c01e813b0156000c36d80750c1602fc282809705e21af429f8017064a011444685bb0d6216bc30586890dfe37b42c88f8100f6289c5148a2b020a38746c88e5b1376209c7e582e1093101160088065002604ec36d80ab0c1602fc04b850505e2005c35e807500061a2401e82730cf6073437f80451a4a16445138a290682387472d837d04d63acc41385f5046a0c241d780eb032209f204bc01311b1004600987b11082004c01e814b002613bc13980970022000c36d881d015e137435e86ff00ca16ec344803d00ea37b45138a25139a38746c88f4b145a1e6c04e83af009a064c30684e71b4601c4240831d1dc61cc204ec06500621bfc39f85bb0dea00f429e81051c160c8c56385b30cf627241e2809d03fa468429f40af80261af403285bb007a052c2b085a70dfe1a2443389f3032a041429f80410a79004604b80130d7a09cc01e80210112004405783af009a064c30684e718f601c4a3382cf0eb213e2057c6ff00ca16ec01e853d020a02bc33d813f013a135c1be40af80ca16ec7c088c50fd2107421184c106f9004613980210026022404b84dd0d7a019401886ff0e7e13bc2dd86f5007a15842d380ad200e43142f081070a7a010429f8017064a004406d837d1b2e108c4708a27144a1c4c388844d1c3a253c16d89191d6623fc02982e70bcd004600986f50d1200f432580af130a23844d28a2706fa0fe400840af932a11343169127055d02b603280130ac200c437f85bb0d1226646c88a271b2e0df405780da812f004c13a84ee810f1ac41dc4065807a021c2048df900c9021e01e888d007a220442180650026022400f80750db6000c29f8689007a005c35e8325015a20fc28280bf0c1603241d780970c02254403881e5037a068404340c98026141438a85610d7a0c94390826101121a2437a853d01920df42118fc3102a289c512823f0e0e26147a584d5211a1a6c48883c08193004c37f80890a0a1c542b086bd064a14f485a86890dea214c1de84730d3a1b3470282dd144e289451587071e9626ec84681010d363af415a81d4817f004c3b38688815b004c032868901560bec305401f815a1f44009801f017e1dd4017828f0ec1)))) (q (q (q (ReplayFast.packedGroup 6 0x29cc4248a0301460f746218d19166602c43908b8d064a01a43b58849140624d48468a0119ce31fc52a81e3064a34648c380d51416353c50489d3022635c44018565000220a42d685ab0ea608fc0e78218800321245018d19230e035467680790b86268c33380010181044e12e82cd121222fc393917080ef007c09d819f166621245008d8b19ce2dc4501803f016230bc0898bfb21da06b405e8077100a2a620d6c01f035719c44ba94ee822702c400f85f10225029e2f88671014d067e5b88849140600fc5d380b114e630bc00f819f04e2028c0d58b8d064a016461b907924b2007c0cf801d29dd01661d781eb06e61f5468e834707ee016200ec3af003906ae058801f03431d44a77419f8162007c304811283331aec213886e8277221c62140b58d7e07ac338823707921c2c31f82a90ada005200fc0e7113e02741ee88b5003e067c73580b103322124597813b14061ecc67691f9016a2f920ccc765013a0f7445a801f033e39ac0588c2f14e62e345998849140628040518d8b06462fec3b581a080d30fac42c82c100d104860cd850e816b35a4a77401f803e143c8f3801f0352143a00fc0e7113e02d41de809d116a0f740cf80170162193c00f83131092280c5058d1913762a747788c8710b63c1435087c500c608cc4c08901024209c4a9b94ee8243212450189a119da16a48e6833d0b7e384c236850c82273c7ca77401f813a0f7405a819f002e02c40938c2f1092007c50082711b16044c78f8bd521e220ec5fd40b5813a22d41ee8867033e049c0cc95650bb2372c45a83dd002e193c18988490242280c5008a0b1a32268401f8c7f13762a7464392f51e0a2de45d181ad0d421f147d2806301ea260416883110a1a0bb42db80b483432f543d28be8833f20f404e419d8caa175c42b41998332039e07387650151066627694ef2aca193c390953704da2214336803f1c9635e44cc89b71432264422c94f2832f11149f64195a7e60e2429f414f99da1124051412190923ffc50191df173d00261af819310920c4c3588a03140226846738d8b1a7202b421c90dd0242438c78d80090ef2053c168415385aa0744166415182a605420c9c35f0b7603645b28b2717ba064632a8078830b2de41098b5a82f7195c43540a399da028c85f416f8b521954426884921be364c50185311a2d05b6321863f02d641ea0b2c4a1092e46d49f6814902d64dfc07b41638b4e1c546768f4b20f2247c6e0879906520cac29c846b0055058668c8f4b10ae1e64324893282bb00fc5128941064e108c01b90751e4e1e42053c6bf014d055e2548bb282a7063452a860704020ac20a8c03322ca03c20a7c43b118d05361f5893e82970c943e192f3007e0d5401b8005084628644a08a2505d61fe48fe935902b1052621883d4828f441c75d8300828b19c41e4825f1dd200543949478828752f404e4141800a0f1a09fc60711860ac2001c0030331018600180608277000c2f7412b800611ba094c003054504960018812823f000c91b411d8006475a08dc0031155045e0019376822b000c927410f800649a2086c0030fc9042e001842c8213000c5c841078006187a080c00316e903b6001861c81d7000c5f640e7800630ca071c0031891036e0018bd881b3000c5ff40d7800630a2064c0030fbd02fe0018b56816301cc27640af8ce202bc18a8519054e518a057c6710c7d02ae3de8d191e962a7405090330f3219640b985090c4e06ba03bc07721b901ce41c8073031201cc89680bf015603645338c13107e03245fa884913e2280c5008d45103e34646738e851082215c82986d30cc603d415740ab816202fc0558073225a017c06b80d9100202bc5d0803f01c6289406d40af8006017c0dd86050ce20f240578ee9264a085443e8fd1148a0b6415082d305ae067c28f814681c702fc7ff912c81b719c43d9881f015e210498340d98ee201ca06bc9930006017c8968073015602fc3b88fe7107e2fd461192690ce2381484889f90d3a1aec06b83bd0c7e13f44248a031a323d2c3cc879d0e3a414c14940d790822bba064c83f244902ae039873f019202fc3b88a6718261df441f8bf505661fec3fc88491326280c50085df1342362c68786a30b5e02ac87740c9901a01cc3b88bb900e61dc4058804d165a21045c3883f17ea212470680bc817f000c9138072817b1ac46b540b18c4a01ce6218073177d02be1e480a5850639ba039cc2508ea01cc89680a5015220fc60c8a7305722fec42489f1140628045058d451a32339c6c589bb1d0a24e48b3886f024203c44208b8d0df60c141588567158d029641f800314e602a402f86710dc616e45fd8849140628044e58d191e9600fc6738c7f12722e9c42080af171a215c42c832514aa0394294852f0a7220340268b33194210740588c37014a4fa43f340b18e1e32ec398879f0ffe084414940af8f661ef4052c16d1f5e3ba4362831480e7309462180af1091013602f83af09ce283c02680731bc6045c0528014815f44b442086d3064a20fc5008a0317f602bc2d78f6a815f1cfc5fd80ad9b16339c2d786b1220e34e421c8121080102ae00482088153000c620405f80be1ec4042800300be02ac37f856109de187c34487c30cbe215c50c89910a7e02a41ee8a1d1376284c4b48d910ee61bd442086bd064a20fc05e40ab810a) (ReplayFast.packedGroup 6 0x21245018a01141634646738c7f1a9e00e4012824f008727e479b817f14aa461402140259092280c01c8a0b1a9e2804673800100e6029c371824f11a634648298f3709ba059402e877f16322d1407d884d120a00948668eca80bb34641f68f331e02216201cc001007215aa01ec00900cd009e0048ddf00123f5401e8009025a017403b88491406280468c893519ce414c54e802702fe06441274067800206d4039405d80120004039812d10822e340da8038807b00246ef80091faa0024469803d00ee00240008073025a00644248a031402346449a8ce718fe009c0bf8a55230a093c4fc804385a203ecaaf403d80ee029c0f58009000201cc09694cf171a00e400c86090ce22a1c37e83c91ca2225c111845327a100e61928bfb14e649644248be9007a280c500956b087a346449a8ce718fe33fc7da8262805f4d4402e84b8801304b4017800914862dc45bb8b65163621245008ce71b1627e401c90df0d62177c35980bd0b2d00e65b88b65163621245008ce713f2282c6a78d8b18fe280c7a58d1919da290c000807304c2029c371873f10822d6c8c28ebb020a4d6404182cd05362d7448e898100862d84259803919420dbc20e823504863bec0ff81fd1ce245a46ea869d16c602bc5b7404396e246144fc8ebb0562240c45d810509ba00640258b63026e504c8664009805e00040398009188621040334009805e0004039812d008621040048019109228046c580690efa2df459180bd179101a65fd8b33017a2e32004c0010086210439f819306be0c4c42482130d6201a45018a01001209c468c8ce71b1634e407d82f8808700040538043108202b40618135029e051409c414f9092280463f8ce714aa0c945018d1920a63d2c49a821306261df45918bc917a64014082881901a227e43db8e051c8e0e848d081fd052504d60008043108202b4a5740c384261b52056c001014e01cc420804304c21b8c26e8019062621245018a01141634646738d4f20a601a413880fb19f6461c4828025219a3b2c58e80ad164d01a6109818517324af492881348087000413080a70e7e29cc5fd8b331092084c5018a01174e346449a8f4b19ce31fc6c58841171a0c940828a55103206340688069234208d477d886b0d720b3404182d1123624a407a8243149a21340ff8be91fa6051461b402f800201cc053831b243e000403980a706361544000812d00e6029c18d8841005e053c02180c304e20c4c424877d02a22df2061c00100e6029c18d83af03d61824122819f021a19247d58f3f29061ecc20e80c327b504360cf86090219067e20a86fd1f561f5479f4191a20e051c40f916501e9010e3be8b7d1792010c5cb414f805e000403980a70636210402c8213062621245018a011a32339c36a827101f61df45be8bc9015b46141984059875e19c437e8419063a225a017c0010e7e29cc5fd88491406280468c8ce718fe21045c6802f015a40cc0a7402f800201cc4248a0119ce31fc1098ba710822e340c68a031a3233b45fd8a73014e016461b903303222fa492c9413005d06463048671021b1bf42e783650492087c9c384a50219019e0338c9a82ff1dfc59e41399092280c68c90531416353c5008ce7126a0c4c05386e304c21df45be8b23178e05fc19280d101f633ec4828025219a04e20a8ca03140234646738c7f01f6457c8c28a55103e0804168414f953a05420a6c019003d04ee77888570caa2f82096c83f0001029e04e80a39072000203cc14f17d101de420800080532e042548b7e803f1df406d400181ce028c00f8001002e2db4096838d00ee2cba000c875003e028c301800100f2028c5fb86b1232e028c03c800117ee1ac43f492df016200a45f2801f240e53ba014c8490d92280a000c0010336007c00080b1014604ec5c48325034209e403c8bf7014e00a48cb86bb0d7206440cf8a350f8e05320d0c04517ca05a4a66419f816221340d58be48323264c8c24029864a09e45fb92df00b22cbc6dd8a0118fe328420e8028827700040cd801f0162029c0518279086200a403c8bf70002465c34e86bb0d7206441d48a031a32414c09d918707da2f9478980af185906462188529109a46d40cb8be5029208a49f48671053a500c1ae413b84c209e4218802914d61b8c11980f5121224c44c481db299a1df43a880250b262cbc6dd8a091402282c72d8ce71a9e031409c882701aa1ecc6b48be480531fa496f9479192600541508346804f009c0148d6f148d01e600080a323ce007c0008079014653342fc80b11e3e2f9400e813b165d01e60008079033502d61fa847d1dba0d7203cc84301462e2419283dd186a29ac0588001003e1b8c13080b500f22cbc1bb8be501aa0fb46dd8a031402282c68c8ce71a9e03ec45e8905219a04e43be804a816b028c05380b10002007c1d785fd016a0074a65413b8b52064207dd05319f6461c07a40a790ea028c1098ba281471d9400040158792097c00a40798ce225d442180a6800330bc1d98b71003e000400b838d166601de0d084ec800309845398b71185e007c37180b110921c845018a01141633b468c803f19ce362c6a78ba7033e2ccc03b827101aa028c8c383dd188600044218bfb24b23704426891f0c9201e43b58491118225c409c890d219901e623384bb0e5e3f0434e80fb06ba091c1bc400196e2)) (q (ReplayFast.packedGroup 6 0x1fec3f687e90d92250451290750602020c47e80fb1432284c4c28969016618b40ad8477000e237a025c037000a000c00e809d00020224344853f020e210435e80430b7616bc358804b0c1601348838a27144a364468c83d30a7a014c2b0810d033e192472386da80a7441c5138d9113221ac4083865501c23c3a026c5bb0d6216bc13083bd0e7e1a2429f81070fd201d43fd87f9009a027c3d9819f0ac206742c290d703661a1c180404d8b761ac42d783250a7a04141e988c5010e267c21589470106468448e84508097041c00c831b0ac2133429e4037800a007400080890a7e041c1be883f0b761ac40a04005800201642b0804b0e02010c2dd801d0112001403a8037077a1b6c344853f020e013435d86b910821af41928239008a014a026c001008616ec02c8561003a022400286db0d1214fc37a81071082013435e40598002012c02ac701003a000c3448019009f1e04305404b8002010c2dd809d003a000c044800500ea00dc1de86db020e232c344853f0dea210435e8325009615842d38045009e182c03d804d0d76014c8c28429144e28949ed8e1d1b223f8468c843b0cce414c37040538b4e0c9437a810705a223f407d815f1432287c7f089850e3a0b54074404f820e0c942b0804504c216ec390873f0dc61bd426e831b0a7a0354082804d0d761ae40278a2711ea38743078112809f04fc4ea8784809b3c2c33386448097210437180010b72006402c867100961a7431f816d215e15e428d834306b9012e29e86bd00ea1b6c08388cb0d1214fc37a8e051e16013c5138a2507d636447a580e507a614bc2304043907e007201dc7810e0100de00080890a7e041c1be8037078d0016001801d013a001405191b500760d9c03f403b814646d43ea8d1d068e01da002c001007616ec00e873f01121a2429f81070eea0df41308327007e25045128199213a27e4041825d123a240442086bd000a3dec02983070bba49d201dc003003a02743718001011214fc08385d900ce0df4420815d0d79000e00e8001011214fc37a81070086000c36d8075103a02ac51291070c41000e02180010dea041c3448625013a022400e853f101a210435e86e309de013429e814b06fa0c943e18705107e16ec00181050b5e196c32c804b220e289c3838e1d130a183c8d0803b0305012e35885af064a1dcc39f86f5020e1fa43fd87f91046012c5138e1d1b2226144a9906d0e22054a025c6b10f8621bc0a3841d01ea324c49c83eb042e0a1c1628a1e8087000437a81070d12189402f809d0112007429f880d10821af437184ef009a14f40a5837d064a1dcc382873f107e19c40a285bb0db601d440e8105008627e475d813f071622ec48189dd009623d43838e1d01a21c9c09b4043864a289c5128e1d130a3d2c337860f234216cc65e81fd02f1007600080890d1214fc37a81070a0a1fcc0218561003a16ec2d3805506fa025489782770d62195451286db02f604944d087b30f8a1f1c1f6862d00ba03c427e86bd12fa4dcc19285551f4a143204ac0010d12141404a8836814719cc3e9851906ce0bfa04ac0010a7e1a2404480430ac2007402a85050f620274083809511961b6c05180970351028e28287150b76169c37a8107064a011483c87f71aee3de45128a190cce1aec35c813f0d09025e00086db020e232c26e85610b76169c34485050fe61c84371853f0dea1af43a8853d02c6364c4cc89ef144a0db4436877905c60ba4413812b0d360fb41f589dd1322096a04ac0010a7e1a2404480430ac2007402a837d0a0a1ec404e8039035101e68da819705420522039c67300e500e601c834700e646d4038807782d63c2400a40738fa6025202ac5bb0a0a1bd40838327007e0f945128199213a27e42728a190e0e1fdc1a587170e32033c02a401d80021a24282801d0351019e35f807300de1a5c3ea85210a3e1ca405a405d820e1954044886b024a28941ef89a107f647c200ec05d0002010c2b086890a0a1ec404e853f020e007429e807911961b6c41b871501aa09842ec80890fe61b8c37a81071086019c35e86bf064a05840228077149225044e789ef144a0fac836886b0c62156c2b280c50cd632e44978667047e13546bb40798ac214f401c8073106e019e2d480d504c202243f986e30dea041c26e88430d7a0c9402280670d6a1adc03b825d059a0b4448488bf01f6076c0258a19142623d42fd80fd025d01de1208429102901ce35f8347027a14da00ec00100861a24282809d003a20da033c1070caa16a402280890fe61bd4435812502f6289c51283eb0f8a1c1c4c281730c2a202404b405d8002022434485050fe614fc083837d006e05f2021c09d007b00043d886890a0a481c41b40398faa0dfa012c5bb020e197c04486890a7e009426e855e805f035432f885b0dca286441689910909009632f831680130c9c589400181460004042800901520094013c77f017d009600080730012038c0548101014e1cfc130884102120c9409680d9004a03ac4249169087a280c500893519ce31fc19c918501062474013831b003d009e094811b03f6090a012c009015205340004009801201dc00b400980123f540048ddf004e00240008073025a00940178019032621245018a011416346403c8ce718fe353c03b8042805f00244694025825a0024013802f007a) (ReplayFast.packedGroup 6 0x339c4548029000d016e0008005003206ec02c809d0c0a095c33880cd053e08843d5875704150166037867903910156420800480a706dc621404d8002010402284748097177c5f4404580021cd43a18736807b33dc3e185df185500a64248a03007a00a460f8c2b17262fbc08f826d261500a600e80291709010e41f8004807b21245008c7f19ce280c68c8c0117e62fd45c089a9125a3c8c8b3904d08463ed407a88f8800f2ce45958b1d1b2e2c9a002c005000e21ec00283dd008a00f427680431762195468d80012a1a215a023cced005e1eb45f44045a9de13b490380068087066c5df803d800e221c0024007800e039a015cd2d0001001e07694ef000213b401e800507ba00ac4248a03141633b468c89a11a9e04ec79b8007182a30645cf8b2b17c2415436f87c50f6e16a406990c1217e25f40b983df018e22bc8a18e250591001e68c8ced09ba1c841ee864f19c20b0c003904d107a010c3e2817312de1d946768b8917ca0cb42d485bf08da1242021cced185e2fa45c685a90b7e0cb483c86348057227c27688491406001441e8001000a0f74327803d1a3226847788ce10f660b0c0d181b1109228045058c7f1b16353c4dd802b1e6e413402187c50d4203d402285af0d3e43bc6be81870c5a54c4238871902a901165c0841f09e1010e15c8bfb171a35ac599403d81da00f4a77400794962e9c5cc8cfb000d00f60008005107a00d201cd1750002539c2764037a1ea0002015cb7905be2e7a002c00502150096000876d0eca0e545a94021872a0002002c0e7000a134c61a4005863200140108025109228040158ce70846072a012c021013a001418c84ed004a21245018ced005e177c6178bfb02de2fa2012c00107262b2c0df806f03ea094a010c09d0dc6001418c84ed006e06ac0128043004200f41ef94ef0942431c01c40218ce601b4010404380020c64002809d0dc600dc27681ab004a473c6fc40259092280c5008ced1a32339c63f8017005e00940cc833909ca30bc5c6830f16a500f62768319006e00046fc82cb0a1e108c25a4037800202742768393006e00f4036806b080e19dc9de91431cbe205c9dc88491402339c021852111d5010e023938a807f000429080b6807b00042768005013a06fc01e94ee8043008428c803f1a3a4dca01fc0930d82463c320403d8ce600dc039859d25be00f43d9854523320004320809929c640c48a1403d8b3a128433985530a22145426d8289007355dc0004037800205a4129402f8892295a004c0010ce207a420380ef034a17547308102800b0c64276800529de1e944428655108621245018a01005634646738c7f18e63acc42b881f0e8e30ba002c5d9063213b4a7787a5108600bc3718d09000a3f5c004402f8002221444f88490cbe280c5008a0b1b8e17246768d1919ce26ec1ef8d231fd637e4272850e8057291c2ef8b8c804b2f9497293b4804301bc68e85191e9d00764248c8126b1005e0028b808017000430280cc800b108c1968ce718fe0014548400997462e24211832d19ce31fc04d80059f6a350400240078006430419f90be800b41d43184003866e0006000844300022d7c0008011000221540588003177e293c3be8baf00322ec40038b7b000a21240a88839178900160038001000a21540588003177e1df45d780191762011452783dd178a00245d988491406280468c90530041002641f8002800f210400140058002000c192884116f5000e000844318be000600180171082001444380010a0a1a2441b8001001614f429f8005000606543808007007a15842dd85050d1202243f980090e42005c1b084dd003a0df404b80390d62017200ec5050b76169c6c987f30dea041c193803f1aca26645128667087221b42728417143225b44c887f7291e247a005c0010a0a1a2441b80050002141434480090006005c3a881a8801300043d84005800a02140014005800a000c41e8016800b000428286ff0d1202243d887f30eba00142b080070b7600c40128dea800f000c4218016800b000434480890fe61bfc08380050ece182c25180071b3209ba003c001020e14fc04485bb1bd6289401f837d0006005c07f80790fa635a2002c001000d000e00188390006221c00287210002141400183dd0d1214fc37a81070dfe193c00e856100120ef401b85bb0062395c005898d00b625a46ac802f1afa1af41ef8446801700c42dd85610b52041c37f864f0dea436403e9529203e002c8ef8ee5133226dc296858108d636b4194802a80171f143e3806312e21244005872f08b6212a01bc83b0005002600183dd000200742b085a9020e1bfc32785050d1214fc1be87830f2a00246bc8a13019e25340d480010dea141438c87170606245c17281070a7e00fc4f786ff0d12098441e84ff01821af415d82b50e824fd42c4841e803b001400080030dfe007434483dd020e193c28285bb1cae182c2dd83dd020e54dc6b4853d107a1ecc35e91df285100760008505000f1a243d28836800b000c44381428007000404486890a7e1bd4083801d0e7e000c3908005006e0ef402185bb0d62012c2b082770db6210435e8325000e0114026404b8002012c02a404d8f1219542d4873f02f621ac3e287c7144e28941178233130a26843648901016618b47748477034e0ec446f4007864a011432a85a90ff2))) (q (q (ReplayFast.packedGroup 6 0x14019805d011e00d424f808b0a2e548a023c005006620fc02e880d1082003c0238067037652b407b808b1406505c68c8aad10ae1924009406d800a01ac007807f00b308f403b40399e120f5c6a186428067317c2768005010a048200dc06b1a3a44740554017801e3cdc6738bb116f62ef45908bb30672504c21e813f0066240c42c90cd07be0164099400d907e003c002800d1082006c1dd8039004a028c1a3809700e205ac00b4025804a2ec200dc84100be00ac3e98d1d012e05ac0508f0900350036002800f108202cc036807d001901a604b8068812b1954860915f217e01be7d182c3031614ec053406987ae0f540b5941880b3031c006403980de01a404a40158072000400a911d068e016439440179e12005c32140ad80720004749841a80bb01741e840a5800a003c01c80010f66215c324865f062a00548e8869d262604747058b2a804f01ac02a80c9011e00d433c80d101aa172c28a855308fe060431f852b004d020603580550192023c04680350d06034406a85cb0a2e0d3c3aa847e80cf0234000404790821ecc05280011f5e05c400d86790cfa025c1a8807080370c5400d8d430a3202b201cc433054e031201ac0af019d004635b842b10dd003e008800f024e00e406b80dd00ce036406f803508ae280c68c804710ae1dfc2ca406781ba035c01c8081001e049c00287b301b2037c01a81750e6a1cdc22b88d3049e1204250849700d2019c5018097016201c402381e702ce1dfc0d284b71689037e00793a481b3210406c40dd8102013423a953711a5036606c84ec8073003c01c8839021500e601c80d9806a048201cc83f0071035e1ee800f021502963d980a5021d020600780ec8003020400040918122000206ac0dd0001034e08c8000801b003400040d18b7a0002067c1b9000103362ae80008007000c19040c981f20002062d02d0001030e3b78000817702ec00040c18d32000205ec2c7000102de4528000816b0d4c00040b38f9a0002045c08b000102c606f8000811b0234000408f811e0002057c9e5000101060208000815b4f8400040aba12a0002053c00307dd028695f8000813f4dec000409ba556000204cd1cf0001025e8658000812b44dc0004093aa360002043cacb000102162d2800081073164000407f9366000203ec0ef000101e61ab800080ef0d64000406d87fa0002035c3f3000101a6116800080cf08940004063844e000202fc22b0001017610e800080ab0e8c0004053874a0002008c00f002100d6a738000804b055c5db400f800200141f983a5004a46fc00786a706b201b406f803507ba344421b8177205a077c0ee4035800200141f980250d4e027430b8034804b014c23a4005800a009402e8d03090e008402a405d804a0174ab68bbe80bb0004a738055804a4e92029c13100010096002805300aa009456140558002014c0128035806a234a012c84100aa014c02e8055004a30ba02ec02523cd0166405851f1445015623a8053800a014c02a8e0f007e1dc495440558002010401f880c80a7210401f84ec809b17fc000404b8002023402c808e804f00042a485470fdd007e6838000802f1b0421f4007800234b40468016800b0014054801f000a001c0548011000215740134007800a02a43b880d6800b001441c8006802f00041ca8d2d18b207bc08a854f00a201c408c82d90019001e0858017000e00fc4694043a79e000201fcb25000100f60348c42805f00041d28609114500a600090951a39007602c80010e6e38f47b288a5044a022c33e883f279e080a00bc0071019002e00087b3022e1cdc2508497045a08941528070800f002c0858007001720e400240078002001400587b3000e005c00c801d006a00a200ec005002e0064003800b0f662124501884319da3464017801d10ad005e000800700161ecc02a8035002e00a64248a03141634646a788571e6e007632a804a802f000400580290009001e000800b000a013400380c90aba210401a8016800f0004026800b000a001c2ae87d50fa64f3c4208017907e3f544248a0b1a9e3cdc5008ce7140634641278629033200fc3bf89f909ca2d12003c001009a015401a88491402010c00386e3250a0eac01e80170da60074596404d8002002c00280190053023423a400b809a00a400588491406282c6768d191a9e3cdc029804b0b52195472a80a080972fbc0258b9880a700040058029009a001402a80530e6a1cdc2508497045a089403893b9054a505c41f8aad0246024c4a1864680a721245008ce715de010c00386e3250a00f46008c3d17de2e4c3878402807b005c3b8803e801700a402680050032002c420883f05e603cc0c4400b8002001400c809d0c0a19c4777800b03ea11d400083a304920442014c04d000a1cfc3c480550052017c4248a0b1a9e3cdc01e804300a612f45008d8b0bbe017201ec0011092280c68c80050e7e157441f8053250a00f42ef8b0310ad017e002801900b7016c23a405d963e2de405e8b9a80b702740008215011d00a60008055000a013401487350e6e22942508497044a01c441f82a52772505c55686430cee0272014c02908e900fe599801d171900a6002804d00b6015441f800700020e8c0028029290a0d1a014c02900de0722014c0010746473c1ab803f043a089c11840079092282c6a78f371402) (ReplayFast.packedGroup 6 0x16ec1de808900ea3c4c723915d19f6063c05382b7057a00543ce879b0e36005c5148e5b104e155c63e8592802f0014010802d0d7a02248c289f91d76086c2854015800200140048021000600b435e808900ea10bc7a58a2913de27e475d813f0091004e0028021001e00fc380804f00160024010800500020094007802d01121af41be8fc3144a346478983df007e1c0441f85bb03ae14f4029804500f2024c08a8733017650cca914011804a0014010800f0032030c013400f800a110c23a8005001e0df4008880d00020154035804100b202f2008c025000a003c1be883f002611d2007c001001600340018021000a0024012881d09de00b435e808900ea3f0c2118a2507864f6c5548d191e9614bc938892d197a0fa407882910d561882004c001000a1b6a001c001001600144654001804a20e40028089088600340058005001201ac01185bb005a1af400086b10b5e003c2b08655000626446c890c50a7a014ca218076801f0014000802d0d7a008c2dd80090022027c29e8105118a3e0420e87e900360242000c025000a002c0168023001201ac0088001002a1ecc3e98d1d0faa1bfc018806902d6010c20e84350e5242ec091851f003e34d42688f5f142637942b04009804a20e40028443000a00b400b800906fa022435e800f08460072013c04f0e010076002800b0ac219542d480110046374c2dd400f800a0094008800f0e0200bc29e82050c4100260128021000a005c01686bd01120df4008800f0e0220fc2dd801d0c1600242b085a700f600d470e8b4b0a7a009c3e987d50085009e91880108013004400480b2803b00140128011001e1c0400c8073016e158402185a70a7a0e0c4a293590d72387401a401780160084002802d0d7a02241be86ff002e193c3518a91144e289451589911a3226ec2d08005004a002c008801911d2158200bc00b000a008437f802d0d7a02241be80170c1600742b0865f004616ec0188e031b2d008e41f8024803b0094008801d0fa6347404c867d0051005e01280050016004400c883f0ac216ec72e8d96802311d4007c02510720014007803f0885003e40680050112003c00885610886002c01280050056457c50c8d91005a1af4020853d107e16ec35890c480230094002800f002200ac41f8023002e0182011c025000a20fc2dd802d0d7a13bc060853d004e1bfc00bc081088500460028021001a002c00784ef011200ac3c4837d002e15842d4865522be28645098ce7129a00b435e80b90846008c66b918518e62a4461d80111a820c040ac89231d7e0f341f38294802f0094002837d001e13bc044802d0d7a108c01186ff009a20fc00b853c804700840058e89004500b64208024801f20340028089000a110c01280050016210441f85bb0d7a00ac020853d020a003c00a80130dfe15848758de4801f001401280330016210435e883f0b76010429e810509ba13bc130837d009602e42b085a7005a31cc5138a25132236444c28d1921f617947fd897300ae003a016c021000a16ec2b085a70a7a041427787fb0ff200d470e8d91130a390c1b6802d257500d6010800b001a28645138ebb09c900ae010800b000a1ecc3e1802b09dd00ce39f8025800a009422140278042002c0118f0d0645009600280210a0a20dc00280210a0a1ec406681a8804300143444017a4fe16ea009c08d004d003e002800b001a13bc810892d01e1003600286f48017041c002c005001e002c05480650efe1df405f80db0056017c04180250a9e00d404d400b801e004c010803d0016340c4248a0319da346447483dd001e004c0058d03006600844248a0b1a9e28045018d1919da00f401b883f00a2093c0068255002e2104019400b806620e4007801300662104561803d000a0ef44248a03141633b468c8d4f1e6e0254007801300662104561800500d600f441f824f007200540058051109a011a028c01319561942023c00f002600840198841158624fc00283bd007a21245018d1919da504c5058d4f1e6e029c15e82b70b4e09545008d8b19ce282472d88d309ba0ce421c80470efe2d4459e813f0fda01264c38c64808f003c01980210026210456188491402339c01e85a71b1610e419c8a031a3233b4a0982551416353c79b8c7f1e96234c26e873f16662d4c5c68c37020a431421d813f1f82240c8668133026e032c13389c906e221a43ce400b800a004c46980210f66002c17e8736807b00dc00990a68073004c127800f158600844248a011b16280c01b80491ee60954aaf40378042004c0da8032804311d4009c013107200ca009c00f000a004c042802100be00ac04194ad0f66153c5018097013633b468c80c710ae192401294e310e600e201ac097092e00d408a8362806b001402f80330056020c2a7809b006e105405a4025800a017c019802b0106153c04d800f003201440694013a74a0094009805500d90096085880d000a02bc02a808703ea0272009c033001e210401a88a11c52280c5008ced1a32362c01e83ab0026457c32a8fa30e5a2ee2009ca011b16280c68c800f00662104002805d107e0094532869d00261924339834710ae025c03482a100c61ecc17b913e807b00141de803d217e195466790c100de215a01ec033000a02b4052403580662034420800f107e011c01a94ad1402362ca4d803c806b)) (q (ReplayFast.packedGroup 2 0x16c406400382160014010800f002602143808781000200840018009006600140128013107e16ec00885610b4e01ac01686bd011201d40068a191436284c6c8842f19ce46144fc8ebb10da0a6c20e897907aa0a1c3cd871b0e3a3fec16a85e4801b00040128005001600340048021000600442b08013107e) (ReplayFast.packedGroup 1 0x441c80248003009400280210012002c04480030002158413b8620800300940008021000a003400c860b000e00ea006c0050886)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474032 : (runProg 6 (evenMask 217) (s2474032,get4 s2474032 0) p2474032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h113 h120 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474032 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z811 1),Z3858,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1516,Z4131,Z1516,Z1516⟩,Z2258⟩,⟨⟨(R u7 Z297 7),(R u128 Z3294 128),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1001 u116 116),Z3938,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1693,Z2365⟩,⟨⟨Z480,Z3446,Z480,Z480⟩,⟨(R u71 Z1153 71),Z4003,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1858,(R u128 Z2475 128)⟩,⟨⟨(R u6 Z641 6),Z3670,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1379,Z4067,Z1379,Z1379⟩,Z2005,(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u52 Z2865 52),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3880,Z876,Z876⟩,⟨Z1546,Z4147,Z1546,Z1546⟩,Z2276⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3319,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,(R Z3954 u32 32),Z1039,Z1039⟩,Z1731,Z2384⟩,⟨⟨Z524,Z3517,Z524,Z524⟩,⟨(R Z1213 u120 120),(R Z4019 u32 32),(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1895,Z2541⟩,⟨⟨(R u70 Z677 70),Z3733,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1410,Z4083,Z1410,Z1410⟩,(R Z2061 u120 120),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u123 (R u121 Z3040 121) 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z3906,Z916,Z916⟩,⟨Z1570,(R Z4163 u120 120),Z1570,Z1570⟩,(R Z2324 u105 105)⟩,⟨⟨(R u65 Z399 65),Z3359,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),(R Z3971 u120 120),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,Z2410⟩,⟨⟨Z563,Z3574,Z563,Z563⟩,⟨Z1280,(R Z4035 u32 32),Z1280,Z1280⟩,(R u70 Z1938 70),(R u52 Z2595 52)⟩,⟨⟨(R u71 Z720 71),Z3767,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1431,(R Z4099 u32 32),Z1431,Z1431⟩,(R (R Z2140 u44 44) u58 58),Z2762⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u128 Z3199 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3922,Z951,Z951⟩,(R u128 Z1631 128),Z2342⟩,⟨⟨Z451,Z3410,Z451,Z451⟩,⟨(R u7 Z1116 7),Z3987,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u52 Z1802 52),Z2434⟩,⟨⟨Z607,Z3608,Z607,Z607⟩,⟨Z1322,Z4051,Z1322,Z1322⟩,(R u7 Z1973 7),(R u52 Z2650 52)⟩,⟨⟨Z772,Z3810,Z772,Z772⟩,⟨Z1486,Z4115,Z1486,Z1486⟩,(R (R Z2191 u44 44) u59 59),(R Z2801 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2843,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z830 65),Z3862,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1520,Z4135,Z1520,Z1520⟩,Z2262⟩,⟨⟨(R u71 Z303 71),(R u128 Z3302 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1009,Z3942,Z1009,Z1009⟩,Z1704,Z2369⟩,⟨⟨Z493,Z3472,Z493,Z493⟩,⟨Z1163,(R Z4007 u120 120),Z1163,Z1163⟩,Z1869,(R u128 Z2481 128)⟩,⟨⟨(R u6 Z648 6),Z3690,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1389,Z4071,Z1389,Z1389⟩,Z2019,Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3884,Z884,Z884⟩,⟨Z1552,Z4151,Z1552,Z1552⟩,Z2283⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3325,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z3958,Z1048,Z1048⟩,Z1742,Z2388⟩,⟨⟨Z528,Z3524,Z528,Z528⟩,⟨(R u57 Z1225 57),Z4023,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,Z2548⟩,⟨⟨(R u7 Z688 7),Z3742,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1415,Z4087,Z1415,Z1415⟩,(R u57 Z2070 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z163,Z163⟩,⟨Z928,Z3910,Z928,Z928⟩,⟨Z1575,Z4167,Z1575,Z1575⟩,Z2329⟩,⟨⟨Z424,Z3376,Z424,Z424⟩,⟨(R u70 Z1089 70),Z3975,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,Z2414⟩,⟨⟨Z576,Z3582,Z576,Z576⟩,⟨(R Z1291 u58 58),Z4039,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),(R u52 Z2604 52)⟩,⟨⟨(R u71 Z727 71),Z3774,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1451 u61 61),Z4103,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2154,Z2770⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3231,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u52 Z966 52),Z3926,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨Z459,Z3417,Z459,Z459⟩,⟨(R u7 Z1124 7),Z3991,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1827,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z613,Z3620,Z613,Z613⟩,⟨Z1336,Z4055,Z1336,Z1336⟩,(R u7 Z1978 7),(R u52 Z2654 52)⟩,⟨⟨Z781,Z3824,Z781,Z781⟩,⟨Z1491,(R Z4119 u120 120),Z1491,Z1491⟩,(R Z2196 u59 59),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3868,Z854,Z854⟩,⟨Z1526,Z4139,Z1526,Z1526⟩,Z2266⟩,⟨⟨(R u71 Z311 71),(R u128 (R Z3311 u120 120) 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3946,Z1022,Z1022⟩,Z1716,Z2376⟩,⟨⟨Z501,Z3488,Z501,Z501⟩,⟨(R Z1184 u32 32),Z4011,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1880,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3710,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1400 u32 32),Z4075,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2028,Z2706⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 (R u121 Z3026 121) 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3897,Z894,Z894⟩,⟨Z1561,Z4155,Z1561,Z1561⟩,(R Z2300 u61 61)⟩,⟨⟨(R u1 Z376 1),Z3333,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z3962,Z1057,Z1057⟩,Z1747,Z2394⟩,⟨⟨(R Z549 u44 44),Z3546,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1232 57),Z4027,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1915 6),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3756,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1419,(R Z4091 u32 32),Z1419,Z1419⟩,(R u57 Z2078 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z189,(R u128 Z3097 128),Z189,Z189⟩,⟨Z935,(R Z3914 u32 32),Z935,Z935⟩,Z1618,Z2333⟩,⟨⟨Z433,Z3384,Z433,Z433⟩,⟨(R u70 Z1097 70),Z3979,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,Z2421⟩,⟨⟨Z580,Z3593,Z580,Z580⟩,⟨(R Z1295 u58 58),Z4043,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),Z2613⟩,⟨⟨Z735,Z3787,Z735,Z735⟩,⟨Z1468,Z4107,Z1468,Z1468⟩,(R (R Z2166 u105 105) u122 122),Z2784⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3930,Z979,Z979⟩,(R u1 Z1653 1),Z2356⟩,⟨⟨Z468,Z3427,Z468,Z468⟩,⟨(R u7 Z1130 7),Z3995,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1846 u116 116),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z622,Z3641,Z622,Z622⟩,⟨(R Z1347 u59 59),(R Z4059 u120 120),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1993 71),(R u52 Z2658 52)⟩,⟨⟨Z790,Z3829,Z790,Z790⟩,⟨(R Z1505 u32 32),Z4123,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2250,Z2810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2854 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3876,Z868,Z868⟩,⟨Z1532,(R Z4143 u120 120),Z1532,Z1532⟩,Z2270⟩,⟨⟨Z315,(R u128 (R Z3315 u120 120) 128),Z315,Z315⟩,⟨Z1032,Z3950,Z1032,Z1032⟩,Z1724,Z2380⟩,⟨⟨Z507,Z3500,Z507,Z507⟩,⟨Z1191,Z4015,Z1191,Z1191⟩,Z1886,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3718,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1405,Z4079,Z1405,Z1405⟩,Z2039,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u123 (R u121 Z3036 121) 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z3902,Z903,Z903⟩,⟨Z1565,Z4159,Z1565,Z1565⟩,Z2306⟩,⟨⟨(R u1 Z383 1),Z3341,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z3966,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1757,Z2399⟩,⟨⟨(R Z553 u44 44),Z3568,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1272,Z4031,Z1272,Z1272⟩,(R u6 Z1923 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3760,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1425,(R Z4095 u32 32),Z1425,Z1425⟩,Z2117,Z2756⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3918,Z947,Z947⟩,(R u128 Z1626 128),Z2337⟩,⟨⟨Z442,Z3390,Z442,Z442⟩,⟨(R u70 Z1103 70),Z3983,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1797,Z2430⟩,⟨⟨Z599,Z3601,Z599,Z599⟩,⟨(R (R Z1318 u89 89) u122 122),Z4047,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1965 7),(R u123 Z2640 123)⟩,⟨⟨(R Z760 u32 32),Z3801,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R Z1478 u125 125),Z4111,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170,Z2788⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u128 Z3245 128),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z991,Z3934,Z991,Z991⟩,(R u65 Z1670 65),Z2360⟩,⟨⟨Z473,Z3439,Z473,Z473⟩,⟨(R u71 Z1146 71),Z3999,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1850 u116 116),(R u128 Z2467 128)⟩,⟨⟨(R Z630 u69 69),Z3651,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1369 u89 89),Z4063,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u71 Z2000 71),(R u52 Z2662 52)⟩,⟨⟨(R u1 Z800 1),Z3837,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1511,Z4127,Z1511,Z1511⟩,Z2254,Z2814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,Z3859,Z814,Z814⟩,⟨Z1517,Z4132,Z1517,Z1517⟩,Z2259⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z3296 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1002 u116 116),Z3939,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1695,Z2366⟩,⟨⟨Z481,Z3469,Z481,Z481⟩,⟨(R u71 Z1155 71),Z4004,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1860,(R u128 Z2477 128)⟩,⟨⟨(R u6 Z642 6),Z3684,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1383,Z4068,Z1383,Z1383⟩,Z2011,(R u52 Z2667 52)⟩⟩,⟨⟨⟨Z35,(R u52 Z2866 52),Z35,Z35⟩,⟨Z878,Z3881,Z878,Z878⟩,⟨Z1547,Z4148,Z1547,Z1547⟩,Z2278⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3320,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z3955,Z1041,Z1041⟩,Z1733,Z2385⟩,⟨⟨Z525,Z3519,Z525,Z525⟩,⟨(R Z1215 u120 120),Z4020,(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R Z1900 u69 69),(R u52 Z2544 52)⟩,⟨⟨(R u70 Z679 70),Z3735,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1412,Z4084,Z1412,Z1412⟩,(R Z2062 u120 120),Z2729⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u123 (R u121 Z3041 121) 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z3907,Z921,Z921⟩,⟨Z1571,(R Z4164 u120 120),Z1571,Z1571⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),(R Z3972 u120 120),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,Z2411⟩,⟨⟨Z568,Z3575,Z568,Z568⟩,⟨Z1281,Z4036,Z1281,Z1281⟩,(R u70 Z1940 70),(R u52 Z2597 52)⟩,⟨⟨(R u71 Z721 71),Z3769,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1433,(R Z4100 u32 32),Z1433,Z1433⟩,(R (R Z2141 u44 44) u58 58),Z2764⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 Z3200 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z3923,Z954,Z954⟩,(R u128 Z1633 128),Z2343⟩,⟨⟨Z453,Z3412,Z453,Z453⟩,⟨(R u7 Z1118 7),Z3988,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u52 Z1805 52),Z2435⟩,⟨⟨Z609,Z3610,Z609,Z609⟩,⟨Z1325,Z4052,Z1325,Z1325⟩,(R u7 Z1974 7),(R u52 Z2651 52)⟩,⟨⟨Z775,Z3816,Z775,Z775⟩,⟨Z1487,Z4116,Z1487,Z1487⟩,(R (R Z2193 u44 44) u59 59),(R Z2802 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2844,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3863,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1522,(R Z4136 u120 120),Z1522,Z1522⟩,Z2263⟩,⟨⟨(R u71 Z308 71),(R u128 Z3303 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3943,Z1013,Z1013⟩,Z1707,Z2371⟩,⟨⟨Z495,Z3473,Z495,Z495⟩,⟨Z1164,(R Z4008 u120 120),Z1164,Z1164⟩,(R Z1874 u5 5),Z2483⟩,⟨⟨(R u6 Z650 6),Z3696,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4072,Z1390,Z1390⟩,Z2022,Z2701⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3885,Z886,Z886⟩,⟨Z1553,Z4152,Z1553,Z1553⟩,Z2289⟩,⟨⟨Z368,Z3327,Z368,Z368⟩,⟨(R Z1051 u69 69),Z3959,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1743,Z2389⟩,⟨⟨Z530,Z3531,Z530,Z530⟩,⟨(R u57 Z1226 57),Z4024,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1909 6),Z2551⟩,⟨⟨(R u7 Z691 7),Z3746,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1416,Z4088,Z1416,Z1416⟩,(R u57 Z2072 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z164,(R u128 (R u123 Z3084 123) 128),Z164,Z164⟩,⟨Z929,Z3911,Z929,Z929⟩,Z1576,Z2330⟩,⟨⟨Z425,Z3378,Z425,Z425⟩,⟨(R u70 Z1091 70),Z3976,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,Z2415⟩,⟨⟨Z577,Z3583,Z577,Z577⟩,⟨(R Z1292 u58 58),Z4040,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1947 70),Z2606⟩,⟨⟨(R u71 Z729 71),Z3776,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1453 u61 61),Z4104,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2158,Z2771⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u52 Z969 52),Z3927,(R u52 Z969 52),(R u52 Z969 52)⟩,(R u1 Z1647 1),Z2351⟩,⟨⟨Z460,Z3422,Z460,Z460⟩,⟨(R u7 Z1126 7),Z3992,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1832,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z616,Z3632,Z616,Z616⟩,⟨(R Z1344 u59 59),Z4056,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1979,(R u52 Z2655 52)⟩,⟨⟨Z784,Z3825,Z784,Z784⟩,⟨Z1499,Z4120,Z1499,Z1499⟩,Z2201,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2849,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3873,Z856,Z856⟩,⟨Z1529,Z4140,Z1529,Z1529⟩,Z2267⟩,⟨⟨(R u71 Z312 71),(R u128 (R Z3312 u120 120) 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3947,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1720,Z2377⟩,⟨⟨Z503,Z3489,Z503,Z503⟩,⟨(R Z1187 u32 32),Z4012,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1881,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1402,Z4076,Z1402,Z1402⟩,Z2033,Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 (R u121 Z3027 121) 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3899,Z896,Z896⟩,⟨Z1562,Z4156,Z1562,Z1562⟩,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3335,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z3963,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1748,Z2395⟩,⟨⟨(R Z550 u44 44),Z3563,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1234 57),(R Z4028 u120 120),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1918 6),Z2586⟩,⟨⟨(R u7 Z700 7),Z3757,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1420,(R Z4092 u32 32),Z1420,Z1420⟩,(R u57 Z2080 57),Z2753⟩⟩,⟨⟨⟨Z190,Z3158,Z190,Z190⟩,⟨Z937,Z3915,Z937,Z937⟩,(R u128 Z1620 128),Z2334⟩,⟨⟨Z434,Z3385,Z434,Z434⟩,⟨(R u70 Z1099 70),Z3980,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,Z2422⟩,⟨⟨Z583,Z3595,Z583,Z583⟩,⟨Z1309,(R Z4044 u120 120),Z1309,Z1309⟩,Z1952,(R Z2620 u59 59)⟩,⟨⟨Z739,Z3789,Z739,Z739⟩,⟨(R Z1475 u89 89),Z4108,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2167 u105 105) u122 122),Z2785⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3237 u59 59) u61 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,(R Z3931 u120 120),Z980,Z980⟩,(R u1 Z1655 1),Z2357⟩,⟨⟨Z469,Z3433,Z469,Z469⟩,⟨(R u71 Z1139 71),Z3996,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1847,Z2463⟩,⟨⟨Z625,Z3642,Z625,Z625⟩,⟨(R Z1348 u59 59),Z4060,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z1994 71),(R u52 Z2659 52)⟩,⟨⟨Z792,Z3830,Z792,Z792⟩,⟨Z1508,Z4124,Z1508,Z1508⟩,Z2251,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2856 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3877,Z872,Z872⟩,⟨Z1533,Z4144,Z1533,Z1533⟩,Z2272⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 (R Z3316 u120 120) 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z3951,Z1034,Z1034⟩,Z1725,Z2381⟩,⟨⟨Z510,Z3501,Z510,Z510⟩,⟨Z1194,Z4016,Z1194,Z1194⟩,Z1889,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3719,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1406,Z4080,Z1406,Z1406⟩,Z2042,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 (R u121 Z3037 121) 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3903,Z905,Z905⟩,⟨Z1566,Z4160,Z1566,Z1566⟩,Z2311⟩,⟨⟨(R u1 Z386 1),Z3351,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z3967,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1760,Z2401⟩,⟨⟨Z554,Z3569,Z554,Z554⟩,⟨Z1274,Z4032,Z1274,Z1274⟩,(R u6 Z1924 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3762,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1426,(R Z4096 u32 32),Z1426,Z1426⟩,Z2124,Z2757⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z948,Z3919,Z948,Z948⟩,Z1627,Z2339⟩,⟨⟨Z443,Z3401,Z443,Z443⟩,⟨Z1105,Z3984,Z1105,Z1105⟩,Z1798,Z2431⟩,⟨⟨(R Z601 u5 5),Z3602,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4048,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1967 7),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R Z763 u32 32),Z3803,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4112,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2181,Z2796⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u123 Z3255 123),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,Z3935,Z998,Z998⟩,(R u65 Z1673 65),Z2361⟩,⟨⟨Z474,Z3441,Z474,Z474⟩,⟨(R u71 Z1148 71),Z4000,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1851 u116 116),(R u128 Z2469 128)⟩,⟨⟨Z633,Z3660,Z633,Z633⟩,⟨Z1375,(R Z4064 u32 32),Z1375,Z1375⟩,(R u71 Z2002 71),(R u52 Z2663 52)⟩,⟨⟨(R u1 Z802 1),Z3840,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1512,(R Z4128 u120 120),Z1512,Z1512⟩,Z2255,Z2815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2824,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3860,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1518,Z4133,Z1518,Z1518⟩,Z2260⟩,⟨⟨(R u71 Z301 71),(R u128 Z3297 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1003 u116 116),Z3940,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1698,Z2367⟩,⟨⟨Z484,Z3470,Z484,Z484⟩,⟨(R u71 Z1156 71),Z4005,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1863,(R u128 Z2478 128)⟩,⟨⟨(R u6 Z644 6),Z3686,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1384,Z4069,Z1384,Z1384⟩,Z2016,(R u52 Z2671 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u52 Z2871 52),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3882,Z880,Z880⟩,⟨Z1549,(R Z4149 u120 120),Z1549,Z1549⟩,Z2280⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3321,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z3956,Z1043,Z1043⟩,Z1736,Z2386⟩,⟨⟨Z526,Z3521,Z526,Z526⟩,⟨(R u57 Z1220 57),Z4021,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1901 u69 69),(R u52 Z2545 52)⟩,⟨⟨Z682,Z3737,Z682,Z682⟩,⟨Z1413,Z4085,Z1413,Z1413⟩,(R Z2063 u120 120),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u123 Z3050 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3908,Z925,Z925⟩,⟨Z1572,Z4165,Z1572,Z1572⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3373,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1079,Z3973,Z1079,Z1079⟩,Z1774,Z2412⟩,⟨⟨Z574,Z3578,Z574,Z574⟩,⟨Z1283,Z4037,Z1283,Z1283⟩,(R u70 Z1941 70),(R u52 Z2600 52)⟩,⟨⟨(R u71 Z723 71),Z3771,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1434,(R Z4101 u32 32),Z1434,Z1434⟩,(R Z2142 u58 58),Z2767⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3209 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u52 Z955 52),Z3924,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1634,Z2345⟩,⟨⟨Z454,Z3413,Z454,Z454⟩,⟨(R u7 Z1120 7),(R Z3989 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1821 u44 44),Z2437⟩,⟨⟨Z610,Z3611,Z610,Z610⟩,⟨Z1328,Z4053,Z1328,Z1328⟩,(R u7 Z1976 7),(R u52 Z2652 52)⟩,⟨⟨Z777,Z3817,Z777,Z777⟩,⟨Z1488,Z4117,Z1488,Z1488⟩,(R (R Z2194 u44 44) u59 59),(R Z2803 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2845,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3864,Z845,Z845⟩,⟨Z1523,Z4137,Z1523,Z1523⟩,Z2264⟩,⟨⟨(R u71 Z309 71),(R u128 Z3306 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1015,Z3944,Z1015,Z1015⟩,Z1710,Z2372⟩,⟨⟨Z496,Z3475,Z496,Z496⟩,⟨Z1167,Z4009,Z1167,Z1167⟩,(R Z1875 u5 5),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z651 6),Z3707,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1391,(R Z4073 u120 120),Z1391,Z1391⟩,Z2023,Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3886,Z889,Z889⟩,⟨(R Z1555 u32 32),Z4153,(R Z1555 u32 32),(R Z1555 u32 32)⟩,(R Z2297 u61 61)⟩,⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z3960,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1744,Z2390⟩,⟨⟨Z533,Z3534,Z533,Z533⟩,⟨(R u57 Z1229 57),Z4025,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1912 6),(R u52 Z2553 52)⟩,⟨⟨(R u7 Z694 7),Z3749,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1417,Z4089,Z1417,Z1417⟩,(R u57 Z2074 57),(R Z2749 u113 113)⟩⟩,⟨⟨⟨Z187,(R u128 (R u123 Z3085 123) 128),Z187,Z187⟩,⟨Z931,Z3912,Z931,Z931⟩,Z1585,Z2331⟩,⟨⟨Z427,Z3380,Z427,Z427⟩,⟨(R u70 Z1093 70),Z3977,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,Z2419⟩,⟨⟨Z578,Z3589,Z578,Z578⟩,⟨(R Z1293 u58 58),Z4041,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1949 70),Z2607⟩,⟨⟨(R u71 Z730 71),Z3778,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1454 u61 61),Z4105,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2161,Z2776⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3928,Z972,Z972⟩,(R u1 Z1649 1),Z2353⟩,⟨⟨Z463,Z3424,Z463,Z463⟩,⟨(R u7 Z1127 7),Z3993,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1834,(R Z2459 u64 64)⟩,⟨⟨Z618,Z3633,Z618,Z618⟩,⟨(R Z1345 u59 59),Z4057,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1988 71),(R u52 Z2656 52)⟩,⟨⟨Z787,Z3826,Z787,Z787⟩,⟨Z1500,Z4121,Z1500,Z1500⟩,(R u123 Z2202 123),Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3874,Z860,Z860⟩,⟨Z1530,Z4141,Z1530,Z1530⟩,Z2268⟩,⟨⟨(R u71 Z313 71),(R u128 Z3313 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3948,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1721,Z2378⟩,⟨⟨Z504,Z3491,Z504,Z504⟩,⟨(R Z1189 u32 32),Z4013,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1883,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1403,(R Z4077 u32 32),Z1403,Z1403⟩,Z2034,Z2712⟩⟩,⟨⟨⟨Z88,(R u123 (R u121 Z3028 121) 123),Z88,Z88⟩,⟨Z898,Z3900,Z898,Z898⟩,⟨Z1563,Z4157,Z1563,Z1563⟩,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3337,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3964,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,Z2396⟩,⟨⟨(R Z551 u44 44),Z3564,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1235 57),Z4029,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1920 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3758,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1421,(R Z4093 u32 32),Z1421,Z1421⟩,(R u57 Z2081 57),Z2754⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3178,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3916,Z939,Z939⟩,(R u128 Z1622 128),Z2335⟩,⟨⟨Z437,Z3386,Z437,Z437⟩,⟨(R u70 Z1100 70),Z3981,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1794,Z2424⟩,⟨⟨Z590,Z3596,Z590,Z590⟩,⟨Z1312,Z4045,Z1312,Z1312⟩,Z1958,(R u123 Z2637 123)⟩,⟨⟨Z746,Z3793,Z746,Z746⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4109 u120 120),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2168 u105 105) u122 122),Z2786⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 (R u123 Z3243 123) 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z983,(R Z3932 u120 120),Z983,Z983⟩,(R u1 Z1656 1),Z2358⟩,⟨⟨Z471,Z3434,Z471,Z471⟩,⟨(R u71 Z1142 71),Z3997,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1848 u116 116),(R u128 Z2464 128)⟩,⟨⟨(R Z627 u69 69),Z3644,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u123 Z1355 123),Z4061,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u71 Z1997 71),(R u52 Z2660 52)⟩,⟨⟨(R u1 Z795 1),Z3833,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1509,Z4125,Z1509,Z1509⟩,Z2252,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2857 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3878,Z873,Z873⟩,⟨Z1534,Z4145,Z1534,Z1534⟩,Z2273⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3317,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z3952,Z1035,Z1035⟩,Z1727,Z2382⟩,⟨⟨Z521,Z3505,Z521,Z521⟩,⟨Z1200,Z4017,Z1200,Z1200⟩,Z1890,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),Z3722,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1407,Z4081,Z1407,Z1407⟩,Z2048,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 (R u121 Z3038 121) 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,Z3904,Z907,Z907⟩,⟨Z1567,Z4161,Z1567,Z1567⟩,Z2317⟩,⟨⟨Z391,Z3352,Z391,Z391⟩,⟨(R u6 Z1071 6),Z3968,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2404⟩,⟨⟨Z555,Z3570,Z555,Z555⟩,⟨Z1275,Z4033,Z1275,Z1275⟩,(R u6 Z1925 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1428,(R Z4097 u32 32),Z1428,Z1428⟩,Z2135,Z2758⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3184 u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z949,Z3920,Z949,Z949⟩,(R u128 Z1628 128),Z2340⟩,⟨⟨Z448,Z3403,Z448,Z448⟩,⟨Z1110,Z3985,Z1110,Z1110⟩,Z1799,Z2432⟩,⟨⟨(R Z602 u5 5),Z3603,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4049,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1968 7),(R u52 Z2648 52)⟩,⟨⟨Z768,Z3805,Z768,Z768⟩,⟨(R (R Z1480 u89 89) u125 125),Z4113,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2183,Z2797⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u128 Z3291 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z999 u116 116),Z3936,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨Z477,Z3443,Z477,Z477⟩,⟨(R u71 Z1150 71),Z4001,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1852,(R u128 Z2471 128)⟩,⟨⟨(R u6 Z635 6),Z3661,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1377,Z4065,Z1377,Z1377⟩,(R u71 Z2003 71),(R u52 Z2664 52)⟩,⟨⟨(R u1 Z804 1),Z3841,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1513,Z4129,Z1513,Z1513⟩,Z2256,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3861,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1519,Z4134,Z1519,Z1519⟩,Z2261⟩,⟨⟨(R u71 Z302 71),(R u128 Z3300 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3941,Z1004,Z1004⟩,Z1701,Z2368⟩,⟨⟨Z490,Z3471,Z490,Z490⟩,⟨Z1158,Z4006,Z1158,Z1158⟩,Z1866,(R u128 Z2480 128)⟩,⟨⟨(R u6 Z647 6),Z3689,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1385,Z4070,Z1385,Z1385⟩,Z2017,(R u52 Z2673 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2883 u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3883,Z882,Z882⟩,⟨Z1550,Z4150,Z1550,Z1550⟩,Z2281⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3323,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z3957,Z1045,Z1045⟩,Z1741,Z2387⟩,⟨⟨Z527,Z3522,Z527,Z527⟩,⟨(R u57 Z1223 57),Z4022,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1904 u69 69),Z2547⟩,⟨⟨Z686,Z3739,Z686,Z686⟩,⟨Z1414,(R Z4086 u120 120),Z1414,Z1414⟩,(R u57 Z2067 57),Z2736⟩⟩,⟨⟨⟨Z161,Z3052,Z161,Z161⟩,⟨Z926,Z3909,Z926,Z926⟩,⟨Z1573,Z4166,Z1573,Z1573⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u70 Z1086 70),Z3974,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,Z2413⟩,⟨⟨Z575,Z3579,Z575,Z575⟩,⟨Z1286,Z4038,Z1286,Z1286⟩,(R u70 Z1944 70),(R u52 Z2601 52)⟩,⟨⟨(R u71 Z726 71),Z3773,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1450 u61 61),Z4102,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2143 u44 44) u58 58),Z2768⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3211,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u52 Z961 52),Z3925,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1640,Z2346⟩,⟨⟨Z457,Z3415,Z457,Z457⟩,⟨(R u7 Z1122 7),(R Z3990 u32 32),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1826,Z2439⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,⟨Z1334,Z4054,Z1334,Z1334⟩,(R u7 Z1977 7),(R u52 Z2653 52)⟩,⟨⟨Z778,Z3823,Z778,Z778⟩,⟨Z1490,Z4118,Z1490,Z1490⟩,(R (R Z2195 u44 44) u59 59),(R Z2805 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2846,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3866,Z847,Z847⟩,⟨Z1525,Z4138,Z1525,Z1525⟩,Z2265⟩,⟨⟨(R u71 Z310 71),(R u128 Z3309 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z3945,Z1019,Z1019⟩,Z1715,Z2374⟩,⟨⟨Z500,Z3479,Z500,Z500⟩,⟨Z1176,Z4010,Z1176,Z1176⟩,Z1879,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z653 6),Z3708,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4074,Z1395,Z1395⟩,Z2025,Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3896,Z892,Z892⟩,⟨(R Z1558 u32 32),(R Z4154 u120 120),(R Z1558 u32 32),(R Z1558 u32 32)⟩,(R Z2299 u61 61)⟩,⟨⟨(R u1 Z373 1),Z3331,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),Z3961,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1746,Z2392⟩,⟨⟨Z548,Z3545,Z548,Z548⟩,⟨(R u57 Z1231 57),Z4026,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1914 6),(R u52 Z2554 52)⟩,⟨⟨(R u7 Z695 7),Z3750,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1418,(R Z4090 u32 32),Z1418,Z1418⟩,(R u57 Z2076 57),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z188,(R u123 Z3088 123),Z188,Z188⟩,⟨Z933,(R Z3913 u32 32),Z933,Z933⟩,Z1586,Z2332⟩,⟨⟨Z431,Z3382,Z431,Z431⟩,⟨(R u70 Z1095 70),Z3978,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,Z2420⟩,⟨⟨Z579,Z3591,Z579,Z579⟩,⟨(R Z1294 u58 58),Z4042,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1950 70),Z2610⟩,⟨⟨(R u71 Z732 71),Z3786,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1462,Z4106,Z1462,Z1462⟩,(R (R Z2164 u105 105) u122 122),Z2779⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3929,Z978,Z978⟩,(R u1 Z1650 1),Z2354⟩,⟨⟨Z466,Z3425,Z466,Z466⟩,⟨(R u7 Z1129 7),Z3994,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1838,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z619,Z3635,Z619,Z619⟩,⟨(R Z1346 u59 59),Z4058,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1991 71),(R u52 Z2657 52)⟩,⟨⟨Z789,Z3827,Z789,Z789⟩,⟨(R Z1502 u32 32),Z4122,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R Z2218 u105 105),Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2853 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3875,Z863,Z863⟩,⟨Z1531,Z4142,Z1531,Z1531⟩,Z2269⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 (R Z3314 u120 120) 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z3949,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1722,Z2379⟩,⟨⟨Z506,Z3495,Z506,Z506⟩,⟨Z1190,Z4014,Z1190,Z1190⟩,Z1884,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),Z3716,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1404,Z4078,Z1404,Z1404⟩,Z2038,Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 (R u121 Z3029 121) 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z3901,Z900,Z900⟩,⟨Z1564,(R Z4158 u120 120),Z1564,Z1564⟩,Z2304⟩,⟨⟨(R u1 Z382 1),Z3339,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z3965,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1754,Z2398⟩,⟨⟨(R Z552 u44 44),Z3566,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1269,Z4030,Z1269,Z1269⟩,(R u6 Z1921 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3759,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1424,(R Z4094 u32 32),Z1424,Z1424⟩,(R u57 Z2083 57),Z2755⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z3917,Z945,Z945⟩,(R u128 Z1623 128),Z2336⟩,⟨⟨Z440,Z3388,Z440,Z440⟩,⟨(R u70 Z1102 70),Z3982,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1795,Z2429⟩,⟨⟨Z596,Z3598,Z596,Z596⟩,⟨(R (R Z1317 u89 89) u122 122),Z4046,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1962 7),(R u123 Z2638 123)⟩,⟨⟨Z752,Z3795,Z752,Z752⟩,⟨(R (R Z1477 u89 89) u125 125),Z4110,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2169 u122 122),Z2787⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 (R u123 Z3244 123) 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z989,Z3933,Z989,Z989⟩,(R u1 Z1659 1),Z2359⟩,⟨⟨Z472,Z3437,Z472,Z472⟩,⟨(R u71 Z1144 71),Z3998,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1849 u116 116),Z2466⟩,⟨⟨(R Z628 u69 69),Z3645,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,Z4062,Z1365,Z1365⟩,(R u71 Z1999 71),(R u52 Z2661 52)⟩,⟨⟨(R u1 Z798 1),Z3835,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1510,Z4126,Z1510,Z1510⟩,Z2253,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u52 Z2860 52),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3879,Z875,Z875⟩,⟨Z1545,Z4146,Z1545,Z1545⟩,Z2274⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3318,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,(R Z3953 u32 32),Z1037,Z1037⟩,Z1730,Z2383⟩,⟨⟨Z522,Z3512,Z522,Z522⟩,⟨(R Z1212 u120 120),Z4018,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1892,Z2511⟩,⟨⟨(R u70 Z676 70),Z3724,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1409,Z4082,Z1409,Z1409⟩,(R Z2060 u120 120),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 (R u121 Z3039 121) 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z3905,Z913,Z913⟩,⟨Z1569,(R Z4162 u120 120),Z1569,Z1569⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3353,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z3970,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,Z2409⟩,⟨⟨Z557,Z3572,Z557,Z557⟩,⟨Z1277,Z4034,Z1277,Z1277⟩,(R u70 Z1935 70),Z2594⟩,⟨⟨(R u71 Z717 71),Z3765,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1430,(R (R Z4098 u32 32) u120 120),Z1430,Z1430⟩,(R (R Z2138 u44 44) u58 58),Z2761⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 Z3198 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z950,Z3921,Z950,Z950⟩,(R u128 Z1629 128),Z2341⟩,⟨⟨Z450,Z3408,Z450,Z450⟩,⟨(R u7 Z1113 7),Z3986,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1800,Z2433⟩,⟨⟨(R Z604 u5 5),Z3606,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1321 u122 122),(R Z4050 u32 32),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1971 7),(R u52 Z2649 52)⟩,⟨⟨Z771,Z3806,Z771,Z771⟩,⟨Z1481,Z4114,Z1481,Z1481⟩,Z2185,(R Z2800 u120 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u128 Z3293 128),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1000 u116 116),Z3937,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R (R Z1687 u105 105) u113 113),Z2363⟩,⟨⟨Z478,Z3445,Z478,Z478⟩,⟨(R u71 Z1152 71),Z4002,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1857,(R u128 Z2473 128)⟩,⟨⟨(R u6 Z638 6),Z3663,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1378,Z4066,Z1378,Z1378⟩,(R u71 Z2004 71),(R u52 Z2665 52)⟩,⟨⟨(R u1 Z808 1),Z3854,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1514,Z4130,Z1514,Z1514⟩,Z2257,Z2820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474032 ok2474032)
