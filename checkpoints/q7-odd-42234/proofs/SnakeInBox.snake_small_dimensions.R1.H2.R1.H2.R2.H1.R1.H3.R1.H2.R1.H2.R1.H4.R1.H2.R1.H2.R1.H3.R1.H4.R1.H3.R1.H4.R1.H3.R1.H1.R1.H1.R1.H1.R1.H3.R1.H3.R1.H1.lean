import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153061708850118878) (lf 286739) (lf 286739)) (node (lf 56628003266595) (lf 15301640209) (lf 56628003266595) (lf 56628003266595)) (lf 1564735) (lf 68725987057755)) (node (node (lf 270353) (lf 3178801) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 123157516910646) (lf 7315365933) (lf 7315365933)) (lf 13356277955) (lf 1153045214564843680)) (node (node (lf 2214797321) (lf 3539303) (lf 2214797321) (lf 2214797321)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (lf 12175328519692063703115) (lf 1062978719843958954)) (node (node (lf 12819095703) (lf 15301910628) (lf 12819095703) (lf 12819095703)) (lf 106115288719513) (lf 132506252353737) (lf 132507057856721))) (node (node (node (lf 172037) (lf 1157564758855909568) (lf 172037) (lf 172037)) (node (lf 89462576903014139050622984) (lf 109961363914776) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691372719) (lf 1008927827197329564)) (node (node (lf 801725406134829203) (lf 3178813) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (lf 125907571876035) (lf 128108474425541)) (node (node (lf 828750302635278472) (lf 3424633) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846776247694688404) (lf 131956697071716) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315529805) (lf 132507057873101)) (node (node (lf 123705863938201) (lf 10200743943) (lf 123705863938201) (lf 123705863938201)) (lf 9150449853405433594024) (lf 120960574849172) (lf 1859763))) (node (node (node (lf 1122313) (lf 3178761) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 109962437656616) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588483047582) (lf 140202833862863)) (node (node (lf 117108525703317) (lf 3227973) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446959) (lf 139650862661696) (lf 62126769446959) (lf 62126769446959)) (lf 56630687948871) (lf 1612349146650951718)) (node (node (lf 981871590655615122) (lf 3441023) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7010591510958326464662) (lf 16644014200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5436465223) (lf 62129856897071)) (node (node (lf 12013887651) (lf 15033171975) (lf 12013887651) (lf 12013887651)) (lf 102816351084699) (lf 8120885333) (lf 1153058410315186360))) (node (node (node (lf 1679517) (lf 3358995) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 117659824472116) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744801) (lf 53332555735073)) (node (node (lf 118207768879251) (lf 3277149) (lf 118207768879251) (lf 118207768879251)) (node (lf 7084346957107568115856) (lf 14227914836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 114912455614661) (lf 1117024664621220008)) (node (node (lf 14832345237) (lf 12214902838) (lf 14832345237) (lf 14832345237)) (lf 66524279136281) (lf 16040714439) (lf 1144045712696787118)) (node (node (lf 125905424130211) (lf 12080783412) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311901) (lf 8120967193) (lf 8389500989)))) (node (node (node (node (lf 1204357) (lf 1148553160883421374) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 15704662122) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956091) (lf 68725987057693)) (node (node (lf 1319057) (lf 3391797) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 131953610063926) (lf 15906218155) (lf 15906218155)) (lf 15235342531) (lf 15369789603)) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387139475112755220) (lf 136354072559706) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 120410282221763) (lf 68727060930667)) (node (node (lf 1318945) (lf 15704563818) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 8855446076609906933904) (lf 141303419314385))) (node (node (node (lf 1220741) (lf 3162371) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145800) (lf 123155503644696) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200686117023) (lf 1826911)) (node (node (lf 46731190509587) (lf 3350935) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702695) (lf 139650460008506) (lf 11879702695) (lf 11879702695)) (lf 117111747322053) (lf 130307766132901)) (node (node (lf 50029859659795) (lf 3539321) (lf 50029859659795) (lf 50029859659795)) (node (lf 11437260579666835849238) (lf 15704342630) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 132507057823949)) (node (node (lf 8264866511433774596240) (lf 12214255623) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9150449853405299277976) (lf 52232641372183) (lf 16712130743))) (node (node (node (lf 110512261243017) (lf 3178765) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289417) (lf 123156577386536) (lf 128104984289417) (lf 128104984289417)) (lf 35738222010417) (lf 122610245099679)) (node (node (lf 7822122132367603810436) (lf 3342663) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91880723694654925561987088) (lf 123158724870216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118211393167559) (lf 132506789388457)) (node (node (lf 4093911069) (lf 1089543) (lf 4093911069) (lf 4093911069)) (lf 9076653869361651826838) (lf 6375989319) (lf 110621361574202983892762670)) (node (node (lf 29139809902627) (lf 15704342535) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844155546) (lf 6510272537) (lf 140754200363192))) (node (node (node (lf 1302673) (lf 3162395) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 12080431156) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728417) (lf 141302345490653)) (node (node (lf 118208171532435) (lf 3490145) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855301943827363070096) (lf 14228095060) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 114912455614601) (lf 131407546245323)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 31339638497305) (lf 62128917192783) (lf 1657386792662171728)) (node (node (lf 99517413531813) (lf 12483436602) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187765) (lf 122610379350219) (lf 8523604031)))) (node (node (node (node (lf 1335431) (lf 141304358904033) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 1187964) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956063) (lf 123709890978005)) (node (node (lf 1543675923) (lf 3522869) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 105565599039546) (lf 12684992677) (lf 12684992677)) (lf 55530505150531) (lf 1876069)) (node (node (lf 88520954912905) (lf 3408241) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996995733) (lf 15033221216) (lf 103915996995733) (lf 103915996995733)) (lf 129206509461699) (lf 62129722662957)) (node (node (lf 53330676293661) (lf 16644087928) (lf 53330676293661) (lf 53330676293661)) (lf 101716973658265) (lf 5704818709) (lf 9445818464107210014928))) (node (node (node (lf 73735) (lf 3227907) (lf 73735) (lf 73735)) (node (lf 101716705222823) (lf 131951596797976) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866543) (lf 105784551419033653416149022)) (node (node (lf 46732801187861) (lf 3473729) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 119859653066816) (lf 12819226795) (lf 12819226795)) (lf 7822338331541218279556) (lf 1062977070778040484)) (node (node (lf 102814874558611) (lf 3391869) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 17046683750) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 1080994218401956012)) (node (node (lf 2617548835) (lf 12886007872) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 135254830145734) (lf 1144050661371592886))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 131952670539816) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238511067168) (lf 140202699579551)) (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 131954818023496) (lf 132503030849709) (lf 132503030849709)) (lf 963883583378350214) (lf 136905372803273)) (node (node (lf 10805813403) (lf 1187973) (lf 10805813403) (lf 10805813403)) (lf 31339772813353) (lf 14027448523) (lf 140203907735759)) (node (node (lf 29140078370853) (lf 1015815) (lf 29140078370853) (lf 29140078370853)) (lf 35738222026805) (lf 6510256201) (lf 1024059))) (node (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 12080611380) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 141302345474257)) (node (node (lf 7895918115861830975622) (lf 3424613) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 125358687682646) (lf 12148170899) (lf 12148170899)) (lf 128106595131529) (lf 130307900137643)) (node (node (lf 6375858207) (lf 14228168788) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 114912858317001) (lf 132507192107241)) (node (node (lf 6641602578041397330052) (lf 13422960712) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 122060556427466) (lf 141304358953151)))) (node (node (node (node (lf 1597603) (lf 141303956250817) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 98966247473176) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691405495) (lf 121510733455517)) (node (node (lf 12013707411) (lf 3473719) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 195719848296484)) (node (node (lf 6789122479188201341064) (lf 3539313) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996881045) (lf 15033401440) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 68726792429613)) (node (node (lf 106113677910169) (lf 17046741118) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184553) (lf 14765695172) (lf 9445818464106941382832))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 128104447402121) (lf 98967321215016) (lf 128104447402121) (lf 128104447402121)) (lf 7084410014100092207262) (lf 123710025195679)) (node (node (lf 99516339626131) (lf 3457347) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 128655746220096) (lf 16040583343) (lf 16040583343)) (lf 8412670172896167501956) (lf 196819964190790)) (node (node (lf 120407194820755) (lf 3506557) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642742935) (lf 139653681234026) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 62129856929895)) (node (node (lf 15235063971) (lf 14228185172) (lf 15235063971) (lf 15235063971)) (lf 103916399583387) (lf 1108007568553853078) (lf 141303956299961))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (lf 106115691389105) (lf 9371950412022486253726)) (node (node (lf 47832446984211) (lf 3490133) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751766697) (lf 117661971955796) (lf 106114751766697) (lf 106114751766697)) (lf 40136939708425) (lf 1117024664621449416)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 35737953558553) (lf 13893198023) (lf 1144046262788374734)) (node (node (lf 88253503491431971867082756) (lf 10200743953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221977645) (lf 5704851481) (lf 876635))) (node (node (node (lf 1695919) (lf 3408169) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 109963377180726) (lf 4094042157) (lf 4094042157)) (lf 9445602263833815416992) (lf 1153045214564942032)) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (lf 1044945627757707400) (lf 129207851638955)) (node (node (lf 14966595743) (lf 14630821978) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 132506252353743) (lf 132507192074417)) (node (node (lf 1368103) (lf 14630469649) (lf 1368103) (lf 1368103)) (lf 864795044787683484) (lf 120960977551514) (lf 140204310388959))))) (node (node (node (node (node (lf 548883) (lf 1153061708850118846) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 15302008932) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244535) (lf 68725718605909)) (node (node (lf 401425) (lf 3211569) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 125356540198966) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 1153045214430625952)) (node (node (lf 84626873552489231146975240) (lf 3178861) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33538661720085) (lf 14630568026) (lf 33538661720085) (lf 33538661720085)) (lf 113813212455107) (lf 1071985919098699946)) (node (node (lf 14966579351) (lf 835589) (lf 14966579351) (lf 14966579351)) (lf 136902151184567) (lf 8265082710607389065360) (lf 132507057856689))) (node (node (node (lf 303109) (lf 1157564758855778496) (lf 303109) (lf 303109)) (node (lf 10920724719606218145828) (lf 116558433779736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691372703) (lf 1008927827197264028)) (node (node (lf 1220629) (lf 3277117) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 131953878499386) (lf 7449468967) (lf 7449468967)) (lf 117111747289283) (lf 128108474425509)) (node (node (lf 828750302635262088) (lf 3449251) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846777897163456660) (lf 136354743648356) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 132507057873069)) (node (node (lf 123708011454621) (lf 10201653272) (lf 123708011454621) (lf 123708011454621)) (lf 9150449853405433594008) (lf 120960574849172) (lf 16510632114))) (node (node (node (lf 40134926082057) (lf 3211529) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (lf 9371806279240076607646) (lf 140202833862815)) (node (node (lf 117110136316053) (lf 3342661) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737416605737) (lf 116561655005256) (lf 35737416605737) (lf 35737416605737)) (lf 98530627489893313900199942) (lf 1612349146650951718)) (node (node (lf 981886983952629915) (lf 3473791) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9076653869361651925158) (lf 139654620758136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449747535) (lf 69826438324327)) (node (node (lf 15235113123) (lf 15033491552) (lf 15235113123) (lf 15235113123)) (lf 7010609527555859234970) (lf 5839167513) (lf 140754200477880))) (node (node (node (lf 1679533) (lf 3391763) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728441) (lf 6510223393)) (node (node (lf 100615985504407) (lf 3318163) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855234388183685070992) (lf 128657088397396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595147973) (lf 1925227)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 35737953542185) (lf 16040845519) (lf 1974385)) (node (node (lf 99517413499043) (lf 12214255633) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 8120770585) (lf 8389369917)))) (node (node (node (node (lf 1335429) (lf 141304358969585) (lf 1335429) (lf 1335429)) (node (lf 96218610196643) (lf 16107315312) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211759) (lf 68725718556749)) (node (node (lf 1450129) (lf 3424565) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 136351656640566) (lf 11879686309) (lf 11879686309)) (lf 15235375299) (lf 15772442819)) (node (node (lf 88520954929289) (lf 3309935) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387141674136010772) (lf 14630748250) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 129206375243971) (lf 68726792478821)) (node (node (lf 35736342749209) (lf 16107044869) (lf 35736342749209) (lf 35736342749209)) (lf 106115288703145) (lf 8855446076609772716176) (lf 141303419314353))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218129416) (lf 125354526933016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 105015911309487) (lf 53332690034767)) (node (node (lf 46732801122323) (lf 3375425) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 109964048269376) (lf 12819243183) (lf 12819243183)) (lf 125907840344261) (lf 128108474179749)) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396149973103861798) (lf 16107044966) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 13758980293) (lf 132507057823917)) (node (node (lf 8265006124671624773776) (lf 12214919222) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1531963) (lf 1540282755446259734) (lf 17114783959))) (node (node (node (lf 6198790635083801870468) (lf 3195149) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 125355600674856) (lf 128105521160329) (lf 128105521160329)) (lf 96716463925156082222497824) (lf 140202699612367)) (node (node (lf 7822230218758660702340) (lf 3408201) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91882494582086001678942224) (lf 125357748158536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118211393151171) (lf 136904835899593)) (node (node (lf 6241394717) (lf 1106053) (lf 6241394717) (lf 6241394717)) (lf 9076653868811560468630) (lf 7449731143) (lf 140203907735787)) (node (node (lf 55528088969251) (lf 15704580202) (lf 55528088969251) (lf 55528088969251)) (lf 846779546229620890) (lf 8120885321) (lf 1040509))) (node (node (node (lf 1433745) (lf 3178785) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (lf 141300197695665) (lf 141302345490641)) (node (node (lf 118209782145171) (lf 3514795) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282405043) (lf 139652204838996) (lf 12282405043) (lf 12282405043)) (lf 128106595147913) (lf 131407546245291)) (node (node (lf 4228128799) (lf 13422362629) (lf 4228128799) (lf 4228128799)) (lf 66524279119913) (lf 62128917192781) (lf 1657386792662171696)) (node (node (lf 125905692598437) (lf 12885426193) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187757) (lf 122610379350171) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 141304358904001) (lf 1597575) (lf 1597575)) (node (lf 783718705347707014) (lf 17046683665) (lf 783718705347707014) (lf 783718705347707014)) (lf 69823216705591) (lf 123709890977997)) (node (node (lf 1234000593027235859) (lf 3359031) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 55531042021443) (lf 59930162274341)) (node (node (lf 101715631349909) (lf 3441009) (lf 101715631349909) (lf 101715631349909)) (node (lf 99517816152213) (lf 128657893703776) (lf 99517816152213) (lf 99517816152213)) (lf 129207314800843) (lf 68727060930637)) (node (node (lf 53330676293657) (lf 1015813) (lf 53330676293657) (lf 53330676293657)) (lf 136901614280873) (lf 51132995510293) (lf 9445818464107210014896))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 136349643374616) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866527) (lf 123710025195735)) (node (node (lf 86321931657363) (lf 3522881) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452267) (lf 123158187999296) (lf 16040452267) (lf 16040452267)) (lf 8412634141899923931268) (lf 1044961022799544484)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091763) (lf 131957099724906) (lf 105015777091763) (lf 105015777091763)) (lf 14832771277) (lf 1067481769849749676)) (node (node (lf 11208532131) (lf 13422362631) (lf 11208532131) (lf 11208532131)) (lf 105016045559963) (lf 122060220711062) (lf 2039929))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 11275305000) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208974138999439392) (lf 8265145767599913156766)) (node (node (lf 30238650343447) (lf 3244369) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783081) (lf 136352864600136) (lf 106114751783081) (lf 106114751783081)) (lf 963883583311200390) (lf 136905372803241)) (node (node (lf 10537361557) (lf 10200743941) (lf 10537361557) (lf 10537361557)) (lf 31339772813337) (lf 14027448519) (lf 140203907735727)) (node (node (lf 55528357437477) (lf 1106044) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026797) (lf 8120967253) (lf 1040491))) (node (node (node (lf 1695879) (lf 3227943) (lf 1695879) (lf 1695879)) (node (lf 1053944578930204834) (lf 139650057355316) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 9445602264933595545760) (lf 123709890896033)) (node (node (lf 7896026202252887867526) (lf 3457381) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550856883) (lf 14362132566) (lf 12550856883) (lf 12550856883)) (lf 1044949476249747652) (lf 131407411962059)) (node (node (lf 10805829787) (lf 14362001413) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 132505178595533) (lf 132507192107185)) (node (node (lf 8412490009117514285188) (lf 14227767313) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138605) (lf 999920078253801626) (lf 141304358887647)))) (node (node (node (node (lf 873787397950718084) (lf 141303956119745) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 100065759117336) (lf 1384489) (lf 1384489)) (lf 106115691405487) (lf 123709890928845)) (node (node (lf 10403111059) (lf 3506487) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 123157785346106) (lf 3288719399) (lf 3288719399)) (lf 97926090784102505085681668) (lf 1603340847750348836)) (node (node (lf 720660063086346376) (lf 3252619) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846777897163571364) (lf 139653010145376) (lf 846777897163571364) (lf 846777897163571364)) (lf 1679437) (lf 110016824881924623630434348)) (node (node (lf 123705863954585) (lf 1187847) (lf 123705863954585) (lf 123705863954585)) (lf 136902151184537) (lf 120960574849172) (lf 9445818463007429755056))) (node (node (node (lf 1237127) (lf 3514795) (lf 1237127) (lf 1237127)) (node (lf 101716705222821) (lf 100066832859176) (lf 101716705222821) (lf 101716705222821)) (lf 9371810785588751548590) (lf 123710025162959)) (node (node (lf 117108525670547) (lf 3490115) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 131954281152576) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1630279) (lf 196819964190758)) (node (node (lf 120409073901723) (lf 3539325) (lf 120409073901723) (lf 120409073901723)) (node (lf 135802505322663) (lf 136355548954736) (lf 135802505322663) (lf 135802505322663)) (lf 15906611405) (lf 69826572574827)) (node (node (lf 11476983971) (lf 14362402902) (lf 11476983971) (lf 11476983971)) (lf 105015911276715) (lf 1108007568553853078) (lf 136905775456441))) (node (node (node (lf 1417349) (lf 3260687) (lf 1417349) (lf 1417349)) (node (lf 96218878664867) (lf 105565196386356) (lf 96218878664867) (lf 96218878664867)) (lf 106115691389089) (lf 1843297)) (node (node (lf 47832447049751) (lf 3473751) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030833321) (lf 119860995244116) (lf 132503030833321) (lf 132503030833321)) (lf 5436416071) (lf 1117024664621449384)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 66524816023607) (lf 14966972619) (lf 1144046262788374702)) (node (node (lf 88255274378863047984037892) (lf 10201735192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738221977629) (lf 8120868889) (lf 876603))) (node (node (node (lf 927837191354318982) (lf 3424553) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 116560447045686) (lf 7315267629) (lf 7315267629)) (lf 1597507) (lf 1013431976714698912)) (node (node (lf 1677910037) (lf 3424615) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 14362312790) (lf 12550824083) (lf 12550824083)) (lf 1044949476249747592) (lf 1071986469458690250)) (node (node (lf 10671579287) (lf 15033171973) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 123709085556937) (lf 141303419363537)) (node (node (lf 56627600613411) (lf 14630920282) (lf 56627600613411) (lf 56627600613411)) (lf 864795044787617948) (lf 122060489179290) (lf 140204310388927))))) (node (node (node (node (node (lf 548899) (lf 1153061708849987774) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 1187942) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244527) (lf 68725987057749)) (node (node (lf 663569) (lf 3244337) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 12214648886) (lf 11611234469) (lf 11611234469)) (lf 15235326147) (lf 15772459235)) (node (node (lf 88520954929301) (lf 3309933) (lf 88520954929301) (lf 88520954929301)) (node (lf 1387141674337476644) (lf 128657491050586) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 120410416455883) (lf 1941613)) (node (node (lf 14966841503) (lf 1089638) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 8855378520966094717072) (lf 141303419347121))) (node (node (node (lf 565253) (lf 1157564758318907584) (lf 565253) (lf 565253)) (node (lf 10920688686960707141640) (lf 117657945423896) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 140200686117047) (lf 995415378645057692)) (node (node (lf 29138736029715) (lf 3211583) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (lf 125907840311491) (lf 130307497681093)) (node (node (lf 1269787) (lf 3473785) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 15301836900) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 130307900350669)) (node (node (lf 123708011454617) (lf 11275395112) (lf 123708011454617) (lf 123708011454617)) (lf 9150418326558640242840) (lf 1761367) (lf 17114800375))) (node (node (node (lf 79791760533807327459983364) (lf 3227913) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 117659019165736) (lf 101716705222793) (lf 101716705222793)) (lf 1581121) (lf 122610245099727)) (node (node (lf 117110136348821) (lf 3162439) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446957) (lf 117661166649416) (lf 62126769446957) (lf 62126769446957)) (lf 113812943986883) (lf 136905372803301)) (node (node (lf 981886983952621714) (lf 3539327) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653869361651925142) (lf 17046683772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6375989323) (lf 69826438291535)) (node (node (lf 8338730055520019054755) (lf 15301927012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 855787295844221098) (lf 6510272585) (lf 136905708339384))) (node (node (node (lf 918828892453732484) (lf 3522835) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 123157382692916) (lf 129205167038635) (lf 129205167038635)) (lf 106115557105825) (lf 12986944728738600452128)) (node (node (lf 118208171548823) (lf 3342687) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497320592) (lf 131955623329876) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 110514274869385) (lf 7449976939)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542169) (lf 8781650092566125297862) (lf 62129856946225)) (node (node (lf 125905692565667) (lf 12215001142) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 1794139) (lf 1711436585126035516)))) (node (node (node (node (lf 1597573) (lf 141304358969569) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 16644186232) (lf 100616656707747) (lf 100616656707747)) (lf 35738356211743) (lf 68725718556701)) (node (node (lf 1712273) (lf 3473717) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 12214829110) (lf 12685025453) (lf 12685025453)) (lf 1017924579749298371) (lf 15772442787)) (node (node (lf 101715631349911) (lf 3342703) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608667668) (lf 139652607492186) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314784459) (lf 68727060930661)) (node (node (lf 53330676293663) (lf 16107217008) (lf 53330676293663) (lf 53330676293663)) (lf 106115288703129) (lf 1744981) (lf 132506789224625))) (node (node (node (lf 1613957) (lf 3195139) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 10201382936) (lf 97318121824421) (lf 97318121824421)) (lf 105015911309471) (lf 69825498701915)) (node (node (lf 29139004497941) (lf 3408193) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 116561118134336) (lf 16040468655) (lf 16040468655)) (lf 125908377215173) (lf 130307497435301)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103861782) (lf 16643981414) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14832738507) (lf 1080994218402152652)) (node (node (lf 8265006124671624741008) (lf 12482723847) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 11584834534455803985946) (lf 122609976533143) (lf 17114783927))) (node (node (node (lf 7379382255801213173892) (lf 3244301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 11275124776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568176) (lf 140202699612319)) (node (node (lf 7822230220957683957892) (lf 3342667) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 13422608456) (lf 97318524526761) (lf 97318524526761)) (lf 927851487757353094) (lf 136904835899561)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 7449862223) (lf 132507192090831)) (node (node (lf 55528357404707) (lf 16107233392) (lf 55528357404707) (lf 55528357404707)) (lf 855786745484361882) (lf 5839069209) (lf 1024107))) (node (node (node (lf 1695889) (lf 3178789) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 131953475846196) (lf 129205167022243) (lf 129205167022243)) (lf 141300197630113) (lf 123710025113761)) (node (node (lf 118209782210711) (lf 3375461) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550840499) (lf 119861129461846) (lf 12550840499) (lf 12550840499)) (lf 128107132035269) (lf 130307900334283)) (node (node (lf 4228112407) (lf 13422862408) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 62128917192777) (lf 1657386792661942320)) (node (node (lf 125906229469349) (lf 12886089792) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187741) (lf 121510733373595) (lf 141304358953199)))) (node (node (node (node (lf 1335443) (lf 141304358772929) (lf 1335443) (lf 1335443)) (node (lf 819747502366670982) (lf 17046839422) (lf 819747502366670982) (lf 819747502366670982)) (lf 96114251527134608856825886) (lf 123709890977949)) (node (node (lf 10134659219) (lf 3408183) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 116560715481146) (lf 15906349229) (lf 15906349229)) (lf 55530505183301) (lf 195720318328900)) (node (node (lf 101715094446217) (lf 3457393) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447589) (lf 131956428636256) (lf 103916265447589) (lf 103916265447589)) (lf 129207314768067) (lf 68727060930605)) (node (node (lf 87046200935750735069642768) (lf 1089660) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136901614280857) (lf 1531274456545656852) (lf 8892402629997261095088))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 101716168335497) (lf 10201563160) (lf 101716168335497) (lf 101716168335497)) (lf 140200551833775) (lf 123710025195727)) (node (node (lf 99516071190675) (lf 3547567) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226791) (lf 125357211287616) (lf 12819226791) (lf 12819226791)) (lf 8412670170696942895236) (lf 1062975421309026468)) (node (node (lf 120409073885339) (lf 3441021) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107957911) (lf 136355146301546) (lf 101717107957911) (lf 101717107957911)) (lf 15906513101) (lf 1080994217999302828)) (node (node (lf 11476967587) (lf 13422878792) (lf 11476967587) (lf 11476967587)) (lf 103916399648939) (lf 135254830145686) (lf 25233924152))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421881) (lf 9371954918371161129118)) (node (node (lf 47832447000599) (lf 3342673) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 13422788680) (lf 132503030849705) (lf 132503030849705)) (lf 1646665) (lf 132506789159081)) (node (node (lf 12684861595) (lf 10201636888) (lf 12684861595) (lf 12684861595)) (lf 66524279136309) (lf 14966989007) (lf 140203773485263)) (node (node (lf 55528894308389) (lf 17046683655) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311931) (lf 6510256153) (lf 1040475))) (node (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 102266795671606) (lf 1417261) (lf 1417261)) (lf 9445602264933595480224) (lf 141302345474209)) (node (node (lf 7896026205551489900678) (lf 3539301) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388643) (lf 128657222615126) (lf 12282388643) (lf 12282388643)) (lf 936859236700815496) (lf 131407411962027)) (node (node (lf 10805829783) (lf 14362386518) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 123709085573321) (lf 141303419363561)) (node (node (lf 8412526037914533249156) (lf 14228267092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557138589) (lf 122060556427418) (lf 141304358887615)))) (node (node (node (node (lf 1089541) (lf 141303419248833) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405471) (lf 123709890928797)) (node (node (lf 12013723795) (lf 3522871) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (lf 112713432342723) (lf 1603340847750348836)) (node (node (lf 828750302635278484) (lf 3375481) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 846777897163571348) (lf 15301656676) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448837) (lf 110016824868412175078228012)) (node (node (lf 123708011454623) (lf 1105937) (lf 123708011454623) (lf 123708011454623)) (lf 136901614182553) (lf 14765695124) (lf 2023651))) (node (node (node (lf 1368199) (lf 3547567) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 102265856147496) (lf 128104984289445) (lf 128104984289445)) (lf 9371810785588751548574) (lf 140202833862871)) (node (node (lf 117110136283283) (lf 3178821) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 1612349146650951718)) (node (node (lf 120409073868947) (lf 3359103) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802505322647) (lf 16107143280) (lf 135802505322647) (lf 135802505322647)) (lf 8707854109071898132676) (lf 69826572574823)) (node (node (lf 12013854883) (lf 14630469639) (lf 12013854883) (lf 12013854883)) (lf 105015911276699) (lf 6510272597) (lf 141303956185273))) (node (node (node (lf 1679493) (lf 3293455) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 109963242962996) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744825) (lf 6510338129)) (node (node (lf 87421443301523) (lf 3490135) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607917) (lf 123159530176596) (lf 132504104607917) (lf 132504104607917)) (lf 5436416069) (lf 1080992018976014504)) (node (node (lf 14832378013) (lf 12080685108) (lf 14832378013) (lf 14832378013)) (lf 31339772715033) (lf 16040714443) (lf 1080995317913600174)) (node (node (lf 95119098552483) (lf 11275477032) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311925) (lf 8120967241) (lf 745531))) (node (node (node (lf 1187857) (lf 3457321) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 117659958689846) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 1153045214564941984)) (node (node (lf 3825410071) (lf 3457383) (lf 3825410071) (lf 3825410071)) (node (lf 6863008549520194945170) (lf 139652339056726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1044949476249731208) (lf 1071986469458690218)) (node (node (lf 12819095707) (lf 15033475168) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 132505178579145) (lf 132507191877809)) (node (node (lf 56628003282983) (lf 15033171985) (lf 56628003282983) (lf 56628003282983)) (lf 851282596235411612) (lf 1810525) (lf 140204310257855))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1153061708313116862) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 15704342545) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356244511) (lf 68725987057741)) (node (node (lf 1187977) (lf 3375413) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 128655075131446) (lf 12684992683) (lf 12684992683)) (lf 13624729795) (lf 15369789635)) (node (node (lf 84122774184073) (lf 3342701) (lf 84122774184073) (lf 84122774184073)) (node (lf 1387141674337476628) (lf 131956025983066) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 129206509478091) (lf 62129722712165)) (node (node (lf 8191210140627843104918) (lf 15704342533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 8855446076609906966672) (lf 132507057660081))) (node (node (node (lf 1122437) (lf 1157561459784024256) (lf 1122437) (lf 1122437)) (node (lf 10920724715757726105608) (lf 119856968712216) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140200686117039) (lf 1008927826794610844)) (node (node (lf 29139004465171) (lf 3277119) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 12483264570) (lf 11879702699) (lf 11879702699)) (lf 125908377182403) (lf 130307766132933)) (node (node (lf 50029725442067) (lf 3506553) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638307581975) (lf 139653278580836) (lf 34638307581975) (lf 34638307581975)) (lf 7315628109) (lf 130307900350637)) (node (node (lf 7084274890716363292816) (lf 12080701492) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9150449853405433495704) (lf 5839052823) (lf 16712130775))) (node (node (node (lf 79791760605864921497911300) (lf 3326217) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 119858042454056) (lf 128105521225897) (lf 128105521225897)) (lf 35738356260913) (lf 140202699612375)) (node (node (lf 6641530511650192507012) (lf 3227975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446953) (lf 119860189937736) (lf 62126769446953) (lf 62126769446953)) (lf 118210990497987) (lf 132506789388489)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 9076626847213796245654) (lf 7449731147) (lf 110621361578709332567638062)) (node (node (lf 1351717) (lf 1106022) (lf 1351717) (lf 1351717)) (lf 855787295844221082) (lf 8120967255) (lf 1153058410315186360))) (node (node (node (lf 9961593105864873607174) (lf 3490073) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728433) (lf 123710025212113)) (node (node (lf 118209782161559) (lf 3408225) (lf 118209782161559) (lf 118209782161559)) (node (lf 8855301943827497287824) (lf 136353669906516) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035271) (lf 131407546245347)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 66524816023605) (lf 1712209) (lf 62129856716849)) (node (node (lf 125906229436579) (lf 12482723857) (lf 125906229436579) (lf 125906229436579)) (lf 95509714830349899919622172) (lf 6241869899) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 141304358969537) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 1015825) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956087) (lf 105180088500219139439820828)) (node (node (lf 1204243) (lf 3506485) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 139650191573046) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 1053967672365564066)) (node (node (lf 101715094462601) (lf 3375473) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973740181) (lf 125359358771296) (lf 101716973740181) (lf 101716973740181)) (lf 120410416439491) (lf 62129722662989)) (node (node (lf 35736342732825) (lf 16643981317) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184565) (lf 6241820741) (lf 141303419117745))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 128104447402149) (lf 128653061865496) (lf 128104447402149) (lf 128104447402149)) (lf 140200551866551) (lf 69825498701911)) (node (node (lf 46732801155093) (lf 3440961) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 117660629778496) (lf 11745452199) (lf 11745452199)) (lf 125908377247941) (lf 1062977070778040516)) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396146674501730326) (lf 1015910) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906480331) (lf 1080994218402152620)) (node (node (lf 1335331) (lf 12483354682) (lf 1335331) (lf 1335331)) (lf 105016045559987) (lf 135804116066455) (lf 16577650871))) (node (node (node (lf 7379454313395251101828) (lf 3260685) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 128654135607336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779568160) (lf 140202699579599)) (node (node (lf 7822230220957885309060) (lf 3490127) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 128656283091016) (lf 106114751783085) (lf 106114751783085)) (lf 963880284776317062) (lf 128108474212521)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 35737953558581) (lf 100949364644900102929465414) (lf 132507192090799)) (node (node (lf 55528894275619) (lf 16644104312) (lf 55528894275619) (lf 55528894275619)) (lf 1548349) (lf 8120885273) (lf 1024091))) (node (node (node (lf 1302663) (lf 3195173) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 136351522422836) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 141302345490593)) (node (node (lf 6715326495144419672198) (lf 3391845) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 123159664394326) (lf 12148170915) (lf 12148170915)) (lf 114912455598217) (lf 130307900334251)) (node (node (lf 6375596055) (lf 14227767301) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 101553310987325458780586000) (lf 1657386792527724592)) (node (node (lf 125906229502117) (lf 13422362641) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 122610245001371) (lf 141304358953183)))) (node (node (node (node (lf 1597587) (lf 141303956250849) (lf 1597587) (lf 1597587)) (node (lf 819750800968704134) (lf 92369177608216) (lf 819750800968704134) (lf 819750800968704134)) (lf 96114251522628260181950494) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3424567) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 195720318328868)) (node (node (lf 101715631349897) (lf 3482023) (lf 101715631349897) (lf 101715631349897)) (node (lf 103916265447573) (lf 136354475212896) (lf 103916265447573) (lf 103916265447573)) (lf 981897982156300482) (lf 68726792429645)) (node (node (lf 123705863954589) (lf 17046683653) (lf 123705863954589) (lf 123705863954589)) (lf 106115288604825) (lf 121510330671253) (lf 9445818464107209818288))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (lf 140200551833759) (lf 140202833862875)) (node (node (lf 117108257235091) (lf 3391811) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 12885737536) (lf 16040452263) (lf 16040452263)) (lf 8412670172895966150788) (lf 1062977070777794724)) (node (node (lf 102815008776339) (lf 3473789) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 15704490090) (lf 105015777091735) (lf 105015777091735)) (lf 14832738501) (lf 1957999)) (node (node (lf 12013838499) (lf 14227767303) (lf 12013838499) (lf 12013838499)) (lf 103916399648923) (lf 135254360244374) (lf 141303956300009))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 100067638165556) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744829) (lf 9371954918370892693662)) (node (node (lf 30238650327059) (lf 3391829) (lf 30238650327059) (lf 30238650327059)) (node (lf 132504104607919) (lf 139651399532616) (lf 132504104607919) (lf 132504104607919)) (lf 44535120453701) (lf 136904835670185)) (node (node (lf 14832345243) (lf 11274616837) (lf 14832345243) (lf 14832345243)) (lf 35737953558569) (lf 16040730831) (lf 140203773485231)) (node (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 8120868937) (lf 1040443))) (node (node (node (lf 1695903) (lf 3375401) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 105565330604086) (lf 3288703013) (lf 3288703013)) (lf 9445602264933327044768) (lf 141302345375905)) (node (node (lf 7896026205551422750854) (lf 3359079) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388627) (lf 131955757547606) (lf 12282388627) (lf 12282388627)) (lf 8560226109437932765320) (lf 131407411765419)) (node (node (lf 12819112095) (lf 14630469637) (lf 12819112095) (lf 12819112095)) (lf 106115288719541) (lf 132505178595529) (lf 132507192074449)) (node (node (lf 8412526040113556504708) (lf 14362484822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 864795044787683500) (lf 999920078253801626) (lf 141304358756543)))) (node (node (node (node (lf 73733) (lf 1157564758855909600) (lf 73733) (lf 73733)) (node (lf 31339370061863) (lf 105563317338136) (lf 31339370061863) (lf 31339370061863)) (lf 140200686117051) (lf 1008927827197329612)) (node (node (lf 12013756563) (lf 3391803) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 12483084346) (lf 7449485359) (lf 7449485359)) (lf 117111478853827) (lf 130307766132963)) (node (node (lf 828746454143238280) (lf 3408249) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 828761849185206420) (lf 128658162139236) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241787981) (lf 132507057873125)) (node (node (lf 106113677893785) (lf 1187975) (lf 106113677893785) (lf 106113677893785)) (lf 7084382990303170461848) (lf 14295793812) (lf 2023603))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 101716168319113) (lf 105564391079976) (lf 101716168319113) (lf 101716168319113)) (lf 9371810785588751483038) (lf 123710025162911)) (node (node (lf 99516339658901) (lf 3195205) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622121) (lf 12885917760) (lf 35737416622121) (lf 35737416622121)) (lf 56630687883331) (lf 196819494158374)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135801968320663) (lf 139654083887216) (lf 135801968320663) (lf 135801968320663)) (lf 1695823) (lf 62129856897103)) (node (node (lf 15235080355) (lf 14630838362) (lf 15235080355) (lf 15235080355)) (lf 105015911211163) (lf 5839167561) (lf 140754200477928))) (node (node (node (lf 1417373) (lf 3326223) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (lf 106115691323553) (lf 6510321745)) (node (node (lf 100615582834835) (lf 3195229) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607913) (lf 125358553464916) (lf 132504104607913) (lf 132504104607913)) (lf 12101424440460528091144) (lf 1117020815994978472)) (node (node (lf 12684861589) (lf 12214255621) (lf 12684861589) (lf 12684861589)) (lf 66524279136297) (lf 14966972615) (lf 1144046262788145326)) (node (node (lf 99517145063587) (lf 12080021521) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311917) (lf 6510157849) (lf 8389501021))) (node (node (node (lf 139273) (lf 3522857) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 119858981978166) (lf 7315234853) (lf 7315234853)) (lf 1450199766641705027) (lf 9445746397716005126304)) (node (node (lf 2214797333) (lf 3506535) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 123159932829786) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 1071986469458493610)) (node (node (lf 14966579355) (lf 15301640197) (lf 14966579355) (lf 14966579355)) (lf 106115288719529) (lf 132506252353741) (lf 141303419347177)) (node (node (lf 56628540153895) (lf 15033573472) (lf 56628540153895) (lf 56628540153895)) (lf 864795044384964764) (lf 53332555817045) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c419885e999b1e8437e4ccb827a17ea643cc81190d331665f897e99630df43e24c578902133207ec0fd18ae03542e785c90b9a32c44af4c5781a225cc662898f18ae30ba662c0d1198a25ca664ccaf197d33166628c2e998f04f41e64cc58f4e264c3e789771987191c2da4cc18e52019243fc83d10fd21ee491887a9963263c4bd896b186232c265fc02500461a6265ec1f9044d31663d6842518b132ee5b7888a99731cf435c4cb7897a1afa65ac73d0d75320620c8c8099670bcc21783c699631ea40128023003e1f0c3df838707061b44365895712ce262c4bf82c704561a64657cc9f10f132b615a807a995722b42274ca986fa1f0a653cca31159228645083e698ff008c00f86d718fd32961c787c2989f313c3da4ca392662222650c6330b69327e49988ee993b0cac5c3887690cf23ac4334c9b8f4e16d264cc6d10f7d325e30d8c9589521662649c893127e22aa490c837124121a6440892b10d1324641f891d0f69323e4c186d703fe255a646c83712421ed2645c6d7188d315e3d585e118ae25ea644c64f00f5321e3eb8962990b1c3434b4c8385e61eb41a28463078d3206179834498ff089c4ab4c7d97ca1afa63dc7510af21e5a63cc92518ef2f9435d4c75895e0192639c7a905d60df41a24c71907221f2637c64518db144c2fd4c6b8f56315a634c91f18cf24cc4984c658f4e318e40d87be98c30e3c3e04c5f80460084184832b18bb2e1c4434c5b883e2df262cc2eb06ee0d1262bc63d0b69315616f847898a714542fd4c518c2217d2448c83d1121313e48f8c4d926622241844c4b85d60de41a348d990762362624c80f185d235e49988d6988f0e4c3e24c458d32310e5e8888c988314ec3114c3f8b6a18f43198c3d932e1f544bb4c3b923a24f649f893c98731ae461bcc11123930d64908923122530ce32385ba98632034617c9970f96264a616c2f705ea006a439c91b10e530ae1c187c09853256c01180210611309e3638c25895a13f2611c38f10321f02463c8591236231a610c4bb0d71307e40a863d0d01307617587a906fa0d1a60dc8170f7d30660ff8982982f0f5c1824c1586a207fc1848c138d7e221c608c93f11ed303e24b8698981b1e9440687c298171c4c38a805098130fcc0324c078d661ac429c872b00c9301635986b10a7212c2600c5611801300e136870298030ae403d4bff8f4a202c4004bfd8a2a09b400d4ba197422fee58987cd16312fe629785f897ef0d3c16381ff03aa1aec5fac22317e723dc49f887697e30edc2fa4bef886610c403d4bed8d121e8a5f5c8ef1266247a5f4c0db01b22dd25f3c89917cb245c47e4be3877e17ea5f0c30517bf071c35a4bc5813a1e8a5e1c7ab086619444044ba196322f145d0826b04da09944ff89c312fa1f2c3e78b1b15fe1454289850d003601ec0328bc3027a0bec2198163078d2f761e38bdb830a17d25e1cbc5174209ac13689ff138625f43e587cf16362bfc28a8bc300362f6609e85f497af10741e34bd58b7e2b225e9c9250d2a2f4641c88f2979f03541964bcd83fe0caa5e2cba9178a2e84135826513fe270c4be8b190f9e2bfc09d813d026a2f0c5cf8b9100ca17c45e5c53b0df52f263d58b46978b2f142fd8ba68ddf1bbc3d14bc5974209ac5e28ba6978f0f1c3cf8802978b27fc4e18ba917871934325807a978320d44448306977f1bd44014bbd89522d1a5ddc6d70f7d2ee635a86af0d9a07c25dbc887170720fc5c14b8d800e075c5c64ba197522ee45d08bb70f420f344ff89c3086610c403d8b190f9e2bfc32585fa97732e845db87a1079a27fc4e18ba3163610cc218807b0a262e9a5dbc9c313fe2e8c58d8bb9173e1c0c5d0897d176e2c643e78aff0a2601ec2188bab07992ee65d18b1b1742270c4be8433079a0be417d801b176e2c643e78aff0c9a17ea5dbc515174d2eae17c82fb00352e864ff89c312fa2eac0aa8ba7027604f45c88ba1176b1bf438182950a5e01925d5cbab027a2e9a5d9c48f0b3d2ec626385b6975b028c2cf4bab92fa270c5c88bab05f2006c5d389ff138604ec28a870317432c643e58ba0975725f44e18b9113fe0f140be8bab0dfa1c0c2978bad00362e9c09a851300ca01ec1498baf856a07125d6c9ff138614542888aff00f61f542188b1a975705f44ff89c3057201ec3aa8ba997462c6a5d3caff174b1f3c58c4ba38f962c625d0cb1b173f1d5c3aa807a973b215c5cdc051105f20bc4254b998e722c425cbcb11172b1ce435d48299052001a5c9c68b0a2a1c025c8c68b0d1a006a5c7c007171b0144414892b10912e2e1958b89923a2e1e49f8892970b128c2cc4b8391ee1ae25c0c51316ff192c2f84b7d85da0fa41e34b7b898a2de6287848c96ef193c5a34b75840608145b9c00700ce20b4496885696e3215c0334b6f906e24d25b6c48509061bea5b5c4fb09f214c42c34b69841e01ec043808913b60e140904b6789761afa5b2c0e70b6d2d8e05e859e96c3129c2cf4b5f8186167a5aec0c3063d2d665ac8b5096b70d9c53b4b5996a62d640f68a7706e228ea5accb5306be0d6c0f68a3e96af2d1c2cc84ad16ab2d5457785dd15892d562e385cb15912d4e1a6831b16a32d3c53b836714ad2d3e1aa835b14b52d3657885c7161d2d1e5a38b4b96922b642e38adc9693174c2e08aee968f2b9c57c85bd162d) (ReplayFast.packedGroup 6 0x234044808700da267c02989511a3e170c4ed811b019a005c69284d309f63482692c9f513ee0234043806d133e015c4a88d2d096e16fc69289f09a5b1b2c6904d2b83aa1a6268fc3951a3d34a616382289a4f12ec27a483b93ee27d441d8d238b7a27fa41dc9f513ee34744fa86290cd2348c4fb8d1f0112021c02989511076037c1c480cd024520ee06889f513ee0234044808700d2267c02b895113ca03dc00b809502460d341ce89dd19ee226c41d88dd0b5616fc25d89f109f61b2c25b84f49a4702240438069133e348c6938a0d195203d41ca81229a4f17044fb4d2589a613d2691c9f700d2267c04a80f71a3a32a63d48ca89a4316fc4f84d1f8b86276a68ec5c11419346e163876a9a271b4468989f09a3306e43d14d178e6e1ae268ac3930f81344e02b80550d221ccc046808b0f2e1cdc66c8a049a232fac34b4d0f8a3217ea619c7ab186522ce34787a2907b20f44594d0d926a342e41b88f10d2d2dbe5b788f09a130df4175831a9a0f15b43b44d058ada1dba681c37708f1087610e844c892b125434a4d0181aa33fe201832c99fb07fc35f4b8997120cb267dc2ef05e2006a67cc83f112633de1978cf583fe2812679c3cf063533c63838694905b24b44164ceb83222e765ce806699d303541974ce7897a15b4672c7691706243a66fc40d01b60cb266ec18d081a114266ac39304ad260e045808906ce0d544c189ec998b02b41834cbd87a2113a643c1f90d7531fe1b38c5987a20c12424c84900a130fe0ea8c0e905718a4316882a987b28243e68a1096d3107c23a498f892e1a52415c5f113f520a641588289307260c4f2498b8f9a28224c1c42508ed25fe057830692f7310c34b43f9890614ac25b43f787f2017c1fb4973813a03ba4b5c5350a621aba4b3c37f0685257e29b84b092b714dc25b49578112023434089fe92a7015402b808d0e661e6a479c7510aee1e62110c425100903f61cb81a502410086068897312ce0884010895701fa0dac4ad835f12be31644cb834d190d21f660c888881fb03f44a9898312d623cc4af895b06f621f24b9c22112e6256c010895706e223ca4b9c973044200844ab8371130621f6010895704420344011801f12d61ed44af892505d620e41a3887d197925ce07e895304420dec4af802112ae0dc44c1896b844200844ab8023003e07fc113887d1072232e49287b4804300844b582211196172c4b948cb9196034461f48cb804225ac11085dd12f50086465897304422da407e8953009225fc4ad8221004600844c7898b189d263e11088cb12e6171c4bd48cb81fa254c024822101a2232c0908c7f12de30f44b381a5131d30f64a680d101fa254c02488cb0242047c0ac85b502f211140d58ca10c7a30f2647c2b704a931fe06880fd12a60124465811f024225fc4ad8221129a251c00e85b7016e132426385b5003605e403d820b18fe259c169824d036e0d1c4af835511e531fe110836711e5312e3cd82ad0f21232e1a6802312fe256c465822092ff08844bf897301fa254c1c8804901a2047c0618b698b8225ba4bfc0fd12a603440248391023e030c4b7822112fe263e2e9897a92ff088407e895301a201241c8811f016a04840cd81a512ce31fc367897f197e23bc41a891f16d2263c3da4b6981fa03444a38c4b16d213242db4c7f98fe13ec33685b898ff25344a3801d0992131c03d801b03be31261058252986308341a3498f86b6257a4c5c34d044203f44a980d10242047c0d280c312ce0d9c4ad48f38442008c465c021189d137e4448835044b247c3da4221931e08841a6822511e61f0a112c98f11e6263c618897b1892259c11080d1004a008c00f822512b60d8c4ab8c7f0d9a1b5c369897f12d6262c34c856d11de20d446584df0b8a12ec2db897298ff263c1108c5f869a1f12112c98f186225ec624896704420d340688ce7044a25ac62f85c512e5317e068898f044231244b3834d19ce08944b58cd5191e25ba112c023003e322c3688cc512ae262c4778357058e20d44af8879183a07e41124221931e03f44a9822111e6008c0108c2f12b60c2444488350f8621e41c4839d12be317c4ab4c2f872a1f0a110c98f044223ce3d28c2e8443263c6248967004a008c010822118fe256c184888911e6223263fc98f044230c44bd80d118fe33ac4b985c512d531fe4c78c490442034466a8c7f12de323c4b548f3906a20e443c88f319be1a644c5897f0d9a33944ab4c8f8ba2264c4bd87cb101a265a63fcc7f03f2323c6744cd5931e03f44a980d1129a337466a899684430884673c7c5131d08864c78c4912ce03f44a9802300420e541c4839d12b6257c1108956998b1b2c6624cd18e962ffa62fc023003e339a60cc93310f108861848889106a21e44568221132e103c60c8c5e8443008c00f880b13160b1c110832719a21132677cc43061933b649f88ec99d7322c63f8957130607e40ff8ce9983a257a673cc19044d3396011801f19c1338e148831e99c30b1c1154cc9982223b263fc6cb199231fa66fc6c5198933761ca8c0d0f4e030c2da811d0b3a19440ae81aa999333244bf4cdb90b624244534cd9897a1ae266bc6850f4533564a3801d0fae1f543e9896312ee261c17687a31722334e05e813d014133461ee8992999f165c1904c5587163152472c2ed07d20c6a42fc8e51067)) (q (ReplayFast.packedGroup 6 0x14c02b862713fe28444f686ef0bfa267c02a89511416209c4c58b910d0a04f450185fb0e1a1be41e583cf07fe1f9467c893113b620d41ac8193195533de00b813d1a1d2ff627a89f0925f1bbc036806b00ae014c5fe892f10161e94407880d101227b431186270eba284437785fd133e015c02a895119ee0f141798bab05da27946c689e1069e1c1439a83dd094e1f9441bc935106e222c5d6830699ef267c4a886f50dd61e8c6c68baa925f1bbc506892f1022284467b89fe9a3b1c1c34b492f925e1eac63489f7141a347440a8d7a9a3b28346ca882698d327ec3e78a10925f2ff4377806b00d20154029880918d20f141e38d1d0282005449787a29a3b04f46be87a298d31bbc4048a0d00da01ac17689e11a3a205450889ed07ba36143ae82ed13c20bcc4f28355133e25445d586ef0bfa363438287b518d21f9268eca0d0dde34744044d97893e1b626c8c0d10659363628a8b93078217ea68ec2ed13c20bcc4f28355133e25445d587a10e6e1bbc02b805500a6189c3118d1d0a2a28142fd87b5078224745c9883f0e6a23dc2538c2109193476036806b0eb92ff6377806d00d6267c02b805500a625445fe879f17560bb41db880907fe204c40a86230bf614543ae4bfd8dde01b402b805500a634744f083ff1026203c40a8463141a188c6c88a11079e17f4044808700d2267c4a8879d0f5a1fb43d589e506aa1ed448f8835111224c418387e501461f343828a090dfa1bec1dc8bfd0142048c07a4d1d942234744068811141a36343d589f70f9e27ec6cac6110b8227d26c6c6ef00da015c02988091b1636343124d8b9b1628426c9c70d0d293476377806d00ae014c3118d1d10161e946c8c8091b1b1e8c6be8017027a17ec1e686f70a3135f6036806b133e25445c8875c9a3b27fc1f48a11141a34744134d558f5616d268ec6ef19ef35dc40487ab1077171c4fb46ef907635544fb8d8d141a1bbc67c8d7d13b52efe2e489fe925f1bd413846ef8dde27944978d211b1a28343d2806900ae015402983ff1a3a27a465982f3085e17ac0a08623002a19a403580550f460f145df82708ddf24bc4f6883b1b1a28345088d211aaa27dc2fe8089010e01b4034805500a61bbc33487f70fe627fc32985e90bd617242e289db13e233e44f083ff07ba0d3c67b8935106e222c18283070146167c09184ad073a280c0ea89dc99f3022404383951ad130660e386968ddf17f441d8d5513ee28446c68a0d1a421e9449789ed0dde282c3df87c3069a36444ed8c2f073a27844ee83dd058e30644f885c519f130663658a05140607fc38681d50fca088c60c89309b2335544fb8d7d942220ec2e48cf99b1627fa497cd21142235f46aa89f71a4236345068d8f13ca203c045808900aa014c23b8475069a0e3c1cc839b07fa27744ed80d51b2233e44974d919a420f3c3778a0b142217f43f287cd0f9e1c143868a0913f6280c34285e91a260ed43804d8f901e022c0448425070611da6c6cd5513ee35ec508883b1b1718446c2c7cf13f536061b387b49a2717a43d18d098ff21bea377cd211aaa27dc3778669101627fc2e38a0c99ef1f943e687d10e0a28244f486fb0f420f1a377ca111a4235544fb85fd011a022c02a805319ee27b437789e50f5a36145068d8b0d8a1b4c50189dd1b1a36044978935107e20dc47b88f11a261d2c4018797085e1c141fd8d570d2e27840e38d089b1b28441ee8ca913c1362e3d687be9b0b28446bb87ad011a022c3cc8d85123e20d44988d8107aa27a46c3c42f100536163da85cb06e23612377c5fd1aaa27dc6908cf713da2844046808b1b1628346c687990f2e361c48f8835126236041e783dd07aa1f343e789e113d228244fd82ed0bd60f1c1e587fd0ddd36366bb8a109b1728446bb87a5011a022c3cc86d30da228144ee89f103fe0d5c25e88030d7e362620088389b0f1ed42e5835f1b0b27c436a89dc99ef284467b8d7d883e35e63e889e899ef35e44f28a110116022423b8475069a0f3c6c0892f1afa20fc506889307320e6c4ee89db01aa33da6c1c1ff065d3606046808b0fca1f343828d7f94121d2c3cb4d7d8f9e27ec31b8d7b8b8e27fa6bcca110f5a10944018d778e96262a6bac7a70f8535ce034899f021202540774d71927e243a6b7c2ed078d35b620083cf08dd35ae0448087069a0d541b089e113b635a60618122991b323449a4d559aaa34826b3c089010e359607383890241358e39c86b89ac317844ed4c038d1a300a68bc4bb1a2d2ece0518bb29abf177c4ed4d5d817a0c8269ec089010e0d341ad83731a7a27926adc3a101860e9a6accd370f45355e0ea8696907323f441c8899065533b60ff81d506561a5c67688929aab191c02980570c7a188a6a9c6f5079935462e98a0c9a9f1d7c37d4d4d8e0a1a52463c8c700cd352e36b89dd1a9307fc35d48979246225a6a3c9411a8b248c47d4c0f83aa0c146218c0e8b23164434c4d438112021c1a6836d1a79350639e8a049a7f028c2ca4d3d93b634ee0738120907720ec02b80530c4e18cc3124d3984061aea69bc015002e1a3a69ac1ff13b934ce244848509ed34c60448087069a0dcc09089da9a5f27a468ec7d1142120ee4fa89f71a3a015c029883b0cd2189a41dc83b1a4b34943e14d2d8f962852692c7a51a43285468fc7cb142120ee41d89f713ea) (ReplayFast.packedGroup 6 0x1f3c5718adb173e394e32388089b6f26e44b887cd1b6e2b8a728c7ab0e6e20243238e4f8f9e2b6a3e3cad90f4e1b5c3e34e4d891e38fe25d8e3e9c9705cc0a881a89c932b9c56c8b470b9e288c723c04901f9391656c85cf1445390e57187cd15d139063e68ae29c6738cc3d68e269c7f159c27a4e378d9a1f02719c9f513720dfc64082f30686083c71b8ae71c66389a71ec7691ae335c447b47c79c521f1a71dc6d70f8d38ce4078e329c6f0dfc1798343041a083c64089b913ea25c43d98e3715b22d1c2e585cf1586288c06f80491c32069400d812300f613142ba84fb046611bc71cc3e907da033271bc9b913ea25c407380ed01d6288c03d801b0bc2132c56e8e358c7616c2719c803100a158c0c1807a9c6312ac3574e2f8f962ba2716c3cd078a05545da4cc187d211ba397c72b19811cb639680630e5d38ae4dc89f50fca1f3c3e887cd0bfa2b6c54a8ae30bea04ec5cf492b80ce215444048c5955a2ba44098ae50e6e2b0c4f989b71c56290c3678ae115be1c3434b86950d721da43b5847d0a8209dc16484c3110224ac4624e2b83fe2b82714c80f1c4f2ba4712c7cb15d510f60c0843b830a16d21a4c43d00ea10ea1a0c3490f3e0d02711c2b304e108fe120823f09f9115e2318457068538863d2880b0f7d387e2b687390e121da270ec7b5186e1afa70dc31f0636057c0644e198846038c1a24e1795420f5455c4c05980a385601686b29c270d5c708c4030655383e3d387be9c1b1b4c68a4e0b8fba2c12704c1e10d61381e1ab883983fe20e2656c03d195938163a984311005380e16a87530f313806014802d0b3d37fe2e88aaa9bfb2a4c2e88a9a9bf71e9c64c4df98d8a1ada6fbc6d30f7d37d63ec8a4e9be323d4448830697df01ec5f78df09be710dc6f8c651100937be3ed8af49bd307546f48d569bdb273c03d4deb8f4a1eac57c4855925621526f4cc430609379e25e8cc89bcb120c28c4cc98d72332434a4de3805200b42d04dab82be16726d4c8091002107c4134d77885e0d2a655c1ff06a220e641c86c097232e4450586ef14221f2c50a8d7717fd2ff6163876e972328443778a05172236ac6f14b91925e28145c889f1097a32aa5c8c92f140a28445c885a51b4e36d436b8a0313ba1c346558bfd091e1a5447688ef127e24cc47b89111a961dac4f282c70f9627b46c78a149957284450286b90f9623e450a8933126236a46554bfd811a021c25d84bd17f932ae5088c690dde25444cf87cb0fa21f3450a89e914121e944028cab0f462eac1de8c529b571cf46d54b9194221bbc5c84de38e6e1cf450a8ddd8f4a2002478c923091e23c434a4cfb92a2267c67d4dc9924623c24abc1d5182924be5088957125e35e26e1c80f0f8524be6348dc3141a1bbc4fb87a70b6225444cf8bab090e17ec1de892f1a59255e6348dc3141a28444ab86ef13ee1e9c2da8ddd1bc625444cf8de501c237226f2c7a70b6a022c043806b00d201544a8899f00da015c07780950b3e34b43d385b50136005c00a85b10f4637542fd86850de612cc0fb82191b2a138c128880f073e1f126f1cc691bba370c50686ef13ee1e9c2da895700d601a44cf806d00ae33e407789730136347c50a87a31baa17ec37988091b2a203c41a84389bc320646524ddf8df217ea6eec6ef1b8628345088b91811a022402980570c4e377434049579422370c50686ef1722196c4ab8ddd901a34b25c8ca1113ee370c50687a70dde014c4a8899f00ae189c2da85b11ace03ac68f8a151722031c2cf8481185a37225c8cc6913ee1bbc6e18a0d0f4e16c4034805312a2267c036805719520bac41a87a3027e2e442448d0e9b87370c4fb4ddb93fe18444fa4dd98e863522648cc911125227645a889c9baf0d6c1964dd5802e026c6874dd393b6039c4f24dd18df20f32497c6ef125e20126e7c1ed0499373603480531b97027c09f4c2d92a2267c6164dc785d61e8a4c7c70d131d370e3778dc71b8537263e68db71411371e3d785b501d628444a8899f0f9a1f4450489e91722371617987a29b8728144f28dc301a228443778dc50b621f2c50a8dc90f6a24746e3893f0e6e224c6dc88089b931bbc046808900a6015c6b5835b0c4e27b440a86809b8f12ec61c4dc59b8228426e1ca110dde16d46e0c7ab1a5936fe07789731b7b026c1e34cf599ea27726ddc5d313e936e6200832c9b6f2e443d14db5811a021c4cf806d09f613f424f84d29b670bf43d14db19b4622c26d7c9dd0dae13ea6d6c4bb197228126a1cd6b1a8627926d5ca151b5320d46bc4da78d9630926d2c5dd13fd309604680871849368e48b89149b3301ac0368d989b431eac2d84d9f85e21e8a6cec6c50f35366e2ee89f09b331a143ae4d958f5620026bec32d17d20caa42cc85900cd323648b88fd0d7123a647588e8907f36442da483594223614508892f085e279420f89ed0fe220d44068811141a282c1ad883f191a32ae3d086ef0bfa267c4a887cd14122e44342813d140617ec38686f90fca0f3c1e5483f94221bbc4cf8951107d20d6508892f0fe21bbc4cf8951106a20fe3d18bab077a17ec28a898a906b24bc21789e5083e27b43fa84010dde20d45ff8a0d06b61ed450889ed06b6014c02b86271316247441f88930f421bbc4cf805500a625445c8813d0bf61be41e583ff017a364405048358f42))) (q (q (ReplayFast.packedGroup 6 0x13601c804c835302240d44c01807e3002077c03b01dd03c601d80f081eb00ec07a40f3807603ca10bc03d042d03de01d80f6896300b425840cf8052033a172c08b05c906ae04481aa842b00f410a4219807a0862109c03d042512de01684b6896700b425944b9805a12e20fbc02b03ed07ce01581f283eb00ac0fa41f1805607c2725c0891c9539a60148e689bcb14ac6f243f9805a0fe2748c6cd0f893a3e14182e49d1b1a1439286b09d17064c1b2844e9d13058c3138e8780c60ffa742c5130be13a0e28987009d0315c427a4e7f8a261bea73ec5630aaa1e6273dc7930aae1e6a73cc04909f539de28985649ceb13242d8446788ce107c7134e7386a62f3a736c3990f81396e02481229c671bc42fc4923860a222e491888a9c571e944014e2984ba0aea666c7250df614ac357493182fe0f1a47bc7210e46019242ac2770609119e717846690972154033446795d623dc4258ae708ce2b0c4988add173e32262e58ad8981714dc35a4b9f8f5618f4402493190962b9c23385dd1585245615282a3065523f605683e5060d23de47b8ae890a30144471885091ef38944258ae708ce2b0c40a88f691f72b0c47bc5dd15b923163008ada90af12f4491885691131e4c29a87989097212c713485791f61ae2425c84b1c520e643d287c0909738a4574884b15b2119c56186cd0da62b7c5708ae51c4a12f4574870d0f4a200c39b8cc90d7223dc49f890f09ba1da2425cae91c4a38a43d389b913ea2312235c6330b61119e233839915ce0e5c511846b1c4e173c425482d905a001a425c9b913ea2b643d588c488d7119c1cc8ae7072e288c2e7846707322b9c1cb8a231c6629ec1c58a5f08d60d344258ad91c56086c5708e27088a204c40a8ae515d22b743da8925122e23f448a891f1266222449889b913e625bc4db89f51a7231e40fc820519121fcc66687150e122b8c5cf8167181624b442b888300ce0b242b4876c98171c546054ccd93e625bc6664c89937227d464482bb04d6390263ccc790f6938ae71387371cb5212e233839915ce0e5c51185cf109533363b587691c5615ac1f283e3105f0b24028882f1105212e4258ae51026389a460cccd0789224e48d88c090972b642338e27069a0e645738e3314f60e2c52f87b5123a24fc4498925122e245448f89331262111410d89f312de20545748add0e1a396c39b87f31c561dac3b483e507c615ac028884b125a220c1648e49853a0a6c1954db784d60f12477c3cf0789119e2338db7144623bc73648bf925a22fa477c8ef1cdd36de47784670b4a39bc0248971168e36dc7244e71834a2d1a737c6d70f9139b62e78ae69b6f06940918db708e539ae36b8b469cd3025c0a980cc9ccf06d40fb4e65837a06ec1e24e518092048271ccc5d065d23be4778e269b6f025471c4c8f850a0f12477c4670b4a203c4774bef8e6e2022477c815168d119e2338ae08f8f07e4197446795b226e44fa87c711de1b3c2338e270f56200c4028db70c9e01245f782d3191d119e2338e2705a626e44fa87ab19121fcc2da4c898f563222233c6cf1cbe297c7198a7b1b7e2b9c1aa87b5123e24cc4448e5108ce389a5d5c7d315c5119e51186cf1b7e2b9c7198a7b1cbe297c1aa87b5123a24fc4498925122e23f448f8933111211141d589b913e626dc4fa89710fce204c40a8ae51756119c0fc832f0656034c35d8cdb8e7e1d040338cdb08292eae734846f0f422eac72584a1098e0f24357848d05121bc472cc52f0e613946024811f0242028c2368309038e095a477cad9137227d473288ef1c4e36de3d58803100a158c328863d17de0b4c238847707da06a2477ce650f8e2b647148db71c4e2b9c7198a7b14460d843da8925122e23f448a891f126623bc56f89b913ea204c5728ae90e1a1a5c0e38e59049e07e472886ba9cb31eac15e82d30ed61cdc644cbc3191220226dbcdb71c4d395613683c49b6f1b545728ae71c6629ec511836115be26e44b887ab15d239647338ae9102a1eac4fa8e6908d239546db8651026e061a734c3c71c9611ba72cc70d0f6a249448b8915057a1dac39b8e589ccf2ec45d54e658f8e0124090819915d22b643e58e5515d538ee3d38e3a9cc70bb41e24e61891e1a6272ec7a716d71b5c3e247c795b21f1c5b58e269817212c4378c0b03b602b41844dbf8f4e1f125b5c6cf137227d43d58b6b10062014328863d0c9e2fbc16982b708e211dc12a83ed021606a25b5ce3314f6397c52f86cf01a226e44b8880f102a204c5738ae515d20d543da891f124a24744998917127e222448a8893065e07e45b58dbf1cc2119c6de846f01de0af41698077178605ec3b5875d078e1c143428bab09421aba233c3cf08ce3972730c7ab137227d439b87391786202457180ef12e6193c04d83cd04d601ea5b5cae50f5626e44fa80e500922dac12a8809057a1cdc5cf876b0e122b8a72fc1ed11c92dae32785ad16d5397618281c7049d36fe0ba84691b7d36f617d8dbc8f8f2b7c3e38e269caf131c2d847c795b21eac4dc89f50f8e231640188050ca2191c5cf8adb0fb22b8a3e3ce3314f61f1c5738ad909aa11144098ae515d21c3472b8a2306c21ed448f89251266245c477891511fa1a5c0e38e5b0e6e1dac35d82bd053607e4462824e9cb72ba472ccbc31ca9395e0728ae91cab1eac4dc89f50f9a) (ReplayFast.packedGroup 6 0x3dee36587be9ef302bc7bbc97512aa35d61cd8d749eeb02bc7458f73994e0c1a7b8c68d04c61bf27b7c0b1060d3db6009800f00793dae34287270d693da6387856b0ed13d9e0ea8f6589be0c127b1c88b1ec30c1c7afc0a30b393d762ad8de498bb31744e14f5b98860c22483c71b00a2241a7accf2d0f692d963d78b649eaf07545d9cc9f19461a645d983089eab039c2da4f538d661abc14981f09ea325ac2c14f4f858e11327a6c0e706893d2e0e883049e930b1c4d54f47966615b45674bd59e8e2f5456e4f478b7a3d162e28ac29e871b143584f4187361f22615c7a918553cfe209832c9e7b0b1c6824f3b894e123279cc7a90f853cde3d483890f8527ee4fd8013001e004445c4f35858e2692799c39b0f853cc617a82129e5f249463bc1ff18ed3cb6796837106ce28e2796ca3f06d6296a795c7b51e533ca41af836b14ad3ca651c83551475270e1e889c29e4f097c37f4f258b3e12042db4f238c9e19440094f218aaa157c27d4f1f9dfa12242db4f1d84da38b278dc56b0ad22e7278cc7cd15e93c5e3e689169e2b03141fa831c9e272a1c3858a829e2305fc0a04f0f82f206a2786c72f00ca12bc35a4f0b85660adc0e24f0991ee1bea783c0790ab63c1638189af04dd3c0e3e88f018f9a2a8277fc55f0ab6123277ec03f007616da77dc18301e93be60c986649def157c2694ef58f9e1f345824ef380ee157c07785b69de310242098a769ddf2ce43858b269ddb05fc09f4eeb8e161a5275dcebb16661c2c5904e1580563852774ca3716363b9e2ef8ad69dcb29545988cfd151d3b8e2b186551dc301d43af4edf8ac61d7c76ec0750cad3b6e0158029063d3b663468ed785de1e8a76ac07300de195a769c7750efe1bea768c7d11d9f1f2c5544ecd8d161e8a765c18301e13b267648ecb0bba178c5144ecb959217845104ec9962e28cc2ef8ad29d8f12a427a4ec5893e13d274ecea31d393b0e0c180f697332e645894ec185de1e8c0dc831a9d7f0c7419182ef03e50136043804c9d7b3af451d8359142d3af61b7835714353aee384870d163d3ae609f85f89d6f002400582fc9d6b2a0c4e98a569d67289c06a8a7e9d473a8c57785cf14513ac600c81c10a2e1c0a757c68b0d1a006a756c59f02c216624e7c6ef0c2e273a755c0eb06893aa63e78ea78fa22a62752c2830df93a8e2e385e114493a8649985c713393a7e24184a31ccd273600a82f113993a7658b8af90b9228ca74dca6514c2171c5374e8f80c204fa733c6fb135e1cd24ebc6b5134f06d44d349d383aa305a4e7c5e90c3226bc03249cd817a272e18f831d052207ca4e3c5150a1a17a44e2c4b30b31270e1b189bf83aa0c124ddca7905ea0bdc48449b98d0a129c4dac515091926c636587c4935f1bec14487029357064c1b78452934f0a140f849a588060d5c0ff832b1347324c226499f86ae07fc11485c9003d006e4c6801a933b25d44d1499592e2267a4bcc9691339251e4b08946927f265449f493392fa24ca496c9911259246e4cc891a922f262448b490992da2422475c95d11d5238e4aa88e291bf261446f48dd93022372467c959119d22ee4b288ba917325e445c407b92a201ea45bc951116d22d64a788b48073009c01c402f929200ba454c01d1151252e0158e66809f0a9c747404d804e013a025c0270095011e013804c803f01fc00f403180fe011a00fc031003d011e018804680f7252c03d4013802601ea008c01100f5003e007807a8037273400d49a39376006a4cfc9b9003526764d8801a928f26ac00d493f93a6006a499c9c3003524b64e7801a9237275c00d49179396006a484c9b5003523ae4d3801a91c7268c00d48df938e006a46ec9c50035233e4d2801a917726bc00d48b9937e006a45bc99f003522d64ce801a80e301c400d406f80de006a01fc03f003500f601e801a807300e400d402f805e006a454c947003501ce039801a807700ec00d405191520142423c8a9108d019e4718066909f24244274831921220c2003c91b000d21c648d8870908b246c422489f925a237a437c92d10dd21864998860812724cc04948659266227a429c93f10a5216e45a885a8a9f23ac2a7485d91d62172431c8eb11b911fe48b847e8a9f233c2a7447f917211fa430c8b708fd217645d847e8127218c049485b90ca024a429c8610125019e42e8066909f216c033405190a60142426c84d00a120c64278050800f20c40034cdb8e7a336a5f4c03317d12dd601a8b749ab3027c6ac4b578f662d5a666c6851999254e04589529d331ce466c4c83885e320a74bc39d1cdd39b63668e6c9c330e747284983870238622b7c34d13050b2e04182ca832b02040ca42c981060b220ecc02303b1076e01181da841300d41044207806a081a261c0370985126e012849a808b02142b7401f803e0112023c01f008d3a563658dbe9ccf0a14733443d8f4e10f2749c38f11c93a3e0458e8e9cbf0e2c72f4c57807e315a4afc02d12bd256e016895a92e700ec4b94589811a1622269c03f09a5133e01f84ce89a300fc26844cd807e133225ac02d0969013e01c804e8b1702342c54583811a160a2c3c08d0b0d16160468584818f00a406340cb8052032a064c0290191033601480cc85c7022c17142e181160b82173c08b05cd0ba604582e8834f02240d341ad811206b2025c0390095)) (q (ReplayFast.packedGroup 6 0x2a3c59887a715fa0d340528ad7097a1b0c56085ab073a29540ff86bf11f215142df8aea8a8b0f746338ca30a8a3d82361c7a715fa0e6c2d5c5cd146d02960188b2720ae1e9c57e84ad15d60294560839b0b4f170c51b40a58f4e2bf482b8031164e12b45758b450f522a3c59887bb0f721e741a683dd0b8628dc1ce8a5503fe169c0e380a50609169e358871f0a9b1f3459c40a5911a221c5f28b87065e169c2de8b1b0f9a16043618b390e6e1c7c3c84031968a415c24787a9151e2cc43d38afd069a41641cc839d158228dc1ee9065014a0c1c4468bd100621a52280c58109f500c65a2854d069a1ea43d38afd20ae123c82c839915822a3c1ce8a3701aa0f745989065014a0c1c4438b872046328c45681d70436284c4cb8717110a00c42e68ad680630d343d487a715fa415c24790590436135401885008a9b1c3482845478902134a280c7a9151e0d343d38afd20ae123c82c839915820e7451b80d507ba0c1c4438b87065a1034811888b126a223c43387bb0f72284c4ea899720be040c0c4819316361404382870d0e2e2cfc5cd90610a7e2dc2280c34d0f521e9c57e9057091e41641cc8ac107ba1ee48288545167e11fe2c08682814b075c0e780d507ba284c4ea8997014602bc05680a515d616742808939113623fc2a29023065a1c5c206884d1736001c5b884bf0d72151c2a6847f11b616aa280c0d5142627544cb85010a8a217649a8dc90d2915162fe87e48a03218c385871700a221344668007097e16ac42e85450f9e1402832cb4515820f74247834d20c73114182506195fa0d3408181930b862c6c5758581093e1e6c269824509f5417e056818f020522161ee8843108a2e6c442818f0596114a82ccb31151e284c4ea8a5503fe075434c88ed11ea30445c3887f1dca1aec1978227097a130448a80db01aa3fda82bc7a9151e0bfc59887bb0f721e7c3ce834d168a415c1ce839b14aa2b040ff905907ba0c14446888718e22f945c3832b0802100c554905f164e37a4382870d04461aec59f82bd0e6e1e4a82fc6b31ea607944d383c5079a41760aa83fea0b3071c0ea905897832f0444a50598d662c9a82bca3720ae1e9c57e87a9151e035417f8b31069a2d1482c88870b862e1c575832f065a167c75681ff08023ecc52a839920b62b042018aa8a0b71e7c1e383cd050e0ffa82cc7bb0f3a0d341848307038e0f743598ac1164e0e640ea8a54a0ab0f1c14383cca0a31ea45478b310f4e2bf41a68a1313aa1f448278a5507320e745608a3707ba414434a848f20ae0c1c445893520a9415e05180af0b3e2baa82ac3dd20a21a5424787e50bfa1664829c5c315d5414647a8bd1112224dc18387e5014602bc2fe859d15d5413e6ab8de903fe23b41ee8c11170e1aec197832b02da336a826c3d51e69412e3b48c350f6941260b9867aa08f07b4358504583aa342a807d00f0d29410e68d9041993e244281fc32d20461034425503d90be18447d985f5138e17e281dc179034d40e61be837b1d3940de21783c4a06b1f445d08a9aa06727fc008800f12652e360e78b8ca06310dc078502f86fa0d0a816cd710ed540ae1c688e4a053203c6ba5027902a2e7a812c17b01dd408e19682a1065d4086052830692470f741b28922a03f20647cd4c758b3a167c0b18c7498133c54604501d809213e280dcb39172a2cc280cc6a90d5614f2782c7a11e09405e3da8b40a02b0044009803aa02706940914c278d8e309c25680270b461adc30e872e9ecf0dac7b350118b6e157c62b500f891e1662806c0a309bd402e16e8796984f160461350098c663df2803c0ab000d401640d8f3892ff0d944bf500399722cba800c4e3090212ca42fc6110b3918c642f86309fff19f434185550b0934760ea8d1c9ffb18fc31d8f6c9ff307541134a019efe075450046ef9ff2022404686ef0d053fee48887689ff3022404686809fef212c7fac841003d3fce0ce84749fe30f447a74fef8c223e3a7dac2f51f693fb625686ae9fd70dbc0c9845083f707ec35d4fe98b323f9e2418fe58a5612ca7f1cfb30b413f7e2e98aea98171a146058fde9fc315ac29287689fbf1a1435a86b10eea1b1c5b684b09fbb028c2d04fdb895a3f662ee8ad69faf03042ce4fd58d621ad436584b0997732ec1834fd3895a167a78dc7130ed102160428f1a9eeb0d947ba4fd18ada1db27e7c2f705ea25e27e6c4bb09193f2e1968a8c9ddb3bb42fc4fc98b3a3ecc2fa4fb79f6e17c27e3c71f0d5d3f1614386fc9f87269c3804fc185ee1e8a7dfc3d11d153ef617a8fbb8d1a1e8a7dcc1ff16213ede0bf85f89f6b08441a14fb382a6025c0634fb183aa2c927d7c4870ab213327d6c1ff17161ed27d5c5290b053ea61ea8193089d3e9e4f0800f002600444754fa58b8e2bf2462c60511893e8e07387af06893e860688d8291c3183c41888e089bf137c1834f9f8022233a7cec01112593e6e3628c2a9f331a1435a4f978f5e039c1a285b706820bd417b8599090200f279cc3831e713e5628685829f2712b435b4f9181ce047a7c7c4ad0b313e3625385989f133e241d58ed09eab1ea47aa4f8b94da1cf45344b9997322c527c4c7d716893e1e0dd826e9f0b175451b4f83803e089a7bac3d11ee93e065608403151d3dfe03f808304550a8e14f82a304453df63d78f549acf27944ed8d6713ed) (ReplayFast.packedGroup 6 0x2484c89990e6e42241a68925123a2f943eb88bb05e6258484f8737001a002c00486b911bd427e25d8b87127a003400580090f3e103c19687eb01a218a42d485bb1339426639b9089069a0034005800916e624b43cf894f129200743a987510e96237c03d898902ce1ed4492891d17ca2e1c35d86b9097642644028401066606044b085bb1a720814196897501b2029284cc00d0016002484c50578b3e13f44b885d712d93ade844800d001600243cf909513323adc3a987510e9601ec4c484292132201275bc79f001a002c00488011006061475b8427071a01ec471864f20ae25d284ec16b17394226004800d0016422484dce011329426632687d911713ade20f84251d6d425e326807aa113422484ac00d001600247bc509383fe2612848c58109f9423e1ee893ea11b0754688cd110f69422e0c2817f079142264cc800d001600245b9892d0f3e25440168029004e175c2ed85c10ba624244aa899d12fa16040918b9f0c7a13d40cd8c011001421e61f899ca1071c7c35a507d8bc224b283dc7530ea201ea82bc00d001600245b985cf12592dce5b9905712b941ae40d8ca4a0cf2034830c9991ef31f2c49f4f779da224fa5b9c00d001600245b9893e9de7016401480270246047c07281aa9c2b016c013802b04a6095c15482e498cb0b1c0ff902d0d7530561ce87c298270b1c1114b7396e638044b885a5001a002c0048c13182a319448486cb0dae1b444c088cf003607543e5870d0d2e26646f488f507ba22444bc8309101e3de2632ce0112e2319480d907a98cb2dcc70089710b4a1e7c006800b00121f0c63283dd12f217647bb4c659c0225c46328981182a304c8338c6509aa304c83e86dc98cb13546098b730f3e1b34632897d20361f0c70a8b730f3e003479c8d751de616d42d8905f92e640a603b84cc9de71e7c00680091de618fc26689730b6d385617f879f12a21f2c4cc8b9f0c7a0ccc2da85b11b2a0e7c0728c0098cb38042e88970982b0d345b9879f001a002c00487c3182a255461f8961069e25e4814905c987f00a40138f90982b0034005800906ca417c4bc4c138f3e317c3d08e15130238044b8879f005a009c006800b001230fc27c87bf0f8a12ec46f8c15015e25541ce839b0712233c4b4896103aa0f740ff8c1306093056006800b0012319446781d5182a41aa632cb731c0225c43cf800d001600241ce8399070e25a41ee8307111624d483085fd0c06181445c897d0c6617d48128ca0987f1e7c4b68c65111a2f4461f89590f8a41f67008971001a002c004839d0bb2238a61fc7a11c2a26047008971187e25b2632c7a11c2a260470089710f3e0034005800918ca02bc4aa87c507360e744b488cf137f0f744df4c6596e638044b8800d0016002418383dd12f2319483dc5d112f92dce006800b001225d4700897116e641ea80dc80d20b92dce0058009001a415c4758e0112e241f449f879f0052009c80d839b071225a41ee8b730f7e421400d90830312046c76180f70302201482e50858d8a419c4c050838f3e2dcc3df897520360e244b0800b0012003482b88eb127e0e6c4b483dd073a233c83e82c708a622bc4458d45060a07544c086cb12da237c840c4bd19f92dce0058009001a415c475893f20360e6c4b483dd073a233c1c4896116e641f43d0880d102e1ef44cc801b1c2a103c4c0870d1a15406e5b980090052009c6068123023e26640cd901b01ed41fe3e8893ea0af0024005800d20ae24fa83ec34d0012002c006893f16e6303482e506ba0d6251a685c1d5058e342c457844ca0f7170c47150799dee13d283bc7d9131141d6091811f02ea06aa5b9c97512fa38045b950738f3e41c620f906f901e2012836c70d003541ae1799052a0d325f42de8974a0cf003400580090da61b444678c0f12d9419624c8493171d41863d0802d001a002c004802b0fa222ec17688eb07ba1f2c3f289990e0a202c35a801b0e1a260282fc80f20bb1f2c4cc50598e0a1c3435a8980a0af0bb4829c7d112c941460d5817311b617d280dc2f30fae2592746c55b0bf12dce2de8970934b25f470085d512e124e626685ba91b705e40d547198e320f7c3f248cd83ae1a5a44dc7270e4a0192442c39510c7030c18e46c380c2017c39945458da213f2052c4bf09822dca018d0570f4e2bf40188b270d861e740188b270f76029438286b1038e2d143d48a8f05fe2cc43cf834d073a0e6c52a89a7158207fc1ee8305110e2e1c195840108062aa41e683c503930a4482e40a580622c9c5a287a9151e2cc43d38afd0f761e7c3ce834d142a284c4ea8999132e029459f854510f2225445688f91222218c1ce839b14aa2b040ff83dd058e0cbc195901b134a088c3b5822908a6034406c80db0802102c55481c703921cdc39f8041031238b43588e8d1e3a2dc408d8289105a019423d80b31235218e0188b2720ae1e9c57e86c3946e16ac442454580622c9c5a290570f4e2bf41a68863146e151456086c3110b2b5c25690528a8b151482948639946319c0528b3f00622c9c5a29057091e1ea45478b310f4e2bf43dd879d069a285450989d51332265c1ce839b14aa2b041ee82c70a8a0c1418389a50fca2bac0e381d1039202ac0588aa90bfa180c30587cd0d622c344268b390a72001c39384bf10c2019427f87b9826a17e2052cb450f52)))) (q (q (q (ReplayFast.packedGroup 6 0x3b6a07fc32912ba25944b48b730052003400580090056424c44a8899112e227464f88d717ca22bc49487b513220c7c1908393072a0f3c46788e3089e113415f82c70586062c0c9818f131a25f4871881711be432c4c0909b129e252400e86bf0d76152c5b88b9b09321a5429380ff0b29432e016802b0d8a436a849c961001a002c004832b219624b4194895d12c22dcc014800d00160024015831f21ca25541c89092a1cb003400580092169432e4b0832b0652432c4ae50e3865225744b090cb96e600a4006800b001200ac18f8393212542961638fd0a11303448724f4b87b23d2a834c4310789417613b844c9e2302ac42d432980120034005832921353bce2e3892c86530ca48449068934b1d2c413432992ca26944aa90890652039402c80270052046c46d85b5211238044b8897d001a002c00487a721950ca6006800b001224fc82e8b730f561e8c004800d00160ca432388b90c9e01ec02c8f1116e63bcc3ee88bb21d21a3a83bc26b07993bce004800d00160ca432388b90d0a41da194c7ab12ca422402c81ab05fe016c006800b001224fc1ff90e312ca25a484489a512aa25841a78029004e003400580091de6046c068832921da24b2194c96512d20f744d2895512c20d3c006800b00120e7446787cd065a245c44b8cd1115e3d3c00d421d869e24d449d888b112e20f4182821d0651422602d805905fe25941ff909513320024006800b214a26743d5863d134a255487a908921c725944b4896116e6016c006800b0012100420188bb078a438c40450f58052009c0cd80e502354226004800d001642944ce9095133218f43d5896512d224fc4d2895512c20d3c4a887cf117232846d080d101ca0cb444e8929211236546008b9ea11300340058009101a4222879c2af0df943c61358702a1df0ae422050ed99220cb2870c96512d225845b98059001a002c00484010806201440188bb0c82190c31b90e0a1d72dcc02c800d0016002432086430c6e3c4403d88b90fb21f7448b88bb21d309ac21883cca14b429484a8999101a1e94006800b001224fc3e887cd0f9e22ec48b88b90c6e200440287550eae10cc03d50a5a14a25c4006800b0012439e2e0892c99bf0d3c66f4f6f87b63dba872c189023532f61a784031979438e159807b0eaa09c2848c02d004e1b5484850a782ea03da4d2c009001600344d2892d214e176c4b850a7a14e42944be50a7801a002c00489a520f9406e853897c934b406c4d250e19e2201ec15983cca0370024005800d127e406c4ba80290b86265442f90a2a037380480d8970a10b1f0c3df86cd073d406e4b289690012002c006893f07ba1e9c07c8961069e02bc183888d17a2406c84248a3801a002c00485d9121243744c686d11145437638687e4a10b25944b483dd12c20d3c17f800d001600243e187bf073e421436686d7003626044c7896ca1b71acc3ce87bea18b206436887c892cb2594860d0951331414e1cb9012914700b40139090906300b401586c90d6d0f9e1f388311145404e014802720252596006800b001224fc82989650012002c006893f12c2430486e892d218a436c3f7881512fa204c00d87d111761ed448f8c6716e600340058009214e1f3448b8cd713021c343e787e511720f3c326864b078a09ac03d50db8012002c00690c121ba24b486d8802a1bf227419750dd8f4a203c40150db8f5642aa4b2d0c1001a002c0048965127d42ae8558974a1b3116c33e50d7873630324b2c96520a6201a4b2c00b0012003440a880f125a259440487ab1d41435626086b8a19f0f1437e83cf0e0a1f924b2c00d001600244b25053883e414a4b2c41f20fe2592866cb87065d4306006800b0012430421490cd133a194449f90d321462dcc006800b00121f4445d813b219e17ea869c7cd1311434632685f0a19f1bdc1e650cda18200340058009219a24b4855c02d0052003400580090b8242aa866c429001a002c00487a5101e20143218651030605e44be8975219a172447150cd8052009c1cd8118a197174c49650c997ca232a860d0c10eae42fa863c1ff06be31e2862cb73069a0d54861cedb12b9430603d8755217f2624006800b00121f3449f50bd87d20f1285dc2ad05c505262288149089942e639b87eaa15b0ed4137509992e217044ba4eb7858224543b54b73a15a0034005800916e624b449f87d111760bb447582f312c20d5484c891f1946319c64f8eb70f3e1e84016802b214a25c43e587cf0f9a266445c89170c6e42e44b483dd060e1f942c985fd0d2a17d42f88981077a1ad43748808a1731e7c20f8815216f18dc40250b5805a00a42ed90aaa167083c2108340a16306947505093a126233a852c00d0016002401680290b4218448524eb7801a002c0048eb700361e8482cc02d0056416275bc00d0016002475b893ea15b42b44be50af83ae0f641824eb79d6e4172856c00d001600245b990ad12593ade006800b00122dcc4968eb7102225f4856c02d0052174c855c59f132942a613586fca14f003400580090bfa18146f189949d6f42544cc80090016003449f8eb70f3e200c4008185214e192c03d8e0520a5429e004800b001a429649f90a38f9e22e2850d08f11d5427e207832aa1330034005800916e642263da892c9d6f42241a6800d001600245b9892d0f6a3adc4b4800d0016) (ReplayFast.packedGroup 6 0x302278fc0091ff93c7600490149137002444d4c75801231d2786c0091f2d3c260048f6c9dfb00247864ed580123c72038c00900e138b60048ed49c37002478449cf8012273a037c00900dd00ee004803a80e70024039403d801200f270ac0091df900fe004803e9c03002478f472f80121cba6e7c0091c5923de00488f6987f002470d4c078012301a5dcc009177101960048064976b00245da4c2782c6055c1e44b8d86a2413a4c8c5390965261664f86948547002415149818b8a24ca4bec52b0a2d25d614390ac92e30a34172496d82aa04fa4b4c28504dd25860ac847492bb05740d4495986aa3d924aac38b1b9d228e4ca85d3126520c61638feb11c51e1e2f088e28b230c74190839303e50a8e3cf8efc83fb1f4c48b41d387ba1f92015c49909262e32014c1fd05461aea013c69703a6072c5c7401d86fe0d02006c0590689002e36987c880130074006800b0012009c4ae802906fa0dec3c3892c8053009c4b0895c804f0034005800900560d34013899100522554700897120ae3d6c484897d202625a41b1895921221b5c70a4029805225d40138991003a0034005800906ca17244bc900512f900a60138991069a003400580091c0225b44b888e320ae3d6c1b48365121225f44ac8979103638ea013c34d003a00a4013800d001600241b3836b06da25e44ac89551f2220c2015c02b130200340058009114624b482985db12aa00742e0899d187e0e1446781d50f6a247c64f8591184d228e829801d001a002c0048f5b12fa228c4ac838720ae242484886d71c2a26143e44f5b803a003400580090baa16f44aa899d071225b2451c8a31eb5415e00e800d001600242ec85bf210e25527adc01d0f520034005800920ce1f0a451c02b13020754829801d001a002c00483890706238c4b480af1eb61a642c78309111624d482b88a3127d415e006800b0012423a829c00d0016002484d501b858e346c5fe89ab1f37150c0224edb82f603c273ec3d903ae0c32626c6490b690b0e16181d30445309e015898103aa31325b9cda31a352666076834a931b1d2c401498984260adc87942218f5a08824c2c00d00160024407906092db30fc00e49658a261d3437d496196e63b6a4a7c5f11293158c37d44db8eaa192c404441785560b9215fc8090eea20120c7c38100f7039c640405d885e202202dc1a70d01016615a8212805b35c43b6402ba182007402c89910f52016c016802b00ba26344058f9b0d8a1f043598387031e10d421b82e100f641ec73e8bfe80bb0034004800b00b226443b1893f005a00ac02e86b50d0a434a07fc2b70425017602e801d0f522dcc34f87a280bb016c016805d00561adc35986850e6101664c2800d0016002415f88cf12c21ecc0168027005601644b480ff00360b1c3da89251b462f9420b87050d6a1adc34286e113121ce43b68e3f0d71105e006800b00120afc46789610f6a24a441e89251b4601644b480ff00360b1c00e8325129e252426d876b08a6113439e873f0e8205ac42788a7127e1f4420b44db80b225a4006800b00122dcc014802b079e0c8485040ff801a002c00480ff0d0a42fa0c7c79d003a2dcc0058803100a41ec3a9818304260d2a02cc05909b6263207fc0ff031d2546409896489b72544014800d0016002401584db12ea3a842e585c11212309c4ca44db803a38044b885db12aa0e0461f4059801a002c00482bf119e25843da892517ca00b4013896d00b21ae42b384bb09b613d4484496d803a42544cc8425001a002c00482bf119e25843da891f18ce414c5b987370e7225b440489170d0a24fc3e8901b0f9e22ec86788b904d6192c84b4059801a002c00482bf119e25848258059127d414e00e87ad218125865b9834d06d6430a15fc00d0016002415f896112f125b600e87370e7a266440a8965884a200a4b0c01d06fe00340058009106230fc3c34831801a002c00489751d42173c8298954857f002c004800d003a0afc1c28787a16a238a15fc02d0052009c01582bf10621b2412b878720ad0afe0058009001a111449f801d1c2a1b3c4b685dd0bc6172c3e5897d12aa26744cc90eb1ef90a8615082be865306c418242bf853611320c7d0d3127d062e5c38bcc81ff00b4015908280b300340058009031d0076194895d12ca25a44b08b7300b200b4014800d00160174004802b01fe1004201840f1176266400e8321079e24fc70086272036062c3f282bf0f9a1c144c08f99122d062e00e832912ba0024006800b16e600a40158e0112e225f418f818b126a24843da8991072a378e2ea88e2857f0f3c5b9800d001600243f290dd0f9a1f3c382898d122e22e43a582bf0c9a192c03d90e904d617bc37f42bf90121e7486783b90be900764b2896912c203fc20789990012003400582bf102224fc00d800d0016002400e818f8e121c3482c89170d0a260200ec00d001600240c7892d03161ed448f8c67124a2f94849832912ba2dcc014802b06420f3c6d1896112ca25a42078999081a102c200894f129200743f290eb0bfa20246f1873712e2412c3b588df0c1a182c16286b9173615045b85093805225944b48961081e266401687ab0b3e426215fc00d0016002407f818f125a25844b28969081e26642008b9f2155063e4b0896512d2103c4cc87a5101a438207fc0ff03170ca44ae8b73069a)) (q (ReplayFast.packedGroup 6 0x1aec893c901113a427a883c6ef220d449637785d513fd448e2de89f6a24317144fb4cf384320932377cd2114220224377808d19e619ea88fc14b089d3a7e0518307018627826e2c7af1b89362e2538e9e8ddf1bbc6c589f48ddf28443778d2ca1f31e9c3d490f8a23b022404380530246048404a80cca2370e243e24c098582302288cc715058a1daa798c3451e620d02377c6ef101a28342e0808d011227dc497863d0cf5444e1ac80af07ba2f048894ce180860dbc67051178f561e8a6e6c09f1b9a0be445b511585da35e2889c40f179d444628a85f0a21f0b1c229510d8ebe1bf2875cb87179d374e31990ea9a630d6c69883731ba627da884c31f012a30fa883c5d313fd43f624484cca1db1224269501b84f611326edc34b046e0d126d7cbeb0d3135ae2008e8a8c5b198422940279422009c50688d30c5934d609e83ca91a731a449785c70b82376a316c027141a1e74046808b0112021c316867b13fe234c2e385d30bc236bc4fb89f513b616c42da85991efa02dc50284bb0912138c08489e5116e35ac0dc8e1d04ae34d26f8c70b0d2d234e3168089011a19ec4ff859d11a627d24aac08b0112021c035834d0232037c4f2821906be0d6c1aa89dd13da25544f0462d8c5a34b26d7c9f1004e283402b85d70bc627d44ed85990b3a02dc24291030d1222da6bdcbeb201d35061ee83068c5b18b467989ff11a643f2679c06b00d201b431b882a91a7009c6a8460180d601a403686470c7a27ec30089fe8c5b01ac034806d0c5a191c415c7cf13f518b60138a0d00ae27dc8848a031b5a18b45058d7b10221bba316c027141a27dc242848f0f421e74386869517a224943da85cf0b8e0d342ce89db13fe43e405b86ef116e1fdc0df834288ab20f47a4402780ae2e4401389f50b32121488384b31406234c505859d0146123c22a808d010e01ac034806d140a30f434688b7016e02f44ed8fa71a822854316882b128237246a28699197207546794d41901e27b450883650e1a0f746f8869499e712ec6d748d391a61152013c455004e282c469c80b1a41009e22a802713e217444ff880d1a41009e88780570b1a441c6d68a0308aa2e443d0808d010e015426a84fd09ea1ef436b84bb091227745028d41142a203c40689ed142227fc30290ed115a23e448886b917fa1ce42b58a090d1a22dc0f9802717a224dc3f281d319e5009e04789dd14061e844cd807d129a1a5c34a8d570396124c4f08007004e272c46983e1016a406c4ed50ed8f42327c63386971aae1f940e38cf29a8318b46a08be5128620aa6d6c485096d350604680871b5a13d2415cd410fa628243eb910d13d118b63ce808d011201ac034806d00ae18a4876867b13ee27fc2d885b50c5a20ac24489fb0a3217d4346809b116d443e8838a030e1a2842886c68d0d1622dc3d0806b00d201b43f587d5080227ec09e8dd10bf1442e09e85f8a2131a144c54cf399e62782883c685187936662b684970ed2410434a44559a421bbc4ff879d0f7e2e4402b845514161b1436889f1220636626bfc08d01161c143858d7ea20b1d2c50444558dde27fc3ce87bf1722115436586a113e236662cc85d113e9115650886ef13fe1e743e1834d0f7e280c386845513c20e3c1c9839506fa27b44ee89db13ca0b1c5028d4b03fe1cdc40184011fd622ac5c3832a88ab280c22a8a110dde27fc3ce87c3069a1efc5c880571b3227741ce86d713b617544fa8599220712142594d998e1a1f440ea89e90d2e23d44488b6913da363e1ee830496d3022c0448b6888ab28443b1879d0f861efc4cd807d00d601a402a805300da115440187371b322814501870d1a963e9c1ff83fd1b1e0e641d589e5171a27726a5ca050ec60e3c1c9837d13da277436e89e51a3635c46a54455879e284437789ff0f3a1f0c5c8805500a6100422a89ed07fe0e4c1ca831713ba276c2ce82c713ea3fac30288ad18ce1f3486e8a090d0a280a880c3511bd143fe2428990a1fb16644fa50fb88ee107c1fe4bbf8dde2efa87cc089010e01a487950f78112021c1bd8120a1eb0e5c09050f38246048404a80f6a1db023404486290c5e19ec4ff50eb8faa27ea872c0c30b39438e27d854709f9330604580891981438639284a50df6158424650db8832434c0a98b7ca1a70ddc18e497b83aa25ec4e14f83923a2e1c19780d901aa0cac0b6892517ca31c435d84bd122a029442581cb10823e0a7f2cb6d1fc900360068346a19f09b438050bf863e0c6c0af90bea1970bb418d90c387de0fc403250c185de1a2418f831b0d621acc0af8539217f0a5403250b5906624325d7c68d0dd20a4c5d78dcea15b0be417d8946a15710c413587572143202484dc79d0df942663cf83c7079a058c1438064a12f0e4c1ca804a986b0b1c3da8c350ed5425634486b4a1271f2c54750918a76058c032508f85da218a843c1510281420e2c08678892b1c5c24a507b88522012833c427100541864f28011001e004c4a350598d0e1a244a34e11957e2a9c7088a8ca0af142c380469d8b0220743414025804a008c34e50538f6a2fac678504f817a03140a04e8d9d1a17d280ac9db0022004c00788e2a0270d3c1954ffd82be031a7cbc8051d960d2a7b6cf5b06560cb40ff80d514593d9651c8a6914ae29b452d8f3514b13d6e5e68af298130b145ce40098012) (ReplayFast.packedGroup 6 0x12ec1128a03011a021c25e89f1095a13d2686c56f141a28144ee8cf913ca0d7c3da892517ca0894501802700d601a403687cd0f9e1f4467e87a3141227ec4f484bb05f60be44dc88b699f333e43d68d2c99f3089450187cd0fa228244f482f319ad33ce3608cc1a1be24022b7c9dd0dde27fc1128a031b4e27c46af8225140615bc50586c51c4234b260cd0f90f892e3640c8f408adf01b4035806919f23e9c1128a031b4e27c45c886ef13fe15b42b789ed1a5a27863d2880f1e6515be1ee836317fa244c445856e92a7074c14ec1d51a1908961128d1f142a0a743d29134853b0a741768d2e853b089468f8a1514220a74405880f141627b438689e0853b2844112829d13b6347c50a895313c227b41cd8d8493c301b403580691f4e27844f2869100aa0d3c1ee87d113d20be40fb8b8d1bd227725c6c225053a276c045808700d60e7467949e185e634ba469c1b503e515be74f859c844b089414e89db0dde266c03e806b00d201b4508856f0ec61c3441388d31f4e27841cb838113ba27943e88b8d14092786036806b00d2234c7d382250dde15bc3b1882714221c345068d1f142a27fc04580891a5e107c23783cf13c2247c48e8c6719462e1c3f285fd0c0a27d441d829d13b63c344f28d431ad92786036806b00d2234c89f8fa691a70894377856f0ec6209c508829d13b6347c50a838d1af2107c660456f941a0a744ed88d3044a282c508856f1a3e28544f0870b102627b4035806900da3e9c1ee8d1f142a0894505881313da28341b3829d13b61bbc4ff85c70bba27dc4f886d513ba07544ac8e7d13c927862b78d1f142a089440989ed141a0a744ed86ef13fe01ac034806d0b8e177446989f713e23e9c69e86d5211a27724e2c26d0df915be2b78d1f142a023404587050e1644143ca456f9a3e28543e889e90ade27943d682f3226915be5068d1f142a089440989ed1a62247c6518c67193e0a744ed86ef13fe0d6c2b787e50bfa181434a89f5091e27122b7cd1f142a089440989ed141a0d6c698891f07ba278460c856f13b9306664f829d13b6022c04383911832095a112ca0d044a0a746e6c9db11a71bbc4ff85d311a643944fa456f940a07fc70e84bb03fe24945f286bb0a9624745c38d1f142a266c03e806b00d2253403687cf1f060cbc4fd89f701a230ca112c6ef13fe28444a98d1f142a01ac034806d1f4e15bc11289ed07ba34c448f8c9f18ce328c0e985fd0c0a1a5418389f5091e3f726bfcbd11195089668f8a1500da01ac0348fa70ade284414e89db1b0a0e5c4ee8d7f04493616045808900aa014c87d84789aff327c4a98d569a4b08341a14c3d802a03325dfc089010e048a5c7c3910186396a4e2ce9f0b410a7614e8a111a3e285437789ff0bc228343d28b910baa2efc2ef89f513ee27c42cc8e0f0b3a1f0c2718da10b6e191c6b991331d51254e68f8a150e1a35fc50546018e1a2e3214ec29d11ea224468f8a150dde27fc035806900da28442f08a0d1722203c4f686011f4e0d941ee85d5060e3d7c4fa46018f4a009c88a87a2853b347c50a86ef13fe2714505829d0c02202c69246019422347c50a8d7f0d2d0a764e28a0b01f2347c50a86ef00d601a4036829d13da204c4a986011f4e07544ee86d30daa3b22300ca111a3e285414e89ed138a282c4098d7907d22da214ec0f91a3e2854377829d0f561e9474e429d9a3e28544e28a0b142230f437789ff032603e4013807d00d601a44a6806d22821e8c88a8fa703aa075c0e7836507ba36148a985fd0c0e18245cd8883053a22bc4458b8f08f637342fa86010dde452c4ff515387ba1bbc3a581d3127620f422784011012200c323880b1d3945064e28a0b1a3e28545088d7f10164504506429d889e114c14e82caa29b1d2c4099145883e200a6a5c4d309e9254e68f8a150d22023404587990e96254a4e2c6ef13fe28443868c850d2a27143b18d4b104e45148a5c5c913ed451668f8a150f4a2e4424786ef13fe009c04680870b3227d42e889f109ea13f426386d713ba07544f08cfb0f45352e4e286ef13fe347c50a880f1a49271637789ff138a34962f08a0c938b28443868695190a071c07c8d1f142a01ac034806d17221e946928fa71aae27744e2914b0f852e3e4cd807d129a0d941ee902111fa2e3a692cd1f142a1e945028a110e1a1a542478c850dde27fc348808d010e45344f6915313ba0b1c692837d13ca07fc8a289f109fa13d46a584bb0e6e1afc4018901080220f47f551539a3e28548a8c7a5229f0e4c3e1514d838e3a4c6bc49c58d22022c043805300ae094436b89f1092e27d42ce89c5018d452e68f8a150f4a08dc3df5149803212da8a3c49f0b31451637785df13fd42d60d886968e9342d43a44967884a259a8a1c9db22831bbc2f089fe9adb022c04480870242048c0688e9f1ada0cb289fca0d0dde27fc2e987b50b8e27d46a189f6a27b3ccc65280c6938b005c4e2513b802e031a6a3cd470fd543de2a2854709f50c36651830c9cfb039c698891f1946327c044808700fa01ac034894d00da046c09090f701460e147d38e7d13ba07548468699061a14941ed83dd120d44e63d487a2a26f0e240785135804e1e8a691c6ef1a4544ce0138dc4a2630bac8174d318dde27fc3da85c71a6144be0d981f2a25b0dc43da512b8e222122894c35703fe))) (q (q (ReplayFast.packedGroup 6 0x266e024825492eb0adc02b496981da16d202bc00700ad255600386511e4600440079061007a00ec1a545038d16140a41dc79d1c011d6e17b883a8eb3001c0a980648c431d6403c875a8c3f187c030862080570d8c6854023804600aa052c0370149253638f8c0a8a07140c870492f86d6423247ec4851b1523663d08eb0916f0d8c7a5488f8ac63c1a41dc7af1d5520d634690ce8e2b0dfc859471385e640da018c7a500611bbe3438f3a8d4b0abc7c345958d4a43fa1fec1c112e908960da8968843b026c812408d89f2154c27e408b800e0044007801311bd02263e88a94810f001c008800f002625e2036c09b1db501ae05b80a080d3001c656405780223c2202ac5bd15f5001e37789ff044a280c02b89f1000e1b2c506883b0dde27fc1128a0300ae27c400386cb141a24bc6dd402785e61eb43d140079422001c036806b00d233547d3822514061bbc4ff8027043a0f7438280550d621abc4fa81c7091e1814892808713ca0d3c60c8887111e2e1c46c85d3141a16540518bbe810f0874382805513ea44944ed86ef13fe354402b89f1044a280c03ec7a9071226c2003c2251406015c4f88007141a369c4fa89ed0dde27fc03e839b12a901f60038a0d14220894501805713e23a5467589f6800f015c4f882251406001c4ee86cf220e30944fa4007800e284437789ff043a1c146dd805580ae27c41128a03004e3fb2029cca30609001e6908a11044a280c02b89f10d8e282c036806b00d233547d3836b140a1ed448e8b8713da015400389e503fe0cbc195816d133601f43e88a14800f0894501805713e21b1c505806d00d601a466a8fa706d61ed448f8ca30436009c03e8053129a10943d6838113b6284410e8d610e2a23f43e88713141227a442682f3000e118c65983c504da084c1a58dbd01e222dc0a084c7094226d2003c2251406015c4f8806d00d601a466a8fa706d628143da892517ca247c651899b129a2da440183cf0e6e40840fd80070d7212fc2ed89f713ea12b46344055843627b466a808b011201ac02a8053010e084c04683fd106a27921fec9ed044a280c02b89f10d8e282c036806b00d233547d3836b140a1ed448e8b871336022c044807d00aa014c0ff832f065610040b6846f07fa0eac50accdb218d02361128a0300ae27c43638a0b140a1ecc50a8f890e7a27a404684191ad90236377808b0112207c23b4087a286006466a911d00ae27c41128a03011a021c03684ad125e352a675c6cb19d535b686389e49abf0ddc2128342925f1694497805713e208947c78a029a5b104c1954d2381d60032675c21d0e0a015c4f882251406009c3578d23095a27d266ac05713e2089450186ef13fe33545068da713ea16f42ea89f713b60e5474a4cd58dde27fc2f08dcc98470f7460cc34f0609015e5088c23141a015c60c8d5f101634b2616c40f03fe404a5c8c2f90f45015e6908c1919aa1354013806b00d20154036805719d628246118a0d17221e945088c2d0962006424187a30e0209bc1e085f9105530b61128a0319aa129c6118a0d19d6282403684d518ae1bbc4ff91210f4a009c3d18c2d172201b402b859d0b6e16c404c8d730c8e22dc3e187f31d6133ae5058d61142106360c68cea9acf1e943df4d618e1208726afc225140602340458d9c9a87203c3d28ca49a7b15b439c8e3d1d31335637789ff19aa4482698c91317f920d621288351a5f1eb4179842f068533ee4928be519f933d617587af01ce0dec1a34c198e0a306266ac5a5125e166466a4c3f85d630fc8848015001933564fa86ef0ba227fa611c6ef1b49306610e8a108adf1b14611421d8ade27d437789ff1aa2087489a87a51a592efe4ed86ef13fe022404385bd0236048c6b380d1073a33d4197421d8ade27d437789ff1aa2087417d8d78931702bc1a98306843b445437789ff0ade27d410e89558baa276a41ac3fd08dd08762b78053019a20d4036806b00d23e9c4ee89f50dde27fc3028089010e255488e839b13da0f740e9811b13ca089450186ef13fe0234043806901a203dc10e840313d20be445b85d113e2128426384f492ab03e437789ff064a16f46b348358ade27d4377805700a6189c1128a030d9a2efc45b806d00d601a437789ff0f961f343e78a15141227ec28a85f10c8e448a2b7c2251406014c2b78835141a2e444aa898b0f961f343e88a15141227a43d28cd705f20bec45b80c7094e16825dfc2251406022c04381e1037a09424c5c22514061b3460c4955844a280c366808b010e335241ac6ef13fe35844c5856f044a280c67d81e1116e02dc4aa8835044a280c4c5856f19f6078445b80b7177d33ee036806b00d233ec7d386ef13fe15bc1128a030116021c6978d3104ae1b3c6cd4d31869a0e5c4f687b507ba247c6518e9e9a5f15bc5df834d106b0e5c4f6806d00d601a467d8fa707ba1bbc4ff8835126a3d8c2e3892e906b01b4035806919f63e9c41a859c99f7262c2b78225140607b467d91431a3f030c1c8831e9317089450184a7131631a62d2892f0b31262e1128a030ade262c3678db4906b17f43e581d30fa21f9450a89ed13d20f3c41a8b68931731a41128a0300da13444dc898a99ab07b466a4d0d87160c6a60cc39d183133e620790128adf27742b78a0d140a33e44f2835f0f6a24945f28d0d19fa347c6e089f69a3f) (ReplayFast.packedGroup 6 0xf742275219a42a486290ec419078d486e1558796a43306142b182b9242f003c009891aa42b158c0c282b90021484e07585baa423155c27a520f884601a41758377084235841a3520d8f321e4414782e090e321c4426520b8a2a45c2904c013001e00444ce5207904e2012902cd61086a25d4404520384aa094c14582e4a4031d5440451ff85d60de465651fd80ca12bc2cc51fb85160b8a8fccc9d0b3947de0f3831ea3eb209c40051f383de42fc35a51f19e4616ea8f7c4c90b65454e31c9152a3db06f40db8250a3d7381440187511ac147a605f831ca3cf01e403b80650282144c8f282e70e5a0a5a8f2c78b0efe0a5a8f1c3f507e601928f0c5f50be204d42868064994f113465383049bf720646fd51df87120e1c02551dd8f4e16c28edc6d723b30e1c3e251d7a3ae287c1ad8a1aa3af0dcc1b08a76a0771a0c81d86788fb31f6c3ec8a98a3ab1b4471051d3858e3faa8e8c1df06353d6e53e8f5b1489473e3a88010a39b012c27a51cb84d200428e4c189089d471e10686e0a38b1e2433e51c387da0fac0324ee180ee3b828e0c7cf15d9406e18d8d5b06410a06140901aa0bb09f482e51bf84c20f128dec803100a0acc2b1800ea3770efc8b051b9869a0c7c79451b78e9a1d3c00751b58bca3aa2848c0b70b39001e0039090a12f001c84b5099800e426285fc007217d432e00390caa183001c8604009800e002278fc0071e3d3c760038f1c9137001c44d4c75800e31d277ec0071df93b560038ed49c37001c70d4011800e0042007c007001d004e00380129e47001c791472f800e1cba6e7c0071b9d23de00388f6980f001c603404b800e012a023c007008d30060038c0080cb001c0324bb5800e2ed28d9c30506121a640a68525109946c60eb869705020c128d7cb0b0faa2d1269dc3851a7546b600386190c2e01928d5c31f03be00ea8d4c0c3234f05742ce518f8186463a8d2c29103ed468e17987ab18d618f407580ed101216c42b08d6112620acc1e681550281468614983209f3b001c0098f9c9bdb001c325864d1bd9467e40189750695411e00381ed208e1acc29c90bea33b0d6c3da519b967e103c55d51998b5a3bea7dccfb91501465e3ce915aa32b19f434085330b09464e6b18be7065916e631e8b9f1b2a0ae421c8dbd02ee16e42738680a323205c6fd50c3800e430a8c7c00710c60c7c004829102c60fea8c6c29505260c8a7cfc00700263e7a8c5c55d231317ec61985f1230f055c6c551858b6a460e04a80ee926310c41e282b3101122860c2893084f30d440ff81d50d3223b447a8c11170e21fc44886bb0d7e0cac197802904460c14184854b02da09e4223814d1096228264ec0070c36187403243d3858e3fac51a8395089a0f3c50789d1132607fc1e98aa705da0c6c0e38c9d04450f4e66e844d02920cac1e988991b462f9435f86bb0a961d040428b710ede1c3c5cd4d478c52192c5a2873d1a8e32d28c0c6170bf145fe20787eaa2fb24fc8bdc7cb123545e68ba8b4522ef1f3c58651758f961f545855173967a1f2c59f51718e021bec159826ea2df431c51e516d8baa28728b5c0070022003c00988baa2c71bec8b186fea2d31e743fd86fa9afb0d6c6be51678b7a2bb28b2c0070e96386c37f880322c71a348b0c2b104dd457e2ea8a26a2bb2a8c3ee8b06a2b7001c2568f8f0d5e1acc756853b052601928acc3991e1a370e3d28dc280170e6440c800aa2af15642438516a2ab00642888270a2a7001c28680650c2a04bc2fa514b83c23c2a8a1c2fb05f223aa8a0c01701e1362e0bd8d8aa27f05640d351358e1229aa899c185224544963ea8a72a24705f42fa5121826a0f2a88fc2650df9447631d8e7493371b544cd5115809243ca884c437086a3e9a883c1ff04060762882c7d114e10f7e1ef82c5089943fe494883d123e319c1f0911f0fc943ee4248eb7109543e60d28680a1ef1d4440050e18daa1e6a867c0e900dd42ce0c080a0a06f43dc812c007048a012a7f8c6f70bf53e1e06e806e9ecb161433c4f6385060b827a5c0070cda068c47b87969e1b3c345384cc9892e332279dc29107893c363e58a72975f001c28a850d026a04f40328baf00e13c263e78a629e0f1f2c5384edb800e1b442c090c50cf20e6c1cc804b0a8a13ec240895a9d6b125c6f34eb18f9a29aa755c52d0a313a7e5518a9d147a2a7c4f38a75135a180273eca9d03aa28f2700ceb5147537361a783631475370652d8a5907aa3d926dec181087136ee2fd85f102ae04fa6dac05f0c4d369e3e88a589b4b1f446cecaa30e1a2a726cdc7d11521362e04d813e93d3001c40289e91001361652d8a57143229646bcc35908063ea26b9c7cf160d35b635c8a689ac3001c0078f1c8c07231456e860315fd354613383c49a97342c2fd85f102ae348629986269a171544294858699d70fe42fd85f102ae14dc3134cd581ca16d2656c20f068531a60d581ad02b2012408f4c2582be0ffa605c387079a06ec1094bc19386329c7f84bbf886a28325b4c42908662afc1e88aa6942b193c508c755100128363ab880294171f745854a098fb22c2a502c2b90eb9280e5e08bce93ff1f7455349f7800e0044009800f127d27d626989f189f213ec29884b693db1f3458f49e9830230024f2c80d100127765788aaf15ee29141ee870d06c637a24edc04904ad)) (q (ReplayFast.packedGroup 6 0x18d441a86d125813bae34c8eeb14d60754527445988b208cc94691e70c8a156c31a883525594a7e3e5929ea5770e3443151e78466116474683b3251a04d41df8019002a17c428285590a26154425980650daa4aec33c881d23ce078c9628d18a577006425983ab091e4aec95652c78f96294a95dc077002a39d42d9859d0f5e03bc06182790f963462946ce8d026a01dc00c864b16fe14142ac8551096613c436a8da1251a4aae4088678a51b10bc032841f035616746ad90f31f66078c86544598466006422c86d10d8a12d222cd2a90466116495d80190d8e12c429588350a624aac94687750cf24ab2962d1c7253d4b0e92e8aeaa5771b1c325875125564a3222cc2330032123c25b83f9096a018403185310daa116295ac7d316694abe3e58b2ea27f2d046a3cafb0b8e2c6268ccd471689116641a85f90be20ecc32286350c96158c17c83ab00f200547778419255e1ec468c84589ddf0b8441187969a8f2d0c52a8b271dde24bc539445980f201dc18d8321019240ac1bd844084670be403c913f1d1a0efc11986890d561b3495a87a284670be489f8d471d1a0ecc09a83bf04660eac00a848f257619142ad8635106a4b0427886d70952167422c8064a583471c95f51d18726474295fd2bd15a94aee17c913f1a8e3a341d98135077e08cc1d58019002a123c2f885050ab2144c259806523ba13c436b859d08b311640dc81e30f461ea4957d1c704f32c944e88a0f165e294c546827914e14a065a28afb0c5e2c6222fca1313aa29545938b3114e61804547445980f201dc14b82e708b2117c20c8e9321e6031a6a3d13f046600646a386cb0d5612c495780610a56191431a8835250116ae2d58afca5031b2c366804d002a4a0495d52bd95f6171458c52bba38e4ae656a8afb0b9a28d295bcb2b097a2b422d5c5ab15ad4ad63d492b1842e07126a3d13f0466006425b83f9096a018429884f109c61b5c6a392b0a5671f4c58f4d478c6a191441a82f908024acc0dc87a30f52471c59e8b2f14a62a340ff8d46a567005494d928180f201dc94084411d863a4c1cd80cd023d4a0620c88251e6d499e58d8aeb0b7a2bf219dc1c5042e0cec3d151c78f96153289fc23305f201dc89f86890d564a0474684ad095e0efc1d98135038a01948e39267052e0b643705281a55244fc11992ab255e138c27692b125022d1a958c8350c421592957d2ab04660064258928d0a5620d431052ab8d561a2417c8079003237142f885f50a0a0efc25881c50d9e085a89fc23300323a3495785050bde1544259913f250319e433d8461250144fe1198e8d077e0ecc95785590bde006428284b3026a01949588513091e1b6c89f81dd052e0b6494292ab251229c2958c07900ee16c43d786db0882077416c8296a55f08cc41a85f10c8a18d4956d2a125571f2c7d24b4d969a2c8a7d2cb1b1f4a2d0a954c6450c6a2d1a953c7b10f454a963e58b42a5470c6c190839101914a865a2929f8fa62cda94ecbab15d508ce17c82330f4a2fb432582330f4a107c17c80151d1a0efc1d981350be21e8c282855d0372440c40086d723cd4a6e94d929d1446172456e529d8b7a170c514529b95de2b642ea8a24a533474c41e88f49af71f34594423385f235ec34486ab25323a3425684af077e0ecc09a86e1038a01941198296a53335ec35586890c9610bc17c807925321b3c10b81c5077e17d294cc01909624a5e29585f0a52b29e45448a87150a387c54052938fe21e8a948c3671f594a3e3e68b34a51b0064258852b0a62133c2b24d7b9af60ecc7464d7b8c9635ec36d86d909da4a3433c8ceaa51b192c17c8e8d09520efc09a85f100ca15740ee8801052e1e7411981c4a5171f3434a8b1ea50f4a1c537513f83be33ac74684a9077e04d48658065048e0a5a6bdc64b0be2107c413864b085e01dc24785130aa20fe442f867b227e030c94292871af64a2659e8abf166e2c941b390529af73aec3e68ab9163e35ec6c0528794ae29b45358a67169e414a942cb3525071f345a052818a0a0be400a85f5077e0ecc09a88210f6e1b2c36b87a30372479a93fc63902ee19ea93ec13502be0f2a93dc05f02ba0584009800f0072358408d90150bb617844ca8c9d126549e63e888baa4ef2dd41955275826a17d43249270a4e71f2c7c152719f0649be3e589f6a4db01942868e1aa4d70bb437e872111ee44868619120a4d306040bd83cca4cf0ad4220526582f6026c07b52638c321672930c1231d220132113c1d506c6089a92fc81d21f149762e98b1aa4b7174c2e08b1b0c662bf292cc2ef05f229cc1eb8aa8a4af16dc2da855f21f9485e31f863b1f07004490b49158a6214dc34148c783fe24945f286bb0a9624745c38f83065e0cac48a84c302da231a92ace8d1bca17e2929c74d0e9e3582928c7970f220a9c14186c905c1493e3ce8e1b11ee3f92926c49d09ee14a424651e980ca478c8f4524b80ea01dc3ae52498a6e478a923c5810d0149163d0831ea48707a4191524181ca35827a7c3711e9d48fe07080a0a47b037c1d4523b886e190c40452399a3a1c1c8215237807a0d2a91ac2f500dd48ce0738381068148c6023824ca45f10d421b8012a45b167c75680c6a45719a42cc522985a60932913c013099647c2912c43701c60d02911c5150df548862ed85d71441266621b8998a43f) (ReplayFast.packedGroup 6 0x9e495287cb15fa4e9e2e78a36a2f73de48998f7726b608cc8888bd90be201c446e80731fce27dc8bd823326b63ddc5ec911100e201cc89985f5076627dc01f803b0b660ef48f0826500be00e42f88401091e10bc20f906112f24e9c3ce86f310024ea447a8bd1107a24948ce892d19a21b5c40687bd1d5e233c81981ab21e620c29d4d00f0d321c340e391e500354e9e37e92f98ff61e8a7bccf7726b608cc1fc92f9221617c48b193a30ffe48642b180131ef14e96368875ea7471bfc1df85f8a2c70ae45b680709eef3ddc8b184a7046644cc9ad86a125fe4e8c447907f801e41fc8b553a3a5fe3a149d0d07f1175458e9ad8f770d424bfc1199163030a223c4fb8185273f1f448b5538d801e3e743239374a2c74d6c7bb86a125fe08cc8888fe509c61b2c8918e85007616cc8b14e859d0a003a8b1c995125a17044ce4fe5a6de4e342584b49a222265435586a10be217d4286936f027e3f542768151125a19ec5a44f779fca08cc9ad916322663ddc007934f1d193dde119935b22c644cc9cf93a1093e3dda9d0cfe70bf204fc030805f220645c29cfcfe526b644cc9cecb81273745ac3e889f6a733004c9cbc00f1d414da69a785f49fcb08cc9ad916322660ae497f938b16da3f943ce850d00e2138c2ce92ef012a17d42db936925e94e5626f8a72a7272d0c9c8c7cb16814da605e909105560ac4213863726d207d436b8e9ca71f2a743e88b24a2c70fe497c938b1d1e17c444785631b5a018c8b14e8f87f23a3c2fc538d80c645c29c5c2b91e4e458a816d32f058e1ce4384902ca7132f649aa85f0a70f003c2ad910aa70b24b49c1c99d0b9624229c0c647168d4dfe55287d116814df65a193510f694dee56b85cb15f935761788d5c80130bac1bb800906354de63e88a9ea6ef15345a25375968e18d4009800f26e748249b8c5c1132932269948c891585436622e90d8a6df14ac24184b0a68b16d49a292dea6db358462b85baa6d7478c1905369817a02ec1fb829700c94d9e56b85bf15f94d9659c8709167d4d8e78b893ea6c32abc5558ab71d322aea19bc11b066e048a780c7d71e014d7e7c48aa8a6bb01e421c535ba5ba08cc92a813d26aa44cc950843116fe4d6600993579e2e27da9aacde5090601ca9a9c2eb063d39f673e8a58a6a32a3c1aa8a72a69f4bbc2ce534d9bce2cc29a5c37713954d2632287af0026003c70a53478f5e16d42d88d61268b03ac265803ea68702f403853419bca17c299fc09b01e14cf65658af10b9a28aa99dc3dd00554ce61c8831ca66f13b42988582a66b1e2c36a881303ea0fdc14b533383ea0a5a998cacf0b8a2bd2577c5d115dd4cbe0ff8b94a65b3dbc4834a8b96b62a2c1a78abc96b72d3c5ad532b9636174c5a153298b82175c56253278f6e1e8a747c013001e3a3c25b52ef812e4bba992caeb26472b5c2e88b1aa6432ba42e98b18a63f2ba498ec5c115f54c6e56785d715c54c66276853109714c5e2e08ae2a5d7018403183fa9d73138c24084b4846708cc899801125d63ae298acab507ba299a989c3dd1bd14b5e3de87b71d813ae675c823322664b5a75cc23322663ae400853119e064ae2987cad50b962bea984c2c715694bee41287c2a0a70d548294ebb9d764c245924eb99d724bae34692fe9d7301d475c801525d6495275cc23300323ae497d86890d564c1c9868011027606142fb8de50a1a09b425886fd0d8e1d7a986c2f9056a4c2e13381c4a60f10c42198010a5f73ae411983f9260e4bea984cb370e0e2cf2983c185002210c49814a338b8628ca982d1d70f694c0e41a92a0a5f720d42fb813b25af004421892a1a38e4a8293fca45225a2aba776ca55225a2b0275cc019002a3ae435084b707f2018477685f09d7308cc97d84ed09c63ae435586cf0d961b1c96b8de525fe004493f818525fe00440c085b3168d4c062ed8a1ca5ff0ae415886fca5af17c40c29215002201a437d82b1038a0bd496b52fd94aa2d0c539836b14aa2cc45a18fad151d3ae600c84b707f2018475c525ba4b62baa95ad2b516854bee00c84b100c214ac75cceb925f306140be85f69d73005475c52f7886e10d400852f59da22c5a979c2f525a60314978c1e300c94bbe0a9813ea5db2a4c54b85c515352c5e7c48aa695a72d545698af90b8a2c5a2f9cafd166232dc56b42338be608cc03b80151d1a4bae09f81530b3933c65928cf116794ba634a8a9c99e333c459b52e79d324b966b88e1ea5c729a45308a6b1d322972970c7a3038a1eb410b45f3846617cc28992dca5bf1ebc2d852dd9e062a9c3ed8b369bdf37bc54b52db823e04840ac80cca5b32a8c55d8a6d162a3dd451852d79e064b565a08b3d166e294c5468b2f23eb1ce48634fb99f7229228f3c7ad084a47d22f9d1e70d561a241198077003200545bf85f31faa018409f85f70c8a18d436592a99da24afa2f9c23300ee01e45bf8443255217ca969d1e325a30ddc18d45f380ee006400a85f30bee04fc0308151096213b433d8b46a59f3b44966c7d7154d17ce00c80150f5e17cc09f806109624b2e27185b0a5933c0c5a092c596324a362f08a34a3cf08cc03b8019002a12dc1fc806100c604fc19d85f70ac6458c22cced125410cee32585f6846701e417c82331d1a0efc22c86890d561b2419d44598466006422c86d1096614ac5bf85f10c8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247c4b88c9f079604f446e8d931d5d50ce219841f085e10c4a15943104ca3a0c37e8755001e3bce9048ef3206550c69438a8b285f4a14944cebb25121ed4a16c7cd123e261458f542b8daa0e849ccc1231d393de61768f78867b08cc5b4853712b6257c35086ab09c61b1c9cc833d0c2a0194a14d2a1284f4bfc13294258dfa1c04a11c5130ebd506e57e8be38f962bea19ec95b0a6e506c95092ff27720cf4a11851317c61c02a11d2ff0ebe1bf41dd8cd70f6216cca10c1811ac10cf621682f30832335c19e86271d1204d40b085fb07960284289826d24f624b2a0fca870e122a22a0dc53705da4fe431353998466256c4af86c70d9e13b435586a116d214dc218841f05ce501ca0d8b470c2a019413283af2731506e218841f05ce14dc5a386370c2a01941d7842f083e1004a0d87a30fe21a040c492d5251e3ca47958929107a3ac490f941d8f9a2ae21d7c3bb075e0a5aa0dc41f085e0bb486190cb0f460c841d387f102261a02a03c64728094f2654985c5152d4ee62f486fb0ac61d7a5b4cb6925e9439e7688aa696d34b749e486a125fe1aac11985372822501c9d990e70d8a1b343658fd50f4a013430886190b2e46b43d193b9282a2da42148e8328252da620084391b7a05dc08d8dc128361f445b493c0a8372a6c53a8aa3147a2a4450e83511eda506664991d29b83370453854158f4a502c21c880f19494ee621b93b9273550462f487ff0df5439e96e93c90d561a841198537280e4ecca0886150c22257c27884ed0d9e019497f8401282a439ca0c818102ee10a41d0812127b24f549e993e70111506697f84391d0643e4a0987a322d2144c9049417801e40542e18994a1cf4bfc21b87ad1d061e8c9dc82f72412439c4ca5415a812505421c90f923c6116c18d832305e20322a0ac17728161fc43405411a80e4f24a0884ad15a5504e17e8dcb18da003aa08d407168d503e46f892d119e251ca06c35f1f59502e3d18ed905e201baa04c7ad1b8d501e96e93c90d424bfc11987ab0f464ecca0291ad0b6a060404e8e8300754ece00b8515276550164af84e31b41500e30a8064a80301c421c53ff8f3e0bbc1788e14a7fb18dc5a3538d80e24e32780cf010a994fee190831b06f603229fcc16102c60c829fbcaa10f9a2a9a9e2c07727894fd61bc9352a5c74b8c5364e99966e2b5457d8b2f1d322cf29f9cdcb0bf5116e22d845d0d014b4e17592d2a7e3071403853e78bb6170451253e386f60c6a87cc81521f14f7e1bd9352a7bb158c00953c9a5ba08cc9e485e927164bd40c293cf8c964e6a9e4d3c925e93a0e13180110d1a3a0a9a5c2eb26954f2611992dd10624f7c24f859709da13c49e4853720024f3c9ee8429084e4f829eed3e327ba1e9436b93e705721fd421c8dbd0f8605dc0be811b073e17ec76c86f31b3e01ba9f3c7a5235a18643088f7110021ef49f3806f139a4fb69f68aa7157e29c49f7c3d127814fb66e093eb8fa23a7a9f3c1ab0872048c97f938b00e203d43d085ed01414f768d68611104e4f9c15c93dca7d30f5c1ea8a5aa7cf3dc4400879d0f3e45a497f85ed087236f49f2c0a100dd4f8e21b843527c34f843aa939aa7c339dc9cd53df87f2256c00b93b2a79f08cc96e883109da13c49e4853720021d2c5b684b70c22165c8d68e77279e4f5e409900aa79f1d2c5ff93cf27ae4f7621c8dbd02ee4f6e08d8e9ca7b33cb475e8abca7af1b543a5840105620aac97f87970d1a01c499a89cd069a4f543e88a75153e2a947d68a3ca7ab2a345978b411f5a294a9e9c7d115494f463e88a9ca79f10dc21a939a906314dc25c8fe7096618642fd801710614f26119853720024f249e6c7ab0c8e16c29e4d2dd046614dc80093c9030a17a4322938b088635849e5c7af0b6d4f2696e82330a6e40042d892df0b661e740c092ff08854f1e8f1831ca4370ae490d53c580f2110a9e1c5b31b1617ea9e0caa7151a2afc5978b3d1e6a294a9dfcded277b004c9ddc011272d4ee617a82f700e54ede2e38afaa76b204c3a8900aa7673ddc2fd535b80ee05f46f285faa2f72ba457d85c116813dde0ab883182fa04fa119c23326b63ddc41886a10d564bfc8bd84a722664ec49d9938722f94ece9d892ff17b247842fa807304ca0ecc37e82970ef21d7a9d8d3b10ffe1ff437e83bb0f454ec68f085f504ca0ef49ccc6fd0ff6335a8bdd35b10621a8497f8f77046645ec9d88185270e4e64250917ca7334ec40c28f7726b620c435092ff22f64dbc9cc53b1a2f64d6c7bb823322224ea65ec917ca2f720c43508f7726b645ec3ff87fd0dfa0eec66b517b9eee10cc20f842f26b620c435092ff0d5608cc200911117b217c40398979128e14349b78fd50d9e022c7ce88cf22c70d6c7d64f79a1860c82418c8311ef244cc7bb917b22c64e1c9ad82332752127c8be53a9a2663f9c9ccd3a30ac649bc90c48319ef244cc7bb917b22c64e1c1d5935b0466123c217841f0ffe191c325863720c2021c5b693a31fce022c46e802f116a40cc20089f7273224b436886d70036233c38686010d2a3e9c47a90e5107a20c28b1d17b1ef244cc7bb83ab26b608cc24780790572106c21882b108564bfc8b193a30f3a1e8409e850d1fce0f2c27184ed2122430c2ce9183017616dc32b903b27521b4436b93af84f24eb63e593ab88be2cfa9d4c8210daa) (ReplayFast.packedGroup 6 0x1a349ec88db28ba0e848798e9ca8bb5174a2fd0e51d39517625b83f900c64bac2fc81f328b74bbc19053d980c212dc2ce80c1018a02ec9ec945991be25e446788bb125a251c99ac4031f593a3e96e94570daa1d2c3d689511d1e3f3e17582f505ee3f3c475893f119e237445d83d51ece24b2747c23325ba1eb415f864d0e96200c4a8945709c64f3436a8b810f461a34a2c8e8f0952167403292ef0bf2516c37c9334a8b7439405e8ecb246d3a3e1fc8e8f0dfe17e41578d8b0695516603084b70b3a030406280bb07525142a2bd44928ab18dca29c64715a551461a28343007608446b04413882629eaa27c17f25dd3c760078f1d00ae0d2aa26cb4f1516295a853c123139a429c08f544b89da19e2789ca831e261a52a24cfe7096614dc2f85447954e102455f543d83aa29c2a14c2d70f2d4f96325864d277d4f56007813ea69318dc4088679253318444ad5139954e2d045298a8d157e0d7c20193d49b0b17c49b480771bc92da657185d316251d0e6c28a648e771d0c39e873b16511d0e5958743166509261c7831c84672da411993dd26b612142418249075e4a82459c6350ac90ebe9a487a527c908ce1248b69046614dc19b88b322721a8435586cd1faa46b41d79426a27322cc119853704920cdc5b483ab091e400425b84b30c2218642cb91ad09e213b436b82652272509c3d0868d2532144c2f683cb21864ebc9d2c42d085649c294cc6ff05724e942b18ccb00e544e62008431083e10cca1b81ab1d06003c8198d6113ee021c7cf801b11ba046c386869525324052459c2330a6e092419b8b6911661a8435586cd1faa46b41d792a0a0fb47743d3907d0b6d3f2e1799138875f10c420f87a505ce0ebc3d148b3846614dc124833716d20eac2fe848f096e12cc2cb91ad0dae3aec45992a1085e107c13c8fcb1d624a2e3e681d315713f2e49a8dc9251522ce17690c31ef20c740f187bb11650cf6176943c866f1b1436884b284930cdc7e584a709421aac5b493dd26b612142408483046614dc19e94290c2a019412492a09d330ac415582968493185400b8431085e107c9a480130bf60efc1d983bd052e1e8c17382490ff61eac951856501ee0334339811b250a4c144928be51d3251163e68ae30bb628baa14c627026a50a42fd433d9f9608cc29b8b69066e120c24093dd26b6129c9508431067a004c2aa857925f317ec0ab86269f972da419b93dd1f96365c97c53dd890a120c38092ff16da0efc2fd818527b9510e9e68b46a5f32da419b935b26321214240848328524a842fd83bd0862004c97c8564a8771f345995429a5424d26218864b00253f2e19b848509062da41198fcb235a40e49a453e58bf60ef43d1539995060d54533534984663f2c19b849f0902184495093cd15a540e613287009f972da419b848309024c6419e8fcb0bf60efc5c992a09f972da419b848309024c6419e8485030a4a8497f8b6d0e9a004a19ec4310866004c32587510ac90cde5b482330a6e0cf48d69399207250fc19b86a128510cde119833d0c224e6429b9039287e207c8d6859716d2123c80084b309e20cdc20e841907d60b647e592a104ca509c14b87a104820f2c23c9265023e25727e5d1ad07d64a8413294270d1a1e743d08d351c290cde30891ad0c320cdca1d92a1284e1a343ce87a126923f2c220818102764f927e5c401254201d415c8f2700e206ac2f680a101a203d472d834d1f964df43da93909f97247c48e8c9f170e50cc3e58fcaa8672c9c59f8d9316894d268d6943305723c9c2f485b0866f184430c842d08564d240d583371d3950fe36486d5096541f63228d60a07340e419e907d287d4d6e0c2935aa8830bec17c8e14a87f40e436d543b85da430c7bc828503c60f2c09d813d00e2110283ec4ad0dc140e6119833d273246b45b490390d5641f41f582dd052e4cce13292a0a55b2ca45278fad150d41f6119833d16d240e425686a10c224e64411907d15a640a66e294332052110283ec079266e486a81cc233067a18449cc91ad0b2e2da429b848f200240e420d841d08320fac16e92ad05da41f495d8e9ca55b0eac13c92ad04ca3a0c99952ada56a346479592b3123e327c775507da35a0fac1768f7925760a141e585eb043a16ca81cc2330a6e12cc27684f120024e6419e91ad0b2e18643088b691046486c81c943320fa1ec42208181027606149ad943b0f464ab4a1ec2f903e950ee3d0868d27c94ab613287a30dfa1de41d7507d885a0bcc0d5833707524ab41328e8300b250e41a3879d0e021bf428991b7206641f480a54399ac2494c28986fea4e71c042899272a8674d242208181030a16ca9a4c42d25be19149a3c011269140e630891ad05da430c18e8f79050a078c1e5813b0bd611049a39038a73308cc19e861116d2107c2199399095a50cc364882715a650d632393cd18023652a19cb69085e08cc19e8433273212b40268611083e18640d585970a6e1aac7bc83a102463b22a15cafb14e22a347398a34a73308cc19e861116d2107c30c8433035610bc8d685970a6e123c80084b309e213b49e6943305220a14a1586db04824e62a15c6d528560bb418e83cb074e499408d5433885e4f34219841f08623de4a19942b0db650c41328e83043250dc0078d6113ee046ca1a892ca86f192c3aa8e76a86b1e841d19305049a)) (q (ReplayFast.packedGroup 6 0x530e0bd85f6a983494437e54bf8fae1f2c553494f8a26253aa5ec2cf052d472e8e593f09293144c4a454bb94e60d9c56054b985d60de418d54b78f3e0bbc178940b00e24e6aa5acedf0be12d265a492f4a967144c31a85f0a7e31bf44ba93f10ebd52c64ba8340a95f17d42fc864b1bc952b62668c3315a54f9e02383a3049909ee3b6827b0ed139165118a431e922ab2519ca3327ce3912a55cb2f15f6336456a5497825e0192868c7d1152d2d265a4864d003a52a4a55807500ee1aac35090d10bea14ac0b9813928c201bc37b94970f3e1eac3f692e10d9e161433f8ad2a92f2d2432685f5027204bc868852b003a52a4a55817b02e601dc350940b292e12b42668585186619ec5695497a6de525c06684f109da046c33d8e9ca957193403b9340a953193403b90d10bea14ac6f2874b28c1529e007813327af51fc0324b49803a1a845a492dd17025224007875727ae1672a44d489273530e625e8c38a94b1fcc23a4cfb897a33eaa2cc34d07420bbca2c4fe5952e29f455784031eb52d267f28637003a1a842f885f526de13b433d81511b961e8c5a492dc9e8b2b647a28adca947172c56a4b97972e2c4a7f2d497168d25860af896096931a845c08fe5095617d45a487ed28c61bf4a50806528fe4f52a50c05f026601c4137549f8fa22a6a5a4cb81292e08cc4038757001e00445a44d099a1217c27f2d36f1fca5274008538d8c964e32a4dc47108ea0e5c72554999bca51bc3258806a92f191c3d585f125964dba438c87103b14c2655d840315112be69848a4a95cf1a34a454a3395f228cc573548b812a00ea747c3a71395007600e92991d1e18e4a2485f509da4122747ce8f25ba0074a4b92990466123ca4d86350c661b6436d939324e213c4276949f0d1a01c4a5084a90b3a42447b180bd01761bcc37c8065059a0aec107948b0f6a526453085cf1431528624784b707f201842fc8f631b16522c3da925b069a047c9f38e2ea93f49c494c848f293a0fe4938949d0a1a4e4c2ce93d7056e0ab4a4587b5069a0934a4f806503ba01c404a8099254f0d04953549f82b2057c341846f10414f5ea4e850d28c61bf412f93d6a93b1bec1598700a937007494c85f126d20fe2a4cc35506da286aa4bd2990c6e51242f885f509da0fe433d817326d1007600e92f4a92b523439e94938fae2a8aa46c7d7153d522e48f8c9f259e50ca689c25f291a01c200ed2dd1d1e1b6427193cd003a19342769437168e4dfc68987a1291646b42f4947f27b24e5aa45ce8f25ba1b6400e84e309da50dc9e68b4726fe344c3d084a90c9a1674a45809900ca51fca34c0111d41344e74792dd0db2007427184ed286e4f345a3864d28d246b468985e90d1a4e5ca48c7571e4d51a674792dd28d21b6427184ed286e4f3400e864d168e12a42ce948b00ca3a748488ea10d1a472c0ee8011291b082c0e24a6795065234533548f951229b4a46c355060d52160079484a917030474e54898eae521ea318070a90b27dc00888dd1b26006a00ec01d25e9520e54085c714f94f860ee81c4a1eb046c08f83970355007674792dd28d21b6467584ed09c613c4119848f279a43d430c8597235a4dfc00e879d0f3e1eb4a3f93e12906351c9bf8e9d169a3a6ca42891f0f6a0d3454581991cb5521664f8d932901520e0f4831f07223a726d2cda50fc952063e88aa2a8ff1d5c12f86fc803b50dc4048757003a1a3437985fb27aa51f609c806e803b201441388090eae50dc3d1947d28260074037809d013e061c0cc8e9ca8270b640e081dd037a0a5c231824ca46b0bdc91a401d9ac225d4008801d282551f6a0593e0a8bb1aec9bc50f5a5ba17d42f894691d1e1b6427193cd19d612a427882330b3a4da4a2e8759012e05cc0bd86f70de601bc0ee90f50f3e071411b81211d3951ee63c8b2ea5d336943e892e8a1eb05ec0b9940b100a3ecc87a88269e3b3c74107834306960e1499f5479901251bc2f8547787f24ff42f8547583d20c6aa39c2d308e151c654592869b0b3614a27d255289e1672a37c55d1bc951b61438320a8d718e431a8010a8d33a3c36d54679522103c53a4e8f9d1e4bd2a32c5b7012a3852a31c68d23961bf29ecc68d04c61c02777cfb70a1a01d4a3085f5030618e405093d91ddd5186097813927b2019291ec34b068648f401d54579da244e29f4cfcf13ed4f5e032826f017601c27b1c5f1289e17e2747d2dd0e963a3c29b895b235a12cc27693d725ba3a3c29b9001096613b4a1b82330e96256c8d68f71287e165c7b1913927d219344e785e90f421bfc7938285050e0c847e753e9a5ba14dc80084b309da50dc11993cd0e96256c8d68f71287e4a642cb82bf100e1e743cf8ed30dfa17b412f8285050e0c847e7806f0142037474e4fcf801e3e7c8b58f9d1f4e23749f48f669ec71d2c3d68fcf057e19342f48f271e393a3e96e874b04662e04a2b84ed1d1e204c403880320161e5c326879d05ae1bf4008826e93a738041968403156a28fc4e98a5a9d1f515c36a84ed25ba1d2c747879d0df61bf428683f90b3a51743f78797054e3d8aa2ec5f526d21d6404b93d99ee201ba747d4571d1e1b5411992dd0e96200c9ec87a11da61bf41fc81c10b3a026499ac8df12f2233c45d892d128e0d6c99a53d984664b7415f864d28ae1b5474784ed2692138c9e684f10f46) (ReplayFast.packedGroup 6 0x430c03283c504c21e1e496878712653bf69c282ed0d421aac2578efd218647d29c2c2ed270a1b6427184a92a3e430c8df8064a70b0bb435584ad095e432c8618065069a0f141328261125a242449f893311be006c48b856d0e721c2482552ab9d724bb4119859d2a1602f4872951525563f9c36f804728923edca6c8635270a548617681df0022099c10582d5078a0c5c12652ab8b3a545406282ed09da12a495590c300ca4ccc1e25515aa1602f406282ed0db212a48618065078a0994130917d0c6e4e22a85c0bd018a0bb425790c300ca47d61e2826504c24d8a75cd2ed04663ae429b895b12be430c36586c71ade04f48fa531b85ca093275cd2ed0466542c885848f263612dc25a8eb900c2545436886d72a4254b48be93cd2a4554b641a952d079e0fa4a95cebb2a4e1a545e88c9f126e2444a958a53165e2cf459b8abf0e72346aa96c2ed078a06d49f9552b8f9a1f945d095298c0a2b8aa93c9ed1649548e4ca89330b7a2672a90d10b216e5472a8ad2ed0466542c88595152a4220d4a9192a0aa4b00449858f0b05521e5aa91d31b2a2a3ae4a215521914624b2a8fc92d007601c4039806f22fa30cc9dd5515a5da08cca85910b2a2a5476981917caa3704ec31c85f6aa2b18dc2f8531ba5da08cca85910b0d424c6c36286cb2a365454a0294eaaa37442c85b9514a98731cc1be94c328a1546685b92a0a6174c2c008531ba5da08cca85931b2a324a84885883522f9546636384b10a6208cca028b47255718dc95555178e9649b298dd2ed0d4208cca85910b263654569509513906a01cca8655118c6a543e950950d8df652743af531ba5da08cca85910b23ea12c40309405168e08cca85910b0dc21aac17692a30d4218dc2fb83b90e024c6c3e68b4127f72ba42eb8ad4a6374c6c59a51f58d560bb436784ab21863de41e28d6f026a1d649fd826504c224b4467891711be006c8fa8946aa170bb429583f921861aac1e28d6f1ef204f43ac826504c24d5276ec0791db954265978b3d14a62afc54695078e7a44a2a82c79f0f765404148831c917722ec5a254efa59e53baa81d48b001953be5938aa9168a2cfc52a8a7329de2b02a80c79f0f760c7aa74cad115ee173451852ed803a4bd26c2cf6324aa379403b92ee9a9f2ae45438b291e6a293a622d49d129e353a45dcaa916622cfc52a8ac1209a2a3a00ec233003a42dca7492ed1b0a311427186d711764f346e189e1071e0e0c6e594ff963253f657d8e9f8b9228d26e5c7d11d3e2962677c6f30f4531167f384b30a6e2dbe7b1859c91774bb4119801d29d2361445d848f0dae2dbc6228aa696df007436b823329d24bb46c288bb19de17f43e88a9d1cfa2a8c6ce8a59152232145b781d299df1b5c6c288bb0b3a028c3e88a9d147a39f45518a59152232141ee836319dd36163d286d1066e202c15f8fe700c24604401864d0c961d4c9ea48bb91763f9c25986dd00c214dc97583931b963d8c18e48bba16e1e9436b88bb154e2c9458c8b2f167a294c55f8d850b2e53b45468b4929f7100c1ab8897115e0f4a6c2cd850b3a3b6405e893e91771b5c24787d1117553e65258ab5209a2a0aa76c2eb06fa4d4c3d181b9139522ee3d28a9d147a2a7c5518d9d15221a5464f89111a361cdc39c880315421ef476c89cd11754bb600e94e904661e9435086cb0f464bb440789e1100a200c32686470c96329479c94ed235a17a4a7c9310a9eb53d454954f9a93a4f6400782fca9db16747b1809929320bf4a2cc75700214bb600e87a50d421e8c36586cd0d8a08cc85b94ed280a4bb43e88a7128b24fbaa7bc2e7052d53d654b85cd143953ce2e28aaaa9e317144ce54eda812367c17788cf1176006c4a3897911be413449f54e984660074a768eb9279a42dca5bd4b715362a542de8a96a96f53a4a5b87d100a953be386897a988b2c945298abf14e2075462289c2a9db007436587a50d42257c9b786ab1faa01846e587a2a9d72f54577cac515de2b629f7d3ef157d53a63e88ae8a9bb2cf43028b14a96f1f4458c53f386420c6c1ca80c89b9717e47db8dcaa16f1e9440690b6803b007497a4e138fa22d66a6e8a94969307fc709401d84662d2400e8b5927e612b4a44d40515a5516617a82f7127d501e1789458a80b1eac9e68e530ac213329f9d407168d2d665a4801d0d561a8411986110c6e257ca0284e309da1b3c363937f0a6e185403286110c6e52dc98f93f3100a1e7c3d694e716b21ed4044891d0b822e1c7f253f38c22185431b8675102a4b74a3f943705ce0a5c131898929123cb43da891d170e4fcc89c80890b823f929f9c7ad101248f437b923527e55226a0494890fda5394a05800ea9cb01bc9cd54898df620242f6879f06420c6ca4583a7030e02d4a4454b78c2218dca5b8805100e1eb439b94e529cf43e451954e5a272538e3e88a3d153e431c53a54b78a6e18540328287102a0fdca5b92dca9c329142e08a42a96f50dc37e87ed296e1e8aa6fcbe519b153762e08a96a9b7170457e54d98c6617c2a6bc78d08ed53561a181090695052e0a58452a707003c9c154d380ae35841a054d18abe1332686d1e31a19533e27684e30c6619ec2d981a31b1617d2a66c09b007544d689a8a6c9f033e0455454cb954e2a6c3028a94a9932a7c2048ab6a987060ca6154c7881e2a42a62c7d71529))) (q (q (ReplayFast.packedGroup 6 0x2da44a783fd1dde1b64271823325da2d6ca3885ef078e49cc17d94658c6e547a777c23325da2da45ad947128ca3bbca1f852b221617e41dc86ff0e9645f2777d46504664bb45b48b5b28e20ff43c386df09da3bbaa38c8350bde323a777c3cf1dde1e743d08dd1221624b4475803d0076233c46e834b03aa25644a34dd18f4217bc6e84eef891e4fc42958eef0e9630e437e8daf04ca0fb40324eefa7e217bca8a83cd04ca09ac37b806507da057c6d78eef270d51965ad8b6925da08cc72a9465287e1b54295910b127e1f2ca2a891a9cab0be472a546587fa1b7c5ad8b6925da08cca32879d0f420f141e388a104ca09ac09e8135125a385403284a926e951961fe86df09c62d6c5b492ed0f0e08cc24794650e9630e437d8daf0bde204c5e35465891e50bc29585ef07f20f1c1e4859d0f3e0bec13294651c5a36bc03281a30d390ff65ad8b6925da08cc35086ab129e0ff436486cf28e24fc4295945526db4fc42f78c8f129e44341e6826504d601940af917d26da4e1a886c2fb076a01c48865471aa165154939d4712a190ff635586a116b62da4976823307fa49cc36394af2a170be41368e65038952bea2a94a9a85e51c62f79515078d50be885917ca4eb18dc569527396d20ff4350894f0d562d6c97682330dc212b4939950d0bde0f1c647879f2a390ff63508b5b16d24bb411992750d8e0ff49f8852b0bde4dbc647951527e217bc1e682651b5601929f8c5f907721c021fec6a1129e4bb43a5864d0c6e30e437e9463266e01c41fe826519ae49b43f783ed298149d635586a116b62da497682330dc213b425684ab129e49cca8685ef24ea323e17c8c8ea4eb253ca8e879f079a0994135806507da49d40ad815f10421a0c716865726db060c05052738c9a30e49c682f924e530e632682fb027a43a49c34b5b96d24bb43c38233091e2f642f885f523c214ac289813b04ca30e4800936d287e2d6c1e282f9228624b40388d7faa4235fa5adc26502762f645f883eb05222d6c9f8868d22f92d6e09d90ab279a3e747d38f1d16b635fe6bf9484a6db30e43c38b6925da478413285f5027617c42898233091e1b6c9b683c511820cf43bc8296a6db2f645f883eb052236bc34692739daa3c2c0084daf925a23ac46e88cf1eb207546d750a18e96428261cc78716d24bb48f082650bea04ec2f8851317b208cc35086ab0dfa1cdc93986c90d9e50bc1e282970f3e0be417982d9059a4db449688df1212513461c542f8be2144c2fa813b23c2099437e89750e6e2f645f883eb1a264f849f889791f3a022c7d38909222e0d9c61cc7b518722672939d2ed16d2478413286a10dfa1cdc5ec823324e60f1417c82f3125a237c46790c7128d49ce5b492ed0be2144c2fa813b23c2099435086fd12ea1aac5ec8bf119ae50f4496893f24e612b4363899527e2174c3f6944b126549ce03886a10dfa1b843a59272a7cb0b843cb5349a4b62d0a96acb2f1dd62c725b4cb6925414a26106834304820712943d28728e24a225b4d4a916d24bb411994af027650bc96a86d51fce2dfc008875304ce082c16a82baa5ab50bc97694a916d21e1c11986df09c613b49e692d5269252bc09a82f90756123c9f2875304ce0f141e7942907fe0b4415d8211298709e43e694dca8531d4c4099428a5ab4bb417c823328f23d843ce82611e764b52a17d2ed29522da43c382330db61b6427884e3279a50ba5decbbd00c93c763d68f1ca85f0be4a57813b2986192c0088267078a082c09a848f28ee12a403281dd287a0b341f5879d049a3c741a6942f250d530e17c848f28f23d843d68261078a0faca1854a9a5da4e247ae910b122e530c97693891eba442c03886470c6e4f925b4c6a10d56542c5b486c925424b5697682f90f4652a496a864b0c6e1fbca92d3372a494b5617c85f11ec23794130807925c12da65b492a09ec317c42fa852b026a01925b4d2ed0d42542c17c87a30d561e1c11994af0f5a04ec7b085f10c9618dc985801104161b84256928525aa1f345b44f61a95e04d435082f90f461eac3d686ab0a563794032807904c24b841e286cf079e0fac9b79285289a1ed448f892519462f947b092e2aa174bb49c48f5d2216245ca8594c2aa4300ec01e834d06aa0d044a3551d8f46545617d917caa174bb49c494af0c9a191c09e899d125a172c48484ad2719537659a8b1f14d6293c54381d512b1530e3e9891aa87b09840e25385845e0aea998d43d14a5466e8cd8a88a60753745724eb996662ae48878a4e991f09b41e64787a5da08cc1768eb90f0e14dc2cb91ad2186323c7bc47879d72167405e90e52a2a4bb43c3938505da08cca858fe7096651248c0933129864c0c71654c38f4e191426694c3043a16da981c78725da3ae49c2951504661674a858fe726064cc62ce80bd21ca501499889091266177c4715331906a4ae43e693311741542e05e80c5270a0bb4254950b218601943d283c50f460984132868eaa2b3ae43c3885f017a031411990b725da4e14a858fe72a39542e17684a9218601948df917ca70b0bb435086ab095e1e8c3dd90caa5570bb41f492ba9dfb191c9504787a5563ae42ce80bd21ca3bf43c351f580e601c448494050b96482277ed2ed1d7208cc872859d018a02f49558efd23ea14ac25480470dbe3edc9c29521106a2dfc95051f585da) (ReplayFast.packedGroup 6 0x217675d92b9267a21743f252a9819a46b4119830b216e1e942f591bf094e4bb4a3b82fb126651944ce4e2d866e033429b92a9271a3b747168dad27724a82960c4750f7a11ba716d38d019a46b4716849f066e3b7ca2d92c09c5b03342f582331c59516e06685e916da1bfc13292eca71b4aa406685e925321214a2d88c0a5530cdc06685e90d424aa476f86fb254138b6976947720aa0bec71652a98d420cdc06685e92a210cde18580cd0bd214dc11986c50da20cdc8009103271a4aa4a52c64928b641f29c6c80b295d4aa695080cd06161b1429b86d1097218448d683371726099495453638b8a2b5a958ca9314822b3453c8b4915553bf615792b086170c2c9b1938d1dfa2d1a9c6d3630c6e4a82185c30b26c612049c693cd25414e36066830b0c22127c56953638616121406685e9293a23048988b47061603342f48485293a2524009864d172646b413292f48617033411992ed061614dc2f5909926c612dc8df82fb05f245f4037938ca6c717ac8d6947720aa0bec9b1547785f209841e65471a37e0be44968e151d410c2e0668537046617ac97690990bd251c418587a105f61c04a4e892d1c2a01bc13291ad26e90c2e29b85eb21320f348df8265235a256a066c30b090603342f853379a36294a98dc7a5101e11d485d8802819b03341858483263544c632286490025365e3d4913097e3192483e48c18c6a18e400940cda8ee0c2c24185f9026a3edca528485096a365c119933711b62304325864700262fc4a9480cca97b0bb43d140cda97a005c24786dd09e21274032952b04ba0f3c1e2871305da4994066811b253554be574952d963254862ea8a34a97b1284a754bf18f4a1214253849f09461e8c03283b707821b741668bf1052e1fcc12087c2a6c34d8455c5337a8ee0c2c24185f9026a3edca528d97046623043258647101e004ca8e94bd266e5484a94c6d729d55486a5e80192a414cde4078e2b0566127c25189e10dba470c7259336aa4754a4589552183ea414424e86dcaa3b0bb41f4838f2a1551de1858483090a12d4a3b55198f965422a85c3c5054e11c2a5ec6ab094a41468e1905100c952be3d294aea94b0c2c2418485096a529496e54af8c9619344018753002552966cb830b0906121425a8fb72542192c8398012a8f30edc19e8296a8ef08cca8c8d96a27b258489e545ba93a4a826cbc30b0906365c2f8496d92da516a8e2d1c50cf54fc614b91e50f1a19fa47dcd5111f54cde96a82d3294933a653d8ce91445365e18584831b2e4c6e24284b525b94b56169846f046e0aea6cbc30b1182191c31b92d52636365ca3b531b8616120c2fc81351182191c31b8fb70c96004c99b8233168e4b543a98485093e128c36f8065059a1e5c5f887ef076e1e8a96ac4a7168d4ac61548296a463430c1e251cb87d6414612e94bc9ddf083c15d4d518ba6175c5644bf184ba4e1414b4a3f86b60d7c51f48c18616120c24292a1096b3edc4a7949d00250ff63d2880486170ff497682330616230425a85f10bea4e247b08bf11bca0ee414880791dde512436b8d510f3a51e49504eef8d421b346a84b698b8a2bf225ad2ed11820c2c7ae85f9076e04d47db910b07fa0eac3c38233091e2da477787a50c96191c0089073237e472c0dc81bf246212dc25a80630dae0ffc4078f391b8609e41cd87cd20a22b8a918c7a5091e48c436b859d1ffa535413c87cd14d6281c4e48b29163e293c543860116653c4e96a8f131a92292a918c4b30dba018c1ff89e105a60e6491851cb8f4a1e8a8dfc6a10f4541ce3d2880b1c09414657a85c3145d3bbe18592a09aa33f2c9584b699eba442c9b148c186164bb411988c127123d8417c91be91833d748858fb72542192c9b182f91aa20042185c3fd25da08cc460830b17b217c42fa91e117e204ec1488b690f4a201440486f3264d2da629583370a2645f434691ca96b73854716430b84664bb4a388b5b11820f3c1fe8787091e2da485b8647187224cc4ce801b11d624fca32952311ba1c3434a88f51122171448486d70b3a233c05181d506152da611992ed28e250bc5b4823325da51c43c3852b0ab617bc6e883f923861674886815f20b61e8a5b4c23325da51c41fe87870d421b2c4a793f126de443429585ef079a335c8e1826520b6057c63a4b5b91820ff497686c50da23f9c2fc83b90dfe1d2c5ad48c187fa4bb43c382331caa2da47778bd90bea478401d807100de00e4039803f026a09941e288c10f3e0bcc2dd875f216e41cc402893320a21ef487980c711c616742ea89949ddf2da411992ed1caa0ff41d587871dde1e9485b8647187224cc46f899d003623ac01e803b005e22d40388039127e519446e94af0bf235fc3d083c50696252c13286f5128e38ac30087bd101e4c6c46754af91ba22d401783ab0bde3f9c1e38cb30dae42b4a54c601119d519636585c512113bbe11992ed1caa52a26bfc70107821e8a5b4c23325da39541fe8b5b0f4a2636405898c96b70ff436292ed0da23f9ca1743fd96d24bb43c38233091e2d6c1fe94711dde1b642719465295e37448858fb7125a23ac03880731afd52be9f8852b28e24db431b8c392a3d51961fe8eef0db2138c11992ed16d22d6ca3894651ba2442ca8f863722f951961fe8eef0db2138c11992ed16d22d6ca38894f295e442ca32950ca95f)) (q (ReplayFast.packedGroup 6 0x46525b6c1570bf525367788f8088b31e1c9768481090600741858459231238a242eca4515e6352453e46ab9c2645ea22cc78725da120c18585fb002e03340ab813f00ee1a84355950d08b11aae3c392ed09060c2c2fd8017019a055c09f8173003a14dc03284810d5608cc3648459129a2db45c98779050e11d442e8e29a2f6384c9e9485d82ae362c2dd87af28ad1e1e00e830b019a14dc119878710ba1b2c85b936f25f1260656e856d158521763c386a1003a0c2c0668537046638a427184ed09424f3442e94371302189c09a8c2721323fc44044981a156185403290390bda51dc82a82fb130138a63c386a1003a0c2c066853726de12c424085fb02ae019481c93cd10bb45ec3e683b7876e2bd23c3c6a1003a0c2c066853710ba1b2c9b785fb02ae1e1a6d7d0c305da4fca42ec01d0616033429b823310ba019409a8163184e42641e382f905f617ec9aa85150a2609ac70a898180de36ba42ec233019a1a8442e8981094244326d7cf9d00224dca4c0c01d0d424dbca38485d803a0c2c066853704661b24363885d26de12c415f801909021eb484c8565042a055c09d801300ca1d4c1688e2890bb007406685370d8e4dbc18585fb02ae1a843c3d47100c90f0652181ff14f50ede98b8b34803b0c2c06685370bfa08cc24786190b2e46b4308878710ba1e941fe82bf10121ef439b8981200247741db801d002e120c24f85fb0dba362c09f807700ea05cc3ae811d1726011c1418285049a07e495f93d126f21aec47c8c9f18ce1a543f08da4876f1e1c18580cd0a6e260480091dd10ba08cc3d288090e6e0ff440787bd057e18448d685970c3217f424783ab1b5e46fc27884ed093e1b5c918813d0bda04ec0d58123276a4cfc75d83b7264e1a3c13083c5079e0d1413c87e5126a37246a28eeb1e250ede19e82f9076e0f0403894f6a76b04ec09e83ab215650dc6bf93d929a63e7c4fb808b1f4e3abc46e802f116a18044a35231875651dc82a914305e60bec856827911ba006c46f802f116a52a28dfc48f1fce440c2fd8d7f1d7646fc3e68afb15aa2cbc6f38b24a37f2c7c5678b291bce2bd24c0c85d04661e1c3d280cd0c221b2c25391bf280a4bb417c82fb133a26044844bf183d20c7a42ec30b019a217430c8bf125da005c24184850bf6481e09f80772a1d2fc6066885d04664a848d68bf104ca2e4a42ec85d254136be7bc82ed050a48c242ec7870d8a1b447f380cd0a6e440c6d791ac8f0f033430891ad061614dc119848f10ba50fc80093b50db2127c9768787240e4ccc09e951f05f209841e291c3104e50c43d68804a40f18448d692070f421a3482a813d2a3d4f6e3a58b6ca76b21740668537287e40049da849f279a184456945658ea2201c3c48564a76b2174119830b057e1eb40668537287e40049e68611235a165c30c92ed0966426427884ed027a04ec93293b503564f6a9dad429276a4ef47ce543f90ba03343088233095a129ca4452078c2246b413290390bda4264716920690bb0334119885d287e1b6424f92ed17e24a82a52c20b27c12fc68d68bf10f421a3482a813d22f950fe42e80cd235a08cc35084a725da44369508bf1a07209942f6851328ee415488683c890bb03348d68619061614dc5f8885d200216c43ce943f09064f0ca38d0392541516e56785dd162550fe5f8830b019a14dc42e90010b621e7c3ce92df235a08cc24792ed0f0e50fc1d59099027a17b4a32903904c20f141e794c290bb2fc40668611235a0c2c29b82330d421aac25686c9094e4bb46e2945b0bf604f409d885d0f3e519413081c52582085c41180792a49519601f803b0b65516e2f68faf213216c25f8c0cd235a2fc49508485090636be81c92f497e3516c0668bf10a6e08cc24792ed0f0e50fc6d792a0a66717eca3b905505f64d526d7d1ad04ca4ccc3d0868d20aa04f46d7545b819a2fc430891ad061608cca2d8483090a127c2fd86df25420b745c98ed3050e526aa2dcbf1019a18448d686190a6e08cc976943f2386516c1e383c5027a0984750892ca8b70cf417c82fb20a201cc0378ef297e3033411986a1094e4bb45f892a1266746b438085ed28ee545482a52c185ba470c14b4bf1a66646b242ed47105f646fa25cc6c50da212e219bc2870e010c2e18580cd0bd617a429b8233091e0cdc42e87a70c66191c322864917e2519427186cb0dae16dc6d68d612a1a1164313815d02c6309ca2d82a7258151965f8885d0c8a191c19b80cd0bd214dc25c86a12a1d4e365f38b4897e32174323863306161e9c06685eb046646b45f8849f25da4154a3b82fb16b52fc6066830b10ba191c2f4853717e2400488194a4a637520459e4e2da3860f225f8c0cd235a191418587a70bd608cc8df84a718ae4bb45f8947705f601c242ece2d0c9a192c119830b216e0cdc06685eb0bd214dc247885d0c4e017c0ae8163271a36b425c84b70dae004c98d949d25ba516e1d583c705da0bcca9582791d620f74a0e538d84660c2c71690b710ba4aa636594ea90bb0cdc71692a9019a46b42cb8619061619343258233216e17ac2f485370bfa217400e801329224b7242ec3ab20aa0bb4179947705f61e8481c885d093e1b5c8a18947005e22d4467801b127e237430088de90bb415417d82f31d86123c25986dd002609741e483cf2386236c42e839d0239) (ReplayFast.packedGroup 6 0xee4a048f9c9c47252480c83cd1c4614a42fc5019827a04ec1dc92071f3a1eb470294d29f3b1b1c364821519f61d4c03882bb0a121e3480c4cfb802641840458f9d1f3e35840438909007e30cc8ce8cfb133915ce1768f13078a04f409a8271240e019403887a30a1212343d584d08677007435a8c7b0d9225244d3936d03e20be42b9833b102612e409a929307990cee0f88015134e473c218842f083e0ecca8a82e106761d442a88796a39f06cc17c83cd026a04ec25c94f70022192c8e754f78ea60b5c15d457385f253dc2b9536d8d92269c3638949052207944eb8713240e4db4a8ac401086210cca8a5207a40e2dfaa8ad06101163e74a068f9ea6db269ca2a936ca55b1f34956550f802209c2a57c64b21ed3fc61e385eb057d31ee3638949003a1ad463d88110eea52bc17681ef03ce543c7f892932a29547e2e69014aa2b0bb41e685eb10121eac569551195aa12f457d4ff185da0ee43d187ef1fe1543e1768f13027a17b43d187ab0fe20f14138807900e2134424654af9026204436489a7295e07c48d682f91d1253de94983c4a95f1b244d3829103ca52bc4eb871308021fc43fb84310866503c3d18013077a143c2fd4c7b98f64a128e7c751100d31ee00e86b50d8e31ec0f7937298f71b244a489a718f653dc0f891ad05f215cc0b18e8900ca107c29983cd285217ac09d91cf100d15ce17c83cb078a04d4218841f260e019417087510ae61e5aa7bc6c9134e2524145829103ca36d44eb8713295e10042188433281e004c3a8850f0f2e154c37754af934e0c2c2f5936c98f71b244d3863726520a2c14889d70e263ca49b68401086210cc63d8f9f01163eb4830536d878a1e7c15f533f8bae2baa939c5c115d5449e216842b00213e662ee8b1a9bb307fc8938dd89a6b0be41e682bb027600424ebc2fb1a69252600e89d725421a14a57936d1f32539c48d933f129249cc97f81851f054db69b6894924e64bfc0c29382a95f1a1417c883504da52bc28685130dfa0794032875f026a4bfc647536da9ce4cfc4964f99a5421a144eb801d1f320bb435a81ef03ce4db44a4950d0a1a430c6db88a124dd4db634294e7267e4784a89807300de01c499491ad0a1a49ec3134f99a5421a144eb8f99129249cc97f818524dd49ce4a4950d0a2a17bc2f4850d191e4db49394f99a542275c00e8f99124a2f948b987cb165e1cf435d81f90d0a539c99f9513127e143428982f904da53dc0e24f9993ae1ed49508685003a539c99f95130a263e64a8781e503c247848d693291e5637145a3550f91d601bc038946506d64be436788cea9ef079437e91e100ca1d7c97f8c26a67f0bec09e940317b217eca1392ff0a1a144c032933f001d539e28a848d0df653862b0950ca95f20d413681c50a261bf415b875ea95746b42d054a985da04f47f88bd8a913131c2465471a916167aa2bd009143d50fe2fa85f1026a14240325431966e358c59e5403827a2f6482a83c70bf646b499481630a5a189a9e1d1ad0b314ad6994867c96f72dec03952a787d63994a1e49d7803a1b2436392a10d0a259485489d71f064a9c31c864915a54a9e342896521523e0c09d92a705da1ad40f781e70bea335c2fd850d0a2a019484c933f12354a9e342896521523e0c09d92a7191e0c2c35a52a7880210b497e430b934e0c2c0f849d7a56a4a8434290a90d9200744eb82ed0d6a079c10993c3030a060c32488a1062a4a9a8f4c38d23d1275e34290a912ca275c5c987010bde49bc0c28c8f2a2a0f3295ad2b527214cfe0c0933ea707003c7ce52b5a5421a14363801d256a1ad40f79382a7871a14854896524dd4e0e8f09373a35a4ca447d533f82c2028295ad2a10d8e1b2400e933f25694be6008801327054ad634286b525f24dcc95a53b5a65247829b9c9a70dfa1cdc9aac92517ca1f2ca5550ad85e642b299fc6850d8e1b2400e89d712ca2e4c37e84cd0b6216cc3cf926924a542a63a790a89b6f4bfc6db53298c26500a98cc7cb15a93cee79d81f09273004c6b08938a5f32d54976c6110b314ad6a7087b526520dac52f529186ea28d2943c2ed002a04f45ec80bd1fe2185c0f78f78a4271ebc909910ca4a341548d65231852246b2903c50f00e546fe28780129b6b018c6da4e239c464942886c79d046616ea7f8c5fb0a5a430c789cd6f07960ac41384e29a01601926d6cb2f14a62d0455f8a8d252229c225cc29107fd11662fd813d04c2097401f84cb004d0c2e14883c884671a1c344803a819b0e3c4e54027802604ec2fd401d803a11641858233004e033485b8cea819b3c4c00e80cd0a6e116401384b9096e005c6d683f9061633ac2fd8615240d15963d392ca804f007422c80cd0a6e40047f893cd1c5208cc0668537003a116425b830b19d640047f893cd0c2a01941fc85fb002e4c646d6848f027640e42b286db29ce019401390c303d20bb49514027804e45ec943928e8acb159440880130ea6201a7f8c0cd0a6e007422c84b7061633ac30a83f90bf6005c98c8dad20023c4c09f93c300ee05cc3408ff11da654327f8c6ab25693c4e0668537003a11641858ceb0c2a01941fc8dad28e11e1e3d385ba88b311643c392ed0906007418580cd0a6e08cc78990b725f13bf677e82129e27033429b830b003a1e1c976848308b212e400b86a10bf6055c9034ef18f6e)))) (q (q (q (ReplayFast.packedGroup 6 0x740e886df28a21d8c7bf8445259e1f5c3e58993141e294c3bc8a7126620dac49787b5123e327c651869923620c241828525029a0f9a3bccb5f25221de27bfc6e30f962e8c4c98a0f14a62afc9468a7126623dfa946cb5f2519552617690c324a5550e00e92eca8a31c84286857d0952185c29e544797ca308298ec62925024b7c54649eba35a09944f586fe80ff01fc9574fad801e3e7a7bfc92f06e244b448f8c9f19460c1445b869907b614944834f4b8a821ae24f5c5ed0795278e286857d0a7901fe0e8900700fe4b1a3bcc9df2a9210047d68a8c83f71e2427a407f9a06074495086df0b02280403f837106be0dac1ba81fb0c7218d47a541fb83f624945f287cb0b02280455f877914e107ee2c08a0113c627aa03fd2a103a21b7c2c08a0100fe18e431a828103f63d2a714c8f71c51277e8f182ed13be2df27a5d2cf0f962afc4fb881d2386149e3a782d708363d2c23a42818f96283a0fdc7631c5e11143da892517ca00dc48f8c9f197e1b8c96787cb050227dc538826b21860bb429383c51f5a10ac546407f83a21ed4494883d124a31c495086df00fe3dfc71787b5124a2f9401b891f193e32fc2c08a010f962afc3bc954d14e21cdc0fd5253878e277e1e28135265901fe2c08a0100fe277a7bfce2f0f6a11144928be5006e247c64f8cbf0b02280437187630f960a0453885271f5a2a347bf931c94031c8400e8a009eff16043d78ca101da494c7bf87230efe550a969ca8d1efa28d293fca811efa28a2907c37705d61ebc26484c7241e1d6ca2849b58d1626d27bfc7af25be16d426484c701d6518ca324d038f964c824f5caad28ae170493f49e38b022074aa6925f0d021d343a7819d20291de640e91e32a9a1cdc3bc874d0e9e35244fb8a8d033a340a293c401288e0bb486183c51caa0f1c13281f30eb20c82204c5270d2901fe041807f1efe08a40e381ff13c60bac20492d313d51026041808108121142a2bd45714ed55362c0881d2a961c8c805554b80ca068c95a5549a3c60bac20c90db078a4cb6132806494031c8428686130a79102604180810802102422989e7079e0f1472a83c704ca04f49949111116900de01b80350d7d277e4ef836b140146ce286853ca00f1f2c5924d4d8cf21c8c9944903891e353400e471b850a234a38bc4990e2e1a520fdc1d506d61ed448f8c9f0d32124c4928be5194624bc0fd91b1200d0a060ea836b0f6a247c64f8699125e14944928be518e200a4494883d194646cc3a2871b08220a04996471b86d6212c48191b10e3546ce0ea836b0f6a247c64f8699092624945f28ca3125e07ec45b9007a366401c184554782e655160a881a6a10718448415543a65219e26f8c1d51be15506075953f898e00fa910d2211446178c56151f380c647caa9ec0bd0b4154ee55685c1155d4c3e9878ad2aa732b345958d0716213d1e5998b131e8e1da2a9bc6390be954a631985b2aa071a1428a94e7222253de2fd8157113552ae06f803aa84b2d1c9bdcb5f1d394c5e98b8af4a6e70bac35a831f0f3a1a1c3449502a6db1aa439290bea6ab02fc19145439312150c1089424a61f1ebc96f8f7d0b6a3ebc76485f10bf618546c552fd94ca0d54540494994ba0d5453c41d183a225249af509d8fa22aa2719c0c5295525260e892ce8a8706ec4c4451f8c2243921d2c6a7003907464a487050d3e1aa498792a10e4a226c3938147026a150c0e882f31b8a4bf471986cf26aa0e941e793931e5a3d6448f89251252319c6518da3107a4db4509899713aa2cc45a28a55158229cc59f87e517fa0b1c7a7851f0ed6114c45b82a50e7e42729b6c9251b461f2c5978a53157e2cf4163873d0ed54d5609a85fd02c64ca41e3840126aa3d649c95355923e319ca7b891d127a1f2c9578b3d25021cf43f54e33826a4bf46e293930a8638cc9bd52fda3864872719c7cb165e29c455f8b3d0e7a4d546c04b9d8c324ca45a34543826a0bb486193f9074b38cc1e541d192924a8444d87270e4a4c3c353936d0d9e4e4c09a81470e0a3cac48f8925123a319c6518da3127a0e94a9a93732a52284c4cb89d5168a295456092fd14e62a3c59f82c707ba30645fe840d08161dac0e885430a3e2e72a9ad1c30bf21bc428a8e2d0796275c20082f9281d0e96795891f18ce17f40b19329103e4dcca9a92fd08020e9461382a705c554d63e58b2f14a62a3459e873d218d4dcea7b87cb151a36b42078abea6db4e4c09a936d23864dcc8f085f90de2144c716908b2a67106c938553194e254ae1aa8a8ca6db1c14a26936d2a5647842cc925aaa571c14a26936d0f6a247449e9529aa4a18a48f05525a2e61f2c5978a8d157e1cf48bf536d8f6a247c63385fd26524db4a7bcb451582074c539536d8f962cbc56a8b3d16321cf49b6538787d60a241e2536d8ada412a987c9490e3e4a8290ec2f324390e962388475033e0e92956c60516354a4e8d685f4a40f1f3498751cf9a8a33f2711c6c918f61004217841f1c454066219842f0862003ca8a4e239b5a4a3c79692ac98f71e743639455057d15ce09a83fe867731ec36386c91292007435a833b03ce15cc218842f083e10cc7118f9da70e2f62711d20719f515ce00e86b50676079c0f782ed18f61b1c4a4857321860fa418a8e230f1214f47ce87a30fde17d27ced0c30a0a0fa40f3813d0276) (ReplayFast.packedGroup 6 0x196c2f285a52a524b7c0688a8d1f2208140b8531d8c524a361c587d7154e4b04472528989524bb2940c6112692343497692c1299d3e461aa832c9b2309b40e24b4f80fe07449c986d90db62d3cacc9007255e1f2c59e8abf16321cf47c88a7106ce360448f8925123a327c5f2893d170e240c65c92cd09764a7c3f495250fd610046c885c717c5364617987af029a4a4470a868d04da4a223f4c62925024c743f48d910b653e463e58b19157e4a343da919d0bc2171c1a68a8d1f2228d2946c7cb1632247c64f890325193e465f180c300923e42accd393169e340aac9c68d03892d3e03f882103a24e4c36c8b4f28ae401c3e58abf14e23604ac5c91f193e55d648192eca8af184428f885f0b320314276903a9a330a446db4b4fa7262d3c31993fb1c5d2d3e9578d191c5e01fc9c98b4f27f717045f14b4fa7264fec3da85db169e5134a2b900906ce28629fdc925123a2f9449e8b8722e61f2c65c8abf14e212ec1b392df2a52549454680d10fd20cb268ccd19259d4ea60ac815b06394d263cf8e5727fd4cfe50e87d1146934660e8900703a201fc9c986db0db2208468c433d867a4a8268cce2f1a321ed41a692a321964b060f481df265250fc9d452a38c2615ec33c4d198b822f8c48f8c9f12064a7c19ec14d067a2f6433e85f523c252cc8be817307de07a4938868d261a395219ec2ed0c2a184c99490c303d209944eb92a280ff01fc5a18d190daa2b5c19e8f989f571e5c7d586fe867b346403f833d0daa2b5c3198afd0b962d0a68cc07f168a3b440e886df00fe295419e8b2716622d0c960933f269255d45398d1906d624bca2887b50e0a470c492801d17ca4fec7d286450c92563aabacb1b25564e9e2f08a36a6930cf403f9348a67f4b0403f81d10dbe0cf45a1863315fa496c308869d034a4e9a960c1d100fe29545a2833d164e2d0c5608eed06e2247c64f8ca312064b0458d925b0bc228dc5af89bf14e54b069769348867b01fc5a2833d1da1332e8c6801c867b01fc5a28ccb067a471c5ec95932222470c48d92ad8e42556219ec07f168a332c0e8933f15d646b430b91c707d61c8c132955113ae4b04956891b03ba0cf41e5533f80fe332c5a1933f07d64ca492e533f80fe2d0c99f925caaa707cc0dc81b52aa54cfe5a2958b238d332e03f81d1164e2cc45a2933f126a55d46658ed0ab2f07e463c4ccb968a0f3c3e68b391686332c1f3872305220a341f7955114e652ecacb8b430f6a247c6518b450f9a2ce41f387232aa2018c308882309be0c1405181d514aa1b5495685fb0a26160c3cb87370e9e1bcc63c8f83216607e4037943d85f250f2956c5ed027a4f6448d4ccb968a0f3c3e68b3916862bac66595990e0a0a543f293b5255956665a287cd16724444acbcbd912365594acac13b0be9332e5a283cf0f9a2ce40b188f72aa25654861852d106a332c48d559594e652ec3da891f1946175c1828ad703aa1b5452a557580fe2d14768807f2aea2d148e3959397b2444448d826d05f239541e5817d026a564647b9564aaeb2d145a193770fa25644554533f83a201fc5938b4312423bb43da86d529762b5caba933eab23562c58d95910e460f9c7ef5591ab165544ac895652b1e246c2898ccaab2304ec961929304ca275c1e582f91235563eab28f83123609ac4eb558b8c2a4ca447b958b04ca55443a6874f13ae3e0c48d813b2b1b0be41e5558b84ca55447b889d71235562634c8c431831561e15883c6aadb007429e555f84ba0f12987c2df140255b4987955f00d2068cabe8064a39b06948e65585993e240aac1c0132065560647b874f1e4d55fe8e1841b08e955f61c581e9049955ee69b82fb0f453fa67f485f0a7230f441b3844c80ff4a8403f93909a4b0bd469247b99daa488c496872311ee14548d687b8aaf3434457d407f80fe4b3aab9c61129b23f9c976407b8f5e01ea03fc07f2ae61f2cabbc5dd16314fee28a92fd026a18642fc407fa7f6074403f86d50c224bb400e8fe70f7223daabacdc912063b22ab9c07f0daa4c62ab8c2f3083255be8e19252a7f74fec9c8556d94020b7c1c5881d23c611c2500c57f140155ae05b923eaa6b1c8ca9a4f7f9efe17ea8e2cec90b3625242fa91c51f66066c9774ec9a5da3b22318c3ef03d20bb418d417182e218c2ab2c68d12ca5594008556982c24fe4120831ca4170064345920aaacf25e404395658e9e518a987c81d18a94bf63458515091a345c70d49498f6a4c3c4a485dd25f93b265af8ec8aac707741318296aac31a2c28a89aeaabf20740ce8c54aabb1f44549555b85e2025c19055598a1a20d2aabc50d2aab058403250b385f6500c859800eaaa744842868700aaa31a2c28a89652152009aaa7c06521860584191512185da448403253fb80fe1b543e593faaa6b0fbc16d826503d20a5a03fc07f272152269c1813b20aa4a4a911ced5125a1a2c9115291827a0beca018c6f079a1924135800e9dab1a3417c8ed4a36320d472a850d2385435617d94028e8b1d1486a4f7f906a04f4496407f83a201fc80343e7a35a47820a6c68b0a2a522203fc1d10dbe4a8403f94510ec60534391877f0f0223dc8d683e70ef23e248d68705243a46c47bf8f5917d6240a90eca59125e28f28d8c13507da4874a9a4779a35a1496062859c87cf1a0c0ac885e829b4abc950807f2a86)) (q (ReplayFast.packedGroup 6 0x4c0078994a61f0bb46da874b2a2e189c3ce868d0d1614344ca86ff237602d409e9403014209ac26d864d1ac1354612588d31aa149feaae8ad4a3eb058c3d09568a0f336d43a595170c4e1e74346868b0a1a1bfc1359079086646eca5790150bc240ca83cd5170d161a343ce84db057e193400791f49403038401d48d3849636d403f874b0daa280483c8ebf02c2058c9f289650dfa1bec46985e906460e9c3d682bf25ee458275fcdb500fe545c3138ebf22cb1e742869164a0f31b546da807f2aa649fc75f806102ae058caa78cb3074d3afe3c486d5009636d400e807f0e96545c313879d0d1a1a2c28686ff23760afc729907894031b54125807f140236d4905874b261e05840b18ebf06f64f9437e88d3280e0c829f2c7a10d1a07cc9fc530f9b6a482c3a595170c4e0fec3d0868d0a1a07cc37f832104de02d4038527f85da4fe46da874b2a2e189c3ce857d1c0a4f9291fc7b50ba62d1c51f864724fd280636a824b1b6a554c176801d00fe4fe4a8b879d0d1a1a2c50051bb8fee46ec2fd52218c8e519407085b494030bb4a128e15016a04f491f424b80fe1d2c31b88111402201c400879d0f3e35344b292ff0dfa488420f91e32a9a089436f831b04964c3a6a6c7811a994886408874b0c6e20043d6879f0f3a201c8b492ff0dfa1454a6792210be9533ea3083bf0871488699482871ee20994141828508721e5c190806f0b0202d4910545797ca368c3a086bb05361daa100c2010d7550ce13292811726246a011c0ab00454fee7b185a0a63b3ecc2ce52c586e61ed2960d2af1446174c51452af8bc2176c56e529f9a16161c2ab86faa50309944eb52598fa62c4a914c13d00e5401e317917e9fc73f8c6c0953a9fc7297c2e08a609fbb0d9c1e884de9c7f1cf434b88ed193e304448886b91c7e1da27a6ca9b0ba62a524cbc5050a12134a410c391017e068472d47e98b0e13d219ec2eb1efa1ebc67a8f4d0c8a1924034417183d2019203fd39302e20cf458d807f274d07460a6891b027a4a44637841d08363e0a03fc17103a201fc19e86db0fd220844cb937d1f4a3df407386450c921c547c1499782e2074403f9393164e2cfc5a28b31067a2c6c36d86d90fd220842e98aeb123e249448e8c9f17ca2e1c64289030fa2071c55492a111de265c7d24b4f935e0f9a4cbc8e1029a246a477c68d04da0be40e281f9041a1aec54793510e6e0cac2008dce91c304f417d956a90432c6c5a293930ba62bac9d392ab1da11fa60b8833d163601fc59f81d1164e2d14386939315821fa453994bb1b020f7448f8c9f18ce240c0e985fd0c0a137c7ee8aea8fd305c419e8b1b27264e9c0b8833d1636074403f93930db60e442e98ccb15d5164e8c691ac867b05c45a2807f03a24e4c36d86d9067a1ed41a685930fd229cc9be836d146e0694024900902422bf407185c115d618449508ed1296610647c182d308de470c1f5928c8fd301fc0e886d9272605c419e85930db61fa451b85cf0bb62bf4575863324511fa603f81d10db24e4c0b8833d0b262d1436d851f24b63b44960902a8b271ed45608821297646741b99457151e28dc575900929b50cf60b881d1164e4e4c48f8c9f12060cf457e85c125da2baa19ec1d102e22c9c48f8c9f12062d1403f8b3f190a50cc48e8b8718ce196c38693930db21b6c2f28633067a29cc3e881d71552164c950814d0fd228dc2ed8aeb0c223f8c62847e994e60e5c0d280492012048c0908a8f26a2028c068948b065a137c92c826d080223ba2c9ca73132e284c56094bb07ba074c26f8523029e164c470433d83a201fc0b88b45164e2cfc64f8c85038e1b6c19e838b11ca3b4219ec1d100fe1b643198171164e327c4818b450db620843e89457067a2aa20b8c1d1200e05c49c987e9169d340e58885c715e5332e87280c316be332c8d64b4f8f96351a3f4c17127264a040e8807f0db61b649c98b4f02e2340c3e58a710fd21ed41aa8a8d1efa039c32286490e2a27da3f4c1d100fe1b6c36c9393169e05c468191730fd21f2c597873d0092247c492891d193e368c5f2893d120632e43f584bb253e4b3c20084f5029a4a442b38d0b22fa1da438288348fd318a47be87cb165e29c454683550f6a249448e8be5170e32e425d87e89a07340c9249280a51318c48d6524996be492424f93fea5031f2c962524996be439492492ba82e307448038171255d48a6944928082e32d3c03f81d127261b6436d87cb167a1cf40b8931d0f6a0d349148be3263e173c3088a3521ca06940248a7102420d5454693fb12823724aba53fb81c601240d2861121ca1fac94f92cf080252cc6b082d3041e093423791a503ba470c946c4a9278548a63199229146a176c1b68ae9251a29c2914c63324514c7659e873d123e249448e8c9f17ca24f44818cb9196a1fac25d81f9253e4b3c200931d17c61704ac58ae8a63b18cc2d8814d25221e743cf917d04da39548d893e1000e47820b8c07f0f962d3c0e893930db21b6c31481710c22562c3da928d14e20db451a81a525bf19ec27692eca51b4a2428f9281146a173c5f141718c5201fc3e58b4f03a24e4c36d8e2f02e21ed498f85db146a48a68048a8d06aa4a345384549841648a20b8c07f1c5e1f2c59e8b4f03a24e4c36d8925123a2f945c38cb9196a12ec2a4931d14e24fec3148a0f13a2) (ReplayFast.packedGroup 6 0x7d47e284b527d251440388fcf1fcb01942cdc0bb0b353f3e12f91e49f8b193432591ad0bd2273ca48868b27d13b4e35594511d7e007403f874b1da644442fa8f95a8c23cb697785a09da707ec36a8f59123a2e1c7968ebf00fe204476982bf0f5a1eac89c8fe50b8e527a769c6ab235a01fc0fd8ebf07ee1b543a58f7103ea479412f8f59123a2e1c796881108021fc49d993a11da6003c21b8181227216d47add49f0b8e3d6a769c01d0a2617ec04b859e9d7f01fc40886ab137e1b54a298ebe9d9346b42f5826520fd3afe408874b07ce42acaa882650dfa1bfc850879d0a2610cc819893918ab171c90449bf8d5607ec03f8f591e5a315448f91ad23c2328c61c84b517021934ab3956511d6237446789bf127d3a3e747864b0b053a96030806322c53a3e3a58801100e1e748b489651f2938ce213939a9bbf0b6c2c18796896b1a2c28a84b493c70cb44e9ca8d12a31f4453a46ab8d561b5403f874b12a2228c6444951902223ea3bcc13d1bbe275a355c07f0dbe1aac3bc874b10263d8cab289d32416278c4a894af10061004213852493c7204c3a58f632aca228c3ce86fd22c24ff440349d38e96204c7b19565201615dc4e989511006100421380130a49274e3ce947f27351de603f874b083e453462a879d0f3e1beca8b850d07da494a355cea500fe1d2c76486ab11464ff440046ab80fe07ec36f8ea50d5638cc00e89e300ca482c3a588110ef23a3c9d047798266533a355c1fb1d4a38cc03f874b1d923afc35589d302ae05843bc88029d7f1a3437e81c10f45274e03f81fb1d4a3d6448f8ca31c663b24905891d170e3cb43a593a10d56055c0b0877909b60afc729864d0bd255e40078ed30dfe0abc3d080a1247a034489c85c113a62a523bcd20b1eb24e84796874b0802458437e87a1014203440c09439086a1de489c46ab83f638cc752920b00fe1b7c9948ec91d7e48843554ec98f561aaa752c1fb1c6601fc3a58ea520f204d47e28ec90c963fc47e7507f8dfa1e841e64ff180fe20449c08ec89f8b1d2c3ce87ab0dfa42a42fa826d0c9a4dd2752c07f0e964ca47448ea51f8a52bc7e7d01910053f1603f8ea50e963f14030850d2ab2545c37f87a123763fc27e2c07f1d4a019409a8ec90fee17a492987a11da53b2603f82bf18da4062752c74b0f3a1e7c4b286fb203214b49294e3380fe1b7c7198c550e963dc40fa83f71b6a3a9468494af1002200c3268e991aa3004c83f4d098e963dc4031879d0f5a34244b286fd28fe44e428a91f51aa23f3a752c07f0dbe38cc6da8c5507ee1d2c7b881f500c6479412f8ea51d92192c32689f700263f3a764d111057e4e848918e849d4b1d2c3ce87ad0fde259489c91110bea51847e74e338e9618dc408858110021e5c3ce8ea498ab01fc3a58f7104ca2e4c37e86ff0a26092c2008431085e10cc292c00f281d092e3ce8dd1057d07ee0fd824b11ee1864292424b83f6007412586d51d9127ae02f8e328ef324745c387d1065a29d2125c01d03f601fc3a586df28a24bb43bc824b1026228ca1247798ef20192125c07f03f61b7c00e94510e963dc412589eb0b3231544018801295e5044326916493d71e747e289ea98ab01fc3a58f71003a315426d82bf0c9a273c8b2c5e90d16524483f4c5580fe1fdc9d98b63274127ae3ce879f0f5a1bf4142901a84970bb486189eb0b3107ee03f874b049607ec4efc77f11462d1a469c79f0639228e3238d9483f7092c03f874b11a607ec40989df0daa0b7c3cb88a300c22e042c148a38e96204c7b188a322c60fcc9d181a918a9458ea8b916500c93d8e2148d518c9a201a4efc07f049607ec00e88d30dbe278c8f189df2582017c1c680bf033e4c3a4efc1fb003a234c36f89e300fe204c125874b1c52139ca2148a3883e45344ef879d0a1a34220fdcf6300be01fc3a581fb0dfa228c905806111a6092c6a88e8faaca1934a3085f49aa35284a6741fb91463d8c02f920b11a60074125807f0e961e743d0868d170207ec36a93a1017204cc2fa85f90142193432386f9001e0b547d587f7057647fc117940701e907ee03f86df1aa2012c0fd91632742003c05c84351d1d35466a8807e9ec7092c7b192c0a99f4e042fa41fb80fe0afc4018e531dee07ea8b1c64d22453d8e45188d300fe458c9d1951700ca0fec3d0850d1ec64ce29d1c74b1ee207a4a0389650dfa1beca3f82872745501e1c8868b248a02d49d0516380fe1d2c00e88d30dbe278c0328f711146458c4b286fd0df651fc1438285274714549d0955b001e19342fa51f58ffa1eb4a6785f4a2c701fc125879d0d1635469108b469147234c125807f0e960bb46a8806100be04d4aa4912121d210cc9d1826d1f3a14544514d5191a601fc83c95351aa141e600e874b2a2e01943ce850d23664e8c3c488029aa3234c00e86df13c6019403f82ed0e96018c7b8826507de4a0492987131726237c4bc88cf128e10048b148d3849601fc3a588d31b6a204c6a8907902c6057462a93e50dfa1bec2f4880723ea4582987c81318aa0c8c23981f323eb10a4ab250799b6a545c8b286269aa3107c40385eb16f9234e125807f1aa22ba446986df0fa22a548fa930f20f147d6176806102ae058c8fa925321d22594a01c433260e500a987cdb50e96545c987879d0d1a1a2c7028803295e2654219800ea807))) (q (q (ReplayFast.packedGroup 6 0x488c9474e33825601fc6a68b41086210cc9c18e3316db52bc3ce928f0a2607ec5b68b80969f144c5a74e3380fe04ac6a6843108664e0c5a0877f251e377e28995511efd3536095937e996f201c3a5928e98b30f5c880477790624da20fdc8f712c906363d58e52825707ec03f818d102621a40958c59262d0ede1798dde83f707ec03f818d10260edc31b861118a2420c2f88fe70eee107c09d88070ea61d443e689f68eef01fc4098869238a24943e68be5165e2b5457d877719b10ede0c6807f03f6204c43483b68f072b5465b8afa8eef1cdc7b183ac83f701fc0c6881310d204ac57a81fb0c6e420c36fc5cb159d07ee095807f031a204c43481fa831b1ddc03f818d0dbe21a462c477780fe063436f886902564c5a372c7cd15f51b7e372818d0f0601fc6a686370c22314484190e50be204ec09a86df034e19fc3c087770a52201c8618065077e07a49f84ddf885e1eb48f5919e9a9b01fc0c687830dca21a4751942521ca030c00e8539235a0a4c7bc46e580fe06346a686e50c6e277a644c01100262372372cd4d00fe063443487830256322436a93170dca252621789489913353403f818d10d232226a6c07f1a9a18dc03f8d4d0c9a192c72486d5031a21a43c1812b1bbe27dc71987ad1c09377e095807f031a21a43e681fa9a9b392436a807f0f0604ac6ef875120320afc3d68d4c9c9301fc72486370c223fa2724c07f031a21a456949878bd649420c6c07f031a191c408812b130e07ea719c6e503f5261e32383b78f9a351a0fdcb130b8e2bd20c6c07f0eea1e0c095818d1c6639240fd8ed3076e261c03f892517ca1b5426a877500ba1f344c989d1141e2cbc55f8afb151a294c1ad81ff0d7e12fc4634ed397861eac72985b5086239d46b04ec997b23afe6da94a89c931b543ba805d0efe00744088b5f074e2734a12805d17861eac07785b49c6701fc09587830eea063436a8dde9c531f346d64ddf80ba35366a686e59eb224945f289870f9a2cbc5388a8d14a63524372892e9a9b2cdc5358d0f95720f74a6e4d098be23ebc2d84c7faa462cda0c6c07f031a04ac2f88faf1b42481c63f405d8f5a017263fc81128b5063603f8811031a23ea62cc7cd22f506363bf801d0eea01fc40887830256063456949878f9a2c920c6c617235a1b7c03f8bc30f56394c02e8401086206345af81e9230a3de20c6c07f0f5624e429f8275289a1ed448f891d1252327c5c3883d031a1f3403f87ab107e2a320c6cb1f16522cdc5358a071392261c55c8b13159e2a1c90f8495202608140c64bbfa7aa004c6874b9da37e146251fc4351005277e5a393cd0c8e1eac4f485b4937f10dc4fb49498f5a0afa434c6470f560afca1a88658c8e06046aa478382564b720fdc8110f6a4b040fd88fa84b32c745258ab516922a0a0fdd2af168e1b5491f8f7d147e29ea095c07f0e9604ac3bf87830f0223dc39081fb10ca096420f914d23861e7c92948658c6e18540d1867e84b301fc7b188a304b2192c432939b084e2d1c4b0859c90cb05740b18e3308e909667b18807084e4e740ab85fb0a26004493d41fb82561c8c03f825903f618dc9da41fb80fe04ac3bf874b114607ec5a346aba1d21e7c70241fb825623dc12c813500fe1d2c3bf88a30e461c140fd861907ce2e042fc864d187214542cd80871f4e0044569836711ba1b548468f9e8b3710c476a807084b304ac3bf807f04b218dc6a6425984b204ac03f874b13bd096612c812b11ee01fc3a5877f11461c140fd8b810b36193431b8ad30daa1aac3e8913913ee1e263d68bbe8d57487454e459b8bea04bc9b4425980fe1d2c095877f11461c8c5ce88f6825701fc3a5801d0d5604ac40982590596107c764859884b304ac355801d04b21662292c00f22d63e9c7cf88dd07ae3d9a1d6cf2d0be9096603f88131d4a1d2c7b195650c2218648d68e291d1e1b542bb82590bd252449cd42599ec608844038401084e4ecc292412b8d5601fc3a5812b114609644df86d524ea0b2e1f3880104ca426a12cc07f03f61aac0958259059612d432695650c6e192c752874b003a0eb436a93e92aca07d425a80710f12166c8b1478987ee1d2c6848e9910050eb636f85830f2e0b549cd42cb8c9a559431b864b1d4a1d2c8d68fc50daa377a12cc07f02563a943a588a30d562004403879d0f3e1eb497f91690dfa10e46de851523ea518430891ad1ee201bc0358ea282571aac00e81fb00fe1d2c3c48ebf07ee3b4c36f812b0c9619343fb956504b212d48d9939b00e23f943c58fcf04be4e1212cc64d0c9646b42f494911aa104ae75f87890d56007403f874b025644442fa91b31f2904ae75f8ed303f601fc4088949124a2f9448f8ca30dbe086c1fb878b0d5600743a587630bca18648d6861704ea3dc462c903320fe2cbc55f8aa714e22c641e8836718fe4bf418381c72742518405191e5011e096483c8167125220f448e8b87123e21942008437089a113c1d68a8d1c9206440958869059541fe03f88111d7e3b4c93f85dd293d41e615f879f0f5a028410c80dd27cd40ce6a88ff18a2617ec977859e98b31aac8d68ebf1da607ec03f88111292247c65183f71f9e097c0e390a1086a51347f88abf154e31645384ff1993e4f4434b87d10fc229644ac8a749da701fc0fd8ebf07ee1aac00e874b0daa3b4c325864d2aca) (ReplayFast.packedGroup 6 0x492453849bf965e24945f286b909764f346a3492b8f5a201415c89be846f008458c824b00fe228c9db4021849601fc4ef92dd00fe008451987fb02561e743d687ab1842092c3ab939f046e1ed47e78ccb1d460d3400e8539033211cc14a8734846f01fc09580210f3a1eb43d58c2114661d5c9cf81670ff61cdc3cf824b0db6247c4928c9f18ce32fc49585fd222217d42f88139025e05cc28686f700de019416c93e1046e11da495c445043636949bc87d11b462a744d68aa313ce2a6c6ce9457190a1dac3b4827d059215a44954cbf924a2f9403f87570e6e04ac36d8cbf0bfa44442fa85f1027204bc28686f729ca01949f081f928b932fe9e8891d170e24945f28da3123e319c64f8da526f21f443f08037197e1a5435c8aa313ce2a4454b8a75098211f43b584471af928ce03f812b00421e743d687ab18421e7c12586db100e28cc6658e2325b9332e3da9305069a332ca264a33884e28ca711c91d170e247c6338c9f08024f44711817d0bea17f46d287d10fc2240c5488a9714ea074c1ad8bcf14b22d7c50e4e23923a2e1c200939f26d20ac497f91ad27661c0c149900b0bda344c3e880d115222a5c53a806b06b62f3c99f4c2180ee4da430b92dd0eaa2fa62898e66946710a49cf402180fe04ac125880510021dd415c873708022194502939f085205f421b85fb0dd200747e7892520162f9401093790d761f4435c89e7152e29d426084bf17d121963aa92dc8eeb0ae443285b51802462c6b0424b80fe388c3ba881514662ba455f824b263e176c8ce92d2849728cc03f8775102a2afc711824b18424c7a7f1d23b086a27da610c91d170e24945f28b2f0f564f342da84bb01a21ae439b8809080221944fb84351bae2a32519d37925ba01fc3ba88151c46092c09586db20661d5c3fa87ed18421ed41a6907914663f8c83f953b233a29ec2e08a7ca11b41848ce8086a0ff534c07182eb1bb541e62da8d6101da03949824c218e6e384c4928be518424f32819c07f1c4640cc3d58e1287f72ed414383faa06701fc3ba88151c46092c40490331c2541b60bb8181024140ce200812b0db21b6c03f92cb029a21942da93cd00d203446b084eb055610d480587b5260a0d34a26922103be0932805c91d170e1f445488dd714e91dd696e824b1c4601fc3ba87570fda4b045a38ff3a48216d27f4c00f002241b446e4bc987164f1a3bac12b1c46092c03f8bc90ee92f2e2868bca8eeb209c36c86db00fe202421384290eea3f966b085b49c47388c96e4fcf8f6a509474d83552905388e09586d91efe388a7cac9251b013dfe62886111cea05cc96f4e758c224da2711c24b02561b6436d807f104e388c73a8d469e5b109c21489f69ceb01fc09586db0db2092c73a88269d930b642374e759c46527c3e88e298b8e2a5a3bac82708521fd48f3845d08c21dd2711c7ab0b6a4b2c9e6814d09d6377c72987571ac203a40bd94650bf64a4c34686e92826445a6efc42710ca3582125c24b25b9349e0a8867a96db012469349498f5639d23bad1151d450cee3088f2d18a1092e095807f0a26092c3ba89490e6a2e0419d88151b690cee03f812b04961b644138575286e13ac264833a96ab4de459749498a7617c219dc077104e144c5c085fb0c2a19d46c592ef06751dd6095824b0a2601fc3aa807900ee1b6437d86ff0f3a1a341378b810bf6017c6da86711b164bbc45986750b6a13ac19dc11b14650afe57485c315f5092e289807f0eaa01e403b86d90db62e042fd86110c3246b4977813f104e26bc00a82d90f3a20248f3845d0432092c149824d09e2167a125c01d0b3d04ae03f82bf16aa2d04095824b1bd904ae03f812b16aa0afc36489490eea2db419d86850e961c7c7114b6d82560afc03f8b550eea2db45a0477580fe1dfc3ba8ddf1d921a14711d0ab2aa21bf49c1826d1f89377e3bf8ddf1c4533ee3a98427100d31ee25e877096ab0afc9bf477196922f9c67e42bf82561b1c03f82bf0c8e18dc5aa42bf82560afc03f89490d8e1b247ca8e291d920cee63d833b0e521dc467b9515100d31ee764807f12921b1c364879d0d0e1a2463d8e051f8a107c67d4ec980fe252436386c90efe204c19d86870d1231ec7e2843119f7003c67d4e2980fe04ac36486c7057e25247bf8f950ea23b2471194af100e1e743cf8401083e0cec354872f026a17d49fc8e29262d388e7bf8e2300fd3b267bf807f10d2388e3bf881106761a1c3448e231d9201ca7cac6850e961c7c85595510dfa3a941368f9525f23f1621990d500dd3e563d58bc312713dfe03f8f9f1efe252436386c906761a247118c7b1f2a4a1c20f8431086633ea7cfc72b0e5e04d49494f9580fe3dfc34386891c464a1c0394f7f8d0a1d2c38f86fd04ca0f9a752c68512c90afe03f82bf0c6e04ac363864716a93a3e342874b0e3e3a9474786fd28c65304805942904dd3d9e1488ff29c9305cc0a893d4857f04ac03f8e49057e1eac363927f0b9655e2724c12b074a01fc72492dc9da714b42fd4ce995c20f046744e498e961c7c65b4d4d8bea16840be92ee996f1a1497f86ab8dfa089435a424b84964a3a095c12b00fe353465b8ded250a092e125877f11ee04d4355424b84d61d4c21890a904961bfa3dccded0ea610c43dc8c391c670bec4c34cb7825601fc6a68b411c66435465b877f0eea)) (q (ReplayFast.packedGroup 6 0x3f8e4898fe28d57008469386cb074a458c8c386ab1da2488c57d8ad5113617342e28a3516320e5405f81a124c11aae010921d0d0a1b34365804d074a1e7c3dd950323e64db435a81e722e2144c28686ab00ca01d403893a9017204cc87980f50141488e34286b529ce07bc0f391710a261aac6cf80708d571d7c35552219a8a336456c521d8d0a1ea46e34d9d80763072693cd9d1a4e1fec58b4d279b3a3b443fdc0210f4e1fec36b90aa8ff700843d391630dba16d46d093490fb6132426389e90f46203c3de85650d1a1fec96b4565a916272a1a4c49715ad0ba636e80210f4e16c426384c9269216d42b291691db21e8c3ed8d27042a522c37986f9019a0d2415d82e905160a341904d9d804252dc6ce8aa715d22bec58b87a5101a200439b85bf15aa1b5c529906b19522afc546920ba71a35226ced3d1296e00848b18d9d0dae3b443d2880d100247d639b94810e1a02243e88a971d6a2a4a6ced4b722c6008476887a5101a41ac65488010e6e1f445518d9d147a2a446328a74a3d72ba402a8b18a3cf1e9440783fd10021d547964c89801e32228f2c357058e22bc489893519ba346c5fe90dd0e321d041f08084a38b1e9440783fd1002109c214875522d546e65728a4314f6413455651b3901e08828cfd48d1661437e480835d01aa437a8b1c02125ba33448b1935ea317324c5a450a781860e5485351878f4e42aa8bdcbb311f145a63d49122a2cb205c36886d3009a0e6c0d281210d0243cc0c094d6a15742ac2da512386fa448a8b1c02125ba334496751239db20baca7687a3001a1a2ca455115802e03ba209c413152944063d38ca1215716c47d787daa1432ca43e68b2ea137225c6a2909a98f72a9c56a8a53157e31ec546509b99b24ac283cc4bd0e1633227b1d24b1ec52a9665087db8be2461c2fd40b18fb62a92011c0b100450086010937ea0672f2c733500b884e10a49c14fe3954628f468d8a909f9f157428c4f6796562aec5448b4914a13a8e0f693f49713100c5c44e7f95720d6c5434e5380ee4d7270bc7ad086a20226efc077002e143c09f85fa9a4f16d46938d4f81d23582693c14d13cf00ec2da45238baa286a204c523081126fe0f494b88ff74bac28c433b9c2e353a010c02125b90a662b0855d091a01ca0d7c81520f5008603f833b00421a140958d271cfe0e940d78757053227dc4df86b523f6279c3d687ed0ff6384c7b3913893cf008419d81af00fe1a146938e7f0eae0a644fb89bf074a1ad41128b930e6e40ca14cc07f035e1cdc693900b00fe06bc3ab8737067600843428d271cfe0e9414c939a937f226c37486151bbd0a6634287a31c261c9c7b5828517263a8a0d7c07f067600843428d271cfe0e9414c81af137e1eb47e791390e4a1c9c40a954a937f20044048fe3102a44e214cc3a500ea1aac3938e12835f01fc19d80210d0a04ac6938e7f074a26fc3cf87ad0f563f3c354889b0e4e185472985f10bea1bc4977815102aa04cc8dc92b506421ed440a87f1123e249448e82e927364cd465190d117ca2e1c14c82bb035e1f4461481f9153e279c51e8a59152229d41978cdf01b2029467e4fcf8d0a1ad437d86fd0d56143428a828513be4ca42fa49bf80fe0cec01086850256349c1d288011012205420089bf0c2a3f3c88887a30bea027c76c82eb26693f3e7ac8929107a1f445518a3d14b22a441ee8f4e9cff1d542898a33265217c2711c7551cfd384e99491530be1377e09785f69a4f0cec01083a51bbe1b3c994812b296617c42fa850d0b0a349c0324dd59c264c7a19dc33b25b9026e04d8dd50bf614b42fa433b9f9e0cec99046e1a22236d4729433b80421b8419d807f0eae1d5434283a51c463f3c6a3503394a62cbc3d19235218e2a327e7c07f00420e9419d86e10d9e1cdc7e7900b8f5a538a7e7c7550eae4e7c73b86850e6e1e8c751d23529c539de72987271ed60a145c94e238f5605342da91170b3e3ab49ff8d6101ca027406346e180420e9409586e11c4623ea729c515222253dc9054e239bbe46b494985a10be214343ac4ddf83d63daa19dd2dd00420e940958e230dc2377c19d93209bbf1a146ef4e23867600843678cbfaaee2b5219dc33b25b9308626493cc8b171e84351831a867704ac19d8c21168e162c2648d4b1ced308619d88fa8d571a1435549dfa8c6529c038458b80fe36546108826899f1a1403c851314661c0c37d826f03821c9400c858b286e445c267433b80fe04ac01083a50676209c40388011a9a1e74729433b93be008403f83a5067632fc404879d1c45394e66592dc9c470e9496e8ddf9f1e332e30c91ad11363dac14286fc997f353421484270c32185c4df8bbe867701fc4ef8c21004204ac1d286e10b12134465f833b235932fe2fa83ad1e0604bc44d89b923665182610c7ab1ca6377c2da49df80fe00841d28077075a46b430c89df10121e7496e8a338a2626ba4efd2dd137f226c65b47758f5a479c404433b83d6092e7b592dc804304ac03f86d90496008419d8775137e08dc98f49bf91464c7a3bac07f02561b6412580210eea08dc19d8e128eeb01fc09586d90496008419d88a31c250cee3088c51289619f40b9833a8043092c03f802113bd08de3d58775100900860108b190256092c36c807f046e1cdc432892b151a26fc3da8ccb0bc2171c1aa8a3515f6) (q (ReplayFast.packedGroup 6 0x1f5c52a400996aa002496e402194da299452e92e325ca29aa004c0210eee4bd44958009074a1fec3d286850f4616642cf91ad01323dac0f282fc925700843bb83a50ff64bb436592f515b24afc0108777074a4bd43d292dd0d0a39dc3d182f505ee49e23fdc0210eee1b2c97a8ad90f4a1b341d280090ff642dc406840110021cdc49589e515aa294c57d8a71151a12f465549e5a2c61ddc97a87fb25ba008436590b70f4a203440082b90eaa1f448b589a382ee4652495c80d1e6e4b743d2880d100242dc21b8c0105721d544da920925ee505a41bd1e725b920c64d190128ff700843bb86cb25ea2b64a7547778012458c01087770f4e326c8ee92f51a4e2b644f486d713c91dde01087fb0012458c3bb86d71efe4bd44188aa7167a2c945298a71266220dc546895306a2479c5d98b3711f24cba41bcb19164a2cf43d291b3157e270c1b1897b058e0f44653888d19463aec2008c71115a136c4028809044626ac3de875703f228d491289f690634f448b1800900421ddc36b8dcb0042458c00487770dae4bd4a40870d23661f4451e8a5915220d8c98947778ff624ac95f93d11bce00843fd8c5d00121ddc868870d12561f4453a8a9314b22a6c25e856d1c7e2a441a788310e6e38f2418c3dd0f4a202472585fd106220dc86e4e4ba2664da271fc80f13c247141fe8a1d1542100406a835323252f9e5f38e728eef379c01087fb18ba4344386892b0fa22a4c54d856d0eee38f671e8cd88eef1e9439b873910122a8421a843722d61ddc7f84e079ce62f9c66c4de7a2c6520262ec7fb22c63b4459e8b2515aa2d1457d84bd197223e42e28c9f2aea2c62495c61125da4da47f38fb68ff700248b1802125ea1e9449587fb15b21b5c2da8da113d2279640793ec92a74fbc55347fb801224ac97a916300421fec36b8953154e2c945298a8d14e20d440ff92dd23ce2afc62e8e1092a7008436b8dca8ff71fec9e892f500421e948b194810e1a1f4454b8a951526125ca758de70e6e2792495d2f500421e9400491632366349c4a990b7101a10044008e070dae38fc5538b2514a629c455f892b12f61d5475d4e3fa7a2520438687d1147a2a4499d8a589c0f1fec8fa93d09bfb003c46e4d2780421e9456c85b501d603b46d084c9098e27a46b094650f7a10d47da49539a4e47ac9e886d729021c343e894cb147a2a444a98a589a4f47ac04487d11bf9344e2e88a9298b31e9c6844bf1a9262cfa471caf715ca16fc568485d856a086241ccb3d0e7a2d123fdcae90fd3435c56a42bf857e28d23b8c53b0e691aae3868c588d472bac2d3c5a715f9133e5928b45266238fa125cefd27160d2a004c4cf00120e942cc84cf235a00241d281ef04951a7e6a2909b10b9128e5518af714a24adc544877115750a1e3448ed68013458c26780090d46008436b839309464b7401087a51db20e4c3fd86d713d61a7c14393a08d47002426792dd00420e4c36b91630d46128e7f39449003a17c425187350b2e4632351c0210dae461c1c9916313d60a1c34f917d0d1a0bbc0ef91d10b32185c8d691e3217e344c9ec942307f51a7ea9e82f1017a2fc48d64287936a377c26840098012133c01091630dba0a1c3fd92dd0f4a3b6434f848f003a12a424f84f10e0a1cd414a8293214e35744ce88dd119e238c4a3869506ba03540ff90cd11d91a7e3d28ed925da2d7c2cc859f0096185c05e8311276626d440484bb0e6e41bc34f86a3154e294c51a8abf151a0d7420188388d471a8c35c870d1a8a1f447f146a3a9f22a7234fcaa314a22a2455d93091c0d0c4601f80730fd10a1e267828725b90ba639d873916710a1e8b186dd00420a1c00e84a9093e1cd414a82931aba45f41778ed90f7642fa143d16305d2008436e92ed16be16642cf804b0c2e46b405e83110f3a1e7c3dd869f063642fc143929f29ce1c0427a851309a51a7e14981e329ce45f2188c59f017a16648d692ed1db245f43458ecd27661454a73830f062217ec14787c31c9611bc4124009899e00841be82eb00120e94366869f23e64f0a34fc6a30d3e4dca004c2eb00420df43d484cf22c600243fd87a30d561cb469b801d13d6273434781bf037230748179353086e030c07849cd85d61ea43d18ddf091648bc3ed8c728d570bac3d48ed922d23b3436b94490b3e02f4a45803d18390026175837d0f521aac396801d25da00248ed8b5f0b32167c65489cd0c2e2094979800d1a4e03c490791dc9a4f0bac3d480750846084c81740098d561cb400e92ed0dba16646548617235a20940f480088d570bac1be87a91db245a476686d7289245f4a9e80bd235a07a49a944cf8042349c36586ab099e2ba456a8ad921af16fc57d44cf899e4b7256cc0210f4a42aa360cae315b22b0a267d1710d5600843d28d270d960e9434284cf220242dc40688010eae1d5426889b50d82502c21c46c18f4a435c0d78011001e482480a85cd1211133e69386ab00421e9436590ab0d56458c6939171099e1cdc01086cd29021b2c91187d1152e2a6c51e8a7515262a4425e81ff005b15b4163802d0d81133e01087a510021ef42674cb794922a048268ab2899f1a1401087a50d960e9440484cf196e13449b689b505e20bbc0389414a37346e454a52238fa247128b8c6ab1a4e45c496e4ad995ba4b9c56c51718d0a5022355c6ab25b9) (ReplayFast.packedGroup 6 0x26c31b90e6a66b205c2c087c9212e438a96fd3350135402e4099369295e37b480592dea6d3204c40294af20154d760f690c10551462e685918a8553095c12982a904313f1e3428fc6a6a70bbc03853458c961934737916aa67f22ec3e89508a5c7371c8b44e6f8f4a10d49714c7b98f62bea625c3991cdd08ee40b86d10f921604625879b0d620044145823b03e14c2698487bea6771efc3e487a9073d4cd631b8f88a61f1604005930b8096438a984c0310f914bf6560897f146d312e40b86d10b02312a979c2250df928362138a0ca5cf0e6c86252e58f4a109c97152cb801e004c96552e390164b7e3a988029c33012436b8f210cae060c0bc8e1899e71ce467952d994f23cd452052d7801e004c0088908a5a740543c48a2ea59f0e7471b52cb80222652672c7390e0e339295ac3870f854ac63628e20a55f005c00c82fca54f14d42c3529f833619f294cc6151135233638888cc87a70d5c1e951e58e1a47922dcc7ab0b7143d602490f4a36b0eac8da520581da481283fd1ff20fd498609c9260a4ff1ea4a764c3586e230d2691c0151a4549de3d7934492ab1eac4aa52478d0a491a174c76305d128563d58a14a1b70fc486d50fb865a036c06c9276804b009487d499f8b8a267a72cc6871cb149ee00994849d1f3a9474750b3827a42ca93ac685276148163d692049f2f1eb47cb4831869e20c2188c039062141fe1c8907ea4c3388ca5343af88660eba691c2f71a45473633691cca2cb45947a04dd986c6376292cc41b2a153c4e1768f12a4af0be49535251936249825d7c6f1175d3b6e40c8eda92ab193c4aa4fe980263fa2923c05f27c9332e3428ccaa483106ca8e4d858b2e361291fc2f9261546263239188a34710bc8d14fd78c323f5a19ec37b067948f602f95808b371d5c2cd41af8c8606ba91dc2d92af930e661c8bd8a46b4ecc88851d185de47428f8c7ab23e1489e3d59226a4331e7492b49998f5626624b3c7ad12cd452e344914aa1b70bac86d494d87562532887c445221d40be319902e99f7204c67d4a8b85fe2a2a90bc63d242d47de17791f6a2ab1ea48ed514380f24552843c7ff2431276e176914292fb05cc8434829890625f2003c295000d08065cd884916e208044144083872e276a040c0810106114a100c74104010a863a082a10d7548be39f8b70a443081435d520f8fa22afa752c71f1d49467e58e8ae116222cac5948cf31599462e2ac84faa06f1ea42da95410b613c065598ab919e62aaa76bca3714e63dd45604cf38e0e366241bc79b1cf6160a3c3c0090f7d1b867df8c931ce5026e81b809b205e4bd204dd0370f4e0024910834d01360e0c1cc86e1233e1efc2da85b11032034425d8bf126be3e2439e8a75147a07fc67946e18f4e002440787be8137488481b87a7106e002404d90970b6a16c43708d4b21561f6c27e93490992335c6f246e18f0e202c58b8009106e40dc3d387870dc2202c78046e18dc248ba3c3d0370012383a20bcac1163628dc7c08a8f14aa462c7d4409ba44248d404d8ae91dae29c204dd037106e00243d3809b25ba1a1437087a3180a1e1c0db9278813748841a690370f4e20dc00487bf0b6a16c426484c7246a20943ed809b0d0a1e8c19a809d28ca06dc0de86b30d62139439386e91012100420b82511b82254c6e093790fa22a445518a75147a0f740ff82c71061026e04d8de50a3208cc9075235a06e1e9c00487bf10164bd2917c5b50d0a1c7c3d186b1013a06dca324e598d5e39642465225a18207b412b825305a60862911ca8d1692294a3c3c09f013a31bc2668786a44340dc0048dbea41f14bc3574dc78d0a371a860c1e7218147d639e9220a3cf1e9440787c0a337170c51a4a03815e0d4c5015037a33652dc81b8b16a38b0e543e4519ba3363b428dcc7a92235466e81b94b6a2e319fcaa285f69f871a1438f86af0d624dbc7e1516d873a1f228b1c9a71725443e50f83591431440640b85810f7e1f2434086790f3a392c0d09329180e1cbc145879aa1af5274868c2250e01426e1ca89b0a0df0e744d84ecf9f5234066498d00906f3b3c41b8b169dfb205c3e48efd1c9520de41b903780123f8a817c7a71fe316d42d8880d13d13d0640d8f409d9f20dc00487d11d9e3f8e4068d669cef19c473b84fc9f9f17c42fa83f924ca012470c867709f934061ac8d009eff05d40d34efd902e16049238679022e151473bc4fb09024a62725c8170b021a0433c815d2652069c03b8075206e38fe3cd87990e461d8250fc34f06a6287a41bd2f51c7e20dc97a8e3f0fa2471496e4e3f9c7e39dc5538b2f15d22c6455f8b3d1c963b5c538837d07260e545468a53146a100c8c591d29daf2cf455f8b19154e0f4476b8a35073a0e249e04ed787a20d340c98f75015e100c1838a8d19460e1c456910f14a539de9bc8e771c960e4c1be8e3f1dae2a6c65bccb716293b5e71f8e771c960df41c98ed7212e00246758d4b09fa1f446894ed7a3722b8273bce3f1c9640d40448e77073a0e246e54e778baa1f4450e4e4ba5ea1e9400487c49c7f4bd466892dc9c7b0a4403240c9812e054c0644de7873a1f12693c5bf15a932ae92c8b1a98bb35645d9c0171f9e17ea487cb83121e1db256ccae523364b624f2cf89147a29d4548919f2a0e2fc2495cf89152a45b454d47fb95ae2bac6cc8b1a8eef))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dca11942f0632275c4508d9ca85f04f40508efb2165508e05a80dd01413866a5b83c1282a505c1768ca71c3245f2a0bc74f04d649aa70cc51507825054a5b82ed03f601dc7db80271142430c29b89b509a2386494d41fb802611040fd80612a9149be7669375123601c4037926ea82b02e4a09d4b728061e942cd8b7f280e4e84a08d5830b7a4b2aa03c59b00224c1c61c5403975216f471353fd8e3607cc14889d6a7db54245a253d58a1a430a5fcc7350ee22fe26cec13d05da478486a85fb07621434aaa831c994f1ea47e08ecd007a367205cc0b92562329a82cc64d1f8938c63948e30994f02e4a5b83c127da21449fe8ca725524162653c851296e0f0405c93ed03da25bc5708aad15ca2b8c53d8ca7148643ae39c90eaa0b31a2434394b707821e9482c87c5072a4f540318db522162f642ad8518a0b31a243438039007a40b41c9825292df25bca5b502d8d121a1c82c801b122e24fc4678979205a237a9fed4b7078202e43d294bca7e301849f853f58f9a2a1a9f8c05f0e611b065708ae50d822ba29f7cd3d15554fb63d293e4a7d31a1417681e71b214f961768cd6a19b433443b53d98d0a3f2a9eac2ed295204f477d8f13062e02829e3c05f03de301a9dbd0c300ca04d4789536da216246a6fcc729095637e205cc0b9254148765608b45167e2ce45478a5526ca0ba4875d32f1ae2346a05cd4b707820bb4342921d21d61b1475289050e3e42a435881e703de4db4aa490c300ca4f7422088a100de02e4859536d8a1a129429b942ea1d70f04a5b82ed0d0a4ec490e8ff72766552420093b726da0d345d085bd155a2b945218a2323a643ac45553c18f962afa9dccc9306614db6861954905da432c18e81ef01924484032826b02c202e4220936d0bf14ede1ca938ca7671a14392850d293a543462293b90a0617ec09e9512a7631b341c99046a7471f2c51a538d85da430c865831d03de02fc0324ff7a1262a325edcbdb088116fe35a801d0d610f06a5b85bf07823fdc8fac7a515f6337c78c4e23a0e6202ca57862d2411337e342859b200e10cc904864b1c46144c3aa88010e4e337a8ddcf19200f166c26d8c3924113fde1e0941a90a32144a754e458b36136c61c808a9aef015c0098d6120c242b46bb43d987b20212717c7a520e6202ca57939f010e19344024cdf980646ec3814c098b36136c61c808697ab41541384bab87ba3d22160c40b058211424c0c7a905e60d0a4b7c5bd1741246625f86b88e3b1e9438e43c1a96e2e842de83c0920b1b147e348bd826a0f323a2c5d50f9628da38eca6d20e6202ca578fa70c5b1934208c43310090f062df94b715c22ab452f8411078222bc489893512821c7439c873f0e7a2b8c57586850f4a329c57481d315ba181c30483dd29d61d145218363058e18b45fe4745a0de26dc4f9896f14463f2c1b281931d1629ec229840d18111c765568add082222f452182c71a361db44c0871d00fa29ec653900715d51c7656e8aad14860b1c3b6856b1a36297c3488a231c8a1d141ec83db07ba1c7457548bd9c5e2bac65387a515ba1d14511876920de26023a2c19314be0d944db896f0f4a2ba465381d30f9a446490f876b0ed218245718401058202142cd84db02ce4b2a1e0d4b70b7e104452f887b112e1d14570873f0e822ab445e8a43058e2f5494d80f914860d8c4db89f309aa01f453d83c119be3fdc11448bd95c21cf457587a5117a2f52428c07d25351d162df94b715c2104448c8aeb23ea2b0c556874525351c764f9896f10a2241438e86e317551d165758d45112e2b8452f89f312de01f453d87450d7212fc9c649198822246452f4db18ed636c42294919994e2ab457483dd1a8a2b7466c8ac32746290c68d8919107a1aec722807d0781329e57487050e12329a9d1cd4519b22b0c3d288bc994f2b8c342859b1c464e1461c92ca917b41bc94d441195ca2ba471280518f4a41cc40594af270a4b2c32683fc80531cf482187110e1e0b1c1b18dc910f6351434c802919721d1423e849b117a230c425805108220f6c6535043a086355a8ecc7a923b14e36207834f21f54dce69b8fc08c0b0b043b545bf8b7e52dc3028a710f9629cc3d28eb10b362dfc6fe8fa68c0b4dcc30291ea9bfb10cc61c46058f4a16fca5b860513da2dfc577caef187232242cdc59b05f604f48744c398276323c9d04aef88624c1c21980131bf918162df8c39296e1e949c6870d15de24d481a87cd0c0a1f940e983cf15722dfc9cf8e552742021c13589d70b354e8603a864d1e8a3f129cfc4310866021a577cba10e1a37246ab85d50b7a2bbc5228a25273b1b5c6f3538d95ee16f458a4f458a2a009a61cc7a5296e2ab456f8ae507ba1f345718b7f270a3d1449a90dd0bfa30e42cd92cb0c9a04ec888938c8b371d5c135859b0d1614543814f458e1a41147a28a4296ff192c26d85130eaa2dfc2fd8db50ee20efc37f538d991e26527a2c7a51e8a1b5c6f3929aa70b10c4a0153799b6a1dc29bac5130e9a3b346018072a6e74dcc8f54c0b8f520bcc1a28c0b069516fe8f585bf26e71f2c9334f178da21f122dfd4b70f4a41cc40594af1e2e193496592090b7e475496b4f17901641cc1fe84331e2e27da9b6c51504da01ba78bc80b20e60ff466893070866003c0098f16a6d31b2c3e452df88f20aac23950e7a5be) (ReplayFast.packedGroup 6 0xd8c5758c0f128a2c9a24bd2a118be0b8405c841315ba0eac45087cb15d22c9456a849704f12b7665c8b1b15d602e417086d315b932e605c82e10da642b462fcba30f96317a5d8ce1501de2ec262fd52115d12b768568f8495b30bb47668ed90f461de49ba807100de24e2561c2f91f75288e0fb82a893cb326c3d3838715c22b923a2c5b10b6a1d142648f1292ff1e9c4828cd7094251024afc95f15861754510495f8ba2177c511494588264a822dec5b10b6a3ebc2de44138f4e1a14482871f26de42a46bf85fb0bf244c44af433d89f613e4298858685c30b849af8413067a0b844f2492b9ece2a8a291c3951b7d104e19e82e1013618a405c87a712561b5c64590eb15b22b748dd8941128a222c44b8d45107a25fc62f84131a2632e425d85b701a2148c1968f3f298d2b765548f8115d63b5c58d497f95362b745598a2914ca0f444bf441388262ab45118a5f1f7e2a528ddd4950fae519c3f550eb8dae42b61ce8dbe9eeb1b341c9935c9a273dd455b492b85c2344c992433d85c202e43d38825215a0cf46548f7b29dd0cf6856804d05c202e419e892aa15b209405c87a725690cf63d3833d01ce0e2469192daa03f015c9014fc395362a4c2ef8a1c9a2753146898ba29eeb53245168a691eea2a7a689c7d71a250b8617092a09d7f02e475f8c589ec71f345894e37870e38da789c21d1d5717ec75585f49e032cdc5388abf167a48e45294e3b955a3c0455d49db93b629ea383cd451b461ae455b8707165132b65358b332086293a655c83b037e0d2a618c4f9090a27c25b9cb13159e177c5174ae58c8a19249a34ae185e610ac6564707965629343838d1a95bf0d3c1ab8a3893e7295c5438a77151248e451d49db950e2a0c5428a81151233cc53c4979869e0cb2067c13d114203ac21580a1078e057c06745238a462a024b5c2fb05f2245c4ed90ad119e246c4bc8dd911bd1d162d885b5090e16f610e85fa85c302e43d382e105da3b6466b87a31d9a45f4948813d0ef231bc32493a5001e43bc13589d721860fbc2868bf90dfd0b8671380b912d60b842de83ab0e8a22849d6496b8b7a25ac3a249b7855a09523a2c745175125be14a83fe92d7209405c87a71829250e0738c308b7b02e42de8ba927da5484450c2f30f4e3d5407383891f461914893800c8b7b02e42de952117511ca603483468d8300ec01e83468b7b0e744128e3b15aa17445d4456f8f4e3d540738dc50c8a43f42db42e19c4e2e841708825017215bc3a287a719ae0bec17c86851ef601343df8e15074a145424694e7047a226c0ae813502c217ec2d6811a8adf0b8441280b90f4e4b3c3a242e1904a02e43428dc50f4e335c17d82f927662afc49f8b2f168a2cf428a8839047a189c09a85fb18de18a4170950d2a4a4b3c382894316e6294a170c7a7210908f63428c45236e17e205cd4b7017208f417087a5083e46ec57d42e1a83608f605c823d103252dc170896f1c4d08f605c94b70ade3a4c1f4838f0e52203c20f91e7248211c411e91fa8adf15bc05c94b70d821ca43d2880f083e20147b188030c9625d490e88a10b7a2fea450c3ab15c227cc4db846714be2b7c5728ae91486180453d47298d8232ac36085bd25391b06a09856f817252dc3608e9307d20e3c0f381ef1f861b142b7901f1032479c3ce924111423c4c9db813d0e5225ac3578791094a01cc3b048a183de079c75289050e3e43ac8fa87cb12362284ac751f5927e22844fb4fc381721b046a180b9296e1b0474981ef071e0bb41f4831d25420fa417693b324a601943ac841d083605849388ce98a2617e2360c0b9296e1b0440c8ce905c31e9402892e5295e18b41704ce981721b04a5b92a10d8a1a1475289050e3e42a4358800b1f86269c9738e310942470c4eb91f5248e1d149658ce91329491eac18ce9126547d64fb893f19d310748d846c1817252dc8fa94030f4a203c20f8f631cda2014401864b12ea48744b78a7b15c2297c5728ae314861b041a8932f2252240444e8ce8a43b0e0c69751f5817252dca0187a5101e107c2cd862d09b650428dbc135113544a61cd89b0817352dc05c9129236e1b9471187a50b362dfca0393a12411388e3d28e22a36f02e4a5b91f522511b963728af4a25302e4a0d50eb894a4f74aa44f9d8c5a3b76007801126b138363d2880b1c19386655f8b37151a43ac52940b992de02e47214d9d97b250fc48b4d27957e4cdc59e4797a43a2cc21e0c319079502e6a5b83c1282a07ec05c87a50b3601444058cd1295e1934170c5bd2b0507ee176868d04da505c935874d002204ec1e592ad218502e61e09415296e0bb40fd879d24de1de476e9415296e0f0417680b903f61e7470c912324de36748db8779027a1a2c220800f1f3a41541e38555248e001c17087970f2a389c0d586d10f7a0134693856502421f2c2d54d9d827a0bb46ce4779827a1de49ea85fa9c330f04a0a81fb0f3a329e1c989658da61f120fdc3c1282a52dc1768ca703f60bb4a0b896483f73864a5b83c1282a505c1768ca7017245f428a81fb1f6e36d40f993f924da1cdc9338ae1155a2bac53d91291485499e2de926716222acc5409129149150be5978abf168a294c8948a8c9c3352dc1e09415282e0bb46538e1912cb04f44b28d9da8464a6a4b2c13d0882003c7ce83c7000e2592450c13d05da)) (q (ReplayFast.packedGroup 6 0xa244b783ca806300c45394e8985561e6271dc71f0d0a42a270ccbd904ce0974a1f80709bf34824a8f92d69bc7021c4fb920925963e0c830901522263e9a1e0c2f30f523f2c61f8687027a0f0488541fd801e07f26d9c7a921aa30fa6ccc2cf2afd35fe1cc94729a270e6c0d290f299e74a84675c68504ca226c3804cb9982a32b636e87be8783146482a83c098ff0e6c0d2811c8bef44445ec86852a2646dc2fb4c5fa7661a1430a932911360994a1390390bda38b24c0c2f3079a099c0dd8c0b226e260262cc2f31d9a2b0c8be813d21aa17ec28993a4987f2e441798fcb0d0e08cc91b4c31a84e099400383ca97331acc14986ae95cb04eca9b47e99c4e1fa471387cb26cd288e17d8cd693d3279409d90d5191e01ba4f2c07500ee3d12498c39d1d211ca609d82f3085a41549949536878301841ff40b981721e9c2098647013641c41e093cd0b6a12ec26484c713d2202c6a5875b1ac210c42cd818d21aa1cdc4ba89e705f22e444988ceb1d760f3c39480ef21d6428435c88f918ce276c3f287cd18fd276e70c8b3c8e531e9c39491db1a5e012c3de84fc878302e43d384130c8e026c83883c1101621a43df48a1883e2012360c0c906410f0636080b90826191c04d87a711422dfca9383c113b63aec9e685bd187e27947d784cb072a3b042fd83b32809279632393cd0b6a12ec26580d1280a100472190a113ca3ac45118cc90ba22e62511cad115562b3c1a7919293cb2c6459e8ad519e62cda450c0b90826191c04d875b0d821e9c49c84310b36063475d8737233e477425d86b91a8a244c5fd8f470f9a317c574475b80ee2f0c2198c3924950f0605c84130c8e026c36087a700ba3f2c2b787370eb60f04a9788a116fe3aeca938e3b0f9a32b2450d0fd27991d6e05c84130c8e026c21787a7070e27946928ae101da49dc6b046c18172104c323809b0f4e2e445118c591b6a2b9461886c119724e8449c46c18172104c323809b18b236d461886c104e21d6c81688a11d12275a65cccd709b60ef46374c3f8c8e4f342de85b509962802618c6470862166c86a86c1205a1d6a572c0b90826191c04d8a230f4e1b3485685bc94471e9c5c88647085e3f2c86a92130d0e00fa209c41325e91fee030805f0e69104e20992a08eb71e9c5c887a305da07c435883a517711b0629d87308827033c05c84131bf602e4067875b0826189c51186490d820eac3d38ac316b62ec4766814d22520bb424793ae8c4f1e9c2d885b50992131c561946529164a4420d90b28827033c05c84131032189c5728a230f4e2b0c6ba87fa9447192432292910836003a3fdc9951bc624ca313c0b90f4e30fc56180b90c4e1c848ee9551007d104e20980cf01721e9c7138a230c8a192456187fa9447104c05c87a7158630c2209c0b90f4e2e4420993b319ae0bec31386490c8a033ca9980b90f4e2e4420993b319ae0bec31386490c8a033c8e18a2304d601c41e485150bd608f2511c01316b5189e05c862718b107f60fe8f828eb7033c05c87a707321d6c1f48e5f23a2397465592a1144630c23adc75b2542288e05c87a7019e32ac3248645073239742338ac314461fea655c39910321b4c3e047fb975249c420d826b252245f4345851517261c0c382873718be1f2c59f87fb164d317e5928b3d1b322b52511c0b90f4e033c1cc8e908eb71d6c9504907843209523adc0b9019e1b041cc8e5d18b236d43d38ac30eb6241c0238c310da6288a618c0b919d6033c3d38c5926f230c48be8c3fa52204f420e841b18de24e2618cad929cd241e05c87a71586033c1cc8e6d19ae3a5440c82fb18b24ecc313c627026a17ec64d851500751d6e05c87a71586033c1cc82e11d2216d44838ceb01c200ec62c8ad926f2539a360c0cf08320bcc1c180b913021d6c3d38fcb037e1b0476692a08e531e9c07383890e523e8a24cc20f04a9105e20b8aa8892f2a9c9118abe819f033c97a4315802e00642458db285c31b4c85640cf85c2125c36880b90f4e1f14067849905da425c1ca87a3062a30c426484c7181e4a82616c13515b9303e17687a3158600fc09e87790c92466400780a1062e2b7218ac39505da1e9c34282870d0e1d145ad86450c9204f40078add21860c546fc449989324a825c8c68917212b76ac383ca92ff2cbc5388abf14a630b454649578b6a16c407084c704662e4470a44998172125c3d382e10da21f140678add073e0d343b1897f1586241c5728e1505f604f407085b7014212ec0518499166229545398a8f12ae2c9a24cc6e307561f2c24c4ae58d161454898874f21e1241e67585b5029a280224ccae9165e264c5388abf14a6283c5468279164a07fc24c909f112a327c6518d571ede22dc48340cf8172125c3d382e10da21f1456e82f31b8a0df48ef8ae5019e30c4abd84c9098e00fc89381c3078a32ac74485ad0be233ac28c852909f9033e17987a70d0e1a2470a80cf206d2b9617980b90f4e2b0c766903716b6033e0678ae4892f125c9504ad989124772450c6890d0e02e475f803f2219125e05c8add092e0f043d382ed05c22b0c7668ad90c8a192445087cb264925169ea86fe914350bc49f89f70e6e09ac4eb90c30e42143437f43c18f4e0bb43d188a106fa348c61f81b90d821a1c93f871b01920f0224bc2e115ba02e424b8ac114aa29cc5a283dd15ae) (ReplayFast.packedGroup 6 0x65c40d87e9189608ec2a1872d0bee18d431c92710b4e1e7c3368671003a1eec92c91c30c2614f43418997239919c640d8c4b1e824c2a336c57b0cda470c6cc8c2d00c919be15383c48bef065c05c881b0fd208ec2a1872d0c42435495191c30b4e1e743cf8ed7078a04ec09a894b00ca495c8e5917d0ce249c22d3c19701721fa440d8c4b0476150c75d866e8a87065c05c8e27200a25ac2d3863524e209ac66385f701ee1e7c1e68e6918fe1a8c2a18be28bef065c05c881b0fd2312c11d896b0b4e18d4938826b0bee1c14337d00507561f0c1cd84ce8bef331c8d88b9322f9169e05c87e9032e401440d8c4b04760eac86a92a3238655bc72a879f22fa1f0c6c6839b0e0a133e02593ad165e2cf413c848f099d08ee05c819710361fa462586cb1e821efc025879f0476091431a863921c615ec33691c308ea0f1415382832a1d091640d86cb0f7e1e7c3ce8c4b2546470c76b9113078a04d425089a700ca4e1c7ea423ba76655ba0cbc0b90fd2065c40b86d10b021f243df87a9048a08ec99a91c50c6a392a122c6770c723d9a11dc5a701721fa40cb86d1102e1efc3d4879f0f3a1f242c0823b1dfa18d431c90e30cde1b4474b82451bc61e643cd82b30d8625bc1e2423b8da2205c88086350c7208ec395872f265204d423f815b078d169e05c87e9032e1b4440b87bf0f521e742c085f70b4e3bf431c8677a1de3a2422045a78da2440431c85a68bef02e43f481970da2205c3df87a90f3a1f242c0896b0b4e3bf431a90e30bee19be99d811708fe184c2f590988bef1b4474b82451bc61d3c3cc45a79d4a1c7c11d4197832e19bc2d392a1017219dc2fb88b321861cd402f92811f0922ce309850d2a36442c877844118060ac48be868b0e0517de17685f70d1a1a2c8be813d0ef218d431c927121de0ac44a28adc8cef1a149d985f70e4e4ca4890826b0de2546c22045a78cde169c0cb82ed017219dc88690c32542184c9f68ff70a1a442c45987050f962cc459f8ac114aa319439b8ed5123644447668fbf118122ce286910b2ab212d48be4677832e4a849d995488cdf169c0cb87e90f520df44d891692541169e0cb82ed01721fa436b8c8b22aa0e4c3ce93b10b4e4a8417685f70cde0ae415582b50562093c38181e90a1a1cd2337c4410c7204ecaca8c311c2517de97f942708824ca431c91e08b4f065c3f49155254202e471385f72a9225ac30994b30cee1f2c2d345f7a5422becaa4896b0c2652cc33b919a832f17dc0cb84010cde1ca43e58b31167e2b045478a7314aa1cc61ee82c703fe20c2394cb2f168a2a344bf8a53107231dc44c46b387ba280a337c0b9032e17dc3f486b30cdd1c1e56e89d705f201c2359c049073a41b422080790ced17de05c8197085610b493886350bee4a82335cebb0e761f2c15f45f78f52316215fcb25167a2afc538904314a5065e0cb8e27057e169a2a1c5c327450afe0cb87cb057d065e2fb807500f2150c0cb83ab0fd202e433586778dae01248b6839d21c619dc87946718aea13148df88b28bef17dc337c2bf0f961a8a2fbc543032e0eac3f485f70cd74eb49f645f781721b5c024916d073a39dc9018fcf28d608622a1c0b90fd2150c95082f30f5209ac76683cd027a2b0c0384543a2aa0bcc3d485430e5249c431a90d51e8d150e8aa82f30f520e241a183450e52084c73280df130206fc09a896f0a864a8211ec9350e0e24da0cbc0b90fd21b2c337823d00964cec0cb807900ea44dc87186710cd62f646d988bc832f08f433780b90fd21b2c2fb86b3042e065c6f1863521aa1cc2359c7290d66435431a800e8d671ea461f45f78cde02e43428fcb0bed08f605c87e90d6608f49504e098d0e1a24038423d84d6382411e8cc700e108f634285150942539c94c823c9c130be48a58ed48d671fa405c91550cde1b2c2fb81971bc618d486a913120b638240f093f121021acc73284ab287a0192898c6870d1201ca704ce0920b542069f8896ea0b72dec2508072832f1b2c31c813b21aa03cc0c3819720b61efc33a95368bef25ac6f186350bed25ae31c89e88cdf02e43f486cb00fa19bc898896b00f244dc45e801705f604f456e9055079a0ffc03093290a32420245ed02d23320be413383c5079a22f409a896f0d6144de03c868504d644dc15b91932332331e17d8cc6a327464c72a51999ea61284038513784d61a146e782fb226d464e17c88bd247d44de13586851daa1c0c7a9848300e125ae03e82170d9644c4938863521aa1cc42fbc5130bee185467593288e6340b489b896b2226128425586ad0e6201ca889c6b31ea6269c889496b8d5e1ac425089a712d60f1289bd1370d661abc9f884b8a26f1284255896b00e622f43588731a87a1cc245ec9a7117a12e2898c639027627a486a8ae5205a4ca49998b988cdf01f436580b9009245b41ce913100ea43cc33790d501ee4b6a898d20304320784732897104ad42061dc85f895e32bc45658b1d15064204525511385f20f12886c2ed1ade0f1409a813d0e364fca7dfc79f0f3a09ac6e74fbb869601b41e64f85852636ba7b3c1770d01016e8b8861500b53d1e7e580f1069606fc1094ab5955a2adc5578aab1d6a2ad27a2cafb15d22cbc5928eb515a93cfe3e580309e274ca4a1f4ed7a13217d2760c07500f20acc4ba83cd078a094409a84b89d7f))) (q (q (ReplayFast.packedGroup 6 0x860108a68867753d495c84a306761c243c683d51d7a1a7a3c6cab715664fbc55744a389462caa34fc33b0e121a7c5168a4d16222adc16381931b611a7e19d8cb70d3e244c70f92d915551b9e64f856d1ff5027e40787a5013e192c83888651001027e04f878d101e1e940078427141a46f4287ccc725b9027e3c6880f0f4a027c325907112c1027e287809f117a1fa43c689e1101e1e9450186e7084e262c40288030096191c39b82ad21da238c038868911660cf489e8a2291671b7445948e3813e203c3d289e10f1a1fa42878a030dce109c402864721da200c39b88bd13161a1c471891b116731844a246e78022203c3d280130d1e39b4459450f813e203c3d2868d0d1624fc46f850f1006107c93c450f8fd23abc345868d0d0a2374407893f0e1a01cc3d28a0d117a1cdc373850e917b184431b90b721b23032287c78d007e41f490480390fd2560c6738909067a00744f088bc813f1e3440787a50f46027c00a82f90a1e00443258961900215746dd450f8f4a203c3c6809f0a1e1e8c17780150fd227842138803055a2ad44b080c68a1f2834008864b1421027e3d2880f0f1a143c3d1809f132e02643f48ab58f7e288e2cf83a50e5a00724cbca0d001e26063258c6c8a1f1e343d289810c9601cc28790711b7526063d287a30fd21e344f0880f140626045068013011627dc5118997119d288e83089e1202a004c151899d01aa0d740ff832f112a327c5118ab50f2e4b5a55ac6cb19123fa46a18d571f4d288e4078d6694071e3440787a5236610941c1864710063b2ca5849819302265e1cc8dc293170e6440787a5084e35fc169880508ee056c78749818f4a1fa43c689e1101e22cc2138071216e201440186470e6e238c268891b18c225142538f52928b4ae4a74933d1d7625145248a4d12d7293c5208d3d148925164a2802112d6355c8209294928b2514566496b9a92008447c8c9f1aad25165948b1114d215b468e90410ed1246e36e86ef074a17a42cc48e393c2127c45ecd43245922ce7d68013202a022c3ae90610036245c997880303fe0d746c447e98f1a278440787a5295e47549728cab00223eb46b08013001e4b5c80a803f20fa267404587990f2e251a3ccc7a5084a0e0c7984797897a33f40ff90de8f1b203c326842907f912c66028f5303e2018c25847818a2a36ea398c5fb0be2055c6ef46c3a75206aa359c5330b0d1a8e03a806f05f619aa33bcabf081e2a32336ca7119f22afa335cbd50799189e57e8a73151e39cc51b46219e022c922fbc1170095169e13287230df9150e09e854317b115e60308e868a873b4c67b453d95ba42ca086c07900ee46fc2f840b997b217c49c4803f0072342c27b409b9bd23eb2028c10d017218dc04d90b708661e94406880118021cdc83880510f7e1f0c36586d70da2016c2ba87550cf21a043968615003a069c08b84f480b710cc2189307273e35dc0098c89001e022c4fb8fad00361c3463240518172043431b809b0f4a20344008737216e10cc218902f0a7a016c02894af19a2388c96b930700263224007808b13ee41e448b405b8172043431b809b0a7a1e9440688010e6e42dc219842f20e240bc65c805b0a861d542ae85571d7645c455a8f450c26185499488e318ba36bc0e381e90af237246a2869715e115e64898d1b0f9a293a2a1c43308624b5c983938500263224007808b13ee482400d870d1d69016e31b88010866150c2ae855700b514f60868579256214f22bcc10d017218dc04d90b7086610c43d2880d100240bc2b98df90aba15ba2b9c395181914f605c810d0c6e14f404d456f8bf604f41de91310f45150e219843108023e9c9c2939f1aee27dc90486b3202914f631b90b70f4a41c440688010f7e1b341d28459053315745c885fb027a44c414c4459886610c42008fa7260e4e7c6bb8013001e022c4fb8fad0e62006a122c8170da645b211dc55909e507f6031861323c1043605c81970f4e18cc04d810d103635d480285bd0c4e1d12086c0b9032e18cc04d87a723ba04340fe82ed0f46122495082ed0f463b643bc917c821b1e9c31985b523ba205c8c887bf0f8634247d786c50da64ca42fd8459047616f408686810af21e043c690fd28f21e8a11dc63323ba46447d785fb102e37142b790fd2a8e15e434041fd8172065c319809b0f4e16d48ee81fd1c4e3c3411d84c9098e0914310957b007e0be43d181c3037e49a46b084cf085603bc875866b0f2d133e17c8d35078a0f341468572848b03445618c5922fa522c7fb929105f604f407090b3143e100456e832d079e2254651898b27464bf211dd2a10172065c319809b23ba3ebc2fd813d0f4e3424994845903fa389c25d8ac322fa2b645c987030e0a1cdc11d87cb16622b5c6648b2684772b545978cc9164907f631991dd0f4e2e440fe8957098e40dc3a28a23007d07f63d3863323ba34247d7861519e64ca20cbc0b921ce02e43f4819703fa431497386d10b020e3c98786351db6116c12241fd8172065c40d87e9189607f41768e9307d20e3c92091fb26d211e418e871b034a03241e541fd8172065c40d87e9200a312c1d5823b083a106c0fe92710c6a15d433c868108b64ca40d287c30f3a133c38294271d7507f620d841d10364da40fe863524e107f620d841d08b643642ba8c5f002600440fe423b8172) (ReplayFast.packedGroup 6 0x2a3420186e0877b34046bc43339d76276c59740c794622a2458a8aa31256324c6bc40998f4a031c19983bd01321e241c387c1001210e63258588877b1e941998c151776031c316859b077a42dc26d9583202a177c96b43bd8f4a031c561859b0c5a0ccc60a8bbb08020ef440083e70e6e1d544848d770116003c80a92d7002624e47d38e0713390ef6323864b0c6e405490485c92b0502663d280990f0d08de9e894810e1a15ba04cc2370f4a0ccc60a8bbb018e027c325864d0c6e026440187370eae45ac4fb9061010e022c80a920925ae560c6bc8857115d026631b809f0f4a0ccc60a864d035a11641fb8bbb008e031c3ff8439077a0ac415586850f46273c37e87030d3e226c2f7809902c90ef63d2833317760ef2370caa7157e2c645468a3514e21b8457d43bd818e1ffc04f864d087208dc3d282b108b218dc3e189c7069a1bfc38283bd0b32167c2fe80a3116a4afa471c5c515f522d66cd856f0e8724d449d888b107a35043a14459a2a20cce06387a508b20c943c483330c5a10bc26d8d7686671e9406384590f120ccc40284db0b1319349cd43338f4a1e2421b8589100200243aa87c1001e0ccc6778dba8b1310dc9e744598b12031c04f87a511c60eac316859b1586246c22c90b7100a200c26d8c091c8a191c39b8d7713ee003cac18fad00263e9c803802f116a006c163860115de3dec96b890f897a15b448744599236031c47187a50b12027c49188010eaa1162491c64b08b1246e3d280c711c62b0c2cd862d0b12027c1768ecd19ae30bc48d880309b6302472287371aee27dc0078fad1fd2319400d491b8b3618b449188010c6e246a491c7370eaa016a48dc4010c8e192c9cf8d77202a4824045800f2b063eb475e819301aa006c16381ff27721142471c7a511c618dc3c348e38b12031c04f87a50f7e002432688e30c96200ca2c891a91c71e9404f88e30f7e00242c48dc112a6031c3ff89231ef64faa491c7bf0dba0e94665859891c7027c2c48237018e1e9476c891b11c6425c3e142378c8e08dc6ca491b900a200c26d864d0eae27dc043808b001e3eb4009916b20c2413400d48e3818e1e9476c8589013e394c47187bf001219343ff84390562246c2cc859d11fa4d0a48dd1ad0c2e17a44e785870dfe1e8487684f5000e0a4c66748e3813e394c06387a51db2134447186851372367ca05940091c716243d28cac90d33f9c1de86fe8b1316243698e208b131e94063874b10061004668864d10d24754a57809f009a162483983b71c4638bc6bb92d701163eb425e81ff0b2a3e9c8098c7d113116567d682ed19ae429c3cb90148b131e94063874b1006100466886370c9a4754a5786e3013e3a3c2c4843522463cdc9a292d313ee021cac18fad191244241b28fa903aa248c4574589818e334431b864d23aa3a3c3d2874b100652bc04f858905620aac7d58723235a0ef42cc456f8fa2074c52c43bd9fce165438140c7813e1e94063807700f2192ca5783fd1002300439b85570aba41f42f885fb235a184496e842f0ade0ef41d983bf0f46238c4848c151f662ad2484c3930c61238e39682e7052e06e40fa868f185e012c76290a11d761e344ed88bd917a3c623c6cabb0f1a2ae245ec8e31ec6339c51888bd1665238e5688a7918ca290245ecd3d15121c763cb8a50855b35c485240c7813e1e9406382ad0eba200440188a30c9a004c00780112412245c9cd871d182a30bc22c471d8f4a022c009800f0022006c39c809f202a17344848f7b0f7e1b5c02d42ad818e027c3d2876310d20ab460a8c2f1c421f0c362834d25ba18b4717871d2af6004c00889f71f5a32241ee89170e1637a2434c8691c1d0ab606387a5055a0c9496e862d1aed0ab606387a51f3a0ab2459c00f10cb00449ab4315865a324c90f42ad818e0ab404f87a50b12219470686d30f820d3418a88050c9a021c80a958313ee4824830916b08063b3a18ac4390ffe05f42fd83151d55219604f91d51e060c3a3f4c7971f5916263d28bff1006193421c40c7855a1e940638e0525b90c3e63d8b2e85fb165400e42ad8c224bb431b9340818f1e94063880308624b72063c09f0f4a1cdc15c82b3100a191c0638ab5016e1f0c08a80a3069a3cdc61787bf182a0ab43d1830f1ef63aec39682bf003a16642fe86170bd6161c27a84bb1dee006417e83c9079e1f9449a888b1a8a0c1c6b6430f89a21b741d285990bd21bbc03882f925b90ab68768e090e5a1fa436e40c785660ae43d2850f0b121e8c0638f7b0f7e1f0c396801d245a0c3c2cf40c78f4a16243d180750e6e0ae44ba82ad0566143c402864709a2031c17992dc8677129c91640c78f4a1e8c4028647013e4ae419d886505da0be4010807111661cb499e80c7003a48b2063cebb008e1f04128834d038e07dc8d2805f0792031c2f585a1091e1a6c47688f5182222446c7936091671b342538b991cb11a7e3668f7523da0bf219dc33b05da0be44a280710dde129c2f785e90b423ff41e4458980ea0ae44ba82b30a1e1e944028647013e1e847cb869f177601d415c89750566143c704872d013e1e9440286470f423e5c34f80470b1221944c383c5079a17bc4598d152ada430a459c2ad05723b047fe801d0b41219632393108d3f43b4025902d0e5a1a7c19e87e9803a13d435985988d3f4ae4251c7cd16e5)) (q (ReplayFast.packedGroup 6 0x164c9ce88e11ac23aeca3295270862099c17c818d078a1cdc1e785790a3217c42fe823d0fc900be016802b0c8e326c04c880b0eb6128c8ee84bb013e1e942de8d091f5e164c47085fd005e2e4449882331c2a129c1d7859f031a028c0848737283a50ec11c8b29150a29a4384809a84733ac41ee8dcd176e0c1a017d1dd005e167c051823889471e942cd8ac312c2358211ccebb283a4fd4758822987ba074c1a78cba805f1204a24402b805a0264405880d005600bc063c6cb095a456c2b7864b226204f42fd8d0b047500be3d2802d00562e4404c880d005e166c66f88eb12c2560c2e292d6805f35ec04c880d00561e940178931094500be04c880b101a00ac01780210452027c2c4834f07ba0134a1d8239018e1c2457a8acf149e12f40ff8cfd11f22404651889d107a0c1c1978eb901464222063c0c7058e1f345898af5159e341425e91cf1225031e4b58a4881370d3c1ee87c5074a1fa2017c7a5005a2e4404c880b013e0bb42c987a3008e1a1c7ba9059205a03d4669402b805a027c3d2802b283a2b0c6048961273d00ae015802d0132202c406809f0f4a16542cd8ac311d600bc42b83dd12c22bbc6bb800f1fd2004c4a2803f067a1b5c56f809a805f026401687a5013e2034405802b0b2a2b0c475859b05da164c64587a31d9a3af438e8aef1aee022c0078fe92b06482480a8fad1d5e00bc45480d503fe031a2cac3ab1d7616542c9939d2a4e35ec3bc89630f9a27245038a4f0c0229aa4b1cadf164229b49898a508ef32a2454189f30e722a1a2cacbfb0f9a28bc2e48af4818f0cbc44a8897193e47942fe900e805700b404c880b101a027c3d2802b0b122b0c60487f70fea1de49cf402b805a0264405880d013e1e9406385950b362b0c475890900560e74879894512c3192c3aa87798a262d3c2fd868b245100ae04c802d0f4a031c2c9809f101a202c2ca8ac310ae0f744b086dd0f8a1de41a68963163a3914526870d080200aa4b1c3dd0f4a202c406809f13ba258c38689811bd229024c0c4bd117a1714524496395de2be452584db03fe1004418485791d6166c42b8fa70d16192c3aa8b4e92c3027c04c880d005a1e9456188eb1212166c2c9880b16562a2457b92b7164229b41a788bd14a20e7487989450c961d542898b4f0bf604f47574945801e004c01c4909835605648d348eb80ee4e8245eccfd03aa45ea2cacd7b0b260084a1d8229069e2fec1ee872d1d7616541ce87c5003a1fa62cc859f0bfa028c34fccbb03a5165675d89dd2a4e37a45208d3d149d031e01680991016203404f87a5008e031c2ca859b1586086434f8ba10b361fa488788bd14422b1452e819301aa0c5420084db18724b5a45ec5df0b8a289242bc59b20b223ac7d3813d13011fa650d85df14f11d0e9d08d768d3f0bb448483930f4646b490182fd0b31165604c880d094508a65408a7910ae29f2063c02d0132202c40687a51d7a031c2ca869f0ef208a45168b1115e629a4722819301aa100418a422981320eac40687a5045227044fe8b0f14ca180452442298e8608a450b8a451496290451c819301aa1c3418a8ce708022fba114c3ab058e1fa411489b313de29743008aca8fd327644d08a190c0228aa114c1ff008608a443b8b870656172420090068ef32a0453c8a57150628ec2b6870d208a34c23a1c59b0c9619346bb9209202a1fa496b469f9af608e63e682388b2b011c01687a505da1e8c34f859b15863b3482c871d0b2a022a38ec64b0ef201ca2cac7a51aee48242ca92d68d3f0264405880d0d3e28b457985cd15991a7e75d80c704721ce445e4239945e2a1c57a8acf0f2e293a063cb2b14622a2457b871d15a100b604c880b013e1e9411c8009018e164c3e2839d1b82254c0168c9b230e04242cf84ad1b9500b6063823900121e943e2839d0132203404f880b0b2637044a98dcb128a00b455994f3155d00b6063823900121e943e2839d0132202c04f8593101a37044a98dcb128a40d41ee869f152e2a7c5518a75152628f425e82c703fe20c420088090e6e00b234fc0c7047200243d287c5073a026404f880b0b2637043e88952818f08e400480991016203404f87a50d3e326c8c387c501a208743ed8745069a17d42fe8237018e2a9c59e8abf16322a3451a840303260cb444b88af23a632f45298c4714e108de342915a818f366c81a87a50f8a0d3464d80d1018e322c11b89350e863724051859f091e4ba2063c7a50f8a0d341cf93490f461bcc4048401018e1f444b189ad153e29d454e8a3d065a225c8f2469f81322034a7f8099101a1a7a4a2c23900120264405880d013e1e947c784ad0ade456c30b859f00ee394c342913125de2ecc404492b9246018c9258c5d1b7651bc9164923a52646b498e478da03e25d44db42398132202c406809f0f4a191c325864d0fee1fcc3c689230b2629c45978b3d16322bec4fb8953073a24c49ce87c5164a2b542b684bd19ca2cdc4e38b6f0c3246b446d82cd047243ca166c25f059a0aea491c593206a248c9ce8dcb0d9615ba491c7d12791246e05b859e8b27439406183950b260e545af801d0f89215e544941f1a7a2a1a3c6c099101a191c3c647c1a41e2a423c6c69f29fd1e1e2e48afa8d3f40d43e88a970b9228722c4cabb15721c243c6456f9f1e12b48ad861721da161c2794459954e) (ReplayFast.packedGroup 6 0x11ac2ca874b134218648d688f71ee23544235874b0b2a0b34404879d28fd2686888944907590b3691a82ab2892353430c861711ee0b324cbd2f30d61262e010812b08d616543a583e712c2018c39185a70b061e543ce82db203220224abc1ef1ed50b2e2ca82cb12ad26060c68d9512d710a44134963827217ea251c68517310b2e16584a30b2a11ac1f382ed00c60fbc929843312c21c2c3d5893892c31d542898c0312c10b2e2ca82cb12af1c2c3d590aa8597128c2ca846b07ce0b2c20f83eb13d239544b095830bba4b5a165c46b0946008416587551bfa358400994ac914724945f28cd924110b2e010846b0b2a0f9c413805f1b520b2c403879d12de226c147829308662d3c37686d9128a015c128901889470084569846b0eae008445184a3031924ce48f8c9f12571a549c749239aee1eb483048578dfe0a0c3ca46df86f60d12235c59510ae18442f88faf0dbe1eac23546df80421b7c94248eb879e1bb2470cafb1167173c51a46dfa40e1b7c57a48578042215c94248a98042402c3cf881319f6107c40387512911215e65f87cd28b51d6e217875a8fd30b6c0f482568ef304f42a18bb30bf615443ca8283051a275a3adc3250f5a0bcc02e90550ea61d4409d8d768e871a240f286b08e3b0bcc22b87128e17008456941098f5a0422384c05911651bb617c801104ce4c1c1e2469f8722411a2cac02128a9162648e8739170515be5928a71125e294a2b6c1391d55134640084a3884e209a245c5dd15a9122640192d5104d116605e802e86670ccc75843c1886238cc03843af94ca29b46828a5c867746b430b85eb04ba38b441343338f9a343a166c5830f290a7659a8b230e162d0211ecb25262a299a119c3dd09bd03fe7008a74813f116455f409b8fb6146475580611b1502660168a64805f0bb47bc83ef050a0f2a016c3dd0d3d00ae48490f28043027c3d28099101600ac01086471eaa326c07580ed005a252481b915525ee48146b081091f7a06346cb82b31d761cdc4958fc9245a1c4c15f85fd091e0f3ca9387e5126a3724775402d8042191c8ee802b230e10bc7e584892809008601580991016203404f87a50042455407f802d005e448c04d834d07121ef48ef823304722e0426d85fd08024c6c11e824b957e294c5928aa7178229c211ecda71b360f746d2893b107a1f442278a9b0326287211cc547067908ce015809b23be02643de83890f4a2034405802101fe455401691231f7a07d4916823909f2005c77b409b81321e94406880b0056008407f9155005a448c7de802f013e1f1404d864b0c9a1fdc3f9890929a608f4125849f003a01c43828fc10dda2dbc2fe931b0466369c6cd801d0e0a0f740e989351276372441e8903161e2be451589ab1495092e2cf922d05ee02541a2423d8386127c2788071016e048a0e1c5990b3e185c4e780b70d160c4207fc9b10d9612b48ef808d0add00b6015802101fe0e24016849f03864b72119cabf14a62c94553897b14e1070e3d2842f1f960bcc34781c3037e3eea036c06d069503fe04c880b0e5a00ac01091550f4a1f1400e859901361fdc07892dc805b1e940159373005a48b2078c2f3130d026e004805d1f9634bc0df80fe8043026440692bf00560c9404c880d0f4a00847de809b1b8e1a1407887a31f820cec4dd94f11265026e3d2802b00423ef404c802f101a027c119809b070e0df40fa83f7047a192c32687f3138e2dbc2fe91ad0c2e273c3d0868b220649e42cf800f012a092c3828d9b053a299450c85df14b90a763e881d3153a0a7451e423d813200ac1be87a51f7a0e1c0fa880b069a08cc017809f0472512488885fd1b4e366c1ee8da5126a222c18287d11cf908e6491809f0f4a0264015802f07ee202c2cf922d1f663f042fd86f30dda1be44048297086a0b9a04dc02104661e940158099005e202c3e286dd01360022119c7a5013200ac017880b07121f1436e80090c9619343fb87f3138e534c5b7820f059a46b2017c325085e166c56184db0e850086010802f25b9042617a8bec805f00ac04f842f05e600bc09e90d51966192c4c383c124aa54f2078c02b01321e941c487c5074a16642cf80b7005e0024325864d0fee17a426894d30dde3ed4038402f8f4a10bc61f4021813e0264406880b0b1200ac3d28ebb0e5a00bc2c983890f8a008436e801d0b32167c2fe80b703a624d449b8d451b4603c4004805d1a5e1cdc0fc86bb2a7103c6325864d0fee17a426894d31a4a083c0388343018f1e84246402f813e0264406880b0b1200ac3d2802d004200bc1c3809b25ba017421782f32af6492c07883448137192c32687f729a6083c1a0834305ee3b2a017c3dd1d76549c3e68a2f149e0d946f4402d80561e94175837d0f4634dc01681bf007a122c017820f090a27ac02c89cd251217c202cc64b0c9a004a017c213056e01640068ecb101100b61be82eb0f4a3074818834280570264405880d013e1e94016802b157e2c6404d802f0c8e477425d80c70e8a4e744ab8332818f2cf45978b370e722b542de856d1ac635144898769214a3aec4988a52805f0264016802b0136202c406809f0f4a00bc0638afb16320ccc9ce8e9e81371e942cd8ac311d625844fb402f8132203495f802b805a0264405809f0f4a00ac3238c9b23ba1d6c25d84a3005e1d144a48957098e)))) (q (q (q (ReplayFast.packedGroup 6 0xf14376825d0e63004c18846ef8162150c19d82cb095a166401081090c2e46b45c88da906221cdc3ae8a050d0e09744028b99104e1b3c7168f2b0bda24943778be509761f3435c8b288e1301e416584ad22622dec5cc81e504c20be436792e0821346b416584ad166e2cf459787390e12294c8638a8d0f5a0bcc21781090f464354343893e8e1307ac3678b990d6e1a2434380070512275c49f433b80420cec942468f886604ec82a433b86763aec3968617235a18642fe80b105960084384848f093e1a3c39888eb0ff227644edc9491d392766010875d1d5636a44dcc13b0f564ef2347c7ad05e610bc3d188050d1e06fc41382610e3923ae058833b0e121cb400e85970596127c2478ebb0c2e18642fe87310ff223ac03b89491372012487a9265231617ea4dcd42d1e5523ae058854313b11fe603c80750ff2150c49a807111d61f92398cb37167a2c94538905315191c260108709016248b400a801721aa55ec7e287f1286a3a72384c0b1059600842cf80b713721c243ba87310eb91c2601082cb01620cec3848ebb235a17f44ec89490e6236a43ce8b7b1d3609844ed841f16a21ed448f8c672515276e6d4879f100e0f141f588268e6315842ab873093b3008419d861701621d746d487ab004e17ec76b8eab086646fa013c5ed0276009ca3447099d7615bc02487090eea1d742b092108e132cf45978b370e7229c475d8709151a159c1aa904a937302c405b8021086226e43d6877505e60adca6a49b985960cec2fe86190c2e01e42c391ad04ba10c403a8ebb0e5a1c243fc89350fca0f3c5d087cd0dda0f141e485c7122e17b457a84c7018d1fe66e489210f6a4e645a887f90d2d1c265388a8d0e120d5486447f9838e4142384cebb0ade2cbc5b694308d3729c44ac8a8c867702c42f88d0b059600842cc848f27123d846f2946f04c201e44a4855900ba36a4396879d003a0cec73c8e9c86773aec17c8f2b25c2247c0e38c9f0d36549a058c0210e122cd405880210c8e0b2c19d84ad284a00843848ded08620b2c19d84ad137246b430b85eb1382261c12e82fb1c5a1fe491649b985963e3c19d470985960cec256870913724b742f58617235a0b2c176845907de2b744e649b993724b724e6c64d0c960164008831093731c242f58617235a0b2c19d84ad1372107c7168987050a0a243d086b493731c248d682cb067612b4326864b13723b74218825d198e48b24dcc7091372270621780f093731c2419d864d0c963b743fcc2cb095a167c05b85e90c9a191c01084311c1226b48ad86ef0d9e13ac6ad802a8e130cec3238b568a1f2cf453683d715450cee010833b166a0084941433b8c9a192c38482cb06761ffc3fc864d0c96143c4dc849f09523d744e689c10bf127366ac807105de1e8c0dc896d1393430c37649c1a5ba26ee17689869373143c4d9c647134300849bd450f86760acc16587ff0e6e143c4d0849f25ba26b62f591ad28ee0f024d0cebb25ba17a42f58617235a17f4663898701e238b4a3b83c90f422d4403883cf0f6a123448f89250976319c5f287e5132f1ae4597450f86760acc3ff850f06760b2c3ff864d0c96191c2cc848f093e12a492a807125ba0be437691c3132e247c3da8f591e3a2d424cbcebb193e1a544f68cf08b071eb421a91ff10064d2c413433b8b06192c326833b002a262e00b800f07824b7219dc64d0c960cec49cc05910c90cee2c192dd0bd6185c01084310676426440148a397a61ed2398c4f309ea012436d45838b064b7227bc6db009613da2c1c64d0c96191c2c180592775160e2c186ad8042191ca2f45838862160c45187ef0d5a470c398813d178d228e2c186ad2af61cc6165864b0c9a470c376914700e11ab623582ca8b2b118c23490f28b07008475d84310c8e209c40187ad16a21ed448f8c9f0b32123c34a8b4c88d7018c94642cb80420b2c9bf82cb08d600842cd8961059b37f49c142cb8b2a11ac01082cb0c2231445c091110be21434166874b102204ac4db88010f3a0eb44d0871f13be265a1d6c5a707cd0b362358595059618448888c51059a160c398800911461844398846b0b2a17c42869111170231441d689390eae1ab249cc46b0c222e042ca9111001e0044a7246ad8d0a277c44d86ad02664d4c4b6473188d616542f8850d07ce552439392748b070b342358595059618448888c510b06002439888a39c2604e4393874300dd1cc62ca85831cea0b2a2c1c595059611ac16686850c222e0462883e70b3604ec49182650e4e358404592d71f4e0d5437e8c6b0f6a1cdc45142cd88d60b2c3088b810b2a17c4286858518a241242ca82cb0c220b344d0846a859b0b2cab9846b0c222e042cd92f885971654235802105961d2c095898b059a160c39886850e3e3a947e393c7199a1ac437e93db2526277c112458380ee26dc30c91ad0c2e23dc7b885830f2a0a0c146828b172635740374731859a0b2c4c5846b0e9616544d08619235a23dc4d6870b9ee201e4289873100e61bfc78280bd044a51b2166c2cb13160084095846b0e9616544d9870b031a48d449c84cd059a060461949398e962e042898619235a462447b855310ad0b3623585950e9606343d582cd127126de88885f10bea143409788f728c126ce342871f1d4a3d4435886fd0f2a089416a89a6935b0b2c4c580210256) (ReplayFast.packedGroup 6 0x3fc3d589490b6a03a4398800e81ff091c0de808d004203fc23087750eba1d543798963001d118601081c3048e123c16584ad011a06f4282937f001211843aa8239116a012474e446181fe00840e18247037a3a740468505059612a40108fd7212202dc03288cb0f3a2024400882708521174230800f023a144c3ed48cb859612a4256808d004228cc733800f0bda0374035879f101225ac40040ff804203fc74e4259a4c251fc94940ff8596070c256808d0eae12a4010824709a21e74733879f0eea01e42c381bd0a0a4dfc00480151fae424405b90e300ca17b4024825f28fe028410a8f2b051e034415d891d01fe109c5c38259153914162cd86e081ff123c9bf8e9b0a0a438c02480ff1e563ee448f85c7193e2bdc6c98afa8a0b240c5e889250f6a0d544e940ffa6fe3ca43da891f123a328c5c3832f01fe2a32123c64700423a7401082cb038612b4046864b037a193400787570b36191c254848f1fae424403285eb0bd2273c12f94910f3a1e843828007051e0a4c035937f01a2037c1238427057607e428288cb1d361f44a9548cb8f6a247c48e8c9f170e1a541978a828a0b38a454d4247904e2d4c40187b50802247c48e8c9f170e1a541968a82837b023412381bd09e3258437741bd80420b2c0e182470952127c04684f11bfa01bc004868d09ee237c9bf88cb1d3a36844c091170976139439b81bd11d6141479548cb811a0b2c0e1849f09e201bc27b8dfd048e008438488ca91d70774128825305b20e8a46fd4972525232e00484ad091e08e4024937f116b3cac48f8c9f271e1a6473e87d126611fe67b88705125513c612382cb0386127c04684f10ff21eaca3285b509ee03ba3fcc4f100423a72278c2470596070c24f808d004213c43d5946500221cc63ab84d089e30b2c0e184a91fae019401084ad048e127c247808d09e2002439844f18b36501c7794247848e13c23c0c64d0c961a340088757139d13c601086471d39091e010808d0386123c16584ad093e091c326864b0c8e12a47eb806509e21cc611c803900921a3400884f726fe51fc7958705126513c616581c309523f5c0328021011a123c256849f048e19343258647003a13c436d870505260a3c9bf8b4d1d4200441058695049a2f441a688ca848f192c323859b280e3a846f641c3848e2d8c0e14311800e46820e1c2470386023416583110f56053476c946486232684123c1c30b32091c16583110e621eac4a48d4f0b691d763d68fc08e630084188891b1d391b864b08dfd001d0c46188922c89ef1eb47de431183861664123808d0c2e46b416580210b3e13dc37785870dc20c44384c7ab19a91bbe03b85131b751b86004858721c613cc0838049022a12ec26990ed0032145491a8213135e0d0439b937f1e5624946468d028a0b24945f286b916a913de04682cb12c2501c6fe8730848f023430b82cb004201e42cd87570b0e002427b801709a21eac12344d189a2202227bc08d00f201d42cd8311245912261d1824e86230024165859f09e613f405b81070f023554269429996aa475c63c413f80ea166c09f424789a613ca0e1c08d0c9619341238599235a185c2f485870532070c5af848900b20044007803f062112265af808d0bd20a648d6864b0c8e1d5ca4889cf000e0a4c34590ed1aba0c4214cd1ad0c321a14665889b1ed61d5c86841c38b32070c010864b0b32185c2c385e90bd646b42fe82470c9a191c04682cb12ba10e43ab825f2922273c38280070f3a1e84345868d21da01c427b82991df6028405184f30912100421386e1116a11665458b5114dd070e30b808d0596167c05b89cd0eae273c34681c286231934325808d0596008427b939b05cf01c412f868d05de529214cc20f0f12259c413426180c2017c73387350a2a521a123c64d0c96191c04680210b36501c6f68059272d0236165808d0c2218dc6288fef0be21cb41238de5003a01dc2ba85590cf219ec27d881502a2069c088885e848f4bb4046c08d25b904262ac84871d5502e6925817d101102c61cb8e50811b02c40108109011a4a1c12380b92509091e16584ad05da46b430b83ef0d1e0cec38486ed0e6102e6058808d02120b2c2568299250e0bb42f885f50b4204ec05c806307de0cec3848b9c817304ec3ac85050a5e02e40f39094817350fc6ce894700e2237c00d80b90e721b3c8638fac811b008404692848463276c6f2408d821202c4165808d093e12a43968231235a165c0178f79027a078ca328ea084630b2c25490c3093e0bb401085f127123d8418885190aba09840f18da9078a0a5c865879d083e08c4173408d82120bb41658b5f0e5a16648d686170d1e0234377813d08b1023617683ef067609840f18011078a0a5c865841f05ce4094123808c8ddf04241768599235a0fbc19d868f004202c416593591292509219dc4312abd08c611893e08623386483441098162008419d829902124a1214cc2cb095a00843d6877505e610bc3d182990eba4354704410981620cec16584ad0b3246b42cf81090e1204f405b85fb1a16156427984f50d9e012a084c2cb067612b42cf80a30162166408486170a861bbc382941f226a0d543fc86890d0e0c423fcc6b5038e313a377c0b10a860cec16584ad0b3200840848617235a17f4377879f232e1a3c3678f2b2032247c63387e5079e)) (q (ReplayFast.packedGroup 6 0x1eb430b861900120b2c70b8809086e2efc9b981a91b7504fe010802716be044c09f41e5804e2d7c08491ad02260084004875b027d042601080270596439408985f104621662013c113004e04240de92dc8387204ca378de50aee23cc3c882dd0e6506f6004881319f622a420f8807293220143a889b90bf504ce024811a82134b741658027093e044c004810928de1d4c3a885fb0a8604ec43241098596009c25480210012044c095805d021218648d68597038606f4099813f827e3a720dec05d00120b2c0de84311ac2252493280f705f63afc3bc41bd80ba43540c680f68213044c02e83ab0596009c256848f0042002409585f10bea37942ac813b026a15dc4a492651d3a04cc27d80a3009209e49428b510f6a247c64f8ca31dd608f207fc56d177d00b608485fa804f4b7407f811300420b2c004812b037a009c409841f005a201c40287510f3e16648d683eb0d1e1bb40098945007e13e20dec02100120b2c0958f9f0b321adc7f691ad0c2e0a140f5829103ca1e84343875b0ef20f14200940e804f0084004812b022600b4013922c805b002401682ca804f03fc08980210596002409581bd0c2e00b4013813b0866070c2fd9099100a04243bd84f2805b150c09e81a90bf5009e08980090596008409580ff037a46b43ad86190bfa009c2bb894909fa03dc0248133014600b41998d46804f004c9c180111d56519401341c3827610cc84c8808837b17c42fa8bd9027646fc0d480110a3200fc4a2857d1d8d06a62bb823a81ff03fc96e413f85961eac3a24133835604fa07fc0090b3246b416885fd022633ec3a98021059604ac218805d04ba20240c682bb0f3a1e7c0fc8b9906760f3c74e859f014603fc016ca6f16820a7455e8a8b005903fe5a880ff009213e425d813282270084089864b0c9a003c0de8f5d035209640e18247259109668858b6e848f044c0d480bd05e2008400482cb037a12b4325864d001e1d4c09590e5235a0b4418887930fde34dc6cf41a98352044c00a864b0c9a262a11cc04904a106f60898009059606f4363823905e254f405e91ad0622082a0dec1130c8e08e4178953d017a2d7c2f580a1037a3bea11cc64b0c9a044c00781a9002a005c1e0802112364b220d4c64b0226193400781a925b906f63d693728353005c00482cb027a442c17d8431078e14642be852f285215e2089c64d0c96191c01093bf059606a4254849f022619343258647001200843a9807105de27246c282390c3246b416881e304b60c449b581bd003a1e5446d8ec309de046c96442398c96193416584a9093e01c44e4944e841707bc35b41c3886226ea0d4c9b302271934325864700424efc1658113093e01c40d491ad0bd64b742189476837b10d410882ba835300243a981131eba0b2c25484ad004206a440982d7084e04ac40187930f3e1ccc9c38b6e8353044c165849f00e24b7401080090ea60b2c256848f0c9a192c21886ed04ce0f3c267821104160eaca614139823a046c02483a082271934325893900121d4c01085990c3246b4168812b0272204c2138793000e11c423a8f0f0226167a09cc5990c32236c09c92dc827f43d41d0811c827300242cc91ad05a217a42f587530c8e0b2c0108431138209744c389ad1d860f2415d87a1091a001c0fc812b09761e54274922d02420d3494281339c3a428207fcf59123e328ca6e823d0f9a4cc434d408d85aa3bba004c0090c6e3144046809710bd023604680090c6e18442f8850d00420b2c7f78c5122222e04099851f25da167424780ff1bfa01bc0b98ed909ee19f43f6881528c21c149bf8933260903fe07f938325de552420f842f24f62fac8464133811a002431b8c5105963fbc3088b81222203fc0108139091e04cc03781730cf613bc0048637011a18445c08dfd059631440b9867d102a0fdc33d856700423fbc9bf817b1c2617c42ce84f701463ecc5a881210f6a0e8448f8925193e328c6d187f90e6e1ba4ab182bd0eda143ca4741339f4e3584644938313ee00446358fe90072267493d85cf17a224bc80a8925119e36040994139a5da0022099c0fd010d03fe03a8757027e01c43468260801302341658021038612b425480ff0266002417880bd0a0a06a40de82390272508c05080e91d3908e60078e850eaa1c2c8d641bd8596070c25684a901fe00240468133035200843ab82590f3a13420d4c2470e69002601082cb038604cc07f84a9093e023427881a900121cdc0de8dfd00de237c34682ef09ee098c0f181c525c207e46868d1f05324dfa0dec1c301fe04cc0d480210596023424f84f1037900260e180ff026606a404682cb093e12a42788021037a37f403788df1302002434682ef00be098c0f18bb5063607149708235047106f66b09383002200fc6198ea083530234165849f095213c425680750b361d5c038946305de1cd414a829312da0c842cb85f4826703fc16581c3095212b404680210c8e192c32681a9002a0bc405e800f0eae160c0de90911df602842f7813300ca3c9c123c295052635720ded1ad0bd20c4479341a98c9a192c32382cb0386127c01081a928d237b20d4c08d0596070c24f84a901fe193432584ad00421d5c03894630d1a3b6417784f70f021cd41478295052609843f787fd217e43941738321035211d46ad40ff848e06f404682cb0042) (ReplayFast.packedGroup 6 0x6343d6824701da3f92084c02d011204240048b590fa207920c6c7571c2d042601386370b360422044c02d0462274c013881504621f0400482311baa091c06882590fa200241188dd5048e034412c808906b61ed448e8b8706b603441968401031a1d5c8b580e5260109661ad8aa717121ed2123c7ab198508c6004859b280e37f496580131ac2003c01f8c330b8248220e1d0fb089a1d9448c402d805a4a120decd3f063d06ae488876e805b00b496e40b983d6301a016c02d004e06f41189435173d00be3d6842f100900b605c802f046206ac96e802710222ccc0048ae3005a1eac40a8637027a04ec7f281c3279a2a1c73f85610996132401f87b5031a2b3c48f891d0802327c5c385b5131e034458f8f91050e29aa11ec7ab004e18dc61090aa8387009c31b81c28477004c0078011122d08c6004931703571f3405cc0270c6e02e40f28b9f035650d20dec0270c6e10cc09d862d1dae184c2fa40b9805e009c31b8811102a07943d5802d017227dc96e80270c6e070c0de84bb279900be118802f1e0501ae5cf82b91b2900be118928f005e08c40138431173e01aa118d2dd005e009c2188b9f16820796004931e805f00bc942402d8f56009c31b802d0b6100be0138009005e07941189009288908c6013900900122ba42ed8a3483cb4b740178027102a10c40c68737279a12ec0f28a8715722ca40fac6b9186e46720f2c0271022205401793cd09761f340decb37151a2cbc55f8b3d0b124672035cf1900121704720402fa50a1b9400485c11c85009e0048051037a4dfc0de802f0f5601ac01381e5046207d416641e5837a00bc3d5806b001208c416687550a2631bc26d8b7f180604d409e83bf03ca24b2118c1bd166a06f49414225855a3522105c13b1d5507d63aa8ea51b51079647b8b9283871eac02e85610b6106f60e1802f184206f20e1c02700d600bc3d58fe500121c2496041bd801223ea0d5c18102fa00b461941a98a261e7451987030dde0054137413f9012269440241398e824882084c3250f5a10bc26d89e9124503fe04180f583660862074c3910635026e17580e30dbd01ae0048051004e01ac04d8deb01d2109c4048757250903a604d8b41004e01ac6f580e908624f4a074c80510121d4c413409b804e002404d87571c2e03d467d80e901fe174c540919d156503fe556919d14f503a600480e91e9a026c07a806b004e55e43e8891d170e1d5c0c684010f5633ec70b8a8d157e0d6c41f40f5804e026c3ab80e900d613443d595788137009c03c80e901ea1eac00488fb279a16d4263809a81eb03a40358dee81d301ac2cd843101d21d4c0c686e481d310c42cd806b00ea01e401386e50f56063440289750566209c38e8ba1004e10c4004806b0b3603a437287ab100a209c0c687370ba629ec23390c7148503a62cd90a081bb21bc0ec406b8b4a00ba02cc7ad147d009e0048051004d00be0048b46804f00249c04021879e4032004c2cb0012008431b88112105008600480270e96008409581090c3246b447b802f102603fa017c109235a0024013874b0c3223dc7b8956101ea0164165945100d600bc06e806f28c20bc405e80a1030220243ce83fb0dfa08946ae40dd805e0b2c00480270e9600840958109235a186447b81a901ea4e6a017c06b05960024013874b004204ac08491ad0c3223dc0d48f712ac203d402c94511bfa1b840178945007e165c27c406b821246b400480270e96186447b8f712ac203d402c8021059604aca28813f035601bca30806b0f5603a42da406b80d620240bb84371b7a3a7405b813880d71e7c74e80dd00d506ae013802105960024095805901ea042409f874b235a186447b81a91ee235420d4c5770a26215a09fd1ad00121d2c30c88f71ee200844b083ad1bfa09943ce87a100ae251437f88090bda40641e582db09720942084c0271702008407a805900121d2c4db93831d0a444400895831ac200fc6198c5481eb016401082cb001204ac01394510e9601d42cd8cfb1c2e04fc30c91ad11ee06ac0849561247a097c16895650f3a1e8434285ed0f2a01c44048401037a06a405e80a101ea2e3c8c79139069a4f4c3da891d170e3d6a0d4c3f7052e06a40fa41bd9b4216d4270947083533a7405b806b1cb603441a681a90f6a4dfa0d4c91d170e278a09fc0590bea009c2cd8075269d03fe16e879280b31934325864700424efc0138009027e1ab4013800901fe016409fd1ad022717a491e40ff81fe10e2084c8f727ad016600482cb00b2127c3268647004e008474e90911fae564403840ff8596016424f864b0c8e008400480270f72166ca0386e11d410166326864b0042002409580270e9601642cc8619235a1e0466585e911ee558491e86ff1bda015c4fb8945044a0a0c128852480b3192c32380210012009c3dc859b280e1b8402c8ea0804f002416580210256044c013810919f6204c09f84ad093e12a40de91e3038617c42fd8619235a0b7447980ff1c923ddc23a41098226009c0848619235a185c165813f093e165c96e802f8012008417690c30eb63de4017868f063a07a40f1813d03560e9c01c803b023504fe08491ad0c32009c0108009025604fc397820a827f079416580270212185c30c811300420024095813f0f5a50240d487530ea22efc21b88050ef613cc4b490ec8353))) (q (q (ReplayFast.packedGroup 6 0x22bc4458313060e4f0419fc3dd06732c6451a83338bbe2b52189cac114e635045a24311855e460a174c3d11ee632f2166d47500c90ace3d3901119350abe03b818318ae477204ac7a70b3e48b404a8017193653442db4273936a345cab042538e1e44aa116c5331f1d07de40c8c9881ff180c5858b190bfe2ba206fc95f1592176451440b18306020a03fc25504a60b640fb403d872e012407f8254807700ec1cb8049023e03f415980b1018602d40cc803d00fe037c11682731cd6438c27c833d0a621fa40324273807601241cb811f016a00f4058819900fe037c11680c301fa39ac01d80b100920e5c08f80b501fa0acc061803d00fe066406f822d007e121c139897d00261c5416990e3055209540f48319062601a44ba82af00ca0f0c29a86ff25b909ce0048413055a17c469090e2845b16cc263946480ff00f401d91ef00f200ec0588199072e012403f86d722aa3a5c2ca846d23a2241a03fc03b00920e5c08f80c301fa2d1a01ec03b00920e5c08f80c301fa00f479086d716ee4e4c71385d3175100f601d80b1033201241cb811f016a03f404180df2a7e01241cb803b0162066406f80fd0106047c05a82b300fe00f206fc1df0a92004201ec049072e00ec08f80b5018600f449f8cf501be1b5c15690a281bf48944f8407f81060064009883b0e2a16dc3d587a70caa01fc154924d02e1020e32980090cad00ee11682cd01be039407080830dae0ab4159814101ce0e5c02482e906220b4c15a824d2476077c032803b093a142c263827309190c466b0844309920fa417683cb04ca09b4032803b093a3a02174c4271ac20b4626482ca859b08b404186d7055a45e420f92dc8597193c6d042b3872e02fc0cf8e5a84e7037c26380e501061b5c15680490f3a1e842428e5709ea15546b08069084e48ec32a857b23d108b604186d701be1b3c92480e501c20ab436a8397009208b41658019098e13d42b382b300c2018c2bd85710a5205046b0848d05a61e743458e5716fa3aec139862905a2396c23783cf063209340fc82e9059a24d46a28e410622174c5cb8b1486232cec5968b9516690ba69908b4085a31e840c48105248a0c740e3822f079e0aec39b82d1193e319c34b82cd16490b4647389110ed24c0c3328b1485670e5c1688e5b033e0aca168c397017e041416842cba7fe00ec0ef85491ac2132427a857123c60c6a116c0df01ca039c0708397009208b4082819f05963584159849d0076077c2a442cb80f20b2c00c849d043248ec03242cba7fe46aa116c0df01061b5c07282ad072e012472d80bf05a21274a4581df0a9235848bc87ab0c9e480481592dc81bf0e5c06f80e305d202fc0828311045a15d42bd8d6108420b42116c08301be0bac16583110dae08b487c87ad084a190483f431181be0bac1658e6b01050ba606f82eb0596020c36b83971ce2396a173ce4f15d10b2e061859f179214dc87240df81be2e3c06181990b3e439407b853705e22f2206fc0830dae0e5c02480df1ce243ca15ed1c115f50ab6004807e81bf020c36b8397009206640c18e5b017e037c2738b4721f208b6713939302331704a0d40df83020b4436b80df2916127427a857b168d037e0c082d103061b5c3678019168e15ec27a895b0cf5020e1cb8049010601dc07280e3033248945c780df003227d206fc3970106066472d80bf01ca038c024807721c605ec0c0948b05960aa427c831303d20c64876848700ca14d41e390d725b9020e1cb804905ce396c08c82bd034a067c64580831ac213242628553045a13f400a80df055207a45de4083857a04641cb804905a6020c12a81df041e0ab407084c70b5a279a173c3970092030c05a80bf020a0b54a4582cb09f213142638d6101ee0b4c24c42d58032077c8608c49002208b426489f08597522c24e91e300ca0b6416542d1a3c63b2403242cd8c063692165c2cb04aa11bc19c8218859701e403a82d304aa01a423742bd872e012472d84fb09f2067c29882b3a3c6490c03242ad843201e403a82ac845b00ec07b81df041a094a08cc3970092234c08c825508ca396a08cc22d072e1e7c18f81df023108b61cb879f063e08b40ef88d3179201240d2819908d2047c024833f043201e415b8889067a16bc156c4d3053b005c07b4119872e234c1f983e90d4a0fd43ce804902320cfc10c82b7176a4b7214bc5570ac61a02137c0c51fa609bc062805f15ae0a5c51b859d193a177c58d426f8f3a1e7c9d8826f05331b2c8cb426f84de096a14bc93104df0134130c0c5072a46a4091425b8f4e16aa12cc35703fe2fd46a4424794e6189c51b8897115e3a2a11ec79f0c7a3fc2118c7f30fea061a0f2cda10b6e193c328809d007635843ab88d883531d54266416b82d6295459882e9218d05ae39d87d722de2a7a084c16b02d20cb2044c009254101ae004925a805b2bac1a48b26804f467461d917e80130024028802d004e01ac084937e80d7009c5a093d3004e00b42cd82cc804f00b40138637011201ac03c8755021206a4400406b805a022400482311baa009c31b87ab173e01ac7f281811941022601680890a260424013863700f21d540d481e5004e18dc55241e5805a02240f287d1005a0224084800916b10796084823d03c904262898755004e18dc60193b50bf655849144089805a022408480270c6e) (ReplayFast.packedGroup 6 0x32748fe465382ea19ea326c6b10d5e07bc25780648c97031430e859c8c8f0a4c0f946378f3e0c6a316c41d0789189e20e800e859b0e2c78a91e3059904be09785f88c07470c20e84748bff1f5c3ee8afd00122bb2244c80f185508e611c84888bdf0a0c17145e9a35a4392070c4c701c116f60248f7d01ce34ec0bc8c688b5f00242d786fd0df6458403191568b5f0024392872722ae458438145ab8ca2193c0074035a35a4fea019c033006a0cbc4d4459b8d9a479a2cac6cf1fd916463d281af101a28342c4c00f0c8228422c1c38f0adb206c3e44501a38a43940619505193913963e78a7e8933310c34a4451886e003a172ce531006158c402423b828a06b40b241898fd61f5439e8b0680e716642ce85390eb101c6176814115ba11046b7406f80e601c4037800e81fb3c8419e408b8d524d52043c7a7101e283450a800f085219441fe4011851e0b92007c0130022003c4fb917d001220aa02bc299136100fe44b88af08a100e636885008037004400780130036139470a401ba70603f4008800f002615b400d803f0072358490492f91d4217042e78995202a021c7d380570f6a16240d2891f124a3eb4090811b193e328c5f2838101460304830858309ea0c242bd81c703aa01946448f6b01164cbc11d40878a3e126202bc05720c2021c9c192090b9e40540088013001e03f401c8d610f6a24a441e8591023606244fb921f081e1f3c7c18009117116460518233127d015e04393832412173c80a80110026003c2e089951d424be407e856d007e00e402b838506f63eb47d387b5123e327c2c888dd03aa1b6c73084f88b233fbc24c4583891e12b469588dc80af4e0c90485cf202a0044009800f0b82265407e80391ac2015c090811f0682062406184011f4e1ed4494883d243e24fa07ec0110026003c01f80391ac20d3407e808706b60d9c1b989471f4e40549e5811f2412030c9b840fd869a0044009800f007e00e46b08583119e16249e5906106c20d5480a8fa7023e03f401d80c311f516260098011001e00e46b092091d42173c07e90148b070d340088013001e00fc01c8d6106ea0d7c80a894702424f2c858456d8ada0ab424cc49913f515b69c1856d0026004400792d70bba560c97c94651ba6485a2b6d3830022004c007803f0072358427d85811d4216dc272c7ab24e112663e789f687b31e74393911e8583337416083d908a510e62b687c281eb103c19687eb01a218a40fa84bb0b6503be0778051235d03be21c8b1929fa1e9c0778393194e4bea077c0f5163253f43d38abf151a2d142078a71162e421441280ef112e25e406892a10d8a241411b82b281df29c43d38a35151a103c4578e8b0faa1f4c1e78b0b166e126407740f5965e2c6427287a701e91396272839d182a15b63e286d31049139655f8b19168a28d4a7e8193162e15b40fc917925422b0c5928a8d14e22afc1a7840f093203bc1e78579234a113c4578dc91116225c1838979014603442cf92630b6e0acc48184e500ca0a341284499887a19244f440ef893215c456189f704d6275c9168bb101de0aca2b8c55f099216f22b6cabf151a29c458c94fd162e28d45a2840f0cda226444b8be5115e32d474587d50fa62cf41e78b0b166e1b4c561833f0932131c49f89d7252209ac21e8440893316c42db86490c8a08746b0897315b910e65978b1929fa1e9c51a8a8d157e2d1452981ff087229c41cf897f0e521f1444c86d10d8a31c456a8b250086089a21ccb2f151a294c0ff8b1929fa1e9c55f8a3503260d645a2840f254252fc21c832b05da225c66b8ecd115e24fc22783cf093100ae0248e97073a00aa07ad4fd15f6196c8f58d470b8a2d0456a856d0ae2028c2c180490dae3a5c1ce8825005700ac03b807521c61e3c4cd80f504ad160e5468a71157e0d3c5298583110e1ca436892a1061208dc7d84583968a2e1c4bf457195f6196c5a294fd23d6351c5a085c515aa15b42c1839d0b3e2d142e28ad50ada123c25685708b07167c24784ad0ae2012472d811f02ea00aa2b8c7d704f115b6061859f0ada2d1424f84a9127e0bbc44290c3297d15b61ca80c305e2424448d8885063e14dc0b18e3c85ab14c429b867e81c301241c880e501c20b5401f45678f4e30ba2a4c39505d635947d181770d85150e3d387a91e8206948b28d1300ee3bc229ad0e300ee3c8433c868102ba069a292c7a91961143e3d483871d21141640d8c4a866f001c0b1868b0a6e120c19b806489ef129c2d080070d6913c640c839b1aea4b9c3e4800b15fa2b5c59886c514aa12f445e8b2689df12d49b644e793f2002450944e194f2286c2ef8a8089b70e9497644d383060482268c7a704c2164c5af90e50a6e188a24cc2ed002a02f424c859f0b3a164429b84cf80be188a24cd3fd1ab9119e2338b1b15822a3c5a28afd146e2aa475e8ece890b156c058446d87960f140be90ee88cf3e044a6946688cb3acc576446194fe103c558444d8566315c03b9182887352fc56192a08827083c4b343f594e2028c55f8b411fba2a9a1e1d055184a0f1a1e0c6350aea19e21a4d0c309522d7a19fc7a7067e16742cf85370966005c2408f2501de060c2d8433f8f4e1f141cc834d06920f045a28b19146a2a345388abf0326103c19f844e87831f2c77443a78bbe28da1a4c0a3115e222c1898f070146)) (q (ReplayFast.packedGroup 6 0x2882270c5c50b9a28a4060811a892f1e9444d89c10f7d037e3d2880d13b6037c11ec789086e162206fc9e313b6164440687a50c6a226c392871f0d0a0b9406f81a11ef6013448b85430c7a221432187ff02c20ac4381811b053a145a06fc08b0b2220343d29084811718d44e489e705da022c2b9823d01bd0bc630e86de81bf3f8c36589d8811727243d287f513ce0bbc178806f1136022c0628b60811727243d280df21360134a758395113602fc6df812302b6022a06fc63513ce0bbc178806f05da0bac4e487a50e4a1c7c025929b010e274c8ae80df13da138424b87c093db128427e449793ae3aa45538b2f163228d424b84032831275e4f68a3c81bf1b2c06f89d693db294c8da8a4693cf27243d28cd693c71e9440689db086610c42c449df83ce07124eecfe31391276e40687a507fa200c3ab888493b33aa495c49d795d22b6c8da8a9493a7161c2aa8e53240127366cf8ecd00dd272631a917893831a9c75647f587263a42155c479055611ca3bac839165d190699487f48c6b055c29ec00925e9055e0ab853d00a1055e0ab889b026a002439386410c664ca431c8635001e09ac2fc851505f649f43ba8b4315fa170442f8aea9377071c4ac477582ae190431c8635113604d43939329001e17e428a82fb04d649f431987cb16822bec2e0885f15d119060048641254a14f432080090eea1f2c92e49b9801e31bc5a3477580123892378cc8f242a300a29ec89b026a1c9c29e4641913604d43938b191682174c574853da35a17e428a86f105f60f2c93e8c7482af226c09a81570d1e058c2fa4157913604d462982fb0e4e1ab40ab806f000e058429e41578d5a144c2fd8157027a0194281806e85f70be417d4567871a4e320dfc79d0f420d1c0df800c85570aac8fd454981ce0e240268d230a924b6a2a1c67d0d0619042c244d38f4e0e6c0d28d1309a6150a07bc0c3072a01341308d690eea05d45af84d101ee429c17884af10c638f418f44d189a2159a4dbc0c327bd26ce07382b293633f9c4d84991803a23f44c849b191fa264437d493f8c4614b429d86fb29c224fa4d6c3511ead26a60ff83511ff122de1f488e5248247ec23c487d967a26a48b9434985da0d2443142c386c622dc43e82c28ceb107c23944d1872a439426886751ad126a60048d72934b030c83a49a18726164c06190e50f3e4ce4918831e933b1e9c65341dd83ba095a4cdc6110f4e18cc8568c471f9126563d38e0f131f1f141cc8824926724cc50d8a5706ca29da207ca5b081e29ca4c5c0e518990226044897e930310cc007497f9dea282459b496d858e07fc1a7896c92fb4e7465c496d83aa2fdc111873710ee200c5c3840117990ad615a8216834f268c0d3496ba74628da0d3d195122e069a4b4c7cb1619259e32787511b29258e51389618baa2b6a4afc333163125763aa8757001d256e58c894d8baa2ba24a3c12d079925164078f38927f16c42db81831dc619542ad86fa9273006400b87a71cba131c1c385b10b6e060c5d84933a21e287c52d492d8b9a289a3ecccd10fb124ae66c8b029247171457f422791322f946388895193e07fc67e81d5044e136434c40a1814201ba23ac42908e91f663ec8e0b1541033e00480ce875f0b1c3b183ae92371e944079144922f4654030815d1ec9241e214800e920b069440e84788d8f1b1c71848fb855a1aba337c8b510050b8e179846f05c60a0c1e242e385e619bc17148eb8f5a08840d788ea91e7069434148eb8c82003a473ca150f1237cc007408b8116226a46fc0fd0b6123760c28082919f1a240f848cb85de0bc403748bd93120d2a442c641110922e61fe8803249622d62b1808291531a1438f8f42911311cc23c82ab05c52216321800e8e0f1c1c56e81c105f70bec0374865902e4c2242bc6d323b120fe40b881b167e3384560483b8d0a1abc35890d7134e20a42ae86fc90571a145618cd71ea60bec3fec4a700dd1fe63e287c30da220923a6c74d0e9e003a3fad1531f6d1fbe39f8f4b0ed11fae1a88cec8fb720b42488b9a8f731b5411c464785da0f2a2b8c74f0e961d34007817d0dd206142fd9178887724bc52a4071887615c43d382ed04d62b741e2842b0572087403883210c8e0c723c7c6fd0e0614bc28b464780f20bb456187a30b6e07cc323868b181e018c28b8f2680e30bb456e826b078a10ac10e843100ea1e9c04b815300e23b3464d863315862d6a21dc2ed08760c6c18e871b078a0f2c0be878f001d10ee2b887a705da0df43ed871b04da0c843d1868b00de522c04b83c70f7210ec00747b98f4e01dc3dc84408fb71e9c1e283cb0e3a05f410e800f0f73193c2da478f8f4e025c0a981410c8a448c8c245718f4e0bb474983e9071e1c6c18e83c50c5a0f2c20c841b001e025c0a9821d028215c42db478d990a32bc609478186fe320218bd0c3062e16743bdc5370b3d1de621590768eeb0e54061811e8ebb23f4ab093c28eb701448bb47458b9228da39dca3716361cce2e48afc8e63298c3e78a708e5f4494531471d87960f140be84408d671acc871470b8ba22b1a0c4c18916051c263d48e368ddf358c58246ed8eae16aa372c7a717751b8630c80508dbf195c2ce8f8d017702ec03746ada2222f6403746a980a245e2352cb3115822a3c52a8b4915511a3e136958c8cdb480c03a878c8caf) (ReplayFast.packedGroup 6 0x260400486dd061e18f43ec430f9d520c3a4a8c9171fc61b4440687a5130216f44a88009011221f488289d70b221e9440689810b7a00244ce8ea912f62afa4cec0090e1a252458549458f4a20344a24981900620042188884928b200402c88848853109c214800f110a20344a2495180122c044a4c0890fba278c2de49458f4a43da4a1c9e3011124ce4ed8088922f1b5c7f149078ea226041fe48eb902e1f22070c7ab0b5625247f9401b898e132402480e1023e048405a819b03be312400d48dd8a6e440a19fc6d3133a0b8419f48d98f4e3782467c4c7093e4072428c179001d180e40e82df0c051df615687908c071604870457f902238144428800833b067440e877d0afe180a41cc6490c8a003a410c48f1dfd108e254859e88431084211800e8ffb0b7403247f5910a201a1bbd0db06ee10646408b7d0f831f040bd80148f8353340bd801688eb067423a456d870615b23bcc55b11b91936358864d03de079c17847599db201ba11ec7a9047a276a35bc6c518351a9e25692a70b0e3fb435b8063119d08b627e84f90aa608b42c346a385323dea33bc68700dd198e36a8e028b7b2a9c2d7c56525e9166e42f805081eb1cf407a458999ea3df41078f1e8b0b45a4044456580123aa22a1c3850b79080634b8695039e1f6a0e1c5850aa638d2040c081038500de01b820082d71d8c0b544ef801240a2015d2e70055074600481d0891700242774481801250ca226c00929cd0fd60048c4485d30d3c174436f9196159217bc2f51285079609b86a283830bbc4ef41978012065a0d4c009234505061798778817b0bd40a0406f817a01ba098c13100dd04de09b806e81d703ac03740b3816601ba05bc0b700dd02d605a806e827b04f40374097812e01ba0a0c2f700dd023e047806e802f005c0a04145802e051200ac015028106861b78c128197026431a872711361c9438f8705167a2d0459780c101962afc0d48ae903821ed42e985db0bae249448e8929163228d456a8da3170e20f40d08a531a4e0b1c39b8839091610040f284811b5906860d08abf104201245388d3b151a0fd48bc84e10c7a1132270c7570eaa006a226c7ab101210044bc80d10b690fd60d08049104218fc07285b30236131c059815f0eb211341fa448b90721eac39b8bef100618f4413448181821eac31a8b0b0d0a52f44ff41e58e3e2d0455f87ab0d0a239c413863d00ba2a9c9c8940914e107061b8837306b60d9c5298a35151a29c405f8ea28353030431a889b0e4a1a1475684ad094e45e43d5911703ca0ebc26681a90381032e31a889b0e4a1c7c240848b0c3a3e3c24b80ca8917120404c848a8383070432792008917122c44d41c18c6a1c9434291570b5e0704381448b96322d0475684ad0915120604c8b412642030431a8481092f20548bc4481a2f2409c50a8f2c81832bec04c8b41116602645a080c11a8d1136347806e831b01e403a80830319030604c8b410182226a207c8150f1223aa060cafb263e030430e85a3095a528a04cc63522f2015631a8033013e022c02a86cd1fc50156173805522ce2bfa02acba50f9e0152045c09f00661b34856840f2a5e143c31a809f081e03fc01986cd215a022c3829179010e1204499844d0131120631a809f05cd11363e7915e881f00cc36689dc875f0bec66b409f80661b34045863511361c9438f868502a2027c3d390ad012a143c25382b3075e265430e859d089a460c31f91dc875f445c82f81e4813f00cc31a809f075e24c204fc0330d9a18d404f8fe322f1027e019850f006618d404f83990b3645e204fc635174e18d4045889b1d5a129c0198151013e0bec66b83af8f4a45e204fc09f075e2b142ef8a24875f0ebca798951077a3f0a1d7c5c514410b062ef8a3484772b1c0d1c5df144d0546366823681bf1f5c54c40cb83463ffa019c635006645e2057c677168902762078a568067022c31a871f0f4a032c019809d0f7e203c0a8409d8066032c31a80df01161c7c3658151010e3aa495f4033819618d406f809d0116226c0a3871f0e0a12042a180870d9603fc43e80af174e0b040198dff155900ce2708935126e24ec44588971b4620f424b8adf18520ebc019823a858329042e88a4284770b1c5fe8663058102be11d8ae8813329945148ab3015e02622a1c481013a037c95444e183a63c22240c6850f4a12043d1449794763cf453c44818116032c3d280df013a1a1417c82fb1ea61204250849729d612c679185b0892f18d4392868500f21d5c46c84b11ea64abc24190f0886f09ac15d44118f4a0cd62d582a38822003a11dcb190ba22b520d6c80f0f4a283440088050eaa241a065c0df013a032c42840f396322afc0c98a3481971e9447389450c6a037c04e861f0116226c3428fcb0f463ef41fb82f700de03cc7a986cb0f7a1524065823b00ea10dc0768f3081e71a9c24087c5066a4f2a04ec09d0f4a226c34287a31f7a3ab417b87fc813b02743658236813b1e9431a889b0e4a1a1407991171d5a0acc253809d054607940e0915703521c0a079c6850e3e226c31a808b0f4a037c24b880f01e6030402681ad02461ef44158150835b1a1444d86350f4a037c24b880f01e603048d341519b823aa44a940f3857a4ae407984e1035a056c0a8817702f2202437583c91d5103ce5e280f289c301342708ac90b92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20fc029887884b702241728b27168a045c97a875b094e096c1d7456585ca2c9c35485f70f5215943df45f7822e2b5c1728b270d52151432c8a3701ee29cc2b2930889a72a3c56b84d30bed19662e68afc8bef3ccc3cb8a368a8b045c2dc42e5968a045c38682e48a03123c3488ad704d621a439b934c85cb1a440448ad71da245e4028861129664bb42dc848f1fce2bf434a951b11da003c608826b10d21cdc66c8b30822f151408b881b102e154c0448a7325ea0bb48bc805110be192c97691690952127c032954900de099415a868d03c6071208bc545022e1b441728a730a024bd4652879f071e3a4c92083e9116e1c6c12486470c5a0694064904f001e18441e04501822e1b4459f8545164e0b945398b4514aa2cc46548a8f03fe2b0445d83570f1a071c2fb87bb2a02432c31b815f0af61aa4280861b207517de5a28a55166232a454781ff164e2cfc56083570f1a071c3868c650e6e22ec04487c30d520bb47668575139a09b476a82b5038905f60be80148aeb0bb4346831700de0c822b6c2ed139a09b45da868e85cb151408b86d105ca154e52a8ac106c62cfc5938b450e1a4c4a172c1170da240145478b3f0a8a2c9c52a8b450d56154a08bc1170b0615b41728a728a8b151404442e5a5ea0eac1728553968a0bfc04493ab0a8b00cc34286cb1fda1aa2172c6d110c90a5e37e87010aba145a08bc7bf0f520a5c08b85750af61f2408a8055034e0144308951905c914d6785875e85cb1ea43cf879d011222ec01890c30aa636dc0074297822a0a5c3e48389238a01543df80310f961ca214bc1170af6045402a87bf26761e743cf87a905061a8c35442838e5a1cd402f829305120a5419082e5078a11b438e83cb261a26bc03a8097175e005a0aec3c5085a10ac00741178f92045c14b86790d02057403285f709f61efc141879d0ab215844d78088852f1f2414b909723be045402a87290f923cfc3df41178f92015429a84fd0096045c341861322f114d603087c90a6e245433c903b022e0a5e79082838f7e1e9c8714115885214d436888170f921604141859f022a1512141c81719321e743688e0f0a6a1f242c08055093e12a44068039022a045c42f91f90d020a0c03c80750cb10a0e90682970a2e38fc3b0877305061c02406c54700f2158490645358b02205c368804b1c1e14d202bc2990d46015c894882480af1a8c02b8825071e0e6402584f68fb30f3c7a44731816a0282397c39b0f891ade2ce88dd0b3d09861ca826113491a86350859e8d4f550c3e246778f520bcc76687a91f963ef4356813d028217e4746800f226637422ecc2f301ce3e8c00681bf04da449c8f792150ab61c0a2e1c55315ba17d42fc855b001d154e09d8bdc86630a7c0f78c750b3e0c7425388ca853f0c7c198832284ef1da43b78277053e20ba27bc4ad0d9613f427c85530d4d07eeaa481fb0a1a1c8430b85f9096a04f2198c7a109ee232a151c6890ced010e0218a7082031eac6ca8803086216aa021ca39008629bc3e78a6300121ada04ec8850545010e1cf8a190086297c04e810114ba3a542e18a608203286402185d914bd02760218a5f143202742ec8a5c813b29a41cf8a5714b628e404e8a610f4e1cba04ec04300a2298c50c809d0202449204ec5c914c9010e51c8a5714d207fc025839f1432296c56f80430e5e1e943d38a73013a298406a85c90662299444c8be50d7e1aec25d80391f151cbe3e286d114da541c53980090e61010e52b8a3914b62b7c1cf804314d2286452e879714c21e9c04a87c50f861b743bf880b003a1cba021ca6903fe286402b8a5d00861e5c53080951b7e0acc36280d114da433469446b7813a295ca068a688ccf460c88a84b30b3d17fe32587a720d6326c7bf867a8b1302d4345932685ef0bdc2c445b98f4e01548bc86331a121844028459185120f222b2c4db22f110a602a86a885cb4cfc2de41a7a2f201560448101101a069c79b87a50f860e6c7f186cb0d6e278c4ed80550d0a0b9497f8428834f069c2c88088847b0f142b283c8834f04047f186cb101a1e9435b808913c6276c11e80550d0a394c97f8885034d15ce3a0922e88b71d2c0444429910a16e400741018202116c2148101101a0ff415c85730b72003c3aa80888b7301dc4d1457399a202222b2c01705f510a6080842908b722143ab808888972c0c5838c65156110a6080880d0f4a10a40d687c31932201422d8575140910a64a1880d122e040439b80090b7a022411e8ea9061f2afc5468b2f2416294a158c2b92841040640687a50bfe0404214880d0f4a1f0c1c98ca920d62604004830e820324cc406842919520024496880d0f4a26042148565165e1e944068981193200248ae87a5101a26048358ca91fc61f0c2b985b9069a15946ee88850562394c2009097001202243ec81ff1eda226444b8c7117ca22bc35f84bb157e2bec51a82c7034234a42e181c715d2040422583cf0cce13d4762882911961c0c190868d00dd199e33384ed0b311f6640687a50f860e4c0048949148d16e63d2880d130216e22ffc63d100110a64a8880d0f4a1f0c7f185ff07321b7421489328bff254440687a51fc625144c087d90da625f44bd863d0bfe16f2496c94914fd17fe00485ff12922b1a2ffc5ff00121f74496497b900e394c0d347d992a220343d28fe3128a) (ReplayFast.packedGroup 6 0x2d1405c82e501ce3b448e38e3b1d4a3e0c21689e901e201aa172c00925ea002405c92a105e618549948ceb04ca17b428982e50799067609e83ca817300240ce80b916890b7609e9054833b00241568467003d02e600480b90d0a153205cc0b9033a0b740288089235a18d40f585be85bb0024073932903d610842df419d8012007c07393290f9a108459c85bf0e860a44240909c8173002405c8b43033a29cc9e39329235a4b0a0cec009017206745a140b98012007c05c8050833b130c004819d15d612cc9af419d8012130c92e80092652184c40e82dd0e561e4c3cd8e7b0ce642740ce957f001d130e0048ac107ba130c57580511686174c58d861500122a3c4dd8c068987002454786190172301c00f81c712b22d0a05cd1ad0c3202e2210c009084112ce8d6861917321cac1f58c07094e1d0c142813d05f60f2a233c6cd055904366da810c887704ec5eb43a78d16113208fc2eb25a1039e5a18b1b1fbe2d0c58d8fd906de039c5a18b1b0bc23e949248a3681cf2cfc1b783a701ce24745c3892517ca247c5a2870d16862c6c5398fa5023e10ea1cbc3e50c121f9208fcb450fa22aa43e78b0d193e2d0c2f08a3700920e5c03d8a8f26a2047c068832f03f24a845988b430d22321415681c711de01fa08fc0490fa22aa43e78b0d193e2d0c08f8b31055a321446781c7016e23bc8e340e796862c6c3da85dd0ba617847d28ad715d628dc9248a7326fa0dac7be80e716ca295426480491a761c54428445f88365274286956e874f2d148bb8b2708420e9c9bb868511f5108631a92a0882f3edc04185f0874f2d0c58d8fdf16863f6c58d436f86de2b5c1d38b4516862c6c2f085d3146e2bac20b8b270842123c254849f08be232c87288a3069a0d248c7445fa976228a210cac116be29cca5d87b5123e08cc63380a303a617f42d14417958212b42cf8b5f014629cca5d8232874f0dbc56b8b4516862cfc58d87050e1a4d9459386850ba62bac7f682ad22f10dbe7cc8b4286a316742cf833709650d1e3d08be0825f058c0af812f0a2a02821a1c61115c90cc605b859e862f0064346829685eb0a440af806484bf1d3c37e825f24d9098e3e580ee83931f2c5854057813200d634286b10d5e269c25584a1052d00ce3658e0e803f00cc01a801f0392015c35441c9803e00d435486cb095a3f1c044401f806a2954593801f14e61aa40e48ac104c61b445a2826f0f52446c025808926be1b443d4911b14e62b045a283dd06c6075417a848f20c50bd6179859f09fa3ecc2bb83c305cb0504216800e84df0f745938b3114aa07545478c232b1222342478c7117ca26a47728041097613e2131c1c9003e154c53941c9968a00d400f8a730d5207240448b3f0f9e2c343e885bd08be096eab886170ced072636888192611070e17d87a2803f00d40198a551662072456081c30f3e0bac1768a8f0d4a07fc44c8c7117ca1afc6a4854b003e096c233401f89760bac5478357119611ec3cf84d50b4a4d242db84c3030623244b9884701f20e5400f8f171a522cfa0e1c1c915822cc401a803314aa161454783570386098c1378417168909be3548033006a07240e182630f4e1fe4044831700e1098e3d3825b872a1fe20e1c1c322f208461ca80510bd2030c67188628393084401a8b2703921e9c6fd8b4501120e3c3e28b3122f2014476c825b11f2327c48181d11da1096e3d38ed90d7e1aec25d87370b6e1d741b74211966229540ff8585151d07260e18b451da24aac35441c380661cea0e0c48b207246b201ac03316362b5c01a8b68837f030c1984035809a00cc3d381c103862bac0e48f37223626cc1c48b651aca039c7be8ead1f5e05e40df855f11b6133421086551032320400c9233006a022436e8727131107265a2804d0382070c57584d114e62954547835115ae2cc47c481c9164e117c43e81d5135a13c443c88f9158226a477283dd09b256220e4c04d0382070c57584d126be1e9c0449179013e1a141d791630b7d070e019932283832b5c01983a7163506ee3ad8b44836f236404a41178f4e47742db81830ccd014e4d688f88067045c56b8033167e205c3548053195203dc51b85b90cb1014e08b8ad714aa00cc59f8b31168a205c0268a7310ca1b1459381d50a8a2bf425e8659146e3cdc54784d31dca2b0447c8ca3184500ce04482e5164e00cc0db81c100a600642b2881b0ec602241728b270d0a4bd402882f904da20d437e82970aba15e46db875e836f1d8c04482e5164e159440d81c100a61a1401981bb134e4d7c0db88350dfa15743af82b91b6e072464741bb80a6006404482e5164e1a142df86b5095e06ec136829683770b94593876301121a1435a84af0aca1ac43de87b70b7e014c00c881b11760bd414b826903760d0c1a38181087d070602980190aca206c3b1808905ca2c9c342811715ae096c0f382ef0d621ad43db87bd23ee0c6c0af826f095e030c2cb83af0cae28dc45d8263038208442e68afd0386485c2ff426f8d0a1ad400c8fd526de20d497540538aca02241728b270d0a014c12d86a904de193432b87bd03de0cc435a84a700dd096e04482e500662c9a029c08905ca2c9c019808900a6096c8bc80510c2212d405b425b8b3645e2029c08905ca2c9c5a2856510362b0453983dd14aa0d8c342811715ae28dc12d86b5038e)) (q (ReplayFast.packedGroup 6 0x2d0c8bc91c71da20544018802d029b470c03581fc805b007c5a19179238e18d45938ed102a200f447b870500622bac12a831305e60bb49be891f193e1a54247802d029a536a189c313276a2304135841b07890c4e28a801f1686018cab093872ae21cdc8438a8f0be2006c59882f1a18e295216dc63517f209941e5425585f604f41e5828917f100f68bc8615007907ee1f58480837718e420e89e8834f1a2c28a84b520724ca20a8c03115d6007c99540478a1a06ec8e1806508be10ec7418480806345e48e38ed1003e011c01880e711ee186401ec13507da0c52018c03d14aa00c456b801f168645e48e38ed1008e18441a194b3001e106c0d387b50b96054457e8fbf0dd253620d3ced122f2471c0238635164e1c140d341c18716239201ec03115ae007c5a19179238e3b440238635164e1c144978a732556178c51b40319da2471c8bc80470e0a007c5a1803114aa00f4593892f14e64aac51b83750f6a247c64f8695091e4bb44f588f701cd011e023868b0d1a04f40dd8193230246b48e1848083771a2c346813d0f421be428691c30795011e023845f0376143428991c30876003a0ddc8350381011e17d82f90a2a070201ec6850c6a0ab47f64031a2f2471c0188b270d9e1a1431a8fec806345e48e38ed1003e2d0c0188b1b01ce1b5416f9451238655c45988047083600f49d34047a8a2007c0fd925326fa0bec492849f029a14544da8be5098a09cc8d68416806345e48e38ed1003e2d0c3088343006252cc7c1841b008e05443da81a7923e327c34a848f25d9054600f8b43069a2b84547935106c2147c51b40478f3e325cab740318e0a1c343018b3e803f1aa400f81a7168a00c459f808902a22c9c38680470a0a2b040dd9155151e0d3c17f917910be4bb4051848f09320c4a0ddc01f034e011c53983930d52192c0dd863125e906ee64e8c9500c9069e35480470376069a0f0c6af0d6212bc0f081eb05e20192018c047003e205c36987bf00621f220ddc1bb164e108400f80470c220954154808884ab07840f586de8377011c97686110d2202247f394b316de3edca6c800f15fa14043828193906a122a023d179032606ec57e86a91636007c02385990b3a171456b849f09521cec7eb8e9703ba019416c882483bb1b5c1ce8fd7009202dc0ee806483771aa40c98089167e2c6c00f89950d9a1b5c5a28b2715ae1c348bc80470b32264448187370dcd064e0dd92a122f2007c0058ac11636011c2ce80a3067e2aa45b7850d0a2a0b6c51b819306a229cc062825500c90d4600f885705d22a3a12ac6d30726149412a846685b7002c4d08fd7016e0fdc47b806505b6558a19fc0470b3a007c005833f146e0e747eb843911ee1e743cf84b5129e42a405b800f04da04ec89983cc867f011c33b859d16360cfc3d38732867f2a3c00f800b15820d6407c80a3008e2d1458d8ca7158629cc7d986ad07ba17e418985151946070c4568d6b1ba10c562fc85c30a2a0bea172c63f001d0aa634285be83a32054506881503a206bc114c755001d07464018801084e2212089c8030f321d5405840b985ae20740d2890508ee001c90d402380c6017c312401b8012011c07380091662044c57e8b3f01722c9c0238b43055a27542f284e7265218445a28aeb0e1a176c2eb8a3715ae402400d8a7326a24df468888a3123e249448e8ed1238e071c011848f19462f945c388ef03a20c4a00dc04903d20e4400d82a9003227c2089c009008e2d0c2d281130c2249ca089c04700123e92023c00901722c9c2fe801f05ca2a3c0238b3f00a246b43088b4516361c3408989a114e60cfc6e48695091e167c051822915820b641a8831515f90d4605c8009008e02240288113167e2c9c5988b450e1a0cfc6e48695091e35148d6827306621e9c56192f4867f002405c8b27008e2cfc00f8051022626845398b450e1a184458d91ad01120b942fe8913126a074c84e8ac104ca0b6419f8afd0f4e43ac5618ad71a0e1cdcab0886906610cfe5608b1b003e169418ad363048f1b5c024803d00f21aca089c00900a2184458d8a370e66002400f80b905ca011c02886170c22044c1cc8a37163639747734113946e2c6c00f88250b922bf44ca87a70dca045c21c900107260252023c0510012184458d8619168a0b94547801f008e002c5608255069a0e741c98a3714e6064c16e824715fa4bd400491ad05f60cfc200843d08820c5406880890226326a19fd1ad130e415410e8c9a848f18640238009003e0b948d6861104aa0e741c982dd00162b045a28a7307ba2c6c51b8031151e16941de82471552100417d87a320aa04f4346854c85bb127c89d859e84ab002400f8b1b0da636fc57e802b0e89011e00480b916620b9400f91ad05b6184430b8b450da62a3c56b833f15fa0b743ce879f0062119c5398047171a2b041a787cd213a2ce42d382650e6e11b466c835111f2028c6518312808f2bf451b804706a6035412a81f9198217ca233c6d31342011c3f44031803e0e4c01842dd80120b94308801f01720cfc57e8b1b235a2d145478cab1582119c1a6839d072628dc53983bd01aa064c18a8aa908024a843918ac304ca2e4c17d82dc88cf00244b2801e85cb002400f83870f5202240288611168a185c21c9571213903c6766806e8173002405c80f10a1e007a078c0091686) (ReplayFast.packedGroup 6 0x2e417883e9004502e60d280b90d39008e24b81a5249200ec1c68023067d017e9a4838a802b043400a83e905e1005608c838d002a017c263810a80bf0e3400a86370646017c08c85b7020e0414085c8cb0635041624e84f50a52031c18d401580be018c08c843d05ca00ec1c687b3002a07cc2558105098e1a1c24686c70a52142c27a87b5123a2e1c08588d30b6e52f406893f7065e42840ff83bc8217044408382ab0b6e1eac40f41059196120200ac1b9036a0bbc08c911705de017c030810d002902fe409896706a5005600a862d25e9005600a83cb25e9017e0868119071a048c09581050286017c0cc86551e42042c08888d30b6d017e0a1810502320434091812b071a017c08e85b7017e1e7c31b806505160a140f1846f0846061400b819f0ca9017e0a1810502320434091812b2492187c01d838d01ca195479085550ac6041c279832300be01940a2816521821284a66405f871a0c8c0868119087a00ec02f828b231a0a143e0846f0f2a05ac0cfc3cb2789050e0828119021a048c095924905ca0e349a482670b66039418e831b23d202fc08381c7050a0a4c0f7828b0f8213e423783cb091e0fe43da84432716247c9bb8c9f0d324aca082c119021a048c095838d0f66131c264814304ba067c03281050b6a234c2108636820b041450081e3064509763d9838d08464bd412e80e5001e106c239846f05ae207a12ec11d0b6a02fc978863682870e3432a85ad0332061408e847308de02fc3fe881e825749241c687ab0256193c2d58651084e09740cf8065059e11c44098587050e131c2d688cb0676050c2338111016a13f486084b688cf232c19181e301410a1e2db810b01f909762d584270c9e492401d838d08e611bc40982cf0b0e019405f811d064616b42798145218212842114145a29207ca095c7ab249200ec1c68da119aa395c2da84c91402003c8608cfb084e12dc2c384fd021611bc16790bb1011048e08c843d05ca00ec1c687b30246067c0cc8065050e04ac6d0825d09920d4a095c7ab033e019401d838d0f6616ac167842708e2204c3f987b5123a2e1c09584c709c61b6c465814482570b3c1c6812b0b6e0a1406887c705750a1e086917884bb4d2413384e30db605162c591f282570c8c31b81050b6d048e08c838d0f6604ac26384c909d6108c090812301ca02fc0078065059e078c23784791d32109c3bf881e8257043408c9249087a0b9401d838d0f6a24745c3812b269216cc068831b23d20a2c6dc846e8257187c1c687b322f21eac2d58651084e11bc09582cf00ca02fc0b286db0ace0a1c0a28422825711cc3c5846e821b1ecc15681190012097409591e308fe122c1c684670846043423b800e821b49243229349021a47a2233c1190012097409591e308fe49241c6801905de430425b84f308ce4bd2245c0e50c9216ca233c43b08ce20e400785771a9511fe0048119098e232c97a843b08fd04ae12e87b3001200ec1c680630256207c44483e925e9108e05a8a01023904ae0318119071a1ecc095857d0a7a0fa4176843b08ce11fc41c84f30a6e3d8212ec42302321ecc095825d0a79099e9a485b3020a0c7212ec19908fe097441c800f0aee122a12ec2ed07d20e3420d8add1cc609741358267276e0c7409e857d022234cc926447f85da0fa426384c9001e106c56e8e6304ce04f2211c19902320024924838d0f66207c23f93491a96122c264853d0846003a245c5b3055a042c27d447f823220e400487b3103e0e3429e83e905da4962211c3e924b105ae3d0879f05da0bbc4659349098e16dc0728655111e05ac5f841198232108c23f8b4a890302d418e42a7854e17ba23fc009071a069440a82f107d219d2211c0c30872108c8f14119823211fc1f98439169511fe08c8b4b0186011c21191e8823345e428f81191c4d11de97a84678836398c153846e887b0fdc5464439808e4aea210c1e301690fde3e78a7f0012424a1e0c57b0c2619ea1c5c1a5071a0c6c18e81ef03ce02d48f48687093a131c2bd848d0a5a19ea172c2e506be2a3484982e506be2a3400484e4808f232c06180468047008c44442e580760e2c52185c1148a174c52481a505ca0f049638a54867f06941c6867d067e23cc31d857b001e478c96f43c1902a18f433e42e580760e2c52185d3149206942e08a45071a02e41728a550012307c40a80230af6478c44442e580764b1a05cc58124be02e431d82e4877b1ddc1d58009148e37d434387250a16435a1c5c03b255628f43e88a5286a733ec00743519006365497f85aa869f1eac1f482ed114249642d5433f8c7e4a7a18acbb504da0fea189cead0cad056618989bd0f9e2742028c81700a2184442f858108fe0f040ac867120750c4e00489d50f96274217bc6890d0e0cc2178c5bd1d52282a140c7cf0d722c0a12ac26d04ca04dc096850b00c907f603a807702ba1c720f4c1e90502139a04ec8110afe38143a8809c83f704c403241e98f9e283a0ddc0c31a3e07a48fc41a78f5e0bda0c9c7ad05d6357a0bccf7d1aca05460bc8908829b2d9c2db4047893e167a01ed47d2a6d00c617590d2805b3b448e3917902a200f401681a705f6011c41a819303f64ca2016ced1238e054401e9179037600c4016801f168623dc0a68e550832106c5478f830a2652cc6018b3100361cdc178402d803e))) (q (q (ReplayFast.packedGroup 6 0x6d43e5947b168106d65a18c791661010e0f2813b04164a4c13285f500120bec82a841d03fa001c08a879d0dfa10b400581b507de0a341488181080201d405080b704c613bc15682191dc21ee40218dad0f9609bc560426380121ec208ac13b041617d41a182fb2526415420e80090016208c0f2826503fa0a3400381810bf62b0c3d180a10de602dc15687930b6a04541b7400b8276082c949800905f6415420e81e5068610b40c0800b003e2b0c05080b704c5082e0f282fb030a060c4c382831f6d079617d8077041606144c3813b24aa16620dac13b00ee099c13b827105f60a1482a83cd0f3a46b49498fb703060a0c28c81e50a5e06d42df428382760f1c82a850d191e04bc032427184e2055c5c984b504ca46b2138c4a70d0e00641338277027601d433582ed050609c49494283855a2e62138c01900ea46b41388fb70b42422c284815f23860ffa133c13b00ea002c5c88267235a4a4c7db81850506168414285090a2a0194138815f21150a165c883af03c90a0e25383af24a9099e005813b04ce129c17d83af26b64152133c00b172204ec13390550f420bb45cc86cd06161ad414a859084cf002409d81850bea099c3628ee11996022213bc13b030a4a4c1418277027606149498181074a4d6c253815705f61d0c0504283827606142fa92930b2e09de156826780ee2e642518687041509763a08604805707e4015808f04a709b4ac94249827a17e2123cd39014a1ae2122c7a5001645e2108c9ad112908063cf90e52556030c3bd918e83e7441c34c41e983d209da0acc15903d215ca0f1c1e902b208020f0c1e904a5077e0f481590fb507760f481590e9106e60ac81e920c9067e0f48870833307a487d403783d200da0cbc1e9105d00a60f48159005105c60ac91e482d705640f48d7c82cb05640f488c6804b07a40ac8024828b07a40ac903e814b07a4052414382b207a4300408582b20212095c1591059048e0ac81e916e104660ac81e910b104460f481591095042e0ac81e91065041e0ac81e9109d019e0ac81e900cd02e60f4884c80a307a45cd403d83d2212201cc15903d2336a015c1e916e9002e044800b0f4a007c02880b9005600f4a5f402b8072002c01587a7020a52cc0cb92ed0f4a1e7c29c8735052a041c3af86e90572494c5b74107801600ac01c87a7032e4bb429c8735051e0a543d280510172217c082801f0f3e1e744d888fd03ba3ecc2e194be81731e9c0cb92ed0f3e192c1c980b90a7205c485f40b987261e9c0cb864b00560414a59885f0f4a1e7c3ce9543096a0fd42c1806f0a1a077c8e890cb0a6a0fea028c039001600ac3d381052966065c976885f0f4a1e7c3ce80510c9602e425a83f500de143403281e30a6a3dc205cc7a50f521e7c3ce853900ca0a541498637071e0a0a028c039001600ac3d381052966065c976885f0f4a007c3cf879d0fae16f41a1800f04d649f401e853900ca0a5416d9253175e0ae4733403d8f4e0414a5981970686003c135802b10be1e943cf879d096a0fd497f8db708be1bf428683c305ea14d404b4039801600ac3d381052966065c976885f0f4a1e7c3ce863509b612bc0f082a90c9a269c17a86fd0ebe36dc97a402b8f4e065c97681050f3a00ac31a84db1f1a12bc45481e10c9a269c01e402b8f4e065c01582450da623ac0288393207900ae3d3819725da00ac7eb81070172493a015c7a7032e4bb408294b30a8e1e740258039207a3f9c3258fb70e9a386a005c7a700161e9400f879f04220452005c10b00161e9c09187a500562ea4412941b1d2e17244b5402b8f521e9c3d281970246042c36b801f00560452085c00b0f4a007c3d495190f4e065c08891ad01121e947c485bd04ca1b84005801f0f521e7c3ce88f70b4e042c8548b930e9a11b42f6821724d212e4a1e80a1016e04563e594fe8223002c3d2801f0f5254643d381970b3a002c04487a50f3e3e242de812b0e9a04ec89983c280171e9c0cb812308d6022414c87a50f3e050c7c485bd2386002c2ce81150b864b9c7d9400b81121e9c0cb812308d6050c14c87a500163e242de91c30f3e10ec929841b001e144c2008111003e1e748d690391e1a1c143e58b2f164a1fac529400b82861e9c0cb812308d6022408887a5003e1ea43cf879d00164564a0d8ba90c5e04648d682d9048e25ac3eb85bd238610ec9298401083639cc00788971466250485c41198f4a1e9c0cb812305320224005811882871e9c0cb812308d61e7c16687a50246022497a87a7032e0e3c86282990f3e0fa4749811504921c6c8d6859707960a4c0f183a7027904ae3d381970f3e1e741d685a7139e49b409a8dab0b85048e3d28ba90f4e506c00f85c52631046697a81158f4e065c3d2879d022a018c286918123c20fd420b8edf0abe14e460185a116f2025a08ac7a50f4e1e7c3ce956f083610740078be90a2652d2088c7a9151a1e94086c7cb003d042e3cf879d0e021c0c47b8571128e1d3201ec7a70f3a0a5c37e81050e9a00f43a18640817302e43a64107848a4b9c08a40b9902e1e9c02a819b017219f48bc81058c22065a05cc63922f1017e41a852d062d00ee71583cd004705fc45a4015871a046400a80b9034a492401d87b3004618cc15683c12692478c02f847f2a520c7418d8107055613e473b83f929b1008e1c68119002a) (ReplayFast.packedGroup 6 0x17f4585870d044a341c48988f10b3108960868a2704c61b4c02b824502a20e74130939d0bfa1cdc04482ef0b32167415989b111fa2b9a08cc84502310436122822d021a0aba0d1c2850b3104360868a63072609842ef822c821b05442fe85990b3a2c2c24780a303462c1c405810c8347015c580870d0f961a5400f88f5101e224455883651a810546122822514c605445dd8c15158e289c0d18b07160608ec57f80550b72007c3e18aed0e7a0e641c38cd914fe11845f3423b848a054411d42af97760aba0d1c2451bee05460a8880b0345098e1228de682a32c2c5818b0700ae2c04386822514c6054456d824512ee1f2c00f8055101e2bfc55883dd03a624d449b893b1b92222c6a28da3107a2334642869504ba073c2478263158e09849ce9155069a289c53f8d4120423a2c05681df081a1fbc0914263960e015c58087cb003e015457f870d1c3e341c2ef8b050e6e289c2cc824304ae1dc429686fb0d1a1a2c1984261848a2dac56342438b323ab4311422582a22b6c122839319162b1c13182250b721f145858aff0f96007c40785df144e09845af80c321ca090c29b862302c60c8a112c22515da09146458923158d098e122914e82a3098c5138245273a2b1c112815084c71754116caff044b01540d1c1c9003d048624382d6813f1a1412283af1f1a129c49f81610b3d015e13180571562203c8bc405784c609148ba801f00aa202c02b8a63013e2b1c365909b0242012c0d184ad0459068e8ba801f00aa2bfc122805714c6027c563909b12c50486122805714c6027c6458ac6813f45d400f805515fe015c531809f04ce068a04fd175044a007a02bd175003e015457f8245013e2b6c8af805720de1c2a02bc08905fe04841888057158d0c468ba801f013e089656d805502a3174457f4121a2ea007c02a8aff013e2b6c365870a813f0bc4044809f0242054204fc685048a1b3404f86af094e070a0a8ca2705fe098c8ba801f1016015457f804b09ee0aba090c08904c645d400f82f116160f7417f880b160e015457f8445048a24c452382c706c60c4436587bd16064f64563804d14fe08940ff87371062100409081511011048612292510242028c0688e391a810c46122882a82f3091403e850f009a05e42a4430b934e3cea131cb0b021a098c04442f5848a16f483989071001062e1ac91d3031622aa16dc42f1c56158c73783b7030605fc605426380aa2bfc17a8ab1048a1a14581809905b61c244738789148e2bb4131830b116a1ffc39b874b030605fc5838c7318160b1c41d890f0d962b1a131c02f19a2098a16dc0991606015457f82f515622c2c342824514fe0b6c1a88033142a1d5c3a58ac708222c1c2de83d50bbe3cd451392cf148d0b6e576805515fe0b6c2e28ac68617200c3bc86fa85eb0b6402a8aff05b62b1c044808705df17145764113810e09145068055084a044a172c7cd16150b6e1228f7a85b325a458542d789965432131c789048a200413183fc847730545dd823a855f177c56341fda2f20bc44bf8b0b15621d8c00782af14fe1ecc1ad88270f6a29fc1ad91790a7e2c2c48f891d1252328c5c3883d065a0f7c0688b0318d607f20a4c929107a43fc3b2814883fb29fc1ad832b040a080c1968b0b148e1a44576846501b6048c2e0886f05ce076c0fe8c2314c50abe3aa8685020220044c08aed0ab640d437d80990b8e2c22155d17912fe3aa42198431001e1d5429f87cf085e29fc20f8ab1080225dc3e691750f3a09143d587f116122c0c576940d148e0aa458082af10fa0aac167c5c105cd0abe38f86c90df615443c842ab8f9e45d43e68977080245e4754841f156210bc53f84330862003c29f824516122c0c3d58aed05522c04a068a4706b61ed448f891d1252328c5c3883d065a0cac1ef846501b6080c10281fd0246298c43783dd03b60c12154c35b233a247c492891d1252327c5f28b87107a0cb4195816b01b2036c10289190246042c437890d0e8e1c3468883df21fe078c883429f8f9e3aa48bc829f05ce0aa43cf87ad0f560f1c53f8aed079e1f9449a89210f6a46742e7834d06aa2ac4513820114c50aa6754897f053e0b9c3e79179055235bc65983c70792298c53f87a105f609ac1aa800f1146208490042a98f661f3c4bf8ea922f20f3c3f289351b92248434a87b5091e13841a68809100648ac81a88270b8e17841f48aed144e298c03d835514fd0a7e3d987cf12fe3aa48bc85d3174217042708aed0f5618f4404429990121e746e740c7818e0bea145c2ed21790a1e03c80750105081e08c8873040d0a162ce83110565098e131875502390a0e05e80eb001909de15782b2822f14dc800811684e307fc1228bcd213e10044c6801e84df091445c4267872a06fa131cee1087d095e03184ce847f0e44921406d885e01b4659423580de1672105c4a705f507f6061839103da0a7a0f2c4ad0a7614cc11f8f92825f09143df88171c4203ba08ec43508a1046e346870080170024950800b13ca14543458fb7235a099481c82952115045609d807520aa0f1c335812f07fd01de3e581b48087047408d82350741002e09d820b0bea4a4c00482fb20aa10740f2826503fa0a341488007068610b40c0861700ea01dc0058823022a1e7437e8737008607140fc82ad0f6214d415a8e3f106e16cc2748257069a)) (q (ReplayFast.packedGroup 6 0xbb407f873f0e82046435f84bf029a22bc455887b1826267c0e381cb1082210c18f812b0222028c06b812910a505360bc8b2f0da22cf402a8b190d962c9436b8a5300762a340588abf007e02440a681a105da044c1e984011daa272c06191ea82330d5c480887f107a267c66e811881ff0d5c1638d491202351443f883d1226267c1e98cdd01fd053601f8afb00aa05e436b8a530da22cf40588abf058e00ec5468b2f0d962c9458c87370eae1d546a4800f120235140b3887f107a244c4cf83d301ff1db4420840b0ad2044201fc11302f21b5c52986d1167a02c455f82c700762a3459786cb164a015458c8009048a00fc04881a105da0d240a680ff15d21cdc6a48c6504b223e434981c711ae06f20d0ca8d157e0d5c0ff85bd29f638420a6c00917860bb4361814d00321a341368ed518061e3c37e82b50a0e1fec97881c4829b108c34594bc8123294c5468abf06ae2cf41638b2f03fe2c9458c899314e24cc44a9825918260eac161873f10f221dc6388279193e328c6088b871162355c60c83090d7e0cbc66e870f07b611f40488036807f05e408986d714a600ec54680b1157e0d5c3688b3d058e2cbc0ff86cb164a015458c8a3501e6062c39b803f029a29c499881a10baa21e44d68ae8807f2afc54685bd1c22100c01f414d848a01c41768bc3079e0fc42298225115e272c6a291830299062e51a8a53157e0b1c5468b2f164a3524187825912022a9c998883d0fb201c2089c1790dae294c01d8a8d01622afc1ab86d1167a0b1c59781ff0d962c9402a8b19048a1ef4116823b185e28d4079824b0eae062c2d5811284972afc4018101080200fc708423b94a62cf455f82c7151a2cbc538933112a6096439b8100845b1ef40bc86d714a600ec54680b1157e1b4459786cb164a2cf402a824529fe0e544b68a708163015458c808715f6370c1cd8e9e8077091401d880f07061f0a01dc08902f202c4004803b0f7a1b5c1788055031a09146978fbd042502c604481790dae1b2c8b480b0845710bc76a40b180761ef40bc86d1167a2cbc36b86cb09aa015458c824501621cdc39f874103222a9c21782f31daa3b341414191957e294c5388363164a4cc416383ab07a2270c125888d1946101c63888ad022208ac7a48ff481632afc0bc86d714a629c41b186cb164a4cc401d87bd0da22cf41638b2f00aa2c644c98245057e1c4405885bd04960f444e18407080a22346518da3115a1db42298191010902c616385d91a5e012c0fc8c1310f221dc43d8c9f1822244c34c86bd1c9a1db201dc2450076239c044403b82f21b4436b8055048a08b4553842f05e600bc401826f0076158c37586f504da02c445e422d80121f74011417980aa2c6456a88e302f2116c0bc880b0012040417841ad801210c40d6417982f208b20d6c26b184e1bfc296862282f305e44f08abe82f32b5402a8b1902f217445744179811208ec0bc81ad0d6e1a2c34680b6835b06b44d8827712b906b602a800904861664031852d0ee21beca4e87550b56003c0728c9a82f308ec2228055001206b40bc82670d0a022c538911712a60bec17c84a71f1a095c5dc423b95aa015495e422d946a01544af41ad80aa1b34131833882fb01544ad41718a6e4a5a0aac1550f81054635d9119220d050e12292e2822710041fe40c99a8e03242e39034821b480424f868b1dfd03c6346833081930af4004941a8137174c57f4061a2f225fc4c082ab00b73efc3fa40578ba62b6a011cb0b22f2016c02b8a6300460bc202bc2f1011245e402d81ad101e0544583810d148e015c58083ab1606044c0a18a7e80b745e4044815100aa2c1c57f810d148e015c1228ab1058e0bc402d8a2700c22eac4d58feb14c60f3c20082ed078e0f1472a871b064203c4064406180b6289c8bc805515fe25840a88b07021a291c558917900aa2bfc02b8b010e1a22c46d18bfd1a361cdc4578dc9208a298c4568c6705e20224122817d0cbe1f9202dc05b115e04345238ab102a22c1c02b8b010e1a45e402a805b12262ff457f82c702e219843f1808908a60d5c1b18a7f22d2298a02dc05b05e20544583805716021c340868a471b92411434b8a63038e0bb41ca8b5c80b70bc40a88b07021a291c044805716021c348bc8055048a03fc0b88061208a1cdc3ab875514c6112c02d800f013629fa030d17900aa03fc030817185e22ac40a88b0700ae2c04386917900aa2bfc0868a4712ee24d40e987e514c60f3c176839506362c0c38d81710e2629fa030c2f101120544583805716021c340868a47048a3724822869714c6071c1768395185e432c18f831b0f8a01842c482258d1a0c520bec2ed1d9a0f3c34b81c706360c842ba80c500de15b40be8e5480470e3c4078055048a316c450834f0046246a0a8c089021a291c0a88a63044a2ac41b18057160207545859179101609143a588030fa216f42178a7f1846221c5818b8704e108965859179048a0894582914d0b5d08960a88a63021a291c1128a2706d2015c58081d5161645e44058df111da23d46088891182e16f417a891b05b62c0c39b8d4914fd08964f0917882a30bc40a886d1158e2c0c8bc880b021a291c12283ab1c0a0bd42d582db15da29fc3cb8c2f144d05467109178821b04340a8842901fd0436116810d144e098c3698b0700ae2c041ce826102a2) (ReplayFast.packedGroup 6 0x7ac7c9402980521bfa01ecb61075d00ee10a8217056a0adc76a4033826e0f1a00ec033003a1aa201ac20d04a5007601a80330076007401e804b15aa00fc2dc81a3008203ba025c03d003a00ec12281f70da204ba020c245103206dc08b87be807f00f45468b2f007628d457d803f0f2e294a01fc03d003a00ec1228cab0da604ba01ec033003a2d141228089297e45d4179867700163b3437091ad0e9a3ef447b8265027a1bfc0a080298a26003a00ec03322f200cc5a28245007e4c6400e802917761b5c4c74029803a2c640198035007e2c9459e8b2f0eea294c01e8a7126622c5c0208a8d01120bcc0058b2f006600ec51a858d006a2c945a28993048a2b0c33b8fcb235a185c34582652ae204f40ce8abf02820f3c0078f4918de22bc0148afa8083014c6a4403d94a600740198b45006a2cbc3ba803b146a091401e81431db22a34077835d03fe3524480889d1a5a2a9c1768ecd00de033200ec033168a00d401f93190eea0914976804100961cb400e86a718c654241be8620809700cc3ba8b45006a00fc98c804125da127c247861110be09143ac8b170fae19dc13c404190be00ec0198b45048a322c28291550dae3ecc55f80af151a266c628942b0c52225c4a0917e807f00cc01d8a3509aa00fc5d485b90b9a2bea01fc2c10077091401d939d04c600fc02080891d9a1e8c17e80f0807f00cc8bc803b04c61b4c122939d15aa00d401f8033165e4afc58c87a1164a1dd459e8b450112262c02586b9097616c483e89c7293a1c143eb8d07154e244c0638dc91205012e59e88f91a8a327c48989030fae341c5538705089a070a01fc035164a00ec597803304c61b4c3ba8245273a2b542dc8afb22f23364976958511f100ee01a8033048a00ec1c48f3700960154020803f104a1dd415f87050d4d00fe01d803f05e601047e58245223600cc5a286d105fa1f4c59b8ecd1f7a0cc202ac033048a164c8d7404b807600cc97a8033168a1f54950825b161500ee5298035164a00cc5a28245151a2cbc0ff803b1e66206459e8cb511f245e42c989ad14e100ee01d8033168a012c07b86d12a11012e55f8a53151a2cbc0ff8033168a00d45928a710e5233e4368822715a900ee54682450f8a0e545388035069a00cc39780af14a62c945978211179900d601e80990d0a00cc01d8035048a010408284b50f460bec58b4041806646ba01ecb3700661f4c5a24035807600d495f403b807a294c122803b0d8a306c0198b45165e01042918dbf171a29c41c48abf151a37643ea8b3716161a1438f8ea5019e3f5c4c5825f001d010651a824500761b1460d8b19006a0cca01ec24500761b1460d8b19006a2b5417082c0807700cc35480350b7200cc01a824500762d1401e87c51c1e1cbc1c7846308ba01043d1803f05f6129c04a40418f421a1c3449219259a53341e3403d806a00f434386892432522c350403d807a00fe0198b16807b00cc95082450f460bec253809f0c6a113201dc033168a091401d88250f7e1f5c55387d3166e45e434283af0c6a0074226403b8b7200d601986a90d9608dc0444033848a015458c8179007a00cc57d803520de3a7a01ac00900aa05e401e803300760914a7f909b0112030401a4033807e00f401d817900aa00240198dbf101e0104256915b1f1e090c2cf82f703ca0a8c1cf404182f20914025939d0081012e01e817900760024122804121360224045803480832ba402a952c807f00f401d817900aa2c6403e8a35007e01046df838723be0df427b894c8083015458c8179007a01f4a7e403fa3aa05e201ec17923aa0224597803b02f2135402a8b1900122cf401e87370e7e1d0401f8325091201046df838723be0df40c88aa7085e0bcc115805d12aa3c8407e826b21d2131c38981310af225bc28b86fe8083015458c803b016200fe01f8a35007a1cdc044803b02f2002402a82450f7e203c0258c4702fa53fc17880550012091449c82d117860bec561800f086209ac02090e88097091401d87bf101e2afc3e2803f146a2cbc5468b25167a02240bc80551632294c02594ff073e07fc46f81a1097601c435f83cf08aa240201fc03b02f201541228086807b00ec0bc8055048a00fc01e8a35010f4e743df87c5101e0e54048403d807e2a3459e8089007605e402a8b190012008c12280f9017a36fc043818b069a0e4c3df8abf01e624e4538817d007a034407d8c9b05d216ac3f987f7154e09ac76a82fb079a01061e28097026215e4311859c807b2a3407c8b2f164a2cf458c80d7015a2a9c17d80ff0976265c47f8d451226219c7b48041007903fe2d885b70b56087487440ad997a324c67f403d964a264c4cb88f911fe240464f88e9113a23348118979007a10340a280850a9e179c77c404187b602b4081830700822234a2388de81af2c944c986290c5619742d884bb132e23e44808d45193e328c44e8913119a25e40a28f690eda00f42238cc4817b01543c38b18807f00ec02a8b19007e02c657d91b91d3d00fe01d8489157e2c945978b3d011205e46df838706fa294c99882c71b7e477c1a68055048a0b447de811d067a40dc25d84c70b5a02f41a581f904462fcc35e403b8112015401f94ff0012008c01f8afb00aa044c0bc86d714a600ec54680b1157e0d5c3688b3d058e2cbc0ff86cb164a2c644c980910342)))) (q (q (q (ReplayFast.packedGroup 6 0xdc025804115b6011c558807b148e0dd41af8a2714fe069406181bf040226dc1758d6900620a44897804d23c6327422b857b11e501ee01b804b00822b6c0238ab100462c2403d8a7f06c2289c06191f907e608fa03dc03705d6012c0208adb008e2ac4166861b00f608340c9896880f72e1411a406186321672023c02316120dc41ad8373148e29fc51382eb03750106178804b00462c240208a2706e60d840238ab0808300dc0118b09008229fc1ad80f7156101462e58ac68083008c584834d006e012c02081a7019d01060118b09148e0dd41b8835f144e2ac40208a7e8097008c5848aff00ae2bfc0118b09020a2bfc01b834d00462c2475485e10692289a01bc34d00462c24531836706d60d541b68ab1148e29fc513803700962bfc7548ef522f2106403d82f3031a1eb46928345130652ac028810d001d01460118105161100de0118b0906da289c1aa8a7f06ce2ac41a6803700f63a9a025c02316120d9c5588355008f03ec53f403781e22b6a002c0d9014900060118b0906b625dc38680d31606012c3da8bd11b462f940028203123e247434a86971a721afc6338b87039a0cac2068159117e00dc86e807d081200042c684d7093500de1f0844700a214743b740018e1a008c58480d31b461da439b8bfd148e1dbc0238bd10d2e073485a806114c6001400081c717ca1fbc34a87cb161a11143b1897701ba24745c387d115320bb40748a7f06b60cbc19580d102da111c01b807d0c12347c57f8c6b08c903a63d6837900ba10bc570811d100503760118b09258a46742c78a2714fe2b6c1758d1e81a711140118b09124a467489687d114fe291c54c80ef0211011e0118b0900c2298c02385fd0812182c5e88adb124a4b14038d0e5144d01863868367039e3442023c70d00462c2403090dd126a37244908697092a1c5c962912d038e2b1c56d8a27148e011c68f40618e1a008c58480610d2e344464f8449035501861ea8a990e1a072c52380610ede244c6e489210d2a03bc04240618396291c0e383cf0e1a008c5848449088e1ed448f891d193e2e1c08c94b914fd012e0118b090e1a467448f8c9f16061a5c4928da317ca1fbc34a9457123a2e1c633835b064a25dc0258bfd0ede0b14030840921ba074c042844714c60764074832d10da289c069811080c31c348ce891f193e1a5c492945717ca368c633835b02521f8c0308071023e0372094c70d21ba074c1f0819e8097008c584870d233a247c64f8b030d2e24946d18be50fde1a54a2b891d170e319c1ad89770a3a012c86e871903a60f840cf8051179a1034091404b8e1a008c584919d123e327c58186950a3a1a5c4929457125220f45f28da306b61f8c030807110de227c08f815100fa1d9c2c6845300961984307411fa33a24946d1870d17ca1fbc48e8b87123e327c1ad88cd0466053c012411d910a209a08cd0b5065503a60e380230fa22a641768445079e03a456d81bb203503063d580c08173008c5848aff0bba174c2f08ac715b6289c2568f8f16be095c17b8ead14c601948ad83d70a7614b43678a990d6a07c441a897e810b2bfc1e78023161202141ea83dd1532298c05c8d110ba617841a68adb211e289a05cc08507ba298c2478aff00462c2407485e115b62d7c513408595fe0f3c55880850172298a08bca2700462c24558811f14fe0d8417681c118b60c84523904f218e1cdc6c18bc308c902e60118b090bba174c2f08ac715b610e4513408595621f2c5868aff00462c241eb8a99010a344406485e106aa1eac513818f14fd02163e58b0d15620f5c54c841f00462c2457f85d3125e291c1f183e5079e1d8c4bb830106061ed448f8925124e24a46d18be528ae23a43f781170e722c1472a81190ede341428e8085158e02e40b387e311260a7c24d847b299a04c404b90f50bc2289a08ccc9f125e1d8c16481970ece220444184090222078c0b3829f024a216c0b4816f0cc9045e3b58fe1032d03fe07f876d0d72150409141138d9e08da084caff00462c242ee8ac715fe008c58480c90bc2150c51341058bba2b1a081c7d1161503fe3b6876b04fe148402840fd8002029c0ed808503c21da202ac0551d5103ee77a840f22f103e601187b5161103de0118b090bae176c079cac7002a289a074c3cf038e008c58485db144e03a453f82eb27c503a60118b090bb6289c2eb8ac7064a0054558919d124a368c48f8c9f12ee1f4454c82ed07c2174c13e870d0e2e014446880e91a363e6c5fe40e9879e071c0748a4681e3008c0678b0881df008c58487b5233a0d341b3837314fe298c51382f30376069c06bcadb019f1704576403b85da1a14192800900462c243f380870b9600ec7978ac727d21cdc25689cd07b20c4a066c41f102a397c1f4828b04d60a9c3fa84750451030600481d11de902f65808009164d02c620a8107114d02b617c8d90813f060c32940998b32167425480bb00c90256105834681231eb4337822081171eac4b38e050669021e523800914a901f63ef802316121ed44928da304ba24a441e8be515b618343058977118a0184038805122320b1439f8453022221ac2ed819480e3056409187690a820a02030c929107a24745c3840d0212113a02ad1791dea20443a5806080a7008c58485db15b5012e1f0814a808306941bd83e9083211cc40e82e2807f) (ReplayFast.packedGroup 6 0x2c043428594801b3bd402981f90756291c0258a7f05e6106401b800d0f5e0d2c76680ea801b0bcc20c80010f962c343d680550696003411040538756291c0258023161200c43da892517ca2e5458280370d7629fc179841900021cdc39e8b0d0f5a0174401805300aa2554327826b00f901563d682f3031a084c6978457070201b2029c4190f5a200c02e82f319020d2c231821300760a1a025c023161200c43da891d170e11140ff832b065e05b401c90c68083012c0204051810a1a52026c6470dfe04c447b404ba2f21eb41bb82f0808f1eac40980470b561d4c833404790261eac83d80be8083000457f8023161217742f080f2807b04043fb85ab04d606b46138c4080771c4c02e826b0b5500de8bc868d0032000457f8023161217742f080c9158e289c16880e10eae09a43c7402fa22e0322013c5ab019100360c180908003009c01d87ab006e00345138b0b0f9a2c14000880919aa2572000c03d14c6010453f802f1562008c5848367009a1ed401d81031532009c585800116020f743d58929107a100421884331e9e07f2006c0231612176c0064041801a00ec2c680371efa014c51340278076009c53f80231612003401b8f7d008d009e586802f009a0c940138b02807b008c584802f156200f452383710f6a24745c3804114fe2c0c0258b0d08c22f32025c07b007a01040118b09005e2ac45238371009a1ed44928be514fe2c0c9978b0505da00ec3d58b0b0002335c5804041807a0bac5858023161200bc5588a4706e21ed43e68b050fa22a644928be5007600dc58187cb161a017439b895d190e266201ecb0300462c240178ab1009a00dc5858031007a2c0400087d10f9629fc54c8b0d06f2017469787372b2d00f60118b09001a2c2c01887b5124a2f94581803b006e00f456386cf2692010434f80478bb6289a020c03b009a00dc3ce868500aa16c201ec0231612175c006403b81e20036585803b008e298c0178ab100462c2c0818a9916122b6c02087b5123e328c3e68b05009629fc0008d411602028c006879f00790036585802f15621f34582804b14fe0004580868522ea2c3488b8aed00462c24006805080972b6c02080231612003456387b5124a2f940818a9922ea2c3401b804a80ab12ec377404795b601040118b09008e2c043da892517ca2c2c01d800d158e45d45868037005e2ac458582f1000229fc025c1a900ba2bb439b892a808f2b6c020802316122c2c178897f00aa0bb458387b5124a31c4023889b0c3a0fc4062804b0641011e3428adb008e186c64e861d12ae129c07740478d0a0bb456d804700961ad419084af094e0314077404b801a2b1c56d802f1562071c0f68a4719c201c2023d0c3095e1ad418c85a0808300bc558802316120d9c023403b80aa2c1a006cadb16060034026802f14fe009c586804100f6008c584802f15620d6c3da891d170e1cdc39c8b0500962bb43a0873f125220f401b865b0132100402c80db01aa04444358b0b000205245808195022600ec90f8a628133202476a879f0532099464e803e80b324745c38023161200bc6eb8ab08097008c584802f15620d6c01b87ab18d6447440480d1030233fc6b08431153101060118b09005e2ac41ad87b5124a2f946a48a47005e2ac4585897f0002044c580402780462c245588a7f06b61ed448e8b87127a118439e802703ea0cb407a85a915d90036025800d12fe008c5848b0116062c1c0178ab1064a00dc58580310e1a034c3e58bd11b462f94a2b8b0d0fde1f4454c805d0e6e257461a8c7902ce42d4103403fa28e0262006cadb001a00fc393829505122c2c58287d3161a1f443898a98807f00fc56d400d801a00fe64e8f8e801b12b40178ab100462c2401f8a4706e2016405886b50f3a1e8434486870d42522c020800c816300bc55880231612071c0f78a631fa6360458580a3123e0f741864059895a128c1728b04807f1b3c01f4041816e01bc1d44037809603040e48b0d110a02c4020803700b219a458587d115320bcc4bf822b028209ac6e7868b01e2025c2ce8ada80b3016458640c180462c240588aed00a200bc5588b0714fe2c2c0008b0103922c3401b87d1153201040608f8f0cd232743e6880307b22c12060c023161202c406b4047808e298a058c63d05b101f6179815d02aa0f32020c629005e2ac40118b09080201f406080df161a02c453f835b0081037e03e843100f5030603e840100462c2416c87f7086a29fc0608ac70b02198c523940d160503060118b0905b218f42e58aec816310ac06f407d910a45e2020c7b5123a24f40c44037a2ea00dc586402fa2f200bc03e8037910a1d5c4bf402f808200bc01b8b0a805f008c5848b030f6a24745c3892517ca45d4586881500fa1cdc222897716161f4454c80c1005e2bb453f891912fe1d543ab800f02ce0a0435d84c1040a02c40cc40efa65a0a5a074c2b901bb06142b1800e819f207440385270fe901f658591791dea01f440a87f503a23efc75340cd84d6099412a800f0a0e450c0fd40c3806203e203ec07d22f1029620d862680fb107c03dc10315310106020804d960e012e02a8b0a808345e43b18b0b00822c0475480cd1de901060118b09161600c422287b5123e247464f8b870f9a2c1458181d1190a1e7c0e38ea907d2316c81581170d8100c60118b09069a)) (q (ReplayFast.packedGroup 6 0x2f2c5a3848d0e9a0482009c01d00124bd4005813500ca14542f584b50a724e4c00987cb00ae00862cc8ae88027019425a85390b3201aa005c00925ea002c28a8c53011a17e43e58023002646b4035401398a61454009400b803a002497a82fb00161c1c1e383cb0d1e09942e19329235a26e40c281810bf6555c050400b803a002c00492f500421f2c02a802907de430c1f8850d044a092400393290a66208c3be80e68053002497a800b00421f2c02a8023079e29cc01482250086058c04883f68053002497a80210f9601542bc802905f601dc3568ce900d20504007818503060452034c01d19d21ab400487cb14e62b0417d83f700d201940af80a101a2060c007826b079a10044bc889d12524df2034c01d07ee33a400487cb14e62b0401182fb0bca41541468291080244cc03482ad166250340438233049e094405183a3021e028203bc00900421f2c53992f5001601540148023079e0bec01b800700ee099482a80a30dfe100405085130f6a0344934891d001e2e1c0a08f9107ed0156004802c8053002401087cb004600a401694ba8053007400480210f96008c00592f50bca0fa41f790c307e22b04286822506e20dcc1ad8249010e28dc54793290a662f2ca55805501cd008600e800b00124bd417d8b4100fe2afc010837306ce0d6c51a8a71151a010c04a87308043002403f800b25ea00841f790c307e21434112802880ff002c00492f507d6470c2868c03005301fc12440218016002497a82fb0042050402180950142057c1e1896f076210b40144095803a002497a800b00862d04a5580eb11c1010e6018c8f0a26449a010c01d157e29c45a083cf001600240578a8d0042010c1128163012326ec00492f5191e1a349868bda808700745a0800925ea0bec05080d1192225e2010c01d14e200845a0400b803a002497a82fb0e6e024428685130de61bdc37483cd07964bfc20080a5056203a41e790c3001e002c0bb842d08b217d40b1803709720a3402180a1014601dc3e58b4115d2175c56a875f04321ee46d6407780124e540114043803a116400492f5187a50f40fc8077003a2d0457485db008628d2048c5fb003a002497a82fb01221bc4124932901d20f34135883901924e4a048d055057203742fd408d80124bd428a8c530bf201fc009c0132ac101fe00e8b41265246b499040138ac61a2c1329039052a0f2484582b9002501f600492f5026a17b403e813d0d1601ec03f8e1b206501fe00e800925ea01f409e807b164a1a2c2f6813b16821d3403f80130572527459787050a761cd4041800724a65524042c7b505e654c2041c91f124a327c5f28695091e09ca03fc01d00124bd403e813d00f62d0409d874d167a1cdc592868b0bda04d42b08b2f055a26d4247853700ca40e414782930e0a1a544768bd1193e304449289110d761ed43b581f9069a087c1278a5280fb00742f6800925ea04ec09a8b4505f209b43468c0302361cdc3a687050a76001c31a8b3d00ca494c5928293287a30040fc80690aae2cbc1568cb511f2351464f89130d2a1da424784dd09e62b5203dc13b026a1454345815719d652740328503001d01c625d900280b3007400492f5026a04f425a88f70c6a1c1435685150d1604ec5a0805715d2016457d829d2282351c2e590e52966230456a856f04d60ab41078049070a1c0c03f866c80b3007428a8b4129b216b458c89b50bba127c56a4057803a00245a28b410b1a174c98f94d91745015600e917925ea0bcc156879d0d161e04050882302c223dc3c8405384d610ac04640518d0a226c077404d84622572025c1df0245011e17d8d53038500f628b88290a5a168200ec01d007a000200fc95d21dd0076004801f0f96007201ec7cf003900de0b183fe80631a340564023803e2d0a006c367215d00065858023161200048bc800d0f560322006cea922f23bd40118b0900020034018874b12ba209c21988050dda0322018cea922f2008c584800100622f0c0644031a2f23aa40118b0900020034018882702020322018cea9008e298c17691791dea000457f80231612012c56d803113f609ac21882990106178401e807080633aa40238a6305da3bd4766803700de45e40008023161201e4013853f00462c240068ab11606011c5318ef51d524f9458080c3123a2e1c17691790f9a1f2c018897700ba480453f8401065a0aa40688aed0b7602842ac83b3077e0132025c0231612000404d4047801a2ac41ee91791dea3aa4018800115fe008c58485d30bba17840648adb158e289c3d580c301c2247c2188757194604fc183803d1ebd010634689c4801b0034581402f832e03fa006cb0b1d4e45e4006802300022c24583804701910036011800116122bfc02b8001001a1f8401780b9160100be0188023161200043da891f193e0142006c04114c6008c584803100021ed448f8c67001a086c77a804b00a624946d18ca3088a2bfc4bb8305005e1f94303865f03d100be39e8b0d00462c2401880010f6a247c65187050e1a2c043428095005d014e0118001161201ec57f404b801a086c77a802316120104531803100021ed44928be51b46247c6518c67088a2bfc025805500b2014c03dc3970e0a1c3458086850b2a041202cc3e310a901562b58f1a80a725dc0cb829b0d75012e0008aff0ed63f44382870d158e) (ReplayFast.packedGroup 6 0x4434286fd00121bec06688090f3e2cbc35a83c7038e0f3c4ac919d14e2247486181ed06322e1c2858a531f42028200dc00722f20bc400886850dfa09ac2d588850059004e00382f100221a1437e826b22f2004c2d5801a8027007400380010f9e45e417880110d0a1bec37e826b001203340098a8d18b629c420f8b4110121e7c1e383cf238625642958bde8037007400380010f9e2d04178917900221a1437e801784d622140644013883e0c94179805d0036103c64189550909004600380010f9e032c00e87050012001c00087cf16820bc48bc80130ff600443d6842f00ba006c0108041104e01d413581410c7a19a43898017052a012c1ff4021803a001c8bc87ad05e20bcc00087cf1682103c1bb856f0826009a008c01d000e00043e78b41002621f438282f1151a010c01c8053001e0044010835506c20122010c01d000e00043e78b410f6a001c00087cf123a2e1c4928167165e00745f28da3088a00043e78afb16821f748ba94570fde041c4538415065a2f3ca0685cb01a200b451a8a531c8e2b52008c01d0086014c0078167000e00043e7870500262a3401c8afb006a2d043fd887d164a00241789179157e0044020835b233a2cbc10c879d0f3e344448f8925123a515c6e78c9f1946368c5f28b8704ca1a543f780650ee2123c08581110046146c46a886d00760cbc2e58055220e00947b7802080ab0b143b785c70089014e00e800700021f3c3828013151a010c01c803516821fec00482f122f201d41358fbf1006202414388150cd208f45da829507fe1a2c025c235263d00e600e803510fa001c00087cf16821f7417891790f5604045e18809001e18f4135882705161114538856f165e0d5416987b5057624740fc8b8718f20cbc195816d0071010e3828013000e00043e78a8d006a45e403c80430f5616ac404404994e228d4955931e8087007400380010f9e2bec3828013151a00d45a085cb15aa007c00e8079000e00043e78b4105e245e44428099059d010600e8803023a202201dc01d124a2f940e38afb164a2d044c980db01aa28d41938e1d0f0612fc25e800502ca073c5298a7100920e441264035803a001c00087cf168221f4592800905e245e48ba86e3080210c4219841f001e2afc29f835b233a34440058925123a06c46d18b871d6e0cb4068803515f6036c011806703ba21d461a8208806b00741789179020231ac4134023803a2d04a068a5306b6467448e8b87065a03446888929107a41744928da31d6e247c64f86950016264c5e7816b01b6172c51a847b092612440888ad515d2009443680b7220e04cc1ed91c880371eb46c34013803a1c8447b800700021f3c382800916820bc48bc8013064a0bcc3d6842f00ba15fc00d805312aa032200dc01d0f5a0bcc5a0856f218632cc389803b02a609ac18e821306f601b2009c01d000e00043e78a8d0ec62c945a091750dc62cbc009801b06be07fc3da8e1d18f224742a582a50e8e2e1c485832f02da019a00dc01d000e00043e78b4111ee1d8c178917922ea1b8c529801b157e0d6c205840d0046387463c854b0e8e042c4864023800e0bc48bc8401004600043e781f9006a007a009c01d000e00043e78b41165e2a3447b81470e0a00244c982f122f25034529801300362afc1ad919d0016247c48e8929040a080c64f8b87107a1a5c34a832d20ba034402084310866003c29f804315f6036c06c804a8087051c4c9922705f6023c09880a1037202ec5744041800e0bc48bc8023005a00d63d5808b10121e1421b85aa805b0074014c0010f9e44fa011c81100b6027200fc01d227d006e409841f07da0b7c067949b178d004e00e800700021f3c546800916820bc48bc81f910ba08647df914d157e002e1ad8b8b2339002600380010f9e0bc48bc822b151a3b5402080cb003a001c8bc82f1083e00043e78b41157e0d6c2008705164a467448f891d193e2e1c34b832b038e07e4018400780124bd4005813b00260bec09e826d0d1a001c3818dcf00822ebc28980a5224e1102003c00925ea002c009813d04da006c2f680070235006e00e800925ea002c09d874d0046004c17d813d0f9600b4073801b0d1a04d400f94b30dd2003c2f88f0b05720a4c72a83ff00c201aa011c00b00fa002497a813b002604f417d8135003e1ba42f892151caa0a540398028803f1a34aac894f00ca003c68c8f0a803700749c94007803a18d400492f5001604ec3a68737002604f417d85e500fa001c3b887cb1caa0a4c011802d003e00c401a8ac103f2021c1b881b48027006c00e800900aa008c2f292f5001601ec0218b450a2a1a2c09a85eb096a1c1447b887d01ce00b44608ac104d61c0c5988737186a021c02b87b5233a004ca5d8a8f052a26fa02bc7050a2a1a2c492808317ca019435c85391f9901562f2800925ea002c03d80430a2a1a2c09a87cb00fa12d438288f710fa015448f8925193e2f9434a848f00e2123202ac01d00124bd40058b4100fa0064356805902761ed4009834d00c655842b180e912ea55241a08f0d06aa3fda021cb250f9602f2014c01d00124e4c0358e270f96015a00dc00925ea002c09d80132ac21d34345851520721c1403d85f100fa1f2c0118b27005a006c59880831dd9004e00e85150d16002497a800b027604d403280130be23c4c1f381710a76))) (q (q (ReplayFast.packedGroup 6 0x167c5744029800e00043e782f1151a0bcc0144025803a001c8bc80090e961a4436d82f112ba10cc00087cf002e2a3417987ad1bb605ec0124017803a00f45a0400f803a001c00087cf22f200245978b4105e2257421987370976265c5f289250082003c00b802502f600fa00bc01d000e00043e7800916821cdc25d80168083007400380010f9e2d0417882ed0109003e003917905e200244ae843300021f3c59784bb078e05ec0b9802d151a008400e8b41069a0d6c1aa8361157e29c451a8473102a4aec990400b800e45e4178800912ba10cc00782fb00163954019400b803a003c01c800705e20bec00087cf22f20024597895d08662d04005803f805a2a3401ec35b06aa2afc1f48a708017003c01c800705e20bec00087cf22f20024597875512ba00a4005817f026e04b441a80ef105214a42d9802109e65442005c039000e0bc48bc800912ba10cc647808f00761eac005403b803a001c00087cf22f200245978b410e9621f44ae81670e6e264c57d90c9002100e600e800705e20bec00087cf22f200245a0895d24d209b47c390cf11c1004609c8246801f001c00087cf22f20bc400787012072004400a83b9004a00a401c803b222e007a01dc01d000e00043e78b4122f2002459787370e960bc44ae800f030605d48638a530eae006419282190d2200ec4b8803d2186252c11c824f04a2043c9f3403d891a001c8bc800912ba0cdc298809e8077470c40a82d5091900e6003917905e200244ae84330eae47c401a818702b6009c0324035803a001c00087cf22f200245a0895d0c860322014c00700021f3c8bc8009165e0bc44ae8433151a00b400e800722f200043e78a8d00122d04014895c804b007400380010f9e45e40048b4105e22574219834d004a2a343d683450053038c07688e0804b00740128b40802b007400380010f9e45e40048b2f05e22574219875716820f1c0bd812d02e647c4032802d151a00a45388027069a0d6c1b08abf146a11cc95d8015102a53aa013c00700021f3c0138b2e805b007439b8b410f5a0d141a5834d2b2d00a600e800700021f3c5978b4106aa009e0109511004712742464021800e00043e780090e6e265c5f289250035004600e800f000e00043e7800916821cdc178879f05da0bcc0638a71151a0d540098011002f43244cb4013800e45e400486ed1b41004600e8691000e45e400480010fba1f3c24782790eae006410c894b0e962cbc4ae8b412a22127c17385d3174a06bc0278238801f007400380010f9e45e40048b2f16820bc44ae843302ce1d5439b89930dee20a400783c507921c4c845879f05da04940bd8a8d0b7629c457d8355003631e44928929040608145f28997048e0014788885b175a2ba2007c01d0a16002437b80190d22001c00087cf22f22cbc5a0874b10fa25740b387570e6e0bc41e791c321862afc4b88a71234a0d9c6c08c79123e249449481f919462f9441e83050652265c150933103aa003c93491f115f654442608239064a081a007c01d049e0944597879f05e608e41d19511021e002e37685ba80130074003917905e2002c00880090d161bf413585ab110a00a2004c01d0012002c00380010f9e2d04178917905f643a4442802680130074005800700021f3c008800916820bc48bc800f0d16025c009864f0b5618f413586ff007a4c82009c01d000e00043e78b4105e20024008800f0d16025c0059179002e1bfc2ad803d263d003e37e80cd0df5002e00e800700021f3c0098b25002200245a0899305e245e402e8a8d00421e743d0868b101220040478b2f080210c4219841f281a003c55f8a530a7e0d6c005919d0406081448f8925123a24a45f28b87107a0cb4016813107660efc04b86ff09fe15642838da100ca2bec13a816b179e008c06d800510c228d4091933903be0f6c538402d803a001c00087cf22f20bc402e8a8d00421e7440484011682107c55f835b233a24745c3832d01a21a2c3d08009014200b42da8afb285602dc167402d803a001c00087cf00421e745a0868b001202d43ac8a350bb60b9a012c35b06aa2afc62d8a708043007400380010f9e45e401088090f562d04064801d000e00043e79179004220243d582f115f62d042e58ad501324c7a011c01d00021f3c5a0899322f20cac196820501b6036412385c7174a204440a887d157e1cfc04080228043007400380110df60bc437e826b22f210cc00785070a2203bc00087cf00ba2a345a0841f157e0d6c2ac83bb080200240668da115f6006c48e8b87065a2f3c06880251469006e00e80010f9e405a009c011000e0bc48bc86850dfa1bec13580131786003c2ac82ca8027007400380010f9e2d048bc82f10036004434286fd00121bec066826515f600842958013101242642e58ad5007e0b3a009c01d000e004434286fb004214ac178848301de20a429f848f00021f3c57d8013157e2d048bc801b00ba2a341ad86fd0012033427f8993080200b459786b10f6a503448f891d14a62e1c367816b2a222182010c00700221a1437d82f10dfa09ac8bc80210866003c283851101de006c02e80130012033435a802d803a0bc41dd840100021f3c55f8b41151a0d6c59787b5281a24745298b8703da0cb4a1580d1004b02cc0504021803a001c00087cf00262afc5a0917905e2006c02e8a8d06b6) (ReplayFast.packedGroup 6 0xc592931f019232747c6400d803a001c17880010f9e2a3400b83cf22f200243ab800b003208644ae8433000a000c5928b2f16821d2c39b800d14e2003c00980150036470c4b890c712b2294c0e386cf0471006e00e800b000e0bc4004917912ba10cc00280010f9e2d042858579091a06bc2638d46802b007400380010f9e2a3400682f1002e003c004917912ba2d0456a8015035e17745d04015803a001c00087cf14e20f3c8bc80090eae002c00c8219151a2cbc5a0874b12ba1cdc55f8971218e25640fa8a53038e12eca8893e701ca47c2009c01d0016001c00087cf22f20024178895d086600140018b251682004625084a715aa175c173400f803a0f3c005800700021f3c178800922f22574219800500062c945a087ab001e129c98f400f800e00043e791790f562bec3cf8a710016006400482f112ba10cc0028003164a032c59787370d6a1abc0e3830b0d9e0c1456a94df1119003600e800b000e00043e782f1001245e44ae8433000a000c5928b2f16821cdc1f490c3157e12942858fcd03e9002e00380010f9e45e400482f112ba10cc0028003164a0bec0058c8f078e003401c800f0dda20140c393e5014211a41e1400f803a001c00087cf15f60bc48bc800912ba10cc0058c8f05f641545a085cf146a4c7c06480b723f1003600e800705e245e4004895d0866002c64780010f9e2d043d58afb001a3e1c459400d803a001c17880010f9e0bec8bc800912ba10cc00583c70f5a2a3400b87ab079e323c5a080a10146137c538806f263d002e00e800705e20bec00087cf22f200244ae8433000a000c59280cb168205fc0bd812d02e604dc028826d00be20d4294800b0f561fb433f8d4680170074003917900121d5417880010f9e2574219800500062c940658835105239541e78b410d6a071c0d981e706961a6a002c79d0d1a1a2c09b80468007003c00380010f9e45e40048b2f05e2257421981670e6e264c00287050dd6002c1e29269079a05fc0168a8d002e00342d98afb0076008400184c10036247c4928c9f17ca1a5c35d81c70055003600382f100021f3c8bc800912ba10cc00286eb00160f145979269005a2a3400b874b0d221fec14a80650dd2003c3ab91f1004d002e00486e90e0a003c00382f10082031c48f848f1309001600e800f0d22001c00087cf22f200245978b410e9621f4178895d0866059c3ab87371326002c36c86db001a3954011801f157e005417682f3008229c422c8a8d123e24944948c7903ea2f94101820500261bdc1e4812502f604b40b991f115f600140088f1101262ba4051813305b9004e00e800700021f3c178800d002a45e4004874b12ba10cc72a80230d22003c00586d91682031c009849f263d005600382f122f200244ae84331caa008c0078014803f001c178917900122574219800d1caa007c011c2fb0065007e011800d000e45e4004800f05e22574219875723e2007c00ac3c504ca1bdc00a401f800e00043e79179001225743cf81af003d008e006800722f2002400782f112ba10cc00087cf02f60f1c3cf81af0026007a006c01d000e45e4004874b0d22003c00586db043600043e78b2f168221f4178895d02ce1cdc4c987dd22ea0f3c0128029007a0034068803908f61ed463c891d040608145c3832d004611148e183e9082a146c53888a5005e04aa011c01d000e00043e7917900122d043a5802505e22574219800f007205d40c192690dee09940bd8029079e1a4436c87570046430c53880370786137c018813f09620074003917900121d2c34886d912ba00043e7803b0156027c57484ed0b4500c6004800700021f3c8bc87ab0fda19f400f40238072003c011400d803a003c00580250052001c8bc80090e961a4436c84d500021f3c5978b4110fa25740b3873713260bc401887ab15f600d455f87b518f207d448f8925040a13046d18be5048e04440068a712186146c2e38044801b00744368025000e45e4004874b10fa00043e78b410f6a24946d1891f194600a4597873718f208141e786910db6086c36c895d02ce264c1788c19001a137c01f80fd174100d600e800700021f3c8bc87ab0012009401483cf0e961a4436d821b10fa2cbc4ae81670e6e2d044c982f1088a470c1f4851b14e200ec017c7b518f2137c4ac8925040a029c0eb8da317ca00ba018c01d001e002c0128029079e001c00087cf22f200245978b4105e2257421987370086470c1f48a7112b231e40e381f9006200d44028469009a0ee482b8136808700740128029000e45e4004874b0d221b6426a800f00021f3c5978b4110fa0bc44ae843302ce1cdc4c98abf0f6a31e40fa891f124a368c5f28035027e010c32d82ff2186146c02285b315f5011664f82050406004400284c1097e042c08888c311aa21b4022876904f607840f98127093602a40494035800e45e400486ed0069010e00e83cf000e00043e7917900122cbc5a0874b004a29c426f82f112ba10cc3da892517ca247c65180290e6e31e410286910db61b640078167132604fc01f82470b762bea01fc0a3204228d40cd8132807b003c005802500520f3c0039179001200043e782f10eaa1e7c17682fb076a01045388701123e24944148ca317ca0c1c007800722f200243a5887d00021f3c597895d02ce1d5c39b84b10146264c57d80110156)) (q (ReplayFast.packedGroup 3 0x2c00380010f9e45e400482f112ba10cc0028003164a032c597873716822a34006800f05da35bc1e2812d04ca019425286b503da431c529400f803a001c00087cf001645e400482f112ba10cc0028003164a2d04008801d001a001c00087cf16822a345388355001645e400482f112ba10cc0028003164a032c59780130d6a001c00087cf001600648bc8009165e0bc44ae84330e6e003c529830b1e5e0102007c00700021f3c178800922f22574219800500062c940f5800e8027257421980050eae1cdc3da892517ca1ae425d848d23e21bdc0bd83c8801f007400380010f9e2d0400582f1001245e44ae8433000a) (q (ReplayFast.packedGroup 2 0x3e52001c01d000e00043e7917905e200244ae8433000a000c592800b001a2d04179817b01da0f1c57d800f0b96128456a400f800e00043e7917905e200244ae8433000a000c59280cb0d6a001c00087cf22f20bc4004895d086600140018b250196002c006940900320a440f886af045e0904697400d803a) (ReplayFast.packedGroup 1 0x44801d000e00048bc82f10f9e2d04004873712ba1d5c2198b2f000a002c00c800d05e61eb4a048a7100060d2c1a281f904260dfc35d8abf17ca))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  intro h44 h52 h58 h59 h61 h64 h105 h115 h122 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3258 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z4001,Z911,Z911⟩,Z1534,Z2332⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3545,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z4069,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1670 65),(R Z2486 u108 108)⟩,⟨⟨(R u44 Z545 44),Z3792,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨Z1280,Z4133,Z1280,Z1280⟩,(R Z1876 u5 5),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z729 71),Z3926,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1407,Z2054,Z2897⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3312 u126 126),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z972,Z4020,Z972,Z972⟩,Z1565,(R Z2378 u126 126)⟩,⟨⟨(R Z417 u105 105),Z3598,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1127 7),Z4085,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1722,Z2570⟩,⟨⟨(R Z578 u108 108),Z3860,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1320 u122 122),Z4149,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1921 6),Z2782⟩,⟨⟨Z778,Z3943,Z778,Z778⟩,Z1423,(R (R Z2168 u105 105) u122 122),(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z141,Z3351,Z141,Z141⟩,⟨Z992,Z4036,Z992,Z992⟩,Z1585,Z2416⟩,⟨⟨Z460,Z3635,Z460,Z460⟩,⟨Z1172,Z4101,Z1172,Z1172⟩,Z1763,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3883,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1369,(R Z4165 u126 126),Z1369,Z1369⟩,(R u7 Z1965 7),Z2813⟩,⟨⟨(R u65 Z835 65),Z3963,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1471,(R u44 Z2226 44),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3401,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4053,Z1035,Z1035⟩,Z1623,Z2450⟩,⟨⟨Z504,Z3746,Z504,Z504⟩,⟨Z1210,(R Z4117 u115 115),Z1210,Z1210⟩,Z1826,(R Z2698 u115 115)⟩,⟨⟨(R u70 Z677 70),Z3910,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1385,(R u71 Z2003 71),(R Z2858 u115 115)⟩,⟨⟨Z875,Z3984,Z875,Z875⟩,Z1497,(R u44 Z2242 44),(R u61 Z3167 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3263 u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z4006,Z921,Z921⟩,Z1538,Z2345⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3564,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z4073,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1682 65),(R u121 Z2523 121)⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,⟨(R (R Z1293 u25 25) u58 58),Z4137,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1883,Z2755⟩,⟨⟨Z739,Z3930,Z739,Z739⟩,Z1411,Z2062,Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3317,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u52 52),Z4024,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1570,Z2382⟩,⟨⟨Z428,Z3613,Z428,Z428⟩,⟨(R u71 Z1142 71),Z4089,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1730,Z2580⟩,⟨⟨Z593,Z3864,Z593,Z593⟩,⟨(R Z1343 u25 25),(R Z4153 u115 115),(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1935 70),Z2791⟩,⟨⟨Z787,Z3949,Z787,Z787⟩,Z1427,Z2188,(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z187,Z3372,Z187,Z187⟩,⟨Z996,Z4040,Z996,Z996⟩,Z1598,Z2421⟩,⟨⟨Z469,Z3651,Z469,Z469⟩,⟨Z1184,Z4105,Z1184,Z1184⟩,Z1777,Z2686⟩,⟨⟨(R u6 Z647 6),Z3897,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1373,(R u7 Z1976 7),Z2832⟩,⟨⟨Z847,Z3969,Z847,Z847⟩,(R Z1478 u125 125),(R u44 Z2230 44),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3441,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,(R Z4057 u115 115),Z1043,Z1043⟩,Z1629,Z2464⟩,⟨⟨Z513,Z3762,Z513,Z513⟩,⟨Z1215,(R Z4121 u126 126),Z1215,Z1215⟩,Z1832,Z2729⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1389,Z2019,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z882,Z3988,Z882,Z882⟩,Z1508,Z2304,(R u61 Z3227 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z4012 u126 126),Z935,Z935⟩,Z1544,Z2356⟩,⟨⟨(R u1 Z370 1),Z3570,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z4077,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1699,Z2541⟩,⟨⟨Z564,Z3827,Z564,Z564⟩,⟨Z1301,(R Z4141 u115 115),Z1301,Z1301⟩,Z1890,Z2766⟩,⟨⟨Z755,Z3934,Z755,Z755⟩,Z1415,(R u44 Z2132 44),Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3321,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z982,Z4028,Z982,Z982⟩,Z1575,Z2404⟩,⟨⟨Z440,Z3617,Z440,Z440⟩,⟨(R u71 Z1150 71),Z4093,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1741,(R Z2589 u122 122)⟩,⟨⟨Z612,Z3874,Z612,Z612⟩,⟨(R Z1347 u59 59),(R Z4157 u115 115),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),(R Z2803 u126 126)⟩,⟨⟨(R u1 Z795 1),Z3954,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,(R (R Z2217 u105 105) u108 108),(R Z3050 u115 115)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z4044,Z1000,Z1000⟩,(R Z1612 u64 64),Z2427⟩,⟨⟨Z474,Z3690,Z474,Z474⟩,⟨Z1193,Z4109,Z1193,Z1193⟩,(R Z1797 u115 115),Z2690⟩,⟨⟨(R u70 Z661 70),Z3902,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1377,(R u71 Z1988 71),Z2840⟩,⟨⟨Z856,(R Z3975 u126 126),Z856,Z856⟩,Z1482,(R u44 Z2234 44),(R u61 (R u57 Z3112 57) 61)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),(R Z4061 u126 126),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,Z2475⟩,⟨⟨Z522,Z3778,Z522,Z522⟩,⟨(R u121 Z1252 121),Z4125,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1841,Z2736⟩,⟨⟨(R u7 Z706 7),Z3918,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,Z2038,Z2886⟩,⟨⟨Z892,Z3992,Z892,Z892⟩,Z1513,(R (R Z2323 u105 105) u125 125),Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3308,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z950 u115 115),Z4016,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1561,Z2362⟩,⟨⟨(R u65 Z402 65),Z3577,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,Z1710,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z574,Z3832,Z574,Z574⟩,⟨Z1312,(R Z4145 u126 126),Z1312,Z1312⟩,(R Z1901 u69 69),Z2771⟩,⟨⟨Z771,Z3938,Z771,Z771⟩,Z1419,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3335,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z987,Z4032,Z987,Z987⟩,Z1581,Z2412⟩,⟨⟨Z453,Z3627,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4097,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1745,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z619,Z3878,Z619,Z619⟩,⟨Z1365,Z4161,Z1365,Z1365⟩,(R u70 Z1950 70),Z2807⟩,⟨⟨(R u65 Z828 65),Z3958,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1462,(R Z2221 u108 108),Z3085⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4049,Z1004,Z1004⟩,Z1618,Z2434⟩,⟨⟨Z490,Z3713,Z490,Z490⟩,⟨Z1200,Z4113,Z1200,Z1200⟩,Z1803,(R Z2694 u115 115)⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1381,(R u71 Z1997 71),(R Z2853 u115 115)⟩,⟨⟨Z866,Z3979,Z866,Z866⟩,Z1492,(R u44 Z2238 44),(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3509,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z4065,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1639,(R Z2482 u108 108)⟩,⟨⟨Z527,Z3786,Z527,Z527⟩,⟨(R u121 Z1260 121),Z4129,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1849 u108 108),Z2745⟩,⟨⟨(R u71 Z721 71),Z3922,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,Z2045,Z2892⟩,⟨⟨Z898,Z3997,Z898,Z898⟩,(R Z1530 u126 126),(R (R Z2327 u105 105) u125 125),Z3254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3259 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z4002,Z913,Z913⟩,Z1535,Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3546,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z4070,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),(R Z2487 u108 108)⟩,⟨⟨Z548,Z3810,Z548,Z548⟩,⟨Z1286,(R Z4134 u115 115),Z1286,Z1286⟩,Z1879,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z730 71),(R Z3927 u115 115),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1408,Z2059,Z2898⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3313 u126 126),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u52 52),Z4021,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1566,(R Z2379 u126 126)⟩,⟨⟨Z421,Z3602,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4086,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1724,Z2571⟩,⟨⟨(R Z579 u108 108),Z3861,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1321 u122 122),Z4150,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),Z2783⟩,⟨⟨Z781,Z3944,Z781,Z781⟩,Z1424,(R (R Z2169 u108 108) u122 122),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3352,Z161,Z161⟩,⟨Z993,Z4037,Z993,Z993⟩,Z1586,Z2418⟩,⟨⟨Z463,Z3641,Z463,Z463⟩,⟨Z1174,Z4102,Z1174,Z1174⟩,Z1768,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3884,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1370,Z4166,Z1370,Z1370⟩,(R u7 Z1968 7),Z2817⟩,⟨⟨(R u65 Z837 65),Z3964,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1475,(R u44 Z2227 44),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3403,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4054,Z1037,Z1037⟩,Z1626,(R u44 Z2453 44)⟩,⟨⟨Z506,Z3756,Z506,Z506⟩,⟨Z1212,Z4118,Z1212,Z1212⟩,Z1828,Z2700⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1386,(R u71 Z2004 71),Z2859⟩,⟨⟨Z876,Z3985,Z876,Z876⟩,Z1499,(R u44 Z2243 44),(R u61 Z3168 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3295,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z925,Z4008,Z925,Z925⟩,Z1539,Z2346⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3566,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z4074,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1685 65),(R u121 Z2531 121)⟩,⟨⟨Z558,Z3824,Z558,Z558⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4138 u126 126),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1884,Z2758⟩,⟨⟨Z745,Z3931,Z745,Z745⟩,Z1412,Z2063,Z2903⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3318,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u52 52),Z4025,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1571,Z2384⟩,⟨⟨Z431,Z3614,Z431,Z431⟩,⟨(R u71 Z1144 71),Z4090,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1731,Z2583⟩,⟨⟨(R Z602 u5 5),Z3866,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z4154 u115 115),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1938 70),Z2792⟩,⟨⟨Z789,Z3950,Z789,Z789⟩,Z1428,(R (R Z2196 u41 41) u59 59),(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z188,Z3373,Z188,Z188⟩,⟨Z997,Z4041,Z997,Z997⟩,Z1608,Z2422⟩,⟨⟨Z471,Z3653,Z471,Z471⟩,⟨Z1186,Z4106,Z1186,Z1186⟩,Z1783,Z2687⟩,⟨⟨(R u6 Z648 6),Z3898,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1374,(R u7 Z1977 7),Z2834⟩,⟨⟨Z849,Z3970,Z849,Z849⟩,(R Z1479 u125 125),(R u44 Z2231 44),(R u61 (R u57 Z3106 57) 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3469,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4058,Z1045,Z1045⟩,Z1631,Z2469⟩,⟨⟨Z516,Z3763,Z516,Z516⟩,⟨(R u121 Z1246 121),Z4122,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1835,Z2730⟩,⟨⟨(R u7 Z694 7),Z3915,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1390,Z2025,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z884,Z3989,Z884,Z884⟩,Z1509,Z2306,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3299,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z947 u115 115),Z4013,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1547,Z2357⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3572,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1701,Z2560⟩,⟨⟨Z565,Z3828,Z565,Z565⟩,⟨Z1303,Z4142,Z1303,Z1303⟩,Z1892,Z2767⟩,⟨⟨Z758,(R Z3935 u126 126),Z758,Z758⟩,Z1416,Z2135,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3328,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z984,Z4029,Z984,Z984⟩,Z1576,Z2409⟩,⟨⟨Z448,Z3619,Z448,Z448⟩,⟨(R u71 Z1152 71),Z4094,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1742,(R Z2591 u122 122)⟩,⟨⟨Z613,Z3875,Z613,Z613⟩,⟨Z1349,Z4158,Z1349,Z1349⟩,(R u70 Z1946 70),(R Z2804 u126 126)⟩,⟨⟨(R u65 Z821 65),Z3955,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1457,(R (R Z2218 u105 105) u108 108),Z3052⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,(R Z4046 u126 126),Z1001,Z1001⟩,(R Z1613 u64 64),Z2430⟩,⟨⟨Z480,Z3691,Z480,Z480⟩,⟨Z1194,Z4110,Z1194,Z1194⟩,(R Z1798 u115 115),Z2691⟩,⟨⟨(R u70 Z664 70),Z3903,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1378,(R u71 Z1991 71),Z2841⟩,⟨⟨Z858,(R Z3976 u126 126),Z858,Z858⟩,Z1483,(R u44 Z2235 44),(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3501,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1055 u69 69),Z4062,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1636,Z2476⟩,⟨⟨Z524,Z3780,Z524,Z524⟩,⟨(R u121 Z1255 121),(R Z4126 u115 115),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1846 u108 108),Z2738⟩,⟨⟨(R u71 Z714 71),Z3919,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,Z2040,Z2889⟩,⟨⟨Z894,Z3993,Z894,Z894⟩,Z1518,(R Z2324 u105 105),Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3309,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4017,Z951,Z951⟩,Z1562,Z2366⟩,⟨⟨(R u65 Z405 65),Z3578,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z4082,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1715,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z575 u108 108),Z3854,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1317 u122 122),Z4146,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1905,Z2777⟩,⟨⟨Z772,Z3940,Z772,Z772⟩,Z1420,(R (R Z2165 u105 105) u108 108),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3337,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z988,Z4033,Z988,Z988⟩,Z1582,Z2413⟩,⟨⟨Z454,Z3629,Z454,Z454⟩,⟨Z1158,Z4098,Z1158,Z1158⟩,Z1746,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z622,Z3879,Z622,Z622⟩,⟨Z1366,Z4162,Z1366,Z1366⟩,(R u70 Z1951 70),Z2808⟩,⟨⟨(R u65 Z830 65),Z3960,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1465,(R Z2222 u105 105),Z3087⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3386,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1031,Z4050,Z1031,Z1031⟩,Z1619,Z2435⟩,⟨⟨Z493,Z3721,Z493,Z493⟩,⟨Z1202,Z4114,Z1202,Z1202⟩,(R u44 Z1804 44),(R Z2695 u115 115)⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1382,(R u71 Z1999 71),(R Z2854 u115 115)⟩,⟨⟨Z868,Z3980,Z868,Z868⟩,Z1493,(R u44 Z2239 44),(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3510,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),Z4066,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1640,(R Z2483 u108 108)⟩,⟨⟨(R u44 Z531 44),Z3787,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u121 Z1261 121),(R Z4130 u126 126),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1850 u108 108),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z723 71),Z3923,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,Z2048,Z2893⟩,⟨⟨Z902,Z3998,Z902,Z902⟩,(R Z1531 u126 126),(R (R Z2328 u105 105) u125 125),Z3255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3260 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,(R Z4004 u115 115),Z916,Z916⟩,Z1536,Z2341⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3547,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4071 u115 115),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1676 65),(R u121 Z2519 121)⟩,⟨⟨Z554,Z3816,Z554,Z554⟩,⟨(R (R Z1291 u25 25) u58 58),Z4135,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1880,Z2753⟩,⟨⟨(R u71 Z732 71),(R Z3928 u115 115),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,Z2060,Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3314 u126 126),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z974 u52 52),Z4022,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1567,(R Z2380 u126 126)⟩,⟨⟨Z424,Z3608,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4087,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1725,Z2573⟩,⟨⟨Z580,Z3862,Z580,Z580⟩,⟨Z1322,(R Z4151 u126 126),Z1322,Z1322⟩,(R u6 Z1924 6),Z2785⟩,⟨⟨Z784,Z3946,Z784,Z784⟩,Z1425,Z2170,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z163,Z3353,Z163,Z163⟩,⟨Z994,Z4038,Z994,Z994⟩,Z1587,Z2419⟩,⟨⟨Z466,Z3642,Z466,Z466⟩,⟨Z1178,Z4103,Z1178,Z1178⟩,Z1773,Z2684⟩,⟨⟨(R Z632 u69 69),Z3886,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1371,(R Z4167 u126 126),Z1371,Z1371⟩,(R u7 Z1973 7),Z2823⟩,⟨⟨Z840,Z3966,Z840,Z840⟩,(R Z1476 u125 125),(R u44 Z2228 44),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3410,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,Z4055,Z1039,Z1039⟩,Z1627,(R Z2459 u64 64)⟩,⟨⟨Z507,Z3757,Z507,Z507⟩,⟨Z1213,Z4119,Z1213,Z1213⟩,Z1829,(R u61 Z2702 61)⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,Z1387,Z2005,Z2863⟩,⟨⟨Z878,Z3986,Z878,Z878⟩,Z1500,Z2276,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3296,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4010,Z926,Z926⟩,Z1540,Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3568,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),(R Z4075 u126 126),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1687 u105 105),(R u121 Z2532 121)⟩,⟨⟨Z559,Z3825,Z559,Z559⟩,⟨(R Z1295 u58 58),Z4139,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1886,Z2764⟩,⟨⟨Z749,Z3932,Z749,Z749⟩,Z1413,Z2117,Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3319,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,(R Z4026 u115 115),Z978,Z978⟩,Z1572,Z2385⟩,⟨⟨Z433,Z3615,Z433,Z433⟩,⟨(R u71 Z1146 71),Z4091,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1733,Z2586⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4155 u115 115),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1940 70),(R Z2800 u126 126)⟩,⟨⟨Z790,Z3951,Z790,Z790⟩,(R Z1449 u25 25),Z2214,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z189,Z3375,Z189,Z189⟩,⟨Z998,(R Z4042 u115 115),Z998,Z998⟩,(R Z1609 u64 64),Z2424⟩,⟨⟨Z472,Z3670,Z472,Z472⟩,⟨Z1190,(R Z4107 u115 115),Z1190,Z1190⟩,(R Z1795 u115 115),Z2688⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,(R u7 Z1978 7),Z2835⟩,⟨⟨Z852,Z3972,Z852,Z852⟩,(R Z1480 u125 125),(R u44 Z2232 44),(R u61 (R u57 Z3110 57) 61)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3488,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z4059,Z1048,Z1048⟩,Z1633,Z2470⟩,⟨⟨Z519,Z3775,Z519,Z519⟩,⟨(R u121 Z1249 121),Z4123,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1837,Z2732⟩,⟨⟨(R u7 Z703 7),Z3916,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,Z2028,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z886,Z3990,Z886,Z886⟩,Z1510,Z2311,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3300,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z948 u115 115),Z4014,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1558,Z2359⟩,⟨⟨(R u65 Z396 65),Z3574,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z4079,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1705,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z567,Z3829,Z567,Z567⟩,⟨Z1306,Z4143,Z1306,Z1306⟩,Z1895,Z2768⟩,⟨⟨Z761,(R Z3936 u126 126),Z761,Z761⟩,Z1417,(R (R Z2142 u41 41) u58 58),Z2908⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z985,(R Z4030 u126 126),Z985,Z985⟩,Z1578,Z2410⟩,⟨⟨Z450,Z3620,Z450,Z450⟩,⟨(R u71 Z1153 71),Z4095,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1743,(R Z2592 u122 122)⟩,⟨⟨Z616,Z3876,Z616,Z616⟩,⟨Z1351,Z4159,Z1351,Z1351⟩,(R u70 Z1947 70),(R Z2805 u126 126)⟩,⟨⟨(R u65 Z824 65),Z3956,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1459,(R (R Z2219 u105 105) u108 108),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z4047,Z1002,Z1002⟩,Z1614,Z2432⟩,⟨⟨Z484,Z3696,Z484,Z484⟩,⟨Z1196,(R Z4111 u126 126),Z1196,Z1196⟩,Z1799,Z2692⟩,⟨⟨(R u70 Z667 70),Z3904,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1379,(R u71 Z1993 71),Z2846⟩,⟨⟨Z860,Z3977,Z860,Z860⟩,Z1485,(R u44 Z2236 44),(R u61 (R u57 Z3117 57) 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3505,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4063,Z1057,Z1057⟩,Z1637,Z2477⟩,⟨⟨Z525,Z3783,Z525,Z525⟩,⟨(R u121 Z1257 121),Z4127,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1847 u108 108),Z2739⟩,⟨⟨(R u71 Z717 71),Z3920,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,Z2042,Z2890⟩,⟨⟨Z895,Z3994,Z895,Z895⟩,Z1519,(R (R Z2325 u105 105) u125 125),Z3246⟩⟩⟩,⟨⟨⟨⟨Z35,Z3310,Z35,Z35⟩,⟨Z952,Z4018,Z952,Z952⟩,Z1563,Z2368⟩,⟨⟨(R u65 Z408 65),Z3579,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z4083,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1720,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z576 u108 108),Z3858,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1318 u122 122),(R Z4147 u115 115),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1918 6),Z2778⟩,⟨⟨Z775,Z3941,Z775,Z775⟩,Z1421,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z4034,Z990,Z990⟩,Z1583,Z2414⟩,⟨⟨Z457,Z3632,Z457,Z457⟩,⟨Z1163,Z4099,Z1163,Z1163⟩,Z1754,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z625,Z3880,Z625,Z625⟩,⟨Z1367,(R Z4163 u126 126),Z1367,Z1367⟩,Z1952,Z2811⟩,⟨⟨(R u65 Z832 65),Z3961,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1466,(R u44 Z2224 44),Z3096⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3388,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z4051,Z1032,Z1032⟩,Z1620,(R u44 Z2440 44)⟩,⟨⟨Z501,Z3722,Z501,Z501⟩,⟨Z1204,Z4115,Z1204,Z1204⟩,(R u44 Z1810 44),(R Z2696 u115 115)⟩,⟨⟨(R u70 Z674 70),Z3908,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1383,(R u71 Z2000 71),(R Z2855 u115 115)⟩,⟨⟨Z872,Z3982,Z872,Z872⟩,Z1494,(R u44 Z2240 44),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨Z315,Z3512,Z315,Z315⟩,⟨(R u6 Z1074 6),Z4067,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),(R Z2484 u108 108)⟩,⟨⟨(R u44 Z537 44),Z3789,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1263,Z4131,Z1263,Z1263⟩,(R Z1851 u108 108),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3924,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,Z2049,Z2895⟩,⟨⟨Z905,Z3999,Z905,Z905⟩,(R Z1532 u126 126),Z2329,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3261 u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z4005,Z919,Z919⟩,Z1537,Z2343⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3563,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z4072,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1679 65),(R u121 Z2522 121)⟩,⟨⟨Z555,Z3817,Z555,Z555⟩,⟨(R (R Z1292 u25 25) u58 58),Z4136,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1881,Z2754⟩,⟨⟨Z735,Z3929,Z735,Z735⟩,Z1410,Z2061,Z2901⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3316 u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u52 52),Z4023,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1569,(R Z2381 u126 126)⟩,⟨⟨Z427,Z3610,Z427,Z427⟩,⟨(R u71 Z1139 71),(R Z4088 u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1727,Z2579⟩,⟨⟨Z587,Z3863,Z587,Z587⟩,⟨Z1339,Z4152,Z1339,Z1339⟩,(R u6 Z1925 6),Z2786⟩,⟨⟨Z786,Z3948,Z786,Z786⟩,Z1426,(R u44 Z2179 44),(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z164,Z3359,Z164,Z164⟩,⟨Z995,Z4039,Z995,Z995⟩,Z1589,Z2420⟩,⟨⟨Z468,Z3645,Z468,Z468⟩,⟨Z1181,Z4104,Z1181,Z1181⟩,Z1774,Z2685⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,Z1372,(R u7 Z1974 7),Z2830⟩,⟨⟨Z845,(R Z3968 u115 115),Z845,Z845⟩,(R Z1477 u125 125),(R u44 Z2229 44),(R Z3103 u108 108)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3437,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4056,Z1041,Z1041⟩,Z1628,Z2463⟩,⟨⟨Z510,Z3759,Z510,Z510⟩,⟨Z1214,Z4120,Z1214,Z1214⟩,Z1831,Z2727⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,Z1388,Z2011,Z2869⟩,⟨⟨Z880,Z3987,Z880,Z880⟩,Z1505,(R u61 Z2284 61),Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3297,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,(R Z4011 u126 126),Z929,Z929⟩,Z1541,Z2351⟩,⟨⟨Z368,Z3569,Z368,Z368⟩,⟨(R u70 Z1099 70),Z4076,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,(R Z2537 u115 115)⟩,⟨⟨Z561,Z3826,Z561,Z561⟩,⟨Z1298,Z4140,Z1298,Z1298⟩,Z1889,Z2765⟩,⟨⟨Z751,Z3933,Z751,Z751⟩,Z1414,(R u44 Z2128 44),Z2905⟩⟩,⟨⟨⟨Z88,Z3320,Z88,Z88⟩,⟨Z981,Z4027,Z981,Z981⟩,Z1573,Z2388⟩,⟨⟨Z437,Z3616,Z437,Z437⟩,⟨(R u71 Z1148 71),Z4092,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1736,(R Z2588 u122 122)⟩,⟨⟨Z610,Z3873,Z610,Z610⟩,⟨(R (R Z1346 u25 25) u59 59),(R (R Z4156 u115 115) u126 126),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1941 70),(R Z2801 u126 126)⟩,⟨⟨Z792,Z3952,Z792,Z792⟩,Z1455,Z2216,(R u121 Z3041 121)⟩⟩,⟨⟨⟨Z190,Z3376,Z190,Z190⟩,⟨Z999,Z4043,Z999,Z999⟩,(R Z1610 u64 64),Z2425⟩,⟨⟨Z473,Z3686,Z473,Z473⟩,⟨Z1191,Z4108,Z1191,Z1191⟩,(R Z1796 u115 115),Z2689⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1376,Z1979,Z2836⟩,⟨⟨Z854,Z3974,Z854,Z854⟩,Z1481,(R u44 Z2233 44),(R u61 (R u57 Z3111 57) 61)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3489,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4060,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,Z2471⟩,⟨⟨Z521,Z3776,Z521,Z521⟩,⟨(R u121 Z1251 121),Z4124,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1838,Z2733⟩,⟨⟨(R u7 Z704 7),Z3917,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,Z2033,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z889,Z3991,Z889,Z889⟩,Z1512,Z2317,Z3243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3307,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z949 u115 115),Z4015,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1560,Z2360⟩,⟨⟨(R u65 Z399 65),Z3575,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z4080,Z1105,Z1105⟩,Z1707,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z570,Z3830,Z570,Z570⟩,⟨Z1307,Z4144,Z1307,Z1307⟩,(R Z1900 u69 69),Z2770⟩,⟨⟨Z769,Z3937,Z769,Z769⟩,Z1418,Z2161,Z2909⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3333,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,Z4031,Z986,Z986⟩,Z1579,Z2411⟩,⟨⟨Z451,Z3623,Z451,Z451⟩,⟨(R u71 Z1155 71),(R Z4096 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1744,(R Z2593 u122 122)⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,⟨Z1354,(R Z4160 u126 126),Z1354,Z1354⟩,(R u70 Z1949 70),Z2806⟩,⟨⟨(R u65 Z826 65),Z3957,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1460,(R (R Z2220 u105 105) u108 108),Z3083⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z4048,Z1003,Z1003⟩,Z1617,Z2433⟩,⟨⟨Z486,Z3708,Z486,Z486⟩,⟨Z1198,Z4112,Z1198,Z1198⟩,Z1800,Z2693⟩,⟨⟨(R u70 Z668 70),Z3905,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1380,(R u71 Z1994 71),Z2847⟩,⟨⟨Z863,Z3978,Z863,Z863⟩,Z1488,(R u44 Z2237 44),(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3508,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z4064,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1638,Z2481⟩,⟨⟨Z526,Z3784,Z526,Z526⟩,⟨(R u121 Z1258 121),Z4128,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1848,Z2742⟩,⟨⟨(R u71 Z720 71),Z3921,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1402,Z2043,Z2891⟩,⟨⟨Z896,Z3996,Z896,Z896⟩,(R Z1529 u126 126),(R Z2326 u125 125),Z3247⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3311 u126 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z956,Z4019,Z956,Z956⟩,Z1564,(R Z2376 u126 126)⟩,⟨⟨(R u65 Z411 65),Z3591,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),(R Z4084 u115 115),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1721,Z2568⟩,⟨⟨(R Z577 u108 108),Z3859,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1319 u122 122),Z4148,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1920 6),Z2780⟩,⟨⟨Z777,Z3942,Z777,Z777⟩,Z1422,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3341,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z991,Z4035,Z991,Z991⟩,Z1584,Z2415⟩,⟨⟨Z459,Z3633,Z459,Z459⟩,⟨Z1168,(R Z4100 u126 126),Z1168,Z1168⟩,Z1760,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3881,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1368,Z4164,Z1368,Z1368⟩,Z1958,Z2812⟩,⟨⟨(R u65 Z834 65),Z3962,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1468,(R u44 Z2225 44),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3390,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4052,Z1034,Z1034⟩,Z1621,(R u44 Z2446 44)⟩,⟨⟨Z503,Z3743,Z503,Z503⟩,⟨Z1207,Z4116,Z1207,Z1207⟩,(R Z1822 u52 52),(R Z2697 u115 115)⟩,⟨⟨(R u70 Z676 70),Z3909,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1384,(R u71 Z2002 71),(R Z2857 u115 115)⟩,⟨⟨Z873,Z3983,Z873,Z873⟩,Z1496,(R u44 Z2241 44),(R u61 Z3166 61)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3515,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),Z4068,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1661 u41 41) u49 49),Z2485⟩,⟨⟨(R u44 Z540 44),Z3791,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1269,Z4132,Z1269,Z1269⟩,Z1852,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3925,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1406,Z2051,Z2896⟩,⟨⟨Z907,Z4000,Z907,Z907⟩,(R Z1533 u126 126),Z2330,Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
