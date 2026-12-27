import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2223141 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8523849849) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 16644104312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114325175) (lf 122610379350171)) (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 138549740404776) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 12986931216839938277408)) (node (node (lf 118207768879251) (lf 3539287) (lf 118207768879251) (lf 118207768879251)) (node (lf 93089501971846011145191444) (lf 139652339056726) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15906611405) (lf 62129453998121)) (node (node (lf 10537361557) (lf 1187973) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 990909030104334484) (lf 69826438324327))) (node (node (node (lf 1089541) (lf 3260675) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 13422960712) (lf 96218610196643) (lf 96218610196643)) (lf 855787295642878112) (lf 68725718605909)) (node (node (lf 1450129) (lf 3522869) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 109963377180726) (lf 15906349229) (lf 15906349229)) (lf 99135754527527676485877828) (lf 1876069)) (node (node (lf 48932092846103) (lf 3359079) (lf 48932092846103) (lf 48932092846103)) (node (lf 846777897163456660) (lf 16643981414) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966972615) (lf 109412288176133265261412394)) (node (node (lf 86441664369572614550798358) (lf 14362386518) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105016045559979) (lf 999917878962176198) (lf 7584161873))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 16644186232) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161633475) (lf 1135028616763637916)) (node (node (lf 7748434236364146507923) (lf 3490115) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 12483084346) (lf 16040452267) (lf 16040452267)) (lf 12175256455500821782594) (lf 1062977070778040484)) (node (node (lf 6789122479188201341064) (lf 3359091) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642742935) (lf 5839151171) (lf 62129722712165)) (node (node (lf 10805813401) (lf 17046741118) (lf 10805813401) (lf 10805813401)) (lf 68723570860085) (lf 5973385289) (lf 16712007896))) (node (node (node (lf 1286289) (lf 3424537) (lf 1286289) (lf 1286289)) (node (lf 58826892337187) (lf 10201464856) (lf 58826892337187) (lf 58826892337187)) (lf 125907571876035) (lf 140202699612319)) (node (node (lf 117108525703317) (lf 3342667) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (lf 5167996997) (lf 57731273498697)) (node (node (lf 120409073885339) (lf 3375485) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 12544200349672429731908) (lf 139104127639725)) (node (node (lf 29139809902627) (lf 13422878792) (lf 29139809902627) (lf 29139809902627)) (lf 16980091037) (lf 136903762026649) (lf 2072701)))) (node (node (node (node (lf 548899) (lf 1040505) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 17046757502) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 140200551866551) (lf 122610245001371)) (node (node (lf 1695879) (lf 3457321) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 109963242962996) (lf 7315267629) (lf 7315267629)) (lf 98530627489893313900199942) (lf 6778806307)) (node (node (lf 118209782145171) (lf 3490139) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464594523139899412) (lf 14630649946) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5302214727) (lf 128108474212521)) (node (node (lf 12684894365) (lf 11275378728) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 52232641470487) (lf 69826438291535))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 783718705347707014) (lf 14362484822) (lf 783718705347707014) (lf 783718705347707014)) (lf 104465954111648) (lf 6241820701)) (node (node (lf 1812127763) (lf 3473719) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (lf 128106595147973) (lf 13134550210374361710628)) (node (node (lf 84628054252200188107210760) (lf 3506535) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638441930775) (lf 136355146301546) (lf 34638441930775) (lf 34638441930775)) (lf 5436465225) (lf 131407546245291)) (node (node (lf 14966595743) (lf 15301910628) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 999917328870719638) (lf 1007667))) (node (node (node (lf 79791760605864921497911300) (lf 3260687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289447) (lf 17046839422) (lf 128104984289447) (lf 128104984289447)) (lf 46734143692867) (lf 6376087631)) (node (node (lf 46731190509587) (lf 3162439) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (lf 129206509478091) (lf 57731273482279)) (node (node (lf 7969822190145161560200) (lf 3506547) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552431766) (lf 14430150867) (lf 68726792478821)) (node (node (lf 87650737709102135901454371) (lf 1187975) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685107373) (lf 66526426865689) (lf 136904768684216))) (node (node (node (lf 1417349) (lf 3162395) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 98967321215016) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 1004422578034032798)) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 128657088397396) (lf 12282405043) (lf 12282405043)) (lf 6241787981) (lf 62129454243881)) (node (node (lf 837756402579759250) (lf 3473789) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 12544200349672429617172) (lf 1135037413930598572)) (node (node (lf 55528357437477) (lf 14362402902) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 1117012018962530456) (lf 16980476092)))) (node (node (node (node (lf 1597573) (lf 1024113) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 11275477032) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833759) (lf 990912328639266970)) (node (node (lf 927837191354318982) (lf 3260715) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 7181459523)) (node (node (lf 7896026202252887867526) (lf 3490145) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 103915996995733) (lf 15301656676) (lf 103915996995733) (lf 103915996995733)) (lf 7449862223) (lf 128108407095464)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 33539064487963) (lf 12617969311018801217558) (lf 139654017663182))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 22542605918217) (lf 15302008932) (lf 22542605918217) (lf 22542605918217)) (lf 97322144410151951708749891) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3391803) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (lf 8560226109437932765320) (lf 128108474425541)) (node (node (lf 119307280507029) (lf 3441003) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 16912449648) (lf 34638307581975) (lf 34638307581975)) (lf 114912858317001) (lf 131407411765419)) (node (node (lf 12819095703) (lf 15704563818) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 66526426882133) (lf 1666398938913718322))) (node (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 102264782405656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 8523604055)) (node (node (lf 46732801155093) (lf 3408201) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702697) (lf 119860189937736) (lf 11879702697) (lf 11879702697)) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 50029725442067) (lf 3408249) (lf 50029725442067) (lf 50029725442067)) (lf 31339772813337) (lf 14698602707) (lf 68726792478765)) (node (node (lf 15235063971) (lf 11275395112) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 119311441764553) (lf 8389615707))) (node (node (node (lf 1679533) (lf 3440925) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 116559507521576) (lf 129204361732267) (lf 129204361732267)) (lf 7822338331541218279556) (lf 778333)) (node (node (lf 30238247673875) (lf 3473749) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550856883) (lf 139652204838996) (lf 12550856883) (lf 12550856883)) (lf 13758980293) (lf 66528037642341)) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 121510330785941) (lf 1135037413527748780)) (node (node (lf 125905424130211) (lf 15301927012) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672815) (lf 52232909840411) (lf 2089087)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 12215001142) (lf 56628540137507) (lf 56628540137507)) (lf 12819341473) (lf 6241869901)) (node (node (lf 401425) (lf 3391797) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 136351522422836) (lf 12685025453) (lf 12685025453)) (lf 963883583311200390) (lf 15369789603)) (node (node (lf 13745439023113) (lf 3424613) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777897163571364) (lf 138553766936676) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040730831) (lf 61030076801099)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 67623924883483) (lf 119311441748119) (lf 139654017433774))) (node (node (node (lf 319495) (lf 3178765) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 15704662122) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235326147) (lf 139103053717661)) (node (node (lf 12013723795) (lf 3277117) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (lf 1663051) (lf 130307766132901)) (node (node (lf 101715094446217) (lf 3408241) (lf 101715094446217) (lf 101715094446217)) (node (lf 11437260579666835849238) (lf 139654889193596) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6107603027) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 16644087928) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 5973401625) (lf 15168323762))) (node (node (node (lf 237573) (lf 3227927) (lf 237573) (lf 237573)) (node (lf 8560118009301034123400) (lf 119856968712216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926090784102505085681668) (lf 122610245099727)) (node (node (lf 99516071190675) (lf 3539273) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 13422690376) (lf 3691421747) (lf 3691421747)) (lf 981897982156300482) (lf 13208364209366475784230)) (node (node (lf 10404224882845128286226) (lf 3506553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136281) (lf 14698569875) (lf 139104127639781)) (node (node (lf 12013887651) (lf 12214919222) (lf 12013887651) (lf 12013887651)) (lf 12685058221) (lf 119311441666201) (lf 8523833403))) (node (node (node (lf 647185) (lf 3211553) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 11275124776) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172896167501956) (lf 778273)) (node (node (lf 47832446984211) (lf 3408215) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550824083) (lf 128657222615126) (lf 12550824083) (lf 12550824083)) (lf 14832771277) (lf 66527500738601)) (node (node (lf 4093911069) (lf 1106053) (lf 4093911069) (lf 4093911069)) (lf 12416622745) (lf 121510330671253) (lf 62129856929839)) (node (node (lf 99517413531813) (lf 15704580202) (lf 99517413531813) (lf 99517413531813)) (lf 12819325087) (lf 104576584816600607743361050) (lf 17114710206))))) (node (node (node (node (node (lf 286725) (lf 8523849841) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 16912449543) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325167) (lf 121510733439179)) (node (node (lf 1695889) (lf 3260711) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 139649252048936) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 1859683)) (node (node (lf 100615985504407) (lf 3359067) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464596172608782372) (lf 125358956118106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1695823) (lf 66527500509225)) (node (node (lf 12684861595) (lf 10200743941) (lf 12684861595) (lf 12684861595)) (lf 12416524441) (lf 990910679573102740) (lf 61030076833871))) (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 14227767313) (lf 100616656707747) (lf 100616656707747)) (lf 104466222612656) (lf 51133398294557)) (node (node (lf 1712273) (lf 3359031) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754527523827993837576) (lf 59930162274341)) (node (node (lf 31338296188937) (lf 3408231) (lf 31338296188937) (lf 31338296188937)) (node (lf 1499191) (lf 16912449638) (lf 1499191) (lf 1499191)) (lf 16040714439) (lf 109412288176132714901618730)) (node (node (lf 10805829787) (lf 14630469637) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 999917878962176150) (lf 111225344864161882050265136))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 16912449553) (lf 97318121824421) (lf 97318121824421)) (lf 15235375299) (lf 1135028616360984732)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 128655343566906) (lf 12819226791) (lf 12819226791)) (lf 12175328513094859710530) (lf 1044961022799544484)) (node (node (lf 7969714099905612644488) (lf 3391859) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530086) (lf 5839151123) (lf 68727060930667)) (node (node (lf 725166411895472272) (lf 139271) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860077) (lf 8120901717) (lf 16712007864))) (node (node (node (lf 1417361) (lf 3473689) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 136349643374616) (lf 58827831877675) (lf 58827831877675)) (lf 117111747289283) (lf 140202699579599)) (node (node (lf 117110136316053) (lf 3359055) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405347) (lf 119860995244116) (lf 3691405347) (lf 3691405347)) (lf 6241755211) (lf 57731273498665)) (node (node (lf 102815008776339) (lf 3391869) (lf 102815008776339) (lf 102815008776339)) (lf 12416639157) (lf 12544200349672429731860) (lf 139104127590605)) (node (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 136903761928345) (lf 14020088513050138345532)))) (node (node (node (node (lf 9518817198302440767492) (lf 1040497) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 999920078253867210)) (node (node (lf 1433759) (lf 3506473) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 7181492323)) (node (node (lf 118209782210711) (lf 3375457) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608667668) (lf 136354072559706) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731147) (lf 136904835670185)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 47834326425623) (lf 69826438291503))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 819750800968704134) (lf 14630469649) (lf 819750800968704134) (lf 819750800968704134)) (lf 103366442483872) (lf 8389369885)) (node (node (lf 5570224147) (lf 3506487) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 12214648886) (lf 7449485359) (lf 7449485359)) (lf 128107668906183) (lf 13134568224772871192612)) (node (node (lf 84628054252200188107194376) (lf 3539303) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772698647) (lf 138554169589866) (lf 31339772698647) (lf 31339772698647)) (lf 7583965263) (lf 130307900334251)) (node (node (lf 10671579287) (lf 835589) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 1777753) (lf 811091))) (node (node (node (lf 110512261243017) (lf 3326223) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 92369177608216) (lf 128105521160359) (lf 128105521160359)) (lf 55530236715075) (lf 8523604059)) (node (node (lf 46732801122323) (lf 3211591) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 139650460008506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410282221763) (lf 57731273252903)) (node (node (lf 1269787) (lf 3539315) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 14698586323) (lf 59930565189709)) (node (node (lf 11208532131) (lf 10200743943) (lf 11208532131) (lf 11208532131)) (lf 12685107357) (lf 8120901705) (lf 136904768684216))) (node (node (node (lf 1679493) (lf 3195163) (lf 1679493) (lf 1679493)) (node (lf 10994520702001000833058) (lf 100066832859176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 1144036915530088606)) (node (node (lf 7822230220957683957892) (lf 3375445) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 14227996756) (lf 12550840499) (lf 12550840499)) (lf 6241755205) (lf 66527500755017)) (node (node (lf 981871590655615122) (lf 3359103) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639145) (lf 121510599237843) (lf 1067481769849749676)) (node (node (lf 55528894308389) (lf 14630469639) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148527) (lf 1117012018962432152) (lf 16980345020)))) (node (node (node (node (lf 1204359) (lf 991345) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 12080021521) (lf 56628003282983) (lf 56628003282983)) (lf 9371806279240076607646) (lf 999919527894007962)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 12080431156) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 7181459491)) (node (node (lf 7896026205551489900678) (lf 3514795) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 99517816152213) (lf 128658162139236) (lf 99517816152213) (lf 99517816152213)) (lf 100949364644900102929465414) (lf 136355079848104)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064422427) (lf 12617996333166656798742) (lf 139654017663150))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 835601) (lf 26940786663433) (lf 26940786663433)) (lf 13356277955) (lf 139103053766861)) (node (node (lf 12013707411) (lf 3440955) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 138550679928886) (lf 7449600047) (lf 7449600047)) (lf 8560262138234951729288) (lf 128108474425509)) (node (node (lf 119307817394327) (lf 3457387) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437260579666835947558) (lf 17046683760) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 114912791199888) (lf 129207851638955)) (node (node (lf 14966579351) (lf 917509) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 48934106603545) (lf 1859795))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 109961363914776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530505183301) (lf 6376054815)) (node (node (lf 46732801187861) (lf 3424585) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686313) (lf 125357748158536) (lf 11879686313) (lf 11879686313)) (lf 129206509461699) (lf 108202919607636519910162470)) (node (node (lf 50031738724379) (lf 3424633) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 14430134467) (lf 68727060930661)) (node (node (lf 11476983971) (lf 12080021511) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 136903762043093) (lf 8389615675))) (node (node (node (lf 918828892453732484) (lf 3440927) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 117659019165736) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 778329)) (node (node (lf 30238650343447) (lf 3490133) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 119861129461846) (lf 12282388643) (lf 12282388643)) (lf 14832738507) (lf 62129454227529)) (node (node (lf 2214830107) (lf 57349) (lf 2214830107) (lf 2214830107)) (lf 136901614297257) (lf 121510599237829) (lf 1957999)) (node (node (lf 99517413499043) (lf 835591) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 104576584825608357357961290) (lf 14093884496544365527102)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 12482723857) (lf 56628540203047) (lf 56628540203047)) (lf 12819308721) (lf 8389369947)) (node (node (lf 663569) (lf 3424565) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 138550545711156) (lf 15906250925) (lf 15906250925)) (lf 1646665) (lf 15772442819)) (node (node (lf 31338296188951) (lf 3457381) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163571348) (lf 139653278580836) (lf 846777897163571348) (lf 846777897163571348)) (lf 13893198023) (lf 109412288176133265261609034)) (node (node (lf 2080595991) (lf 14227767301) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665770) (lf 122610110881943) (lf 62129856946225))) (node (node (node (lf 581639) (lf 3195149) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 917521) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624729795) (lf 1135028616763703500)) (node (node (lf 14161207443) (lf 3277119) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 117660227125306) (lf 16040468655) (lf 16040468655)) (lf 58829979623499) (lf 128108474179749)) (node (node (lf 119307280490633) (lf 3441009) (lf 119307280490633) (lf 119307280490633)) (lf 11437260579116744491030) (lf 5704933443) (lf 1062978719843958954)) (node (node (lf 2214846489) (lf 16912449541) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 66526426882121) (lf 2039929))) (node (node (node (lf 368645) (lf 3277079) (lf 368645) (lf 368645)) (node (lf 8560118009301034107016) (lf 125354526933016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926681079912863791333380) (lf 140202699612375)) (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 136352864600136) (lf 3959857203) (lf 3959857203)) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 10404368998033204142098) (lf 3539321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 8043744303020015894674) (lf 130307900350669)) (node (node (lf 15235113123) (lf 12482723847) (lf 15235113123) (lf 15235113123)) (lf 12685058205) (lf 136903762043033) (lf 8255266907))) (node (node (node (lf 647199) (lf 3277089) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 128654135607336) (lf 129205167055019) (lf 129205167055019)) (lf 1630279) (lf 6241787937)) (node (node (lf 47832447049751) (lf 3424599) (lf 47832447049751) (lf 47832447049751)) (node (lf 6863008549520194945170) (lf 14362214486) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15906513101) (lf 57731139051561)) (node (node (lf 4093878293) (lf 139269) (lf 4093878293) (lf 4093878293)) (lf 16711622837) (lf 990910679573217476) (lf 69826572574823)) (node (node (lf 125905692598437) (lf 917511) (lf 125905692598437) (lf 125905692598437)) (lf 17114325179) (lf 104576584825607806998102042) (lf 17114579134))))) (node (node (node (node (node (lf 548869) (lf 1040509) (lf 548869) (lf 548869)) (node (lf 8412526037914533249156) (lf 16912539772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325151) (lf 122610245066955)) (node (node (lf 1302663) (lf 3375401) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (lf 56630687883331) (lf 6913040483)) (node (node (lf 118208171548823) (lf 3391835) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608782356) (lf 14630568026) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465227) (lf 136904835899593)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 16711622825) (lf 1761367) (lf 61030076833839))) (node (node (node (lf 172037) (lf 3326211) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 14228267092) (lf 100617059377319) (lf 100617059377319)) (lf 104466222612640) (lf 6241820749)) (node (node (lf 1204243) (lf 3408183) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (lf 99135754527527676485877768) (lf 13134568226422340206660)) (node (node (lf 84628054252200188107210772) (lf 3424615) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772796967) (lf 17046683750) (lf 31339772796967) (lf 31339772796967)) (lf 16040845519) (lf 131407546245347)) (node (node (lf 10805829783) (lf 14630821978) (lf 10805829783) (lf 10805829783)) (lf 103916399648939) (lf 972895731106496662) (lf 1007715))) (node (node (node (lf 40134926082057) (lf 3211535) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 16912621692) (lf 101716168335525) (lf 101716168335525)) (lf 8338874188302428700867) (lf 1826911)) (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 12483166266) (lf 16040452263) (lf 16040452263)) (lf 12175328519691929477186) (lf 1062975421309026468)) (node (node (lf 7969822186296669536392) (lf 3424627) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552530070) (lf 6107586627) (lf 62129722712141)) (node (node (lf 1335331) (lf 1187847) (lf 1335331) (lf 1335331)) (lf 11658900734477227884572) (lf 5973385241) (lf 16711876792))) (node (node (node (lf 1679505) (lf 3490073) (lf 1679505) (lf 1679505)) (node (lf 58827026554915) (lf 138548666662936) (lf 58827026554915) (lf 58827026554915)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 117110136348821) (lf 3408207) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405331) (lf 125358553464916) (lf 3691405331) (lf 3691405331)) (lf 7315497035) (lf 66528037642343)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 12544182333624451366932) (lf 139104127590573)) (node (node (lf 55528894275619) (lf 14228185172) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 1117012018962530504) (lf 139104127525053)))) (node (node (node (node (lf 1204357) (lf 8389599345) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 10201735192) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866527) (lf 999920078253867162)) (node (node (lf 1695903) (lf 3522857) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 117659824472116) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 6913024067)) (node (node (lf 6715326495144419672198) (lf 3408225) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740197) (lf 138553095848026) (lf 101716973740197) (lf 101716973740197)) (lf 6375989319) (lf 136355080077512)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 34638710399019) (lf 12617996333166656897094) (lf 140203773485263))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 819750800901554310) (lf 14630920282) (lf 819750800901554310) (lf 819750800901554310)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 82814444134824463330082835) (lf 3522871) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 128655075131446) (lf 3154468903) (lf 3154468903)) (lf 128107668906181) (lf 13134568226422339960868)) (node (node (lf 88520954929301) (lf 3359083) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307680279) (lf 139653681234026) (lf 34638307680279) (lf 34638307680279)) (lf 7583965257) (lf 131407411962059)) (node (node (lf 12819095707) (lf 1089638) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 5973401685) (lf 811059))) (node (node (node (lf 6198790635083801870468) (lf 3358995) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 98966247473176) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 6376087583)) (node (node (lf 29139004497941) (lf 3342663) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 116561655005256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129206375243971) (lf 61029808365607)) (node (node (lf 50029859676187) (lf 3252619) (lf 50029859676187) (lf 50029859676187)) (lf 1515577) (lf 14295916739) (lf 59930565189677)) (node (node (lf 11476967587) (lf 10201653272) (lf 11476967587) (lf 11476967587)) (lf 16980091067) (lf 5973286937) (lf 8523849851))) (node (node (node (lf 1417373) (lf 3277083) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 102265856147496) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 1144036915530023070)) (node (node (lf 7822230220957885309060) (lf 3391829) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 136353669906516) (lf 12148170915) (lf 12148170915)) (lf 7315628109) (lf 66527500754985)) (node (node (lf 981886983952629915) (lf 3383707) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416639129) (lf 119311307530437) (lf 1135037413930401964)) (node (node (lf 55528894341157) (lf 14630838362) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148511) (lf 1117012018828214424) (lf 139104060407996)))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 12080783412) (lf 56628540153895) (lf 56628540153895)) (lf 12819341497) (lf 1810525)) (node (node (lf 139273) (lf 3211569) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 128654940913716) (lf 15906218155) (lf 15906218155)) (lf 927851487757353094) (lf 15772459235)) (node (node (lf 7896026205551422750854) (lf 3375461) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103916265447573) (lf 15301738596) (lf 103916265447573) (lf 103916265447573)) (lf 14027448519) (lf 1925227)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 67624193450011) (lf 12617996332616565440534) (lf 131407344681134))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 1187942) (lf 57727649128487) (lf 57727649128487)) (lf 13624713411) (lf 139103053766813)) (node (node (lf 14161191059) (lf 3522875) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443769480) (lf 130307497681061)) (node (node (lf 101715631349909) (lf 3506539) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437260579666835947542) (lf 138555109113976) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1728595) (lf 1071986469458690250)) (node (node (lf 14966841503) (lf 1089648) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 5973401673) (lf 1859763))) (node (node (node (lf 368657) (lf 3162391) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 116558433779736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042054213) (lf 52232909938767)) (node (node (lf 83417800140907063963435012) (lf 3457353) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 797232803100295312) (lf 13422608456) (lf 797232803100295312) (lf 797232803100295312)) (lf 129207314800843) (lf 13208337187768711561254)) (node (node (lf 50031738740763) (lf 3449251) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 14430134419) (lf 62129722662989)) (node (node (lf 12013854883) (lf 12080701492) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 119311441764505) (lf 8523833451))) (node (node (node (lf 253969) (lf 3473695) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 119858042454056) (lf 129204227498147) (lf 129204227498147)) (lf 8412670170696942895236) (lf 6376071201)) (node (node (lf 47832447000599) (lf 3539285) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 125358687682646) (lf 12282388627) (lf 12282388627)) (lf 15906480331) (lf 62129454227497)) (node (node (lf 1946378261) (lf 1105925) (lf 1946378261) (lf 1946378261)) (lf 136901614297241) (lf 121510599237781) (lf 62129856929895)) (node (node (lf 125905692565667) (lf 1106022) (lf 125905692565667) (lf 125905692565667)) (lf 12819325111) (lf 104576584825608357357961242) (lf 140203773386943)))) (node (node (node (node (lf 1597603) (lf 3227907) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 12483436602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819308705) (lf 6241869853)) (node (node (lf 1187977) (lf 3473717) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 139650057355316) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 15772442787)) (node (node (lf 48930482233367) (lf 3506533) (lf 48930482233367) (lf 48930482233367)) (node (lf 828761849185206420) (lf 15704342630) (lf 828761849185206420) (lf 828761849185206420)) (lf 14966972619) (lf 109412288176133265261609002)) (node (node (lf 4228112411) (lf 14228168788) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550665754) (lf 118211661586583) (lf 7584211025))) (node (node (node (lf 1122439) (lf 3244301) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 1187952) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14161600707) (lf 995415378645057692)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (lf 58829979639883) (lf 130307497435301)) (node (node (lf 119309428007061) (lf 3457393) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091735) (lf 5704933395) (lf 1071985919098699946)) (node (node (lf 10625473221738958618640) (lf 16912523388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33539064504365) (lf 48934106505241) (lf 1693419987324829752))) (node (node (node (lf 630789) (lf 3375385) (lf 630789) (lf 630789)) (node (lf 1400875) (lf 10201382936) (lf 1400875) (lf 1400875)) (lf 112713432342723) (lf 122610245099679)) (node (node (lf 117110136283283) (lf 3244363) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 138551887888456) (lf 3557187619) (lf 3557187619)) (lf 1053962173398221003) (lf 62129454243941)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 1744981) (lf 130307900350637)) (node (node (lf 8338730055520019054755) (lf 12483354682) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16980091061) (lf 136903762026697) (lf 8255266875))) (node (node (node (lf 9961593105864873607174) (lf 3522851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 11275206696) (lf 129205167022243) (lf 129205167022243)) (lf 47833655337027) (lf 761889)) (node (node (lf 84023517546408279781031942) (lf 3473751) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 66528037642313)) (node (node (lf 85837127663781805736280084) (lf 1187845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101716973658265) (lf 990910679573217428) (lf 62129856897103)) (node (node (lf 125906229469349) (lf 1106032) (lf 125906229469349) (lf 125906229469349)) (lf 12819292335) (lf 122610379350227) (lf 140203706269886))))) (node (node (node (node (node (lf 548883) (lf 8523817073) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 17046683655) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309487) (lf 122610245066907)) (node (node (lf 1433735) (lf 3408169) (lf 1433735) (lf 1433735)) (node (lf 4094042157) (lf 102266661453876) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 7181475939)) (node (node (lf 118209782161559) (lf 3440987) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363446580124630417428) (lf 128657491050586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 136904835899561)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 16711622809) (lf 48934106488855) (lf 69826438324271))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 14362001425) (lf 100617059360931) (lf 100617059360931)) (lf 104466222547104) (lf 8389369941)) (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (lf 99135754527527676485861384) (lf 13134568226422340206628)) (node (node (lf 84628054252196339615170568) (lf 3457383) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930791) (lf 15704391786) (lf 34638441930791) (lf 34638441930791)) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 12819112095) (lf 15301640197) (lf 12819112095) (lf 12819112095)) (lf 103916399648923) (lf 999917878962077846) (lf 1007699))) (node (node (node (lf 79791760533807327459983364) (lf 3244303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447402149) (lf 17046683665) (lf 128104447402149) (lf 128104447402149)) (lf 1613893) (lf 6376087639)) (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040583343) (lf 136351925076026) (lf 16040583343) (lf 16040583343)) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 7969822190145161576584) (lf 3473779) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 828762948696850582) (lf 6107586579) (lf 62129722712109)) (node (node (lf 3422871587) (lf 1105937) (lf 3422871587) (lf 3422871587)) (lf 12685107381) (lf 48933972287513) (lf 136904768684216))) (node (node (node (lf 1286277) (lf 3522841) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 139648178307096) (lf 58827831894059) (lf 58827831894059)) (lf 125908377182403) (lf 1144036915530088654)) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840787) (lf 14227914836) (lf 3959840787) (lf 3959840787)) (lf 5436448837) (lf 62129454243913)) (node (node (lf 120409073868947) (lf 3441021) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 12544200348022960848916) (lf 1135037413930598604)) (node (node (lf 29140078370853) (lf 14362001415) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 977398781112287384) (lf 16980476124)))) (node (node (node (node (lf 1335429) (lf 1024121) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 11274616849) (lf 56627600613411) (lf 56627600613411)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 1695919) (lf 3195179) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 119858847760436) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 6913024035)) (node (node (lf 7895918115861830975622) (lf 3440993) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996995749) (lf 139652607492186) (lf 103915996995749) (lf 103915996995749)) (lf 7449731143) (lf 136355080077480)) (node (node (lf 14832345237) (lf 12214255621) (lf 14832345237) (lf 14832345237)) (lf 34638710399003) (lf 12617996333166656897046) (lf 140203773485231))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 15301640209) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3359035) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 12214730806) (lf 4228243495) (lf 4228243495)) (lf 7969930299079227113608) (lf 130307766132963)) (node (node (lf 101715094462613) (lf 3391851) (lf 101715094462613) (lf 101715094462613)) (node (lf 30239992635415) (lf 16643981424) (lf 30239992635415) (lf 30239992635415)) (lf 101553901283135817486237712) (lf 131407411962027)) (node (node (lf 14966579355) (lf 15704342533) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 48934106603593) (lf 679987))) (node (node (node (lf 7379382255801213173892) (lf 3522835) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289417) (lf 100065759117336) (lf 128104984289417) (lf 128104984289417)) (lf 55531042021443) (lf 6376054863)) (node (node (lf 46731190542357) (lf 3375433) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 117661166649416) (lf 11879702701) (lf 11879702701)) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 32437539397651) (lf 3375481) (lf 32437539397651) (lf 32437539397651)) (lf 31339772813353) (lf 14295916691) (lf 68726792478797)) (node (node (lf 12013838499) (lf 11274616839) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 8120901657) (lf 8389615723))) (node (node (node (lf 1679517) (lf 3375389) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 109962437656616) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 1144036915261587614)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 138552693194836) (lf 12148170899) (lf 12148170899)) (lf 14027432139) (lf 57731273269289)) (node (node (lf 981886983952621714) (lf 3408255) (lf 981886983952621714) (lf 981886983952621714)) (lf 16711622839) (lf 119311307530389) (lf 9298226494919463764140)) (node (node (lf 99517145063587) (lf 15301640199) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705591) (lf 1794139) (lf 139104060407996)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 56628003266595) (lf 12214255633) (lf 56628003266595) (lf 56628003266595)) (lf 12819341489) (lf 6241869909)) (node (node (lf 270353) (lf 3375413) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 12080513076) (lf 11879686309) (lf 11879686309)) (lf 963883583378350214) (lf 15369789635)) (node (node (lf 1253401) (lf 3391845) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 136354743648356) (lf 103915996881045) (lf 103915996881045)) (lf 14966989007) (lf 61030211084331)) (node (node (lf 2214846487) (lf 13422362629) (lf 2214846487) (lf 2214846487)) (lf 32439015923739) (lf 122610110882003) (lf 1144045712696787118))) (node (node (node (lf 188423) (lf 3227913) (lf 188423) (lf 188423)) (node (lf 31339370061833) (lf 15704342545) (lf 31339370061833) (lf 31339370061833)) (lf 14161584323) (lf 139103053717709)) (node (node (lf 10403111059) (lf 3178813) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443753096) (lf 130307766132933)) (node (node (lf 119307817394325) (lf 3285391) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437233557518980268054) (lf 139654620758136) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5839167571) (lf 1071986469458690218)) (node (node (lf 8191210140627843104918) (lf 16643981317) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 8120901719) (lf 1728691))) (node (node (node (lf 630801) (lf 3211543) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 117657945423896) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042086981) (lf 69825364451415)) (node (node (lf 83418980840616371454885892) (lf 3490121) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466419) (lf 128656283091016) (lf 1466419) (lf 1466419)) (lf 129207314768067) (lf 13208364209916567142438)) (node (node (lf 50031738707987) (lf 3473785) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136297) (lf 14698569923) (lf 62129722662957)) (node (node (lf 15235080355) (lf 12214255623) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 136903762043081) (lf 8523833435))) (node (node (node (lf 385041) (lf 3178785) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 125355600674856) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 778321)) (node (node (lf 47830836371475) (lf 3359063) (lf 47830836371475) (lf 47830836371475)) (node (lf 12550824099) (lf 14362132566) (lf 12550824099) (lf 12550824099)) (lf 14027432133) (lf 66527500738633)) (node (node (lf 2214830101) (lf 1089543) (lf 2214830101) (lf 2214830101)) (lf 12416622761) (lf 119311307415701) (lf 69826572574827)) (node (node (lf 125906229436579) (lf 15704342535) (lf 125906229436579) (lf 125906229436579)) (lf 12819325103) (lf 104576584825608357357895706) (lf 17114710238)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 13422362641) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819243169) (lf 51133398294605)) (node (node (lf 1319057) (lf 3506485) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 102266795671606) (lf 15906218149) (lf 15906218149)) (lf 40136939708425) (lf 1053967672365564066)) (node (node (lf 31337759301641) (lf 3539301) (lf 31337759301641) (lf 31337759301641)) (node (lf 846776247694688404) (lf 917606) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714443) (lf 109411845445267746617638954)) (node (node (lf 4228112407) (lf 14362001413) (lf 4228112407) (lf 4228112407)) (lf 94905178115550791936065562) (lf 122609976533143) (lf 7584210993))) (node (node (node (lf 1237127) (lf 3260685) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 16643981329) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235342531) (lf 1135028616763703452)) (node (node (lf 14161240211) (lf 3547567) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 125356808634426) (lf 12819226795) (lf 12819226795)) (lf 58829979607107) (lf 1062977070778040516)) (node (node (lf 119307817394313) (lf 3482023) (lf 119307817394313) (lf 119307817394313)) (lf 105015642841239) (lf 6107619411) (lf 1941613)) (node (node (lf 10805829785) (lf 17046683653) (lf 10805829785) (lf 10805829785)) (lf 33539064504349) (lf 66526426882073) (lf 136904835801273))) (node (node (node (lf 9887797121271134814212) (lf 3408153) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 25841543503907) (lf 128653061865496) (lf 25841543503907) (lf 25841543503907)) (lf 117111478853827) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3260747) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 139651399532616) (lf 3557187603) (lf 3557187603)) (lf 1679437) (lf 66527500755045)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 46734814781461) (lf 139104127639757)) (node (node (lf 1351717) (lf 13422362631) (lf 1351717) (lf 1351717)) (lf 16980091053) (lf 119311307448473) (lf 8255135803))) (node (node (node (lf 1302673) (lf 3211559) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 136350717116456) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 663585)) (node (node (lf 100615582834835) (lf 3490135) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339638464533) (lf 138552827412566) (lf 31339638464533) (lf 31339638464533)) (lf 15906480325) (lf 66528037642281)) (node (node (lf 10805813403) (lf 1089553) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 972894631594852500) (lf 62129856897071)) (node (node (lf 125906229502117) (lf 16643981319) (lf 125906229502117) (lf 125906229502117)) (lf 12819292319) (lf 122610379350219) (lf 140203706269886))))))
set_option maxRecDepth 524288 in
private def p2223141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4c11e4c23854e08f25cfcc2305ae1eb416c82e11316264c4d58377078e2e7c4d381fd06312e7e36f8b9e98470ccc4518833129e26ac60b87bc98430dcc3e14c1f86d60d2260ec3bb085530662518996981b1e2c03e48a190622282001cc0d0006261c60c89b718371b6c5f84c199356305e37289b2982b0f7c0394c13880226fc40589b29823009c01287bd12a2303e4b28899060d30360018987023a2f2c4db8bf10e161c1c4cb89a7136626ac605c685180930262b28c07905e23ca602c029004e008c2968c03894e23444148c01922e1aa25ffc029004e008c3548915122e20cc414894111a21ec4251853517fb11ec2d24bfb8aca2fe648d893f11e12fde1838bf591e62fce489889e97e30e143e14bef91a22fb64b288ec97d70dfc3e34be9971e22725f3c99717cb26cc29684a697bb25b44b54bdb92ea00840fe83190f6a0bbc17686c308c2007a5cfc029004e1aa45cf87bc9797204c4d94bc58cb616a2471c6850d51237e4ba8021115f0bd4179801e91032534440400380061b6c15389b7178e263c441c36f0f8521fe377888f132d208e3e186c986f61316183898a854f1bb44d540038006082c08e811b033603bc01380230d9203d44c784c5136e0a9c120888710522264411899305e20dbc1a3482397a214ae5f1898a854f263c105805912f600044b982a7104614ac03e8845103621ac42dc1590fbe056a411c20b131e2f741538bd1131601644bd800112e614ac03e8845103621ac0ac82db10b6220c1cd8589906622ba295c50312fa25d41b7834907fe0ff404844c5823a046c01380230b120a9c36480f5023a046c0cd897b12e6131403e8843102e2f2a262c9ab098a20cc4a787bc898b0a9c0cd805d00b601644bd80050002238c47b89210caa056c434886b10da205c40d88231126215c43f88df059a2f143be84c50a551b26001820b023a046c0cd80ef00b2009c011800112e62f1c4c780fd10aa215c40b881b10d605640ad87df0d9226dc5e8898b17c62264414888717b609025f1c2db17c3009c012830697bf0dbc3e24bdb84162f444c582db10b6220c4198bdb17bb0fa41b7834890b70b240dc885a97b70b240dc88af0736216e1dd836f08551b2601380231356084c5e5858984820e4e444882d07250e6623684b6872f128c180888a8727255c3de4301905e235a135c7590fd1000e105811d0236066c0778027004a0ab4135839707260e6400189ab042a263c42d86db0d921bbc37686cb132e26dc5e8898b0602225c41988f71282223c4cf8bdb0b121ec25edc58d0a6e266c448c5dd0f81223e2eb87c090b7263c0cd826b07260e5c08e811b01de009c01280230482221c4448829105a22644ab885a84db121c2c685110d9d08d63f988fb12aa25c210fc37b0f85000e0cd82ad04d60e641c983970416047408d80ef00b601644bd8003000225cc11a889102b62f1c4c7821f133e14fc4d58883106623dc4a0865500fa211440d888f04da2f6634587b097af265c24184a28cab14fc32a84870b19220e0138025112e253c42dc30113162f443de89b68a0f0d8c5e4421f931e0ab410580ef00b625ec0138025000600044b9858501fa215442b885910b6205c40d881f1046223c423888304da01f410f868b0f062f2c4db8bd113160c0444b8899113e20cc414882f124223444798bd70a0e265a5ebc5d717ae11ec3674bd7805200945e985a5133614d42b24bd58a7215925e9c5490ba21692283c0290046141a5e4c3dd0855224611a82ad041603bc02d897b000625cc434886b10da205c40d8823108a215c43f889100fa09b45e4898b178e263c5e88bcb136d2f461748369068d2f3e1ee89ba979b0f743f44bcb9126016c4bd881305992f2608d8027004a0c0444b883312422f145e3c2151355141e2518507094d2f16001800112e603f410f84870d161e0c367426b80b60164001800102b209ac436893711212f0e16d83c106052f0616c834f042a0c1c36a8bbf912e2ef64b68920977713f40394bb988aa1aa25dbc6850d4d2ed63ed85390f612e962798ba4976715242e985a297631b0c36084ff08e12eae2918baa975f09f439e4bad8d0e1d0438e492d92da24b25d5c2c701212ea626b827d003d2e9e13c83b8974b13d43f34ba384de0ed25d0c6990f712e7e48b8b9d92ca25425cdc0fb01f22d425ccc3330da22e5e4548b95927e249a5c9c51f0fed2e460b3860c971f20b448d4b8d81ea0cd25c5c21506652e260688b878b1e158c5bfcb7f11ed2e1639487e897070ea43dc4b818cc2197c0484b7f906623aa5bec6c50d7e1c1c1004b7b8db61f025aec00b03da2d725bcc63300e52dde1eb8b5696eb1cdc39e82a109ea01ca5b9cb570fd12dc63c7878d01212dbe4228b6d80be20ee40d883a96d71dd43684b69902e032c5b3c81500152d9634d84d70e752d8e34d869d003d2d860698b5f80162d7602f881512ba20e25adc94f16b325b44514b578ec21d7c0394b5589aa197c3054b5385d60f1c1d94b518432086c5a7c00b00fa20644af8844969b211403e4b4b928225b44a74b49887210d439a4b478aa6155400f4b45820e16925a1c4670afd2d06071857e8a57121c327852b0a252cfe2db85cb159d2cf659e8b1716421b745974b3d967a2c443728b14967b1b7c3788b1e96772cec2e185b715c12cee57685ad15f9) (ReplayFast.packedGroup 6 0xcb42d58bde865b267c001898f065e0ca4198832d10d22f2a5f3c30716a6262a434c029004a008c434812b10be218c414882d1132222446a88230db630145f34869804e00942d58c49131630d4607888680b7016c02c800102b221a440b88b7916e0f1261ac5ab186a312e3e08c05804e008c36d870b180931261bd87c49887009c0128bd30f821f1423d86db0e161c141bd89ab130e269c4c586851781300e4b28898865f000c012802318060cac1978c370256217c4318829105a226446a8c4317972f2c4db4c43898a265c6208823804e00944114c418052008c36d8be48d93009c01286c90f8913162eb84c4986f173c61b89b684731f141c282389807000c0a58029004e008c6208c43069a0d541ac8987136e1f0c36d870b0e0e26ac4cb89a7136614b43428c02988f2344622c965122d310e0148025004604ac42e885f106620a445188ed06661ebc16c82e10aca262c4c9899b188626dc4048c2b137d310e2e98c3c988316ac0908c3d187f173c4db4c3d804e008c3e287c106f60e1436d898b130e0b6411e833316b2221261dc91310c930e6234857a986f16ac61b44c5898a1f0261bc7c1098a30d62e6899692a720ac4a94beb92ba21a211cc239135513164d5870b047308544c3411d8e162faa08dc85f1052226401380250f8a2f1c4c3837f0989000e077811b0006047407a823897032e0420083f5137e30be3ec8992970325f44ba8c2f13761f443e987cd1346264c4df82f107721fec1a582bd170130be4be89751826264c3ec87dd0fbe26fc4d789a30ff21fec3c78b8098270bc4617485b80b2000442d4239931e06e46098238986720144dd4c318052008c5b887c30f8a266c36d85dd17b72f6c4cb424786de1f0c4be83dd05d22f4418c842b048e0a5c16a4239931e009c0128023179626dc1b78b47068a0d244c582d7060e2264414888708521f0c1648249047130be1e683b2983320044df4c1187ba0d8c21242398472261a605c2f10689301611e898696e300a40128b7097b7128c24189aa975311bc0394b718a6e15925a3c2e906d20d1242ac89d047a2116416888887e31ec41c9c89712da250208ec1b90336052c077897d12ea01644bd8021000225cc4cf811d10aa0fa41ca899302b221ac40d884510ae03f41c989bf0f9a1f5c3ea83f11376268c4d7807d079a154428183b3076a0be413d8ba9012219743094855823a267c001811b0372052c077897d12ea215443f89bf0fb21f5c3ea8993134626bc1fc83f70aa2024432c88df89aa184a43fc97d12ea0fec2018405132602443ee8663135e2dc43fb4855872626fc3ec87cd132626ec5a983cd13160ecc60282f1131d0e4e5a389a30fbe1f443ed8993137626bc1e683b5170a1fe2153c76500e5047615383e9133e047408d819b01de01640148027004a008c0008973072621544c780fd06de309c42b83451316206c16b87b711be0c1c4358899113e056c414882f11a223cc616899b0ba61f1c2d286db08f6123c60c48558006047408d819b01de0cb44d583e90296016c02c897b004e0094011800110fe26fc1f783f1132605644348817112621544c38b5313160c1c44c8829110e08e440582cc973f265c5ed89a690ff06e4013802500462d1c4d18855130e2e7c4c58307113220a4443887f04792e7e013802306f61f1443f85d3047a266c4468c2d106223d242ac38513661f0c36d870b0e0e265c60589a687270a9c4d589b707d2000c08e811b01de0e4c4c38855131e0dac613834513160b5c5cf48558236047400189b70726261c19689b710aa30425ffc6370fcd21561f48854968f25f44ba85510cb6183430985a9036e1ffc21d84f30a362dc426d485586ee06e421283dd136620444dd478992ca258a153c99f054e26dc001811d0236066c0778059000225cc5ff898f01fa215442b8859102e206c40f889310d6211c0ac878902b51e2e2e987c68f131e244d58987022e016c4bd8027004a008c5a389bf0c9630bc4c582db060e225c44c8833105225ac44387f304721dec3c582cc985f0dbc4ba802105d22f4461382c3045200640e58319063a0f6c0748c1b8ba61f12606c3690f892d1e0dc897506de10041a2834908520bcc15b82288f1326ac4bd8027004a25cc60d89bf0c962d1c4c582db060e225c419896b0fe61e246064b4792fa25d44bd802112e62f44613822504460ffc5a380910a0601f43c587f312d620cc4758c2d13362ecc2e985210b4930b6014802517a9306e1b981b908020d2421482490f852ffe5ff8987135621fc0148027004a008c11e8885110e20cc41488a3124223b419987ad0f5e1b542b2847b1336174c2a485a490ff1b6c43f4bff97fe26aa602c027004a0b64183833316b2225a5ffc38517fe0b5c3d682d905c2262c4c983c718360c643e181fd0e16269c4cb8c0513652ffe014802506662ffc45185d31066266c475867d0ad130ae1fd8b529853245c3688c179052248a5ffc027004a0ccc4518833112e0c1c4c58beb18361c2c3838997134e1a145ff42a78006047408d819b01de01640008973054e263c07e8857103621ac0ac8c171355309e17483630689305e60b898707271bb41c94c17982e0b5c16d898b06ca0d14612c401101226fa60bc36b101226fc200834505d230464c58b9f982e3042153cb9f130e0a9c1c9c0270046)) (q (ReplayFast.packedGroup 6 0x1e1a415c96d1229209e4aa88fa90472dfc2c646c992da23da196c6c90002260c1c088230f861f142f085e31336265c5b888ed10520cb2411c001130616ac40dc3810f891e1e5e3823c8d93267c00089830cff0e04295c5db0f8914165de8914898b212449b88ba872b082c36b439187c61fa21c7c4830d9d08e634a87b8800300045e5405d85d60f1c18c400380fa209c42540018002000c02e834d0472262c1ad8987048f00a401387c310d21b6c38388d11356269c4148685180108e6077800101ea263c02e834d022e2d1c20089bf07fe0ff4174897d100a26ec1ee82470636061c0e14121924225b4467405d800603bc00080f5131e01744c5836f10b2264c16d8027004a0c1c44c889f105220bc46888f31861017600080f5131e03bc001805d06de1f0c36d8023022e009c6138bd105d225ec20083fd041620cc4df8921184a261c11e888b105e235c4b5405d97be263a000c00301de267c000805d0f521e9c0148027004a04842e985d71336265c2b288ed11e620a4417889f060e262c1bd8395071e21fc4c789bf10b230ba090c7a90d92227444f882d105e04844798391133500064cf8003000201760ad85d7132e0d3401480230f861b6c11c898b06b6261c383805d135508e61a687c30db6056c2eb89970ba6266c0148025004608e42b4839791da20a44688be48473185431380fd137501764d989a70a5a017462384a682b70d343e24001933e000c00080ef02b6174c2eb899b132e08e41f48395872223b44798829105e227c1c7898f06de21645a3852b13250e464be8029004e009401085690c2a189c4dd87eb0fce0eec1ee83e107be1cfc4c5807306161d8c2b2889d134e1eac416891b0d550e3e19687c310460dec1c7432d91a2310211cc5d31336175c4cb8029004a008c11c832d0cfe15a447688f3105220bc468889f094e1b6c3e1882306de0dec4c7838f85b2262a196c027004a185431389bb0fd60eec1ee83cd1316264c18582db11360e7441588b2847300a401280230256217c41488ed0ad2185431389bb0fd60eec1ee832c82b7267c00180ef0052009c012802318922f7c4c5898f05b2056c198823913360c1c44c889f105220bc42f888711a223cc0958c4b0ad2265c33d8b7b094d08e65ef898f0052009c0118549188616943e287c1132e11ec1c286db130e0e5c11e415b97be263c11c8c3c82431f0436d85490b4a11ec014802311122354251899717be3014262898e823710cc24a4003800630fa07ec3dd0fd50016418888c800704842d58c4913162f7c4c782d900060cc461a88871052226436440038b56048461b8c3c800303bc0a58005000203d45c0898e80032f2c0ad819b000a216c435881b10ae25cc00080fd133e1ea4001814b004e0094011838f0256046c42f83e9072a20a44c9889917cd0e3e3d387a50052009c012834d06aa0d444c3898b18921f0c2e985d70db61c1c4cd8997134e0cbe5fd8bb882371e9c0148025004604ac42f882911da15944cd85d30f52217441988a302360cca0adc32f187d016e2d587c0800b000c0cd80ef000a03d44c7815b0722016c4db405d8052009c471405b8a0a052c01280230256217c4318829105a2264444838f130e2f5c4c58be300ba264c1dd805b0f0e30625ebc36305d2009c01183470416308a1c7c023004a04ac432882f12b2217c4148899004e0e3c4c58be300ba0c1c4c983bb05ae2f3e1fa83b2871f0dac61387bd080226fc4d58801179e0e3a5cfc401184d0e4600280f5131e000c0ad80ef07220d345ed89bf08022e7c5a383491066262c490835b0f862f5c4c34bdb81de000c00280f5131e056c1c8834d173e20cc4908bdb13160d6c4c38c258f861b6c38587071356265c4d989a709061dec605c6850d9d2f6e07782e917a22d1c1fe87c317ae25d411481cb06320f746194bd78db6082c38587071356265c4d3848317ab1a1436a4b9f869a045c467897b13160d6c4c388690f8525ee46782e917a22d1c60683fd0f861b6c434896b935625d40148023004208a400c81cb06320c741ed80e90bba2f5a434c6db0052008c3858bda903f2dc44cd4391804600940958863105a222446a881f1316017442f88291132009c1b7885913260e44183485987ea302a40fc02900462f441b4820b0f861b6c6028bda8f0f0bc420483b2865b01744c5415b81ea263c2d585bf17be26da02ccc45110d0016001819b01de01640008973065a0c8c07e8857103621ac0ac800502b61e1c282c35f0a091e1e01280230256217c414889917c614164c58c25184d0e3e36d86eb0dbe2e7a0adc5cf000b01640cd800112e60cb419180fd10ae206c435815b02b2267c00180ef0052008c4db800507d20e3c5a3898b10d201741a6835b130e1f0c3e286db0e16174c4cb89b3133614b46168bef094d01760138025004604ac1858c0310bd00164db8059033600044b9832d064603f442b881b10d6056c0ac8859103e211c46d899f000603bc0148027004a21a45ea834d0f8a174c4cd86170a7215a447588ed11e620cc414882f120625ac486889f000a26fc2008b47068a0d244c582d706b60c243e1898707760924211400580ba25ec00289730c9617cc340850500fa130c3c387f2981f0b0c0484bd580520094011812b10be20a444c88ed17c6262c60685d317aa266a434c9b7065f) (ReplayFast.packedGroup 6 0xb9452080a518b2284437c81eb142a078c0f48943122e23b451c8a250e961a1c512853718e216140ef85ab0bd2024c2b180c306f20c72049c6870a6e31c42d589c512fa024c3138629148a017c41c8817102a033c3518319089e0f4c0058a1d05ce15ba067c13d06ce0c7c63a8a18814b316450881eb142a28a43b7837905ca290462f81df122e316450881eb03d2078c1728a290ede31fc5128a0d14821be450a88ed147216ac041806500c2260462980c3062a03a400d80a5016a02c426d874b138a25f404980cf089e002c40a88171072017c31485630a7228b4309865b18b5033e34386a5019e1cfc30a87ec98a728e448b82e51482316450886f903be07ac0f481e314521dbc63f8a25141a285447685ab18f2314c22380cf0c2a03f263cc1eb142a077c3db8c7a98a70b9462c8a1103be07ac514876f18fe285407e85ab18b228440f58a1505ca290437c876f18a628e40ef8687010601fc4e4806500c218f463c85ff09b610ec1ee831f05d22f6c2d44c7f9452284452086f9142a28e434385ab010601942a48c53101e29141ee87eb0ae618bc2ba84dd18f131f630a84470b0131e6508894f1066248463c8c7b87ba0c7a63cc9c913021ed417682ef05d2007c50c844508f628d463bc2150da91dbe1728a410ede317e4078a448edf316450882e514821be40f58a1503c607a448b88ed03be16ac51c89c512fa024c3b78a0d0bb217545108a2508aa1d2c62f80c30ad215943148c698a7614f45af4c5f87ba0c825adc7bd16b60cd23b7cc59142207ac50a81df0ede0f7419085750fd51dbe08b81eb142a077c1ee876e983b0bb4177801e8e971a1c3a584570d491dbe030898106320c8417780e8819f1a1c35285690ac21d2c06742e598b228440f58a1503c607a44a1891711da077c51c86870b560b941bd876f1452175c2ed85d31442283451286fb0d4a1cfc3a4874b148a1f9c30a85690ac2033e29d80ce8edf16ac51c86a3144a177451086fb0edd2e7e451896d10b91dbe51c86870d4a1cfc3a48a450fce18bc2ba8a2d063a14fc63846a38d0e14dc638856501860c72229c74114790b9662c8a1103d628540f181e9128623b40ef8a390d0e16ac4e2897d012601844c08c671452114c51085dd0bc628945068457089e14dc06785630c4e18a4522805f1072205c40a800b014a03a4638831d063e0da41e98a19143a0b942b7c7dd0f61033e4e2897d0126031c0678b5e88a7319c351844718b228440f58a1503c607a44b1894303be1154229844b144a0dec2b7462b866e085451a456f94521a84041807f00ca018c030856f0a6a14fc3158a2d0ede18bc3f5858107a60c4406e81690c22136c22187b88adf1a842f08a390d0e020403f89c900ca018c5cf8c710ede0c7418c856f01ba0f4c0878a1d0fba1ec41708a19068e1ee40eb82288c5727144be80930f4e150c29f800b145a205440b883900be31a4050809f0c5630743f14b9f8bc228e403f89c918e20c742ba80dd021e1f9c52287cf0f622014524805d173e317a63ac3d3143a31ce3ee82e10f6131c616b82eb0f621f7450e4c6f8fce31b64088a4498d72044634ca450c5e1f9a62ccc591469319e2eb85d314421154512481992be20625b7cb6f00f9035e42880d698b3245c0ef8a390d0e1a84041808100ca018c51e876b0f2a1d0436e86a518b231964098a4098b3111c51e808300fe31645108455144a174c408897b148a1fdc3f38c638c5e19a2630c1210941316605180a1013a020c04089c90bae1c2c12a825b09620dcc62c4c278142027c1a98c2698bf28641708a1c98bb03341824c5b9012292262cc22d003a126262bc7730ff1315641c805e98a70d343de4c5198661ef2627c80f148131361fd8426989716ac2eb85e314522834623c537188703442b14c4188aa1a9261fcbfb0d4930f66178a2096cf205c5b34c37929e20cc47b8a35186b120c2c64c27984e2862618cc3112b130ce3788a3c9863301c2b14c2f8dd628d2613c40108513096068830498471ef41a6842a9833115460ac6a5180b2fe42b044418f7211045e386030fcd300613182690bea17cc0a98157097e12ec5af4be7886a13c423b4be58a9618325f1c30706120d3460e4bdb817204325ebc3e118292f2e1b58342978f2e9426c4b9d8fee1fec2028baa970313f42384b7b89fa11da5bccaf50dba2bda5b8cb7114fa29bc3738a7896e32dc438086ef163d2dc656c86e915a9263e56f86fb163525ae45d87630eca25aa4bdca3d101629224b9c9990dde26b24b5c87f00e623ee1f087ea91771f9c3f483df10fd226e1ad80450255223658085d315e122262a886130c1616a405b863502d121fe31a8b7890d710043fd486987ba0c6a431c7b30afd216e5ce87bc90af07bc110c22104ad212e49f88d490630a74039481f91e61aac3c3c82f12390cb61c087c2800326dc000832c872f2fb42b440018002260c3c3815b0db600a401185ab0bc2178c2ed899b132e267c1cb8b708f0f0d343e1432d936e00044c1832d131620c44cf87870052008c3e186db0f8a16ac2f1881f072e265a3c3c027004a0dd41c4898f130e0b641838899113e20a4417888711e61e1c3e0881f8b56178440f48318002260c2ed87c50002260c2ed832d1316009c01283750712263c4c382d9060e226441488870f821e1e01380230db6))) (q (q (ReplayFast.packedGroup 6 0x284400d82d90f82289451480a3013a020c4e4806513022e1c518847703d60c1c44f882f11e6205c2d78c5f14412e1e29b8705144228d42d784831047208c40b48e386f6285429b85b301a2205c47588f1106620b447b891b184628641b98a110f82163451a862b8db611ec051809d0906288438284af1462111c0f588e286c303bc5128a290a6e191430a80a3013e02741b08a150c5629042d8858f170e23dc06180d110662834475894f029215841a684470f7a1b6c25b8c3c8c57289430a864506c228540778a290a6e18ac50685b3171118ae50a809f013a01844c0862b01fe0dd407581488c5703bc5128a290a6e028c04f809d00fe272403289811432045416c801b015e05241a68389142218ac455882f11fe163c2ca85af08f6288425a870508ee12ba1b0c09f013a01fc4e48c5106c229046068113070205221b0c0ef145214dc051809f013a01fc4e485b10b1e23dc41988eb129e15842238361022605241a6837d18b10d862238a290b62314c177801b01fe283462d8c6b14421154518831d03fa28441b08c2698d7028c04e80831392317e24c84ae98b7028c04e834d06ca31663de8a110db61c0c25b8a2098a7027c04e807f1392043c08a8367029131460778a2900fe272406180af022a303452085b1170f14dc5c34c4f80ca01842fe863c98671b244a74c278e061ef2611c0f50b1d02d60308981016a03aa5a5c8eb01ea20cc47b858e9133226418244418fce020c040806308822d2a5f1c0830102018c3fc87f70fd21f9c5a583a1088309fc0ec81db08821cd25a5c08300ca1ce439b85ff088613624e2c4550ac10296052897a88a7202c51e40a58ade024c51c8687014a114c353481f8a6e1582052c0630d4201943b587e7147a245441988f70b56029451285e10c5e2834516853f103d029630a891b105a23c448a883312821efc0528a390d0e1a842d580830102019403180611302157429b85610c7a1154510870b18961e5450a87f718e20c742fe820312fb07443dc49638ee61b3a44cc6c9112d20a62ac8168903f1614041807f18d628b4334864710d6163c07a8a188d571dcc3fb46a386de28621c9c373068d02960498a390d0e16ac06180a5141a226451283930bb6178c5148a210a6e11542b288f1105a246c22986aa8727290451c8093014a283444c8a2501861a8c522813d0d0e16ac1c98a290bb2288437b84551772245c48d8829105a254447885690c2a207c07e8a148727290451c8093014a283444c8a2501861a8c522813d0d0e028404f853710122924215842907f60f742008a1d142a286416d8c7307262f8a44cc0c30d46291409e86870b56178407185df0aea290450a8a210dee207c4a88829122e1a9c432c73f0fcd207e3de8809184e2922351c6870e921a8c51285e1189d1a8e62785ab0d46178c5148a210c4e115440f8816814b02942b7483986fe1f0a40bc5370ac51a8e2d585d318ce289435586270d451dbe4a887bc814b1a8408b80a50edd20563d88b4b0f791dbe03089810fd615d407680e90032006c05a82ef02ed0c2e032806106151a8e5fc8568861715d431e42e789b6184a052ca3905ce1d2452283dd014a29041dd80c3012616ac50a835f06162264414895118a10b9e0528a410776030c0498a390d0e0b9c50a835f06162274416891b18661a9a18ac7cf0fc5029608b80611302029451485d301da03a41888019003602d43508176814b045c3508061130215bc052873f0fce15d407680e90622006400d80b502ef1a7c3dc40a5822e024c51c8687014a1b6c3538915106624840bb8a21146a1b6c24186cf0eea28f20bbc7bf0db602044e480611302177438580ed01d2284451e8a350622006405787750da208a410a8347143102962c286a10146027404189c900ca01844c080a514421774074801b01af11dc24c84b0814b024c51c868701ae1a9c48d882d113a1f0c1dd80c3069a0c541858a14812702945208093070a0dec50881eb1429024e51c81df0d0e024c414892302ee28440f58a150142027c21583dd0adf08c452242e581ea2832118c811147905de050809d04a2096c10586db147a2dac51a40d78dc228d2052c5ab012620a449189510149033e24186d4814b077c51c8c5f014a284434380cf069a3142067c0a1013e0274128825b04161b6c3de842b07ba28546138a49146a1e0436840a58142027c0f586f9142a0f74611409394721a1c48b894312c6316450881eb142a0b9452086f90126033c05283bb062a0d8c1ee83c71432291450e87cf0e9231cc35287e30a6a31f2052cc591422033c0f58a15014a0de450640a585ca29042d580a518b2284437c80cf069a1ef44ac882f10ca253c41988a3012615740f58a1503c6250c0ef8a390d0e27144be86a3063e0b5c1748c71143215042a180f5066e002c2b78231102a04a440b817701ad1a8e62c8a1103d6285406780a505ca29042d586f9069a1ef44a78833114625644178865018615bc07a8363143115be1a685ab0142027c093823106c6286419c83e9084d033e04982e5148202942c28c5914221be40f58a1503be16ac0678a0d06c21ef44a78959106620bc45188650ade0c6419082d705d2030c50c80f5066e08c4093456f98b228440f58a1505ca2904173c3dd18bd033e04f809d00fe2724071831d02820bbc17481148127) (ReplayFast.packedGroup 6 0x175c51085db141a16ac512807f00c226044e4808300ca0b9c26d810d01d222244578a310127319c37080930d52246c49f88f10ad2034450a836907a60c6a629ca2911c6290419e85d71392020c62980d71452154405287b9193a184c64c83ab193625ea64eca2911c6290419e85d71392020c21d849490c32554430433d814a035c51488e3148215bc4bd87c50aa2168c03f89c9010601943fd87f7067a0e1c20a810d17b61fa417387250f71234e4aa88d297431a2c3c08c16915b22fc45648af9302272400f88af17410b9e00d80b705cd1cce39983b8993702943fd4c9980fe018464bc0bd02d122be4c089c9115d32562a885a902120bc4179888909ae007a649c2e90f7132461c1842081af035c5c34c8f8906320e2c686cf10572e5447e40d7991e320c06b80a508a629243e086db0f8a1fec5188a3517920e1450a882b1421323e03080650c81323607781431419320e0308065190619021ccc705014602741cc4c839906322e05287f712f524f649f893c991316d4643c483190b14b42504c8381ae0294040808311c6290461b879919031fa43e284150ff530de0408083186d31f6040808318f931fe2a485a097e723cc5f9830498fb1a543ca485b90b623b263cc741108d31de076833497fb0d445fe4bc98142027c1bd8bc8986f1d643ca4c2f803200742ad4bfd81ea034416c8817066a23565ac88ea908f1a1c353433186621b5a1b0c33517360cca185c84700f9044e1ac835f14320d8450a40d78b5628b404f809d00c2019431e830b0226035c0a085d50bbe17841a68a291442290429f8647185e30dc3de40d7814a28344718a410ba628a429f864701ae25ea172c7bf0851035e2e98a290bba28842d587f70ff61dcc51e852d17fa035c3e18a350906163447e893f11aa249c25286cf008a1a1450887071461035e1f485d3145216ac46b83fb1432287461182e111fe035c1724bfd8bba28843738a3496b703d4514411392f616ac0528c77143a044c2e885d3144229045fe8b5a867f01fc4e4833f17b52d6e61780ef10d628643fd82e107d22d6a5fecbfd10d62862089c86b00fe272408985e1170d31de0528c7587f61fea488c913122131c62578a2098c7027c04e83810bc22f8a172c34d070e0b9419a48d78142027c200882d86de10a2052c56f105a0294041807f18c520b64168a4911ae20145224c6b8d0a31da632c2eb07652ff604f809d069a0d4c1ac8a15141a17545f1c0e30291245e04f809d020e0dd40a348d7814a020c03f862f0cd9228e48b8bb6905b28f403080650cb61904052882d18c9222e3ba88338d161b3a417c3e9066520b62a48083139201844c085d30f8a1f044168a1107121c2c383837f06e620bc2d2811b092a15fc00d80e6905f01fc4e480651302043400d80af08e615fa416c5d30f821b6c3e2834d147a15240308981146a20b451887051892288450a852d06de0e1c50c8a0d042a0b642e68045105e08f40ef888b1066233c638488b946a020c4e488a318d60cdc341868b01de28e42d2875902361b12417c885111620cc41788a311ae0cdc25280ef17f920b651a822f0f821b6c3e28a3d0d421c444168c49142a07ac5f187f910571a141a6836f082a28643f4821505b21cfc635882b18b12f8e50a834d0142027c3fa836f084e28641dd82d90605258e1dd873f0fd120b636d882d18922852490c3e90ff120b644e882d1236225c41989210d0a028c04e81eb18b21aa439f8741088e28e42578be308f6258a638c4a7094a111c23d857f0b4a02bc0734c5f8186317a635c8a312420ccc36883e918ad317e223857e98b731443dc4c5983d62eda629c43f0929313e41588a2814b019403080a512f6196c31e472f8e5e0ee2618c0d1060d305e10a86d0924b08543d886d1182e250a47bc971114f255445346a392e217264aa89248a0f07ac1818be9177111062e480d118621ef21b0c0a1013e141a052c08300fe19bc03280610c8601fc04186690bfe0d846278645014a2e1c5128a290b5a14dc30a809f013a01fc4e4806113021a8c47b801905da0bcc0758a15143204540a08a0d0882179a47bc7c30f6a28a42d685370c2a27244c088f7146228d46138a210956178c2568445141a314c00f48f78db61ed451480a1013e020c4e4806313021c1451a8497144228f4241852d0b1a23dc41988cf0942111c222801f08560bbc3f28b7c8d470e1c3514c4b80c626040e782008d47289451485ad141a179c351837b14291a8e29b8c4b11d620cc47b8c230d45314e29b82ef05ea285450c84419696312a076c8ff01af244c45540a5989e1ee4341807f010619a430089c9130228d405286970d321a5400f8a39170e28a4512853700fe2724030898101ae0e1c1bd836f022603b406040d78142027c214842b0f860fa420083fb07ba1c1c50c8a1d142a284410a834f05b631cc199894312ca2292052ca35144a28a42d683610c8a1854050809f1462309c51080d711c6290405287bf085210ac3fa83fb0fca1102628c01900361a7a61ec8f912ca250a052c6db0149309e29b848308aa16345bf856081af028c04e80d7171310fc21c84b081af028c04e8083139201944c080d686c30d845c3ca4111c7204c51e43618f8a0d845148a250c8a185404f809d00c226041a6837b142a238c506814306ea0e2406180eb1432)) (q (ReplayFast.packedGroup 6 0x275400f4941939a007a49bc9f5003d244e4f8801e9213274400f490593ba007a481c9ed003d23fe4e4801e91cb271c00f4087810e007a042c085003d010e021801e8083010400f403d807a007a019c033003d22f64ba801e8113022400f403f807e007a02fc8bd00bd002e45e800a80fb24dc03e4825926e2092410c937104120764a6881c906f253441b48db92be236a429c95f10a521be4aa886e9183259465148bf92ca2412458c9651161213e4b6884e907f25b441f48b592da240a0e4c8bf039102b645f80ac90fb22fc45a4867917e219a218c913086121d6489890890e7244c47f47b192961ec2438c9490f6121be4a287b0909f25043d8484d928e1ec2289c8e50a2510c64608430839321f40e441a190ea0682424c873034105f6437817c908321c40be40ad909e02b241fc84d015901f6424807c80bf210402f483d907a017a412c83f00bd002e412800a90432084005481d903a002a5d7c69d175d30063ee8c00976b1a1c5da4247870a091a1f9c77b07e5141e37d850691e71a144794c198dc230625cdc03717352d4601c8b50817f02f405f444186be11025cec043173933361c48ccc99f71c1c5f84ccf8712333a653c36d194d31663718c58859b026416641bd812e06f210ec0390439122601d8488891700ec245445b8052116a22cc02908b1011e01180468a5f026c29740498046012206ac02501a933e61bd805c998f0ddc66349178bb6245a08dc04302352e060188b8096f700c45bd4bdb807e2f6a24cc0430931125e0218496892b010c24a4475806211d2028c03d00a114ce051853281cf00b407340e9805a03a2075c02d01d50b5605082d4809b00f4026404f807a013a0e1c09f03852eae0218baa821b00fc086410f807e043a088c03f022108ae020822a822b00fc08a4471806211c2104c02f041108b6020822c845301041144477806211da239c03108e511e60188478840f00bc1034203805e080a102c02f0409080601782009983027c660492789e2249a5f3c03117cd33de38387c68b7f16fc6114cf58096051a679c4d50c1533c626a873a97b314c4257494392ca250c5ec4cdb99b60fec677ccbd15e133b61a88b8c927f337c5774933927e24ca675c04b029124be4b2892e99d305fc2124ce7830a0eca421c84300f9336e66d8aed10262baa672c2950501316e2418c5a9067120c41942b385660ac41994ce38f561a92670c61b15c5337e4028af099b70e14575899d144a336c44a4cdd85b203d41a8833701da164a66dc3cd0fd21fac2118425053614040c58072912b2044577483b8d0a2b9240cc81900150b2e165805f1076225266cc0c3060923164af88c499af0f343f44cd58e161f0a669c74115d133363858ccc99a3012c0a04ccf8096178c0a34ccd8bc61f1a3bec2910761131610c868f0da10fce3be877f00fa13141f94ccb84fa0ec2664c48f0b49331e0fe805c998b196c3ff4cc38aa21ee2660c1a302fe070a62dcc5b0d9d32fe38387c2997b202c57547c98e16175c3e44cbb849210a265cc53f15c5316e3d5859096eb11ac35f495d81de0d223b4c3b90762060c5ba47678ece01c43b440bf817e316a464c95d119132de037806d0ed532d62a5862f0fd62f94659c60b0542060c5d28072996306c40da8bb2995f03d42de8590995b18e431b8072995716b440f4ca9863a0c640c680e8994f0ffc081834497632ec4652c0310d8530663428c18982b14e42e08c149947250c3d84ca18d162e6264fc1f10d81303e0208c0e993b100c3fc4c9b805a00c42bf49c58b8214e44e24c9983d611543154c9588221fea646c2db05b22a7a645c5490ba615f25dac455176a1a945c7894699030f343f54c73882231c633287fa96c707ac5b18c5898a728040484c3d8d0a1a1c58e4c37830618425fecc73187a308a421c95d10852d8e5f48302924f10d426d48f38d9e141435248ef8f6230f42c648ed805a00c42c048a3814a2e1a444c96511451e1e16d83028c5715845fc86a881af10241a540a5947a28d45fe8b630126035c2b7862f014a18543158bc9142918ae51886dd0d0a289429b85ad013e027403f8061130201943158a490ff622243c388ef0d9e248c4938965127e23b447e85630b22030c0688c8c8f0f11dc5f3801b0872155c30987b9075605a2315c6dd0d0a14dc2d680a3013a19443bd8c271442320c23d88ef096a111c3858561142223cc3c3862a983b20ac2c64bfd92f62d8c2b780a50fee30dc6404b63947a024c06b856f0c5e289429b85ad146a029430a897b0ff622241f48bc911ae0fec50a8a19143a0b6c5fe8a0d0bc60e1c51087c30a5a120c48d86e714621c1c5088215069e1b5c5cb833292371b7422a84a117de158248cc9670fc523be051809d08f6120c63848af8dba1a92444c7730ef61fdc524472d9302272460e43998bba0e62221c95511dd0cfe5fc86a4867b0bc43dc42e792aa2462049c9c9130201fc05280d7145215bc4718a410aa2024c3dc8c530b520cf42ed8bdb192a0cfc04080830f2a1ffc4bd4093945202944718a4101ae154462985a9067a175c51085db141a16ac2b7862f144a01fc03089811392020c03286150d061ed451a872d05ce22bc08680e90d2e110c518809311111cb605280d71452154462985a9130227245b180b70c261cb464548af8aa216a451a87b50d06) (q (ReplayFast.packedGroup 6 0x1a1c58b4e0d85e6382e34e87b89c13054c2fa4e07835e184203ec1bd00fa21ea702c2270685380e0c080b101cd38060c085809ad300ec01a8d6913bd37fe3ac87ec9bfb36945a64dfb8876146c24a4df98eb21b1262ec2db077e31726fbcb950dad35f61708d7c9beb28540098017002a2512670c62719c1270e08383448017130c470805f1386002a0ccc19f033204a26f9c015121137c600a894c9a371c5468d4def913e30ec0934ded88da15ea6f5c7871b2237a60f08b5e9bcf119c2bd4de58aa2176c6cc4de38a7a032c2b14de1972a2132283c6850a0d377e3e287050bcd3776287858c889b210c2268b4c996b18bc3f387eb0a9632d46594ddb8c2a0eec3f54dd9952e1dec5494dd78fd61fa43b2887e89471154251444d98aa113440c4dc98ca236d233dc89f1876301c44e884b171e03442e2804508aa372444d867b094d375634a86c09ba7210c5a6830b103a31546d2844c9ba3074c13f4dcf91f62d5c45d4dbf8bc636fa6e6c5371601372e42789150d4d35c62ed8d708483025404c82409b93115437d85610f562ee2155c2ab056208ea226c53b089a158248bca19141a245c5144dc78bc62f7a6e2caf90a56297a6e1c38706de293a6dec7e90fce36f41ef8615113e21fc603800d001e00444d0899106de1f142d585db0bae26144a380d11b8311542b44dbf8e0a1f0247dc63511f536f63f487e707760f7c052830510fe36ee0688db9934214ac4c24db794b62bd4295c3870a5536d629b858e9b6714dc4374db185b60efc06983049b5f06a42134dad802e004c0204da9808a129a356c1eb0d5932d61f08bd7174a13fc3088da90b0132ce3f587e71966183261bc62f0fd61f9c150854b11da32d461b87590ec601cc0c1818d0c2216046d5c51d124d30de31787eb0fce0a842a588ed196a30dc0c68073174a18446d4c0b11a3930de150854b0c5e23b42be85810bba13fc2398073086a30da6d3c68f169d3696314862516d9364616d8d908abf0c1c3d5855f0d5131a60f081e718d1368e5f4830697ef03445fb8c438b8a310a6d0c5471039367e2e987c09b3b28cc4f98b6e9b3707ac62fcc4518061aa462f83069b33041c2d14d978d2215144604d958426083c5a74d938d861afc14f82009b230ef40f383029b171d646c58cad0fcd363e2a3854502aa2d3a6c6c36f1541362e3b286950fd20a7414986c50e6e1cec233851f178d3626459890718020e6a6c3c3bd18a9361634a87590fce1fa435f84fd1b07064431e4d818b5a16d45664d7f870e1f2a6bec3ef066935ee6118aae9af31a2c5904d778a9a119c2224d7596261a2c5884d73937229046b38b289ae30dd43e24d6f82ae2d7a6b6c5e11ab935ae0dc84289ad314b42524d679aae18e431b8b5717ae1fa26b2caf50c8e2c0a516ca2d002e004c00a89029ac7116c00588c69ac322b41994d5f8d0a2a4a6aec3870f89356e45a892d18021c720cbc197015205cc0ac4d598fb21f7c5874d578fce1fac1f08b569aab0bcc1144d53974a111427f84fd0fcd219630a88649aa3189422b85609a9f1a145734d4d8d0a23026a5ca8f0c8e2a326a4cae30c8e2b826a3c685160935166a2835706ba2a126a2ca6906a629aa6a1c7d90fae2af26a0cd410c9619445794d419602191c5874d3f85c20cca138c2710e7134f63318665002d145e28b852109691da613e87689a7703941ed831a9a7303d42c94d378352070a69ac46f0d8934ce16082c503b934c6047851d1a5f1cf44e4827e9a5b1f4c3e78ac29a57148428e84449a53010c01f85a49a4f20445304d258a421262691c7d10f9e2c1a690c61b160d347e3ba871a9a3b06bc0b44d1b987a1d243524d059a0a2c9c3a48b14994b00bc6524d198a5a01142524c6b96362a0c5928c6b1569345e045866e9a2b00bc016831c8cd71a7417687b88ccf19ac04686669a270224042866e9a231f4c3e68aca9a1f153434d87b89a1b06cc08747a98f4e1ea42c780ed066d282623484ae93fb28244fe4d0b83660452684c6f50dfe2c5a683c31b06420bb41014051813a0142682c7430ea62c4a681c00d001e0bea680c61b160533fe52c80f5154d33f634d869d003d328e2bf818f0af5309e177854f0f71304e084834496c71f443e98abc941316dc2e78a56940b16dc4b64a018c36240a4f0c01905de27824fecafd0b72298a4fcc2fb007e01041a449f580de05a24f8c02f005a0c824f6c8c10daa162e2c58336938f07344e349e983d62f0a4f2c6dd14f1278606e89dd863a0c6c14e820293b311cc2bd49d589ae11124e8c5dd139b1c143e349c98e6a0a5439e49c7852208024dec1e9176d26963718b6292f316bc613401f936a007a4b6c9a112d925964ce896492bf26444af4955937a25524a6c9b91299252e4e0894a929326c44a449479332251a4a2c98d128925064c28940926f26b449b49139352244a484c989121124164ca890492072694481497587ea304a048c981012123fe4c088fe91cb25fc472403d805600f2019c977006522f601088bc80a300ac028404d80560132027c02b009d011e04a8046809302540244047806a011a024c035009102464bc8090802f005c0484015802a0242009c0130121007e4fe801e92db27a400f496593ca007a4afc9d9003d2556502801e929b280400f494b9412007a4a4c9f9003d251e4f0801e928b) (ReplayFast.packedGroup 6 0xe5474f899d0b0a36e42e380d10022003c00683091352007c49b8eaf12aa1ed4017806b1c4e1d644d887750d161c1c48486db1c26264475082150fd61b4430a83971245384e6dd8999072a3a7c4ce85851b72171c0688011001e003418489a90e0e24246de801f0db60b5c4bf897700420bc44ca852d1b5223445f68c030aca15a41838db11c2536f61ad8db8861336ec4cc86db001a003c0088eaf12aa0e5474f899d0b0a0b5c4bf8977004211546dc80d10b8e36f41a8895f003e24dc3428ebd0c2a18a431287e70fd61cfc1dd86a5123a247c60388a10aca0c2429e853b16b93af629685c70ad223c45f6884b121a129c09186811016191443589c09b7b36ec4cc83951d3e26742c28db90b8e034422a86db001a003c0088eaf12aa0b5c4c0806700d63aec49b86850d4a1cfc3f387e90c7a3a841918dbc9c8711545dc83070f56390a75dc2d7123a247c60388a1060a376c2b44eb98bb63aae1c487c49b77003400780111d5e25541ca85d70e0a1c2c3e289a9121224dc0f58dbb123e316439f87e906de3a826ddc34d072a3a7c4ce858505ae22846dd83069d4f1fe433286630806024274ec5db1afd392e72581269c33120c44548998a6e16cc068889918450e561ca88ed91da2702681c4b31c3212da476c011001e003475343959342003400780111d5e255475e88ed0c2a0e5417582f1128a26446818e9d133a3aa41c389849d3b340c1a689a1072a0bc44c888ed001a003c0088eaf12aa3af416b87b70f6a18bc64d85dd0bc2240c2d587bf1332250429f8ca501ea308c4d48901115a0cd41f487f90ee624dc24186850dc2320a681c9a1072a0bc44c888ed001a003c0088eaf12aa3aec17589451d7a0b5c3e187c50db616ac49b8d030c5e17742f089031332250429f8483186a0d4407a8cdd120208544568989066a32fc1f489a90ff21a143b98c829a07019c035863d0cbe1984300809108161fe41e682c107690e56006800f00223abc4aa8eb90ff21dcc4d088ed1d763af416b87b700ce01ac49b8eab0cc206cc481863d0a7e326c2ee85ab0bc226644a08c35120222b41ca89911a063a7407a834d06fe0cdc75fc21512110e562d58999186a23f45ca84831d7e1f0c1a486db07293afe4cc84830b561ed4008800f001a0dcc3df8909194a25cc4d4868519053aae4d08011001a003c49b88ed1d5e255475d8d251d721fe429289951d7a0b5c018802b00d60244334878f058a18bc29989b1133a1f7434585370b5a3aac46088ef11f2120c6da894701de12c425787bf06913ae6006800f00223abc75c89549d7b191432889c11d771fec75cc3fb08023aae6818ea11d553ade3a9801e9d6b200c00f4eb38e161f1a758c457089e2d7a476c00d001e004447689551d5f0044007800d1d5b204400f4eab86f627c2754c5ad0a6e308c5bf8c4291db003c006801111da2704753c80b003d3a963458c829d47147430848ed8f6e23b4751886b06de10044418bdf0ff214947528ea7020604cc04882bb08513a9e016802b0692050416281bf01213a961b7806900ce00346868d370bce0d24214870b058a0b52751c7eb1d43003c00683dd079a0bea74fc7b70ba6326a74ecd0307ba27c274dc9810022003c00680f5066a22ac4398c231b6a14fc4b28c3712053a6624a85a8908f07b44234e978eba1d6c0394e95842a1a3419b80f910393a4e071831a9d231644747c82b0da93a3624186ef008a1b54745c12109493a2621e851509313a1e2428487169d3a161f183e500e52eee3f487e707c60f945dd48318fd21f9c360819110613a0e45687b09d0330dc31787eb0fce0f541eb84ff00e539fe29c8e7d8c2e310a73dc5370b6603445f985649cf316e43278d389cef248c3684e758b66311a739c3b305260ee2738c2d90dba1a1462c8215122a2ef45ac86d1066e0ccc0cf83f2985308546144e6f98ca0edc15f8ce49ca707f43604e418d061ecc72986a498f31a1c7208c789cdb1a9c3d683029cd710241d8445989c21162734c4550a72399e72086a496bb07945ae4e6586d20d0a731cb9d0b4139861e0862117eb0c145fa856280bb0de402e4e5f83560432157c335055e0cda23ec54108fa164272ec0c505be0c125d4c57d0afe06445d44e5b8e12012c2594b6b8d162daa697c7b51a5d396600a8017007d395e2d285210235395634289ac9ca7111c2bd4e51813602542538a1e9c9f14e42fa4e4d815e039a6f7c6f114ed0006012802300022f846f789829c97219c4804e49980e21c2723c4a9086611ca722c6f518f307ac63c4e4397ea1592720cb8f109938fe01a803913de07ac11e42a78ec60a9a120c24103d628ba71ec03b006e1642023c835008d2da616d8d911b620c1c5b48c549c77187c2b04e398dda2c7a71bc5b509061b3c3d5858c9c0b0bcc7024e3588da1afa719c2151a7d083e347820f0da138c621a8e2f89e211ca431c5dd0e0a11b443186c2906f20dc41e4e219c421282716c47d1c4538ae2a485d10af50aa6154823e939b178c4e64e2989e21842713c6c10d8a1c142384c2586b63092712caaf14c22c246f28afa9c4715042c64e218d92233a6cec9ab1b39387e29b858c9c3b232c2444e1b86b631746c88b6c9c3314542994e179a3a1842703ce070c15385636289c70e75384e3128c689c23156417a87b89c1318747044e0f9652))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae016802b083210540a04067801e00340088c7b128a0b6475389a10c8a019c03587f907d20fec20184050122197c36589851ada26c431e84190fd51b2e2dc8e9a8b7f26442c880311242003c006801118f6251416c864502f21ee43fc868307f6100c20289950122198c32f89a1120628143ef853f0f62230447788ad12a20ccc3de86cb1359164601887f6882f203400f43958a72227a157c0fb0b1d00c64c88031082e0abc4c68011001e0034431894d0022003c0068c7b07290abe008800f001a00c420282af18e225b2157c011001e00344c88031082e218c4a682af136a1b944d642af801e00440068863129a1614502835305b210140ca877312fe25dc033802100d61ef44a88957129e2fb45ca8b590d920abc4ce85910b7e185431e84411bc619844c281bf126e131441a889d036d20d626281bf032a25fc4bb802d005600440078021001a06ac0b28141132a0e0c48482150dae34fc1f58e868b7f003c008800d0b0a28143de894f011a05e440789550fce1fac1e689950b7e20d448187df109e1a0c3dc48358cc2182a2dfc01100d61c9c26d4591880a0044006855b0cc21fea157c011001e0034431894d06a6161450287bd129e1b240ca8773005a00ac2c8854b1206191c2df858f130a03bc0df82af028516463b98c9b055f26b4008800f001a25341a98585140a1ef44a786c912ae2e544bf8021098a0abc4c285df133238dc241864f0b221b3c36b868d17350abe4ac8c3b129e1b245ac800f002200344a68585140a0d4c16c897f12ee008408b80f5184617ac15783370b22193c24d82151d0e210c06288350092049a44ec0ef055e3a1c2c84863880a0044007800d0ff6191433281b3035226844d889410b72308c47e8901172a22b407a877300560044007800d005e218c4a282d906a20cdc105889d131233ec1c28257126e26a436d870b1caa1b3c241899893e31bd463c49b1805a00ac1c38140913f0344730486382f200b40178ea0882f00c420b849d880a1fea20bc011001e003433086651d3d00c64c884170582100c3c782bb058a12740188011001a003c49b801f132226c434589810a6a00b4008800f001a00bc67d87fb1212227c10a89651936218c6b685ab0ba626644a089a10a5a3a32018c9b113e2386c008800d001e24dc00f802b005e384c01886af04aa24245ccc6e91b7100c64f88e1b002200340078937003e00c40178b990d8d384e008800d001e24dc4d889f11c36007c0188011001e003401786c317331b6c70986db0d1634546dc88c11312254438487bd0b9626624c0c813129912764c8841705820b14008878f1362003c34f898113e2386c3b9849c93e305e4008800f001a1f3c3ee89551d76241224ec9a9002200340078937003e2644409849d137126060bc85350f71227e008800f001a14e429b89f0882f2644034800f01221494291851f0a321e3411682811cc62604008800f001a007c49b889f13621dcc0bc806900d6386c20b876d1d7626543ee8b98913f00c40158011001e003436d86e7113d2e66008800d001e24dc34587fb0ee60044007800d07d22e644c48cfb129a34543d888c1115a248c4a883350d9e1ef407785870b56169c4b64b99842a3abc5cc4ebb87f60f341d84c7b82f200b40178c7a9a2b05e41a683531a293abe0bc834d069e345668a898c882f1a2c018802b0022003c006802f0d8e1b6c75789550fd20f341ee87fb132a25141f48417082a09444848215069e1b445cb8d3e9d5f1b6c008800f001a1f3c4068e13937233ec7094ea186f60c7270dc011001e00341708e1b07f624124c0c067001a260274fc9030a7e2682731c0910f1a26c4007822d0022003449b801f0a3e148c29287731322019c4d48e6313723a7c4c0c7fb13020fec0b44e9f8ff60fec4ca82e10fba12763a086dd0d1600ac0178db910de230473389891276248c1c286cf04ae1c2c1288999059212743d14e638022003c0068dba9c3705e4008800f001a0b8416c8905131a0f1c1d849818a6a2604008800f001a184c481853f0a7225b44b28e630b5217540864e139b7224220bcc00f002200340bc8dbd929a36ee409801e9b731dd434589248b630aec16a44e98b62205a273c4e709d2207a6d8c5d90b4532961c18d3698d30e9413f49f192da196c4814973844a0ff41a4489f8962251a44ec215135919ee0da81af07690e56407895482f305e44c6839513e20044007800d003e0f741cbc81112a90e560bc837b13190c260f5867b060d05e61ca81790f820044006800f0bb625043e18e9f133a1ed465289a90b56175c1a680d11d5e25544cc84551d760c241c289888613266416b81eb12e6390a0bcc3950b0a0044007800d061226a438389091b7a007c49b8eaf12aa1ed4017806b1d3e389c3ac89b10eea1a2c39f8dbb13321b6c4ce82d712fe25dc0108db901a2171c0228397089211440bc82f1132a1f74296889f113a23ac47888f5125a212c43388a10e3a129444d8e1b04ce12040dd8b4c913f0b5c30a87eb07760c1444f8c3b0cfa226a44ec0450b8e03444bf89770042158c6f18c69113a227c4258b9518761294368889b090206ec6ca4c6992fe25dc01083071b6231a20bcc5c701a20b5c4bf89770042264475082150fd61b4430a892312522fb46018c3b0ac60c14183889b02f231a21cbcdbb1332) (ReplayFast.packedGroup 6 0x11da76dc2d9066d2f2e2008bca839f073c1034ed98b0615f42a6847299db0b646764ed79ada312407349d98036153c4ec4ed58036039a48bc35b122d3b4e34286d09ccb0ba47324dc98b5a3722768c22d04a13b3e3cc87369d9b027c04e80610292051c05780ea9aab0d146aa83489bbb155c3dc45118a2237725c8c55917213b2e0fb831e9d93135c3054ec78d4a1a1451a4ec58dce1a2c7194ec3863a02bc5af4ec1887e12623a4c7490d4d3afe3da836b0689323e2dd8c8e9d7b14dc6474eaf887211da620c6f318813a9e0b386109d4710e42394c4d8142027c6264c7d98fa1a545188231148a238c52080a50fce28d4392869d0e7e1fac1dd80a1013a020403f8063010625ec3fc8bc911ae0f3420a8df5040e28641168c8d04a22844750c34f134931f64bd806300ca08c452288e3148202943f3876b0d5e1f0c63e8e9f8fd610543fc4e9b8dce38ca74bc42907f60f9a744c0bb01721ee2742c149028e02bc08a4e8181c615f273bc363063539c61f08b4a9cc71d0438d458b8f5e162a717cb491c5d024604883469cc3006c0744e5584fa1cea1e8c31d0632063472a43cf879e0f440394e5985da1a6418e83190d821b0c0c684ff1cab0a840394e4385ee0be44af4e378bce01342584e338b7a323a620c7411881386e2a48e1a9c471a643624e1b8ba615ea709c5590aae257a6fcc501032201ca6d0c5451b4137a61ea87e89baf2d2c1f287ea9b9f099c3914dc18cca12726adc7db1ab536e650c80150026005c4af4dad8a963a8c5f24d8b941a005400b80131281004616c8010930b1edc4c24d67896e3a242594d57831a039a694ca89152e2a343738483190634563ba8a949a27342c1998335042a03d452e4d0b95ee38cc55d4a15895a2e02302c20b0e0e28c451a86850f7e1b6c05280a1013e020403f806300c2020c03287710ed61fac30287730e4e1c945e488d7079a10a450a822d143a32343fa801903aa1b440b487b91246183c29a8a2d196b1f7c460460580c60194383876b0102020c3fb87f9080208b400e81d50d3a074c39e86050f7130fe22a8c3e9967028404e82550f7e09425ddc42d1c4500360068bba995b00347404ca9801a3a1264dc00d1cb10a9e00682a698f7003474b4b73801a2dca63cc00d1acd20c60068830975300345d44c71801a32ca634c00d1bad311e0068dce9177003445d4bfb801a36b25f9c00d19692f5e0068d56978f00346c54769801a1da2043c00d010d2e7e0068d12810b0034042403f801a00fa4fcc00d13f102260068088808300340204b7d801a34a2021c00d00852dde0068cac96bf0034654496b801a25aa5aec00d17ad21fe006887e96af00345be4073801a01ca5a5c00d16ad28060068b76938306440c283b4937b0d3c73849b989ea136a4d8c00d0f6e26c24dac29318d126c62e98d289303060c0b4428385060a8a481c29104fd23fe00683dd010e260447f837705aa0a6c3f448ff801a26041ee808711fe03f43f489030536140416a80730ed6063c0fe8320935b14043f4498187ba1fac00683dd135a10ac47f89b116e6007c04287e9054e14043b5829f0642070c09b8c49130126b64d6801e9363007c1ee89a9085626b61bd898093530f740c587ea9343061c213499d8316070a4ccc18502d5240e6de800d11fe2d5c1f2801f0eb2244c3af87610e7e010401f8043010e00f40448bd112be1fac31c887f031e259423b853312062f1c29c899505ae0bac69789050ee61f7c49b86850dba39a44608947124612c4368870b1d7d265618d831f06fe080a144c457089e2d720f1c68503d2078c155828883c72edc4de81e2851336545a6823b05122db2155c21305561b420f4c1e903c7078c5af4991801a010401f82d705b20b6c4af80d71209049607a8124812322741a2402d81a200b2006c9b5001a204c40589b913820dbc048402d8df611545fd802c931b120c0bcc53f0c8e1632048c00d02f21004435809103660d124c4c2b7085102460068179080221ac1a187f9058a02424c2c343068e0ffc087402d83d600b43d68bb892ff1e343fb49778a7e191c2c740918a4a0242490c627103d246630585250e6923b63c688b98cbe1ffa44fc397003d227616182288c0b181426c486388021fe241ac6951bf120963e789428d9716cc6114657819602b22dfc27b08160ee22c8c1e71bd115ae3ed868b10e1130606885b317e6311a1e2c5c71b810c2629c85b3188e195c5a5406981a20c22033c127173e0cda018c2151ced00be10a848319b900b60f586fb1c8500ae2a5858080430f1441288b880231a14477400d801a23b2007c145037e0452006c99102f201a40168011001e003401780310b2200ac4aa806707d20fec201840504fe0244010898d063a105418f4021801a0044007865f1206198c4d0853f140214744ca87d305c219141e08021129234c439c86830e7e21bc48c402185c225fc4bb80211b1221bc34589ac883b10bc260406b915a0cda033c0310ff100ae01887f90b2200340188ea71a1626440338d151372003c0088c7b128a0d444c289b11d5e26241a6802b005e100c116841f04a1019e4c880310b223a9c4d0800d1a161914008800f18f6251416c8067129a16fc29a87f907d2100c20280910cbe156c502806b128203d463b8c2280d700b4015806b0fd615ac0a2841d0285)) (q (ReplayFast.packedGroup 6 0x286603087fb14321fda620c6f308aa17046424c138dc21b7456c4c0f80c2004c64d4bab8d0a2eaa5fdc685115d2f2654b8d1515252eae36786e30dba29f25b0c10101d6052229dc53b03ca2d825c3c7db16bf37844454b5b844a0d0a524cc2314c9291629b85ad11de1ec42438485115a0d82520c1b3108d28f62078a349473198c4bf4a358f1e1fe2518c5ad0a6e1b7424184550a5a388461a4a29858e1e52512c061002a005c00989549443126450ec4b3096a13dc23b4a1983622eaa508c1eb17ed2266025825a908f0b14050c061014101a61ad80688f270b6444c474d8e9a211a3c8c2f5182518fe030818100e518ee3c8808f0f2507a631d806f0c7d01a637d8068804f009c0f44289804e0a22506c03b1d0d26d601c8d9492f71bac64749738eea3b121cac2db0729245e2de8e8c91330d4444c407d812e01f2481c6871cc5238e3ef8e0891af1f6c6cb482f8a4a34c23b6c6e71c311cb63438c408d5b1a7472a445986d625ca217c42f08b118161788e6a8adf1a5c6bb456d857a374221bc1d913690e660e6890284ab02dc72f40bb80c200540098017126d02960308c0e814300545fd40838962007424c408190ce23d203fc37513990186041808100fe02ec6fa80611442028451888e314821c140528255141a0d444418a1884ab02941a680a11462018451088e3139a2902052c56f0106020403f80bb1bea238c520825506de286416c8387141a0284518806114420e645128705014a0eec20a897b0ff61f0432285d7113228a2052c8e3148202943f54255814228c40308a2111c62904118c7050f8502ee5c38bc90add024e1b1825480cb00640fb8b5e80c70bdc3dc406192f62e1c0498c7d00c2006c00e84370f72235c052806300ca15b4118876d01fa02ec17d456d814a1f9c2b74061970e02845188cfb1422235c50c80a50126126c030806508e235b450686050ada1edc62586ad0d6e1f9c65987bf0afa02cc76b46ad8b9a024c032849b08e202845188c7d1b3e1b045148231147a28e451a852d042a1a2c746456d8126019424d8471170e31f435687c10ada1ee2356cb8711ae2864041808100fe024c032849b08e218146fa82d9014228c467d8a111ada28341aa85cd088e31f436d8a3d146a14b410a8da9119e2d6419b823316b518160508a3106f6312439687c30aee1aec18e42338a921ee2049c093014228c463e808100c6020c03286bf046228f43b68795102625ec52080a51d3e1f0a049c8e314821b6c0498a29014228c451e8707142228d44058a49090614b42da8c7d0102020c30286c50e7e08c451c87950eea1a2c70c87f7125224ac2e487f90c8a0c04456893b07d2100464184a50f4628643d78233046e0cca302c0a1146228f435c80a518dd08c60508a310eb215ba0e7c2f108120d0a049c0931479027600c80e68127161404986db014228c4040807f0106204c52087071c3628443028df5039e1ab451a82150106020403f8df505b20c8c0508a31013a08c4522875914721e543ba868b0da225ec49588ad105e1fe204ec083010201fc6fa8a25014228c463e806316ae1b1400c81df10aa28341c3809c90ab011442a8c308d5b3b6450c4605979231b22c5c77f1bf9114e1748b5f1d86006404841cf869e245a05dc3cd1899027e06883510609027603080eb013e027403f8ecd0d5a050205ac58b1845028e035892a814302845c380a50d42018c0328a3d0ee231ba050cb87014231f43dc80a3141a073c05d8d6d016902ee5c380a3141a0e1c05d8b870d42028c50687c50f860c462f187108177114c5248b87014a1f9c0508c7d0f72028c506809f013a01fc1c487c50f8605042ed86050176045412ac4010685073e5e48b8681432e1c05281cf143a0c44050873f0fda095452240a1839e2e1c0518a0d1036073c1768edf143a0c4c0508a110186028c5068b8718c628942d585db0bc628a451085370df611542b288f1171e3b1a50ec0a3141a2e1c0e7838105de3b7c04f809d00fe05040a486ad8bb604520e7cedf1432114c5248b87014a028c50686a1010201fc03180831bea3b443f387eb0e7e0eec6b68387079a289476687c3143a178c36d8a2108aa1ab450881cf1dc11ab61a781eb0d5a2fa65f487869da32e1c0518a0d08a629241c38cb281432e1c0518a0d0142027404083891da13b7e5c38ed988a6235c5244e97839a080a73cc3d30fd939b62ef857c99c7030c1904bc58aa22f12659c0a1013e018c0308e970855319e5f68c4519c527661118342937b0df42ef80e319d5228e6228c031cd9028e051856e84ab1d4c51e41138ea626f2051c0a3171e255c51a82551482173c36f81130f7909562298a4911461f9c3f58edf07761cfc051891f114228d4040807f01060f741e688d71bea28746468787134a077c50883851dc1028e0518a3c8497121c73c41d587f61fe2051cc6d146a1b74451881314821f9c07e873f146a1a1408b84531492020403f80831bea31645db86a51422077c77081d506e6028a0eac6a101420274030806504aa32cc3858a2108aa289476c89d901cd028e50c8447146a1a1463e80a3013a0204041820b045a092c00e81d50f821ee42d58c670a6a28a424c80f509623a442418a209dc3028404e87c30f8a18141284edf810201fc04188d707ba28641a88df499c7338c2b04edd803a) (q (ReplayFast.packedGroup 6 0x13946f54ec98aae3b227a8c3eb07da2d32793c1fd06ee0c825afc0151e4d1d2e3458b5e8ad30b441fe84288a7711546228bed0e962ee46f185690a7615824bac87f07be18d44ba83f502ca3d3e211842706da070a05ac8f9114a02d27a6c54b1b5a249c3084f4b8c5e152c63487e70eb20a9c0c1818d1b5a184449385809e93207c2b0853915e513be22e84b109de1112788c07307b63c427a3c08b011a1e527a2c4fd07b53d0e29f86470b6e16327a0c7b5063907c60f88bb09e7f07e41904f3d81c63bb26b7c1531add3cee332866301413ce65328d1916613cde3f387eb07c20a9a79ac10706da0d2272fc5d11cbd3cce0e184289e63013c1284f2f881e104400b4f2d8afe328c0734f29844a0d22792cf251e513cae25c85f29e5306d429282c71e4f004c00b894a9e4b14940da82c700293c8e1ff80a505d20d8c1fe8c0f068d3c8600b8013002a25b26ddc013002a36ea14bc29705a93c7e0fb831c80433aa461887930c4e18a431281ed00413c7636f83530f793c6e29b88ee9e330adc16a4f178a023c5c213842303160e1c039829519820ed278bc501053601cc4e082b505a93c561c28423084a0b4c0c580729e2710143fc4f1181be0c6a1edc3db07b201ca787cc8b1c36063427f80729e1b152c5f2860b02c2133c03949c9914e21bc34683608adb1ecc39e89c90ad93c2e2ab8559126d0c46196831110353c262e98c7e9e0f1c2c2ee83730f8d3c163ee87db15793c0e3f487e71e0318dc6544d0b954a342c5394efd8cd21ffa0f9c7b703e60f8c18f4d359dfa0f8c1f28d349dfb1edc18f8efd0ae20a9c3f64eff90262bea77ec7b701ca0c7a77dc3cb079201ca77cc3d71def0f540394ef58fd61f9c1eb82a69de712ec5b74d358f6601cc1538d349de32bec3ba8af69cdb036c7364e718c2e2c2a030c0611ce137e60308df89c6f018471b4e5980c23962006c061001932b60308cac9953018465442a780c20a9a63dc06118f52dce0308b7298f3018463c483180c220c25d4c061175131c60308c7098d301846344c3780c230da623c061188d22ee03088ba97e701845f94bd780c22f5a5e3c061178d1da60308768802b018400a401380c2004a00bc061002d34f60308d3c96ef01845bb496b80c225aa5cec06117392d760308b5c90ff018443f404d80c20132027c061009d01ce0308072969701845a54a0180c228024ccc3b7076206b44cc428d8dbe07b45db828d06053bbe03086310c5a01ca776c5490baa15fa775c7b70a9a153c18e81ef007d3ba6071818903163a4c3db857c8e931a1c3a44ee780c232a43f4829f063d37c603080171be1314e030865f0cc2314a771c0611dc6199433180129dcb19143fd4ee380c2199433180151a7a2532729c7f9108e0d2a1e8c06103fa394c36184ff07a13b865de8b5910561eb419b4edf91162e5c19a4ed98aaa04321e7c061079d3b46150829f06413b0e2d085a90bb204326f9c061002e37ca74fc51f0aa2184c5e2860b116f0614625450f901e204459742ab815e0432143c4810a5212920bdc34f042a1b8c34281eb0d52245448f8bbd16b200144508ed30daa0ccc19b82ab04760c0c183850f033e0a1c0bd8843116d3a364058b389d0f16d461a4dc18c5a18426a1cd4316721f445874d438f9a1f5c5864c9d96621f34599419580c2375c5e687590fca2d2c3b08185031e06541758e87076e0c7c13e8377040506560308ec31bae3a346a18acb179a3a7c3ac8abf169618e40c787e50a021cfc3d28195003a1a74176866b063e30bc0ef81cd03de28e453684d90dea1cf435387730f1e24547668ac1177a3b6420886d1042a2a7a0cacec31bae3a346a18acb032a09163c78c9c832b01847618dd7179a2d2c7468d4315963a7c3ac818f0ec21f940ca87f90fee06d4766851d1a5e26544098ac6832b01847618dd7179a2d2c31c8ab91d1a350c5658ed11d3e1d6455f8abd0316063c3b087e50e7e18543d387730f1a3b345608c19156e06546e08aba832b2afc56086dd032a3b444c98a1b0c8e091420881b11dbd091655f8ac10dba0654768899314361fec0d982451dbf2a7c76f8a5106f23344683424585d20d2c18f831b048a08a276fc7a50f4e320c2428487184623e447e8bed172a158c36880c716a109fe39d8735058209fa76cc7fb0cd619946174ed18b56170c2e28ac710362942766c061002a004c00b89049d870f747614ec78e6a1ce434e8ec5857e09fa761c0610fbe375c746838b0fd209ac5b98761031e062c74f881316160dec21583211a0e09343e14e9f958a1f7c5844e8d80c218cc31a8ca916e5375e0308dd70fcd3a1e03083d316e61fac0c7831a9bdb01842368ded0d7e1b0c6518501053e01ca735c3850f8920ae10a86ef0da9053e24185bd0eda03264158592815b2db440c80c9029e02b2731c01b021d312e0d58c4a9cbf12442d04e5586b22a12710c411081e37d2704c687102937f620284031be937464088a9699671a141c28a690dea32ca6cbc80515393656460896f0fe535de4088a9a9a631e044794d1586de0d0a659c53706de0e1c1c28a85149a29a410a85b3184620ac3684c9b8a6e16bc60c4c8f950e0b845424c8589e6136a63ecac5157e29b45608a1b153e276c0894c6f957e07ac5364c6d8c26182c0c2816898c728642d14c4d80da190a625c0b702d1) (ReplayFast.packedGroup 6 0x2d54382894d19e61f9c20b4cf38ab233cc009494d835a02142ac860c882f255420b894c96ab34c47e8847093eb1f9c7ea84c7180a27d47cf854b1fae2d5400d80131b5a14947c28f811c5d2d567ea84c7180a27d47cf8b550a963a8c256845f1f362e7a751ce310c2205a4037806d1d4609fa5aacfd5098e30144fa8f9f0a962d5451284c7180a27d47cf8fd50a962d547ecc0171fa7004c7564e2f9c5e3f4c2394fd78a96182c3068e311f0a3e027eac4c7180a27d47cf854b011e0b1c1388b491c5e021c25684a90afa3e140578be517a6100c33749f597ce3e6413889f51a36182c41785251d5e3f4e0388ec693eb2f9c4fa80170c2211dc3d98fd180e209fa138c2c704e23b1a602c7e718093f3e1d587b8980b3ebc6024fcd97223ecc3054fcb80261474753c5591d4d30163f38c049ed72b2c5968af116662a0c54e8b2516022ad416d8f6a9f1b3e345464fc995863e1c54f8ac114da2e645624f8d952e2a1c5428a95151629a47c68a929f8b16a42d085db04a93efe1908f850c2130166028d749ecf3efc5784d3189e210d42384c05980a131c698854b08da11bc7a68f671f0a100460286bb0d62131c3dc80bd05f60f6c1908f2706f61c4a698c403080234b47b386b11f8a34c27e3c3db063d3f1669685350aae156468d8e1312aa252448282e11f861c1c00f80bb173237ca7e1c80f1be134c67b384471a621ee432f865b05ae005c0098a251e42252449b89650b5a189c29b868b1c92207a7e0cac715320b6c1ce4fbf95be16bc5804fbd8e862be27ddcb2d15be2ccc5808b25090614dc345877519053ee6512880f18a53d9e04689271f3134c63dc860d0c1602f47d94c05898e30142a58f9f1ece3d340b383a30fda3ecc30583f707f63ee422386db173e117c6984fb98cb22d7c4028a249f6f1e043f94fb58ba62df27d9c927086a02227b3c7e71ece35d2637cc6f150d3e6e32c801700262df27b3cc050a963d340d68f851ece197c201801700263e6c0b44f67980a3d340d68f850a96182c27884351ecd30163f38c049f6314dc6414c05980a3ebe1fd8d749f5b004c00f4eb592aa252e75a894a9f3b08545b54c05898e3e743f38c049f570ba44344fa99666204c59b4c0597ce3e6436d8d7517ce3dfc22389f518093dfe32f860b1a37155c2ac8088980b3dfc30880170026289429a855112ca25b44a489130b5a189c6028d1a93eb005c00989f508ed3e9e59c881116653e763f38f9c9f4b3e943ec87d515853e9656587dd16593e762018d749f0b02c47c24d2d9a5a2b243ee8b2a9f1b0b847b5c5371731385e2ab8559010d2006254843308e9131e7b584c710023e7c70b4f6b898e20047cf801505720afc1638f9d0d321aec39b8f8d124e3d347b5818302fe1fb47ab87bf08553e8e56e8b2b16462bfc5988a651f422aca017cb1f14fa2b645578a61005e2bea7d0c0f5029d3e7e0da81ad17c93e362a580191f1a3d327bbcd051eee2c627cecf9d0d3a2f727cec08b1002152c00e80191e9a05a47c28f9b80de3d9e7c084729003131c4008f670d321aec7be8f9b002a05940da860f124e09f47674f9b85ee0b0c13c81dc9efb102c20680149ecf20042638be71ece06d470b4f7796561d045984f678c1e059470bc3f700291a8e3518ba0900f3d9c4034801803a006440087b30d6211dc5f3806f1c2e182a400c4c71f3620043828f629ebf34443ec8ac897bb0b1c15f87369003131c7cd84ad003a111c23b8be71f3201bc7b58071003200540b482c70c1e1cd47ce86110aa220043858c49041120063f38c3d03be0fa436d8bdd07fa20025eecd11100f3df459c48018e1e3d7c0f7880716322c6c4008b16900f1914354891517ba3ddc3f98bc9191a213c7c98537100e2bf27cec40300293e6e00e847508e21a6435d806f09e23dae7b58f99836a06b43074f6b803200540528169057e18443db81dc9ebb10442078014898f3dac2638f5d095a02342a580191b5a3e362be8f85830205a27aecf5d098e3e142378f8d1ae93e5e54e880b152d2cfe59f8adb0b6a2bf27c2c08d1ed6131c00e801908e601bc0b48dac819f2c0459280cf15bd3d76263854b0cbe3d727c0c4ad0af9131e00e8f810d321aec7c284c71c4e3d8a0a3c145028e061c0754f958d161b427c9caeb0a6e2bea7c8cae90d162b9a7c7c5510b413e167c28e8c9aeb3da46ba4f8d96ba1fb27c5c3db1f130d8c18c4f87957614dc55c4f859f021aec34c8f6b011a007400c8f7f02d201bc0c187ed1f07389c7ab4f819ed6023c046801d003211dc5f3847500de12b40b48f7f08262f7c7b14f7f8cbe183a7bec7cd0faa2caa7bdc3791d253de67bb880510122cd27bbcb37101e2ce202ec31f00ba03a2698cd75102234145998b1f164e2c5457d8f6d1a613dd658c8a0314862c8c5408ab3153605ee16c817a9ee72ce43288afe9ee32ccc3288afa9edf1b5c56b848315f13a9657d8b33163e2c9c7b687811d493db658f848315b13dae1fd8e8d9ed21f9c6bace8d166130f661e8d749ed320444028b329ecf1f343e78b2c9ecb194457e4f638fce3d5a7b0c319063e0df40744f5f95e22bac4038aec9ebb2e4c3054f5b9eb616b42dc8a549eb72b842e28a569eb320445574f578a1e2cc44098b349eab0d341a983471b713d4e5a883328c432c8c3108b049bd701bc03883e689cb)))) (q (q (ReplayFast.packedGroup 6 0xb3c1514c1f807e010460f436585d20d9418c4fe5908e0d22493c60d0c22197c4934fe395ee308c52e4fe19732292a7efc7b70696028411380409f1f1f4c7c74c6198c21b5a674c18319d13f765508c351555089e3db822706953f6e17088ee9c2f1edc6998e16934306344d04b559a622d547e780149e9b108c2138383198122e64938f4d11713f561708ab09fa702bc01f4fd1929a3d5a7e7c73505821cea1afc35306be293a720c7531c813ee616884229e9b147c49346038c063d342be86611f093ebe213842306f226727c7c3c1073d09d634e82750e7539b63058e6d0c213d5657f8b23186a2b72647cc8d191d3ab61a28343007e089c6074e6d835e3e12710ca630b8a2bb24f0cac907de2aca007c14913c2003a678ce3108e613f43054b4983d62a6a4a6c7e70f9b18bc5bd47818cbe19847dc4777802605a2301c60b1fae023449343a187421dec3bb8b1c87432c7c3c08b26817302e4301894d0aae1f3421c8435074233c43178b491ae936f61bd831a99e302e4301894d0aae1f3421c8435074213f45a48cf100da37a43214cf190fe35d25a4c5571b7a33c2301c3a109fa180c05c8e210d621aec5a48e269c430e8427e80b908ee2d263178fae929b10e421a85570e762f745a483ad0c2606d47564603874202e44a686029b7b102c32f801699e33f3c3094a1595520d4c54849f584ee1cea4a6cde910fd180e3018f788f9b06d44a6460387f602e220dc65b1f1d0a0e17587cc84e32ab43a18aae81730e8427e82710d621aec1418bdd0172180c20d8e291c4d180e00e8603105e06d400b466b8ae6285220dc41b01730a0c13886b117ba1aec1d084fd13ea180c05c8e270a9618c42b98eef0f721004624840519e219aa4fac5ff0fea1cd242dc31906420bbc07440b987420a0c3018ec9017119ae17d8c9711be004a301c55713e902e605c8b3b050609c43588bdd0d760e8427e8615088e1b6c5c087090cd636f43db85590c061cd43c68e21045610146fe801510b538862088e211eba211c42dcc0f1e4237c47aa885b12c936f65ee84fd080a25ac32181850c261354736466b8cd61edc3018f830e76190c039829304d519ae3dc866b05de36f25c1c7b90cd60bbc04240b9850609c43588bdd074215443dc89f5170615cc77785a3036202e4678803e93eb006c26b89f497072e0450a84a91f1d0a0e1388283129725ac6ba441b84e225ac7bc43ab90162cba141c2830756252a141c3a1170618bc6ba83a117063bbc317857304e2252c0da86bb0cbe3d5c3e28403082a106c00a82829f87196400a4fb585da0bbc5be4b9392d63d5a4a5c3a11726006c2ab894a9f370c7c18c836701d13e2e074837906313e0e0c78191063d2e4e1d08b83172638a2679c08d19e52e4e1d08b830c6209c42a586b1129a1ee464b86131726249a7c0cabb01ea2942792cb2b15ba2bfc591876d16613abe16387f6970709c435d86b117060e826ffc2e91f152e0e4b58b8290b7216c40f4b8389fa3e0a263c2e1173109c61d084c7170606d42ff82711bfe2d24756c525002d37fe26383a1170617fc13881b51bfe3bbc678862f1aea18bc0da865f1e493a8e7568a249bff13f45bd8eaf003a20bc00b4b8387423a8c3178b831ae933c613a80150d3a33c25c1c3a1098e37fc751845f0c5e101420187f70f1a2e0a792cfd314493b263178f569d472f9c5bd801b0aae27d2736ca2500263f0a6ffc4fd1bfe11e2406c3db0635131e40683a1098e38a63178d749bff152c7188473003627d2679c08f082520361d084c70c5e20340da865f0806301600b8b838026289400a8eac929710d44fa480d898e152c4a683a10c62252c5c187f70a3e20325c1c94d124e004c4fac3a30c25253604681ad124e184a4a5c3a1098e18c42a5808f0116249c406c613017e05a2263c8bb07422f9c5bd8d7500360e8c2ab8613075706d432f8403002d0e8e0c281ad02d10e862638c05101a0e8c3588bdd07422534233854b1f3e0eac4fa8fcb01121e644a5873693eb0eac5ee8b911e1a022413b8ece8757152c1d587f517061cda1d5c54b17ca0eac11c43a19bfe0f541eb83a100e613c439d494d87463e044a687051ef125364a6880d180a0e8c3588bdd1f0234c467985250f3125367c08c0507461ac435d880d1d9225342678e271ef1252e1d482388f9b0f3c18f43a3901a3a8c2a587cd0fda0f541eb83a31c5201ca3e6cf811d463e7c406894b13ea3f2c60284c70db61f3422f8eb48f9b3e7c7e586450a960fa47188cf30c221dcc2928f25075a005c51287cd0e76251c7bc868301761fcc4b885c9071e3ed479049f592963a8c7cf854b101a3014263808f058e102c20389f519e638c425684a91cda15f41558bd30cdd252e7518f9f101a30142638ec917222f94043808907461fb4512894b1f030fec4064ea3901a30142638be71f323a9c4a689f519e61fd4292801701121e62679c7350e721ecc1d6861093eb0b1c5a48086929b182c30787b3075a1cea406c7e713ea203423384c71f3e30143588bdd129a20bc0098955101a3e7c60289f50d622f742638467129a20bc7e9494d97ba2f94679816903061fb44aa8cf31d59203660289f50d622f74263894d036a20bc00b801316aa1c1400f880d0fce2892406c1b5002620346f84e2f8aa23e6a4a6cc0513ea1ac45ee84c71d92) (ReplayFast.packedGroup 6 0xf6c7df43158cb2197400b426f8a4a1e5a102c05d086a10e40bd82a30aae02e422386db0c22381c0b08d750ff2197c32d801708ca23cc15d8f77187a09bc1028f4d0e16336c1dd8ffb11723184352891d171e301c4b48fed0c4e0c52630c81116290b3e56e8aef15022c640348a64840b119400e820484df117c2318d6d0e223bec66082ce840b0814137845d0e212e7e5758afb155e1e4c53048f385d60f1c1bd82b587620ad421144658d761194137cefb04de01ca44fcce91a391e064d08ed68547017421a855700360a8c7ab86111c0e26043f744758b962b32167c2d1084d0a8e02e84350aae18440b08f57059e0a8a19fc4830b5e3ec2151c70d08ba0a8a167c46505473bdc3f6426f84de0a8a0e8c537186905ee2ab8e07059e3f3c00b405d81721f9c02e87fb1ae9017605a8f630fce05ec1c5805d0172111c322833f1b563a9c7038e8d0cbe196c3fc8847113e0bdc00a847104f20ec43dc8efb03a211d4256870b08d21f145ef83871eea19ae4088609952e2bec57584f1155e3aa45304475973e11d220bcf670cd50cfe05c80b50f02105c19f889e882f02e405a8781082e18244794be7962a2e9e4058b1a973f1c446b682d1070a3cc25a4caad15f21e4c52f4733810e1e543fc4417817202d43c088f3017202d43c0817b0a3a1ccc20b87b8968f0ebc39d44a1888e1b6c35887070e0a08e419e8909128e390c29685b50906085425088cf177a1b2436a87ab1d0d23ce7538eb48c1318241d982f91d691e06356860905051cce3da86090e651df617b8cca882f0be41d280871d9d0a0e17b8282867f198417c81670b7e3f2a0bdc0b50716017405c84470f661edc2a58559082e1df423a8be70e160cfc3568fcf128a010401f89130066239404480851e16007c484834b1b72044c0bd433f8fce35d420b854b0efa11d4385847700e2017405c84470fce08242a585590aa21edc3d986db0f020cfa3bec54b082e15642a887b70f6602d405c84470db61c1c3828d310efa1ab439a89650082251c01f8f0b12da007c48487730b5e0d2c2418e130a5a0854630477d8fce105c382805d01721b6c3be88f31ae925365998a83156a248616c8b9891e71aec3db87b30f0122e6643880182423c923c0c7fb0ff2197c69987948efb15642a887b70a6a25140208947007e2554785896d003e25241a584830f9e384c16c874a882f1f9c05c80b5082e3de2303cb491501105e2ac87b70ff6105c3038ba70f0113c67fc8aea879f3f74552428384fa0ee202ec0b501720bac02e84f109fa15e477783cf0efa0a0a278c05d0a9602d417580b9088e1b6c73c88b909e2200425685770ba61efc7188cf1063a1ee47538e0703a2251c043891312aa02244b68b9f01761fe400f84830ee61d4c479480180ba152c2be80dd1d0202d445c84f105d602e44008e3108e633c46e08b47129a24845cf494d8cb212544a682550b49248645c80b500ba152c4908cc585d61ee25a3c6450a9615f406e8e811cf20bac36d8cc50cbe1ee44a68921128e244c4aa8937128225b44af85cd090634e447c8c451c82007a490c1d119f1200607284f105d611a41e7807307621ee413982770d3d13c617584718d621ee202ec0b505d602e423884fd16f60f3c35d8c651f06059c02e4471816a02e42788801095a11d4753847100de1aec02e4801816a02e42788ea71cf2111c36d8b4708ee200403788b912423ad420d833e92430f1c17583b1039a3fda19fc965126e244c00f895512da1a143a985ad067e24825a3c0b50d7633e445c494d968e0da46e68eac80bb0bac1e3805c917302d473c8f5689e30bac2788be7079e1aec1d88c650506059c31f827704e63eca05ac8b9129a02d268bc08f1a2d3eee5c68c5f11492d567e98090917302d47a580b51fa21c145c087e68cd73eec578427594d2305c54240b59aea02d47e88c370fce1fa427e8b7b10fe0a743588e26816b02e47e886db16aa152c13a866b095a12a4385841b0f8a35b41a6837b06de1fec647864511722c645918a8115fe2a6c55980b514c922e664788b898fb31f454348b9917233764088b1e9173204458a8a7d15f62a5c5578a61016b1a140f582150b72337462f80b48cd7152c718847319e201bc6e086610cbe34743bb8a35017d09d67e88b550a9602e435886bb0e0e1c1423787b91ada1fec3fc86450cc2196c32f8ffd0cd62f7c45c8eef0bfe09d47ffcfa31f4320440174deb956e2b047d08ac48cd719ac3df8deb1fea33a4308402f95b22bec54b85b5005d09d67e7827500260bea45cc54b0afa39b405988b905f61e3c00a4ffd98920dec1ed857706413e8655d8a51153e3e845614deb8f7e1fec3fc88b90cc2197c3c78feb0026005417d4b5581723f445aa847708ea01bc03884ad0e1631243fd87f91bd619842d88423084e0e1c0e14b559fa202e435886bb0e0a389c5c08d3100de3fd43dc87fb0ff2198432f8e1716aa1e527fdcd81159e17045704ff98c4e2cc27fbc31f06320e040744ff58f6e18447038c969fa32e4c7e8481f97da207a7f9c36d1a6e21aa662c41b198a148c24a4c8796462bfc5988c8715b93fc607a8d7c9fdf14dc6f04fed96562be44908ae89fd7028460783489fd3148424a4fdf8ab23f7a7f3c0b7007d37360d98dcc9ecb3d9459b4dcd8356183a48ccdcd15e10b3e26a89188547)) (q (ReplayFast.packedGroup 6 0x1fdc3b98811006329f45578fb50061408e4088aea9be7000c6f9870b1aea408c63050258ff61fdc20184050f1a3ece0098fb2a0471fec3fb8403080a1e3400980151e42005c75b8e41128e326c4b24df39be63fbe4088ac49be731843e9871100061a146ba90210db60dec5ce87c50ff61fdc2568403080a1dcc3c689d5002636e400a8f211be60b8460b8fef12c940864358d7499c71fc46ba400f81c60e042f0800e867332bc07a835506722402470c87310e115960d88424865f115419782d7109e24544758bb919c61592197c45506360c6406181df065d01060e5804086b315441ac85a28e1b2c944028b22883b006c08643598b4237ec45b40038006311c7ab40ad85c21a1429b884d0f62399c5ca8457089e1b3c36884c5090e086c5cd80ad1699000e7ab8359000625ac38743598a9618bc63840039eae3d1436d85ef0e1a1c2480c8c3d08360d644db89ff147e2b1c5908b2915da2bf458b8b2f0fba14dc3a0886b15620b8442688c10e96399c5ca893311f2121c242845716d6347c10d8b9b083a163c470865300050d6680c901d06b2204c58f4359a0121f7461e886b06b2407e4098aaea03b204c562500990262c9a1acc8131f6a2c544a887bd1e3a0d6454b8a61201203f2386cf5712d61c3280cc7f720321fea3b1c7630c661f9a7b3cf471ecd406e1a78a98a0333a7c51448b78c1622dc309501781ea40561aa8336a027100c202896c9b6736cc57e41f58eca07d4362501194f229ec3458a7114e629ec53485371051403e28f84daa01b2be45c68a5ea0172b045628ab71586386455d42cf8ab2155c68d82cea013012c77b500795ea2bec7788902a00b2b948028ae682d3023400d84d102d2184a802c775120513b65518a851886293a275c4eb09d9357e6af8a9086cf0d9c08750038d1620a274fc5231d3d347e3458d1e9f9731ec7e54eb78026005475b8912a0030ddc0f78320901b0ddc4064fb59f263ed45574ffd880610145124ff985a610827f6cac915de2bfc559853705c2213a7ebc06f0a02183a5c8c40d010a15645c84fd19bea0f047664d1d8fa63472015cbe5005606b47c24fcb8d2a2f7439b83990d893a8617083c11d413efe2a1865316a120a63ee88289f6b0b8446049ed929e2d644ab8b9512a20d5c10a82e113d9390e5198e43143d3ece00a801712253ec620487fa98c7318c56948b98c0222e2631cb1115ca074457a499395ce2b8405a8acc8a772afc4c989db150e286c5618ab70a762ae2207c40f0ff1106e2d58b3b0836154432d8c629f37196c0d881ad0c2616ec49b4f7b870610a23b4c40b0ed2021a7bacfd70a9618347c285809ecf101433087fc93ab155c4ea4f63820200fa7a2cf451f513d361dd83cd060a0b6c5654f4590120eaa736c62f0a961fac3f383d3195213fc27a8e6d00550a2634282889e6328043f54289976e0a243524f0d90fe0b4c2114f0b86a62aba77bc37707ba18cc43f81f905a63a5c6ff831905da08b475ac2c30845216e1bb83dd0c5e21fc31a81f910b52d062a58e8101c62d0475a8eee9daf176479e8ed708be3ed276bcf3d1d023d147bd4ecf830e062418d480395f6200c57f4e818bbe3a0275aced100b93ab617b83b69b5f06d46d74ba185b21f5434281eb069e2e842af892290530b6c427460f8c1620a43074339915a0ce274cc9511e39157e6228c030abe230274bc37703f2094274acc5105f21ee2746c54b0af539e655d82db1519276617989d8873f09741cf4e438136025451384830949338e0ef8ce29c83189c4b247698d3a0bdc3b44b9185f22e42709ceef1e1937c60098df293ab1a6c4ea44ed89da1a926e6c03b00721b52148c2911d2d2d062ef8b4096ab0ba4362831d0d2e1a645aa4c5b81be0c825a0c54b168116ee2d484ab0b450cc62dd84830662316a698ca8b06a62a8a68ec3c105b60e6a154c68f1d29084e10982a899971adc02e4ca586b6049a1e4c3c9052a0ec25e7c2f1179d31967778be4989b2b743138acc97472b742418afe9723059c5c88e730766184c777819109e6190a4b6c0131be125a61788e42926f37ec2d44927802e303c74c48b99ce63bba42ac84311260b32399c071189911d62e18474857f31941db82bf0501180e1a782d9042a21522fec37b13b912862ab801702ca184a23cca7315ee2be455282151f290b3e043879482f714b456640b994e20854551405d80ba02e43fd817a816b1a141c7405d80ba13f416780b5017205ec2fe84790e1612822fec17b0172017416784fd016a1c1c250c8bb0c8601b40c58191113d05ee45d8d74816b017431780b50cb635d205ac05d1dde18c42b982cf0c0213f405c84a10f8a05ec6b683851a6e1c4422f80b508723bec1478426894338a402e446585261cea21ccefb076903264198483019105ee02e8eef0cbe02e416786010bfa19142388467016a05ec17c801f12da24dc2508732859f01747ab863510fe13f405c896b0e1e0b4c151cb5d084e3294211427387aa2e8a102c2e91f3505ee17b82730771017602e8557086a1f9c0bd860a82ff0b3c54d417b80ba10d421c817b0546155c00d80b9040a35d449386611a3a2604036817f08ca180c385889f884e1e5e2d887f88c07249c68e806f08f2180c3df889e88cb19842ab8927003634740378435003a1aec238846506de227a232c2fb06f6) (q (ReplayFast.packedGroup 6 0x42401580030ff61fdc45d8b9d11f6311c2028a290a3e14642dd887f0fca0a6c40d87bf070e01342578b7b0aae05a240dc7c50856178c0e148018036156480786128b771fec3f38cb710010d66319887f19520a7c3f44109805625ac084802b0006206c2dd870b1bf60d643df85db009e21fc31988bb16ba0b4c14f8f0d04a222de2158cf3034e02922ddc81b0aa2000c01587110b76175c45b85a10876146c4dcc8bb188e26e242dca9d15be2a0c0348a66903704243558c8f0056000c36d885b0e16245c40d8ba7991e245c26d8ba6922f2b145998b1f15d62c543ec86851ded216e355802b1c4a245c58f410980060424015885b0aa23794638863590fe18d4319837316ba0b4c786842b07fe070a42dcbe700060424385885b0d56206c01586db09b71a146238fa51f2e1abc4058acb16022b7c48c82db06c1042642d86ab000600ac3888e250aa216ec2eb8109116e168421d851b00860bcc661869d09b538965d38c471a173e944058acb153a2a0c48c8b2d05b627c242dc6ab0006342c3858aeb162a2a5c58f8685158a2ccc3ec82db15b21154001832300561b6c2f78ef70b0a154471280d118e218541e288f1171e216c3524ef795b2170457d8f711eda3c6a685cb1f0006245c3888c878bae2f7a625ce490ac1245e355802b158a2ccc58a8a9714fa3e4c3ec868505b6213c48a8c5910b71cfc45d46ab8056000c09d86aa9037202c592413b86fe22ec07e885b1dee21fc40d813b1da120067cc860e8d57000c33b802a89b7136c03786331896183233bc8bb06f623ec1ee80fd10fe0c4414f8ed10cee0c62278c70706d213c46494677816603a2015c02b00633374591402b80061b6c01887050e0e35d471886ab00562b745408aff090616d46b68df310023ce2015c02b2042000c01886ab0e0a35d43838c87102238c40018afb14fa2b645578b271ada0854345802f14c219dc48b4c8780623fbc6ba447988f22e5c6854c5f869e0d6c52746ab8056000c01887051aea38c436d9021191e317c5988aef15ba2bfc29b84831be61aaa62fc00300621c146ba8e312042332c7d68f108d5734b43a58b2a871f1a2c1b0cde1071d00c6001803106c22ecc7848a191ae90d8600180310a9600ac36d83610bba1c2c6ba86ab15922cc458c8a811536181c34282db10d62acc1a78df318be2cac4918f9c8d573184015800306c21c2c0188d750bba321c3a9902118fa1f4c3558c8f0d0a000c36d8d6d0f8a1fec3fb834d07d23dd43b986151f360f044d287e314d6292c4b388a719d93e6e6478a69150a09d45cb8d12990f1a142a586db158a2bec53e8a9703d60b6c4358d6d0f8a1fec5578a61069a0fa47dd4361806200ac00186db1aea321c5648a9b05b640845598aff15ba2c645218a03137637cc6b687fb0fee3ddc5148f2514ca0fa4281835106c1321e4088c869eeb3e7c7ba43618d0a248c4958c45115a1a9422583609dbf0d4476f4c87800600c46ba802b0db62bec58a8ad9152e21ac5578d6d0ff61fdc53083e90ee633b45cb80b48b27194c2c94031800635d40188551190e38c62a88f9a806300ac8108c8f1aea000c718870b00622cc458c8aef15022bfc54d85371be634b44f88b2a8063000c3858c8f18fa1f4c0188b1515ca29dc5548af50a6e2e64812403180061c2c36d881100611aae5468a731d422a92018c685158a1f4c35580309c631b6c7188b1905162bba718d0210056323c6ba86db1c622c545728abf15a62bd43e984830a6e1d2c812d025162538c636d802b1aea1fdc3b988111c613f1600989129c631a145628afb1f262b6454b87d3016a0b6c6f04dfb8aa218343058dfb1f89326e57d8aeb162a326c56c4cf1858608b264bcb150ef62c6a5e0c5010ee12d565758a7d162a2abc5308a970d6707ac0688bc0846f2bc458084c114cd00ae11b86b3199635d4015800306f608dc77786b3000607fc3168b54927707fc7a08ed10d891ace11b80030d661c2c1bf8d751276325c015c02b0ff5325e11b86b300060dfc3168eef03f22d563e283db0aea0c8249dc54b1c6233c402e860b08c61dc42bc8ed08d6708dc00187110bba3122357c3a10eea2cb2278c6b30d5e2d5211bc0030db613c466587050e0e35d48138ac916622bbc56e8a811be640645958aff1e4a1a2c3ba85af090624ac2e488ad127621ac55982e1042a0dec7b387fb0fee0fa47fe851f066614b474582370f461cfc64b87b30d66184c7c28f40992f147c36281f7059e3dfc30987b9030a325a813cd7509e2408481390191e2334b400187070db61fdc3b988111e21409e6ba84f11fdf332c7d6c811173a1fec3fb89d5080a100c3c680151f593a2e74586ce9e232b14593868b006101961768064970701cc78880df03821edc177814117060452278c4f11aea15440018fef0e163e6e3fd90190fee3e6c51c82c7124d3fbe2a880030e22321e2eb85bb13bb28642d0464f9fa627722c5c45515bd13c600186db09e22b245988b1915de2bfc29b828b0e162a047f78d751a5a2cac43584c715650a2e57f85ad0a6e1a145988a43140626ec56e8455090614b45188c871236193c32988d1119e31145de8bb90d4a02d4145858a9fdf13c46ba8df38ff61fdc3c68ffc89e33fbc6308003204e1c2c6f98f7710222bec5758ad909e2326a813cd751be634b436d8c3d10d6) (ReplayFast.packedGroup 6 0x2576330865f0c8a0bf44ae8c4711f634dc10487950ff210047868f20841322ec623896b08061fe415d8429084e0e145ae83df1626082427a8c71017f184405f89809e1b362c6ed8db892bb3d6c4ae8ee795fe264e4088afa92bb0b6c29b8993144a3ff453287f9108e1e3c6968b2b11822ff447c8ab31b6a0dbc4ae499385b614dc3e9884f11d6189c73a8d2691132ae45758e6f05b6100c3fc8773108e0aec44a896b117623ec572873f0dba3b9c0e183870f861f142f1813f13261c44128892303be2222773c429084e0d341c283bb134a29c244ac89515d53b8673a8a669daf299c6118ab49cdf004c00b8e6e9d6f2c546098864999f178c025870b0a2e19bc0d981a9199d3a5e47c8db49d1b004c00b8015128d219658a8ad908aa07444bc886511f1376e3c98ddb1d5139ee1c48cbe9cdf00544b24e598eea2ba2720c3731842179c3e24c218e163082432cc4510ca1a9271bc01b003a0bea718c4fb0a65089e00a82f31eba089c3dc4e2f8a82121447741fb85a607ec44c4dfb926621324f4c46b00e509b60158b2104da19c63428b93162d09b60158b3b15fa2bb429b8ac7164228fc4db8b2f10163d5c7d4886b13d237ec4b58c471562245447588f912462cf45948da504da222c5b585bb090a2e6c6f186710b1d369606986290ac535466a88df916da369470bc0d30ac537ee16d88c1122f1f7448b4df98eae07b45db43318dd60cc20b4c53702d137ce32e8e2e8fcb1f9466b40b58dc202d26f2c6e91f3914f616f853c99372c4c64d4bc79e962f1a6eac33501f603e47a941e38dc6078a010c351004136263ed8d8899670dec65949ed8dda27b25c3c68b170d05a62e0816890ab2c4c78640998132215215ac3f705690afe17582be8fcb1f9478b4dc380e23b9a6e0c2151dc1365e1758e6e9b0b005c75b48f387ee23ca32bc5571fbd00b62e3802c8a7b14f432b4d7f978e36126bdc5491dad07462d781d08ed31e3c3b44cf385a63a5a661c2db1f1d326e1508f0e8ad30dac2b446df8dbe1ef24c6c5b51319324e2a58dc083eb1a640fa4c7d8c5e3a32638c7b31c2d2efe1b18faa974f0bb478f4b13854237e24f4c829122f311c59447cd96da31545a687cd16cd22661c18898916f034c31484e890b71d646ea47cd8efe085c36845bb965e2c8451f89ff167a2c5c3a0828889b71a2c36f8d51051a09b462a8843046f1e1410d8f94805700ac623823687470e8c26d85bb174d0e8e1d18a968f973d6c7c98afb14c23dc46bd47c79fc62aaa307c4f50ed50e8e56282db122d0cb657887cd1665094e2ed87c6846f000c441802b046e25ac015800318e21f043e187e70fd60a842ab8551196e1dac5d284ff09f6183c0468499070e0e1471b4237805625ac015823700060e8c1968fa5191e0e1c29582530f963dac2f1880b122d136e60984da8f9b2c6c5808b25123205a456f43a38056000c1d188390ced0e8e30a82370056000c647825307461f042eb851999de14644058b15152e298456c806914f9146642d8b1a84a721fc45d829b053e18cc5ae83851e1a22dc12943a39f4a3dac7c6880b15d62bec5308aaf1ee23aa211bc02b188e00ac00187c1046e1f0c3fd87f714523d1c4b588bb070a0e1c5ce84150a32147c7eb804d0bce1fac2588b7b07461f342ab8612805700ac6ba89e1800608dc3e048f791ee35f211bc7f720321fec51c878f046d24de49b86ef0dce29f249bcad90dd229ba493c39903fa096e12d825705a208b2386c69519250e660fb8e588057000c10f80031106323c015839916462bbc57f8ab30a6e2cc46ba8df319f634b45958b9915010e666ba8c8f0056000c3fd87f70f821f0c67d8b9d07d2100c202834d070e179c386878d07311c361c3804d069a1dcc6478d2d0f2a3e3428c84b1088e11e438683c11f9111e657b8afb14e61ba423c470d870e0d3481185371cf6370c5258a5f14c22e6452e46b38bc635fa303c3870f850e667e880171bfa3c8400a80131b163904260896482ff3f3c1cc873a805b0d6c016402b800600ac43587fb0fee0fa43b9817f15922c8c5778b191be62cc455986850dba1f0c3e0828b1a5a4064170834d06f60e145328fed1f36181c44b8c3082ff00ac3fb877310d605fc1a6837b070a31f46308811163e2a5c5578a7d0d0a27a43718bbf182d0a2e5918b310dba176c2f1828a8b771b9c56942378aa2175c49381ad036224dc3094109853a01ca015c003005605fc1a6838506de0e1c3868c8f046e1f042eb8108846f24fc2dd8627046d03a6058818101d11aae58d8a8314ce2ad434286e30d65141e3428455189505fe00187c2821305fc49f8109100a2b2a084c8050212365c58d8a830a0e2b7a11bcc8f127e16ec11b8f87150e31bc5fb8a508b772ce457f89e10b7508de6cb880502122ad4541834f046d16ee64789bb1406290c58c8b3915662a047b98a9b0d0a3d7c29dc34f148904261e08d968057087c001c003005630dc084896b005505a6241852d12350426001816902121c2c7188ffb0d5600ac3fd87f70ee61b6c43588bb070a311c2028c8f0e7e1f1461e8a290bce147c2dd8fd70c2a21fc3f28b7b050a0b4c14f83a30856184c09f853504a2082c29d8ac115ce2c4456a8b1d08aa1f74625453b8da2248c29d88c10fba2c4c5748c1915ad2f9e64d8b1e96f702fc40041698e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x290c559802114c90a2e2d68f7707f61fe43b98c3d0f861f1421184290db60f2c0e18ebd0516178c626881117cd0eb61fd83cd190218cc1d1cf150fc90cb66ba8cef0f7602b464088bb10fe0a6c4ba861511f600f444f85370b5a0e8c54e8b1b156a0cb416c83ad069a0e141c384a19506284453343ad990222ec43f829b079a23ec21183f910350e8e32883a3070e202c54b8aaf1bb629821d1c3cd187a108c21583e907f2070c4058b1f164e1f544d989fb14762a5c32881471d6e0b64666853b14f9051e4058aae807b227c3dd80ad188e23b41fd87fb07460eb42df876309aa25a432286710942005c7378c0f01ae189c00989791d5200f47468d8b070e178c0a348ed988e35d2010c2d90a6e1b2c47c8c030041227e476837b0f7602b417583c7063633e40ff8cc7129631241fd889f026e25fa476c96b112a25ac01885370f7602b44a588ed1ece0fec3fc87fb0cbe211c0e787730c8a25ac2d68a3510222a5c3048b27155e0b646df868b0f9e3db447741cf86de073a51ac53719f62a6c5988b2b15021a2c3748ebd15ba1c146df888314ca317c55980f505b208543d48b9891db25ac3dd80ad12960fec1d6876311da12847ec8a24904714dc41144a1875a00547be84a085170a2c58c497f9bbe1f0a4b4c3ad11da128405d40d78142005c6078db912d2035a49dc65f12fd245e7398280902f0bc41a14769890634623b1c661081a1fea39ccc690ec63be21c9c2f107251cce6288e108da700ec01b80391d2116fe1d183ad144a103425044d5874613542508fb3075b0eb417c81670b7d12860b28283094113562058f7d081a005c7e244a1811619845c884d709410eb63c7827b0ed21a6c26b873c8747197c47684d50f1a2ebc68d8f7f0c261ccc5e083ad0e71082634d8ddc81ef1f4c3ec8b38815b082459d80f7153202b457e4285914a0cda056cac7172602b455882e906c63d5c07e83dd06b20c62056cb21162e1a14576853713fe28fc4db82e11eae03f462388bb165e2cf443f8b290e7e0a143ee8775015a230432980fb1d2d082607b8209074631c401843a381ee082436983a318e235d21d1c68b0d0a31c4341802b0cbe19841d188171ffa2cac51a8a24902f3124015865f0cc20dec3e186db18a630142d5864518c232fc3828ccb00a2179c24b862710222c9c5578a7d15b23db44ea821503a223e447e8bed172a205c36b80c30ee624ec3fc8fcb00de2e0a369c20918e2374454d46718cbe19846fe8a351be908261048a93027600c2104c209027635d409d802b0c8a197c33086710cef081c562413b92d604ec33b467198a60dec3e18c49112a3b9c36d85ab0a6e19c465f87050da61f4c40889168da73ff45598a811eaa2b743fc821511fa120c3b98b950da5245e7da8aaf14fa2b647b68923105519c633885370b56245a338c7d30c4e20443384c5386f61004732813f1fd5245e7fe8a2515662c643fc828b0f1e2994696826c8ce314dc2d58b15155e25e41368ad90bc62982104ca970412202c54e420980562a3454b8a8b0b5a14dc322865f0cc237f46fa87f90ee61e3c6948d7712d623ec1048a91038632cc2ddc5e30f890eae1bf8cd484db0b844708c22827f0b143fc40f7827e2c84338813f16762b1c576826d01ee0eac59b40f785b62bf43228c531eae25ac48b8b3d165e2c5c1528537164227fc51f89b710e2213c4778c0710e624542438da51b6a35445a680fb01ee2ac42dd8a3d16510dc61b88f289a2f0e147594d0b96361d645964b798ef61fca09fc26d027e31c40188c7116f235d2667c0ed19d92de632f866116f231c64b58c471879301657c82451e412de63458c0508061fe43c78b2b1303204459343a39f220914737413f84da04fc1d18961964a25764058b1e8747197c33080bb08061fe43c78b1d163e2bdc5738537158219144ae896107462c8c4b58b1087470b6c3ee882913e2245453c872d199a2b5209fc26d027e0e8c4becb011113202c57d43a3827e0e8c432cac50827202c56543a390ca14dc09f8d170c8a0bf416d83a3082635d44b58c4711763e9439f88c1109a23e45c781d11112202c58d8adf199e342a444cef7162a333c4be441385b614dc17e8f5b1aea25ac62388bb1f4a1cfc460884d11f22e3c6da80ef1112104c7208e25162a25f662c8a7c8747219409f8d170c8a0bf40da81b3035222241c38d7512d6311c45d88fb0852109414d8b130c1e0b547fa8ccf194e0e8a444c2db0a6e3d6c6ba8c471f4a230447c88890f96202c76b488986de39046aa486599de04fe330865f0c8a222409f8abb158a3b344328387040e25ac3e28abf0bc628c455b486585fa081c10488fb0385081e4088ac8827f197c33088890c8a0bf416d895d022e0e1c4328afb1e42100c3fc884705761e3c214842315f207043ee8ee712d622ec3e18b5d07be1f146db8b790e7e2c4c27a85e3027e3fd4567871108aa094473382070a6a25f2432c3870a6e26044b587c30f8a1b6c2f188650e2231c41c387c50bc616ac3e186db11761cfc623896b05fa100c10482d10ff204fc3b9884704a2320c0ef848315ae2b4c4148915176d31c60098017002a3a345188912930314dc1c385ad12c23ff43e187c50ff21b6c2f187731906120c56e49618b5a14dc1c382db07821f4c313884f11de20444b08f6d0fc627346c282451a09) (ReplayFast.packedGroup 6 0x2bac5668e1915cd04d621381350845146e28d861286bf0d7c72a8a4c8a37146c21d83928d973d1c0d687fe8b930e0c67a459383ee388a2a1cb31152e0f0456245418d961c820edc1db0f710b9e3468e2e816b1b84170868b0f9e120c1e087e312ce0b9c41385c910de20cc36a85410a861e0c5cd859301691d2637286eb15b102d63708749016a07943c28783169d1c7e028814084f30bdc00a82791efa0ec2001c71f00062fcc7ab471f80063b240018c811ead1b2e3d2871e8d571bf456945ff8de62c5a27ac4f50fd913460df8c90893b197c3308016875b1a546f6439781b615fa18ac5e11d55039e6568c7c817b152c3178e6d0fd632b46ab858080bb177468b4003872e35b405e868300ba197c63a886b0ff61fdc4f0800307d21dcc3c6821f0f861f04647834d070a177423c80e716462a0456e8ab301462992073ccdd191e204453e8a6115b2028c557405d81ce02f43da8397093a35b40098403048a0c543fd87f918a2191432d88470576053c68a805c829f1c14448405d9f46017410f8fa080bb3e8c02e80dd1f41039e24e854b01ce197c63a814e81cf039c05e8397093a35b43bb82e508060c543fd87f9009a191432d82bb1d8213440438699075a17742df878100b90eb638883ac89a302f46b6849d01ce1ddc17284030ff6196c76087f90576191418a83970a961b2c2ff83ad843e3ffa172c01505c90e5e1d68bf285cb005c3ca8db90d3e1fe467d83fb0d560b8448240e7817a33f434d869d18f20e5a05ec49d0a961ee405e801905ee039c00a865f029f1fdc28f8c6c81cf127405e814f0a961ee417b8c3705da0bcc00c8d6d08061fec3fc83150c8a196c15d82e51342039a0a7c2451276005205ec54b0f7212740a780bd09a21f9432f8dad0fee18b440047e58a9612740a787b9017a134417c8c3701663844613801b1ada004c1c984030c8a196c3fc831505760b9602e87c10bba3ffa02ec54b05ca332c3b3805c85cb16042bf899d05c9134612280130cbe237a0a7c49d0a96053c32f808909a231d4636414f893a35b43bb814f18f2091400b8ea28f23028c24187ab195d1da62dc86e90ed11dde24e886b08020dbc32d87f91a1a3f920a7c49d1ada1ddc1c287c50ba6177418a80171b1602ec3ca8db91e423a3400f89490fee03d4322814e862b0e14201831505a21fec21481891a6d1dde2a587b905ae12746b686ab0806021c3fd87f90c8a196c15d86cb092e17fc10f82fb075a3ffa2ffc54b0e2215bc66585ff0b0215ec4d087bf1e651b2e6b6845f0bba312479646ab9be2005c6c580bb0f2a36e400f89491bca1fe410a835512560fa46b0467188020dbc6aa40a3890608541aa80f5014620aa24ec661093919765d28ea68c77022c04282f90c75196648c85188c872ccc58d86f315bd18ee48b83b88c6b2bac7c9860f962a298453e802d15b1182e5788ee11601149e00b8015021514665788adf153a2a0c533802d16351416345871c89271a145fc88ae879714dc3654315870a3ee209dceab0e221f0204fcb330dce105a01ecb2d129a2a72015c2d9013d0086010803d0cb631d4015403d9aea252c01083150bae00f44768fa5005619743228551117604ec47d852b17be1f1468b87c10e7e02fc6478d37069a1b6c43f8b1319de0a6c21383e907962c945998a83153a2cb455a8b1b18b214146f243cb987a0e8440587f3152e2c5453e896f03d6157a18ac8ed004200f4015865d0aa2252c6ba88bb027623ec2958d37062a323c05f887f16260a6c21583850a3102fe3f583df0c1e02fa18ac52b11f6197432c855117be220c2cd871108b218d418a87771372184215bc9af13ee28dc5b741cf934e27bc5178b6e8217010c01f85a880d3259448489471226257c4a08069128900f66ba803d021600842a88c4712d605842958e9507f20fdc15b85d70ce23f0c0e742b782160084295803d02c20fe42a8896b188e3a5408683f702762dc415b847b0b52196418a80151cde36e45af8df11f6637d405d8ba112910ade677803d16e204ec4b5810b004214ac638896116aa202c3558a9c84ab0d44618403d804235d41c288bb079a3204295887f10aa0b4c01e410b87ea042c178836f0042270c40b8551067a075c11482b7057a0ee4660842882c31f94640410b80420dbc42c810b07ea1e4440b82f11386154412a83cb13b2028460f84d10926184c30581610c6a190c27c84fd0a4e275431d4763844a0962031c69900c501a616c80688ce32df40868cc8880f0bdc705425586e60f2c203837307960952306c0d102550e261c48acd0b8a294a1c4c5c10b9a2952129c38904a516fe25a84b309ee14ca29dc70706fe249a26ac373197d0e4e3098c850c19095632c865d0b3602841c941cf8aa2168c0e78255021a184c306808d1909101e32c865d002a37ca1e5c2f1080e2d6a196caa9155a1d04557406781a2019a0e7c5510b42168c21d82550c2500863dd80ad0042073c1d68ee6851706240e141cf804225f201ec42b07f22672018ce49188500863dd80ad004233e41e3837b00620fec3e188f30846093414b4031804204ec6ba4021913e1eec056803d065a0fec3fd8f670ff2197c4238795039e0aec1d6802107162b9c51189e319b62a2c5728aeb15de29c40898aa280430fec3fd864500620e2c14583870c12204454d8b191376)) (q (ReplayFast.packedGroup 6 0x25da12cc5e10a9e0e5a128c98d161d090e55a8b25042a3b6a116c8cf0d922632102c47f09022d3a08cc2d9122a247c5ac800511423b6c11e8119060d07e67388aec826b3384586861715dd042e0d980fe81bf07ec4f440a580e60a9c5ba403f81be02942ef8383009604d41ee803f095a12ac102852700e6036409b81f919e6042c277836519e108161ee8383040a21a480082ef11fe072c27984f4840b036408588ff026e0f741c1804106321ed43db8d5283971ed43db844480830934215403f826a037c05285df0706012c02082d305a201cc01f80d9021623fc121845d171212c421e81cb0f7107be202842483970ba4189825a807f0f7401f8383009621a4668900105de06fc11688fe808304d41ee8383009609640208bbf1d6a072a020c0df113207e403981ef0706012c12c813507ba029406c8137008213dc102822c84870f7427c84fb0fd908b622e8017091a0c3a102c243040a08b206fc03f0706037c0e08cd0840b0ffc26841cb8706012c0e58258826b02942f18f56814b33340528f568203123c24680ff8cd2000c33740a581fe00fc0258383028a03640718205021623fc2e481bf091a005c168843f087a0404052825106261ee2080c03f0b92012c1c1814501b2038c102810b11fe06fc246801705a20f7409a40ff80960e0c01f814501b2038c102810b11fe0f7407f807303f233cc1698dff045a0b0c09a40ff88ba12bc2988e3109f21fb201fc03f02021c2c11180ff1af608141cc841f87ba03f41a0c7e9044b140431e42218cc61682102c38301be0704675412d965e2c845b58b2881ff040401f83830096088407f82e9044a0d0406f812d07320f7408582051fa607e4126807308421174791848d17b10e66080870b1ead0d0611081010e162efc7ab4225807e0e0c0718eeb0afe203427e8e8084430404385803f0706012c1108e85022a04b423b422380063d12110c1010e160e0c0df81b11eae0f74212411d8a7214dc579410b83de0bb41ee8f60820300fc1c1804b020202340828103037e249c4de810b003a2882085c03f070604040df8ceb0206012c0d8825b062e1092080c03f0706012c1108ceb096a04740808c0f0922145c24685230446006417780ff10d208b412c841f0ffa3de2080c03f096a0e0c02582d1113209640f7822509320404247859d0b3e042a110c03f0706012c07180d901be04b41108fd3068212cc246848f181e04541688762844300740f7839904420054111849114390d067e9845d07b601cc169834089df0f6c7fc8072861f14c42584131961225dc57d403f807e0e0c2f181310bb204cc1878425080a100408a847785de21a47ab430f8bc60f747ab403f870604c42f1803f06420f747bc403f8706178c09885d909de00fc7bc83db10d22efc177811503621344126830f08ed13be3da851a807f178c7bc81ef0aca00fc2ec81310706012c1ee8869177e1edc08a81b109a2093418784ee8acb04c42f1838305de146a23bc5d903fa04c409985df0706012c1ed858b096211dc00d85650229162e2ec8533011a162c08a82ef1019162e174880c868313dc12c8421068208b227bc08f01160b4412c80a5084112d61c1804b19d612d425981c109ee149e1ed8f3f00e50c3e1c1804b061e0404248848f020a00fc42b8c0e893308b4047808b09310c3e1c1804b1072149c17782e905da096c08a830f036206fc21245278706146e4348f7884af200c5804223807e04540f7822304ad136e0018efc8933126400d8114893b350420b441b86f634ea0a4c0e507021784774814886cf14e4587435980062af20ecc0030e7a07646978ec5011e022c77e427f8d2a31ec36281ff03ee09fc2798072859f20247d442a180961c2449342798d5e2c92139caf10b162c6a06bc29b0542109a056c017002600544a44003800600847ab8c47015a154432d87f70ff60b1c28d852707f63a7a056c003004202b47ab40bf837e3dea056c0ad01ae25ac43584010cbe1fe442380bf0e660d9a05fc0ad10d6197c20087f90f2a09cc15d80bf12d6035c4238733117623ec686836d08460d0c7028b5d16263fd426589f881af198464a40ad800600844b5827901ae000c056841b1ece127407e83dd0fd221fc14d8faf01fa18cc43f88fb06b20f747b3896b00061fdc5148b7b0a3e31b43db82cf1f1607ca13cc0d7000602b4330896b083609e4201849d01fa0f743f4887f05363eba24ed01d20121f7480f8c3d10262c5454b8fb51d322c7a13cc6610cbe12746dd40d78006008439c841b18ea0f3432f866104e609e424e8fb312da035c73780131e4202ec47288bd006623fc4a489450a6e0d4c4c88f1d12a2255c4a78c4517da300c5ca86c9116e0abc26d46ff9f063fda1c9c1650725173e2e785c314a91bf60828db08a3715440d881ad0a362f12293c0130a4d1bde0618cd08de31dfc37841cb9132072c11646f184363b4a355c6fd0dfe29ba32bcd091bde29fa2ffc5ff165e2c5437b8ad88bff195c2ff8ada8ca7006c32946578de21aaa329c48f1d850abe32982ae86cf0ba41a1836706950f9e5cb8de48313108c2148efb07b60a840c483e6817f09cc4b584030cc2197c2078657108e0aec1a488bb11f63fcc05f8b13084d09ce20183cd04e61faa3bbc26d14c51c862d68aba82f705ec575427390fe1804139461395c2) (ReplayFast.packedGroup 6 0x1aee5c2867a8d1b32dc3f4456b94b2293c52e856b14bd19be34582d90fb600c232dcb09155e2c7c593856b85b215aa305c3cf0b563aac1c443cf8e16223a0f4c02103d20f3466b85011e2a0fec1e78b0f0b1b202c58443cf804207a40e68cdb19ae14041e68f1507f60fd41c28961079e192c6a08ab5153a1f2416c860b197e196a1e7ccdb079e171408b80210c2a07a40e68cd70a020f3478a83e907f60fd41c289610b1a25c43378ab5153a0b642cf87c90c1632fc58d466f8a721f5c33787f310161a146ec8aaf0c430b64018458d888639fc7cb43cf804207a466b8501079a3c541fd83cf14c2202c53343cf99b614e4010861503d2335c28083cd1e2a0fa41fd83f512c233342958ffb1a820f3c4b8897d0b1a23f45ca862112f219bc685876d166519be3eb87f3192e09ac1d0462195be16ce4058ad88b1b16344c68f6d10162b7a1e7c539039a008441383cf0b66188454481d11519188629c8cd705b221bc3eb87db0c16342a2d9c6850d16318c1358dc5131a2b5a1d1cefb07450f261d983c9030a01ca2ccc3cd1902335c0b0875f1e290c260108ae7160a0c2430a8c810c41095616c825489e316cc7258db480cb176c3df85d300ca0ba422980910d76166427846699d9e070a330c27d1d59197e20284030029173e2e78e208cb72c6c3258b028ab30fe41d8455787f20052044c5590aae0212043c617154d02160428089010e00522f5c7b70f6a000c26e8d2b0fed160e2c185810a9217aa0aec15d0c2118fe77d83f9084d18be39f875319ae2ce2305c6850d422c3c30b85390aba2b7c13985c11832312c39f8cd71a85167e19c8b010c162dfc76b459d8d0a29722b8cabb05c22a92142c0ef05090c5e18b87ee85430df4150455b8cca198c00a4537806e00e476d89d68a4f14fc1b0451787f6058227bc0a1043d13d634a87590fce1afc27e883087a7396457541f396ee15c40f9433389fe15ea198c45514a50afe2bd857d09fe18fa0e6c3d30fd60afc0e682fb8c5e008215fc3d30fd21fac280819f05d6006415f8b7300e6365c0588dc2857f01b40c78994839b0f4c3f487eb0a02067c1758999052a2ddc03986ff031e07344ca42138a2e16fa0cfc2eb07a61fa43f5826b054e1d940c28f8303ee0afa05dcaad0e5a2aa2050c37b179a0f7407e80a107ba2f341bd8311015b0a9c35c8c5a814301a421287fb031634da034c40508062674215829b05a9011e6698ae480871f6c4a140338eb21a5470a401f929e2d6410a835712ae2e5437686d10f5a0cdc199819f0d1a1b5c10786c9108a0cc407a80f9141a2d9c0238212802f185c29c8bf6802b004c4b680171b75004e00b80150026007c29380150026005c60780a10a6e37d4019858b12bd00ce00a8013002e007c01984f50086000c03480ff1afe1e543fb4033802e005400980331212010c5f84033802e00540098913003e02ec36e89910065010e05d80150026005c00f8c0f01421b6c29b8df51322162c6dc80431d1a1c2c3828df1122600ce10a834f03d600cc4aa80ad188a300c62c8963060502b6443892304761e7c7694033802e005400989130176007c47280331b0a13da021c0150026005c00f84f5017601a479084830db6000c516853f002a004c00b801f00860bec05687950eea1a2c3fb864519050bee0508c0f0b1614dc0018a2d017601a479080150026005c00f8c7901fe25942ad8647146231d47d982fb047114de00a8013002e007c47f84f590222892172cc1d0dad01a62ce8db90a6e176c6c585d7002a005c00984f512ca007c405881116be255400188ff145a37d429c86171cfe0b641a88bf711ea077c450802b07761fac5c0859f070a1efc0348d9310b60b922cfc015002e004c00f8537102225544058b5f0bb6362c27a89650b3a36e447f8df5000628b473f88f5114200ac1dd87eb0fd2140431e806d0e7e267430b85390bae3a3402187c308560b543838913183202ea2cec0150026005c00f8c0f0142202c5af858b86de159620083488a6f005c009801516fa154451684f512ca185c29a801f0a5631243e28bdf1b1637d41a683851b7239fc16c8bf71be223ac47a81eb177a22847d9802b077602ec6f280ad102209ac4aa4531842a0d3c16c80f50f22146e0768eda89eb174c298404380863a3428d85ab002e005400984f50a6315245be44f79d42044a021c4f70a36005c00a8013181e010c5e98f210b7235b46c5452790162d7a28dc015002e004c4b284f70b561f142e283871b1513de4b684f70b963a3227bc96d002a005c0098043181e28142e18bd312c913d62da8f2089df15fc27e8c8a89a303e45cd86d70daa1dfc6d343d185d20f42112c0fd179a32dc11244b5897a1e0c38d44659626064434d86c509fa10d42328072895f1534233858116261b12256c003161112665158003148d12463288647156a000c553448d845a1da223bc06d0c81117657f861b15e510fe433812886732464001811d86720474570439999fe2bca19cc11d197104ae5288ab7157629b47c3833881030204095439782360aaa1b2c7d50fae2c1a189c5d30a920c4a187c5d30a9201746cf87c5062a1c1c1bf8373015e0c3c189ce5717650c3e2e98549061e046e04681b302363c22187c2ab021a15f400d863708e502be2a4857f1e5a02bc00d8bb31fd21692169c0f50b72))) (q (q (ReplayFast.packedGroup 6 0x372a28cc61708aa1bec60a44918bc617745308e7f15d50f5e0cb80031ae90e8e2488aa485f710ac21181a71339065e01080bd186d039e0cb8003100e3e9405ec2fb0042039c3f585e11df2197405e4197832e0d921cfcaf914be1f9480643659a46165c59541979122065c198cc8119ae0fec28083a285873bd45bb87651bd102de17884091f621fe42928f470f2a394c160860507720f5c05b816a832f0d9459687db161d05ce5348b99152902a6161822a80d301a42a48781038a15442a985350f660e247cb80a915e22c3c5338adf137e281c5238b330cde39fc47588f10b122e3c4258d75164a15ac0b981f116361cb460c8c411bf21d54596873f0c5e11fc3f48809159622641dd8ba51ab235bc1cf873a82e7152403480a9166614d42a88f97164a35d45788b0f14ce39fc47a88a110ce23ac068866f148e281c4df8adf07122a0c28c835b008a226c4938f4d024e19e459686af0c421fa4077868b06de216439f8d5b159502a62a48cbd0aa2163429a87810a9201a47cb8389038a1f5c30b864b0662183c6ba880b124e2b644d989fb1476298453e8b2701a239fc1ad804511d623d445a8867114217cc2fa889b024e12fc25d8173015220842c88b6910da065a307c80b0c1d0cc630b87d70a920e242a987810a6a07c41988c071aea202c56c8b15163e1a1460c88ff0e7e335c56241f18e0e07c2301c2d917ed005e5788b0f14ce005c55a43318712310c2b0833114b50e565848ad914c22a5c56285c70729169e58487db164d165e3ed8b0c8ad71b6c3738937182607c456940bb8f1a1e3c00a40698ec615242a887810f6e14d43d980690c8a165c33286630f821f1400a86db069a0e1412284030ff21dcc1608d3303be155405d8ae914be2a54556801785b2005a2aaca59160a2b8c5688a8f154e180c53a40bb8fb602ec5498a9714d22a145cc8811191e145c54d40bb8fb602ec55182d9127502ee3ed86170176245c276868b04eb0b6413a40bb91d623d460388b5114215ac7278c3102960ee464740698a920e243b185510aaa1ecc3fd8c75173a10142018c8f002a043451c85a70dfe2abc5558aa3154e293c5428aa10a5a204437380d11cfe2acc47888f5171e212c45080bb19f629ac1ad8da9184a0c1c22383bb03be1b0c03486c48dff2e742aa87630ff6101408685a70806005451c87f718ea323c1f487730a920e242a885530a6a1ecc37f8a5d160a2c7c5738b1d15aa2a4c48b8ac106a20e5400b88f111ea2c8c0ef8b8f11421cb40158b11077633ec5d887e900d31fac3df80688dff224464788d5045e33ec1c28c3d11761f0c437884f124624e436d8931122a23ac44b86d11226086c48c88690dfe2c245818ae30e5a2b42434ca9710d22a4237fc6ff15d62b944cd8a23008e401452a817b0e9a12ec1a887a318ba0b2a37fc6171cfe1bfc52d872d14a5246648c8ae891ab2dc449d82750d1629ec52f8b07152a0d6c73f88d5171509d6460884f124623ac60b8275149639fc53a476397be165c435466f8ec62bc2310c9610cde0d944058a6115d62c9c54b8621155d250652f8fe114b924ee5758a7115d22b9c5cc8aa2924f33ec5e38733801a0a720f8c69903e119be55a8af1161e299c1b38b2d153a185c33746218d161882129c70704a614ec1bf87329233297c5838e7f1529245e52e8b051cfa2a4a489cabd1572294473f8a8684df3cec1374909897a3bca482cc7910162c9a47fc2db10e123ee2da8c8291e7120c7478c34805b2c440168ad490af0d141a188571a19040e00a810307fe3552016ca9314f200b452e48ed95a214e456648e594aa14e452c48df954a14fc55348bd960214fc58748bb987a224446048af950a29ac5518a4f005a2a82060c0c10109227e202842691332b2c16d8a9c8943128454e48919e0a2b0c3ef8b0686cf0d9c57843098612297243fc3ef1f6d1c7e38f85e690d32a243968a8a90b70ba41a28c11034a19a21e4c50116260f2215ec86b194e08a63ff87f883a7074c15e822890af00641144855902629f20e3c68f1182071c36a433186622952422c37d18b520ce36d86e90d8e07f453f434186821faa346c3e50d191d7e1ee8bd7179a2dcc3b0875e906328e451e8c730029206e5468d4b0ca2000c54e459f81ea0d5461180ed1af90a762cf829c8b7f084c2df85a10b4e023476c480d8e0e20e2404c7e71b061fa2401c06d0c79080634c820084ff0bb41778084833f1fa43f582a70d723e0a006c19f0eb2375c135800d032209fa400c7fb0ff23d1c3ffc52501fd1f9607682d2830f061c3eec42508560ae416a475f831e0dec1d58d06853b1a543ac826b0fce0644039829d08ca389a2cfc75f0fce2e9427e803285f30be404243ad8bba0eb204fc5850aba25ac58786170b5a191c2cf8adf013e0f3456583dd153a0b6c4b58d59161e191c2d686170a7233ec592898d11f22fb445f80430ac217cc5968447097200ca04fc96b161e191c2c2855d0fba2b7c135809f16491f764b58b0f0c8e16b430b85850aba167e3828dbf043e220c2cf8a9c8f9f2c6c5928ab515061e961a782d918b2313c5c5479f85d60eda3c8c2e11d0634fa3c0c5550aa602123bfc36b10b105162f0838101c605123b1c617161d105e1c28cd4846b161420b858f074208d239ccb0910222c32399c7c9009d1bfe56c89c51629) (ReplayFast.packedGroup 6 0xaf62c282bc871f1b9441943758faa21fa19ec1af0d950c9613f864e85f333ec7ab42338aa608ca0f8c01d03e10bde34584b485eb154c32942f382c618ea172c6dd1bf10b8e0448fcc8293152c0a442cf8dba1bc215cc5491cbd0ace2a68de6852f000c6a3416b8a9a0a5a06ec2f302d5021606e808482bf057c042416382c6021206dc0db0109036606c808482cf059c04240b38166021214bc54f010902c6058808482d70bd4042401b803605aa0b7c01b02dd006600c816a84bf00640b7410d80320432087c019021d08e6586864715fd07660f6823880ff33ec03f418990222c22070c07b14c101fe03f825e8107245c573407f81061f040c4808301c21d6414b807f05661d7434a86db0e0a09143e28227022a0b541c3864503b2182420a87f90ee620441714189822a1d743ad8188846734f42d040838106045612282271472199400940838106038403f875d18f61d6c34a81150313091416a8188822b179c12281c1070e089c16a87dd08520634202871f002a045400c882e810716ac070807f0fe20acc14b875d0eb61d6434a87050bc6175c0268339048a1f0c16a8189044e19140ec84150ff21e347188233088e020c6c942338c1204d444a856111d620443648ab314922bfa113c2450fee1fec3c68405002507661228daf002a1ffc417851d185e07643dc418998ea075477d8daf0ffd038607081438e0a220a070c83117be01fc3ae875b0eb2179c1ba824508020b540c4407f98f61a54070807f046615242e982f305ea328c23389b080ff038434a82b90bc201fc3db854f0a9a021416788830f7e050c3fb87f9130a043c113851d081215b2167c78f0f1a3d7444187bf10ae1fea03fc0e100fe1d7434a833d0f72383417a8085059e1e3439384970add0b3e0ec87f909a63cba15ccbdf01c1050e20887f880ff01fc38285dd08da01346b383ac82233a2408840e185660a5c63d8759029e0ae40288b71059e1fec3fc86450ee61e343ff810b03520b8c7d080e10bc2050a171cb23161a2acc5408aff15ba120c10a853f0b6a0b92167cc7b0572053c15987591ada091420280150f1a1fdc322802f10222a6c5918ab315022bfc532853115b90af63e38fdd0b1e30d407a8a528573174c2a48d9f0d6e328a159c75b07b60dec3ae8c7b043e1c1c35c818706410676215819d08490aa63138c42852f000c12fc7591ae907be2238e5a81ef03dc6888ac883db0bdc17c419b87ea0f3464087e902f31404212842303160a6c03940eb8b0a191c2568f7081931be4704407d8b0a01ec59781790bbe3d5c167807d155e0db4200886b057a1fe429280ff05d20bd408581bf03de10a41ef83e101d616c203ec07b165e0b3c0018b090b6e032403e8655163d03260bc819b0646177c03d8b2f059e000c7ab85851f2616dc4398959019101f60bc819b0646177c03d8b2f059e000c7ab85851f2616dc03e8bed180e2544064c7bd03da032454b41ed80f60a5c59740d5935a03f203ec07b1eae2cbc167800302f2177c575807d02e222dc20f8a9680fb01ec59785b7059e000c584864702f2177c575861719562eec15480f90b0a3e4c1578f431eae126c08b89fb136601f426f845709ce13845ae8b1504d6169c2f98907117e243434081bd10ee23245b3848b05c61a3c437407d80f62cbc2db82cf00062c2432381790bbe2bac30b8cab177613a415480f90b0a3e4c1578f4303363d5c24d8117147627ec4d9807d03da14bc340890f1222254c3de825f152e035401f885114fa2324376848a84bf0c8c064c6db01922cf20f6c8e711d223240f6884280fb06f403e887710f223240f6cb6710a623145b6848b05c61a3c10c825f01aa116c0f686df0392256a154c5851b9204c40018b3281231ed41a381d701210a5e01f8e3914f903ae0758cd0833b0ae414b419b80f62cbc1ab835314fa00fc54b417980f616142f2817914fa066c03d819c846b038c07e83791e063b445bb419d965e0d5c56c87030b6e28ec4fd89b3163e3db43de835712ae253c00f8b9516b21b246e0882b01f61eac3d682a90a220acc185419b95b201ec5578b1f165e3d5c1678c7910d6000c2008b270ff21914584868b0ee614fc4bd417980f616142f28ad900f62cbc2db8b1f1eda1bac7ab82cf18f2000c5938b090d1614fc3238f4311e623e443989590416000c58480430f7a0b5c1928bcb155d01ee08b85bb1ada35742d585db15f62b640108b090c8e2bac58f861712f22c5467d807a819335fc32d407b95b20084584864715d62c7c30b8979162a01ec307810880f729f458f893715d62b640108b090c2e120c0bc88f917da32ac2288449104e243c47e8b95117e191c4118539147627ec4d98e4f0be6071c0ba80a716ce207443b88dd00f60e3c261819d0336055438a80c9158a08d43b981d480f701ec2948621837a1a02307c0e7032a0a721c7c8bf0a72393c2f981c7014e20744da88dd06161b5c3c284c285df2c7c56c88a7104e3b6c4c680ef06262bea12cc0ef1db5052607086310af9051629f838e82132cc43e884ad1939003e07183810bc201440a48be3028a069412c867f022a003c177846f1d26042418e4259828a0e042f08be3034a096479e81148c0b0b64342834f0dc6366a2ddc3870b75165e5a080208b1315ac1ea8a0116ee1f9a2b5c7eb0c722dca2a8c2d903d6)) (q (ReplayFast.packedGroup 6 0x39c6768a5f0b7635b40848d810906263447782e711fa1b345ca83ad067512be0708b09095e2bea2a1c77307c614563fc87f7096b100c2ad43d387a62b9a084c10915b112ce0708b0915f62a5c257caaf199e0b4a1e1ca9514f62c1c556834f05b20e7a18eca8f149a2a14076c2d301da2e32177cb7716260a6c17d42cd8ee6218c1f1423f85d2216c18e83ff0cd10266259809882132b543ba8ad681330e8425a8099155d02d6358857e81332c7c070851515b20e8459985cd095e000c584861b164e1a2c51d89b313f61b6c3b980e703aa013c170809914fa1c1c1c28f77162a39a457581090f8a2f242e980b51de102663b983a11666075402782e1163e000c5848b270d161e0c3c28ad901c227ec25780e7008a08541aa80a315f60b343a787510e2e0bbc2e983d30a721e4442783ed110a026411f42ef8ee60e8459981d5009e000c5848b1f164e1e0c03d8a3b136627ec6248bc9072a2bac05782ef116634746618f5102a62db2166cad90ee60e8459981d5009e0b845938b1f0d1603840518afb06aa085402284af00062c2430d87830f0a01ec51d89fb01ce0b3429c8aeb0ba631245e48543015e1f8c1778966859b0b843c8886f109e0fb44b3888510861f8c11f889307860b3228ac7730e0a1c2c1d08c3d095e3ddc2598b1501c22c9c5998a7d163e000c5848515155e07540278ea1152e31242d585dd0bae3bc419c864717f9145625983a1096b153c59944b3902212be5918b310eea2caa1f1c27916650c7e37680430edd0c761ee819d063107fe2e98705015d07d60fa81ff175215fc18d846704fd07d618e81f50641080623687050bba12dc259851504010c5e24185bd1a7107d63da84af04fd021604280e596ee0f8c0fa408583ee021415380e507ca160435e8467096902162b5831f010a0c5c36240858d3202122b5c1f70b020c7e2378ca90fdd07d631c8b77054e07fc0fa831f0f6a09fc23386c483eb2ddc0ff8639054e15e436281f50109154e4098a968a9b2e5c5c5453b9612038473f8a9688e70aac20e84730afd14ce57c8ef108f114c600d81ec88231a1422a8c0911fd0ff662f8a4d06aa2a121ecc42508520f6416a43f387ea205a1f3c55b05721bf400a42b18daa0ac436743598ba6312214ec5d518fd00ae16c83f1005509d60b28b5284b703440404231989621c422a8873040f359463141f187fa0ffc00a41d18be61c6446041ab83a206ac00c41d19fce06ac00d41b18cbe156c3fd419986d20ba41a18bd10362398a095c5e11da9013e2088a51158a081c0278705053a00845608a1b13b604ac1a6836f06f60e1454f8c8f122629b402688eb0dd208545de8b59066e15345c580f30bae16fc1f9847b0dad04ae1038231009f2b1414e820704ea07442f38bdf153e2b0455b82751576120c14e8ab900422af429c820714a2013c657812b11f21c1c0f883850a76300c12d8a8703be0952095cab714a229b40228abb09062ae42d786e71436276c10a83551f023704657812b10ba23f40cc83f31bed09d655b8ac10dce0a7455c8021157a14e410381d110162b2c08a841f15861a2c408877515920d6467d84f706de2a1c13a8a9e86b32b0414e8ab910222b240108abd10162b2c10381d114a2170430b8539197e29b402284f7150e244c1ad80d111d623d40408bbd10ce06e46f28127153e03bc2008565131219c214ec20715820a7453683e706de274456281d114a20d64209c5d317bd0d661ac8ab6840311b471885331c6a1b1c038820087cf081c1f3837b13a22adc2088a51158a0a745368ac10a62174c1accabb082612341ac453198920f9e56283e7082510460e8820687cf35b4103814f156e0a745368a9f150e0d3c5628ac1042a29442988abb0ba602bc189811501de2b0c1f38eda853b0e1465f8206810b1a5c042420795822afc14e88650822081c7838ab70dc20dcc0018abd0d0a0c543e28a510ba62aec29f86471c66153e3b98862840f10444328003157a0a746b6838500ba2b143e285d31576191c6f58c79040d153610a8f81066d14be50c8f088a2315ac7808dd688232b0455f8a6d0dc621940018abd053a1a1428885ab0bc2174c2ee8a5115762adc29f8647082238cc10a877310c62a7a288c51117be2a7a288c5110f8114a622380ae8a232b045368215157e1b8c432829d158a1c444088ac918f216ec27b8ac314a22a1c63781191c890a7614e886489d3213c475856289cf323c018429d8cee0a7401084e715862b1455f8225150e16ec48988f1171e391420b8a6c89cf2ae414e84e7150e0454113824515761c8432284e90b762942274cab900422af430b8e751bb623ac54f86c906de1004610897701de3552273c75f053b008455e8ab9157e2b0455b8ac5053a185c55c853918321d0456184d1022a2aea268c61702d10a762e08ab683a30e1c5608ac51ada2ae40108abd10162b2c3e18cbf0a5636fc36d8abb156e191c0e888fd10222e54564900b09ee0a7220fc41f112103de56480f700062d8a25ac27f063d12b6200836b084507de69a81f702d5122e22a8c66883f000c7d2422b85be032c183410980062c2408480e106fe1f142d585d315f603ac09fc53f04d902a6054813f045510560b587b888231a1447940818102158a204c52d16610f6e6e687cc875b03ec26840b7800602da08cc3550231) (q (ReplayFast.packedGroup 6 0x1f4c17e80b501521f8c30a8c8b0afa14d44128d2103bb142411340b58f6602d2054c73f100a136400b87c119ba300c1e082db0f8a0d3418280c31786077c38286db070e000c45887e10d8a11bc05486410316064403681dd022a0c4c04c827101de136c10a850d902229f226dccdd1db622a45ca8f95130107764028017000607741f48811095d077621382d50b62023c04584da81531f4c1e082db05fa322c2be87b702d602a40ee825d07360fa43fd85098c8a3e8226cc38519ed128617e83fd14d60d44525449d869a3362232c811147511461748e768827117c76a857e87c7000c11180170e0e088a171c08905c636ac30843c38f6e3b2c3c043a18912142428685f2864b1d6413584f5106a1f9c232870917010aae79887e682bb02240c8818d02ba135c06042a9803a1a741f1425181ba1ee2121c09f004235d411dc3dd0ebe1a341a0419b95022cc454d8b2b12422aca04fc09f1ae9066603f86950d821afc4e3846b08c20f8a04fc09f00421c1400b8cd702c20f3464084f50c1e220c0488765054e0fa40c583a11a821fcc3ee8971070e209c087c80b0f95027e0108705002e013c6df8883012204746a08f5b101629f45308aaf0b3e2bea048c705111d005e04f80170e0a00f427a8d74802f108c6ba802106ce2bc45418b1b01222a740f5809f03322ccc0cd8017021e178c6ac823b009d066e541809f01222a740cc802106ce19bc5788b1b1b8e0dbc250819b113108ee01e8b3301222a7458d8bdf0b3218bc1f487ce83330d6c1e1410f964a1a1437181eb156a090c16c82150abe1544442823b12461e6c60b40cf83da1ee2051c5d71891024604f8b33007a1d7c048409f95062b7c155841314ce027c54e837b04a22c6c4c78b250d0a028c22888cf177a033c1058bd11cca06641ff810f064909465338adf16022c9437780a3166600f42468b0f0042152c386409f8826299c15582fd0846196419c8af116022b7c04f8b3904a20aa2228c41314ce2b7c1558b0115062ccc3b48b24882735b4209442388a200f2209c2ab15e22b7c5808b331aea027c0cb8b1b0cde05a4592425191d61b24592802104a107d607181f4855714ac56f8a8314ce17341558af11aea065c599803d161e19bc39987010a5a2c6c13989c517de36a2155c413055600f44938d74855715242e9849d08463c242d281b3055613ba25ac359015d127621184738a92174c78485a5036611ca228cc791ae9108e23d8a83131e2c6c55a85490ba60d6454e8b2518d609e630289228487090c55a40a3956a2c042de82790f561ebc051427996022ad407a8483042a32bc74889010f5a22b413c41ad835a00621f1c7370e76147c26c424385b2213a048c811167100f60488d7515e22cb45998109032e2c943458243007a2a0c20b830f15be2c0445e8d410dce0f8a01ecb25032e14ac45e803c87c7120c47d403d845e178401e41398e0a11b43c581391dd9090e5788b2502122ccc0cb8b2d0d16299c1f18a83084622346248242884704245998197165a1a2c53383e315062c3c246853f15be17742118c491539108e2ee8b2d01ce2f7c4a643e3882e0c3c56f8b01117a350474d403d97be00f2121ca67153a0d6c5928af1160222346cf854917be2ad46f28923125618144568b1b0486053c0ff80ef0625069e1bd83dd084610ac0d389a9038502462ae809107a635d44418367164a2fc401ecab5165a2ccc073803d15050f4e0cb8d74812315740108b2d01222ccc2ae80e706ce204459c83e315060f4c55a8b25007b00f426381cd009d0f8e2ae866f06ce2cb4599809116361d0436d870b164a127456f860b18310f4e2ae866f06ce2c3c58d868716661d04541851915be2c941e98a9d06d216ec11f43d395062c6c62c891d180e310c1e1c5bb14cd024636d855d1666039c3838705164a35d40108a8315be0d9c337849d0a5a17041e18a9d007a14ac1b78a67008a0d6c62180d111e223d4040884b10ce22840dc84a7024e3d340ce87dd088e03bc3b280910d890f0e36d8705004212741b38707150635d45928b2d1666039c0e6804f098e2ad43838065189107462e381d0875b1b9c293433b88f61652166ce1f103e23e213ccb01202e2ad20e8c0d1187d042608483a10ee609e43fb87f9096a0b3408481d10eea0e8413c87730ff20fa404c87c30006087c441838507850b3604c860683a302643e183870742042413c80990ee61f0c52e8003160a0d343fc83e90fee087c0ea888308060e145558c8f0ab629e457b87e51a25042604c83a116661dcc10f87f907d2000c54b8515080212ba04cc3a10a860cec57b8099032e2c1429f82cd15560f8c58e87731e261fdc07f85030ff20fa432286db01ce0cc42a7804f1792323c08488f911fa240445f8b95115a33b452e85bb1ada184c30b81d08213065c582853f163e2c743bc89f3146626ac07382d314ba16ec6b681091b020f4c4bb82af1c5a185c07c8843169a2064349882910de312c4758d8908a236946c3433b8a860b3404c877307c61fe41f487f70c8a065c2a78bc9095e0cec3ba88ab15f22ab443983ac8a9f065c050837f101a089407e8bcd062a0bba1d6c197160e14fc74382d315ae16ec52f433b87c60264198804f059a1dd455682e10a862be40cb8b070a7e28dc4d789f70ee63c4c3fb80ff0a061fe41f486450db6) (ReplayFast.packedGroup 6 0xdc1aa8337047a0b840ef81d080f324ac4568005001a279c03a8039006a00dc03c89d3101a273c04b823d03be073c4eb833705c2074667c804e839f19fc1b48c1b08a5025e00689e700ea19fc4e5880d139e0d341aa87c30f8a01944eb4079925622b44948c3b00ea01e44f1809713ae14dc1a6834f197e273a04bc075001a279c04889df006a00dc6b884d51396273c06885c7194901e64568075001a279c60d834d06de14da03ac07913fd016e1e382eb18ea0ad42ad400d80b600344f786dd13f5003603a89eb0a7e00dc01d80970c8e165448088ad00b600340e789cf0dd227ea0e7c7c3069a135441c853713a5025e02d89ff0dca27ea02dc07513d614fc01c8037007601e44ff805b1406191c2ca88f911fa22fc5ca8bd50daa1b5c4f786830d161dcc4fb807f0fa21cd430d8f2a80b701e44ff807513d614fc0068039006e00ec04b89f70d16016a04bc07913fe01d44f5853f001a00e401b803b09ea27bc342805b80b63a4203cc81313f501de20180d680eb000c503880b13f500364fd803b00721b6c03c89ef17aa24a4439830100ee274c342800d13fe00dc03a80970da616542dc8647139627ac1c08596812f14fc4f580031016281a03cc00d13fe1b6c01c803b0e0a27ec4ef85b500ea233c5de86c90daa1eac71e4077801a27fc36d8039007627bc5ea892912560c0400289fb00ae1c2c03ac9df0b6a35a202bc6db139e1c4471f835b0b76272a006c5b7001a274c3dd822313d614fc36d8039006a00dc01d8e3d1d22015c47e868506ba212c5ca89ef139e1b5c38489fb13be1e74252400d8b6e1eec11189eb0a7e1b6c01c803700763a44345868513ee27bc006880f1405015e3de8c331c79015654b81731525014e20f8b2f164229fc59484c7158d012630b8ae0807b2d8c3ef8b0c8047003c01188370091003e51d800f1016291a007c00f141e025c51f846514860e1403c807700ea015c0298055197e1f0c3e281cf0db61c2c2d58a1f03a2284c1ee854f022a00f44688e4283a3003c5078097147e11945218a3b070a1f0c3858a1f00ea01dc02a807900a6015c6ce8cbf039e1a141988a1b0f8a16ac36d8197145608b418785db022a288c50582b70a721d040e8422d8fbe01d403b805500f2014c02b8d9d0d0a289c721853f060223fa04dc3c90fd1025e4098a3a812b100443587f9017e14943ff88471e69024e17483dd1f11003e0078a3a80b30ba4049400f801e204c51f400f801e1044523400f88ca290c0078a23004228ac29c8059143e01d403b805500f2014c02b8d9d14761ba4117809701360cc427b8a1b1426170430b87df04e628bc39982b7098e285c5ef886b062e19144878680801f1194521800f032e28aa007c059143e01d403b805500f2014c02b8d9d147608bc04a800f141612341ac8a26801f1784606800e812b284c1168a0b06b60252116c059143e08b42da852b144d08b602c8a1f00ea01dc02a807900a6015c6ce8a3b0dd214ac513822d1c85025602c8a1f00ea01dc02a807900a6015c6ce8a3b0dd2025404b8a0b0b9a123451385d3015e0d9c18988d901de10fa02cc07500ee015403c805300ae36742328a4314761ba41178411148e12642dd84f71416284c1ad825b029e31e402c82b684b7025404b8a230a72185c2e2825a8823202c51d43679ca214a4721431791a6218404a80970b56390c2ed85d31416288c1ad860c84e701d403b805500f2014c02b8d9d0d0a1b8c120c5c11931016603c807700ea015c0298055039e090402c8e4484971be43de412399d206aa08fc80b001500f63f485110fd61cfc51186150915005e06884108017002c73580168017108c00b8417002e33ec00585db16362c0456f8af1166635d40cb8b0f09a22c92005cadf15e216ac00b89bf140e291c5338d7519f6065c58d8273161e0d9c3378b33007a190c4e2852d0e2a2f5c59288eb11e223d422181e90d0a306448d847f090222d442588a1159618ac39f87550eae129c6ac8bcd0fd22a7444c83bb01a207941828d6f0246047c41f85f91082002a0eec48301ea0d445ac86c91db632bc23e831704963efa05ac68515e900be287802f0152204458a8189005e1e241e087d3016a1f8c6828f6905b604542488992816b02d4054802f18061f4c1e087e105b618542378d21093a1174680868703b912762e98c8b093a1f12248c53f1a9a3372237cf69015200bc3e987e105b6318408a845d19ba1a140eec8c10a7e062205ac0a9005e1e245f687d307821f8417e81350fc6408c63087530a7502a60018f68805f20143f0802f00063e9a017c1890c3602a47b48cfb016a07745f682fd19ba1a2c4088b2700f6124408a899301d600ba0eec4db19f61e241e087d30fc61cfc40280a91ed202d460182db05fa11bc2508bc303be1b0438284d9022a077226dc78907821f4c3f180a905b61a0c34a84d9918214e429f90230ba63ef457d446f8bc2176c19c88c0816b204405a42718ff219c43c6810a816b02a42d58465117e300c3c48bed0fa60f0416d82fd06de32fc07089b313f62c2453e853b0c362c7c1ad90230fc6317472e85d315f614fc07585f305ce1392054cbdf100a1f8417e838b09b2005c00187c50f820d341c387050152225440883948153201426c80170f82337460183c105b61f141a6830501861c141c380030f12))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c0b8863915da14e4426886f1266241c68f8505044a099c131864d00090b563f587e90e7e009c06b83fb080201d45638b29165e2c843ba868b00062c2c3ed8615136e136c57e853f109a21bc499890708d1014e3f587e9004e035c1fd840115622b1c5948b210d16000c58587db14c6014c26d8afd13fa04fa029c7e90fd6009c531805301ae1014200840300063b8c5ce82d480a7035c1fd840100ea2ac45948b210d16000c58587db0c2a0a9c31c818f15da14e401880531e4e2a6216ac7e9196e0d042a485a917b60436086841d02ed035e0bc8b29165e2c843ba868b00062c2c06b8a9906f20d8c1bb8a63156229fc3748c17125221cc1698afd0ff21fec7a3855b05763eba06bc17900062c2c59487db0c2a140459780d7162e0a9c3b2863903162bb4213853905aa0dac3cb42d596421a2c55882d917320da206bcb29165e2c843ba868b0e7e1a8436e8cb70ed60a6c06b8ff315620b540e1838314fe30a462c42d59e8e36bc3fe4289800610e41d8833d0a61009e3f586150fd21cfc63c826b16e61d8458b81710316009c54c8b3d05120fec4e087290ff10a26590868500062c2c5768539158e1f7c16a84010cbe139451c828885ab0b6c0018b0b0fbe14e4212842706ea28f41b582d486eb2c843428ab10aa20da60188a7f0706298a144cb3b122a23ac6f18288804f000c5858c7915da14e43f58b73030a063c0b8826b162e18543f4873f165e06542288c2b164201d457686850dba1394733891511d6113c22b8bb703be0c841bc83770b9e298c53f8563018e009a18dc18f07ca0c6a10ec2731102087215bcf951edd08fe35183748423099c1318004834f06941a2409386d2024c0d3824d047d08361068211056d133e1f784ca872f322c1cb83128987017c46343818a46125a071c4fd1c8e11ca06dc0e301b61a5c5ab40e38bc20e0407142818502130a265c54d1bc911de3238ad088d3089428241f59ada07d2210c0e115b21734752411b8272174c2a480af1b3e11c4189811b17b504e61878201027201321fcc80105c628a478943b38a5e2eca0f9c1f302d50ae633182b8872701c423b41f5834e03f414d8b7681c7038c0fa8ba702d503ae0758afa85e703d428d82d285c703fc00a8eaf0ff504e609c820084eb09d453b428f851e1bd44f2428f94fa1b8c58f428191b60aa213ac6e9162105fe34a817f0d89076e3f387e90c6e2d720dac4691c55059634b869901b104f60b28003027a38a45f2415d96522a541a98aac827b06d41fc827502ba00740b2854b0352076c70382e3099616042bd82811df610e4036828f1daa04f421041db83520fe40b28eef0c5a10e4147863e836b0fe40ae81650a96135c7038c931dde09dc21c415d82ca07b40ae8c6507f239ca0aec1db03da152c0da81b31172057470341db8a9607b40468393036a05941dc81db05e505760b283b31ce6133c141815d00e50a0600e808b0a963bbc1408e070cf6132c77d4509919a232c17281e500be05441ac40898112059c30844e580ea213a26dcafd1eca191c0018b0a847b17ec2fb83c90c3a08f226ccd4514fe406c55844d585b20b8454d8c2b15911346402800a856f0adc13944a7963e1a1458a44a59afe1c1c39944a390762b9a24ec7051afd126679b863716ee2d743b287e8816b02d457b4491856a08b2245ca7114aa2b84566806b8dde01aa23ec25b045901ae241821501ea16f41aa8caf1d2224043d6806a88df08f406282b683bb085424182bd14a6161c80a400f801e0772002c00f000a2422232c00f000a1642102c005001e081200fc005001e007a22ec005001e3ac2229c005001e374a226c00f1ba90f6e00783da887f00146b142cb801e0b2a144c00f000a0a22215c00f000a3d42211c005001e35ba208c005001e27221e7c00f000a29121e4c0051b41009e002800f004d078e007800503c5044e002800f02250e46002800f08990d9e002882086b3001440c4317801e00146c4430b800a003c6c742b7800a207215ac00516cd0aa6002800f169909ce002800f0615096e00780051085017e007805e847b003c41e422d801e3152112c005001e3002111c00f16a1080e5428c8f13e107460a3800a839f120c2d7882283570f1c2ac40f78d5a13cc1544097835e1ffa03cc0e7032a00f203acfd5158d019e3e187c50bae1c4202bc003044900f601e80f680773b7410140398356169201bc3dd0fba00341c840358f761ef432b8a7d04962c52006c42b05361f72002c9f300ea00344f38005006a27bc37086e313be0f3c4e74035801a279c03a80050db6367c4f18039006a00dc04887c30f82277c1a685ab0bb61bbc4e589cf09aa20344eb89d305b2019a002c00d13ce01d401c803b000a1a0c345868513ee27bc03f80790dae1dcc02b8a070ef627ea02bc7f90fee2f742ad400580ea00344f38dcd1256001403c8097039e273c02b8e3f06b63a744e541cf812e373403c89ef125622b4494830100ea00344f381d10f92073c4ef41d1869a0dcc29b41cf801a279c03a80350076073a04bcdcd00f227bc4948301001a279c03a80350076274c04b83cf06fe277c0e7cc1b0f8a278c2d584a2812f01d44e98dcd00f227bc4918c45125600344f389cf012e275c1b48c0d039e306c2eb81df13c62ee44ef4097801a279c03a867f139622b40028039006a) (ReplayFast.packedGroup 6 0x115c157822b1b4a078a11cc3870852109414c85b080cb134403281430aba2f7c03c85e68287204403d4079984201e2032cbdf00ca13442eb888310d61c442ad859b08b10196295814319f613440018d27110607d45ef806510222a5c1ca835b14f9083e54480d114a50566053817502b107fe1aa81eb0c0506660018705033107d60ea836f1f620fcc42c85251481061e730806d030d03161c48a5314aa296c47286170a0d02f605e83cd0189073e5568a4f154225cc55541a3951a2be457d8aa514e62bdc25084ce83372be457d8a7303d6368c72240678e8239144f889150a7e15142a38bbd125a302c10782f700cd04d6342892482431774759408b8d0a09e460b403d807a35d2033c3591c3900f6033803d11062aca01ec00300ce00f43e085d70bba178c11c8aff026a2bbc5328ea9043e2a6a033c03d0006003c382870b16462c645408b3103362acc0458b2b1bca248c4948c4510e6391454d831106f629940338120811700f43858a811646066c55982150006003c08a823915fe022c3e28c4902b60e1c54d82f314c9022e001800f0a7e00f43858a811646066c55982150e0a2c6434285ab0bba178c09a8aef14ca3aa41e580f506aa2a6c47c87a901161354460419b807a1c2c382836f00ce01e603c808184e2089a03cc401100100f656e8003001e020453280790b9a2c64591803d022a3ddc0c4813515de14e460c41899836367c093c3850e2100f601e808100f22c64591868516622b743798a650b9a000c007823915fe2e8c29f8e330ee6315c0ea8401009e3f6c559403d810201e458c8b230d0a2cc456e86f314ca000c01e83650f4e04541fd823915fe315c719412185a62bfa040cb230006003c6b68aef0a722b742e08135070e1024598852b0f8a08e457f8f55146223f44138b19039e0be45ca890f01863c94340822700fe1a540dc80ff0a4a042c38f407994ca2cc467d8a8115ba000c00780811536087c02d837b189201e4591804f091a2bfc08a8c1b00ca2cac5778ab30a72131a040cadd14ca173467d8a81008a2cc438084090006003c17e8b23091a2bfc08a8b2b0102367c60d81ff06de111c5598da902423792040c0e715020d6c17e8003001e04d457785391cfe03440cd88f5010210041b788670372049c214842501de0a6478c834882e3298457d8aaf152e0b4c0b7c02f11f105a61768eca8197032c0698490824b02fc57b4123817e29ca066caf9017f1944323800b0006003a050c0a109a2264c05080030c8e003a050c80f09b5026620280be803f1bb400f87bc812f16dc77f400f85aa06245868099001e29d40508b0300ba2a3c04b8c7917ae04541138ae30c2a2bcc08e8645052e09c41208aa715a23aa42dd8a58812f003c53a80a116060b540c48b0d00ba2a3c0f58171009e2c245838e45122a247c5de88a1012e35b452c835b0f0e0eec3f487eb05de0dbc5538de51609025e0c48b0d0142025c1dd80ab8fd232dc1a0409781422c0c584800f05aa0624586805d151e29d45838e45123e22840b8804f05b607ac181834f015501765e681f500ba015a045c05b06f6025c045840503460f6204bcf8504be05bc13f85fc80b70dec6158c7500b6025c0ea40c586de21641fa8123179d02660078a7501422c0c3718b0480bb0dec1ee80371bae062c1a0400f80ba2c240078ae302d2185411780a11606268c1c287c319022f5c36d870b009e039c5838099187a2b443968741122a311449689390e362eb4271826704c614b431482cb0f450176007813502d1003e007831514b1003e0b4800f0c2a062407e8b0c801f003c1b98c1b1612202c005840103122c3463c8800801f02845478b0300ba2b4458286e10d0a173408b81690c2a268c5538b0906ea2bcc007891510ba233c17284eb1912111c2258125018603140668581045a05ac0e282b4824b0d4433e812486eb0e5c70d4169960a05a4571805d15a202845818b090de60c5452c8375151e0e1460d8af30906202c0c4800b161a31e44008331160e0a741f48c8d154e0e6476f437582d22b8c1bf87c31612202c0058189161a0da6288854e82d30da452c8ccd15a22c240508b031d722c140b48af286d32c141b48a8f1612028458183ab15e605a41ba43ab83122c345848369151e202c10f800b022a153a1bac3ab15a10da60508b0301a2105c56883c511e22e3c584872d160e0e1408b855d0f8a179c19ec115023d03fe78987350a3a03fa138c115048a100413840ab853a2a9a050ccfb05aa02ac547821f01421ce2055c739067a33ec3dd80d701550cf616a8cfb14ea053c6df80910e0a047452c8af3043e220c5478aa709420b6419e8b0909ea183c5838b9916090cf616c8ae3161a04d42608ea90782191463a804e85ab163400540ab96162c24405800b01560a76200886b17be1fe4400855b0b360b142c540ab96160bf4584880b00162c1414e804f05b62c1c0738a7515a21c044d18aa7069e131c10a8de50996248c494892b07d20fb41f58bed18060c0445688011b220cdc295811b015629641c48ae30aaa011462e81e1050e114a14ecb0b02e32c24198811e81af2f1c252408f839607b2029c08f011603fa013c02716521fac3f48b2f00062c8406b83fb08061004563807500a60b547718b9d02e232dc14e834082e31dd4345800316161f6c30a873f136e)) (q (ReplayFast.packedGroup 6 0x343c1758d6d1da901be0448b6480270a2410480cf002606341da87310162117c233857700dd02c61448209019e343c01c808f1946148c13d4013851208240678013086a1cc44e0858080270a2410480cf1a1e1a6c01c873b074a02c42ee801301761e3424b81cb0ae6064c0d487fa802700e405e82890412033c34d80b10bc20444203873b0112343c1d28fcf0cce004c3f681f4802715cc0c5808f036e148c00940b1851208240678ca303b2117c037c7c5024e1f0201cc209051202f42a48407025e00e4037815f019d01be2a485d3194601bc34d845f08ce10d421984731f9e16942d0814904660414292866c807304bc2a4840704120a2401c807304ea02c413b80cf83da1cbc06742778a9200e403982751a1e0bac2958ed4816302c4687869b099a2d1a01cc12f0a92101c2e9828904ee00e42bd8c8b052e059e3da81ed086a27d201cc2890a92174c097803907aa09dc03881671ce607b45b2864082cf0a242a485d3025e00e41ea827700e2101c1d381670c8100e613b83b1076a1ed40f689f516ca10ec01c412f8a92174c10482890e4a0a0c3948c9b198a033c1da829900e62d2c09782a10afe14ac70142a18ba6152421985a10c020e4a097c5d30a9215ec64584331c06169409787c4853301b44e082be85071404199427b8bba125a104c1d5050504f629f88e10b1d022613d8277027a384c77780150a3a36b404483af0411059e687816707710a5e68780b107710a3e206840b00250a261fd8283801631e413cc805007909d62e984ee83eb3da401e40bd83ea3da405e803c84e30a3c13a8b14834b06940e14267807a019466f426599ce0d02130c53b15d5097e34d872b02be0eda12ac2610761094e2bd812b0b01091629f842084771a7c20a4229809e2b1a101c00b166d080625f84bb092107f677a8185068107461e683fb18ea1fe435d87fe839f0f3463c83fb19021fa45bb86370c720a5414441b1947209140d841b38eb209ac5ae8ba508d605fa0c1c2f51ec5003e0078b0b10262c2200cc77d050606bc0c1801882cb10042b281b30441051e1fb855682371c240fe816507a20a82072c36710f5021e12a8147156a2aac0e880870766156c332811b057217743e2834d01ca2aa40e78a6b045231e462483310cbe0cb45428c8f0ff2269415d83bb084e26743f541d1828e2ad4043811b0bba2abc00180e51552073c53588df18f231241988aad01ce080a08dcaaf028e2ad40018aa701ca021c55581cf14d608a45278aa10e2212346cf8aa481cb09540438aab0452073c0268a6b149e2abc0fb8aa103a2000c553848d154a0dd4072811a83ef08042ee846d01ca07dc2bd408784a62aac11d81cf154601945598733155a1a2c3078229149e00840438aa70a7213dc19884e7150908ee5558aa9154601945598aaf04520084553880b156a097c34280870a7208ec1988a8509da2a7c60387df11fd097e5548aa300422a9c29c81cf04521c4410f88ae839f073c12acf591565073e12a830f039e065c46f41cf84aa0c3c1d18255061e2a945578229070a31e409081ce84ab2a8c1148a4f0b8a00840438aa70a722aac1c28cfb0f8a1f0c554870b04a62a842f38c19022a0cb2114cd6d15462abc1c3822915521f142f185db15420e8c5528a311555094e0a38ab484530e1c4e68aa11546019455987c50f8639ec39985db0db62aac556810907462a94345833e844308a443541f983f2009c7ab41f983f209541fd8221202507e61fd901303f22ca4110c78d1eae2d741ef806109923b1a0fcc3bb00062c2c1fd8ac70fbe100403a901307d226dc12f86631eae2e745ae83e107ba08845ff8aed03f214e4129422189be2cbc33183bb00062c2c39f82a7162613fc58b8b3d04ca14d429c82210b522bb42ea8e4d0b01099654c8b210eea2b1c3ef8075156226dc27280430f62399c3a58915124621f421682e5098a108c7e0425f8776000c58583fb158e1f7c20080752026140c1f489b715fa136c29f8f5716ba0f7426f8a9911fe1ec443a887d11c63f041cd815504c6099c23e425389ca1ec443788eb10fa094a12acd791651094e29c87db073a0e6c18b815302aa055c131826704d21924339839084832bb429c804282cb05947a0422b8976187c2f941d9968607620c3c3210632061c13f414387fa128453440a385b22c7c03d8a61162a29f40f5868507e20952032c14304be028c0328811155e2c7c12f814309a2000c00787d10a7208ac1298a7d16e20854120804f05c204540848b270d1637847ca422b90222b6403d8a610b8a2c7c12f84d10006003c29c8627162a08ac60c4261835a0eda12fc14300ca1344001800f0fa20284120881104bd03fe5508ad514de131c56b407f844e01fc34a80ff0ffe1fd40df823884bf013c001800f0a72157458f8afb155e01ec53085ad04da087c62486850bce1c1458a424189a2016c0a1cdd1028601942688003001e14e429581151a4e39fc60388110cb508ae08a8d0483c716b41a781e28287050c032855d01421f8433541dd8006003c29c8a4f14ba260c5268a4b0942078c52d821505b20b9c46087b110de213c4778c4b114a23e448388eb0906077415785f31bc636940cc84e1087e119452f81c904ca098400241e385b20b9c342801103d6230442687b1109e312c243888711f2248c5c788a111d6) (q (ReplayFast.packedGroup 6 0x9a423740ed81d22b3c2e980ed17be021c0378ad481db16cc00540e981d203b42ee8bde81db03a40768c7915b20a7408f40ed807a204456c40e99ada021c2c28013009e1eec090804d01d2177407a819718f207dc62487c502120d3413880ed07d20fbc09340ed801e021c009804f05c2161408884b3063a0e7c0768a4b1306296c0338a5c81eb1774009804f0b0a00f46ba8003001e3124408817081d3021c0908013009e0b8453780e914a603d41aa83d7001e25dc48088ad066e085456a4121870a0484529812b15120e140908ad9023e0e140908ad90f8620441b4803c825704ac16983d7001d04ae1a885850026013c3dd88f9120200bc456803d19da3fc463c83e9024f2004101402381ea1e4c75480d10c4a0ef41df802309e10446009804f0f761f7c3ec811082271fdc207855a8223003c0018202820b1a2c018410182ae0802063c0c7087d03de241853f11dd03ce07480f314ad03a62da80e881e7173456740f18006003a074c5b914a5039e52d81351495036e00780c514b903663e288310bcd033e11e86190bed023638e82110e35022606b803c80df0224037808d0ba61f140c48385093202f453e408d80de2b3c57d8a73070a35b43e18a57017a20042a783e9151a0d4404640bd902200f2046ca7319f6023457c8afb15ea1d0429686e70212267c009804f0006003c3ef82e11942086c10c80bd066a03c407980b1040a0bdc25e892f0a2502f657c8afb14e633ec57a87410212267c009804f0006003c3ef88a51152300c497893d1dce401c5d687a30a9e12ec1318a8d18ba0b2a058c21904361b9c34580f101e60814111888b0a8a12fc22584311251023657d86e70212267c57c8013009e000c00787df05c20284324864d007a20042a783e9151a0d44650821b043209cc1e480430e96229410280f1066901be037808998f204544c9803c80df08bc191801300de00f4084808910020fa423c8d6d09ee0ff2044c22f1b3e1264388406f842a264c046811706aa01bc3778088811b2044070406f8ba60854009804f022e0d540378c49152a02bc0178313114a0962044c5d30026013c1708c49015e2a24189802f050901be08485d3042a004c02782e11f2a24ac456833701de0c4c25a406385c206ec07983ed02aa0cdc453884880330bdc14383011269004e0098063017a01bc00c81970662058400583e9101612ba031c0630112004e0098d74811339ac2f0838519020bbc66b404180820672009c01900260222037c019002601bc6ba808987f62002037c1cd0662047c54b405b91f2263200cc01900b6174c0378083807a0194811406f8042004c1e680aa80b701bc00c801300b6065c0e6852b079a32040b08cd701562ddc6588cb70a92062414a80890826095411d405b80de006405e8087071600f4032808315d624fc5738a7115ca016c0898a8a8107020c6ba40898a9202f417581ed17b616942478433015d020e2a48019017a31d46b681890cca020c0f68bdb02021692041c1d518ea156c1608d6d07f6016c2a483b90762380c13a8efa80df018c2e98e6a80c7336c032803d03d2320200cccfb0a560064010800f0026039c084806f0a72019401e81cd079a145c0b08cd703fa024400583e907ee01a432580630fe633944b8896f076e110c16b808300862462037c019204600f428b801b997a002a00cc5490ba6006400e84670566328c00d806f05860222037c57f00e20a0c06d401b8ba600642a484670afe328c34b8cc51da900662a480630a9200647e985d30afe07b42388d9e8033174c2a48bb30b4a14840a784948027004c05e80870716006401e806519b629c4037808d15ca006c545811315d50236058808d001502c605e808700de006401e80650026336c010805b022a066408e807f0915023600c827880df006401e806500262b9a00dc019007a01940098cdb00420bac1e38cf91b7a0a443cf83b1035603a40c0801b035a036200cccd700320734009802114022d2c03782ab030a02343dc8265076e1e0439481d5004202f400583e90153202c259408d96960aac0c28a01017a1edc0548729076a0b1c05880cf0f32023429285230071033e00980a916960aac0c28a010e520ed405882c707d20b5c0c581e90ec21d640108d41023a003c00587d70ee6073405e80870f761e643ee83870a0636543f9834d1eb602d46af89710002104418440b18f1a0a3a054cb4b0556004c0f48019140201bc0f681610752051c269873c80df1ed412f40398b4216a42ed8bda803300645008b4b0cc2061415540198026008413e80f70fcd004e2c48289002605ac2a58019007a089c2684013880e00e4009820902c602ec2c48d748073004c1448d0f0d360ebc01c873b086a01bc4e08e0080df004c68783af0d3600e439d8435099a101c03782eb04a6162432040398026343c1d78289007227042808b4b011300f405486408073343c1758013007216042bd8181025500e6231845f08ce00e4039829b011215f468782eb02763b52044cd0f00260e9c14485e11982109a01cc06d0b121dc2009c2090512033c68782eb00261ca41da8b130072118c21c40398b0215ec0c6812a80270a2410480cf1a1e101c0098089016215fc2c08589007102c6231816700e500e62ee806f0072343c10485730c8213341c0808e81130a2410480cf0026) (ReplayFast.packedGroup 6 0x424d80510b82185c0278533009230b42b185611bc6030c224805312161a040dc814101de31dc6da405396b21b248088d3f055e0832024c0010026013c47588f516b21b2480888a1066a34fc71682af17c203e41064021810e019401e8111002612844a08ddb0a650036032803d0aba005c67d8733001e14e4009829d191e044404380550212000424d8b711e6e14b42e086170a5601a4250894117ee0344621803103be2fd44788683077624f43dc83410fd238dc0c5873f001a2ec43d187bf0592109c44f840317b6156c2d14017801e019401e855d0016005c00e8cfb0e66202c2ae800f0a72004c0278b1f04c22a5c593900311d5005e00580010b8214e40888013009e202c58f80e1002e2a5a00ec80b162900060008ad9023e022c0008acd00ca00f40248115003a153c10f401d80920454000808b159a0194010838914a6004c027801d05c20c8c01e8197001e185c4768ad902222a24107835117ea0eec0558cfb01fd0126000802114a600740458acd00ca00f40cb8acf0bce11dc6ed8c49151100860458001159a019401e852b00421014171850307d2065c56784770c0e1b6c7fd8013009e0074170832311da003c56c899702222b540118ad319f601fc07f402385ce185c342813d118221c41e78c4b01f60cac491887508ae0b3c5b582810be5008600e800101162b34032803d0a563fec1c386070026013c1708197001e185c47681110ff21fec29287ff021606fc2148239049e33ec0a08ad515a6030c34284e8803b00040438d8d0802220c43587f90a4a007429582210216014c0b281bf1976355200ec08b0002021c6c680d90539000600e8001010e2f7c2eb80788003000400e808b00421c2c033802309ee3124188803d0b56019405080e88047022c00e87f100ce0ce400080210e160444009804f0122020c2dd8f5b0046027c0248071151901267ad87f10672027c0748003001e012452b8617014501266ed8048813f004c02782e10c8a089c04f404995ea01240ff40238116004c0278a730246292c534802314e1024619181430bc6056a033c5bb0bae1f14045801d0002008408a8109187a175c624870b0db6004c02782e10006003c088834d01ea020c05583bb00ce14e402a802b01cd019e4cd8ae514e22a2c575806715d10086359888f0026013c17087f10672008432287c3044e0e1404f402181221fc419c821f0026013c1708323000604447ad8021007a1f0c1a68385018e02ac1dd8b9f019a2b845728a5515d2353c5fe40cd86462d24066879314b627c452540cd95ea295c068819a818f1fc419c821f004200f43e183851eb602445eb80e90c2a028c57a8a5703fe29ca051c3230222376c0ee859d14b502463f88339043e0444009804f151a206c54586070b5a01c65268d5f04d9000600e8003001e1fc404581110026013c3508cfb1b7e1c140488883043e3d6c19c8087191e008401e8f37093a1854038809f00022a344c58a4d152a2ff41e586930d2223e45f688bf1e92158c11580c6813f04440758123019a2e6409240018f860d344418013043e323c7ad87bb000201c43f88339010e008401e8f370c2a33ec001800f0222013c04f8a5714e62be40688e7f17ee2fd447581e103ce0efc45a85f30202393a04fc21f0fe20ce44418087004200f40098c8f00e233ec0888ddb12820382038c21f0fe20ce44418013191e33ec088893a80433d6c009804f00ca02845708a55151605bc611401d8116007467d809e803b022c0768c211106028c08780210016099c2dd8bdf0956350406e811900e20f7c1f08f190242227400e8c2f03ae0942090c36f068a0694416407186de01c45eb87ef001a32dc0e183ff034d01c617d8f1900e2200a06ec36f0f6a1edc06e8d5316ba20241a087eb0316003208ccf5b004204741b78343068e0fa407781190242202c09841218042044447c882717da25c448b8b7904c10466010800f0222004c0278ae109462a2c16d813c821f308412140ed8116028c00585bb01da202c25340ed804204740058013009e021c1708111118223e408740e9804204740888013009e2b8452a84a304d9028e6438021001e002c04385d71cd6312465e8539101604440518a96811703a407685dd01160464624800b04f2002c2ee8013009e065c63c830f027235b43e28bdf04e2003c1a68087191e192c07a8905101608fc53e41198116002c2ee82571892004c73c804f18f235b45ef8e6b0345022e2ee8bdf1ada31240438d17029e1f0436d808b151a2bec52b8a7315ea2bdc10a81eb1022046401e8e4518f22be2045c5dd0f821b6c3e2834d029e345c624801317be323c0438d6d0006003c2a48115021203d40908a7d162a022c54b41218bba2f7c0438003001e35b46248013191e345c0a787c5069a045407a8c3d021215243e086db0222013c093898714ee29ec3a08121088e12a45fd8e670b4a24542a3854501de2ef44968b59066a3e5417b83ed044504862ee8c49029e35b408a8549194615fc2098120824f17745ef80870006003c6b68c490026323c68b814f0f8a0d3408a80f5187a04242a487c10db6305c10a892b115a0cdc0778bd3091e12a4651857f02430274059823a81eb04240888013009e26ac58f8b1114ba2a4c53c8b1d03d6391448a891f125a22844818bad1b220c1c62e84bf0976)))) (q (q (ReplayFast.packedGroup 6 0x18dc0da409f942a006204acd31005d024e42a805481230654005408b88c2396a044c10706e1000600081f8810f0004120408380020572040c00109b101fe00084da804f0004013407b8002139203cc0010b0501d6000807480e30004707406f80020e3a035c0010bfd01a600085ce80cf00040964065800236ca031c001202501760008f4480b7000459f4059800235ca02ac00114fd014e00089b680a300042f4404f80022ca2024c0011561011e0008b2e808b000459a404380022b6a020c00115f900f60008b3a807300042f6402f80022bb2016c001153100860008a62803b0004389401b80022c8200cc001162d005e000870e8027000459e400d80022ac457e8777158d002e0008f56800700044db8ac71652055c0a982008003000458f8003007a006c08f400399ba000600580010936000c11780130e22006401e800d002e0dec60d89928017000424d8003045e004c3888019007a002c377800d0f7616142de80a1003a080c1f1800f0a7e01ac61a808711fa01642008081172a082c62b82b6803b000424d8003045e004c3888ce30033005c042800c8027087c00640038006002e009800b10160382009c0e1003602f2001c01300060064001853f07a6003a001c00d002e0dec001800f003614fc60d8ee68027045c006801706f6000424d8013003a087c0378c1b010e29cc02c82e90802092420d8120803b004c00cc00b001a005c1bd8c1b1111004e08b8013009e0074005801907de021c0fa800d0126087a00ec00d003600f400e868518c22034286401d8002120c2de800d0b0a006c01e80a1186a23f45ca811111f2087c36d8003001e22fc30d85f3038e004c02785f502aa38cc7ed88f30562142c10e401b801a087c1b4801680331fc400b8001022202fc74388271aea24144b88fb6802f005c03d811f001a020c1ee821f032e006400b837b00ba0d040e080411089006600b8083001a0dec10f83dd015a2f3200bc00d06f6005c032803d043e0f7400c8cfb030e1ae45e640198002126c006801700ca00f462485e70032045402b401980160074006801700ca00f410f800b032e003c29c800109361b6c1ee838906f60444197868512b9005e006800109361eec5758cbd0406312410f85e7022a20442a7803c801b0f5c000849b0f76003c00680171516008400d80190c8a192c1018115005a2e7414e87f70a563d1c0348039021a16a2016c1150026013c16d8cfb0a5629c452a835b15ce2ba4575829d0ff6021c1f484ca8037005c2d58001093635741c44019801a005c545801b0032408c01e401980422bac19e8aeb023e2bac023810915d200842958a550002126c0bd8ae715ca1b842518013009e0b6c4cd800f053a02ac04383bb16ba0d4426f89a514e20e1400c802f170e1b3c2a2802d124500be1a880010dc2004c02782db0222120423f849f005a399c35289230a8e2e3c7ca84c5046e0814058830b03760fb40d0401986a200043708013009e0b6c08880191d1611fc016885f114a248c49c8f950f4602c4164833502520fa46b5402d988a300c451874d1cba31740f284908037003400b8a8b00422b9c0078001093600b4811803d0a5633ec06b817b02122dc452a8a71008a006c14e802f1d15006e0068017003500be538835b15d2000424d8b7102122bac009804f05b62b9c4cd8111010e24ec05c8c170996151c031892b07d6081413481e1039100b60108f91022a002c06b82788043004c02782db15ce003c000849b022204745708ffb1a9230d447c8043118200bc57480890945005e00780010936044400987bb002e00b4101802118f21264400829d021230f41f48087191e12cc02483ad00dd01263dd802d0406008463c829d010e126461e80170002126c6b680f3001e0444009804f024a2bdc09f8a5c8043005c01e8811001e008466e402d8026013c016808707de005c054402d801e192c3f880170002126c13c8c7911061b6c405824515f500860008013009e2a5c57d802f00b5005e2e98bdf0a56005c0058087001e192c2e98001093602bc18980ef04f2004c02783ef022231e43e28109069a23dc3f940178ba61614000849b1ada2f7c6cf80af010e0dd4071806f0932337401e400d8aba003c29c8001002e003458f8261152e23ac60386c9131a2bec08a829d0cb5003600680010a5a005c0078617004200b411381150c8a01245468a9112f22a4a024c55d1cd6000424d85e7022e0e143e185c1001e004c02782db009202d412380531b6a014407780870aca092404a40538002170430b85390222004c02788f9104e2fb445f890f0ac227146f18da51c9e1a042248b1102aa06f434780e480a302d400085c1001e185c29c855d0936004c02782071c5a36d415789c50d1203e44758bed06ce22d4486887b11c61882024c0010b82003c30b855d0a72126c0888230805b005c00085c1001e185c2ae853909360444009829d187a323c4608871189623e46038455040e158c5888a910a5603440624021801a005c00786170aba14e4000849b0222004c38888830f82181c0438c8f0bce00b406d811502e630f4018400d800214b4032803d002e15740078539093604440098cfb0e662dc4084829d010e323c02a800d07f2027c400850307d20084024834f14e629e40a28a7a80930e1c2ae85390026323c088808700aa) (ReplayFast.packedGroup 6 0x22e02e80f10fe231e40d88339012e07443de8ac5196a254203bcc7903b632dc2e880a1008a1dac2ad808b1a6e01da01bc379006d02365758b27163e2b1454b8a7d0a720b6c02f831e810f37ec38e40838036012416c808680cb1d5422b849300c902062518cb515710046324801080e71d643f3826b03221a5439b873505262e94039402983d61f6c29c86870f7a03244a882dd05be31145f6874d0d5200a4035c5390c46385a032c53908ae38ea031c685163d01865698af5131a2c42025c647057901164ee85a280471b8c00d40118c9a0aa2007c0b302ed0006000800a8013063c007400180022d7400480bc801f17640258b61015100060228637012a003c29c80650002011c049802d05b2014c00d806100c608a43ef805d036606c404f8013008201fc01e8685027a004419484870045018e0048cd680c3019400d8637012a003c29c861509be024c01682d90012020c00387750d161f6c437884f120e24c468f8cd7000712fc3ed80070e3a23ac29c8053045209a41318225000600943268563011a19d41df817c808b00243f3400180ba011403280090036335c078806504521f7c022800903b6025402386170086170429c8093005a0b6402986e70a0e006479b802707762d745d284fd02fe020c04387750d16248c368886f00020c9c7728316808b0194022400980c2024c1af80090059018602e800b01e2019404080410a7e029c0318043012600b416c804700c231e402c80710fb621345ca876d0035018607880a700c601ac0328043012600b416c809f0e7e02545da804f00c2009a040c0f1014e018c03580650086024c01682d9013e1cfc0408095176a06c40274045808e204402240818a9217540058067804e0a0c5ae406380ca00b4053809f0e7e024c24d805d01e2018c041876700e202042c2801300ce00bc0508b5d004d019e023801b0eea1f6c16c80530aba14e430b8087109e21c43d88e67170e248c48a887508ae113c1d08067098a1a9c465832b0a1214f41ac408180ba03c403180830fb6019405380710ece0d340408093005a0b64023809f0e7e010403f853f10de213442788c1121e2e3c47588f9015a06e405c8095007a185c2b1868105fe1e8435340b98096177c0138b5d1626106427d8a0901ce10f469287fa815b03c429f804b015a00bc2ef80270b922d7407784fb06762822056c53f0c2e16b46da856301de1bda031c065069a029c02e80f1012600b416c804700a6027c0058c791696018404a81c1084a14e4009801b07d2018c1fd81b10a0608a4020807f007a1f7c01140a98bb21722053c09300ba03741a9800b014b0a9c1f0802681471764675409380ca0122045c0b901420b4420182a280df0704078804b01521c2479b80c5054e01cc052810309f212dc2588cd70f661ed434b813702662e7406a80c080cb03744098f0a80bf0d74049400986a20082003c0e10032037c0228499009e006c02387450e8e038406f80450d16040410180f10fb603b439f802f0c2e016c00380430b82002400d80470dce03c40178539009e1dd434587db004e2f341e6802d0056012403d80870e9623ac491847f0ac61314012402b90d6100408980ad1e690026078802f0a72006c34587db00a600840138bcd07760f34016802b045239fc02488eb10d622d408440078936040410180e101da03c402787db00361a2c02387470e8a016c2c2802f0c2e14e43ba80df008a0064029873f010e213c438886f124623ac43a8931000e16ac03480090ace030c02f86450c9a192407f81c500ca03d4069802d0b2605a42358ca880cb126c29c87750d161f6c5f588c904b601942fc84bf004a1224016888b01461ba402a40658fb617c46e7815880bf030c07886170a721f6c02985f31c9e052c0538175040207143c080ff011604247b180c103da08a2004c04f0036011c2c2849b000e14e434587db10e221d430b877500a619cc2f98e4f097e12f422d88c3118e232402f8489029a054436c825b042e02fa003c7db0d1614e4437893110e221d442788eb0c2e1dd40298c4b0ac60194326864900de001c00484bf085a17e439186d902ea0ab41c8406f888e0064029845b1186231c464805f0912034c445806f0059019629c87db0be6393c25f80f680b700bc30b85390036014c020807f00ca00f408382e7120e213c02d8e4f11d6126c2b180f788b605d4261405b80fe010c020805b01ed042607886170a721f6c322855b1c9e17cc47182a502aa0012083c03d1895040e34c8c9e82031fc402e408b80361a5c230848f01161afc5a280550db6305c02440ff8f0236642d186fd030503d63a38745045903b607680df008903b639f8cd701da08a2079c68704d2079410c81c881db0b6c5e6802c81d307c47a740d5835e0352073c5df1871038635080e081cb121422782cc81c71aac53e870315b1038602780470e82006206fc04f0e86011a06ec5530059036e41881d10365026e16b8c8f079a026a06cc5ef0c79035e2f784dc81ab17bc0b6400f8c66003a068c3fb0efe0bc41a581d3077102363ed808c803f0d5c00f40cd886a17aa065c4010441031e1b68102804b009406540c58e12037a014c02908b902fe014843e817b1fa400540b98a920f9a058c3dd01a902be5898178815b0b1413740ab8fb60bda054c70903f5028e1be811a8143)) (q (ReplayFast.packedGroup 6 0x78a003c0f1000a006401680090092000c02a8007009e01c43ed80230aa10026007800d0012000c016805d01e2126479b8027005e18545ae83cd0a722e9427e822900661f7c16d804f002200ac00d8105004100460018030801b0024001805504e2006402e80f110d6004401681eb001a001c02780710d4e245448e8c07002601040158063004239fc017401388021fe429280f10b0a14fc065810b105206bc0688228801b21ac20087f90a4a03c43f8800300aa28f463c81b1018e0ce401781d10042185c114835b05b62fda001c0030012011c020800d0d42040410180f109323cdc0528011004e14fc044802916ba0f3426f84f309fa08a40bf87df0036001c027868b0eea021c131805a801b002400681010112080a006c0090032006c342801300060104029804700920034003804f0eea040410180f10a7e1f6c008802d00020b6400a874b06c223044268e670aba073c2438485114a24cc114844d120610ac462842e802b00240248011005a0b6400080f10fb614fc023801b0eea1a1401780830e9621343d88e67124612145c788a108ae13143a68025060a0eec013401180120f74013400d8012012400c801b0d0a004c001804100a6011c0088101040603c463c81d10a7e01fc01e802f045201d403286170fbe3f6c072800d00f6230409e8487007e2454475892301f603e401682e500d60f6a008c00900360104023804318f200bc03f8a308007000c007c00907ba009c02e4003801200b4023805d01e202240d880490036001c02782d90d161f6c3ba800f09323cdc01780270c2a14e45ae83cd10de213c26f89071262000c68f400f8012011c02e801b0362013c3ba80f10fb61a2c016808900920b6400380190026003c01785390c2e021c437884f0e96399c12e8907126211ec22384571a3e000c25c808f1d75003e02e81b10012076c2a4802700ce32dc03b8b5d1626175400740098022017400280b107ba03f407887f100120364036818b0fba00dc1a68069002a0ce400b801f102629f458f831f164d007e02e8009000a005c02b801101fa02c407880d9031600dc00a80510fe20ce4034804d07ba01b43ee834d030a30ac0c78bbf179a0b5c2b8819f1f061af468180e30f7a253c364804a802f0014008805d01fa02c4078800901b2062c01b801500a21fc419c8069009a0f7403687dd069a0614615818f177e2f3439f86150eb202441388035002e25444a78c450d92007c16b87ad1f06077c01d8d030d4e018200fcbed00a201a404088c10ac202d42238d0300950056002801100ba03f405880f1001203640c58037031e2efc1ee806d0fba2f340d880570786007c3dc801504fe10cc2308039008a16943328bda803f1ed435a8f82802b01740d88011000a02c407887b904fe0c34361801d091e1114066851f01ad0026008805d000a021463c8009069a0d8c00a8097039e30f420f8813162a29f458f8afb155e2b144f6824a802b001402e800906c62f3407e8b77053e0a6c0f9823518f202c41ee80150fee2e7402285a91e8e15d45ed8fc6802b156c33284031f5d004602e8005016203f407883770012036402e800501fa2f341bb80af0806101400a83fb07ba0c6c0c787b51e4e400465b882f01761fda004cbcd01fa08d4177400580ba03c43f880dd000a126479b800900be004404b8339006200a440989b314fa2c7c57d8aaf063e007c593877300e500c620080cb0ff23d1c27a80db0039004602e80dd0012017c0028f37093203c40d8881314fa2c7c5758b270b8614e4046831f016e0042004c05d000a3cdc30a849901ba03c43f880890012025c19c802910262abc58f8afb15d603ac7548a6100fa00c459387db0d1623bc625847b03de3db2018c49909ea01cc05d8325049a0262014cc8f00230fec04d400980ba001404480011e6e185424c80dd01e206c40048813155e2c9c58f8aeb05b21f6c345853910e200c44608c0714c225442b183830f7a030c3a4806f0145002679b84990b5601a423a838300de002467540058052017400280b708021fe47a3886b002203c43ff802b00c601a4409808c80c710043fc8f4710d61ffc01585250f2a0aec0ed8549196e03a45ae8b130142003e27f8079013a3b5400740298022005c02e800510d610043fc85250ee6037402f827101e21fc44188c79147a025c19c80c7006a01340288957172a018c0148bab102611ec109863480532b940148a5a80c72b9c52e80298c2e1102002c05d01ba004402f827101e2018c4098b15155e29f45938029000a2baa014c5c30051001616c8b1f136603c40ed81cf0e7e2b144d287a518b20efc1de83e907d60fb41c689150ff2001449687730a81018e02e80dd0022017c13881b103a2204c6478b1500c6022a008c05d0022022643584010ff214940498f470f2a1ffc04482d10ad20a2c256409386d6100443587f90a4a20c451e80bb17ae042c0d480af068a3afc21284370e7613cc5ae401180ba03c4409800101ba2abc16c8013162a2c7c342808b164e1f6c0088aeb0b8614e440a40119026000402e80dd155e0b640098b15163e1a140458b27136603c40ed81cf0e7e2b1400887bd012e172c2a4807715b100463ed868505b225444ab895b188a300c45888bf125e230446b8b9501e60a340558547046e0d64185842b0022033c1ce83bf0401) (q (ReplayFast.packedGroup 2 0x17424c800d00b200640238027045207ac72283bb17d1001e0028003000e01740068011009e13d40d9801c80230014017805d01e214e4016800900920b6400180550fb6011c5cc801a801b0f340134007800a00bc016800300aa002402480530032017407886170a72001c0d881d10036010403f82290fbe) (ReplayFast.packedGroup 0 0x16003c00480030002001402a802d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223141 : (runProg 6 (evenMask 217) (s2223141,get4 s2223141 0) p2223141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h48 h58 h59 h64 h96 h112 h115 h120 h122 h123 h125
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223141 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3265 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,Z3974,Z892,Z892⟩,(R u96 Z1567 96),Z2306⟩,⟨⟨(R u71 Z302 71),Z3501,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z4046,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,(R u48 Z2457 48)⟩,⟨⟨Z504,Z3724,Z504,Z504⟩,⟨Z1290,Z4131,Z1290,Z1290⟩,(R u70 Z1951 70),Z2666⟩,⟨⟨(R u70 Z664 70),Z3902,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R Z2168 u122 122),Z2817⟩⟩,⟨⟨⟨Z35,Z3323,Z35,Z35⟩,⟨Z925,Z3992,Z925,Z925⟩,(R u96 Z1634 96),Z2335⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3570,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4065,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1820,Z2541⟩,⟨⟨Z537,Z3784,Z537,Z537⟩,⟨(R Z1321 u122 122),(R Z4155 u115 115),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2002 71),Z2724⟩,⟨⟨Z709,Z3920,Z709,Z709⟩,Z1456,(R Z2217 u123 123),(R u64 Z2876 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z4010,Z977,Z977⟩,(R u65 Z1684 65),(R Z2379 u112 112)⟩,⟨⟨Z417,Z3629,Z417,Z417⟩,⟨(R u71 Z1152 71),(R Z4084 u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1874 u5 5),(R Z2589 u122 122)⟩,⟨⟨Z574,Z3833,Z574,Z574⟩,Z1365,(R u57 Z2078 57),Z2754⟩,⟨⟨(R u96 Z777 96),Z3938,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1488,(R u48 Z2234 48),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3434,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1011,(R Z4028 u120 120),Z1011,Z1011⟩,Z1722,Z2424⟩,⟨⟨Z460,Z3670,Z460,Z460⟩,⟨(R u57 Z1229 57),Z4113,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1912 6),Z2650⟩,⟨⟨Z616,Z3873,Z616,Z616⟩,Z1395,(R Z2138 u58 58),Z2788⟩,⟨⟨Z847,Z3956,Z847,Z847⟩,(R u96 Z1523 96),Z2265,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 (R u48 Z3270 48) 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z3978,Z897,Z897⟩,Z1573,Z2317⟩,⟨⟨(R u71 Z310 71),Z3512,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4051,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1768,(R u57 Z2497 57)⟩,⟨⟨Z516,Z3739,Z516,Z516⟩,⟨(R Z1294 u58 58),(R Z4136 u120 120),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1971 7),Z2689⟩,⟨⟨(R u70 Z673 70),Z3906,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,Z2183,Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3331,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z947 u115 115),Z3996,(R Z947 u115 115),(R Z947 u115 115)⟩,(R (R u96 Z1638 96) u128 128),(R u48 Z2342 48)⟩,⟨⟨(R u1 Z379 1),Z3577,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4070,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1828,(R Z2565 u58 58)⟩,⟨⟨Z552,Z3791,Z552,Z552⟩,⟨Z1328,Z4159,Z1328,Z1328⟩,(R u48 Z2016 48),Z2730⟩,⟨⟨(R u71 Z721 71),Z3926,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,(R Z2222 u123 123),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z164,Z3386,Z164,Z164⟩,⟨Z984,Z4014,Z984,Z984⟩,Z1695,(R u48 Z2384 48)⟩,⟨⟨Z428,Z3642,Z428,Z428⟩,⟨Z1163,Z4088,Z1163,Z1163⟩,Z1881,Z2598⟩,⟨⟨Z579,Z3840,Z579,Z579⟩,(R Z1373 u123 123),(R u121 Z2093 121),Z2758⟩,⟨⟨Z814,Z3942,Z814,Z814⟩,(R u96 Z1509 96),Z2239,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3441,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z4032,Z1022,Z1022⟩,Z1730,(R Z2430 u112 112)⟩,⟨⟨Z469,Z3690,Z469,Z469⟩,⟨(R u121 Z1246 121),Z4118,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1920 6),Z2654⟩,⟨⟨(R Z627 u69 69),Z3877,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,(R Z2143 u58 58),(R Z2801 u120 120)⟩,⟨⟨Z858,Z3960,Z858,Z858⟩,Z1534,(R Z2272 u112 112),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u48 Z3278 48) 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3982,Z903,Z903⟩,Z1579,(R Z2327 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3522,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,(R u57 Z2505 57)⟩,⟨⟨Z524,Z3762,Z524,Z524⟩,⟨Z1301,(R Z4147 u115 115),Z1301,Z1301⟩,(R u7 Z1978 7),(R (R Z2696 u115 115) u120 120)⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1434,(R Z2194 u59 59),(R (R Z2853 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z954,Z4002,Z954,Z954⟩,Z1661,Z2362⟩,⟨⟨(R u65 Z399 65),Z3591,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4074,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1848,Z2570⟩,⟨⟨Z557,Z3805,Z557,Z557⟩,⟨Z1339,(R Z4163 u120 120),Z1339,Z1339⟩,Z2038,Z2742⟩,⟨⟨(R u71 Z729 71),Z3930,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),Z2226,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z190,Z3412,Z190,Z190⟩,⟨Z998,Z4018,Z998,Z998⟩,Z1704,(R u48 Z2388 48)⟩,⟨⟨Z437,Z3653,Z437,Z437⟩,⟨(R u96 Z1194 96),Z4104,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1889,(R Z2616 u59 59)⟩,⟨⟨Z587,Z3859,Z587,Z587⟩,Z1378,(R u121 Z2102 121),Z2762⟩,⟨⟨(R u65 Z828 65),Z3946,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,Z2251,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3454,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4037,Z1034,Z1034⟩,Z1741,(R u64 (R u48 Z2438 48) 64)⟩,⟨⟨Z477,Z3712,Z477,Z477⟩,⟨(R u121 Z1255 121),Z4122,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1938 70),Z2658⟩,⟨⟨Z633,Z3883,Z633,Z633⟩,Z1409,Z2150,(R Z2805 u120 120)⟩,⟨⟨Z875,Z3966,Z875,Z875⟩,Z1552,Z2291,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3986,Z913,Z913⟩,(R u96 Z1616 96),(R u48 Z2331 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3564,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4060,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1798 u115 115),(R u121 Z2523 121)⟩,⟨⟨Z529,Z3778,Z529,Z529⟩,⟨(R Z1317 u122 122),Z4151,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1994 71),Z2712⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1448,Z2200,(R (R Z2857 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3372,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z4006,Z972,Z972⟩,(R u65 Z1676 65),Z2374⟩,⟨⟨(R u65 Z408 65),Z3602,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1144 71),Z4079,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1852,Z2580⟩,⟨⟨Z567,Z3827,Z567,Z567⟩,⟨(R Z1347 u59 59),Z4167,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2070 57),(R Z2750 u125 125)⟩,⟨⟨Z739,Z3934,Z739,Z739⟩,(R Z1480 u125 125),(R u48 Z2230 48),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3425,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1002,Z4023,Z1002,Z1002⟩,Z1715,Z2419⟩,⟨⟨Z450,Z3660,Z450,Z450⟩,⟨(R u57 Z1220 57),(R Z4109 u120 120),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1900 u69 69),(R Z2620 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3863,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1385,(R u121 Z2109 121),Z2784⟩,⟨⟨(R u65 Z835 65),Z3950,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1518 96),Z2258,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3470,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,(R Z4042 u115 115),Z1041,Z1041⟩,Z1745,(R u64 (R u48 Z2445 48) 64)⟩,⟨⟨Z490,Z3718,Z490,Z490⟩,⟨(R u121 Z1261 121),Z4127,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1946 70),Z2662⟩,⟨⟨(R u6 Z647 6),Z3898,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1413 96),Z2161,Z2810⟩,⟨⟨Z882,Z3970,Z882,Z882⟩,(R u96 Z1563 96),Z2301,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3266 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z3975,Z894,Z894⟩,(R u96 Z1569 96),Z2307⟩,⟨⟨(R u71 Z303 71),Z3503,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4047,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,Z2488⟩,⟨⟨Z506,Z3733,Z506,Z506⟩,⟨(R Z1291 u58 58),Z4133,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1958,Z2667⟩,⟨⟨(R u70 Z667 70),Z3903,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1418 96),(R Z2169 u122 122),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3324,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z3993,Z926,Z926⟩,(R (R u96 Z1635 96) u128 128),Z2336⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3572,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4066,Z1105,Z1105⟩,Z1823,Z2560⟩,⟨⟨Z544,Z3786,Z544,Z544⟩,⟨Z1322,(R Z4156 u115 115),Z1322,Z1322⟩,(R u71 Z2003 71),Z2726⟩,⟨⟨(R u71 Z714 71),Z3921,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,(R Z2219 u123 123),Z2882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4011,Z978,Z978⟩,(R u65 Z1685 65),(R Z2381 u112 112)⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,⟨(R u71 Z1153 71),Z4085,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1875 u5 5),(R Z2591 u122 122)⟩,⟨⟨Z575,Z3835,Z575,Z575⟩,(R Z1370 u123 123),(R u57 Z2080 57),Z2755⟩,⟨⟨(R Z787 u112 112),Z3939,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1490,(R u48 Z2235 48),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3436,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z4029,Z1013,Z1013⟩,Z1724,Z2425⟩,⟨⟨Z463,Z3680,Z463,Z463⟩,⟨(R u57 Z1231 57),Z4114,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1914 6),Z2651⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,(R u96 Z1402 96),(R Z2140 u58 58),Z2796⟩,⟨⟨Z849,Z3957,Z849,Z849⟩,Z1525,Z2269,(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 (R u48 Z3272 48) 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3979,Z898,Z898⟩,Z1575,(R Z2323 u125 125)⟩,⟨⟨(R u71 Z311 71),Z3514,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,(R u57 Z2499 57)⟩,⟨⟨Z519,Z3758,Z519,Z519⟩,⟨(R Z1295 u58 58),Z4137,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1974 7),Z2693⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,Z2185,Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3333,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z949 u115 115),Z3997,(R Z949 u115 115),(R Z949 u115 115)⟩,(R (R u96 Z1639 96) u128 128),(R u48 Z2345 48)⟩,⟨⟨(R u1 Z383 1),Z3578,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1120 7),(R Z4071 u115 115),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1833,(R Z2566 u58 58)⟩,⟨⟨Z553,Z3792,Z553,Z553⟩,⟨Z1330,Z4160,Z1330,Z1330⟩,(R u48 Z2019 48),Z2733⟩,⟨⟨(R u71 Z723 71),(R Z3927 u115 115),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,Z2223,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z187,Z3390,Z187,Z187⟩,⟨Z986,Z4015,Z986,Z986⟩,Z1696,(R u48 Z2385 48)⟩,⟨⟨Z431,Z3644,Z431,Z431⟩,⟨(R Z1184 u32 32),Z4089,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1883,Z2604⟩,⟨⟨Z580,Z3841,Z580,Z580⟩,(R Z1374 u123 123),(R u121 Z2096 121),Z2759⟩,⟨⟨(R u65 Z821 65),Z3943,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1510 96),(R u48 Z2240 48),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3443,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1025 u5 5),Z4033,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,(R Z2431 u112 112)⟩,⟨⟨Z472,Z3707,Z472,Z472⟩,⟨(R u121 Z1249 121),(R Z4119 u120 120),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1923 6),Z2655⟩,⟨⟨(R Z628 u69 69),Z3880,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1406 96),Z2144,(R Z2802 u120 120)⟩,⟨⟨Z860,Z3961,Z860,Z860⟩,Z1545,(R Z2274 u112 112),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u48 Z3281 48) 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z3983,Z905,Z905⟩,Z1586,(R Z2328 u125 125)⟩,⟨⟨Z315,Z3545,Z315,Z315⟩,⟨(R u70 Z1091 70),(R Z4057 u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,(R u57 Z2506 57)⟩,⟨⟨Z525,Z3763,Z525,Z525⟩,⟨Z1303,Z4148,Z1303,Z1303⟩,Z1979,(R (R Z2698 u115 115) u120 120)⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,Z1436,(R Z2195 u59 59),(R (R Z2854 u115 115) u120 120)⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z957,(R Z4003 u115 115),Z957,Z957⟩,(R u65 Z1670 65),Z2363⟩,⟨⟨(R u65 Z402 65),Z3593,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),Z4075,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1849,Z2571⟩,⟨⟨Z560,Z3806,Z560,Z560⟩,⟨(R Z1344 u59 59),(R Z4164 u120 120),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R (R Z2061 u112 112) u120 120),Z2745⟩,⟨⟨(R u71 Z730 71),(R Z3931 u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),Z2227,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z4020,Z999,Z999⟩,Z1705,(R u48 Z2389 48)⟩,⟨⟨Z440,Z3654,Z440,Z440⟩,⟨(R u96 Z1200 96),Z4106,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1890,Z2617⟩,⟨⟨Z590,Z3860,Z590,Z590⟩,Z1379,(R u121 Z2104 121),Z2764⟩,⟨⟨(R u65 Z830 65),Z3947,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2252,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3463,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4038,Z1035,Z1035⟩,Z1742,(R u64 (R u48 Z2441 48) 64)⟩,⟨⟨Z480,Z3713,Z480,Z480⟩,⟨(R u121 Z1257 121),Z4123,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1940 70),Z2659⟩,⟨⟨(R u6 Z635 6),Z3895,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1410,Z2154,Z2806⟩,⟨⟨Z876,(R Z3967 u115 115),Z876,Z876⟩,(R Z1558 u32 32),Z2297,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z3987,Z916,Z916⟩,(R u96 Z1618 96),(R u48 Z2332 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3566,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4061,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1799,(R u121 Z2531 121)⟩,⟨⟨Z533,Z3780,Z533,Z533⟩,⟨(R Z1318 u122 122),Z4152,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z1997 71),Z2721⟩,⟨⟨(R u7 Z697 7),Z3917,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1450,Z2203,Z2863⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3373,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R Z4007 u120 120),Z973,Z973⟩,(R u65 Z1679 65),(R Z2376 u112 112)⟩,⟨⟨(R u65 Z409 65),Z3610,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1146 71),Z4080,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1860,Z2583⟩,⟨⟨Z568,Z3828,Z568,Z568⟩,(R Z1348 u59 59),(R u57 Z2072 57),(R Z2751 u125 125)⟩,⟨⟨(R u48 Z746 48),Z3935,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1481,Z2231,Z3052⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3427,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1003,Z4025,Z1003,Z1003⟩,Z1716,Z2420⟩,⟨⟨Z451,Z3663,Z451,Z451⟩,⟨(R u57 Z1223 57),Z4110,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1901 u69 69),Z2647⟩,⟨⟨(R Z602 u5 5),Z3864,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,Z2112,Z2785⟩,⟨⟨(R u65 Z837 65),Z3951,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1519 96),Z2259,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3472,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4043,Z1045,Z1045⟩,Z1746,(R u48 Z2450 48)⟩,⟨⟨Z493,Z3719,Z493,Z493⟩,⟨Z1263,(R Z4128 u120 120),Z1263,Z1263⟩,(R u70 Z1947 70),Z2663⟩,⟨⟨(R u6 Z650 6),Z3899,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1414 96),(R Z2164 u122 122),Z2811⟩,⟨⟨Z884,(R Z3971 u120 120),Z884,Z884⟩,(R u96 Z1564 96),Z2302,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 (R u48 Z3267 48) 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,Z3976,Z895,Z895⟩,(R u96 Z1570 96),Z2313⟩,⟨⟨(R u71 Z308 71),Z3508,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4048,Z1057,Z1057⟩,Z1760,(R u57 Z2490 57)⟩,⟨⟨Z507,Z3735,Z507,Z507⟩,⟨(R Z1292 u58 58),(R Z4134 u115 115),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1962 7),Z2687⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1419 96),Z2170,Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3327,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z3994,Z929,Z929⟩,(R (R u96 Z1636 96) u128 128),(R u48 Z2340 48)⟩,⟨⟨Z368,Z3574,Z368,Z368⟩,⟨Z1110,Z4067,Z1110,Z1110⟩,Z1824,(R Z2562 u58 58)⟩,⟨⟨Z550,Z3787,Z550,Z550⟩,⟨Z1324,(R Z4157 u115 115),Z1324,Z1324⟩,(R u71 Z2004 71),Z2727⟩,⟨⟨(R u71 Z717 71),Z3922,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1459,(R Z2220 u123 123),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z161,Z3384,Z161,Z161⟩,⟨Z979,Z4012,Z979,Z979⟩,Z1687,Z2382⟩,⟨⟨Z424,Z3633,Z424,Z424⟩,⟨(R u71 Z1155 71),(R Z4086 u120 120),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1877 u5 5),(R Z2592 u122 122)⟩,⟨⟨Z577,Z3837,Z577,Z577⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z2756⟩,⟨⟨Z792,Z3940,Z792,Z792⟩,(R Z1505 u32 32),(R u48 Z2236 48),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3437,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1017,Z4030,Z1017,Z1017⟩,Z1725,Z2427⟩,⟨⟨Z466,Z3682,Z466,Z466⟩,⟨(R u57 Z1232 57),Z4116,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1915 6),Z2652⟩,⟨⟨Z622,Z3875,Z622,Z622⟩,Z1403,(R Z2141 u58 58),Z2797⟩,⟨⟨Z854,Z3958,Z854,Z854⟩,Z1526,(R Z2270 u112 112),Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3275 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,Z3980,Z900,Z900⟩,Z1576,(R Z2325 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3515,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4053,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,(R u57 Z2502 57)⟩,⟨⟨Z521,Z3759,Z521,Z521⟩,⟨Z1297,Z4138,Z1297,Z1297⟩,(R u7 Z1976 7),(R (R Z2694 u115 115) u120 120)⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1430,(R Z2191 u59 59),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z950 u115 115),Z3998,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z391,Z3579,Z391,Z391⟩,⟨(R u7 Z1122 7),Z4072,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1839,(R Z2567 u58 58)⟩,⟨⟨Z554,Z3801,Z554,Z554⟩,⟨Z1334,Z4161,Z1334,Z1334⟩,(R u48 Z2028 48),Z2738⟩,⟨⟨(R u71 Z726 71),(R Z3928 u115 115),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u48 Z2224 48),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z188,Z3401,Z188,Z188⟩,⟨Z990,Z4016,Z990,Z990⟩,Z1698,(R u48 Z2386 48)⟩,⟨⟨Z433,Z3651,Z433,Z433⟩,⟨(R Z1187 u32 32),Z4102,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1884,Z2607⟩,⟨⟨Z584,Z3854,Z584,Z584⟩,Z1375,(R u121 Z2098 121),Z2760⟩,⟨⟨(R u65 Z824 65),Z3944,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1511 96),(R u48 Z2241 48),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3446,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z4034,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,(R Z2432 u112 112)⟩,⟨⟨Z473,Z3708,Z473,Z473⟩,⟨(R u121 Z1251 121),Z4120,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1925 6),Z2656⟩,⟨⟨(R Z630 u69 69),Z3881,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1407 96),Z2145,(R Z2803 u120 120)⟩,⟨⟨Z863,Z3962,Z863,Z863⟩,Z1546,(R Z2275 u112 112),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,Z3984,Z907,Z907⟩,(R u96 Z1614 96),Z2329⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3546,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4058,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1795 u115 115),(R u121 Z2519 121)⟩,⟨⟨Z526,Z3775,Z526,Z526⟩,⟨Z1307,(R Z4149 u120 120),Z1307,Z1307⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,Z1444,(R Z2196 u59 59),(R (R Z2855 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z4004 u115 115),Z958,Z958⟩,(R u65 Z1673 65),Z2365⟩,⟨⟨(R u65 Z403 65),Z3596,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1139 71),Z4076,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1850,Z2574⟩,⟨⟨Z565,Z3808,Z565,Z565⟩,⟨(R Z1345 u59 59),Z4165,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2064,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z732 71),(R Z3932 u120 120),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),(R u48 Z2228 48),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3422,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z4021,Z1000,Z1000⟩,Z1707,Z2393⟩,⟨⟨Z442,Z3656,Z442,Z442⟩,⟨(R Z1212 u120 120),(R Z4107 u115 115),(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1892,(R Z2618 u59 59)⟩,⟨⟨Z596,Z3861,Z596,Z596⟩,Z1383,(R u121 Z2106 121),Z2765⟩,⟨⟨(R u65 Z832 65),Z3948,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,Z2253,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3464,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4039,Z1037,Z1037⟩,Z1743,(R u48 Z2442 48)⟩,⟨⟨Z484,Z3715,Z484,Z484⟩,⟨(R u121 Z1258 121),Z4125,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1941 70),Z2660⟩,⟨⟨(R u6 Z638 6),Z3896,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1411,Z2156,Z2807⟩,⟨⟨Z878,(R Z3968 u115 115),Z878,Z878⟩,(R u96 Z1561 96),Z2299,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,Z3988,Z919,Z919⟩,(R u96 Z1619 96),(R u48 Z2333 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3568,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4062,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,(R u121 Z2532 121)⟩,⟨⟨Z534,Z3782,Z534,Z534⟩,⟨(R Z1319 u122 122),(R Z4153 u115 115),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1999 71),Z2722⟩,⟨⟨(R u7 Z700 7),Z3918,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1451,Z2211,(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3375,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,(R Z4008 u120 120),Z975,Z975⟩,(R u65 Z1681 65),(R Z2377 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3613,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1148 71),Z4081,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1866,Z2586⟩,⟨⟨Z569,Z3829,Z569,Z569⟩,Z1354,(R u57 Z2074 57),(R Z2752 u125 125)⟩,⟨⟨(R Z760 u32 32),Z3936,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1486,Z2232,(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3432,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1004,(R Z4026 u115 115),Z1004,Z1004⟩,Z1720,Z2421⟩,⟨⟨Z457,Z3665,Z457,Z457⟩,⟨(R u57 Z1225 57),Z4111,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1902 u69 69),Z2648⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1390,Z2117,Z2786⟩,⟨⟨Z840,Z3952,Z840,Z840⟩,(R u96 Z1520 96),Z2263,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3486,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,(R Z4044 u120 120),Z1048,Z1048⟩,Z1748,(R u64 (R u48 Z2451 48) 64)⟩,⟨⟨Z500,Z3721,Z500,Z500⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u70 Z1949 70),Z2664⟩,⟨⟨Z656,Z3900,Z656,Z656⟩,Z1415,(R Z2166 u122 122),Z2812⟩,⟨⟨Z886,(R Z3972 u120 120),Z886,Z886⟩,(R u96 Z1565 96),Z2303,(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3269 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z3977,Z896,Z896⟩,Z1571,Z2315⟩,⟨⟨(R u71 Z309 71),Z3509,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1071 6),Z4049,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,(R u57 Z2493 57)⟩,⟨⟨Z510,Z3737,Z510,Z510⟩,⟨(R Z1293 u58 58),Z4135,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),Z2688⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1420 96),Z2179,Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z935,Z3995,Z935,Z935⟩,(R (R u96 Z1637 96) u128 128),(R u48 Z2341 48)⟩,⟨⟨(R u1 Z373 1),Z3575,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4068,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1825,(R Z2563 u58 58)⟩,⟨⟨Z551,Z3789,Z551,Z551⟩,⟨Z1327,(R Z4158 u120 120),Z1327,Z1327⟩,Z2005,Z2729⟩,⟨⟨(R u71 Z720 71),Z3925,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1460,(R Z2221 u123 123),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z163,Z3385,Z163,Z163⟩,⟨Z981,Z4013,Z981,Z981⟩,Z1693,(R u48 Z2383 48)⟩,⟨⟨Z425,Z3641,Z425,Z425⟩,⟨(R u71 Z1156 71),Z4087,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1880,(R Z2593 u122 122)⟩,⟨⟨Z578,Z3839,Z578,Z578⟩,(R Z1372 u123 123),(R u57 Z2083 57),Z2757⟩,⟨⟨(R u1 Z806 1),Z3941,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1508 96),Z2238,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3439,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,Z4031,Z1019,Z1019⟩,Z1727,(R Z2429 u112 112)⟩,⟨⟨Z468,Z3689,Z468,Z468⟩,⟨(R u57 Z1235 57),(R Z4117 u115 115),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1918 6),Z2653⟩,⟨⟨Z625,Z3876,Z625,Z625⟩,Z1404,(R Z2142 u58 58),(R Z2800 u120 120)⟩,⟨⟨Z856,Z3959,Z856,Z856⟩,Z1532,(R Z2271 u112 112),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u48 Z3276 48) 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,Z3981,Z902,Z902⟩,Z1578,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3519,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4054,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,(R u57 Z2503 57)⟩,⟨⟨Z522,Z3760,Z522,Z522⟩,⟨Z1300,Z4139,Z1300,Z1300⟩,(R u7 Z1977 7),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨(R u70 Z677 70),Z3909,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1431,(R Z2193 u59 59),Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z4001,Z951,Z951⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨(R u65 Z396 65),Z3589,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),(R Z4073 u120 120),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1847,Z2568⟩,⟨⟨Z556,Z3803,Z556,Z556⟩,⟨Z1336,(R Z4162 u120 120),Z1336,Z1336⟩,Z2034,Z2739⟩,⟨⟨(R u71 Z727 71),Z3929,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,Z2225,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z189,Z3410,Z189,Z189⟩,⟨Z996,Z4017,Z996,Z996⟩,Z1701,(R u48 Z2387 48)⟩,⟨⟨Z434,Z3652,Z434,Z434⟩,⟨(R u96 Z1191 96),Z4103,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1886,(R Z2615 u59 59)⟩,⟨⟨Z586,Z3858,Z586,Z586⟩,Z1377,(R u121 Z2100 121),Z2761⟩,⟨⟨(R u65 Z826 65),Z3945,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,(R u48 Z2242 48),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3451,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4036,Z1032,Z1032⟩,Z1736,(R Z2433 u112 112)⟩,⟨⟨Z474,Z3710,Z474,Z474⟩,⟨(R u121 Z1252 121),Z4121,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1935 70),Z2657⟩,⟨⟨(R Z632 u69 69),Z3882,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u96 Z1408 96),Z2147,Z2804⟩,⟨⟨Z873,Z3965,Z873,Z873⟩,Z1547,Z2276,(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z3985,Z911,Z911⟩,(R u96 Z1615 96),(R u48 Z2330 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3563,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4059 u120 120),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1797 u115 115),(R u121 Z2522 121)⟩,⟨⟨Z527,Z3776,Z527,Z527⟩,⟨Z1312,Z4150,Z1312,Z1312⟩,(R u71 Z1993 71),Z2704⟩,⟨⟨(R u7 Z691 7),Z3915,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1445,Z2197,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3353,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z968,Z4005,Z968,Z968⟩,(R u65 Z1675 65),Z2372⟩,⟨⟨(R u65 Z405 65),Z3598,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),Z4078,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1851,Z2579⟩,⟨⟨Z566,Z3823,Z566,Z566⟩,⟨(R Z1346 u59 59),Z4166,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2067 57),(R Z2748 u125 125)⟩,⟨⟨Z735,Z3933,Z735,Z735⟩,(R Z1479 u125 125),(R u48 Z2229 48),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3424,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z4022,Z1001,Z1001⟩,Z1710,Z2394⟩,⟨⟨Z446,Z3658,Z446,Z446⟩,⟨Z1216,Z4108,Z1216,Z1216⟩,Z1895,(R Z2619 u59 59)⟩,⟨⟨Z599,Z3862,Z599,Z599⟩,Z1384,(R u121 Z2107 121),Z2766⟩,⟨⟨(R u65 Z834 65),Z3949,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2257,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3469,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z4041,Z1039,Z1039⟩,Z1744,(R u64 (R u48 Z2443 48) 64)⟩,⟨⟨Z487,Z3716,Z487,Z487⟩,⟨(R u121 Z1260 121),(R Z4126 u115 115),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1944 70),Z2661⟩,⟨⟨(R u6 Z644 6),Z3897,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1412 96),Z2158,Z2808⟩,⟨⟨Z880,Z3969,Z880,Z880⟩,(R u96 Z1562 96),Z2300,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3322,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3991,Z924,Z924⟩,(R u96 Z1621 96),Z2334⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3569,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4063,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1803,(R Z2537 u115 115)⟩,⟨⟨Z535,Z3783,Z535,Z535⟩,⟨(R Z1320 u122 122),(R (R Z4154 u115 115) u120 120),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2000 71),Z2723⟩,⟨⟨(R u7 Z703 7),Z3919,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1453,Z2214,(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3376,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z4009,Z976,Z976⟩,(R u65 Z1682 65),(R Z2378 u112 112)⟩,⟨⟨(R u65 Z412 65),Z3620,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1150 71),Z4083,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1869,(R Z2588 u122 122)⟩,⟨⟨Z571,Z3830,Z571,Z571⟩,Z1360,(R u57 Z2076 57),Z2753⟩,⟨⟨(R u96 Z771 96),Z3937,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1487,Z2233,Z3098⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3433,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1005,Z4027,Z1005,Z1005⟩,Z1721,Z2422⟩,⟨⟨Z459,Z3666,Z459,Z459⟩,⟨(R u57 Z1226 57),Z4112,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1905,Z2649⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,Z1391,Z2126,Z2787⟩,⟨⟨Z845,Z3955,Z845,Z845⟩,(R u96 Z1522 96),Z2264,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3500,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z4045,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,(R u64 (R u48 Z2455 48) 64)⟩,⟨⟨Z503,Z3722,Z503,Z503⟩,⟨Z1283,Z4130,Z1283,Z1283⟩,(R u70 Z1950 70),Z2665⟩,⟨⟨(R u70 Z661 70),Z3901,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R Z2167 u122 122),Z2813⟩,⟨⟨Z889,Z3973,Z889,Z889⟩,(R u96 Z1566 96),Z2304,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223141 ok2223141)
