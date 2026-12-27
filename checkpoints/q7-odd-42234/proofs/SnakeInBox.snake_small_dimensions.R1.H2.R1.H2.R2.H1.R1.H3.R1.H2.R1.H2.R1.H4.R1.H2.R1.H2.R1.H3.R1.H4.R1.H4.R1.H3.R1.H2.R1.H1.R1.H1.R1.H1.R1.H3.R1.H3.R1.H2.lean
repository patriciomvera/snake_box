import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2463722 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 7449960551) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 3342703) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022429913260) (lf 9150562459341049888920)) (node (node (lf 1433745) (lf 16712016057) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 11275395112) (lf 129204361732267) (lf 129204361732267)) (lf 7822338331541218279556) (lf 6510338135)) (node (node (lf 84023517438318590189256710) (lf 3424537) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 797232803100295312) (lf 102264782405656) (lf 797232803100295312) (lf 797232803100295312)) (lf 129207314768067) (lf 129757943210148)) (node (node (lf 10537361557) (lf 3342663) (lf 10537361557) (lf 10537361557)) (node (lf 3825639449) (lf 126457259802696) (lf 3825639449) (lf 3825639449)) (lf 5839167571) (lf 1925227))) (node (node (node (lf 873787397950718084) (lf 1080995317913796782) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 3375485) (lf 30239321546787) (lf 30239321546787)) (lf 4228309039) (lf 122610245001371)) (node (node (lf 1450129) (lf 7382745150) (lf 1450129) (lf 1450129)) (node (lf 4094042157) (lf 15033491552) (lf 4094042157) (lf 4094042157)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 18143619751945) (lf 3227943) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638579237) (lf 116559507521576) (lf 31339638579237) (lf 31339638579237)) (lf 14832738507) (lf 1071984270166769830)) (node (node (lf 6375596059) (lf 3424597) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280873) (lf 125358687682646) (lf 136901614280873) (lf 136901614280873)) (lf 1531270608053633044) (lf 129758144315562))) (node (node (node (lf 1368199) (lf 16175177961) (lf 1368199) (lf 1368199)) (node (lf 127005338427555) (lf 12080021509) (lf 127005338427555) (lf 127005338427555)) (lf 1441185969377509408) (lf 53332555767885)) (node (node (lf 1220629) (lf 3227907) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 11275477032) (lf 1433647) (lf 1433647)) (lf 99135754491495030974873608) (lf 15101321377)) (node (node (lf 7969822190145161576584) (lf 3375413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442524836) (lf 123157382692916) (lf 103366442524836) (lf 103366442524836)) (lf 7449862223) (lf 66527500738601)) (node (node (lf 2214846489) (lf 3277149) (lf 2214846489) (lf 2214846489)) (node (lf 103916399583387) (lf 131956428636256) (lf 103916399583387) (lf 103916399583387)) (lf 52232641372183) (lf 68726792429645))) (node (node (node (lf 630829) (lf 1892535) (lf 630829) (lf 630829)) (node (lf 92919941079177) (lf 15301910628) (lf 92919941079177) (lf 92919941079177)) (lf 46734412161093) (lf 139103053766861)) (node (node (lf 117110136283283) (lf 3293453) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 15033573472) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443753096) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3522875) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416639127) (lf 131953610063926) (lf 12416639127) (lf 12416639127)) (lf 62128917192777) (lf 136905372803301)) (node (node (lf 3422871587) (lf 3359079) (lf 3422871587) (lf 3422871587)) (node (lf 68723570860061) (lf 138554572243056) (lf 68723570860061) (lf 68723570860061)) (lf 136904298930391) (lf 139104396091597)))) (node (node (node (node (lf 548883) (lf 7449960495) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 3457393) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 52233044189259)) (node (node (lf 1695879) (lf 208915598770236) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 12214919222) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172896167501956) (lf 6376087639)) (node (node (lf 100615985504407) (lf 3195163) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 119856968712216) (lf 3691421747) (lf 3691421747)) (lf 1679437) (lf 1892455)) (node (node (lf 12684894365) (lf 3457353) (lf 12684894365) (lf 12684894365)) (node (lf 66524279119897) (lf 138551887888456) (lf 66524279119897) (lf 66524279119897)) (lf 6107619411) (lf 59930565173323))) (node (node (node (lf 303109) (lf 62129856946225) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 3473789) (lf 56628540153895) (lf 56628540153895)) (lf 105015844192430) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 16980517089) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 15436144742) (lf 7315365933) (lf 7315365933)) (lf 127008023060679) (lf 1843297)) (node (node (lf 10330428900450345598984) (lf 3424553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 29140480991253) (lf 125355600674856) (lf 29140480991253) (lf 29140480991253)) (lf 14832738501) (lf 57731273498697)) (node (node (lf 10805829787) (lf 3359063) (lf 10805829787) (lf 10805829787)) (node (lf 1116994424628740248) (lf 136353804124246) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 121510599237781) (lf 68727060930667))) (node (node (node (lf 79791760533807327459983364) (lf 16175145137) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 12482723845) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5033730115) (lf 68725987057693)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 12215001142) (lf 3154468903) (lf 3154468903)) (lf 114912455614661) (lf 15101272225)) (node (node (lf 10404368998033204142098) (lf 3506485) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163456660) (lf 131953475846196) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040730831) (lf 62129453998121)) (node (node (lf 6509830169) (lf 3375457) (lf 6509830169) (lf 6509830169)) (node (lf 855787295844155546) (lf 128658162139236) (lf 855787295844155546) (lf 855787295844155546)) (lf 1540278906820018198) (lf 132507057873125))) (node (node (node (lf 1679505) (lf 991336) (lf 1679505) (lf 1679505)) (node (lf 128104447385737) (lf 15704563818) (lf 128104447385737) (lf 128104447385737)) (lf 97926090784102505085681668) (lf 123709890928797)) (node (node (lf 117110136348821) (lf 3244303) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 15436226662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 59930430971941)) (node (node (lf 2214830107) (lf 3440961) (lf 2214830107) (lf 2214830107)) (node (lf 1515577) (lf 116560715481146) (lf 1515577) (lf 1515577)) (lf 114912858317001) (lf 136904835899561)) (node (node (lf 11476967587) (lf 3506535) (lf 11476967587) (lf 11476967587)) (lf 8389107757) (lf 136903762043033) (lf 9298240007368016167116)))) (node (node (node (node (lf 1335429) (lf 132507192090855) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 3424627) (lf 125905692598437) (lf 125905692598437)) (lf 4228309039) (lf 52232909905947)) (node (node (lf 927837191354318982) (lf 16980484317) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 13422878792) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 6376054815)) (node (node (lf 6715326495144419672198) (lf 3178785) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959873587) (lf 128653061865496) (lf 3959873587) (lf 3959873587)) (lf 5436448837) (lf 61029808365607)) (node (node (lf 14832607389) (lf 3195211) (lf 14832607389) (lf 14832607389)) (node (lf 66524279021593) (lf 125358553464916) (lf 66524279021593) (lf 66524279021593)) (lf 6107586579) (lf 13355938164705535475754))) (node (node (node (lf 1351813) (lf 13577312605488510992432) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 57349) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 860289795624386718) (lf 53332555817045)) (node (node (lf 3422740499) (lf 16913465568) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 16107233392) (lf 15906218155) (lf 15906218155)) (lf 8486466154191170060422) (lf 1585320401457348640)) (node (node (lf 101715094462613) (lf 3195179) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608782356) (lf 136350717116456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1695823) (lf 62129454243881)) (node (node (lf 10671579287) (lf 3490135) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115739) (lf 126458467762266) (lf 34638576115739) (lf 34638576115739)) (lf 990910679573102740) (lf 59930565189677))) (node (node (node (lf 7379382255801213173892) (lf 811091) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 14227767301) (lf 1384489) (lf 1384489)) (lf 13624713411) (lf 105181121531399715726917660)) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 13422960712) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 7181475939)) (node (node (lf 102814874558611) (lf 3424567) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (lf 14966972615) (lf 128108608659657)) (node (node (lf 725166411895472272) (lf 3490145) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 4094124085) (lf 128658296356966) (lf 4094124085) (lf 4094124085)) (lf 14967054551) (lf 139104127639781))) (node (node (node (lf 918828892453732484) (lf 8121024568) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 16644087928) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907571876035) (lf 139103053717661)) (node (node (lf 7822230220957885309060) (lf 3178773) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703017) (lf 16107315312) (lf 3288703017) (lf 3288703017)) (lf 120410416455883) (lf 13134550210374361710628)) (node (node (lf 2214830101) (lf 3359043) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136309) (lf 126456320278586) (lf 66524279136309) (lf 66524279136309)) (lf 132506252353743) (lf 132506789159081)) (node (node (lf 29139809902627) (lf 3441003) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 136903762026697) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597575) (lf 132507192058031) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 3252619) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 516127) (lf 12765570287405265141786)) (node (node (lf 401425) (lf 7449862207) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 14362402902) (lf 3288703019) (lf 3288703019)) (lf 56630687948871) (lf 123710025195679)) (node (node (lf 7896026205551422750854) (lf 3195173) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840787) (lf 98967321215016) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 13208364209916567142438)) (node (node (lf 2214846487) (lf 3211601) (lf 2214846487) (lf 2214846487)) (node (lf 101717107875993) (lf 136353669906516) (lf 101717107875993) (lf 101717107875993)) (lf 46734814781461) (lf 131407411765419))) (node (node (node (lf 319495) (lf 16175194345) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 1187973) (lf 100617059377319) (lf 100617059377319)) (lf 4228259873) (lf 68725718605909)) (node (node (lf 10134659219) (lf 3162371) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 16912539772) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 15101321437)) (node (node (lf 6789122479188201341064) (lf 3178801) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447589) (lf 109963242962996) (lf 103916265447589) (lf 103916265447589)) (lf 6375989323) (lf 66528037642341)) (node (node (lf 14966579351) (lf 3440987) (lf 14966579351) (lf 14966579351)) (node (lf 11584825526706189451290) (lf 138553095848026) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 990910679573102740) (lf 62129722662989))) (node (node (node (lf 630801) (lf 2040039) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 14630821978) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 46734143692867) (lf 123709890977949)) (node (node (lf 99516071190675) (lf 3178765) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 14362484822) (lf 12819243183) (lf 12819243183)) (lf 7969930299079227113608) (lf 6913024067)) (node (node (lf 120407194820755) (lf 3359035) (lf 120407194820755) (lf 120407194820755)) (node (lf 11437260579666835849238) (lf 123157516910646) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 132506789404841)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 131957099724906) (lf 33539064504365) (lf 33539064504365)) (lf 119311441764553) (lf 139104127639725))) (node (node (node (lf 647175) (lf 2039993) (lf 647175) (lf 647175)) (node (lf 1400875) (lf 1187847) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 9298167940976408625308)) (node (node (lf 47832447000599) (lf 3227927) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318524526761) (lf 16912621692) (lf 97318524526761) (lf 97318524526761)) (lf 129207314784459) (lf 130307766132901)) (node (node (lf 6241361941) (lf 3195205) (lf 6241361941) (lf 6241361941)) (node (lf 31339772715033) (lf 138550948364346) (lf 31339772715033) (lf 31339772715033)) (lf 132506252353737) (lf 8855486620552901755048)) (node (node (lf 55528357437477) (lf 3309933) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021021) (lf 123709622395033) (lf 7584211051))))) (node (node (node (node (node (lf 286727) (lf 61030076833871) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 3375473) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429913244) (lf 9150593986187843141784)) (node (node (lf 1695889) (lf 16711884985) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 12080021511) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 53332690001951)) (node (node (lf 87421443301523) (lf 3490073) (lf 87421443301523) (lf 87421443301523)) (node (lf 1080961229026328720) (lf 109961363914776) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 981897982156300482) (lf 127558718357668)) (node (node (lf 12684861595) (lf 3375433) (lf 12684861595) (lf 12684861595)) (node (lf 8120639541) (lf 128656283091016) (lf 8120639541) (lf 8120639541)) (lf 6107603027) (lf 61030211084387))) (node (node (node (lf 1089541) (lf 1080995317645164718) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 3391869) (lf 56627600613411) (lf 56627600613411)) (lf 4228309023) (lf 122060556427466)) (node (node (lf 1712273) (lf 7382745150) (lf 1712273) (lf 1712273)) (node (lf 7315267629) (lf 15301640199) (lf 7315267629) (lf 7315267629)) (lf 127007083520195) (lf 1008928926708973774)) (node (node (lf 10330320810210796666888) (lf 3309863) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339638579221) (lf 117659019165736) (lf 31339638579221) (lf 31339638579221)) (lf 15906480331) (lf 1908841)) (node (node (lf 4228112407) (lf 3473749) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280857) (lf 126458199326806) (lf 136901614280857) (lf 136901614280857)) (lf 12544200348022960848916) (lf 130857655943338))) (node (node (node (lf 1630343) (lf 16175177937) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 12080685108) (lf 127005875298467) (lf 127005875298467)) (lf 1441184869865881632) (lf 68725987057749)) (node (node (lf 29138736029715) (lf 3260675) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 12080021521) (lf 3288719399) (lf 3288719399)) (lf 12101532526851584983048) (lf 15101305049)) (node (node (lf 7969822190145161560200) (lf 3391797) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103366442524820) (lf 125356405981236) (lf 103366442524820) (lf 103366442524820)) (lf 14027448523) (lf 57731139051561)) (node (node (lf 6509830175) (lf 3342685) (lf 6509830175) (lf 6509830175)) (node (lf 105015911211163) (lf 136354475212896) (lf 105015911211163) (lf 105015911211163)) (lf 1540282755446358086) (lf 68726792429613))) (node (node (node (lf 9887797121271134814212) (lf 1761463) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 15435874309) (lf 128104447402149) (lf 128104447402149)) (lf 55530505183301) (lf 139103053766813)) (node (node (lf 99516339658901) (lf 3326221) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 15301640209) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 59930162520133)) (node (node (lf 981886983952629915) (lf 3350935) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292327) (lf 136351656640566) (lf 12819292327) (lf 12819292327)) (lf 101553310987325458780586000) (lf 132506789388489)) (node (node (lf 3422904355) (lf 3408231) (lf 3422904355) (lf 3422904355)) (node (lf 4094074925) (lf 138555109113976) (lf 4094074925) (lf 4094074925)) (lf 123709622509721) (lf 139104396091565)))) (node (node (node (node (lf 548899) (lf 7449927759) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 3482023) (lf 125905692565667) (lf 125905692565667)) (lf 4228341815) (lf 52233044189211)) (node (node (lf 1433759) (lf 208915598639164) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 12482723847) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 6376087631)) (node (node (lf 118208171548823) (lf 3244315) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 123155503644696) (lf 3959857203) (lf 3959857203)) (lf 5436448843) (lf 61029942616135)) (node (node (lf 14832378013) (lf 3490121) (lf 14832378013) (lf 14832378013)) (node (lf 3825541145) (lf 117661971955796) (lf 3825541145) (lf 3825541145)) (lf 5839151171) (lf 59930565173291))) (node (node (node (lf 565253) (lf 62129856913457) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 3506557) (lf 56628540137507) (lf 56628540137507)) (lf 105015844192414) (lf 120960977551514)) (node (node (lf 3422724115) (lf 16712081633) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 15704342535) (lf 11879686315) (lf 11879686315)) (lf 118211393151171) (lf 53332690051153)) (node (node (lf 10330428900450345582600) (lf 3457321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33538930286629) (lf 126455112319016) (lf 33538930286629) (lf 33538930286629)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 10805829783) (lf 3408215) (lf 10805829783) (lf 10805829783)) (node (lf 1116994424628641944) (lf 138552827412566) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 119311307415701) (lf 62129722712141))) (node (node (node (lf 79791760605864921497911300) (lf 132506789224625) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 12483338298) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5570601027) (lf 68725718556749)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 12482723857) (lf 4228243499) (lf 4228243499)) (lf 128106595147973) (lf 15101206689)) (node (node (lf 87421711769747) (lf 3522869) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (lf 13893198023) (lf 66527500509225)) (node (node (lf 87046200935750735069642768) (lf 3408225) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 103366643761306) (lf 131956697071716) (lf 103366643761306) (lf 103366643761306)) (lf 1540282755446259734) (lf 139104396091627))) (node (node (node (lf 1417373) (lf 8121024568) (lf 1417373) (lf 1417373)) (node (lf 128104984289417) (lf 16107044869) (lf 128104984289417) (lf 128104984289417)) (lf 97926681079912863791333380) (lf 139103322218701)) (node (node (lf 6641530511650192507012) (lf 3260687) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 15704342545) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 59930162274341)) (node (node (lf 1946378261) (lf 3473729) (lf 1946378261) (lf 1946378261)) (node (lf 3825655861) (lf 117660227125306) (lf 3825655861) (lf 3825655861)) (lf 123709085573325) (lf 128108474212521)) (node (node (lf 11476983971) (lf 3539303) (lf 11476983971) (lf 11476983971)) (lf 8389107741) (lf 123709622493385) (lf 9298240007368016167084)))) (node (node (node (node (lf 1597573) (lf 132507192090831) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 3473779) (lf 125906229469349) (lf 125906229469349)) (lf 4228309023) (lf 12765570287955625001034)) (node (node (lf 1187857) (lf 16980484285) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 14227767303) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 105784551419033653416149022)) (node (node (lf 7895918115861830975622) (lf 3211553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405347) (lf 131951596797976) (lf 3691405347) (lf 3691405347)) (lf 6241787981) (lf 13208364209916567371846)) (node (node (lf 8117414157133615939732) (lf 3293515) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974313) (lf 126458065109076) (lf 101717107974313) (lf 101717107974313)) (lf 1744981) (lf 13355938164155175485482))) (node (node (node (lf 1613957) (lf 13577312605488242360368) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 1089543) (lf 96218610196643) (lf 96218610196643)) (lf 4228358201) (lf 53332555817037)) (node (node (lf 5570224147) (lf 16913400032) (lf 5570224147) (lf 5570224147)) (node (lf 11879686309) (lf 16643981319) (lf 11879686309) (lf 11879686309)) (lf 8486466157489772093574) (lf 12986944728738600452128)) (node (node (lf 88520954912905) (lf 3244331) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363446580124630417428) (lf 138549740404776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 66527500755017)) (node (node (lf 12819095707) (lf 3539287) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455804051498) (lf 128657491050586) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 120960776315028) (lf 68726792478797))) (node (node (node (lf 7379454313395251101828) (lf 811059) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 14228168788) (lf 26940786663461) (lf 26940786663461)) (lf 13624729795) (lf 123709890978005)) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 14227767313) (lf 7449600047) (lf 7449600047)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 120407060603027) (lf 3473719) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579666835947558) (lf 116560447045686) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 128108608659625)) (node (node (lf 1008894837821505680) (lf 3514795) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4094124077) (lf 131956831289446) (lf 4094124077) (lf 4094124077)) (lf 14967038103) (lf 130307900350669))) (node (node (node (lf 253969) (lf 8121024568) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 16912449541) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747289283) (lf 8265136760400524181660)) (node (node (lf 1237015) (lf 3227925) (lf 1237015) (lf 1237015)) (node (lf 7583703085) (lf 16643981329) (lf 7583703085) (lf 7583703085)) (lf 129206509478091) (lf 13134568224772871192612)) (node (node (lf 4093911069) (lf 3391811) (lf 4093911069) (lf 4093911069)) (node (lf 3825655849) (lf 128655343566906) (lf 3825655849) (lf 3825655849)) (lf 123709085556937) (lf 136904835670185)) (node (node (lf 55528088969251) (lf 3457387) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 119311307448473) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335443) (lf 131407411994831) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 3449251) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341815) (lf 122610379350219)) (node (node (lf 663569) (lf 901214) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 14630469639) (lf 3020251173) (lf 3020251173)) (lf 98530627489893313900199942) (lf 123710025162959)) (node (node (lf 1253401) (lf 3227941) (lf 1253401) (lf 1253401)) (node (lf 92484965266054652776169490) (lf 100066832859176) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7315628109) (lf 13208364209366475784230)) (node (node (lf 4228128799) (lf 3342673) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297257) (lf 138552693194836) (lf 136901614297257) (lf 136901614297257)) (lf 51132995510293) (lf 130857723322570))) (node (node (node (lf 581639) (lf 132507192074417) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 10201636888) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969646010416) (lf 51133398294557)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 10200743953) (lf 15906218149) (lf 15906218149)) (lf 40136939708425) (lf 15101321433)) (node (node (lf 7969714099905612644488) (lf 3244337) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916265447573) (lf 116560312827956) (lf 103916265447573) (lf 103916265447573)) (lf 7449731147) (lf 62129454227529)) (node (node (lf 14966841503) (lf 3490139) (lf 14966841503) (lf 14966841503)) (node (lf 11584834533905444192282) (lf 125359358771296) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1761367) (lf 62129722662957))) (node (node (node (lf 630789) (lf 2040023) (lf 630789) (lf 630789)) (node (lf 89464347826474012186542088) (lf 15033171973) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530236715075) (lf 121510733455565)) (node (node (lf 117108257235091) (lf 3195149) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 14630469649) (lf 16040468655) (lf 16040468655)) (lf 8560226109437932765320) (lf 6913024035)) (node (node (lf 120409073901723) (lf 3391803) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579116744491030) (lf 125356540198966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 53331750395977) (lf 136904835915977)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504349) (lf 136355146301546) (lf 33539064504349) (lf 33539064504349)) (lf 136903762043093) (lf 139104396091621))) (node (node (node (lf 385055) (lf 16712016089) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 1187975) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 1826911)) (node (node (lf 47832446984211) (lf 3277079) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030849709) (lf 92369177608216) (lf 132503030849709) (lf 132503030849709)) (lf 120410416439491) (lf 128108474179749)) (node (node (lf 6241624093) (lf 3342661) (lf 6241624093) (lf 6241624093)) (node (lf 66524279136297) (lf 117661166649416) (lf 66524279136297) (lf 66524279136297)) (lf 8265082710607389065360) (lf 9150634525732254580904)) (node (node (lf 55528894308389) (lf 3342701) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 136904298930329) (lf 7584211047))))) (node (node (node (node (node (lf 548871) (lf 61030076833839) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 3408241) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022429847708) (lf 9150593986187708924056)) (node (node (lf 1302663) (lf 2072701) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 12080701492) (lf 129204227498147) (lf 129204227498147)) (lf 8412670170696942895236) (lf 6510338127)) (node (node (lf 100615582834835) (lf 3522841) (lf 100615582834835) (lf 100615582834835)) (node (lf 1080961229026295952) (lf 116558433779736) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1053955576194228418) (lf 129757741613220)) (node (node (lf 14832345243) (lf 3408201) (lf 14832345243) (lf 14832345243)) (node (lf 31339638497305) (lf 131954818023496) (lf 31339638497305) (lf 31339638497305)) (lf 5704933443) (lf 61030211084363))) (node (node (node (lf 73733) (lf 1076488969238724782) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 3416479) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 999920078253801626)) (node (node (lf 1204243) (lf 16980582641) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 15301927012) (lf 4094009381) (lf 4094009381)) (lf 118211393167559) (lf 1008928926708973726)) (node (node (lf 10330428900450345598996) (lf 3375401) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661834789) (lf 119858042454056) (lf 33538661834789) (lf 33538661834789)) (lf 14027432133) (lf 62129454243941)) (node (node (lf 6375596055) (lf 3490133) (lf 6375596055) (lf 6375596055)) (node (lf 136901614182553) (lf 128657222615126) (lf 136901614182553) (lf 136901614182553)) (lf 1531274456545656852) (lf 1941613))) (node (node (node (lf 40134926082057) (lf 16175177905) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 12214255621) (lf 127005875364007) (lf 127005875364007)) (lf 1597507) (lf 53332555767837)) (node (node (lf 46730922074131) (lf 3293443) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 12080783412) (lf 4228259887) (lf 4228259887)) (lf 12101532530700077023240) (lf 15101305041)) (node (node (lf 1269787) (lf 3424565) (lf 1269787) (lf 1269787)) (node (lf 101167217803412) (lf 126455917625396) (lf 101167217803412) (lf 101167217803412)) (lf 14027448519) (lf 66528037642313)) (node (node (lf 2214830105) (lf 3318163) (lf 2214830105) (lf 2214830105)) (node (lf 104466222637226) (lf 138553498501216) (lf 104466222637226) (lf 104466222637226)) (lf 12617996332616565440534) (lf 110016382146554406048989228))) (node (node (node (lf 1286289) (lf 136354878636214) (lf 1286289) (lf 1286289)) (node (lf 97318121808009) (lf 15436128358) (lf 97318121808009) (lf 97318121808009)) (lf 55531042054213) (lf 123709890928845)) (node (node (lf 117108525703317) (lf 3162383) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 15302008932) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 59930162520101)) (node (node (lf 981886983818403986) (lf 3375425) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12282290327) (lf 138550679928886) (lf 12282290327) (lf 12282290327)) (lf 101553901283135817486237712) (lf 132506789388457)) (node (node (lf 6644129827) (lf 3424615) (lf 6644129827) (lf 6644129827)) (lf 4094074909) (lf 136903762043081) (lf 139104127590605)))) (node (node (node (node (lf 9518817198302440767492) (lf 7449927727) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 3359091) (lf 125906229436579) (lf 125906229436579)) (lf 4228341791) (lf 51133398278171)) (node (node (lf 1695903) (lf 1711436585126035516) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 12483354682) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 6376087583)) (node (node (lf 118209782161559) (lf 3277083) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187619) (lf 125354526933016) (lf 3557187619) (lf 3557187619)) (lf 5167996997) (lf 61029942616103)) (node (node (lf 12684861589) (lf 3539273) (lf 12684861589) (lf 12684861589)) (node (lf 8120639529) (lf 119860995244116) (lf 8120639529) (lf 8120639529)) (lf 5839151123) (lf 61030076801067))) (node (node (node (lf 1122437) (lf 62129856716849) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 3539325) (lf 56628540203047) (lf 56628540203047)) (lf 105015844126878) (lf 122060489179290)) (node (node (lf 5570207763) (lf 138555110064352) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 15704580202) (lf 11611234469) (lf 11611234469)) (lf 7896134315035445444742) (lf 53332689952801)) (node (node (lf 88520954929301) (lf 3522857) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339638464533) (lf 128654135607336) (lf 31339638464533) (lf 31339638464533)) (lf 15906611405) (lf 66528037642343)) (node (node (lf 12819112095) (lf 3424599) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 123159932829786) (lf 1531963) (lf 1531963)) (lf 121510330671253) (lf 62129722712109))) (node (node (node (lf 110512261243017) (lf 16174948529) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707362447494) (lf 13422362629) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 97322144410151951708749891) (lf 68725718556701)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 12483436602) (lf 7449468971) (lf 7449468971)) (lf 110514274869385) (lf 8302034753247350751392)) (node (node (lf 102815008792731) (lf 3359031) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638441930775) (lf 138550545711156) (lf 34638441930775) (lf 34638441930775)) (lf 14966972619) (lf 132506789404901)) (node (node (lf 123705863954585) (lf 3440993) (lf 123705863954585) (lf 123705863954585)) (node (lf 104466155389082) (lf 136354743648356) (lf 104466155389082) (lf 104466155389082)) (lf 12617996332616565440534) (lf 132507057873101))) (node (node (node (lf 1679517) (lf 991288) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 16107217008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 112713432342723) (lf 139103322218653)) (node (node (lf 7822122132367603810436) (lf 3293455) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719401) (lf 15704662122) (lf 3288719401) (lf 3288719401)) (lf 12175328519692063703115) (lf 13134568226422340206660)) (node (node (lf 4093878299) (lf 3522881) (lf 4093878299) (lf 4093878299)) (node (lf 31339772813353) (lf 123157785346106) (lf 31339772813353) (lf 31339772813353)) (lf 123709085573321) (lf 136905372803273)) (node (node (lf 93469629776035) (lf 3359083) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810925) (lf 136904298930389) (lf 8855504637150434525356)))) (node (node (node (node (lf 1204359) (lf 132507192090799) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 3506547) (lf 125906229502117) (lf 125906229502117)) (lf 516151) (lf 12765570287955625000986)) (node (node (lf 139273) (lf 16980353213) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 14228185172) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 123710025195735)) (node (node (lf 7896026202252887867526) (lf 3277089) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691405331) (lf 136349643374616) (lf 3691405331) (lf 3691405331)) (lf 7315529805) (lf 13208364209916567371814)) (node (node (lf 1302559) (lf 3342667) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 128657088397396) (lf 101717107974297) (lf 101717107974297)) (lf 51132995625029) (lf 131407546245323))) (node (node (node (lf 73735) (lf 13577312604388730732592) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 1187845) (lf 100616656707747) (lf 100616656707747)) (lf 4228358193) (lf 68725987057755)) (node (node (lf 3422773267) (lf 16644964576) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 16644104312) (lf 12685025453) (lf 12685025453)) (lf 8486466157489704943750) (lf 1585320401457250336)) (node (node (lf 101715631349909) (lf 3260715) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464594523139899412) (lf 100067638165556) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 66527500754985)) (node (node (lf 14966579355) (lf 3359067) (lf 14966579355) (lf 14966579355)) (node (lf 11584834534455804051482) (lf 131956025983066) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 118761551593620) (lf 68726792478765))) (node (node (node (lf 237585) (lf 679987) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 14362001413) (lf 26940786663433) (lf 26940786663433)) (lf 111063963566275) (lf 123709890977997)) (node (node (lf 83418980840616371454885892) (lf 3211529) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702699) (lf 14228267092) (lf 11879702699) (lf 11879702699)) (lf 128106595131529) (lf 6778806307)) (node (node (lf 120409073885339) (lf 3506487) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835947542) (lf 117659958689846) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 136905372803303)) (node (node (lf 1008894837687255184) (lf 3375461) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 4094124061) (lf 136354877866086) (lf 4094124061) (lf 4094124061)) (lf 999917878962077846) (lf 130307900350637))) (node (node (node (lf 385041) (lf 2040041) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 16912523388) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840311491) (lf 9298167940976811278492)) (node (node (lf 47830433718291) (lf 3277077) (lf 47830433718291) (lf 47830433718291)) (node (lf 7583703081) (lf 16644186232) (lf 7583703081) (lf 7583703081)) (lf 120410282221763) (lf 13134568226422339960868)) (node (node (lf 6241394717) (lf 3424579) (lf 6241394717) (lf 6241394717)) (node (lf 3825655833) (lf 131953878499386) (lf 3825655833) (lf 3825655833)) (lf 132505178579145) (lf 9150666052579048063176)) (node (node (lf 55528894275619) (lf 3539307) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 136903762026649) (lf 1957999)))) (node (node (node (node (lf 1597587) (lf 131407411994799) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 3187075) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341807) (lf 122610379350171)) (node (node (lf 1187977) (lf 901182) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 14630838362) (lf 7315234859) (lf 7315234859)) (lf 98531217785703672605851654) (lf 123710025162911)) (node (node (lf 13745439023113) (lf 3309861) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 102265856147496) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 16040927463)) (node (node (lf 6375612447) (lf 3375445) (lf 6375612447) (lf 6375612447)) (node (lf 136901614297241) (lf 119861129461846) (lf 136901614297241) (lf 136901614297241)) (lf 1531274456545771588) (lf 130857723322538))) (node (node (node (lf 1122439) (lf 16175194321) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 11274616837) (lf 127005875314855) (lf 127005875314855)) (lf 1441185969646010400) (lf 68725718605901)) (node (node (lf 10403111059) (lf 3195139) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 10201735192) (lf 15906349229) (lf 15906349229)) (lf 12101532530700077023300) (lf 123710025179297)) (node (node (lf 7969822190145161576596) (lf 3309873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101716973625493) (lf 117659824472116) (lf 101716973625493) (lf 101716973625493)) (lf 6375989319) (lf 62129454227497)) (node (node (lf 8191210140627843104918) (lf 3178845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 126458870415456) (lf 105016045559979) (lf 105016045559979)) (lf 52232641470535) (lf 68727060930637))) (node (node (node (lf 368669) (lf 2039991) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 15033475168) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530505150531) (lf 139103053766869)) (node (node (lf 99516339626131) (lf 3244301) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 14630920282) (lf 11745452199) (lf 11745452199)) (lf 8560262138234951729288) (lf 7181459523)) (node (node (lf 120409073868947) (lf 3440955) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308727) (lf 126456051843126) (lf 12819308727) (lf 12819308727)) (lf 62127843418185) (lf 136904835915945)) (node (node (lf 6644080675) (lf 3506533) (lf 6644080675) (lf 6644080675)) (node (lf 68723570860085) (lf 138554169589866) (lf 68723570860085) (lf 68723570860085)) (lf 119311441764505) (lf 132507057823949))) (node (node (node (lf 9961593105864873607174) (lf 16712016057) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 10201653272) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 53332690034775)) (node (node (lf 47832447049751) (lf 3375385) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849705) (lf 98966247473176) (lf 132503030849705) (lf 132503030849705)) (lf 129206509461699) (lf 130307497435301)) (node (node (lf 85837127663781805736280084) (lf 3211591) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279136281) (lf 123158724870216) (lf 66524279136281) (lf 66524279136281)) (lf 8855446076609906966672) (lf 9150666052579047833768)) (node (node (lf 55528894341157) (lf 3285391) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 136903761928345) (lf 7584211023))))) (node (node (node (node (node (lf 286739) (lf 7449960527) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 3441009) (lf 125905424130211) (lf 125905424130211)) (lf 1135011022027194524) (lf 1794139)) (node (node (lf 1433735) (lf 208915598770268) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 12214255623) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 6510338079)) (node (node (lf 118207768879251) (lf 3162395) (lf 118207768879251) (lf 118207768879251)) (node (lf 1080961228892078224) (lf 117657945423896) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1053962173398221003) (lf 1062977070777794724)) (node (node (lf 10805813397) (lf 3424585) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119913) (lf 136352864600136) (lf 66524279119913) (lf 66524279119913)) (lf 5704933395) (lf 61030211084331))) (node (node (node (lf 172037) (lf 1974385) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 3441021) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 122060556427418)) (node (node (lf 1543675923) (lf 16980582625) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 15435874311) (lf 7315234853) (lf 7315234853)) (lf 127007486189767) (lf 1008928926440472734)) (node (node (lf 10330428896601853558792) (lf 3408169) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33538661834773) (lf 123156577386536) (lf 33538661834773) (lf 33538661834773)) (lf 14832771277) (lf 66527500755045)) (node (node (lf 6375858207) (lf 3539285) (lf 6375858207) (lf 6375858207)) (node (lf 1116994424628740264) (lf 131955757547606) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 121510599237829) (lf 62129722712165))) (node (node (node (lf 79790579942186610048679940) (lf 16175145169) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 12214902838) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4765294659) (lf 68725987057741)) (node (node (lf 46732801122323) (lf 3326211) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 12214255633) (lf 7449485359) (lf 7449485359)) (lf 12101532530700077006856) (lf 15101304993)) (node (node (lf 10404224882845128286226) (lf 3473717) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366241058964) (lf 128654940913716) (lf 103366241058964) (lf 103366241058964)) (lf 14966989007) (lf 66528037642281)) (node (node (lf 6509830173) (lf 3342687) (lf 6509830173) (lf 6509830173)) (node (lf 104466222637210) (lf 126459138850916) (lf 104466222637210) (lf 104466222637210)) (lf 1540282755446358038) (lf 110016824881924623630434348))) (node (node (node (lf 1417361) (lf 2039929) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 15704342533) (lf 128104984289445) (lf 128104984289445)) (lf 55531042086981) (lf 139103322218709)) (node (node (lf 117110136316053) (lf 3211535) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 15435874321) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 59930430971973)) (node (node (lf 1286173) (lf 3408193) (lf 1286173) (lf 1286173)) (node (lf 855785096552431766) (lf 109963645616186) (lf 855785096552431766) (lf 855785096552431766)) (lf 101553901350691461298487312) (lf 136904835899593)) (node (node (lf 11208532131) (lf 3457383) (lf 11208532131) (lf 11208532131)) (lf 8389107765) (lf 119311441666201) (lf 139104127590573)))) (node (node (node (node (lf 1204357) (lf 110620845065368920025317422) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 3391859) (lf 99517413531813) (lf 99517413531813)) (lf 516155) (lf 52232909905995)) (node (node (lf 1695919) (lf 1711436585126035516) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 13422362631) (lf 129205167022243) (lf 129205167022243)) (lf 56629748359235) (lf 6376054863)) (node (node (lf 100615985488019) (lf 3522845) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187603) (lf 126454038577176) (lf 3557187603) (lf 3557187603)) (lf 7315497035) (lf 61029808365639)) (node (node (lf 14832345237) (lf 3162443) (lf 14832345237) (lf 14832345237)) (node (lf 8120639513) (lf 123159530176596) (lf 8120639513) (lf 8120639513)) (lf 6107586627) (lf 13355938164705535475786))) (node (node (node (lf 1220741) (lf 13577312605488510992464) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 3383707) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015575691422) (lf 1810525)) (node (node (lf 1812127763) (lf 16913465584) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 16107044871) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 1585320401457348688)) (node (node (lf 84122774184073) (lf 3162411) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363464596172608782372) (lf 131952670539816) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8707854109071898132676) (lf 62129454243913)) (node (node (lf 14966595743) (lf 3473751) (lf 14966595743) (lf 14966595743)) (node (lf 34638710399027) (lf 125358956118106) (lf 34638710399027) (lf 34638710399027)) (lf 120960776315076) (lf 68726792478821))) (node (node (node (lf 6198790635083801870468) (lf 8892402629997261095088) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 13422862408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13356277955) (lf 105180088500219139439820828)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 13422362641) (lf 4228243495) (lf 4228243495)) (lf 119311039013061) (lf 6913040483)) (node (node (lf 120407194837147) (lf 3408183) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307680295) (lf 102266795671606) (lf 34638307680295) (lf 34638307680295)) (lf 16040714443) (lf 136904835916005)) (node (node (lf 123705863938201) (lf 3473761) (lf 123705863938201) (lf 123705863938201)) (node (lf 1548349) (lf 138553766936676) (lf 1548349) (lf 1548349)) (lf 122610110881991) (lf 132507057873069))) (node (node (node (lf 1679533) (lf 8121024568) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 16643981317) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111478853827) (lf 139103053717709)) (node (node (lf 7822230220957683957892) (lf 3326223) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7583703087) (lf 16107044881) (lf 7583703087) (lf 7583703087)) (lf 113813212455107) (lf 13134568226422340206628)) (node (node (lf 6241361947) (lf 3547567) (lf 6241361947) (lf 6241361947)) (node (lf 31339772813337) (lf 125356808634426) (lf 31339772813337) (lf 31339772813337)) (lf 132505178595529) (lf 136905372803241)) (node (node (lf 1351717) (lf 3391851) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 123709622493337) (lf 9298240007368015970476)))) (node (node (node (node (lf 1335431) (lf 132507192058063) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 3539315) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 516143) (lf 12765561280206010400794)) (node (node (lf 270353) (lf 139104060407996) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 14362001415) (lf 1417261) (lf 1417261)) (lf 56630687883331) (lf 123710025195727)) (node (node (lf 7896026205551489900678) (lf 3178789) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959840803) (lf 138548666662936) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 13208337187768711561254)) (node (node (lf 2214846491) (lf 3178833) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297269) (lf 131955623329876) (lf 136901614297269) (lf 136901614297269)) (lf 51132995624981) (lf 130307900137643))) (node (node (node (lf 188423) (lf 16175194349) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 1089553) (lf 127004935774371) (lf 127004935774371)) (lf 4228325409) (lf 51133398294605)) (node (node (lf 5570256915) (lf 138555110064352) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 16912449543) (lf 15906250925) (lf 15906250925)) (lf 1646665) (lf 1585320401323032608)) (node (node (lf 119309428007061) (lf 3309867) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608667668) (lf 102266661453876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449747535) (lf 57731273269289)) (node (node (lf 12819095703) (lf 3391835) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455803985946) (lf 136354072559706) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 120960574849172) (lf 68727060930661))) (node (node (node (lf 368657) (lf 203416228479026) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 14362386518) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1613893) (lf 139103322218715)) (node (node (lf 86321931657363) (lf 3227913) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 14362001425) (lf 11879702695) (lf 11879702695)) (lf 8560262142083443769540) (lf 7181492323)) (node (node (lf 102815008776339) (lf 3522871) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437233557518980268054) (lf 119858981978166) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 132506789404873)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (node (lf 8389107771) (lf 138553901154406) (lf 8389107771) (lf 8389107771)) (lf 123709622509781) (lf 139104127639757))) (node (node (node (lf 647185) (lf 2040025) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 139271) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377182403) (lf 9298154428528259072156)) (node (node (lf 47830836387863) (lf 3211543) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494582086001678942224) (lf 16912449553) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129206375243971) (lf 130307766132933)) (node (node (lf 4093878293) (lf 3457347) (lf 4093878293) (lf 4093878293)) (node (lf 8120639543) (lf 136351925076026) (lf 8120639543) (lf 8120639543)) (lf 132506252353741) (lf 9150666052579048063144)) (node (node (lf 29140078370853) (lf 3195245) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 136904298930377) (lf 62129856929895)))) (node (node (node (node (lf 1597603) (lf 1080995317913796814) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 3219847) (lf 1368103) (lf 1368103)) (lf 4228341791) (lf 121510733373595)) (node (node (lf 1319057) (lf 770110) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 15033171975) (lf 3288703013) (lf 3288703013)) (lf 113812943986883) (lf 122610245099727)) (node (node (lf 18143619768329) (lf 3162407) (lf 18143619768329) (lf 18143619768329)) (node (lf 33538930286643) (lf 109962437656616) (lf 33538930286643) (lf 33538930286643)) (lf 13758980293) (lf 15638257831)) (node (node (lf 4228112411) (lf 3391829) (lf 4228112411) (lf 4228112411)) (node (lf 101716973658265) (lf 123159664394326) (lf 101716973658265) (lf 101716973658265)) (lf 1531274456545771540) (lf 1071986469458493610))) (node (node (node (lf 1237127) (lf 16175194289) (lf 1237127) (lf 1237127)) (node (lf 100617059360931) (lf 11275378728) (lf 100617059360931) (lf 100617059360931)) (lf 1441185969645944864) (lf 68725718605853)) (node (node (lf 84672462880915) (lf 3219847) (lf 84672462880915) (lf 84672462880915)) (node (lf 8707709976289488486564) (lf 11274616849) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101424440460528091144) (lf 15101321425)) (node (node (lf 7969822186296669536392) (lf 3227955) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103915996881045) (lf 119858847760436) (lf 103915996881045) (lf 103915996881045)) (lf 7449731143) (lf 66527500738633)) (node (node (lf 1318945) (lf 3195229) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 128657893703776) (lf 105016045559963) (lf 105016045559963)) (lf 52232641470487) (lf 68727060930605))) (node (node (node (lf 630813) (lf 1892567) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 15301640197) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042021443) (lf 121510733455517)) (node (node (lf 117108525670547) (lf 3260685) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 15033171985) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769480) (lf 7181459491)) (node (node (lf 837756402579759250) (lf 3506491) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416639143) (lf 128655075131446) (lf 12416639143) (lf 12416639143)) (lf 62128917192781) (lf 128108608430249)) (node (node (lf 2886000675) (lf 3539301) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860077) (lf 136355548954736) (lf 68723570860077) (lf 68723570860077)) (lf 123709622509769) (lf 132507057823917))) (node (node (node (lf 1302673) (lf 16712016089) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 11274616839) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 6510338139)) (node (node (lf 84022336846697872777953286) (lf 3408153) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 100065759117336) (lf 132503030833321) (lf 132503030833321)) (lf 129207314800843) (lf 129757943210180)) (node (node (lf 10805813403) (lf 3227975) (lf 10805813403) (lf 10805813403)) (node (lf 3825639465) (lf 125357748158536) (lf 3825639465) (lf 3825639465)) (lf 8855446076609772716176) (lf 9150666052578913616040)) (node (node (lf 88253503491431971867082756) (lf 3309935) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 851282596235411612) (lf 9150593986187843240136) (lf 7584210991))))))
set_option maxRecDepth 524288 in
private def p2463722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3686411879a9b3f33945644d9d95d217945684d9b81460274391874109c211f45724d9981ce050a6cbc86d15e93656358888b191a272a6c9c09f013a04341ce81409b231fdc6c7c6d70e253636184832e9b0b03046c24d8b81c20d1a6c4c09f013a0da41bb838f15922af408685dd0281361e1d380e70755361622b85b49b07028c0508891109d35766ae8cf31a1936063fd889a9aff1d3c4114d7d8f4a1bb26bdc74510d11796051809d09521d6c2f284de9af3216c57a4d7783921ac26bac0cd066535ce11487149ae315843574951943625424f2ca1b13c935b63fa8d6c9adf1fe46b6c79b15d935ae1bb8ac89ad30f441da4d679362274c4aa4d65935628945074d638b0212542328c278b86309c2ce4d61813e02741b4838f02822af2667cccf1a8d357e0fd83369abb020c03f86b90d4d356e04f809d00fe29ec0898119072a050a437c74b10dd356607c85c69aa335441984d5785ea20c26aac7f5109d354e2c0859c99eb028404e839b19e9354664589409a9f1fe444d4d4d8cba188a6a5c85915d1352639f88689a8f16042cf4d45814202741b4837d1a0d16a603480650b5219ca695cd2b1591350e1c7886c9a83103c643496d887a2346468896c9a7f20043894d3d8ff234ee340889a9a7331fc37948cb9196276269bc561106934d639388689a67200438a4d318e8221a2697c4630dd9123622d848d098534b62c588b89a5721845744d2981f2349e20583549a4b190c4434d238f5e2222690c5850b0e30524a6c94d145e23f2614c85d159112ee2e484bb024d03260e280c9024922f650f88bc917f22fc22f8c289a3f071c60ecc1d00f93476152829f853e10ea68dc0f90b91346642f8ad89a2f0c241aa4d158f261e4428784e89a2720046754d11874209da64cc0cd1931343e1e8843c9a1b218c5644d0b87060c2c1e8832e91b323640314d098ff22bc2683c275047a2b22682c36910d9340e2c08d01819a167a67fc4650dd922ee63f86ec917322ec45c4cfd892a170a67dca2b119e167a67cc3e7111533de066833093ff01f440788ed138a27fa450c40f1141263e50e898e8807114428f84868803100c035840099eb08f413a4c238a5212024f6c529090d234e3318c228c1f223451088d313da28343c7860f10ad33ce33d8ce499e30e0c4364cef846609ca4c4ca0b131133b623e85b899d7105444e4c6798ce1c4a674c7fb113931be6378a6e99cf1a04672c415113d338e50d89ac99c31a04667cc270b85322e51789a898df333c63788591916298a66fc2b9068931be20a8c6e99bb0bd412f4cdb98be275266cc2130eca1c0266bc4950e2533561c4886c99a7084c3b287c90e0114de29a8536992300ac0138c9091df271c464c07d119223ba416c8a3088220b435a4cd187ba0ed24cfc99f144a272a667c85b14a93336405889a999705741e64cc98fba01c2496c8d11259331e3e4884e9253286c4944cc59982222a638c02b005231c2661c47d0dfd32be3f08cae9983232c4a24c6798ce27a265fc8cb134132f63fd8cbb8d9e1c4a65cc6cf0e2d322e44f8c8b0d02296a65bc6cf0ff61c9438a4cb58d02227a659c2e3012132c64a189668a6f14dc44d4943944a250a4ebca2513ad32be3f18070995b3044492490393a6240a38dc8010e3532ae23c85ae920f28744834ca9837610ba653c89f0a822272473c07d0292239c484ca1f121132962e1853f1135328e3fe889a99431a2444f4c9f87ea0f1a64ec02b004e326264dc47f00e132662c085a092570f5c44548cd919a24aa64bc69f09fe18b264ac4730b5d324e3f380709923190c2d24c8f8cf6226a646ca251445322e455889d0ff629aa644cc111281321e33f889e990b218c52a4c838ca6189a4a5c8d11295233e46789a499031bc463fc5a113b7276c50589a298fb0ccc63dc9a518f3274c4a44c77944a267a63acc31128d31ce249871298e31b3c378492194322482637c85d148931b61d9895991a62562635c029004e0cca634c47d09c1319e261898b919e262a632c4990b861504389497f943225fa631c90d126b27f449a4c6186160f741974c5f945e278262ec4650de1316e36786ee98b3160c42b4c578e061c0429587df00e1315638187010a561202629c6d10f4e1e42628c6d10f5e1e3a627c6d10f5e30243c78c4d9442312e51789ec9893148c1588070988f148c3154c4584fe0f22621c0fd01f63012620c3530e2a30fe4a989e79416279a61ec0c10b3d30ee0f78704987303041994c37878e30d60dd8626986705743134c31919a276a617c0f906a930b6232859c985708a41a94c27984e26a2614c8bd0019309e469899c984b1c1437f8769042d304e00681fd1825308e330807098431e743d182bd0a4601c260fc2e303d9307647388db80c622fc46d4c1b8fee1c5245cc8b90019306628087a0982f033c60ac00d1827018c45c8a1d11b13046517894c981f1f643eb8070981b106c44e4c0b8f6e30261f38888980f127c27d8454980b08ac1168c03801a01f445e8a1f11cd3006473807c97ff221c465c8cb144d2ff6228879a97f71cb44354bf98e7221aa5fbc0e10b692fd6102834497e72d845f8c37710d92fbe396886897db2d143968b4897d70e3458d4be986d20d045f3c37707062cd25f2cbe5179a2f543928bde97cb2f945e3872d17952f96393873917a5) (ReplayFast.packedGroup 6 0x21a271bc4231c6b1a4444f4e33964e2f045b682f5081e10ea718c4ad0a8a154c4274e2f8ce219bc038466d8cd619b40384e2d80da01bc1ff4e2b87ae2dca62acc5500661c0a714c3731c4f0c442058352941f283c42b4c418dae3102712c2070e0132ce0208cb29c4700bc01985b4985b160c6164e21856a0ffa70fc30b06122d3a70ec5db0b6531662328c590dda30c45094e1b8d9e1b445e848e5943a239270cc4510a09385e3898cdb0dd9359642b8d650b85385601780330b6d23ee4348af481ff01f407f88eb13fa23ea709c30b065d38462ce8e0d93b61bc21a8c85915d2383457887fb00ce0d4432b8e0f95c234ec6f44e0d914a0d426f6c309185d0d460338de906a2194c6f64e0b8fea34ea704c8011a7537ee3d788869ba70bd441a4bff8c5e24aa4ecc6ed13532ffc4ec435195f201940348ad50cf237a442c8ae90b76028c04e8a7b010618bc36188ab15e20d4456889a915ca1b3c3db87251bf6221c2458a2709b2286c22b89d90dd926a63b384e109be11c425a435190b22ba457887fb1bd2160431784950e5e37ec5728351145e2674510859d110e115c3d28dd286a326a44f085c90e3222741a88c289bcf17c46f34e058f6e3812703ccbf0b39268650d89a09c0b1194701c59d17fe2682700ca27110d37fe50d89d89bd32b646f48d789203286c4804dfd882a0c2467c836b1bdd37ee3db8cbd1b4a221a4c3ca1b130d37e636b88011ae5331e6638ae49bdf289c4a883549bd32b644318db892af25bc4ab4de58e4e1ccc5728ad10bb2378a086cabd021a2b226dbc85f1b6d36763fa879c9b0711942d24d19881222722d4c7f715d9019e032806900ce19cc33b834d9152229c6f28af080cf0d345728de915ea36742d48d191bd22bd46d480670cce2b8456e867d1b06370e3fa889a8b5337a457a80670cce2b841a68ae50b522b7457487270d9e37bc6c187f51b862b642c4867d1be22b446fbc4951beb170c3898df393ce26ba6f8c0a3013a29ec04184df09c211bc25a4dc39bd22bd4574834d15ca1c9c6e14def9bd236a457a4ded9bd62b826b7c7f51add37ae6738c289bd3019c3338ae115ba19fc45284a995e221646954067869a2b7403280690c5e19d42548af500ce374642d8ad889530d3457285a900ca01a433a84a91ab636765788d6d8e7221a26adc8ab15ea0e0c6c48d5a895301940348675069a2b743178d6d1b3a12a457a4d9d95ca22ac0338af115b21cec3928d9c895335b439180a30b522b7457c834d15ca0274317873f17f21c9c5688af115d2137c24584a915b21a242c48dd1135b221c4d68a269ba3028c05087a50f5e213c4088aec9adb0194034867515ba0d343178dd115b2019c4358af480cf162457c8ae500ce01a44558af10fe61edc3448887144228bc4da86131136353c2718d6c9ba321ac6bc434d8b52374403280690cee0d3442d8af510be2ba46e18de38e461ccc6f14dd78fea22721a6cadd0b5201940348dd10cee18bc1a68dd6935b286c4d685c29bcf1d9c6344d2b9b022ba21a6c3cf15b21a242c48af91116289c50d89ad113e226c6f38ad1069a2bd442e8d9e869b21a42e3886d0e660d346954de798d21d443b18ae90ff62bc26f1cc6915a1375e56c8add0d123744040807f00ce01940418069113e226c6728409081e1fd45648acd078a0f1c0b0801b003a0a4c281879b0f9221744574dd19ba2375c57a8de715e2360c3b287231bc5379e6eb8de595ea341e050809d10d221b4391872d0e8e0da41bb8ae91a0e2b026f1cac11bc30e344394ddf9af62bd26eec213158931a6051809d18d1376e5058a089baf2b7442d8ad90d1237446eb8aed114a353c5784dd98ac212f26ebc08300d21f443cd850308a2374e43a86fe9ba302040418dd31ba22bd46eac859104537464488dd315e21fd42d48add014602743178dd515d2374456a85831bae115c6d48d7b15a2137c24584a915b21a246134dd79b521bfa6e8c6671ba1356e6ad8ac49bab020c6e980810e12208a6e9c7f515ba22a46e8cae11b9f19fc44d45a98d8616a263cc2130ea61c0a4d2c9a518f20cc26e6c40f1139372e3d38dc69b9303e41ba8d59082a359c1aa4dc78da21bba6e2c35518860d4a474c8e900f937063a686fe9ae303cc09c45a995ba027c04e806500d22b8433986750b5235c46e0813906d217d457a85dd15b217cc5688dc515e21d144394dc58cfa226c3fa8d8310e31c8c4384dc195c218bc55e8dc115ea17c42ed8ad115b2229433e858915e2158435789cd143626b46ac8c289b8736244394dc18b4e2b843178dc10bb22b4433f889b0fea370c6bd8af09b8736a46c14dc195c219fc4338abd15b2180c2c48dc3143627346e04dc3814602744d685c3091636a426d4dc18cfe35da6b8c0f31b8219fc31785dd0be617d456c8ad115ea16242e389a9145e27246b886b1196a226c57887f51b061c8c21b88729b8319fc079862f157a370456c85890b8e26a451789c91aed370655e85db1b7f350c57a4d45872235145604dbd8e662ba24e8c9d313a136ee3d488869b732fc45644db797de2ba2626cc4d0f2136d65648bf115e936ce1a381ef0ddd36c6662832e9b4f369c3584daf8f4a1c026d6c3dd1115356e1bb838f1ac22b2455e810501ce356a6d5c3cf111536a639188689b4f322c4e44da598be28826d1ca2f1405)) (q (ReplayFast.packedGroup 6 0x26e275ec90918013aee2c485c69d730e341c18b189d6f3adc1bd838716693ade58c8371163529ee1e88a7a9d6b3ad45d68689173d3ad633f868117393ace5e18635176d151e2a3855109bd3ac61478cc8899f133c269884e9d5f3abc58d839115fd3abe1be837b15f53ab65af87af16b53aae3f580711d5311fc3824ea785c20b940f64ea5851e39dc3ce4ea39cee1e6a750c08f0a9a1e8c52c82909d3f1d044394e9d8aa2153422a4e9b8372045a74cc551096934ce36b8d329d1f3a3c74bc40f113d3a560da815e9d27386c3d786ec9d1f33945a74e598da21bb2556caad17b21ebc5e54d5d8836227a65ec08b0d4d1a96018802f06891a8e352808d0d452ae641c88410f352ad639e87471799014e04e805295632ac458d837515f52ac61c5837315fd2ab63d487b717912aa62da818f0b5d2a166ae865b15092a96228847315292a0600d8a8095430f743db8a89153b33044444a9980da057a54ac79b14b21fca548c705149707a45254a8d8e8e21aa544c1fb18c12a1630d865f14b201c2540c0e114fb0d141a182b9043129ee185837f03f60cba53ac40b06e610ea534c50108a929663cd82b10f45292e156821694732ff423f85030f3528be0fc8c5a944b1c9465e402194da008250eca571439286e5298a1a9433291c50c4a1794ea285a50aca5d1429284e5388a12942329a45084a0f949e283a506ca431419282e51d8a0a93fb29944fe49f794c227da4e9ca3f13a5271652589c4937f29644df49639472258a01ec02d0079287e0188e5881230b547474053805a014a027c02d009d01460168050809302540244047812a011a025c0950095012601a8048808f00d4023404b806a012a00cc0190121005e00b8090802b005404840219562008250eca990041286e54a802094332a240104a179572008250acaa10041284e55a802094232ab40104a0f95220082506ca850041282e53e802093fb2aa401049f7954a00824e9ca81004127165468020937f2a74010496394f60082043c0870041021604280208087010c01040418082008201ec03d004102260448020807f00fc010406392c6018a006c963001901f64e2807c918b27144624993938a264a46fc9fd11bd231e4fe88c6918727f4461431b94320c6a460ca191181246e50c891a91f3286447c48f3943223ca46bca1911ad26ee50f89f6936f287c4df4991943e2642498ca1f1261246650f8918925f2874497491f943a247a4b8ca1b12e123ae50d88ea936b289450748ed944a23b24d8ca25136d256e512895a927f28bc49f48e3945e238a4b7ca2f136905f64b7817c92c325bc4b0490592de24124bbc9d3137525d64e989b0889b282c2264857942e215a4b9ca1510ad25c65088856927f283442b490f9426215a226c977089923b64b9844c91d725d422648e392e2113218dc93f063505f6487817c80fb23b403e48df91d601f2031c8e300c5237646e8062918f237c031400d918e0032462c8c50019230e461800c918323040064e178d9e385a621c0371885301601c8c049c63010c71840c98702032238dc6d70e3539561d28e549d230dc44364101806e040217bc09905ed072e04b81ca81a7009c06940d5804e03520ffc02903fd08060148200846300e4118422f807208ba24dc03b0935127601d849c88d700ac2354469805611a22b1c09b0ac501260128048808f009402345678136159a2b2c09b0ac9012e012804a81a3009c0684e59855a3962747c0a11d1d364e2f48d92984700cc6114cf58eba33d24f6c03313d912d602184b4895b010c25644b1808612c2259c043096512be02184ae890b00cc2424053807a014a2bfc0a30afd15ee051857a8afb028c2be40eb805e03aa076c02f01d903be01780ee86030284180430581420c12183c0a1060d074604f81d0809f00f402741d5813e0752028c03d00a1044601f8110822700fc0894117807e045a08ac03f02290936020824c848f01041234119807e0462240c033090103c601780f086070284181421d806208720e9c09f03a5092e020824a849f0104127424980820922243c033090d120e0198482891300cc244421b8062086a10cc0310431085e01882169cb700bc72d4e198a3e3862201c03308053a3e15583029d1b07241c0843c9d17064433c806f080d3a2627f881b0f353a1e02684de93e7282c4f94e85809a050a741c7970c553a061978945943625124f7ca2513dd39fe13f82e89cfb11ec3834e7b8fa61e6c28f86fe9cf306d41e34e778f9a1f3c0384e75850e0f12472c8e500f939ce279879a9ce30ac41494e6f8a521c126c7c4951b1d39b63248e6b87de222a734c2d305a20d4a733c4230d0e227a732c1790661238603189c511c1398e34485890b85398642886ec9cbf063c3664a098f5222224e7ca091416273a6b3c30901f20dbc1ab8d670b9522f645e800c9cbb0f3c1e24979943e25e272dc0bb030203ba72cc1e90435395e0f583c49cab01342fe81409ca718d44434e51809a1382511ca2514462222727c2ad0789393633f8e4b9002226a724c28f0789391e23886fe9b470f3c44449e19b462782722c4fd08a9390e2c48b8c9c8320c44448c8d140938fe23d86fe99930f341e2818318411fae3ef8cc88fd31fa403787ea9c7b1cf46ab4e3b8622106c1da442b80da01ac3f644298856022c2144e398e66) (q (ReplayFast.packedGroup 6 0x300449b890d00ba161c793814903e23cea7d5c7010e0a1d9c2404cc1998236b2766c38519ed39b642e8ac6990b318c1ee8e8d0616164c74b867f0d0e103c7d5837f1cda32145138a21128a25641988ecd07693eae33f8385190a0e1451688d11ed53ea6013802906693e9e31a8dac9f4b322c4c14fa390b221745ae4c639d1a318c7d0ce970d023e5e42d8b229e47217458d4c639d1a318c74b86811e453bee2c085c298c70c2c4528c631f2e103c1e8837f05ea10ec4b48967128a256c1988e1307b20ed444f889d194e05ac0f881a10cfe1ffc3fc8a9b15b63bec6004c638c0e0c2c7d08e970d0e103c1e8837f05ea227421d87ff0ff225a44b3894512b60f641988e13076a0ecc054816b03e2318a7d0c40f196a3e7e42d8ba69f3b25bc4e44f9b913e3e6642d8eb49f2f35045da4f958a9614127c4cf890c453a36746888511613e4e3e486fe9f23292c3804f8f819e351a7c6c74d0fb61c027bfcbdb0da22f32746cf7f1d1a3a5a7c5c04509853e260da862a9f0b237c48a4f5589c61e6a762c181017603aa746cec506160eb433d867f1eaa2cc45f18bb70cba189c0a2840f1f0a0c2c1e88e8d076a3e1e4ad89669f0b19fc5db8681175219ec7a68b1506da17747c2894118220d4c42f822917a93b1e01d80351d8e2a3a7c2c65d1c2a16bc2d986270c4603040c080bb02be114428f8331011a01fc1e78505181e225a732c30b1cc93d5676d8f5510d93e0e4318a869d8b3b147bfcbc31db62c9a762cec51d2e19fc5928edb176d3dde3e888969ccb0f6c7324f758a36236a790c93104f93b167ba8e971d8a2cc475b886c9d8b3b147bf838519aa2d8c20d8f209d8b3ddc34086850d0e181c76d8b6308360db460683d11d893e063e887049eff33545cc4f2186163c827bacf751efb2cc47bdceb910d93dd67ba8e969ef309e43ce4f779db62e627bac6811db63c6a7b9c3df11120a741d94f71883e10746004a2f8f8628ba7b7c3111a4d3db62078f6a8af714742bd4f6b87ae3da60e4843c9ecf2b1400a8019002e28327b2c18b028529de3918700801b13ac4ca806314ee00327b1c6cf0e561bc2473cadf14b62a7c18583dd10da2f0c7b08a27144225144ac8331076a227444f8ca702d602a40fb81a111cd3d8618583dd1b5a222428d8c6d1eba05bc0bc83b51ebf0cc44a2895c9ebb193c46389c09eb7005c4e94f559eaa3ada7abc01714253d367a68b62990b227c4338681190a31bc7ae868707ba22246368dad0c8e39b41858f57118e000401b8a87121a0d540a4894f12b60ed2642c681190a3d6c7aec85b15ad3d6e3408e6d1eae218c54b4e6d86160f747364efd90da2aca736ce6d144e28844a289591df93d6644f868110b62e2a7abc6850d0e0f746d688890c8e31b446d88e1180227e444e830b07ba202416687ff07661f144ae8945151131b61858c6c9eab1a044318b229ea7232c4444f51814e16342e34f4f90022f527a6c6811e353d2e3c5827c9e9321745a94f4788fa1c1a7a2c5b317313d0e23e85ae9e83384c1ec81f1182902be2c680af0b8d3cfe23b85ae8eab24340a441f786160f743ff880d059a2f045de83b30eaa25744b08945145a384c544888903de36bc5dd405d8616289c510894512e225641da83b303ca1e3413e805d03ee052479ec0c706693ce618583dd11be23944868f391b5a2224325864d11b231b61ec829d18da250279cc30b144e28844a289591e720ed279dc0cf06693ce61858f030662031c0a44f378b0e031c2cf4f3593ce243a652c68f19493cce3478ccc9e331a1478c4f3196921fec5a24f2f8daa1b4c45e4f2d8d023c1a795c37f07a2103c18589411292250c4ac88cf12ce0ed41d9889d113e10f421d81a1059a15040b482f111ca3004464891111b224244e381cb02921a4c066858d1a8e145c2d04f299dce3404793c5850b0e22f2792c1eb05213c8e42d8baa9e430f447864f1f812a026412f4f1d828a189a777c8e51802236477384670b493b161858ab315e63b144a08c1112b20d5473480af07693b161858f030662031c5598af31cd23bbc4a74e6986aa39a476281009ddf256c1da8eef07653c6e4318ba89e3314dc3574f179e2209f278ac0c70b41364e5648abd1b262b62789c4650de9318e0a48c6304f93c462c28f0f8dba25c2786c0cd1d1a3c2e65883309e130a143ce4f078b02171a782c58112e13c0e18583db1e03033c1984eff803200540204efd866205ac1da4efb921224c413e83b90152052277cc7c91de53bde3ea87049deb01142634ef38e9a1c02778c1fb0de93bbe16688e69d9b02a47664eed8a9a386274fc3871d3d18de31b8ec09dd71d3c3b08bbd0ff62f02774c4570b413b9e322864111b50f6618583d88b330ccc42885990de13b963fd8c0c98eb31d41994c7d819a31f46804ee38b0a161c45c45918b222302770cae7154e30726c2c1fb1b093b7e3a58b7e9b0b275c4a186f11b0a0cca76ec2270446300a319c5dd0b5d156e319855b0d5d3b6e1c3886c9db31c0c37f82bb042d3b3e5988ecf17bd3b5e17a843a87b30f6476ac1f7065d3b4e17a88329da31d843804ecf85ea0dfc21d4ecd8292034c479890a9d9703942dc4ec9883e107460e4ec78ac2131235ac09b012e1ad256ecadd0032005400b89be9d7b3af40a34ec591f223a2761c6411d83119c2ce4ebf9342) (ReplayFast.packedGroup 6 0x1fec44d84950e4a0a8456b88691ec3216c57942a18ff61c943db8f6110620a846388c311452227421a88889ec300ec3fd87250d9e1edc5038a051bfe323462d86ed18e2221c444889d054a118c0bd8f591e83236c7a044b98bae16ba150c03b0ff61c9436787b7105e20c42ae84b90dda30c4514889d110e22247ac8f4102f60a8446d4f598ff61c943db82cf058a32dc4f0883098f70cc463d859e822306c40884f418a7a069c6004f3986aa0b3c1ab4f2181860c3c1984c9b8b6616d40c88c9a9e2f1dac02684dc98371b5c60d46f98df21bec2974f0f88f23a32642c68b19992a8623f8dc095131a2c44d4a3d8d122e822f0c5830c290f6e05c80ea87b30c2c7d68c8507ba07c455f8a3d14fe2cbc20783db15120f6459885fb0bc2227c7e7889d194e2bec59186910ff2033403e8fe3126e289c510894512b20cd463683b287b3335457d85f907b12a2659085ef0bda2bec66a8b3087b729fc55f83dd06162a245508b31113e3f3c44e8ca70fea1fe43fd8b2d16563c3c5138a21128a25641d983b50342237c03e890d126e31b419a83db018e05243448f969e1f0f7444487a50f6e2ca43ce874f1f212a865448a7f157e0f74185889f1e1e289c510894512b20ecc1da8fcf194e068460089191d722a82787ca7f147a2afc6d68fb50c96193446d886d1d6e218c59186910d1e3f82544ca89166222743fd8859165536be1c080d298db076c14d827c95132c8453f8abf07ba0c2c44f8fcf113a329c3fd8b2b1512289c510894512b20ecc1da81a111d2246c55088611d6d2a865fc832f03b60a6c1004a8994fe28f455f83dd11123f943db8b2516523ef41ec486f8e722ca20eec1dd04010f666bd8b1e83e332147d6886f1d2e07c4207837f07b11e1e7908c0087b32a243c383d9154231b44b28fa098db36b43268fb50c96238449b83dd11121ea431c830b12b23ce41d98fcf000609f21eccaa115120f62550c30b18d6250c4b38fa095132a841ee8ae319d22b9c3a78fa112d2259c4a28c8d18c222240f78dae87b31aa41ec87879f8a28b21ecc3dd1b5a3d843448fe515263d6454b41f19d2e2abc5358aef081e0f642fd85ed16262e5c1c281f087b32bbc5358aaf1e1e0dfc0f8c3dd06161e1c5138a21128a2564630833107b20ecc1da889d194e07c406381a1059a23a403e88c1126e3c5a3c3c3dd061636b4444864b0c9a31b447088db13f21e1c3e28a89128225641d983b5113a329c0d082cd18011e1e1858787128a3c4419880c71e811e1e4ae87869e1f0dfc5cb8aef14d62abc1ee830b0d523f9c5138a21128a2564630833107b20ecc1da889d194e07c406080a903420b34474807d11823f5c49b8bb504fa18447874fe7972e2bbc53583dd1b5a3d843448f59174d3f8e6d68fb50c9a192c7f14fe58d1a1a2c6d68fb50c7a18fc7f1c8db1fc33f3c6004f3987ba0c2c4ac83b51f9e329c0d08f388f0f0ecc3c3889c9fbf28844b786129daf25845164c859f5a3b5c64288a716653f762d08fdb919e25ca67bc38119ed321676b830b1f5a3a5c4538ab715ee2f8420783d106fe32127ecc4cb089e120a7ebc6530b65372e39e8dca91df23bc3494fd588a6152c2564dcb83f6372a7becc7b0b413b5e4378f7c990b321476b4fd39862243a7e8c09b013220ca7e7c41d1f9b1ffc44e4c938fca324a78fcf1f03f62b8a7e5c6670b653f2601d80370b913f1e36b89b49e77018c4cd43db86160f6c79d4fc388ce1ee47784ecf8da22a363d386ec90df0c2c767837f1d2e21bc5468ab315e6103c7e14fc591a23e862078ed690df0dfc5ef886f17093b6e3a58de09d9f22bc76d840f06fe3e844a189671d9d3e862078fa111393b3e5468ece9f433b6c3fa87f90ff62a345ed8bd514f63e845e64fc39d9e0f44642c96912ce25144ad83d91c260ed464283b29daf0f4476b4fc18cce3d0a76dcedb17bd3efe2f58fbd8ca63d0a767c3d11d9d3eee38988510b853ee63248fb787c2222a7dac3df1f671efc4444fad80ba2d047d68e970d02216c59e4fb190ba2cd27d7c38b039211027d6c05d16963ae402e886d16953ea63dd88309f4b1b6c11187149f431f443a88f910f393e662d78f8588a2147c2414f698c4e3b142db4f4b881e3da2795c62f0b653c0e7d284bc9cdf39bc382870110721d8c5fe84809d9b071c0bc86b09d1b17642d74c3983de30e2719c5dd0b65239e32e85b283ef19747a1405d86163a3402e8a9f14b62b7c5938e33178a0f747a5840f06fe239c5c7889f194e22740fb8ecd1e56289c5108a2d128a25644688f03076a10f40d08f5f9f0a072a795ca5b15be0dfc1ee8a9f1b5a222431c87a51e5629ec6308bbb03de3b42473c37f081e164c74b88e70c0e3e627a5c05d1d1a38cc4594ecd87ba0c2c1c28ecd1282252c4ac8a2d076a36b40d086391e7107960f28f4a9eb30c2c317860b1c3a0ed40608f5e9e7b25141984f2183f63cf47974e33964e2b7c54f830b075a22945e0840f07a20dfc719896912ce25144ad83d91c260ed41d9889f190b329c44e81f103420b3460087f91e41017602e8fa11d19318e28f862a80bb318c1ee8e8d061632142078c871eb2190c6d68a27144228b44a8895911a20ed444f8ca7113a06847d4805d013229d47364fa9806e00e41ad885d150d01761858a2112b20ecc16683b5144e25147d4807d11be)))) (q (q (ReplayFast.packedGroup 6 0x41244358369070e40e2018cd710b9100be008800f002600bc6788a0c805f008c0178031147f0e4c1a24533859e14ca352c1e103b20cba299c2c3087512ee29985668047003c00880130046290c5238a530622271471b8a170d4a00bc0188415147e29741a2834709760f3c4458a2d11a221b421e8a710392406251fc00f0022004c0118a43148e294c18889c51c6e285c0178031068a0d1c1e78a6d004228fc8068888947f291c20a86a50046290c51688d110da10ec53882f5074228fa536ca6d115629c271bc02f0062388e1fa834694af117c2ce4a5394ae294a536c6a510d9295e20a8a4694a7294c352c02314860da43524a538046290c01780130022003c0188a5312a225a44368a71068a0d1c1d083a3079e274c505843d08760bd40e48a6d11562972529c0130022003c8148a4706a6008c521802f002600440078031068a0e8482c89d2947718e444547878b0618e42cf40238046291c3c38a5719ce297251bc3e31da90a7e1f1829f065d28ce3218dac937f17742da4787801e00440098a4706d6216c81441bf851a0f32019c91b040100b629e87128047003c008801320aa285c1f3803314761e1c50e85e3148e0c241b58a37146600bc016841500460d54079813b037e10f44b48945066222746538423014e39a2011c3e7146e28cc011894f12a232344a18969181233e41979053087a227c44e8ca7054e146c0ba82c7033a30724ddc2dd0f3920a6173842e8f0f413c0098011001e00cc51d89bf0b7617ec78683a513a6388c5298581148e0c241b5841520aa285c44e8ca71c6e1e1c82d83528f0f28dc5198c0113760f9c011894f12a232344a189b512d23024445832f0f061e1c8298829054e192c3e2505b802600440078033147616ec78683a513a6291c82cc22910b2299282bc94512a22344197835304a6414a82ac8a7137d413e0098011001e00cc51d89bf0b7617ec78683a513a6291c184836b08220bb4112835312a225a4827905387ce10ea823c29307953c061f28f00937f004c008800f137d343e1b5840b1a1d3fb63fc889c9c4700cc51d85ef1c453c36017802d001e04fc0a18f078356046270ac45f1181293e44f8ca711dd26fe5098e91148d00ce0098011001e00cc66a8a128067291c20a803291fb0f9c0668643209912ee70a8a5c8067003c00880130976285c1f3803314ba0724523830906d63c3421e8a1b12d223f44a88c2f14ad12ee0078013002212ec42d8a1c91fb176c71144bb8066297452383090026004400784bb1436411c4df85890cfa372225dca4701f20724184836b146e008c0668581024a23fc47e8c77128630446458d0306620d5479c8f070b92190432283e3130100ce4538a4710b6295c07c830906d6004c008800f142e0f9c01985ed0bee294c52780cd0b023fb419889411292322c48184ba8067003c0088013142e291c42d8a5701f200cc3178dfc80670f9c523885b14ae03e4184836b006600bc2dc8a53019a0cc44a08c1120a310541aa504f914e285a826c331128a289c67c4d67892a359a7bec1fb0e863df2825c80711c9412601980310e461c0a211c42306aa069444f4fb387da3eca823c033005e19742db50458cfe227c30a8409028a0f1a821c6cf1ac941061aa903f99120cc281ec44909d140ee4ab8356a0731a945214173888205cc21d50378a22144c6a95035a06610f40ba81711a8d40ce0bd81771a8d40c60fa8f2699471a3c651502f87ae2222806c03300624032816c28d0f3938560098011001e18bc3218e15143540ae20a83528dc732344438c77136a1b8c2ce502990da284a813c22518014096771891703fd408e0a1813f0216074a810c6d30daa22e27bec46518ba0ccc4288f7c934b26942d24d379bb634da54eca9d0661407e5138888a03b0bd453a501b892a36426a8c581019a35446ac5019874628ea80bc143027e06ac0e950158f961e6a809c1c91a0640464cf86b09dbb1c5c07b8edca01f119c22f8c14a01b1e943db870514c1402e49f8a20a01315343155007835e074a802c6811d1d400e1c8886ca003175c2d94dc783fa371a7ffc7d50fa601c27fec0e706853fee2e48d1b9be61c5a466c22901f2125439b80451a3626bc4d988cd120a255c12e812908720d627fcc76d09c13fde24b849918053fd61fd83fd00e13fce20583551fe3255c42b4fef82aa18aa7f6c581019a3fae4d285a09fd3113c25a4fe7830a0f2a7f2c2b107953f8e1e382af07993f860d486cc85930b240ef827a9fa70f1c1e582df1ce13f1610987009f7b0f9c1bf81fb1f2137be20a83091bde30227d0c73d0da21fe43768f979c7a275c502441386aa3ce420988e49f2337fc4a286ef1eb3214c1974f419fa61bb2609cae1002e005450a497d8daa0c344b846ab83ea304a234c3ed088f1f0c444434f8daa0c344da42a18f6e1b3c39287fb113a0a8438989e313ca32345038889086a20c2150c7fb113a3d6444d87250d9e1edc01d82a10a7a1aac5038a051bfe27946468c5b0dda31c465b88871112111c28b817b054a2604234897d093616f41a744698a2e07644bc88bd08d2161c1a7c86912e22bcc1a78e6c930300ec7a046ab8ff6226c29e82a1007622747ac81a70e4a1b3c3db8fd1105e2394464899713023e443768c311452221c28986ab0ac53e4629e84470a22126c34085628543) (ReplayFast.packedGroup 6 0x2a92033c09315aa194c03347bf913e068c2e3439d87d60436326888a8127024c08685f915a20e7457a87bf1b7a21a2230c64b08c21672086c39d15ea421c56c810d10d9260622b85a2873b024c2c980a3013e0d442fd86cd0cf60e741d1885b10ba423a1cec065073a367a032c09f013a01940a18141017203ba3dfc09310da21a45f8838d0e462b2411e8ac085df0bbc7fa44a990ba10ba049cde90b022af41a68af90b26020403f8065010612a432686390c962b748578af511562bc44c08ac9085e35145628093079e0f5c56683c702ba03b4094c8790685024e20a837501f229e40498a350252323444487a50f6e1efc57288db1a563f1456082f5087625a44b2895119c632941ac80f7204d04a620a837501f223fc4a7896713560d6421d8d590b923c3444e853305e61fec0944d4586ea03341f38309207e42d24c0d0af0827217457a406980d21fd43fc8aed1ade1e742808a4b1f5504a60498a79146a2364209831311c2248c46d898118020d640e08129046103de07b86910b8d32966458ca4984f08341a344a9957a12a457888ab1b7d12a62548ad1184e1c8c4348af50ece1d6c572909d15d1309e6f48581157a028c04e8d4515ea0d442fb908909c2137c22b848b184d351643688691a8a1cb457444a980fe020404184a915ba37a42c08abd069a2be42c984b71af6381457a8ae506a234ac85c8887144e2684494859d1a06115c5628703042607bc5608cdd8e9201141c58cdca17301a43d287a915da1bfc24085010c4635bc6474d2b86a221fc3a790891a5512a655e8de90d1236fc45584a8a16f0fa421d45358a6a150441750b5882a30ba859c5010c4542c656a85ef215f350c55e50ad89c6188a6b0ccf11ecd04361bb8d61071e0432855c1c1087942a60ae83caa14f1ebc3774d6b813e02741b48139020a35aa79dcf3b0ac927663db89d8a14b190c701c7a91c05428e31c8886a14316046fb509f948e10f284ec8a705422be267fc73b19fd426e0ae862aa13328146468dbaa12f190c84ac46513b1424e2f78abca12326d44a78c2ea11f027c04e807f211508f6050809d047a0e6413a4c698ea231a2846c657115d088618982212055422e0a1814101720462843d08715d221846dc50898146027c33d86810d9a2b82843c5bb10d21c24051809d01061c8c399908315a1421607385b2a107137c7f484e0a1031f4c23a879b0aa6115283fc3f5078941f63d3878ea0f72d3c6fc8b729f0f063c611801d01d929d6205831114ea3e1c1d95079851e1e82838c345068206348385077868241d61f883f300e141ce1a283410e021c0c0c6852b20e30af40384c1f8f2a0aec60f8cc8a0df0a341e282e70f393f361628fcc8f7b221c44587bd07c22362836c3c7079a064415780709dbb317c6458fbb0b86172c40588510b16163476e4fbb98be322c7dd4cff8f4e33fa835c52d032201c22c8c58f0b2141a64d886130bc2227c29d819f015205ac16988df11d2300448688c11e5e051c18b89b48c331864309819f02de3af2833cdff128a3d643784d2f8f8234ba832cac9002e005400c8a18a0c72274653819b058e3002830c02b00521bd282fc06313f61f1282ec0e101d20582804d0090c4d267e0679059133e351a82dcabd002e006400a8a0aa0870c24821464186120dac1a9455f8abe19048065059838e19143584fff831a03aa7fac2f31839003e0078ff49927003c6494f29801e3ffa64dc00f19353bfe0078efe9d57003c7554ea5801e3a92758c00f1d61021e00780869d47003c7514a85801e2a12042c00f010900fe007803e8113003c0444041801e0102021c00f008538be0078e2e8fd7003c3f5466d801e19b2664c00f199139de0078e76995f003c65748d3801e234a624c00f1891315e0078c56984b003c6124071801e01c2610c00f1841303e0078c0e9dab03340e48ed514c204ac79488d5009541562958482a09f1a2444d50498a3e140a81cc2b506053ebe0c1815e9a6f0ab41484bf9830a05823aec00f12c6303c1fe875d14261f443e580211a6e2fe44fb4d3786d20e3c1a180e3141527161bb8bf892d70d0c1a383a104311d76007804110ba28644b18c0f07fa1f2c01087d70fb21f443d28085010e00f42178303082a25ac1a183410302086464f8275138a1d7477289fc92d7003c1fe802113ee010c01e808907460e8450589d304320bd439e834701d2121c4538883142a15f426c8faf141e34dc4b5503387260862814c8611431406634884191145403634086ae911f0f9c44746ab88ce117c3554f7d90221c82786c5c90a7a171a77ac5810b4207ec76a845f06660cdc429830f20661bbc46082a911b93b560fa830d066500be2c080cd005d33066608c609c83207481644bb808a3bd425d84c29c6f1f0c1f48888822706c40894c7f8d12353a532ca27181100be3a1846518fe00ba530c3e303fa0cda12ac4950b1219f42e14129825209542204a53854200824ddc24905ca26ea017c1fb1efa214c62e402390022272009c64311fa2154680400f94a6003a008c4191839003e009800f0022284c011802f10c22992017c02f1a6a29826b8c6431aa529c62c085c894db188c0cec5550f35066e0cd819d113d00be0178a5314e129763fb82f507ce3902529c85d0045291e646896694871fe46e6402f80260044007802f13a6)) (q (ReplayFast.packedGroup 6 0x3ae45788bfb15d1019610b87048063020c040807f013e3d9c01880650706104a032c86d15ea2174018cdb5159200c457c809f01422b441a88ae5014602746f388a515e201a40f787010e1e2bb40338abd0bfa019426f83a509162b0417a885915d21cc42d489e11b21049648289a680cf0d445728ac900622be44528af101422b446f38ad50106020403f809f1ece0dac0338ae110b60d3456c406980ce2b841a88ae500622be4041808100fe027c7b380a115a2379c56a830906d623ec3188add00d22af406681c91aea2524481812501f23742034c06715c20d4457288a515e202845688de7013e17f403283a5158226b457485e515b210543408d3d11462bb4387806891f70d445728083010201fc04f8f6701422b446f38ad506120dac6628abd11f631f2662c09f06a22b940508ad11bce2b540188af900ce2b84051809d0bfa019427084df074a115c2458ac1135a2ba42f28ad90b0233846a949ad914a2bc417a8083010201fc04f8f6706120dac398822904b22494608902a8063020c040807f013e3d9c1a88ae500ce2b8401883e70f4a26b43808ad503de190c6828ac9198a0dea682c083010201fc04f8f6710ba33c457a49ad81422b441a88cc315c908f623e85b6813f027c11e434d81f20724340834d1e5916a63d2870f0b5220c21bdc36b1b1902866828af506f626b405080a306a22b943b0884f0fea019c7074d059a0a219c03388b09a0b0dec4528af510d20d44572837b114a2bd44d6808100fe020c391874b15823f146b0437b80ce22d442c8af115d21fec397837b00ce22d4570856108ae37443408495097a3eec4c14cf58386347a4b1cfb91d91223e63b8d5286f70d44572837b0dfe26b45788ddf1ba2019c570835115ca0dec37f89ad15e21c3c69e8aec86f70d44572872306f62b646d48af50ec21da43a78af115822ba424a806715c2158434087fb1f76280c769470f86a22b943d287d10e1d0dee1a88ae5111e2bc43b0876515ea2b044b1837b1a1930a6429902a92c7223c4b14acd803603aa4d6c35115ca1e943ed870e92c70d445728af10ec221c457a488f9b6e35e2387caf9006300c411ecdeb1b2d00c6018809f86d20d4457280a1013a027c57a838d1582084c6f8409f9a0a2b041b98c28806308f456a806715c2190c04f809d010201fc0418f670e1e0da44b1837f06d6223c1c08ac11592289c55e8d9319ea268467180650bfa16046a38ae915a2030424a803092c7020c040807f1ece0e0c57a470f847a2b540338ae10c8638044368af50106020403f8f67047a2b540338ae112c62b642c0885d10b22b245748309135a25c43878d3a92c721b46bc48fb8b023742416c3d7203908f61a88ae512c62bd447d80810ed208f4050809d105a09d4566885d049d20b61cd882c9a0b0d44572876901420274688496392c6020c040807f1bba366a4b1c35115ca367c47d8d05040e258c06d8d6b10d9341668288fb014202746f8cda904ed37960738de3873e0d126eec35115ca08f45748ddd1bc621a26eec35115ca23ec1098ddd0b5634141a24ddd86a22b9447d82131b521c0a6cfc23d15d2367c6f288689b3f0d445728477047a23ec6cf876b0e0637c42f98abd19aa37726cfc23d15d238e45684d1184263442634c3dd111108f60338c6911f60d44572875301420274040807f0106217c56c885915ea421c301823d1592341413b82131d223d9a634c8fb06a22b94040807f0106379c634847d15ea17cc63c8d9b9b3e2af247dcac111f637ac57a874b15a2366c2f99003157923ee6f588faa07740ec4f54deb80ce2b8442d8deb15b1409e06085b29feb1b3c84b4e058b0238127dec1e9043139861fa88969bd3039c2db4dbf851e1e726dec3e71f7a407a6c4cc7713ae36226dcc39f0be6039c74242c5887a110c16282f69b3f33547b34d899cc216721abc30906ad35be4d886129ab720346acc89d059e341a223c3df088d32b61ab8cad04b52b1600e80ea86a30d4442e8ac4935b1a042c0864313592b1657a8ac51a6a2ba235bc51b0a2a1ada6a5c6871a57106444f404991aa0122683c6cf0e29004e1c0801298731ebc3688d230dde0f3c0f78340958b21841a84a658f7623621a8cac906a22b041b98d97105b20b456449b390f616ba416c06715c2339c6e843519592028c050809d010220b457889b30fea36e457a876f109e22943d28af906a22b141d08275159a21641274351882a0d445324acd8142027413b81e704e929e633f8ce4895f114c25749b399d62b221a8c951128a0d44050809d06d60c2432089b314f2087c56a8ad904e230e470e4a79814202741b583090c8230bc10f8abd074a09d24d9c951128a028404e836b0612190410f827104ea07bc1d28d75157920b6564841500ce2b844168d0715ea216c56c8681114520b63fd8ae910b2271457a434d882a26cc67188d1139a20b2049c24f04d9019e1a68af901262b540338ad1159a2bd44558de715e22b941508d4a80cf027c03380a301262b545668af50bda1b3433d8a79113534261f38cc786120cc253cca7915da2b3457a88ab1a112b360498ad5159a421c56c8d8910d92b3604990b094f3024c56a8a7911562bd4566838f2126356a566c7f514f222ac57a886b01460284391873f198d2a962c4868919f929e6578834d0ff6352c4574a3588ee) (q (ReplayFast.packedGroup 6 0x27165a58b35169227145a1510987f201c2883c525090144164428827115d440e0aa818d079530166028352a20310bc1e34a5394a627da87fc52d0f3543f603884f91d4543ee3ce87cd1cee379e7d08de683630b8c21740bd836202f408c50f997ae18e45d850f78ec6330a402c8050e292be636b8af898fb317479b85a518fa167287ad0091c3218aa6c6c2051b1943ce1c1886aa1e31d947e150e78bd6439a877c319127d43b62ee9084a1d7177487480e70b6614a4717800f041e0d22874c0e7137d439e3a88e6e9f2f372c3d38f96a1cb0f7463490e39dae0ed2870c3dd141103ae2da8aa901d5437e11c8366a1bb1aec35c85aea1b714043cd50d987ce10f286bc39900a604ea86ac4e30c25434e3d38f970ddd434648d88dca19f14047694d919b220f12866c18903a1432e00c8015002e2872864c74716553c7649583b50c5e3c72181c27504e60acc18150c780e211fc2d750c5991a394a1c8c39110e5430e2f78f030b651b26029813f02721b242ff4def8d3237ba860c815217f0bf442750bd8b023592825c809209526b640086d7135942ee0718342a0c70fd4730834301c632ba7bac6431eea222c436843319693dd63218681145627444368cb5086e1ac230bc6390c2d245e047808d00e2058427f8711060a1fa415f47119092210415f429f8c4e188c0aa84f900e1094e1f3853308760cbc14f82530462245c10042a3882a1c4444e417587ce25a45139053087a302467c82a320c605d47ba4e7587ee39d21f0c38f06ee2bfa1efc3bb076e0c5c18c83e107be305285cc2070e0542d67bc83b2a16308141a050af8516005a121c243046a1df2853cc93112d42761e581b302c1425e44b909587f2424e1fb80709d53324c754508f882a2d52844c4570b71361e1a08d87068d31363688d230f5e3132843cb4517262cac5878db9170108861b98220a103058403881b307ee0a0c1e2507d9026205400a50778f361e8417088131cf1307e60f8b290e6a2f1a60fc7270e822caa018c031183d41ae018906aa0db00c48365071806241c283ac03120ed41ce0189072801f00c40074c938062324a794c0311e51326e0188c9a9d5700c47554ea580623a92758c0311d613a8e0188ea2802f00c400b40158062005200cc031003138be0188e2e8fd700c43f5466d806219b2664c031199139de0188e76995f00c465748d38062234a624c0311891315e0188c56809f00c4027405180620142038c03100e130860188c20981f00c46074bf987960f140d98bf8a07f16142c38c04a03b1f2c3cf501b8062197c32d8070a02306247fe50038da2429a790c3811e413fde15d83469eaf00c400c8f569feb22f446d830d0bc93f0e01882131f8a1c0c29590709f772d641148bbc9f530ddc4354fa1806241d279dc19108093b363578ecd1e753d6e0188c0f0f3939e601880191eb524b60c28ce0886b06ec73c425986da08a439586cf03f61bc44ea89df182224b44a5835304b210d41974f258b6616dc2f584829e0700c4332866900e13bfe32d862a9dc31054451475d8062005400c875c9da71e843cd82e105213a861798fa89d27063c1a14e6f806211f47a186ff0e062aa429682bb00e1383e3408d809c0308a439b87169be712541a68df30b9537c600f84fd052537be01884f900e219646f6c14f0c4d33860d88ce09087210c36642a5837637aa0bdc6d11a461ebc6fd88090dde34bc0bd82a5118e236c4e08c010d0e1a343274deb8366189a6f3c1550795377e3938b449bbb20045a34add8ee22b726ecc38f15f90df61be8b349ba317ac2bc86cc9b8f2d2c1bb8b34923f0f5c51d4917923e245a6e2ca271342354a6dbc1b7017d15ee2a1857a9b6b106c188835a9b3f040c0424d9b85422d226cbc2ab0601364e1508b449b2309e43c84d8d846e09ca693c4651a4d35e60f1827c9aeb1a4444f81a30b9935ae4008e169ac300c428084f902aa05740388c1f010d27fe4b7889f1136184c169853b13fd354674b8b369a7f119469bc4951a4f1ca470b4d1f966e0c4459a4d118a421412686c67d0d5d34161b58d269a03402c4434cff80d619e2670c0bd02bd33161ba840b1ed532ce39d84651bb131f62c281f5182d14762a1851d0af930be201862d0c460614294867895f33cd46c84af5839240446804af1831a101a4abc5811aca215c24c849712ae37122b0c5810e4a125423285611e0633f2576d03f185d2ba601880170032005450b4ae589ba137c292848695c3115c26e4add809a09d256cc2e500cd1c3e3878b0680cf00c40334aa18e522a820f8c25103e12b563948ff495a31e9c7d0405d863a0172564c3752169240e184890295831e047494abd86de37b23d8c7b11b8d2086018818100e1207e40f808f10412a8636790948d5700a435548cd86e6233251bc03b1fed0f6618e83d8945f1f2473749ad8e6637da277c4ef210125261b58dee92070dbc6a848fd94c63b8247dc6d120f91c3e1c088fc8bcb0dfc51b45a98fba2a822a2c73d1f8512be2aa8ea088271b5c69f43518e5628ba1a6c72f203507963688cfe8227175c7e54111853a0792051c2dd1e4902862a584ae813f07a469b409d817a0442041c4dd0a8a1382040c031002e005400c89fc80ff02f40894069806232ca033c0171dfd00c604f80a115a20d4457280310ece1dac3b1875115ea) (ReplayFast.packedGroup 6 0x1ea452e483b86c645948b3883b1afd2c065b68b4f163a2cdc5b38b7116d62c0411486811acd20ee00f883b095e06ec00c508d98461d8c84691d2a3af186c3cd85551045475669d8b6aa3a7308c3b188b4a3672ddc6d68b4a90770074280883aa2cb0d8c8d9916510b61ae40dd86a710ba10c28b2d16510c210a28e8c65900e146ce1b191b31afd380e2c08e02a39f2d246dd8b46a39b0d1c1a0839501d9472e5cc8b7717b62ea45ea8b4b0b02354c36b830b1fb547260c78191068d35fe1b191c90ca619746bf88b2886302342184d7f86c647246bf8761236d45668ac8b48a39335fc37d83630a52308c7d58763115e471e32b88b4a38b07b404351c3872a0d128e0c555003146f60db91bca37f0f746d68ed7076522de32988b6a37b06cc8ddc0bf010946e64958b6e9aff35fc42e84289aff0d8c6bf91b78cba194c4584431811e10c28dac5d519c218b28d9c01d08a220ea546d16d151946c604681b31c3218b28cdcbcd17c627645ef515193ba233c4348b991aa62ea26bfc409229e35fa88dcb2b22362f1a6bfc36313da100c00e883b907618b2631c86917c52a364eb8c8d110e2a3241dc1850366057a1b1c72306c645448d88c630df6459c6bf8477054a20ec8d5808910ea46a241dd16718660a7c3138089050e0efc3ce82bf10761c744114deb8a3e1e826bfd15118c6459c8d883630e4637ac0dd91ab1afe1d9c23891ac9aff37ac0dd915118c6459c1b1872323421e6c2aa80191afe46a26f5d15118c6459c37d91b106c61c8c8598c330c4637ac04484f91f56466a8cccfa1068d318e8d88c6323660a948d891b5233246ac8a883630e4646dc23789f70112285c8dc876d0eb600841508080a37302248cd51b79f0a18ac1e187a0a36b0a948d8915106c642cc619829f0c460a1c7c2879d010e022439191b5233546ce8d8915106c6100c8b1909b0c4646cc3cd855500321c8c2428089235a46d63b6875b104546ce1738bfd010d46c6152915122ce10b28d4c015235935fe3b08d7ea33721a47ab515b8c46189c7c2896122b546668b39150a2fb3a5c5bb5175979a2f8c8be8bd498c7225c1df83f707f2318c038515186c6454437d9199233645d425491a8a35f284401189fca3530d8c8a886fb2332466c8d451ad90d2284a8d4d175235210ba8cdc08f05be0b6470c909b0c56021c1df815508ea466a8d4c409235146ae00a854d213546a63919196a34f11d41ae9074935b286c50e8a11141e26b44fe51a59866465431142538d4a094a870cb7717b62f8c5ef90e11695319e5ed8b8717aa2cc45d48b150dae200424a804518cd468e18590e4935b16044d6507b96e241ec58e51a18a3e1144240519f90d246765bb83d91695466e15f8070a33310a4204872310ba465e4309140a2eb023470c91629ad30c2c6b45151a2a20d8c87a815d22ea465670c8451011146468c886249bbb37745a2519192c216ca8b0c4951c2d45468a882a5085a4644214808f22c21aec8c9d0f512c23f5a8c8c08f1c32188a256c44f0959463e5ee918d90022f5a8c5c87f116146261cf8342a30f2ea440090a0a30b28446a78020a3070e0c1b58b629a2f25444358d1716c52a6600c80151532121a8c0cfaf112d458643186a692c302ec8b0485792c2215a852cb9917c62ea42c090a4951b2f3c5ee8a8d17c145fe5568888a2fb0a845ef517b89a21494244517780da01bc20244cb8996113c242436386c60a9400b916722ed45e61f38b42a2ef0d8c70c9175a296188a6f9cb8917ba2f5c5d58be1162e2d9407c8df28b9f173c2565173945240ba8b6caad22da2f3a8b8c2e322df0a240f651518812100c8a8516d97ba1e9c5f051658812459288dd11b17a545ae44f889d224e1fec894516996ee3354580516785ce0b7c3ce51658e4645028b1c1bb036618928b0c18102bd457e3b087691f5a2dac5b88b6d1c1e2dd28aecb45167a2d047078b48a2b7134c2d94cd1861633428accb45167a2d1c1a68b3886c70d8c8abc08f011a10b28aac13f0282061c0775153972e16045d34fbb9f762c9a887cb6b0b022da248bc86917b518a68878b9086c7023c31490090786245c37d87650e9a0d8a48bc629003e102448b876d0906147c8a8c623229f19ec44f514d9bfe27948a78e1b2299453e5e48ba1178e2dfc24a8412a29b1bc45608b4703f62cb248bc917229719ec8a4c409113d451e75b886a922f18a480483bf112e05541e1801f00361024391862309e213fc24180710eae1dc448b8209228b44f48a1cbdb00462f5289fd13f1139450644e88691e9f3d3c5ed513f979220045e3513d9d7221ca89dce61116144e65ed8e4b17a944de378913590d22f32899c86917a944c61d090b0a247448c5f0512187420d026b5caad17a62f645e58ba7224235aa314c8750c5144be5e78bd716662d945a6825986120962895d127225644b65d58681178944ae89482a12227444c5d05129977a1a045d15127974e1a045e05125977a2e8c69e8bd0a2472eac5e28e0f17ad44865e984951709447e42e911d849a07b288dcad117a1386e70d8bc90dae2f1a88cc2a116850d8e0f68363049942965ef8bdb173242945e1511797521a045e151158e3e07b2314d1110c5222ba889c6811775444634b88b4a21f190c5dd46298c5213c484b46298c520efc44b510d968a2d2c885ce391671))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc45ea8b9916c62ea41888df90dae160479a429189a222bc3a68291249b1c8c8ff524b870e21aa924c5ef21094916899886917b62e1c5cc8ba910021b5c850522d913e47b440091f4a42b1ea441851a796ea0f645a44e79a45a226a148c4d1248a22bc3b287630df61c8c92488b114da39e43ce92170522189c35d85b3242a46a2148c2911d560a048d34edb82a6189a73cc81520fa005c73c8f571db6283a924c4d1248a11fc4579247116147566e691d516d9491e34c86271072387a922c4d1115e1d8c8d08ab8a48703942d9524181ca430a536c4ff14d9067627f819ca47f0e4c1a0523da1860eaa91dc4ff0d2e188a8e2c79d15b2471441152398766067c0a4523380a20ea4136523187720ed4165827ca417053c03851b196a238e45ae4ff59fea3002148c06b02a6021c14851698d6a2b7a8adcb9f0c862e2a7f0d169166d3bfe4a8895c9d3f43440ff4de188162d8253ec31116c5135618889b489a348c48d88de109aa3e247c284d309a222d434c8fe10c4d135691891b11bc21c8c53e92392416225c8ad86bb0cf61a5c7eb9211031a13e47c2807109aa0ad415c82af1d3e1ddc7ad8ad904da0da4435917c9d3f48c48d8920b112e29f491c915b0d763f5c90884f9001e1a5c77f9233002a005c74f520b94fa48c48d88487080601b4037862b2416057a8fcc58122e70c446e440b9817200fa54cc85f0d4d29f691891b11bc20d8c8b992390d2e1a5470c862b242247e42438a9914fa01b4037877719c2225c43283ff0726437a8fcc6bb23f129f6243848500da01bc26984d50ebe057c670801b112e218436083ff02760eac53e52399bc222d291bc903162948d63218bbca42b0b8427c92170f3a0a0490a42e18f360b843d05233903a485c3ce8281242a16ca918cde1115d48be1b8838915fd48b691687fb16c235745ba522d96e235745ae4a53802a2ba4040801714a548ae11981eca4532eac5cd8b4d19322c5a913c20303d948960458822a4470a043ce522182b2021277fc75f1d1248847c2848323e61e6c77f806d103a06d48d352219d1227b4243840300de1e847c490af1da5487e1078340a43b2d6c1508b60a40f460c4e250a590d2429275bc54f1c31378675b8de12362481c8ee877100da147c8f9862b1f123a5483e879aa40f3adc90784d31bc246c444b8839240e11e4473800f031a0ffc1578f5aa43710545a7521987ba0ee290bd0af0f3937866f091971161462e14287a09bc337848ee87710a3e12148f992110b661aec8c5520d9f1213e470f920d0c4d387e0a781591c3e01c2909c5d510c9483634c88b0a40f100c3cd4de19d6e483c269920d08f216cc6f088390e46481c34c921324133eb489e8b769bc33adc90784d3241a16cc90884ff08f21c8c904881520fa39e46f08f56a4131e7490990af242a0a04904521580e20a4406f8086a42703a407080711e12274c6f08a12a423188c8c9862aa41f3e143bd88110f354836243840300da01bc311862b1d2a482e00d8ed2a413005474fce791eae3d9c74f89f6a40f189c8ad88210176387e78480849a3f387c68f52059f0a2ae2900cba5177e47b465a4eb79d6e46c48b987230cf621a48be51f9a1ea239c8c9c1b512c13ade39191f911623adc26987570ee219ec89c91970d32464c8cb86990d2e3864243862b00de01b474a8961003608648bb91b990d60da41a48eb89d6f47e445891970e4612149008eb70eb246e275bc67b0e463abe901886b1d6e17bc757520396ee35745b14eb790d63abc8428eb6a4031c8c43091ff90d247ba8dcc86923713c1e1bb918316692a060a18a811e0e04fa8fecb7917ae2f745b28801181947ee5ad8b5f1d5a39628fcc8b1232e45ce31191730805464631286cd035246428fbc40f16dd47d62078b70a3e73e1424185290c4547c62078b78a3df2ddc2079142a3db103c5b951b996ee2d8c20d9142a36319744f651a7802a057a8cbc65313d945ce311915b011a38628a5cc3122e621a45bb508da372222c6fd8e2a907720ec3fd87f917a120ee5e9880117b10efe34b855686c721d41b183bf0cae22d4846883b238246c48a586fb06c60efc46983f723e6102439187650e9a10bc8d39144877f42348a584770df620ec8e091b108a20d8c294862f08ae1c8c8f691ef0cb201c48cb83bf1c06219432c80710e461d4c8f8842f23e70b7c16c82bea3e33e848a34e0397322f6c5ef8ba91c062f8a1dfc6950c5a0f0c1df82bf05b210ba8cbc409232d47be204867902aa453c31651eda2961bec41d908d08a20d8c29488b10cb201c435c862d07860efc3885047884a411a8cdc8692335470622887a122ce2ff41e1862d037647028a5c3632296471c8f64ecfa2a244d44348bdb1d9e2f7a8f6d14b115d466e5e68bdb0da2466a8f5c6ed1862275c5148a0510622f846fd8bd8a3d32d6c1b88b42a2970d8c8db914aa3cf0a1c3d051e590d2478e5ed8bd523c3344c5b1514b86c614a424487571076423422884090e46452c31683c3183245028efc557003147763b287710905476e5d28681177d476621791b1837646c28e9c0232251027604e85d4a11b0d8c8db908ca39f2f6c5c38bd517be2ea45f18dbb1b4a0d32846c363211a27b28b2d167050e1e743d084ff104535fe1e1862c9acf2d7c3d48b6096cf33e48e74a5d97b62cc45ea8bdf1696) (ReplayFast.packedGroup 6 0x28443ce851f0806188414380710b6606341e343a7986646b2133c21d05220d8c133871d1d61099e10e82911c8221843a8875300a61d34744839104ce3ddc45a83cf07ee0fe41d3829f00e219ec35d86c10d2a1a6423f91ab1ece4194865908b1436240c5054267843a0a4472088610ea63a241c883630e46099c508851f0c420f1c1e682af00e2063450b81b92375285e33d8ce520c9284684d913e84cf0a443a68c33142d087614883910e46429413387570eb23e1424190f5213601bc10e91ad1422225c1e091149423429414882670eae47cc7c28f890e460e443ac909b235a120c037821d0482121634b88b084cf42941488363090a43d40ad815d142245fc3af91f3116a08dc34b801704820a24133928ea2ff43d40aa877f08f201c4888c283078a0fdc4574485a14a0a441c88487090a100c037875f21363e24311821d0cf646148888241a2de090400b50a585220e4437d8753214a43d423f815b02ba0554038871f22fe467e14181eca2ff02248bf50a58ea21d4c029829110c21d3437d839108ae12048d0806d213618ac7c4862301de19ec42f871f214a225c45a86bb0d820f3c1e083a7028607b45058a1b141a28744818a18a14b217c391917f0d2e42928bfc8610e461c7c8b7913fa28e284a892d12517a5098e13182e8a20b2f8c5e68b4b17b60f9c8f24e4f882a2d826d2c41516b92cce1f38a0889970a3c1e6439185220d8c26583910a5216b480d8a0f9f42393c8cc49ad96b6105489f439190ea0a4473088b109960e4426982910b5626b435d91f2935b1bec23f919887230a4473088b1099616cc0709085052239841b18723135a283c59987570eb23e148f98f8907221a5c424929696670d8c14884cb1cc2283c2d989ad01c22ccc7c2877f23e63e2434b8da5142f285c88280209b4b081411b916e966716cc07080e908f23e8403883c5050e0a0c508ca11234a467c0104a0f8b6626b40709085166636947c2877b00a247cc7c486970676284c5078e3913f90cee1028017051208cc17e83c5067609b26d2c5b31666038407490850e4611e43b88fa100e20f1414183919426282c1c889d2966726b407080e90eea11e47d08071078a0a0c93c49ad81c203a439186fb08fe41d47d0807106d20f14141886b1425132e14883630e46132c29489ed18463e8437d8767078a0f1c1a3815d10420a0c8d6475b868e04dc1a044cb85220d8c93f909b1cc2115c39189ad090e12148bd84cb00da01bc6d2876d0ee61d6c94c927920f24a6c1e78e1b22da48d43768c3113ae28a4502917f16662f5c5f08bdd0fee38f294dc3c503d2134291ace1b22da2f1c5e78bcb16522f2431487f705ea2a3491a5299a1363984942927920f2386c40f83bf14a60a241e283cf060e20ec88d82e9043e08fc38a927713c632348bf4da5935a12146d282911cc21d5c4575297802e0904144928f8e3a0ba289dc71d0f3536961488da52275479656088cb1a4544d600b823f22dd36964d6848700de0a44730848506c649fc84d84570e4636943b8928f23ca386c0f7821903d20f141e791350de230c451486230cf6226c94b88011a462f5a94bcbdb1a622cb28f2c72305220d8c93f909b251e4a1484d87230c461a5c8d6801722de08fc8f2529597462e94949cd1316a94a4620a8b62a51f41e48d64da585220d8c93f9285135a3984265917b21361ddc93c9079040a207c1df8da4a50b056c34c86249b4b45bc1198a52935b0a441b1927f21361bec4d687610e9e3eac03684d1079e426c730928310ba18ac1e08da5043e07b48d7d285235d3696391883b251233ac6d2528d93ca306a6d2cb5d16c22d9460d8da514114a266758b5e935b0a44730928913594a2e3fc8b60a5131bec77988aea50b105450c516fa2de005a4d6c2911cc222c4148836324fe4a1484d86fb0ec6494455c86230cf61a5c34c89ad250f005c14481ed047e21924d6c9ad14254a161488e61115d4a0e83c808925031e6c17088229f53282451389e518363ea45ea527f8a3e100c7d086fb078a0f1c8cc815d10420a1c1419194997b023c65e527da42216ca93dd1d524023a3c4009128a4f3021c044808514a549de5eb8be116ca47ee3fd8cea96df0a845b7507b944e37fc4f291fb181a41ea93ac83b1b9949ce90890f51c3249c604689609b430b845368da0852321d4148526f91961bb2934c5811c2148d65028830916f22dc5c9515ba2b62eaa45bd23517ad13461a38341074603b2148c4d1052222dc32e8c230ec6471a45bc4d124d21d341488751116e308a936ca0f1af60082934c2910c5e134439188af0ec61d94611865310d22ddc9348bd4a4d734cc5ed526997862cc45f1892b1d2e289c4a88e291e99499e6e68b769c5308a4714526591160f5c67c8b36a4c718bc6e2cdc5125538ae44588871c561ea44958b748523134493182910e9a1c8c4348b7717b6290c5ef526385224932930c86316c5467e33d8d4e85231344148919f0e9a1d4c6d48b3117be2ddc44b83cf05ea21845b18a7504f2497e92c879ca33f13441488723233e1d94434925d96ee2f545ef925b8ff6373292cc7f51b99467e44b919f0df61c8c3be883915721e7428f91a1055e003c75581830c4e19ec89e917ca33f1c8c3b5847b0ec6003c8cf52579b9a41ea92ac0f91edd494e45892518d2a188a927cb7717b6)) (q (ReplayFast.packedGroup 6 0x56c42d84b1224644bc2ab808704fe45bc1e2821f079e449489a888b1076449c513928d251144be40f84b10aae005c0408c132196383c01040419f5e00bc294876110b61db43b786530cba406c2d6862f06c6115c39191810082217493d404190ba283c4d69295225e45340208a270d0237ec5df51819f5e1d843b69204a2971b3c66b5147a03644fe74a91e6a22b2f5c5ee8d1316c942f613f91de9f5f46dc0174eaf808600fc2ea4e958c3e3f8a633c7610eda122230ec8750c39087610e8bc68e3b3a5c5b646b985ba319a30ec02f0d72195c45a8e95005e42f438e85290e461874244875710d22f6c5ea8c45900233ac930461d9d2a0d8c017861d0d72234c7d790bd1d5e311433d874d04d531161fb8c44a17b00bc35c866311a61c7474a8faf0c3a14a43178363003a115c39190bd09121d5c3b88e1b1fc621a45cc8ba923962f34934924f001e07bc8e6425984b22d8a85ec7230e9a3f8c8ff46b98d7222c2803c86923951ae635c802e8e3b3a54017865d200e1c747d7507796962f8c5bb83dd21491c7623b87230e39401e017861d0a520d8c8364e959f5e00bc30d82e11d2a2ae445a4faf805e1874294836320da0a425c4cb7917122f5c5d58bc516ca2e6c24a8681062242f2757c69f0d42006274ac6970d32006254ccb590c862d4a50bc2b5078900be43a802e808326b444d8a0d228e44fa017c04108a200bc31149c590d21dfe5bb91171d2d0d7e42386cc805f0104228801d005e0d7c3158f8923011c7622b914f23ee47c48f686d10f5e452c37645ff871a21b21afc8af008200bc22883a706be18ac00e8e9500d63e247d79211003e1c8c2ff87570ee208648dc91ee8bff01040178451074e18ac00e8e9506be01b43918489249a1d64458867b10c23aba1afc8af0e461d348ff426ba45a226a133cb9921422ea2017c02f116a0d7c1b1804108a2099c315815520ee11b4017889707820f3c8498e61003a03bc7c486970d2a0064391867b0eea1dfc11d8e6110c21aec360871d05d209ac4e2402f8082099c23684510c5605541af9077212639847c48723142e1d64454802f011e2a62017c155200e014c00e80ef00321a7c2ff8861017a04ec5588869179a2e1c5cc8b3117522d2c0178b14a127225c2399092942f0104228862b02aa0d7c83b8e61074e3e2433d872304ce11b4239911511521a9c89c8863142d445670d867b0d3e21a45ed8bd5170e461c5cc426780821144315815504ce0d7a83bc47504cd319e16b82be86bf010422883a70cf61c8c1af886917b6353c5ef4c4b913e28346a78e4e942321a48ba46c9942e28421afc04108a20e9c7c4862b06be1d643918861229e3ea4948435f82aa0d8c22b872318960f3c1e0835f10d242921b2c23905d10d7e4248839003e007422b872308e211dc3b28475222a3e8400c80ef11620ba434a824b06be0d943648c6698970d8c1e2827920ee386c22b87231b522f8c5ed8bd5179a2b043d7880113aa312c3c851479bba20041f38bd6a27f47948c651118b0233f2131c27f04c60afa83bc7230df611c423b8475222a01c400c827f0e213ea64358beb86ee2faa506cce516bd0e9e7c48a6d05c2006210ecba11796383c5dd404190ea0e9c148839106c61c8c89f8041043a28341d38a6d25020d8c14891bb227d283614883a7141a3ea48ee851f0c560f0441c879e9f5328341b18291074e44fc83b83910e463ea283bd0790c42132a7d4d17f0a3e42548bf8621079a0a343cc9111241a46aa506c3a705220e441b187231c9228348ee851f1f51283689f83a705220e441b18723141901068bf851f22fe188426583cd050e0a34038818d0082451c8d54a0da376426c7c490771426492c50651bb8c420f1a8c2c18d017d45fe31583c10f41451e0dc80bea27f0e9c10e829106c6188c313829f0a3e13fc143913f23ba0f14143815b18660ae48e2513f87220e9c148829f050e189c0ad862309fe0d8c39183c518660ae48888eb11d4e005a7b1c9d71ec5444689e8a12874f087439183a70cf621a489c448584660ba21d3d111043a0a441d3848507220d8c39191f30c463a243b884e305060f141fb913d16962f6c5f18bcd17aa20046275111843a0a441d38363222244ee33d91359076226a888d1111d11271605e89c5240e04ec4358b9916c648dc5d450a597b62f8c8f28bcc9f53426c020ca13141a01044354485843a0a441c884570e461bec1d3801b1f521d943b18053090a22a444b83f707f23aac74491a10c563e241e081ed214a023c34f824d0bfe0d7c1b2915518cf21a463350a58cf644d48a39138890b087437d83a71f521d9414883910e4642947768f8924a621942429134a22b19ec34f9244a14b075c1d686231d12138c70c8297233e14c410f913d15662bcc5ed8bd522861b5c20c84171a66200403e89e3126e27bc13d87929f530a441d386fb043a22bc45a889707ee3a2434b86950d324a1a744c6230c4e147c0aa8070942328445b14e41882a2d7a50bcf0710d528465ed8bdf1f522f8a1d3c291234a3bb484d8a1306c60e445068871008300fc020836906e20d9c50c4267920601c210ec29106c608747448e4104ce282c1d3828f002e056c1e64a0b8eae1d64907490387ee225a1d3c21d04ce0e9c3af8f8522750e9e10e826705220e441b187230efe134c1d388610e3a) (q (ReplayFast.packedGroup 6 0x42b214ac15d18663f8c1e3862d20361c7c0c885210cf1098e6038088849322bc13188330e2a1d94017884b122e21ec0ad81bb03721a842658249052a0f1c19c8704852b06ec3828a4b052a085a48bc84b04c620cc3b2802f0e46245c382820d049227140dd81b90d4210d419cc33906ce21924e2c8330e2a00648d4491790661c545488c190f42188448b81bb0799245e00b80151ece492c4e9484b84c620cc38a8765005e36a443d815b122e1c1410a820d0c4e18b46f7901b09f214048368679142606dc42549178e2a20cc43d870502b6292c3d0891709f20a7c525891700e206441e5491785720f2a43dc0151ead212e0c780be90672054816471f8caa474238ac4ff10261e6a131c2630cf61b266d491388d73194c2d7461d8b5e16dc07386028aff20344724557842a4662269c2b9203512c64008df4877f01bc67f43638d022852131c26311610a461e383cb05be0a4a131c2910eca00bc3918c330e0a188c313815504c60854106807109ea46b2131ca4b04c60c1615c840685231c8c01787650caa19641488070852b0ae41e442918e0a085452582b904c70f14204914482bf2f542098bda805f010442c802e81df00640ad862c805f010401780ef0cba14a40af84890eae471a0afc02f01de195c020874d116904de8f8889c81df010401780ef026e057c50588ae82bf14a442f862f0e46057c32989c482bf115c39184890eae3b3a09bcfaf01de00bc29480410c3a18bc22b8723080612243ab8c2f0cb201c48f3919a81df00bc1b180ef203611dc1488e95005e03bc020875108ee0a4480d874d0df61874316815d0e3e467c9368a1281df01043a687510c3a00bc294862f08ae1c8c8d0862d030a03bc42f86c881df01c48f3885f10d2380a020c875008203bc201802f0a52121c30e81370c5a198c00e848909a63f6431784570e46098c8da815f011a0a549408ece852b01040778403005e14a4243861d026e18b400e866304c6057c0458fd90912134c8da88d30c5e2ae4243801f08ae1c8c70d829522a2401c007871103de44da131c04101de100c0178529090e187409b862d11a645ec7ec836307ee479c0ad83050eee207c2ab801905f2098a182c04101de100c0178529090e187409b862d02b6234c1fb917b1fb20d8c182425997aa2cc412c8bcc860b20e41df4137860a0104017852901de122409b877318ce121c00f801d08061874317836308ae1c8c617862d0cb233840af808d01164a04124888106ce47f441d907b21190c16020802f0a5203bc24481370ee6319c243917b08063f6430e862f06c6115c3918c2f0c5a19640ad807123ce207c2ab801904fe207c8b68e1b151a20ec88d89e3140a1c5410f82e905d647ac4188bca826f00bc294804101de121c30e8c2f0cb2100c316801d026e057c046924d15724a0209bc0ef0e462844020802f0a5203bc24487710806121c30e8c2f0cb201c48f3801f1fb20d8c22b8723060a3e841e282ad0d7204da182cc63227a429410ec3e7169504de41c821c81df00bc2bf8657008204dc14884710c3a12c433184510c5a338442d852918ce1da400e815f01160c1400f81a9011a234c37d9281052a0afc00780ef00a621ec42e813b24ea2c0235cc6b9049115fe01785290c3a010409b829108a212c46338769003a18bc391862d030a057c046928110ba47f4715883b144e279492b44b1805e12c432b857f11691b26631886917322ddc6e28ba88d27222c63144b1826e0a44228861d0c5a0074017818502be02340208471089e18bc391857f250212c443491ce8aff04dc01780410df61c8c51791fe896314a40c2867919c21b0c2ea43bfa17a0f1209bc875026d0e467d084d0826f0efc01791c7005e14a41b1813700e20554836413786c600bc1df813708e244fc1c8876b0e46318c89e8a5c826f0104017852900d60efc30e862f08ae1c8c8d0848123ce007422781370962380c879910c89630d8c017861d008214a40358679234212041df91e71fc6056c00e844f026e1aa431786070b76218c3be857f107612c22bfcbe317c22f5c7838bfa8963207c3918b671452376c625889d1c9e12c400c827f05f20ba4131821f079e1b22258cfd1113a069c29885570ab220cc41786931f9a1ea44e38aab11910efe3b086fb0082187401785290ec64684240801d089e18b40c2815b00e204dc1df83f7108e20e485e8710826f1bec7d09199239a41d407681370262484a1dfc041005e14a43b191a10c3a120431681850cf201c4227801f0eca0d8c39184b110c6092c10e87f5227a4a4444e421d8c5a056c10e83bf1cfe0062258c0410ec6468401785290c3a1204316818500e2479c3b286fb0c5e115c3918c6309621fd4425857f2265212e5d48eb9109515fe2bf89e318ee44f46a98b98909721ac5d4457f922e363c4348b868963010401785290c3a18b40c2867900e2056c227862f06c61c8c10e83bf003209fc17482bf043e0f3c4458a2713ca44f49358bd4877f15c41df421d90960bec8ef40419f5e187401784b110b6194c020865d0cbe18bc22b87230afe0a4400e845108de18b40af808d2502386c8918d6b13b208722bfcfaf005e12c442d8653008219741b19147225644d2258cfaf005e194c020865d20361874294862f06c61c8c37d876708ee15fc148913f10ba207c7f1815d0c3e) (ReplayFast.packedGroup 6 0xd443678af3156629bc34786910b02450c20b8c011262436c13d8fa503c63f1c4f150db8f5e1e4462689f107d637fc8a346938916057a1b1c2490ef60d8c34988b09feb305c14a8d7f1026205443d815b1fc62c026bfceb121b6284a60bc427084a21ec27f88131afe1e7a349c02f0d710d8e6d4836304922f547fa869291d7057414a8c97079a1a8414680148d2709246d48b31179a2d2c0fd8be317aa1c8c10e837f06a223ac4318b9917c61b3c5798ab314de2ea42c086930d9e305c6668f56982f2514833897d12e20cdc22f830f182d3fd65988bcd17322d2c0fd8be30d9e2bcc5598a6f0e4608741bf88eb10c62ea434786910b023fd4349c64b2256232c3494ff586a207ec3678f57128a27948338971066e089c22f830f019e3fd27abca2702ea284620b801091d72bcc5598a6f16c64a441bd894502e90d8e6d48249005e1dec475836316ee284474b4eaf901612643894a118d7219ec88b85d9122e3a342da901b01c23abc14282091e1207b440a886304990d8e89e919b0812227c89e919b0d720d8c3fa8813102a33ac43d842716c523ae6d48249179a2f543bd8b3111d645f450888b08d67109c212887a8acb30042b281c30d6528462bc914d23363d5c34b8a10a36b42a450948eb97c600bc33d88eb09f215d4297914d0c5e445c48b862d028a42945bb840f07ae24ac6e68a210fea25643cf8279076d429683c815d142523ae33d8be306a22e6401786cf0e4623ac5e191170c861a1434389171af246b45bb892b214a289a8d6d19b1a322bcc5598a6f0fea203460088db02ce01c433c8f091866284a6bcc7c12256232c69248eb8cf60d445798a6f1eae2ddc475864d0c96236c1eb840f0f022bcc5598a6f194e22744068d791802253c3488e2924c22ea21a8c351119638da6bcc9d712b60d4447088db126e30040d083b71af20ed2475cb7707ae1e043678af3156629bc3918607111637345138a210a8220346ff8951225638a45b1886317521a442c08c01127e264418c831709da22f451b845f11d53d5e7d091ad186642cc3118a1309fe0a3c41983cb02b63d5a8d6c71f050e306485483cb1426187c83c51aba0360a7a48bc501122d46a64e28070a3373e848a8513d8f9a13e42ba84790cb614ba546c097013211021b1c67b1f422a348598c33053e3a34784836322792a3680d8287151a1e7a8c6d0950f96225a8c3c7cb09f215d4330852ea30315d42975109a2a239d4884517b801e225a8acc9970ac93ede3268fb6a2a30f1c1e28155227d45363e6802f226d451e89588daa28b1a143438c0111b619241f5888a844f089c4068d06a283146c376513f850e01c289ec2871e12306450e51378f9a13e432a852ea267234c14f512f882e227285bc4f90a5d0bc617890b6821b0fbc08646b98bd61ae26bec72308ae35f40204fbd855a3ef2008c39d002144ae23387c10dd9449e29c903c9873275c6468c3898a306a40bf81d0867327bc6468dfb06723142892cc830af217ac329835f108206a40bf802f03a2136409985b095f70e341c78afaa1e703842db50bda17a43ca846c2150e09092684682491b524972886c7fb24cd43ce10a88d31eed42f615c87d1041a003c27c8ed2a15b234c44b43618d32189a124c3610492324c1fc81550fa21c8c1e38409228142361b08e7f0fb6092484690ad0e0a085410688d31da63ddc27c800ea15b36a41b087db049247ba852c9511c524982846c36111521f6c12487650e46482283dc64d0c962362625c62d030a3ca21b0cda906c2312c92e4105820a00fa715cbd7026f2f843fd81368693038c1a44cad8ff62d7229ac6d90e25104e29a853d140e27942094c3b8f4a3f621b0ce2b0f921d8c3b28c4b1cfe1c8c61d870503de08541068ed309f214040388da916622e1c5bb8a1302a6037405f8cad06c20d0c0c88627205b19ec74b4cad81e62f545b18865062208a40838b15008a0de465649c581d2271261dcc4b1c561f243b28e7f1b5230ec5f150079192266c2884c3b96962ddc18583dd1662103c7ec837f128a30ec6304fd992ba36761d9889d04f236727d7c3dd06160eca288c4c3098a14442b34f078ca6492274ac9911ee139fe37b80409c571c8c62591fe9c073a0c1e54dc5913e226c72787fb1b4933fe41d889c98cf0ac41e24c6398124562625c8af10820922580d01b0c4d099e8d58c32849300bc12482670e0a2a445808a0b16ce234c7bb83f900e213e484d928296cf0ae48b2913f1eed2c063b2883914961e7237cc4e30f25099e580883b049200bc39187051b522f545ed86d716ce1dac1038211170e234c45a889707f201c437c8a131866437433d869504cd2d9e6d48bdb17aa092401787051602207c391877d116a2cc45488a4b1696195c44b83f907ee0c1c1bf8071042e30fc2b981e716c614bc2788b67084e109400b46f9909613d435f86f8960309240178705152222a43b2872316022f545ed8b31169620041bf8c3f16c6218c88b889a987f08a46fc8309187e40aa603c89f2252008c8ed4b67879a0ba40ad801696031d94124802f0e0a2a44391913c9523398410a88d2951b187c1e54a5d842e0ae4517ca4b078928468b381bb10f5282e28084550f36154c94049c7a0f20a3c0f684ff0f3a0b9441149c5a03616da48bc4a108a9212e313862302aa13d403843398c5e)))) (q (q (ReplayFast.packedGroup 6 0x1bb41538af3156629bc44d889f101a0042164cd2f10a21182145c3290b4107662238962834f15dc8a6417b8492078c3b887230c0e36a45598af317aa2f345c38be30d9e07645ed87af10020a2c5cc833b169605ec5bb907718d2118c22d8a27145227944f9815f0f1e227429e8e9509d105ee5ed83df17aa20043678b8715e62acc53783ad02f6278c0af8d33113a14f416781a700fa239449b82c887bf1ec4465846885931ebc1648c4d0f220fbc4f888d91bfe34ba19dcbd51002499c5ea880117c62e1c33d817b13c6363c44e8ba908120a541ef901b1602212c74486230b6e056c50990e910420144278833a87bf0fc4107923f25210a2e5ea8bdb10022f345f187af15e62acc2328ad51a4e450c56091610a7a069c4ea88ef18be0b3c69941d99b522f8c1248bcd17aa1b3c33d81e303b20f7c5a5860516ee0c2c2bf901b160242cc311814509f213fc038814f02a621ec509881505fa0a2c242913708121e94872457f96ee2d2c1248bcd17aa1b3c0f18771170e19ec39182970f9e436c5e18755144e37fc6978a2112b2289c4a28bc30d0e1a1414b878117aa2bcc5598a6f0afe3d3418583dd0836303471d8faf101a05ac03e8335126e31b23aacb7715e62acc53791b30c8e3b6a302cb4b17c62bcc5598a6f0cf61dc439191ab0f9e0bfc0178ff5133237b45b183cf05720c24948918302ea345c4a2895112e216fc19886411752030410f89bf24650f7e0ec867b03c61dc412483df203642cc31191f309f246a21efc1e30cf607641ef82490f9e44922bfc8d91d9215fa2f2c80d11390f7e1b191aa83b336a45f18249179a2f5436781e30ee22e1c3918b9908ca17940ec8b4b07be11a43e1926e87bf29bc5598af316ee0c2c36783df144e37fc4d089711a5e31742c3858503ea230446e864d019e360a1efcb7706160f7423286cf1116192c1ef86f113aa277c49f894b0b2e0cd21efcaf3021a29bc46c892f120e0c2c1ee84650f021b3c559860711c607d44ce8ee312e2257491881a11e2a05220ecc8411b52181c39181e304a209245378ab315e62f545e68771170e2f8c5cc85e516ee0c740ec8bc30cf60f7c867860483b311943678d790c862b543e18edb144e28846ff89a113ca256462e81d90b391816017871f0ef50f7e6d485e516ee2f8c33d81e30ee201ac10783df222e0efc313862319c202842ea860510c61d6c5b182af18421fd460643df852e0c745bb81e30ee22e1c1248bcd173211945ea86cf15e62acc537867b04a21c8c3038bff144e28846ff89a113ca25646978c5d03b216744b8864d062e3a7a0ecd0250b0a07640ed8d07113215041ef81a10ea92ffe5bb8bff21663c6c50992591e1117966d48b9917c6078c3b88b8704922f345ea8af3156629bc33d87230bca2d2c63e8bc310823ee42b24c7d88ca1b3c34286871af2190c56a8d590f86289c6ff89a118f935663678469021a2364472880d1f8e278c6ac4fc788ca275c63b8c7c9f732d2c0f18771170e09245e6846517aa1b3c5798ab314de1c8c14b8fb919f2289c6ff89a11a5e31f2690c5a50b3a033c6904fb9933218bc6198fc71425179642081e30ee236a45c38249179a2e645f18bd50d9e19ec39185e5178635e456a87c320c10d8e3e783629db71a143438fb912c623642bfc57f113937b614390a920fa284a3bdc77b00e237b476d8a1291c71194367810d03ea2364771898f127e0c3c45c848f11c614e427650618cf626642f28bc30d0a1a1c8d684f9214a18b2423c3f1243d0ce6423852e82f732344eb85930cf61ebc19c90611002201c5738aa702f62e023aac8550b0e40940ec81db1a0e226440683bb0766237c0b68754a27311a446c4ded9bda44de38a9137002d433e00f90cea26f205490b51259162436e0378653190642cc92389611e4941f61018285057d3f1e41c8f089e37189c91d8159002a41f49114047808e131a766c0d91bc5380e27c90789bcf063c03845e5805e1dec42485e49b6f0a546db8014982f245c27c87a09333140438a883301dd245e6f380708ef715dc89b436387e20bfc1b145e59f420d8c2b2c71f053d0d8e143820f057d078e42081e284b33e8470141e39b522f5412c8bdb03c6392a199c9990ac9078e6d48bd504b22f6c40081e319d62d8c4548863222d09660f1802f1b5209245ea877b230e0d8c12c865d112e16dc0c68e9700e20fdc5bb42599b5209243bd8bd503c60d8c8be82490ef636a45ea81e306c600bc8c384b7104e245c5a5833311522f0c12c91090376109438a887a866736a40f182490ef600bc8c3891716962f541b184b7104e22a45e18259182e442212ccb3106fe2f340fd8b9917aa2bcc5378b6325220964114830919d61904233880b129e25544a189d1066617942cd8ecc922f003c8bd88d310720a1c7848c1923690d8e01788a9222e0d8c32e8e8c86c72f345cc867b1152445c017891717861a1c342868116622bcc55984b70e460d8c5bb92610d9e08a47148ceb0622253c4a9880d136a279c4748585197225fc24d4363a2660fdc14390a9142639247848c170796056c41441e39b5209245e6877b17c60d8c89c81e30e4644e433d8bdb17aa20046758b630672278c431815f222e122c89241e397322cc45ed8bd5100237345bb8bd504922f6c4008ceb16c61c8c1d68f1b17aa2f345ed880117c6) (q (ReplayFast.packedGroup 6 0xcee573833b159d144600b801913ed0e9e5bf8bc7172244445d042f38a020e9a161c3ab068509a6083803e849324ac5b64199818e1aaa0afc1990395032690885b6802300441248da91799004600888b505e621041348511049200443ba865717fe21046d48b1504d22d2c5cc85110cae1aa4008824905e603242158bdf17b61e9c5ea87fb15e62acc53788850eea1c8c303815f17520b0c3bd8e4a82bf166493340c99b521c8c12480110eea14444208bdf04d22d2c179802f116a2f543fd92670cae2f6c5ea87fb01921a542cc81550c4d032658a86b91732195c3548bdb0f4e2f543fd8af3156629bc442860717520b0c7258897212a15cc29784e311f627c448089e5019217040af477b87ca16041c08bdb17aa1fec5798a6f0cf61a4431184e311f627c44fa89a1128a27944be88d1206a3c840af8b7b196d16663d392510d2a177c271862711f6056c4f781d1140a166436647558d9e316c35586ec85e71d546d48bd500222f7c3fd82691696210428882490eea1dec60787d918260bcc2f58fd70d723b1406f846f1906284c33d8dcd11462ddc20484ca85e72ea460781670f4a1aa458a8af3156629bc44287230c0e2e64161c0cd0d9e160445d84670ff631144d589e3140a03dc65b883105860bcc46c8eaf11c931161c080cd18ee250c6818a610afd304e34a913322191dee28886571b522f540088bdf04921dd4017877b112e42548864bff8bd63f5c35c8ec521e92df65a28cd5161d2dee1678a36938b14742be85490f3526fe14390a893330b740f5824e92bf09e462948418eaa00446d48bdf12be2f6c5ea883b04921dd43bb804d04d2144439186570bf237340118b7708124a44431839913320f1484a8573112600bc297884109b1266613c8091143e314c13689f1043e2794699498f8be616ba4b1c23504d9257e288824900221dd46d48bd517be257c45a88930cae1fec017877b212a499a4afc0111b5222d40088bdf17aa1fec288865712be303c3ec926702aa0a7c34b869910f60a341e5495f8a22195c44b48eb8d023b82471c0e51fad23566e688cb99d62d3a3e3cc0f112d1d761c18b4485f31f6404882f91eb61e842a788228d27103c1e8830b1fb109a600888b5049200443bb8da917be1d748f185110f8e2f543fd88cb049200443bb923f00220924288889708562f7c5ed87a70eea1ddc391820f04d21a4c03886bb0a46188a3e3cbdb17aa1984469800f041e48fc8f0475d9b522f540088bdf0ff614441248775116a1f1c3ae926691970fd4933469397aa1b3c0f7820f0dde01c44ea85730a56317c34984d89133055474189168ebb195c036917b00d6442448b829f05be0a3c34b86990eb9210627884f509691f1e32b8c0f005e1f1c44b48398bf20e7c07181cf1d091f1e32b800f11261dee2b990b68eb7225c8c480e3181d1d5600888b48e23083c03846c986521bc2302c2a1178116662ac882e8aff018c4e186508a7b0a3c0f64511802222ba274cb9705422e6a262cba705422eaa25cc5f32109121646c8ee321de22e2223c7cd1c050f7e10c81e9182d0f0e14383ca86730b7c1e342c5861624fa13ec4e304f21e4a0f1c0191825069e4eb89430b3226d20bdc01b01d9047e33d8e4a8023047c6d48bdb17aa00447258bdb17aa311488b401191520042023c8d5008d047e008811f1b5205ec0d3917c82f7078c6d4811f002245f40bd9132834f1f2c01781a7067246320d3c8d30c36479a08fc0111b52047c4549116823f09246d48bcd17aa004433d87cb03c6047c85986270c4613e427f88391c3e44dc43d8a1302a6488c038411f8cf6234c0bd8b771b9a19ec469811f17321dc45c3865717861a1c34282970cc218bc367846515e62acc53787cb0f02221412888270e461fd444c880d1e12237c464807d1802243447a89fb126e24f417b81a712ba257c6ff89a113a21bc437685a50b3a1f1c0568f2700be1adc0fa8259839203420d3c17b16ee0a5c3b88b87023e2e642328ab314de1e043918607034e2d2c18583d104b20ecc4b3827d000e0f446b4843f038e052212cc9d7136a40c437841a782f62ddc303800f041e48fc3888b6304f20a0418883bb076605141ea8c970c5a052443d8501014a02120bdc2ff0f9626641fb8dec823f1f2c017865d0c4e188c44b90b30b6e13e441c88211c3e0fdc4b0411d96da0c2c5a0404196f61a045be401182f61b244588da902f645f40f187711b522e1c5ea824900220f0c5d48653034e1c8c0bd8bcd008209645a584950ca61aa45f18ccd15e62acc12888271136227c40685af0bde2c5410e929107021064464807d133624f41ef8967130a26ac2888cfd0b96047c08e8855058a1f0c54e43df97c6323460487a50d763fd21e1c65324a23e141e1433989f20ce21e1c65309710cee04d809515ae1254262404180823e147f78e7684b30d8c80d919b122e01c41e189c504b20102008c78102f609240f187710e46181c6d48a6f15662bcc5ea8bcd170e2f8c5cc8ccd00222d2c19d89ab1136227c3fa917d08122e645c39111175223ac4208d7e8677119436789d7191a31748958469021a07d446c88dd131e3b8c27689b5061e230424788ec80232e648be8be30ee22e1c00889ab1136227c3fa840923361f346bf911111d62ea2008c7230ee22e1c3678ccd08ca275c6468c5d2256) (ReplayFast.packedGroup 6 0x2d145ae885723ea0f641b58b0f125a05d42fd83a501e625141bd833103de0304380813d039e3ca261dcc3b24b62d2261dcc3b0b02347c207925b14d62abc5778b61187b0dac0ba895112e20a8c3204c3b96a63b945cb411d9a3e30ec5248acb16e22a2c8878b37169e2dcc20a836b023930ee93a8b89915602f242bc40f10ad1c761b5837515f9047608e8174817b1c7478288b31db6010405e8b891d2a1f2437f8701234208541068ed2971322cc05e80411db621745c48ff516d92e267d68e950f921bfc38091a10422081c7694b6fa3421bfa5b4c2131bc5284e1068c548e1f468409bc2e1013e1e8205ec70f1db6010405e813714260e8c42e88b31f862da40a28b6f16b22c9c1eb8e3b1dfe38a25b7c64307ae24ac5138a211d2a26844ac87c90dfe115c6a98e3b16a9284e42e8a1296d334143134a13826e2dbc5098b9f16b216041eb840f062234a45bc894f12a21b5c6468bbf187640ba509c643125628b44688cc5171104de09b8b68817b1c3c05e88b28e1f3dac5b640bd80823b6c7d680bd0bfa0e940268e950f92284c38a8701096a084426f883d109a1e740518adc823b1b5c4b840bd826e2dbc05e811d1ad502f63218c3d0e1e1f2442886ff08ae02f26b5c3d714b62a7c56f8e83168130f6321870f0dae48025b7cb0b20622c1a09bd041171d02f67039264808302f45eb8041115604da05ec85b017924b6188836b187902f605e8bc71dae3f648fb889c817b3b5c05e8b6f16e102f679d8ed7017a24b45e98ba317021edc1eb873b08ca3814817864d0c96289c5108dff12b23c4c3768853194647d47e78e9707661a4414d88fc925b217436780bd1e763b5c1508ff116c237845c283d7062211943948f151ad502f676b80411db624b47648bd310ba1edc8178a2d11a217dc5ae882d017a2caa764c85d125a01042fb8ed71db63c6c05ec04d017a1b1476484e0817b188c3138403017a418278dc6cf1e3541862fb804d1caa1b2c270492d9dae24b45e98ba3161e1edc1eb8889144e25446948fa290af0f5c18588569a530c441ba8d28925b21744964ff18542454a496ced7098a1b3c43c80410bee3cec76b8ff11db624b4313862d0d8a3fe620184d708a6152c25a4ff18b02347c4b88a27205e1edc5898b611a8a2d2279dced709d313a45c945598916156426b4ed791560102764c4df089e465a749c6eb06693a0e20788569a0b18b41df85211e763a4c33c4bc586223fc47144041808222ca302cbc5177618145de44e989d22e4263ec97102e9010642d8040987b05d44a88d0490af0e04066852d9e7a05d2020c0410a5a2db45e28bbd17761b3c1eb8b8f173e160442e862716b2051418888571c752de618889b5129e2b22296c85b0a5924b61cb8343068a45dc63e4825857201c2296c52d0e3b2de48968e968a5b1c748ad885d0a591c76020885d0c4e05147fa8b8907ae24ac76b8e3a8a5b339c54c4397817606040764041877e3cec31786070a5a01045e28a9f15be2eec5c78b6d0e3a092436783d7081e37342a08a27144220344d08959104a04741888b59072e149a412c3b512e206842c088ee8a5b216c782404190b60102293c855187a0d0a132ca370b850106317804110ba3fd4741906080833b247b5804107460e947d64041877e18bc76d885d185e09947d68041009a3fe426e856f109a12d413b801f043509961df8f3b1db60d0c1a0818f0cf214b42908527125a18b44b0808d011606a404f81410f422094427826506013b267648f6b96d61a0442e8e8e8e1f41dc185870f1ed541de8188b3c9d9318bc42e8ec8a0c341045b44f6b975644b48098b168e1f499451389710b021c3a764d041008217f4741ce8316ca2eac89691f9162d3a0e2078b891d2e24ac3408a2d160e23441ba8f6a971340145aa44858d9e119479a40419e0a41047418311081e01045e786cf171101060208ec90d9e11943948f3507ae160452a8ad7152e1212820cb8b20631a0474b4ff59fea2daa812cbbf1a262d62782cf0516e13fd66738b4e9d072d445aa8e8316b53f6e5a187a7168d3cd67ed859c9c2311947084c899e6a335a53dcc8914f53fbe3fd8be09fb31fec5e54093943e0a0404880929f8f0234912477b8ef62c5a7dcc52d0fe53de63298f4d8bda16ba793c85d16b53c6e15084d48a23005428844d5965e2d8426a894f1c512dbe5b78b749e2b3d044b88c3a9e0b44a474b4a8181ce0e8c2fa8a809db721d40084ec9a2263a5a020c0411d2d3a56900880123a93a0e3408d629c3f20045d24def8caa13c4311492d8c4624b43164199819e06626f6c0fb018e41026bfc31107ae40bc20590e29ad33c145d44d598a9e1412699cbd31a4f2d847148b2e947f084c51f4d1787f63082670c37716bd325e7bb862718fb0ae40c180709897145c8a04c4596861b3c5a24c21841e48fa609c5530a9e11540444bff8faa2dee38f8def0c452b560e786cc942742cc1df85012166312c86749f789fe296235ccf290d7127d624b8c42880b30841578404835b06b40db814089ab454c26a8b60908313e487f477b97362eac6818b4c8b8317045ea46b9a2ce1e7404f87048d5739dc38a44858d9e190c4458a271bfe44ac51089591342119462e8ad50b3a16943e188550b0a0ed41d9816b03b612122e0ce2916c516661eb8c8d12b640bc1d987a51ef1))) (q (ReplayFast.packedGroup 6 0x3f247968ce50d061ad407f476d90ce1dfc00980930c8a1fd40248581169a3fbc8968761231e39ec2ac87c911d620cc3808bfd0f3a2ba42408a4b10ba0efc5b28ef50612372458b46458fea229441d87d10c8a1e6c3ce91a1050e0a3c61246458fa21d9c35686ff08f62d9c314d0952159024e69d8093113915868968ee08a6b125c29a455f90ba2bfa2acc7611f250a8e0aa83cc84cb0c241b582a318f901265c78ce71e91004e009804915862a0c5208b45167a2cec5a08b43188a2d2439285811e621a046fa8559139a41641324559892e12645208ac319c627947968cb718863ec2024c01300922f1c8898fd91dc23c9a024c01300922e9c5d187fb0a8b33ac199425f89f2380c84d8a1c8093004c0248bbd0d023c6a024c013009245ac049c4151d85012673487250d9e1db42c0855f0126097c34087fb0c8a158402489cd22d2099212fcc9d13b631c2024c7251bfe24a46388049157e0dfc78f404992a21c9436785810d021fec6fa8497093222fc791837f05ea07ec36785810e4a157c6ff89a1125225142a28e0518b6097c066804881271b3c3b685811cd21c942af80930ab2273434087fb0c8a15848b48a4d04c9156639286cf0b0237fc4c38ce313ca31c419d8c650ab23cb45128cb7092e310c42e8b508ab3125465940938d9e1db42c08e690e4a157c009855910ce024c4e686810ff619148b48c6f04c9024e25b87251bfe338c6388d2701261a0479687fb0b02338c367872513ca3194128855f0e26217431486b5139e3f42314c9e50c5227d2693cd271a7539a60098e2995ea45aa049c7731dea024a57ac85d1c9d255e42e8b608edb004c5c58b93171e2e5c3fd86810ed922fe184841506d630123b6cee11e9118a64d08901128a38a22afc03b006e00e47fd4559802622ca1d3c50101dd099636785810e4a37d424c89cd140e157c451901911ca3a8446c4013914a004a059cb3d19ce2d02009c013167a2d046738fb08027004c5e78bd70d9e21744ab4013917e099452a8ad7152e456c5d18b9f174233e43678a271342254400980b3066721745aa40b3861210541b58c7d1cce0d5444e8ca7016639a2132c8bf0b0209945dd91130c522bd467c8b0d144e28ac4d08ce313a235c41d385c30d5e115c3b685fd0ab109962c0882704ca2ef445b8cf9144e28844d0897d194a35c479b8cb508ca105c19942658b021b3c1328a5b153e2b7c63e8ec390ba2d62745c89f11361024648c7f51d6131f6184841506d631f2132c6810c86160467c8a2714562684671897d13a2324479b88a30d5e099435848bf90ba3db2199c6810c86160467c8a271456268467189d11d8635c464e8fc90d6a22fc199495797562f5c5cd8b6514e62adc57b912d082a0dac18489568cf3078c8658ce720c90efe045815b0c4e18b42908e8b077e19e41e5818f1b6e3e1c282801f05253e1e280828f01093db65c58f6b971e339c5a944c5898a2e8279dd21d16c91da61d087691f850106020867b11563c6e42e8dc49e0b1dac7e1477f9e0a1dfa78ac21309aa0b5e13b827305ae093a782c85d008219ec7474dab8cf63712293cc77191a26d46d585269dff0e6486f42a3854640aa50dc0150032286a77ac5fd009a1dcc2a386a7037206bc72a4ee786d63b5e1c08afe9437005c50d4ed5910a22ca743c5f90af23a1a764c8d911ba22e448d80c706620cd41bf820098b73b0c62d88db1dce033c2cf4c5b8f7607f462d4e078b06381a3a7c74f22bd1ef67da87bc82cb006c0b2411d8612047274ac72922953a0e1cf90ea8c2f160c30b4d27904e349a602c35501fa03ec6024e2987023b52703c02720d1381664e8ef484cb025c1324df190b2447a44cc89900e136de0ae8db69bc30c2c8df4165a102059261fc37f187d3586329919094a70064529499f8f2e3582018c28f00611916322899e83e30c740f842278e56089a507c06f141d35ae2d69272827b435c09e4d0d8c623432696c3ad2009238e2f788e29a4f1c2441d4d1f86164862683c65d0b5d341628691268b9f15442e74cc5811e37c264bc50d207930f62d68f869877114482449c5857a41aa496c0970132110a356c7d10e0109960e186ad04c91a0e34181c30d61228e20b880d114510fe17b843e91d71f2438a451d815248c2020c041114e216c28e48538fa21bfc387c70f0e0114764298c3b10ba24b45b88b6d16d62d3c3fd88ea85f31f4485e87008127024c3e886ff0e0211ec10888d3192d024e1d285fd10ba013428e86610cc6234c44a889105f241f44e2809309c2100c3d04c3b97822dd48188ba68a3b17f4311851d1ff12e26109912096e7224c73e800e817b2dc45b680bd16d52bb629187ec951708543804a498a96137a4facb0f15fe2c3439289f51a0d291e1088700925b103c8b54853914a010642d8040905b24ac5238f6c8bf7084c91f45998b1a34b226ac20d20e50dbe28b857e823b03341b78aec817b38245b9404180822e24715404190ba02f4455804116e22dd48fd8b4e80833b6c02080bd023a22ac93a85fb081e13545ae8bd316560c4441689671bae166226ac92d10a6496c26a492d881e37343fa87fb0b32253c69345fb84260e84839411d90ba2e2405e80411a3e04742fd8a4915962dc4545910f166e2d3c20a8c3c8bf73b6c2fd8c3b24b62e9a2fdc3d71a3e298c5538ae71726) (q (ReplayFast.packedGroup 6 0x187c3d040319866188c91d829f0912005c018906f0572271a4fec85d1522004c45389fd15d600740ae8295186618b42178655011e1412575c013114e2a4442e89fd15d6188c58c8b23003e083443a8c549647138c88a8cff107636947278e410dae1ea43c789f113e627945148c629633004c453885d152227f45758b19235d2bae317911519fe36947278e4115d636ea58cd1a5109621d452649fd802627f421791670faa15924fec4ef00260a548a8919b15fe27f426581551e520c147d549fd943200848fd89fc95ff1404859871f138a479a244d2790a0242cc32a8489152a29a460984b295d7289c52089e516aa0d345a8419b833610f2548c013114e056c42e86270c5a195438f906d234221d45268a0d1482299e8b28287138a0f2a526c70305761bfa520c83b19d528960ad8360943b056c3134a0d9e762d724e8c30906d641321d3c3a702b60a542658084874f022c04683a692db3f8c38f8360927b2d145a68d9b168523e65338aab15d63072469ca5f15462b8c60e423985fa08e413a433986720f2a45fc7af168d15f617e82748a4b14946d2889e8a4b392c50644dd89be1374292857c908334cc5ba477f8c5a344431346798f4e38f22e1c36b06e62c622b0cb3516be2d847cb8b1a87bf225c2979094877b3f6c5a440f1831a03c2009c85b00250d6e15e840681df0554794401381de004c081cba517462174949401381de2e7c5d18b8b152e2b5c52a801310ce1dfc1ef915b1756040c5d086cf10ba2d541ad8b230e560d4467583731af2202c40684151cce3394600914511b628b40e383eb12d90d6e5aa841517462e843678b8b173e2a5c56b8a5504a20ef46928ce5144e1a1c3428951113a203447488f9087e105442a8587207e0d6c8158375020110fe4d089710b3a0c541898e14877b0a843e087c3082a22746538e6719ca20348a28c0100fa28b446d893d11a2071c1f5843e820703bc433877f00260f7c42e8b55082a45ac3b088eb0ab21f2412f85c30eda1c04865815b0ac228741de8103067a19e22b0c4752382466a1efc8a50126234c04988a507bd03be077885d0ac240943408e09141915865ae912919c9111e18a88c084cf0ab44e740ef90ce1dfc00989d101de097e14785c321f6204c00b815b0796111c7d040ef80262744452825f10ce1dfc42e884101de22fc43c85c304ce02340ae81030cf203740609075068201bc27c83cf21fa158484d4a1599d62d4a505c581199d2106433877f002627442e1885d114a0e841b180ef02ba099c0468103077a19e48909075018206341e787cd09f243f48bf85618fea18bc7b58d471342289c2b0426782ba10bc00a8267078e271438a43bd82ba02340818679067e42a421a83bc8cf3057405f8e9b1b6d040e06c8103017d03be433877f002627442e1885d0cf203bc2c08f6a8b87205414690fa81df140400989d1114a219c3bf8a0b011a3e24077862f0cf610d41e78fa1108214a43fa8a690916170c4d58c8d0ac3222c2b08b649417006421786ab00da466a33cc0870112021433c48bf9f7a086415c90a889530fd445f89bf1cea021c04284a893a3097c433877f0026274445983df851e006c1fa907f22620f2c0aa8c0f09a245941ef49d190ce1dfc009885d11a6282c50a8341068e0e8c1cb83cb078e0a1c146842f13a2023404282a5104603744208070942b3e841f884f913a249e40ae89f50c5a06749404a0b90ce1dfc50582191f7a0aec15c91650789282e433877f0742083c4e8927902ba27d460b83bd033a1a9c940843509f23e824fac7f31f72311a1dec15d053e0a5431683bd09f2379c1a149d18a0227443f98fb90a5642cc7c48e9d0d4d27462808da114160b848eb8c2e91a70fd446989cf90f20d02469c8d304320aec8b28e7491a7083c45fc8d31cc21f5c44c48b78fba38fa322c06d00d61fba314c20d0a79097e433877f0026097c314876110ba1db4322801f041a315c03691c907e6055448b83c7051210bc046850522c519163b686450d691db6035821518ad1ad67d0807102aa0a42322c7dd0dfe147c322425f90ce1dfc009825f10ba18a43b088eb0ab21f244198701041a085435a919b1f4201c48e0842f086a021406e8db68d6b13e4322c4750a52426c50a8ce7143118a600988670efe097c459454587460efa277c7d309f20b849408da123ae13bc316815d25050efe7d0907506860854071807086671f4c48b425f87ea024c42e825f1122198433188d31522134483a815d2152220464f827f23b21c1a12fc3f51cc2324c3f287e702aa245c64f8fd3051230d421740938fa22a44024c705005e1c02009c049167a2e8c009809322b62eac67c83e7144e25142a28e1f0ff62e9c3b087c90e0207bc42e837b16a9024e02480131746219c3bf88a50126105412f80231749097e3e8825f112a234c14391e722ca187c1e4425f8fa23ddc179825f2129024e1998049802601240498b45177a1604433877f077e18a45eb88b719f228846528cb505a61ad2314c7f5114a20ec3e8879b0f3a13e41438628877f34ec5de40938026219c3bf80930c8a1db43fa87fb1dd620045e08bbf0f9223ac38088330f361e740f182ad02b63e1c87e83bf086a06e48c2476d8092024c3b686811016203435a8ce51f611ad634086430b0233e48098a271456268467189d11e6e) (ReplayFast.packedGroup 6 0x2e4c69a8b9097571dfc5c08b9b8e7e2f1a2e2c0f30b89271e5df8bbb1682372c59349bf937e2e043a28bd2908b21144e34b7b90da1d745bd8b8f9a6a2d0a5bdcd3519aa2c325b3c04d04e12c8e3f590f696330e64026823886cb0bf41b24b17809a420a3a0c741165d2bfe9058b0095d327147fb4a91875209ba25ac4b509ad29ce8c18dc694cf1dac85c437da45e0df457e4a538ea229324c7c98f1ed128be1068704944745ec0078ff6943b128c22a4a1b809e136a2d8c5f30b61276615191aa93a3085477b45998b3226d2481c65d0fb2240a4e3c2d50f3926fe3968733170925b63f5884f0566315a48bc2ff041e09da425cbf116b91fbe10587008eff1c9c3998b7e8ef72f9c4364769992601c444b82b90e010f061e08c49112d1cee17f82770576213a365c39f1f8505660ac877e8d830f8443646458e8a2dfa2fbc73b1799170e37b802e8ac32f6c5e687af17c5151639f8741163d13be25184d689bb46641f882ad07950e461c8908a89133fa426e43e587ce27421f1c0c11e550e460e98187031616ca1bdc73d13b10dbe06d85b486c30f5c511894e860b0e844234303860621544664303892a08a41bc80f920763802151c2870f9e1e720cccb65082a066214fc85900610a5614183ca835b4a2c2b0411596860c245ad40f188f64252077c71d1dad010624a90428063216c009c0130082004c45580ef10ba00c4078840919fd03c600988a701e204540d68fa10fe601ac4df8390835b195427c9285105210bc16f87a281e313bc08a87d50e3e245c1468797250a10ba018c85d01e203bc009803116ce0fd47d083f1141a290432a84f92136283420a8ce50cf6212c93c8c91113900c607880ef002600c42fb8767114e06b414f82a30ae611ec2708295009d0a8e7d08c670fdd0a7e38086ff041a085423d86b4852b20ec3b380130a8a01b432a847b13fa323c31142898dae1e42131c7311aad08ce5208b64835b13bc8cd419997c23fb45ee40f181de004c018877310ba0e843b488a701e2102467f811503320b9c16c82e305be09bc3d1820f09f21fca0ccc42f0d32056c50e8a6716f504568b39165085e1c7c34c829e81e303bc009885d0ed2229c506841519fe466c03786551b560a7a077c0ef081233fc009803101de217408a80f1035a10244538a0d09d208cc26285811b8a0664131889d1e62302418483e7144e25144a8897106f60a2436781fb1655098e3d29166833319ec2c08409085e02344118a1d0c5e1c7c1438263113a221c7988a27145a0c246fe85c307ce26844a2895111a22a7419780371aa60a24546819884c71e943ce4115835a2174077840900261aa430388a7022a0a548bc83e71b262d22119cbd71fde22720d6c0ef081233fc00980ef081206b48b387d51e521c7c0aa914f0c4d06b600980ef10ba10bc34c8bff22ca1c7c5124115975629cc57b8b65169a2c5c08a8abd07ca0f8c4a78c770ef60dbc91440f18bee01341d281ad085e023c11940ef90ba03bc00988a7141a29040098263114e03c4146885d01de397414ac4c5141a13a408a89c7082a04745a491191689098e078808b011e2174077803100262a445068233082a371433d826319fd0a265e38a5f15462b8c1328b4284c70a341e2828d04c619542444263852a42cc04382a31d4e3ac2119c5f70ee601341d290830d96422a078c013114e217407780f11482283208ac41515d103c600988a701de1b04529869709fe0a5407892791c92132c58c907881e3004c34b90b315fe19548a840ef802600c42fb8767114e0c0c078804f01de023c84186c50d7e30cc14440ef81e20c0c00988a700621d9c077885d049a045450d8697052a0c12077c3030026229c42e80ee81e30c0c00980310ece2174131808b022e08cc0ae80bf01e20ce2119c08b011e0d840438233040e45ba1b0c471149a1c7c6d5884a84c700c4009885d0606229c3b380ef022a286c34b829504c625b4103864506c21c0c72b847b233e01c24b6ce2504c50d86322835a84c7098c2388088822b229c34c815b052a04540de86c706c103be3608a1b0d2e03ba360c699074d0c0e00988a700621d9c18186c112da023c5178289003a057419c8fe3079a101c036871f0a0a2e3a144cb9b05120f141e682a302aa0d6c3804a2f811e0a3459182e5145e332c5cd4a2f945e39225cdced908e2021a517c2a322dd25b642e824d0ece229c360896d0d2e0a5418280ef89fe03bc32c8aeb0e3d0c161828bfd145e11c423d86fd17360222517ca2f0e052ff65178700860b2ff438186ff0c8a0c125fec47108f6022415187011737467c3f742a394960a8c182496d8032005c040801520ca47ec01046c182b625b2181c85d0ece004c2fb804d074a229c181808b21161b0414a811922a90c0e181824f040e395c81c82768063004c4558030971f0f043154b67878e0f140aa815d1f7a1342591c28d19912c660aa835a87230aec1c84a1786020aac50b421b8576086a574cbab17362d3408e8b1694372ba48658a1b20ca416c6a28f668063004c018804095d70a1c79487a09523229c009403190ba36ac01849fd949a1bfc2918070898b13145d149c7961e2c4c1508b0c81df42cc619928301de1892018c013114e2a4442e89fd141a290401886550e3e0a1c2448829085e4594533899f152912268a8906d138a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32845d340ed811a03b245ec68919c9117645e845d11b53ab63ce854f0f4106fe21281be9d4303940c885b29cd317d41d180e7027d399e6078da10a3e1da47c24e5da08e0f1a217c3cb078a06cc2174e5b8cbe00c272bc5ed199e16cc79f8e4981be0212703ce5b15e1375614783ca9b27203420e889c9b1718d47ef8e529a4f11f45334bf789062fdc0424ccf9e06431a619c1ab0d99191638086ff042a11fc03845f781d219a42d940878ff22f7a042c085010d022643485f70c89021e0448087002d308e58a8bb716c62ddc5d486890b1245ca5b3cb990c722eda40bc819102e005a548cb6715212fe60748070804317e402680209783039c5c4c5ef1f95286680d84b88087128402148838726211c7178e6089631dac36540c9a0360322169c89b05a6227a244c76b1985099e34484b08253413c5aa40ed811e10ba00ac0151432102425488a71f3500561338709095203b400e801b114a229c00a83f51712220c027885b02520ce41e38bc11eee1f4442e887510ee10bc37f808d0912308a094c3f501da02ec0944bc187ea0f2c148806b1781099e42d8266978301bc15886731cc1099e133885917452e7675a889e84cf2e74133888381da0fd40708d8b068608544418e2f0b65099e1fa8015114e12a443c8343072e099c1e34b9d914e12a450c82678812099a254c0ed003a006c14f88cd1866426c87984a91dd92866076801b07ea327c05d8a0f12d5099e42e826719422eb24bdc86116ad21fe4308b5281db2294453801507ea03b443c8343072e0f1c42e8409053e216442d887f173e2e7453c8b5490ff3ad45e0826799ce32845ab40ed81da39841fa826719261f940748d271c46220c37e85b884cf099c0768e6112f621fc73088a514321fb450fc52b0b5d286660789fb81d216ca4e9c0e9181d21fe4528091002a0fd4441887f0be20d04693805103d23ef43eb829305ba09d24bdc0ed1cc20fd483f83cb036621e41a18d2720ba14ac440c8771a0d13462d785b30a562082133c0ed1cc20fd403788791a4d03b600a83f5112223345fc80ed04ce38ba076c4d103d20ab4076818f025103b60768071068625ac29488810dfd233632e829e802b0fd41d1834301c63ff414f80d910f60d040f482ad10ba23340458293181e0054038808d114a13dc6ea879a919b058419c9100802b02240438085002921ee1fa909d20fd098e4b7904483c7192c3d9888681030114803403d8fee098a010c5790ee2137a00cc7591ef9005e00a803d10f5005600b80150032233420a8017002a00640f1802110b233a404048cd90ba2862426c67b1ab90c0e1818851119914461848cce83c72174832885b219622ac67381e280cf10541b583090a5900f600c8017002a00f4033886d10d20da4391884d071a0e0c04089d31ece1c9c13982130a21213600c8017002a2fc481448038d1236023c4c5eb1f811b8e03582871eb5079e2fa804d074a0e44046808b2106213456e81e704ed12962f78f3e820f287c048826c8087179c026839f0216041c25280428dbb381c44d45db8bb60e8c0a180e72045185e2a984de82ef1394401878e8013323463b85831476221c2ce82a902ee146446c88c700c623d44bd89fb0c2e002406883271b261b744da4009801202ac371846a8c2f31dc2c1859d0a3226c423284590f8a364c06880ab015226d43c486169b2731dc2ce85191e6e364c45c45c38b863de2721c0710a4216ba720c5290ce938f67c8901e9c3f17b47eb488f911e26aa70ace1516c92a6654c8b649c2b44b46724dfb8b022de25c5c409078a380a572cdfb15ca2e2a702c7f511a9380e207921a9c033ab45b248bb88ca22ea6fec41516ad37ee5728e429a1f0c246874de787ce2a72578cfe315e20f1a0d4c1890352074a687c3d11e16343a6e5d095078d372690f807086df17d41b74a658f7229926e3c983191609526ddc21500e136de3ed90f69b5707ec39e87b71f21366e247849318052f065e08d8117791b7681086dd0f89364e1a7830d0f8a1b7c4da452d87ce14b2570c48b15c135e623c85b89a8f06e43534c1b97be2f5460d8bda95cb160c2c08b9c894b007c10284d519de005c6a384a515c9351e01f81191897081411a8272864b275c80181f50f6232343688dfb1a46312c19283ef136a23742c88f5c9a8b1d4437f4d338ece17c4737414381d20e8c2fa90110285349e1a1907501d20aec0384d1187ce105467c817520ae28b2667c381082a2b24665c95102e932ce10f8720993b1d4c7e14c91986a2e621bac3751629323e2b68e50832f1d4c7e24169832e05a47af4c718422315a633c7b30f6a2372268d1c909a131964ba85c88f7b1f7c42742479f6a41ec3de41eb83d6091a0f3c1e7049d311646e88d91182311407d8f3898c705241dc4c5b977a34d45dd4c5587263f0a582cb050d962c825b9c21316e648fa624c2ad0525311e670886c905f3f4464e8831105e40dc1774a71807600dc5388a96988b239445c80fb1e191d1e3a28747163d21be5e58d4917091d064378bdf0e822f2a437cab510de2cc2621c5f717be19165e5873f170917de32285f7170d30d65c38465179930be1eb8f1c8c8b1ce43224c25809a3c52609cbf116b1212e434884b0e4e2ffe5f88b5a97fb315c108807087a72a3417788db07a610ea07fc03701fd2d3e5f88b4e97cf) (ReplayFast.packedGroup 6 0x1e1a0d3c85110aa069a118c9230461117679786ef0dda07d422e473996b61ce45b04dab9e5219126ccc5d91cdd36163448e9682973f2c33380e51e7e324c66787ef01b500fe01f814b017d34f62f785b31e7e036a687c6cf174529260138a488c830dac32042678dae099a044c867011121161b58d0e85b70c246f641778dae05da0b0c2db108903864088ea2810b0384042415182a202120a5c14b0109055e0ab808481af035c04240db81b6021206cc0d9010905760ae8084817702ec04240a5814a021200ec01d02c1006e00d81609a372c9431c8b2099db03943348cec823304645894cef8cd2395a665c20d03d92fde42e887b0f92216c5fb8dfd1b8a305e344908e97ef238c6748bdd96ba1cf46724a9da1f22e4a506c85b11c73b0c5da48998e622c9243dc7d106661f2445947978836468a2edc37716c1054e0a9808489ab135406e834287cb081c91543338fa21f2406f88ae833b140423b80c881bf037c3ea87d31042387c14f40df8faa1c7c313867b10ba037c3e488591cf1037e3ea8f2902aa0674199829f20360f944718e1f1cae037c7ff8dd486670ccc2ed8f2902aa1f5438f862b0cf613ba2edc7d10f9222b2277c79722920f321f2c3331e5205543ea901b0c5640243cb83cd0796440c0dd8c9b0ba21a9a199cf2902aa1f443e487d516020a7c457419d9e5205543ea83330f2e18b43ea8f2902aa1f4c7d08339086a067400b43338666305a0cec19d0fa63ca47d0919b1132063c1a1835d01d909de23884ee83a7063c717865d01c20ab443d411990b204640a1c03103a62ed208cca0d10b22f4c5778aaf14d617d442e8b6102322d240a1836b03a62ed40d58e4f07ca00bc73f8bcb04ee1b3c6be8c0f1bfe05d45f043e58bea21745b081191692074c5da836f116617d40e98bb50356050c5068859025e1974733436f95de2abc5358fd70182019c4538be083a721745ee41ab81ca197c2d941438bea16bc2da80c10c5e21740a18be110b6341c5d38a9d1769050e08c8b4910ba0f945b041198bea039c2da8a0d10ba04640a180e7074617d46f28ffd03a6083c04284731d4201c20a1c5f5003600741b78ecd210a084c2948bf68233039c1d18053028604642ed8a8108fe3ff44128344823339a41d185f51b3206ac1b790e90231305607391c297eb3e145fa40418b1201025faca3520aa1e6a1b6c3090d9e0db43958d84941b255c5068bb506962f7642d8ba7153b393c6504a0d941a22142fe885915de2abc535803111663c1c7eb8b490182019a320cccb0c8117a61b983090bd1292630a861302d6112460a4a0d9f3e2f8442c85bb114e38a23f4c3fd068517a60fd87788bb70e8c2f490850bb61b1c6cc477982ea0f9c740427784ee1de235ad01b0b5e16cc87a8479104116f6073901689a722ac13b439b874217d407390852312134c1a2427790b20a7c09787e904ee00bc0978f790c0a0e6c42d84c4873720ec69d4277825e0a7c8b688590d6a0da41d0839b127a28341848bf51c3e3de442d80c108ae13146f385bc8407080c13b46b5825e22cc54e829f1c3e3de4329885d1ad643d405d8a49243e44c435a84730109292614f8f790ca643d40978859141a387c2f68ec5149233cc3114a499f0a38642a1804d149116f68b68e1b17ba2f3c5f0918f17ae1c946a78e170b7a3d0254ec12f10b20a7c5fa8f7910b6131422b916d1c362a745ee8bcf17c2463c5eb872519de24f46a78e170b7a3d0442e8d1a99df0a7c5fa812f1ef2216c3298e1f10b23c1c1d0885d1ad6211c7d08e8908f219ec6f94a9d825e1fa414f8bf51ef200bc70f86531ad643d40ad80bb153a3c1c1d0833f108e3e84744847908e61a5c028808519de005a54ec29f17ea04bc70f885922da0f3c060885d141a24f4184836b1539346e1848a0c9a23205c390415996b21a045aa40eb82b218b48ca80ea97eb04bc4594159803a02340ac48819fda4802254c06d085645ea0e9c3a117e904be14f812f110106b60c682b9067e0ffa097c12f1ad621dc473412f90b604bc4538bbf114a2e94340813190b244d2097c877114e197425488a50b5e239c87a815502b63b140e98d1110b204bc42e81311caa3e1489d8622826326b452081ac825f239c254865d0b5e43d4762812f0262229c0ad815503a6217442d908a9a2311fc649909685c70b8c1264cfd8e123cc46754cb386fe3442629c37f18160f9c6d58a268e3b0f645b840ef8e3a03bc59a4ba3892a346c67e4ad19d7e184a51ecbb10b062e4a4e3cb550b122d5a05fc0bf0109043e2458cb2807f043c01f473d97461a245d846d1947a2eba0f9c73d0f4e355c5038d311bfe3e5c3708b4b1fda10540f98b3f138e115c56841f39f2e3fb420b841915062b0c39e87a71aae28144f78c5311f6139460089310da207e40f9827a938f2cd43c08251053e3de44e38d3d1e5b218c59e49938a7209ec49b899300fa1a3468246d18da2434a45bc763116d3cae49f89d5133a317419685a086930e7c1a44f278d022cf2791c0e31ec9284e00f8a129e3f11d40384f1d8426065c649889306913c6e0dd86a69e2b0c044274f0d81c63c2e1ca834281bb037404247e78fce2a2a264c4c9220d3bde2aa86a69b7736ec1a04ed18f923b42632cc6512e53bd661d854f0f393bae4098815002d3b867ef88869daf1b3c36a82309d87)) (q (ReplayFast.packedGroup 6 0x250c1ee855f115621745a98b5b16b217d47d38b5710ce16ca1b8c36b110a164c455885d153104666468cf912b6103c668816f1812146c7d7830b1ee60a7c4a183dd06e2009c05488e111ba236448e893711e6241c2cc81191816182c709838101a6247c2cb814900f604444da460b83b6182c1004119972e33dc08c460b99f205bc18e83ad04a2469c5998c6d00f61ffc0a4860b114116666468c0919f2146c4ad840f19a205bc1858f73053e0f744a18faf06e2009c46e88f311c2247446c80a9018218bc2c98e1d01a60e0463081db03e208040ee87b7155e16645d3437186620cd41bf83810052076c08c88e11816238a14fc29f15a60dc45798097191a103c67c862f14d603044228e6c94d7387456b8cb519422b7c70f8ada86e3016402a807500ee015c039837111a6250c6468c690706342c3748872926b18344da486781820cd40f7804886e3323463487a50706250c63081ef10e21c0214fcc8d1b5a164c31c8adb06e20a7c579437192860f7418588670b02165c56b833110c60dc45634867926a2afc18583dd0c72323463487a510ce2b6c4a18c77136a29ac063833503de1b945718c731dd21c1a535c30b136a3234634807500e601544ad8a6b121624cc0a481111a3d29ae18589b500ae250c48d8d0b03bb1b940ee4935991a18e4634807500e601544ad894307ba0c2c1c3840f06623ebc66880c70b2e05244da890d126a0442531c395072d29060ae83ca947b406c32f8c7080231d64008423384660122512cf890d4e188a4f0cb111bd126a636a8317127d238e48e8200913313e43eb866122fd1cf63298a2489d3007c6dc42f9857206340384233840e084403881531601050e40a879d050243f2098c859002a00c417c8143113613a43fc8bd70ff628f487c8b2b1762298c5738aa7178e1edc098823285f30054274803105f22abc5358aef165e2f2c08c8bb517c22f4c39583510d9e0e2c346868b0c72143436888e511b22bd41bd46d1901a44ba286c7c1135244aa1bdc1c507d6399a17cc0150062216c26286d10e7a1a241508bb884670a843db90f9110d04c67708a2112de18543db8887144e268444d889f05a61ff40cf8c01132204c4286845f09d504c61bd85a301523cba00ac85d02621d9c14f801505f221645fb4015802a326c42c89e111c608ca098c29f10b604c2119c23311322ed24f0c233172e2c845c9873113c1238e119863914822106727889c826321744208c9b0262227460b8dfc826304c4420c85d10b22102440c57308f61382420cbf70ece1c0437f8215041a220423d807108e203b44208fa102a20f1a420c01517ee03d4420925e910300c461d9280908303d4018827910ba38ac1eb888110822e5c5da8cf5129d22061eb888124b62caa440c2f514ea32b446a42f98e021bfc525847b08e236e200ac85b053e229c75a8767002a04c435687d114961bfc77a87a0802b1d9c00a888105f204ba440c85d114e1d9c00a8cdf10b6380c44088e299bf1ab43e881370dfe30ec23d8471011e027c6dc4a198ece22cc3e88cc287470e8c0188a1901ce337c7fe4e01841601c26fcc5b30b5e039460790929be71c1423b80849b731e743d0854f0a05359e75388229a370f142138425002d33f619c8016913300c44f08899176112b604784ac911f223c77d4cf5991a28ea64dc85910752f5e7f78bd698a720443ce4c37986e0ce4313862b0a9a005a61bc15b186d23ee3fc88fa9513105c404889c92af2db4472904b15110dbe14f8ed50bda0dbc4ab4bb39d8a2bc25cac345042a326c1a1451d81a6001c28e4b119c5e0fec717821516220d1a5bfc4770e092c4671782150ce2324c2d6870480cb01bc3f28064942b0a846298b2a93c320ec5208d1b153a0bd44f08639142927865ab8bb3242a27846fc4a4194822c6c5ae8b5f1ace426401e4aad968a33f459a48bf9a762d62400cb5910b62d547048fa28eff2d7c42c8b5d11562d644008d3b10b62d5228ac8850a2a37cc2b045bd873e16f228acdb916fe350c28a877f162238d4556888510d221b45f88723183e0da41c18e01117e39ac67a8f7510c62e52735c04d189615e42fc8e8709c2113c06c8105027d36e63bf8b111c6a2ab44348723183e21b41b4838f0706145445f85f31b7201340739011122e405c781924885a31c5c1688712833710640cd477f896e38d44428df30ac21dfc4344e69872a3ff26f9cdf310b62e52733d09f111500be0178f789be72ab46f9888510ba339c7004e5781b604fa72ac63f1cd538d64428e3510b2158271ac88510c22fc47004df3915633d25cdc81700d21c823bfc77f1735002631c80088f0b1e143094da79f5a03d2695c817109d33d65dd87af177d1efe34887be972b2e943d78ba096ff2e543d78b9096232e0c3d78b7e917f22fc5a1451596221ebc58645138d5e1ac428a8cf488bb236453281fd0de900b6666880b0059011e030851b0a261174778804698e71d4c0084b71901631ca5b6c68d1a55232e1f38a3a824b1c043228215041a33ba07ac8591195031607a80c50b420494093467d8cfa369c12a48cb919637cc5b648cb96ea2dc43fd885d119538a642e88d49be7217442d8ff49bdb0e6c01841a783ea069c1a745418a820b1c47244c78aba131a5b6c8ab16d9379e108866c9b8b106471a47878ffe44ba004cc770012) (q (ReplayFast.packedGroup 6 0x2641b98e6c81330264546885d082a2b1a04cc07300ea015c03b805500b2077447e8099012a25a4494825d0e562b8c14f885d03de2b1c1148256853f01cc03a805700ee015402c81dd11fa3b4447c885d1a262b1a12ec92900e601d402b807700aa01640ee88fd0132025412e82291cd90a7623785ae8407229c56f42018f92314a0eec85903b717fc57940938d5a024c3f387d10dfe04dc66f851f234238bc8bd4093812642f20d5c85915e5067654d904f152d04667d28223197214fc24d411190f60f0c4fa40d380e23c0c65540c382aa30da05bc6ff0e0211fc103821119de01c203dc773074a06ac02680db040601c2019c3a501ce3ff4842839b0b6a3a8472040298fd61f7c9204011802200cc18e8f7a802300cc64683dd1116250c128801107063992008cc8d18d20f74445851b002200a414f830b0b3226d42078c8d07ba222c008895b1f5e33440ed860d00f500ce646811918d20f74445851b00220a9c0148033053e256c1858ab3081e3ebc66881db02de238446388d913f2270405b89b50c1a3b8c03d82510abd02de15386e50f161f1203dc011191a31a415383dd1116146c14f802911c224dc46e891b118e24344ad830b0402348c91880b7029201ec0cf89348023250c18583dd066a009c7098033053e256c6468c691116146c0bc80c30dc2004406988c720be243447a8111071226d43c583b30772067c05483710291044614f8033191a0f744458c690a36250c1858335004e030c370817901a6417c008811912b606745b189b5083604420cec119053e00cc64683dd111631a428d894306160cd401380c30dc205e4069905f081e008c4308bd482231e2c7d740d38616256c646840f1ee50046061894306160f7419a8c8d111605e43178c690a361e940ee80c11c26046414f895b075a165c0568111052e1ed414e8f730772067c0a2860d0292242c48388f3137a034c327811b07120e143548bdb17322edc598819d00223d140248cc30c4e081c30185d3017d0446056859702f2146c01388c711ea36ba061c94306160f7419a8c8d111605e40138e130186165c05681111b5d091e775879c822332341ee888b18d2146c14f895b061623c447a8907118e0a747b983b9083e18340a440c392860c2c1ee8335191a222c0bc8c690a36009c7098119053e26d4088838901862acc5e690212271044618589b5191a31a428a878112860f7419a888b02f2146c0138e130066046414f895b063a091c5e68aa320be47a414e8f7310c20ee45e380a90db61b6446188c5121a23d449b811106e328ec0694247991a0f74445817918d2146c013829f12b60c2c234834f118e238448688f5126e1474918863906e1077601989430232342c5ef403382320a7c4ad8943191a0f741858c69111628247d9851b048e164c01986070c7e07747098335004e030446d88c711c223d449b851d07122acc75988a11752328c7b88ca083bb00cc4ad8c8d07ba209c5048fb3111631a428d829f0c7e00a44708937123e183448e830b136a07c40ee4033848e164c64683dd111631a428d8fb3053e250c18e841d11c600a40198251070e3eb473286a91eb900ce20e88e3191a31a43db83dd11163ecc504895b006510761d6831d110a323408c882718d21e943db83dd111618bc12385930a363ecc504829f12b6250c1858a6f176e43845e6919d05e6122463987010dfe219c0f7847f1e8a0cd41198179118e23847ae88f5126e1aa428e811b0ba2180a123cc8d053e04644998a6f104e2e64123892f120e043430583dd111631a44ad8943061607c44e1841d066924ce3058c8d104e31a43db8fb307ba2824445895b11c607c4019c9c302de347c48f81db006624ca4e1c029191a31a43db83dd1116146c7d98a09053e256c18588c711c21664486891d126e26d4100891f016e076c91c4371991a04341ee888b18d2256c1858597018e26d40a4819f06e1238e64683dd111631a428d8fb314120a7c4ad89430616384c19a8389004e05e446388e1121a23d449b851d083b165c06389b506e2044620e841f0222318a1b8cfaf19a20dc4088460b991a0f7408c8827111631a428d8fb314120a7c4ad89430616181c51d863f16ce294454988c711c2237447a893703e2182c709833507121472305cc8d07ba222c31f8c690a360a7c4ad830b0c16238a49acc6d1f5d247e1ee830b076a347c1658c6c91c716644da48a18c5e40045b34845956629bc601460b8c1a16440ed8d1e8b330a9c86881dc86e301ec0a4411992b632341858c09081e33e43d28faf19a209e408c83710dc214542cc88590c162e4c01886cf126a2e32305c40f12b63234305830b205a30ba305c30b191a33e460487a512b6103c7d7827902320dc437085150c5e250c1ee885d0f3a1e844098c3b0b5e16dc2fa80c11dce0cc22cccc8d07ba164c5198a3b0b32314c018459991562eb21b8c119104e323467c895b081e33440b78c090a361e941858f73053e250c442837118d6318447081ef13f21f143c085151de616642c9803100462a722cccc8d18120464413830b12b6103c7b98cf90a360a7c668816f12860dc463588e113f21f146308faf0f1624740ed820104a2018c4e1855f991a33e44ad840f19a205bc604851b061601744da86a90c1a193a1b8cc8d19f230243d2811906e20e041b5862f0616) (ReplayFast.packedGroup 6 0x170c79f847f113a226c33d8627017620840c08e0305061fbc1ad8b8a853f217442d8b5510063e8a018c85d10b62d547d1885900622d5c344829f1b022d8214fc85d10b621640188b5516ae2d4c5728a451f460a7c12e8b5a853f217442d885900622d4c5ab863915ca217442d8b5516ae1a247d18859209e392c3fa8b5f0ab22fdc22b879b1aa6138c568425d802a000479986890c72413c44f8e4b05a62db4464899504ba282c77d888f1356117c36e425d802a000436786890c721c2c24b850d09d63b8430987c312ee28ac50842578e6e335a0d5c85d10b62d5444287f5117e17b47a685b31e7e11fc57880bb10420a0c1058ea71be106763298012822b00540008b4316b6045452f8b2919662f3a0b6c5451dbe2ca203ccbcd17aa1b3c03c41318bf2286a03cc07917a9048e7818bf91e49026e781900080f32ddc5988bc516c500ee53e8b7680731cd45e94037a17601c201ac0d90685003634d869d002d00060068ab310da0004553800d15660ddc4308a86801b000442c8aa6800b204c75840038fba39f2000c00300022a5c0028ab306ee3e0a002cefd0007000442d8a968003048c01a8a9b0b12026c01c803700761a242e689af13ce1c6c555800115661cb439a8727155e29fc55187c90261000601d8039006a2a6c2c480370d1217344d789e70e3626ac4d88c8d00f2001400180011462067454f8d81155e229455b86350c2618540d58e5311161f0c3e0816d001906ae01a8a9b0b1200dc01d86890b9a26bc4f3819d153e360455788a5156e00e438d89ab1362323451881aa833b00d42dd819d0ff622ac5574123806a2a6c2c48039006e28c401d88691566048c55b86890b9a26ac4d78c8d1362279c65c87170e321b5c3fd8aaf035622ac54f41ab802a18d4729888b0c261854154850f02da417a091c86915662294557803510062a6a01ac035156621a401a8ab302462a7c01d80370d02172c69a8aa3007226bc4f3871b155621ec04d873514fe04c67e28cf11505048e01a8ab3013616ec01c803b1c722a3c0988a9310d229c443687350e4e26bc53f8aa313ce1c6c55583331f8a048a098c03515663efc69a8aa282470e0c54140358e1200e401a803b0062048c2f68f790ca6115c4558aaf0ff604c438c89e91316229c55b82a115463d0c2618a8e82631c943978aa31e862a3a091ca9f10ba339c543409b8e1200e401b803b0e4636a4559813115461b3c65c89e313d2275c4ba809b1526048c54d8d7d1ef22a7c34085ca824700ec01c872302622a8c65c89e912ea00dc09141319b522acc391803900761d843b38aaf02622a7c763898318be322c38b88511f9104c66d48ab30ec22abc3918039006e00ec3fd871913d225d404d8a930b862a6c091c5890d12173204dc5bb14e1025e1898446812b11244bc899108d61ebc275407782a602fa03acf27168101ce39186ff17c90166147828702ae053427b807080af022c0468d1b085d01566068159113500ce3258ec0804b005401280351839005602b805500b201cc03a807702622bcc0d588fd06762bdc0198adb00620cd400a8acf1f7e0a7c12b401580662b6c0988af3035600c419a8f7908ae387c060801504ba2b5c039807500ae01dc02a805911fa025404b809b092a12fc4c68905024603e4736433582622bcc12e833515ad0a7e09888ab15e500ce0988af31cda097445e8ad6802b01cc03a805700ee015402c81ab11fa097456b813115e62aec019803115b61a2400a8adf11563604577401584ba2b5c0988af303562aec019803115b61a24569833b15ee18e4039807500ae01dc02a805911fa005455f80970136343433e89cd159e268467187730bfa01346b88ae11df500ce1c3813115e617d400a8abf06760a7c57788ab10ba00cc563837115850e1e0d5813115e6005455f8adb1bda2b0c2fa8e6d06e30cec57b83e7012e0dac20a8371070b0f8c733437186762bdc1f3836b125a32c4684433b84ba2b5c0988af3114e0cd656f8ce71cd90a7e12e8ad700e601d402b807700aa01640d5880311f909760988f6084af234c1508aee835704c40d5414b8bde052a101cb110b6e11fc007834683ef0f1c0a8c15100e1077615884d0826304c443641db87263c12098c377158e01dc03a807300b2015402b886111fa21a4391838315860da400a8abf1a6a3f0c571409981ce379410790c2802b076c04c8af7114a2bbc0ee801500622b6c039807500ae01dc02a805911fa1fec44d867f0405005604c8af70406026457b88a515de01cc03a805700ee015402c81dd11fa005456d812f0cba1fec12b8dcd15c62b2c7bb88992129005600a8acf00e601d402b807700aa01640ee88fd01322bdc4528aef0e6204c456b8dc7067504c6039807500ae01dc02a805903ba23f404c8af7114a2bbc43191fb158d00560988adf03ba026457b88a504a2095c57180150be207dc50c8adb0cfe44d212bc07300ea015c03b805500b2077447e809915ee229457787fb0e623f4450389e50d9e35cc73641318132229c57b409980e601d402b807700aa01640ee88fd04a2221404c8aef04ae04c41508d3315c5095e42d8ad701322bbc039807500ae01dc02a805903ba23f43988acf04ae383c56f425780e601d402b807700aa016447e8495012a026c3fd8fd1209e281c56d898700623de422b84c08133)))) (q (q (ReplayFast.packedGroup 6 0x2ce42d8859002600c42f880770206217405988a5018502ce459800510b2217442d801300620324059877303ce38540778001002a001442d811514b62e7c2888b0a822b005400083e7000a10542f8885b19ce2954583806703920e12064c85b10b2004c0188d3310ba0324317865d022a045c93b893d025f28541b7411790b6216400980c92036040c32e8fad01ea0a1c15183350fea3bac30d8d19074d032642d8859002600c42f88077020634cc002885d019203ac061c0c31c0645aa061c85b10b2004c06181d881d7131467386048193216c42c8013006217c42d981031a6622947d680f503563bac0ad82a515e101de32d8caa80a7216c42c80130be21ad403785af0b6643d42378d6b01763e841418209055100c642d8859002600c403b812f033e014c3d287df057a0ac415d912301920d041a3887d149a11dc19940c99936001406483cb03ed032642d885922ba00140a280c90f2e03d2064c3c50812216442d8c0680a7067c03b803110b6012410a82ad0572014c37f876119361d3c68c83c480a703240cf803100920844029820b042a01dc42d88590026217423b85a70b5a085c05f887904663a6c07581168467216c42e8d9f0721085e42d8859002600c423b819f00920844105821502ba369a064c19f00620124105807710b6216400980c921ea11dc05d8386833f01dc018885b10b2004c80d819f019243d423f8821070d067e03b885b10b2004c80d819f21ea21dc268419f90b62164009901b10ee16ba064c9b30dfd01de018885b10b2004c43d80490192406c1798a6d144a13e4038819f01d2083403b81531a8e2c020cfc85b10b2004c018887b0192406c5368a2509f20bcc024823300e2085c6d391ab02aa3c6c26540c9806221ec0248211042a0ab410582b9183229046d3403190b62164009885d0062040c06488130966067c3e7829f144a479c3d0918b01ea04dc4cc82af05560d6c0298fad15020d1c61e8a6901090d6e3b7887904dd0a7e018810301923bac3fa8799053e056c19dcd1907990a7e06487f51c5107de60680f4833f00c408180c91dd6216c42c8013000a406c7c484f90f320d6c0388aff220619ec6ae80f48193040c018885b10b2004c0d581f720360a7c51286230f3603240cf84ae853f040c01881f721fa216c42c80131f0a21dc55441f78f9e29643ce857b055621d442741ab90b6216400989d905462a1487e81550c5630dc0c6835a82072164002810303562ef46898bbe8207216c42c810283571a0442c885d0a4900c601888590c0a216c2628ce7000900c642d885900262294097865d10ee341c7c28da10c561f64268400590ba3e8c0028b65114a2d843fd8e2910ba00145b288a516c2216c5aa8fa3035600c4061c3f9119a030a0d5c85d000a2d944528b6110b63e8c0fb81ab114a216409788cd181e36820fbc85d000a2d944528b611f46216c42c81ab002604bc27c81d9920601c20d5cb550063200c5ab400590ba216c5aa8fa300620a7c5b0833b16b205640d58b5b0efe1b3c00281f716ae271c31a81d909c630ec30989b912ee338c4b88a2b04aa32d469d888b16a20ebc3fa85f101ea0a8c5548e4283b3217419d8b5910b60a7c5b0877f16aa07647058ea283b32174018829f16c206ac3bf81d901ea0cd4147828706762d640fb8b570c6a0dc444583cf07ce2cd4074896a86e3217419d8b5903ee2d5c31a885b138e00c45aa8fa3144e2884671896f04aa41145a88191031a17c42d943358f4220dc3d141f790ba0cec5ac885b16aa382c0fb885d053e2d843bf833b10b605643ce879b09f20cd403882871d1d0cd642e8031053e2d843bf81f70f3614043ce80050676216c19a81d901e90d6e2db85b30be23e1219ac9d9051e351c724807683ef001442e8031053e2d843bf833b10b6056473b865f144a076407a815509dd076642e833b10b6056474b400590ba00c414f8b6103561dfc40980050e2a1aac4fb84ff0f9a197c31586231042055426885b7095e17c40cfc01f20a9001600a800110ba0a7c5b081ab0efe204c2988fa316b61b3c19d8b5910b605645aa8b57138e18d40028ea30f36059c3d288871a0228844b78cb505a618541d880b5033e3af2002c001002a217419d8b5916ae18d442d89c7053e2d840d5877f102614c45ad815916aa291427184fd09e6184c77089770f8228ac65a888b081207641e780f5054600140fb41ab90ba216c19d815916b20a7c5b0803116aa3e8c42c8d3316a20d6c5af8bf703561c544098b57138e1e6c552863509c635bc4d541ab90b221741ad8b5f17ee0a7c5b0855900620cec5ac885b16aa0dc40d5833501d2197c1c3c8770b650dc67058a3883572174018829f16c20d6c5af855908ee21645fb8ed10ec20cec0d58a3d20363eb452587ef0572290407a41ab90ba00c414f8b6106b62d7c2ac847708fe21645fb8ed10676216c51282331f5a292c07a879d1dd60a940d54233846608441038d470c4201c472480be86b72174400833b90ba0a7c4558b60866b1d843f58644853f00c4442885d10b62d547d18859104e3cec7078b590bda0a7c59a85f7199e08544018b57033a387c7bc85c300923cfc6d582bd05620cce0428d6b05532174217917107890a7e018885d10b62d547d18885104e3cec7078b590bda1fec42c831d053e2d5c0ce8e1f1ef2) (q (ReplayFast.packedGroup 6 0x29e0538354828307340848140849711943a18e58828f1a244b78ca50a6e1854484814682d7092c12682e305ca3ac2054c0a902d6051a2a0c29f00f914fe0c381d48a7b0d544a6812686b726ac63b8d530b3e117c1ad453796da0b4c059452d846a14f2031c06303950dae29b807b22b1018e031891485bb0c241b58c2a83d70b740f5452597d621b2228c4510dfd147649880b2860b031c0678304846340bc6bf8a270c2225c206fc0df0461144e0fa832e895712ac72241658cde38bc32e909502ca0a52274c66f1c5e197414284e8849f093c4cc88150f3909d6026839f1e4616f2139c4a70ade137a041c04d0732144c038808308de09cc11a81051cad09ce13982b304e9144e23c856909c106be2a38d470d4e06bc0a0451187323a12277c7711cd5134e3fe80b2831f063c3f444c580fa2484117413b839a367c09d44c392fe01f2260c4091969122624484ea885b3f1c21644bf810a16ca25ac8912486303a257c66f0fc211e48c0449b978619ec33f8d4d176d12264c880b288d7039c5b443d988fe0f6222ec06b12d91126134813a888f1d9462a416982d210f221fc0e9211a01c220fc1ad0e0910763b18f4688271fec209889a810f326c04343e381d2080a001c2130726000c83a43d98fba1c1a1e9cfa106710ee628a8886810f021c5ed42df807624fa034c7b50f6600ba009c01700d20b7c66540058772004c42d8eb519ca00121b6c5490c2d0dae1b6894e81930324486425f86d605d44a8825e8773001420a83b9002622743fd88ab14190c1605b802e854f119462e86ed054e0c121dcc85b0026217442c8bdc876301ec01740979e06287c03840018002025a00ac0151089011e0008015008d0026000801500110ebe00a845c874f000400a8a4e874b000400a85128747000400a89568743005400085408737000400a8a488723005400085e88713000400a8640870f00540008778870b000400a899286e30054532436f800200546cd435b8002005436e4345800200548074067800200540334335800200542964325802a00041924081800200540404333802a00042884169800200540b44305802a3a7a179c001002a3112177c00107a50af6000882e8553005463342a5802a301207fc01501fd0a8600080151d910a7e000843e84cb00540008c7c84bf000400a82648493000400a82ee8467000400a8856842f00542bf420b802a00043aa41f7800200547ab41e7802a000447741d98002005450841b1802a000480341ab802a00046904175802a00040ba419f800240820cec001002a412a0ccc015207d050e000801513fd04be00080150c3104960008590822f00540008edc822b005451b411180023b8a081c0011e5d03be00a80011ddd03ae00a8f5c81bf000446240c98002230a061c001118102de00088b88167000400a8c0080fb000400a88e880f7005400088e480ef000400a88c880c7000400a88de80ab000400a807c80a700540314049802a2372018c01511b500be00a88d88027216c42c801310ba00c40ce8e1f1ef217b402490f51ad6056c01784d1057a0aec15883c500a63cfc05d81b103d9014e7bc84d305c6467c8d2867b0a4900be42d8859002600c47bc819d009243d42f68e1f005e0154455805280ab060479f8ccf0fde02ea029c0491936216c42c801300623de422b819d114e217426284d322da06644d6812f223624f41508d3700a62e12024c85b10b2004c0188e1f0182229c00288ab009201dc059893d061201ec02a80f506d61a4c1e88f3c80f7012401888ab10b2216c0ce923b002617b47bc88a70a561fcc15e807b10461e54173915124f901ee01888ab10b2229c024885b00263de429587f3056e0af403b80b31c3e17b40ce885d17ea28d403d8ec5190630dc33d8e788167216c42c80130bda3de42fb83a1016614ac388907081670e8442d8859002617b42fb88ab033a48ec70f88a705e6368404284f9040a44c483a8d67080901de01888ab10b2216c0ce923b002617b47bc8e1f00ee17dc05982f31b42021427c80710412359c78440b38a5601c415e82bb139d01de02480311156216442d819d2476004c7bc8e1f114e24f41ec80f50e7a005c146910300aa14ac03882bd022245444cf82e71529015642c885b033a48ec009873d002e0a344558e1f114e0bcc6d0916720de1e7427c8af105f2359c05d4049806222ac42c885b033a48ec0098f791c3e217406f85c308fe02dc024812514960be43ce882320de03d41ec8aac8063216c42c8013000a21740188d330be2040c03b80b30186015407580c90c5e16bc2d9846f01d202140388e77050a08240a1911c8193216442d8031016600140098d33074617c40818077018603ac42e8055156238540648b9f160e20b40778cea8193216442d8031016600140098d33074617c40818077018603ac0648b0b0d0233ac74b80ef8fea06ac07a40c9800a03e442c885b002600c469980b3074617c40818077018603ac42e80551562385420a8ce71f7633ac1ac87f5129e06ac646824880ab216c42c8013006217c408180770166030c3b983a11166015472d901b0d5639dc182921f041e10141578345107a30642d684b480ab216c42c8013006217c4059810300ee030c459885d0b5e16cc23780e9010a01c473b825f1e1203d43fa8054818719748bd89d311cd) (ReplayFast.packedGroup 6 0x62e40a8e3910c22d1203ac0750e3d05fe316823c81af08d41b3407582fe22a41b488151d7205fc3ae8b4110c63c9c03a861501ae062a03ac86300e9062e7258b4681af1f2c02687710d5a3e4c45b820708e242545fe8105112e035c0c5813880eb01d46a8417f905e05fc2fc85e70be62d040d78b3c82ff20540bf8b3710a2103c11e8ca11e5906be7ba8b3a82ff05fc4178eb9009a1dc440a836906da2d044318b3d035e3c9c7ba8d3b196a2cec3fa8433086e365434d89d904790db60bf88151d721dc458c804d06d2218c0a085791d0e0db459e8f670e76127c2a88837081232842b2823c90a305fc40a8eb90ee22c6402683691aa219ec4318075028215e47438f6709c2127c2a58def11d63584243484597da21a241bc81506d23ac4082813f01b6381a1b6c8151d720e3c57e875d06d238e459c804d0bf220dc0a0836d1ecd20de3b8876b127905fe40a886302fe377441b417f8eba05fc38f4837967a413c11e471f97de2d220bfcb47071e2bf43ae8eb9102a0da4431883722163b6c0268e870af217e484184e10d2e152c2a9873b0e3e1894366817f00e211ec5c74837967a38245a0482f969a0e0c39e482d8d5621aa411c0e90ce118661348618800b00147a74411800a10422c6c0050b1920560028a728e8300143a04813800a445a24dc00509350b7e00282de8077001401d4015800a0052400c005240501ce00280728fe700147bf47e9800a499a3f3c00515211f160028c428f6f001460d47af800a32423d1c0051869158600285608d67001435945c1800a17023ccc0051ad11e5e0029290843b001410e461d800a18723c5c00523051dfe0028ece8efb00148ba4779800a361a3bbc0052339090e00282428eeb001455a43ab800a0eaa3b9c00516611dbe0028bc28ecf001445a4761800a2f6a1d4c00507511d560028b628e9f00145ef473d800a2f8a392c005170d180e00286028e3300145d44601800a180238ac00517311c460028b4a8dcb001458a46dd800a219236dc0050ef91b6600287748d7f00145e646b5800a1dda355c00517c9190e6a582d300f5171e2c08643111636545138a210392070c4d08ce3194a167c2e38f5119ca0b4c07f469d9a6a2ef234dcb4d0c6a2d0230ac86d1a6a0e0c5a1446587d61192285c7c1218a362c4e5850b0d5d02be75d8589016202bc4b989770c291a4e60f88688cfb35245a84079800a01e2338c5b30b6e176482a464f8ee22c5a1f0c771009a17e48414375800a0f841ba8b62808300145d48b87169601045e64641800a4412310c00517c62f6c6268bcc89b715cc26d40598f3a01643cd461981ae02fa212c07714010d96146842506c9185e436861187063762305c005115d0c461888ff28c0b1ca468745ff892a16246b2455583d2312228ec51d04f515262aa85490d9902064c480808bfb39cc03845f5990a14da07ac0f516ed17c6717829c8a9f41bc3d0879d085e153c68d45cd879e42542218509038e00ba101c5b7040611fc37e917a845f3ac466487c90b9a1e6c02c83c683bf00144584151822a0c3c0a840ab845e077c0058d14814f02ac05345ed801e3c346e445e9872a003c7868dba8ba7225c1e282871c5d174618780c2898717cc14e449d898612720b2c67102c913a63e884e9041a45ec23f8f808b9b3e8423f8705067e16da2e1c5d7199d169e03685ef01ca16e46fc84828b1b0d1c1a1821324790a7614e85a687cf0a7425f4389872e388a1bec6bf109d094e1f383890612094a0a8c58d13690166146828700b2005c2798cc502a108f61be823c8a0f1f0401840978cca01bc04b8deb0b5d10c664a84be86fb00145db837d071a2c921bec37d08622ebc0028bb7071e2c246d486ca886300145db84310e4e2ec44bd800506ee2eda218c00510d22eda13ac5f304ea12e21bec005176e0e0c59f42cf859e1312195c6ef06562222161c39f0ed63092149c93905ed08f6002886d176d06ee3a88cc303761f243e885cc83771d442e882c308fa31e43a88e6f0be617c48738d990e0607bc66187db0fd6174c43081bb05263ad411e83c71fc20df4218423d830a060411e437d98460df42e142938ea2330c873886105861fac2e9847d18f2349c6cc8a53147a263c33d8cbd05262e2c44f44319aba2d920ddc751198621843f585a90586349c23e8c791cde17cc8738d9914a61c0c20485e9047a39242518a1d08622e6c28381bb131d10c62188cc50bd917a632f8b9c8ba706344e2823c85871d4473785f30be2439c23e87031986174c2d487eb058608340f485e90bdb17b42db89c51fcd17b676282f9079517a67d68fe0858721843a88cc30ba61fac73785f30be211f476c80e90b6e271416145d38ea2174673785f121ce22d22e6ce6f0be2439c45645c390da3acc5a58cc116ed16f63d0879d1f8e153c56c45ad9022213a0dcc1b91865169e2d785b308f239240384599840616ac38245918d9e32e416884c48aff16cc2d780e508fe1da21cdc30d061e2514833896f07360cda2b7c47f13c1104653d85c0845b08b420883528ad300145ea455f8ec611f42f585790ab21384108804e8ab317ac7818f428a8b038c62b4489a12a3ddc6f386ac88cb071c6ca43558832008a172d02700cd0b8e20a8388844f2db4642807a81ef1a243678c5f191625bc08b82271d5e03dc30984970911))) (q (ReplayFast.packedGroup 6 0x146e0845708a601a41ce83eb144e399c4d081710b45114e40483a2888b145406a87150b061d543b08c6f0f4a23840028783032e0994388440b88a63e52188c67b0c4d057e07a87550ec2102c179815f102a1c443aa80f508161d8415485610e7a1b84008896704a71cf43aa8c6f02ea008c4a28252855322a442c415f90b223ac07a87610f4a057c1888ef305510c463aa80f508160c0e179876082bf1d5407a840b0ec2057c179cfed0e9d057e07a876102be0aa63aa840b111d057e1098373041a08543aa80f50816035438a88590d521d8463788a90e7a1ed43d983d706220aa439288b700e2059c06e80311226217c38c8581060603cc07c815f017e399c31c815285531d8406a871501ea00ec109821510b222a4188873d07ae1ecc3da83730ee608343aa8c6f0552036445a840b0b020c0c07980fd017e051471d895d12b626844a88ce31e22259c110903505e50c4639e87a51b820dcc3aa840b18de11d442f80710e32059c2c08069060603f4456430386221e0c60642a9896e1e946e0845710b2084c454873d06e61dcc10a80f501aa1c543aa876118de1b9402282a9088a11d442f80710e32059c2c080f9018a01a418886df016d0aa645486e51b820dcc3aa80f5081600ec240917711ce030429e80f9116903563aa88590ec231bc3d2859311d21c9447788fd11521cf4482831d060616a43a68ef3032e2374322876d041a1dcc1b9808502ce029404d858d21860aa438c8fa10dca23cc07c80f50076011406a840b0a790c0e48288fd11de23a4392875510b21e942b48907007633643b9890b042a083478192490dca0c0c38c85d71e7e12fa485ccd90ef20fc41f98eaa920f24143d288ef11fa23a42b487250eaa33643b983730e6e08a42b487550ec21e5c0028c40920b1d8442c88ef11fa22a439e8711102a1d541848c6f0f4a10541c381ef12073bcc44748fd8ec223e63a788f58f2e3fb2477c8eb10b123a642c88e911d7158445487a691d3216420e875d0f121cf2303c3d101e917fe40987250bfe1c62294c6131f3a1ac20c2d0e908ee177487490850a52181c8e48185041a1862473c343068e084c1d548199a5a1c621b6c753103208ec17e8721109e0db437f45438ece047c3b28e250a8605540ae84510dfe0c1429486228a871d94313817f0cc6198422885051ab201c42a187bd85fe1ef2472c8df11c7218c470c7971139237e4098e4a8a3b0b2c28e48dd88ee1bfa45cc753148d21663b0876f10b222e246dc1d9004523661a18341072e155242bc8570ec1234e2b785e8858720541618372919b008c464c85f0ad1231e6e0888e918b204c461ce9701e91eb643080048f571eb43d5802e9183329432148bf89c6188a3c2c96f0f0922e60118cb50ad222d642f87188aab0f2c19c85549167022c2aa805691630fd483f8c9f072e0d0c1a383931f7922be0118760915b067444e48ab90be204a28bc6990a2e005a453c581106d2296431881290fb03d4207887d111d228607a8899881e22463b0888f804615a243ec0f5081e1dbc42f887b996a1c6243cc623232608f2267ceed1c3249c4313449b8cba225c2db85b3099e03d4207849a90ef21843aa44cf9dda147c7c28eb70c4e45ec26781831c41126e24d889e90eb204c42e886b90c2219e3cb889e90cb1c443aa8815198d21763b08e090ad1216e2f98caa90b31e5c431876f0ec21c6442bce0910a321842b4483790c61c62417c3f51cd120166bb876e8763392c2b441c3838e070c1d847df90c21e5a3eac8610f151ea66a0876e892f125c22f888e8e8f1d1c597874b17091e9e3b0874f0f4e1afa3aec7610f521d3a34dc515205d157e03d83708ab31b5c2998804883b107434d8b22883b157c2ac87df08391c5e03a886c8d471bfc382876b149513662c1900b14750dce5f5875506e61dca168c1cf0cae1b32003c71705a2131400380fe80b717e402684d91e2e15cc2b68107212a346a023c05b008d0d6e344835a82331cac08c44658c921192350c06f144501666df805884eb026413a467580d62baa303c6070ce919de30386768ce7181c339401b8c0e006a00ec6070039140e303850282c7181c0b1462b8c0e1a8a11ec62b0479188e311823c8c4f189c11e469fa44208f20aec15d0479054e0a9823c8c37186c11e44fb89f608f232dc65b0479197e32f823c8cc7198c11e461f8c3e08f20a7c14f047905560aa823c82b7056c11e465d8cba08f227ac4f504791986330823c8d331a8411e46978d3208f234ac6970479196634a823c8caf196411e46558cae08f2329c65504791466329823c89ff13fc11e45178d3e08f2278c4f104791406280823c89f313e411e40478a2e011a285c6470a150d6e2c4835a84bf105412f4119801604620f9c7f903e5020e2f98082885b0b9c21640c58b0e0312133c58904cd034e2f580d2860b1d945fe42039622080a013c0270609000e3b18002812b146404a41318262135a277c39509dd0d161cf8f1c805700ac1a247398bf2323a26ec06f09b917b61ca85ec84e71d5c139471f8726312a34dc5f319d909de3a882768c5b18c461645db8bb61d3a312c66f1e1d179e3ea8a8a8acb1ce43aa44c98eba15a2219cce10ec10db622784c8840f3ae43b94075870601d20c5c625047901d640a838f15fa062c59c886100ea1d720d7c8631029) (q (ReplayFast.packedGroup 6 0x12fe7c285b684df09b4137877100a112468588084890313e43d0447582aa1164752815c88b314043cd4421884217921f2c3e516de188a170c2e1002e1a5c311445389fe19d418344518ffe134a1a6c81b069910be217879a88871e6c151842f89f201c21f2c8dd1c4a0b621e0c4910b9503ee07e80fb00290efe18489b5127e243c7a08a0513aa27cc4188d4f181a1bbc3d8879111f63f340fa83848657275c646832a8763053c31343a3809a1dac2b685f91d0a151c72f434d89fe1e6a183c1e9060313fc174c6950c450b9e66780e501350aa627c8622848b1fd47ad41a582aa08f20a5c8610ac903561c086e4809f1e9442c80d5009e1e9c3ae873d034a1c54333889710c2052c4318569010e1d8433387190046103c89a904f01ea19ec84a83f90c46189c27884f502b60f040ae83e5002d052e3d2885901aa013c3d3875d0e7a069438a876110c2199c44b83cf010e218c38c874f0ee60bd42b4873118de1e2439286db1b1e052c4f580230dca234420b84190716110c651807b038a1eaa0d2c0d5009e1d843a781a5048a0aa435982e701e90aa63d2885901aa013c3d3875d0e7a1d843a784530e3216040d28245103e15a43fb86d706960aa432a889705ce03d484a844507ee1c4411f8725069a1cbc65180b19b02278c0118c8901621a4463b8417061a0c3c64c8459002908fe23d85730a5e13d435183cd02b6057400b8a67047e0c1c17442e78ad21fdc6e642a9809e1d843a784530e3209142b487f7209d09ee1bf8710834b013c0438453034a1e9c3ae873d10b209ec2b687190552413c32a42a981ea1e9444b909508f60f7c82784f084f7013c133c0871b9906963d280d5009e1d7442c873d08a61d3c1a588610349088e32a8622834b1c643928531011a16042c987610ad21b5c3fb834d092a1cbc4f48df512ea19ec55280b10caa046c44b8601219a373436680f50ad64252058c7f70dae1cbc24a8df5069a27a44ba85c9034a2be4058878701fd013e06a8863048a013c33d806987621d82027c2450ec21e9442c804f08ea22a439e87b30f6a15a400282e70ee6373411180690e29088e07a8719083a1c9424a873704f6099a034c7730e321cf43d987b50ad21b5c63782a900d2095c39240698ee6373438c85690dae15e43b18223091612640988471004603d439e87b518de105c20c807b00d20c0482781d705b1088e63785690e7a1ed43d9871905521c6c11183a300450aa64f28f3305510e8e20c84170e7a1ed436b8c6f060201a4799807a8603106439e839d209e226c514868f13e6188c28e86f885cf1e946e680f50eca1c64712827d08a2413c311427d8e32413c16c42678dae1c4c011826713c610244f783c504fa188a16cc15d0c4d09ee07a86d718de1c4c01189e313ca105c20c89ef1e66413c15480b30c46189c38a893109c6060c3c9827b03ae057427a882516fd0b1616c82e706f9091643080d4811f05e410b404f90b222a406a886101aa2164002804f0a32218c150404f90b21d8406a82450ad21b0c363804f0e4a1cf43d987b50a6231bc38a82a919c6023c41b827f8d124442047cc6f0ec20914298873d0f6a1ecc2b48715055227944d0862f000a1fa42b080d510b21aa432981e9011e09fc43187231b1e1c62047c73d18de1c4444d889d082e10640f3807b1f1e01a2027c7610ad21b5c002873d0f661ed42b08859048a15c4298862f01aa1aa463787a5083a1d8c38a87e905522684027865303d209fc388889b113a102420c8e07011e105c0f385111a061b92047c531011e31bc3d28a89142e079c03d884f0b0201a42a980cf1302135a13fc62f042a218c38191990e32115c06085810b45013e31787e90e2a1d8c298808f04fe160c4b882c500060c04427855309be135c027847b072b0e541df42c58e7a37343888cf9061e0c3444d889d14521a3420b89f30a3a005427387928553289c46d427f80de01ac33b4245885e114c23a82a90e7a1c6438a862f01aa21643b083a30ca607a41228cf9111624ac38883cf01ea085435991990682298c7f1424581aa1d8439e83a3048a1a3c3488581144e28844d0827f01ea1fa43c18005058a1d343b6871084ff31bc3598fe302b6005c160827f00f6346c0348fa11f1e1c42122ce9701ea1acc7f1815b002e09fc17d889b0fea001412282e887471604637868909020fac03482d307451206344904f11161e14510447585521582229c86301a910be06a88590a32218c3d682a1a09e1c620f4c6530cae01c20afd1a113f9035642c88eb0eaa057c40a87970ec2035438a88590dc207a439e88a905e507a6388830918de1ed43d9821d02ea0b8c03389451e221a9406782a082bf10bc3cb815f10b21e9422285610e7a1d740f486530cae114c03841e983d21e9442c815f085e111439e875d0ac21e5c7d084810f2e147c23a823d02ba083477988908903231c3b041e98f4a21640af842f088a1cf43ae8561090207a41e28057079603b4009815502ba01c427a857708ea14ba0f4c4810f4a21640af842f088a1cf43ae8561097e3bcc6e081e90aaa14f60aa8f1f02b912fe3cb889089031e9442c815f085e111439e875d0ac21e5c229c761042a240a222c6551cc110be3b088f9088a0aa439e42ab85560bec2174445888a035438a86390ec21d7428a858318de1e943cb837311c2) (ReplayFast.packedGroup 6 0x12a20c6d09509ae3f9444b406b9d8a01ac0c683f7159a17c2035c7c71baa01ac2f841219d8a074200fc8a90cce02bc24e87970242044c2eb82830b5e007c79f847f09523ddc3e884af09a5007e2d780c1015e1d3c3728c6f0752205400f8897079e06344328ac516da329c4a1848312ce15dc716401f8d7e1c443aa8051102a415400f821b10be15a436c82dd05ae1dca090c0af0e221d54184874f0dca1c943338719157a03e44a7895312aa2544650894312b626244ba896907823fb43b081211eee1f441e782951b3a03d2090c0af0e221d54184874f0e4a31bc40a87c50d7e09841e7843d066208640908463098d098605787110cce1f1c235826101ea03041e88864895f0abc3d08ead0a0512a642f8cfe893b02bc3bd449b9d8a12fa235c1a502aa3e1486e8626883f06340c181d10b6d0ba631381d121b90a56333856121290a0e33381130cb23b14313426d847a06d4775879a817b103c05e4267a3a609aa10cc43b087a07042b54181830216ca101d04f113619fc5cf41d1847a3bb431341c985060a5402b801a83531d9c6578896830321e426785ae828f051c5d28ba714862daa0a3c68919423a5c8f68c7f16e9022e00f8fd3003a022c7388056827313ec174412b8f8a21ca07bc85f105902be057813910d902be0d481d1015e0fd4007889501ee22a443187190e9e21842b4880309f221e428840f781ea103c3b7886310f502be0e8812b015e199c2f585f70f8d02be0d48e690dca1dbc0e481d10f0231bc3b387cb0302225c35f862f0cba38bc33f8c2110c21dcc2b486cf0e56218c38c85891b8a1ac44e689c919c603dc0578d4100be051a095c1a903a204e409587670cce225c3e38f770fb21f5c074834706860e4c10c801f1e4904ae3928e690dca22a43e5876f112e0724317865d1c5e19fc61086b10ee6273402289010256350444f80c101ea102450741d183a2199c3b781a91c5e0fec73486e5039230843b98b110fe61afc3b0865d0c5e013c09c867f040612dc13387190b1237143588529139a139c2728ce31cc63934169849c84cf0744333865d0ede217c3b08e4d0ad1080e372876f0e4a01143a186b1139a37fc480812b018236ca0e8c1a903a2080c41780f51152099a101c1a903a21b94101826d07ea0f8e13380f485e7107c2db426d84da0bca1daca4301e90bce04387e90d7e021c3b0874f09520bcc3b986791fda0cfe502840913de257c83f42f38726345c91f82050686124414888b3003a134213ac43100e109b6043874f009e17ec3c487730e4a1d246ab8a07125233740f783e3214d080e45481d183a2039c71987190ede215c0d441d18ece1dbc0e8820307ea003c07a8625081e21ea101c1810352225c3f18caf01d20d1c1a1839304323ef400f86710e32204c74b80f5079641fc0aa81db881232820e8c76103a20fd443e41d183a2180c44b89fb195d07460c081a9112e1f8c65780e910460d1c1a1801f206506a61018bc103a6080c33381a90bd60f9c0e883fb07fa034a0e8c7c701d20d1c1a18205075506a60e982030f2e199c0ed81a904c203a43e38c0f07ea003c0d681d10e32328427c887883a3175c2d784311f0a1e6c42f8d671f8e07442a442618cce044c38c8ca11f9616dc35d8f850c45080e3b381db83a61d5445487cb0ede080c0ed80e70ede3984719881901e9080e3cb81d311521dbc3e5875502721b940ed87551cc245ec44b803b01ea0f3c7a5896712b60ed453c814509f208f20e9c7610eaa105417988a903a5076e53c865c83a71d543b781d319ce1c620e9c755082a23343b041a9962206a47bb87d1040613a41fa800f035a166421841a98ec223e40c0c7db162245ec101889700da01bc19f8eaa82db0e3c586413984ea218c09c41639dd6407209cc36904ea060409c8afb08d6074c0b1886103b612dc03681d5063a164c57d8251071e2c3469a908682c719bc02886030c3a10c423f8235040a1c7c136886110921b6209cc1d30cde11ac036827506d23054073882f1cd243b40b682050b6e147c2398105017e06a409c826106ce46f48ab81630d4e188a0b6c1d30cde039c24d81810ade05b4434449b88f216c2235cbc103020e3c0c088a91626074c036806f01a635ec58141d3830209d41b4800f1cd20d0c1a080e900e2083c57d418184ea060446986e507161dcc51f82130bf603a4754800e830309d40e981810ee60e2c3728c1501ce39a42f982b9001e38bc6bc418183a609d41b48d171c5e2184431846b0e3203a4069807103021d9c3f084af110613e4450446b868616dc23c800e83a709d441b827506d211ac0c0d04f1942102420780f507ea0f1c1a183410302074c43087c7000911ae2dd83690cba11ac07480e70dca0e2c3b9849b11521d3c26880f510f2103c7f687610f8e13e400744d181d219741fa8847088a1244038852308e64374311449b81ce1974301861d1f0a21e411e884709a23982235c65d0b760da41a185b30b6e0fd40078f850a5608f431181b50d761d9c77b879b09350566409837702b109d61ba837317823a0c13a846b0cea1d544098ce48ceb0ddc33e8b5a88d70dd4235837287831a3c1e045cb800a3a542b44577879e425421d843d0a1215ae0e282488ac31444762823d0c4e147c86e45118b6616dc35d851f0c45135e3f684d380e238bc2d9818d112d))))) (q (q (q (ReplayFast.packedGroup 6 0x2d420bcc74f02f21c8c3a3886d0bb60e0c62a8b4882f321a43a740b180ae02c404483b4816321bc3a7405780ae02c43b0874f02c7218c47a40b180ae21a442f89be80af058c3b0874f0e4a23d402b872f10a1015e0b1874f0ec223d40b1874f0e4a1c6400f87150ec2160465187f900ae1c441a588610ad21b5c0588d8e82c721a44df8057022721843bd41079926224c0ee405780ae041c38c8087209e02bc68c8c9e820f015c00f886907ea1c8c3a389bf14260d14109819707123f4a057c3a9088901ae2a5818a80af007c3e288690f8a1afc02787610e4a1fcc38c874f0e2a1ebc0f28087194616046a7877f13ba275c45d869102f2233c50282bc808305ec1cb8fd2803f010402b801f1b6e1d9a02bc107003e1dbc03580f51a8202bc083871100d603d41e8830b003e010402b87670fa219740898f771c5a0bcc23b88c502c6218c3b9840f02cb1704470894f0fea256c85a41638fa21d9418286ad1c4a054c09b86270af6430428b406b803e015c083876f02c6078400f81070ede015c0b1867f00821d9c3e880af0e32328420481650405015e083805701ea226442f810700d6015e083801f00821d9c02b87610ad21dbc39287db1c9a007c02081070ad2086c3b080af0e22150c3b98737187e06a210dc8df0ec106060a2831082cb1fd41218e8b07ee42541fc8eab1cf61d9452e4121861a174202bc0410e9a1f6c46e8f8d0b5206ec0578861212a225c717816511720acc156885f14ba015c71880ed1735044e3a687db11ba3e342d481bb0cba225c3b482b9083e060c2698c531022189c2e780a30e41037e29980de8083044c00f81070ede048410d80410242041c08980f5081e453c32e8e8d08de17642d981810c4a189c4b080bb1042053c6e6828504890486083811300d703d400f806a8227010400f81070ede044c31290950242058c3b3867f0f96090e44f84090ba504860208113003e041c3b781e10241075667281a990c61d52090c5d9015e19740d481208227007c08380411026044c0b1862b003e1d9c3e580af113e3a2c20487970ba639d484a83f9112a130c2f884790aea075418185b682433a3409085b2835317cc42d85b3212a03940d441dd82aa0f1a0b1c65d0ece1f2c44b8135212901060b1804103ba041c00f876f0437218c33f8e8e83bb010443180af008219740ee867b02c61274461418d831a1dba0b1c163003e041c3b7804103c3218c0c64163803e0104057865d03ba1a6428b81630cf6041c44d889f0fbe00120b1c65d051a1d9c0b187cb09f2425a0eec2610c4e188c2ee849a8083010400f8107118901ae4098e96808301040898e2f003e041c38c876f098239d2020c06b003e02bc08987cb112e0f3c84a83f9026a1c5c39287110e321afc3b788130b12077406085b708ae3e14070856904aa32d402086cf1e6618142ff89ab0832105c0f084c506523d8a0eec7190b12007c409876f015e1c44392818d069621842b48255196a1b3c79986050bfe26ac20c841703c213144a1837f1abd063653c8754828f13dc3cd413589f208f4099c47502b63baa089c01f020e1c6443a876e820f02bc38b40978eb208dc390406b8ece007e454801f10c6199c00f80970bd602bc3c48fcb0b5e11bc035811301ea1ddc38c840f0266039406d804d0732034c11a8107244d04ce7628ca10622227a089c0af003e025c03586670bd616bc2378fcb0f12044c07280db01a604cc43087c7181e0a140d685bd03d904ce04b86670bd6007c057806b028e0602089c0af003e21845bd406b8cce17ac2d7846f08f23f2c3c49095112e01ac08980e501b621840c684d703ba072415d82b70ada1a5431186cd081604d409984df12c61ad2035c5af08f201ac762818c812f02bc121801f012e03d43a7812b9b9a1fec42840978e321d3c333809710c215a4095880305d1025e38c874f0e4a199c35f80970bde2e242d780e510c2115c2b487fb1a6e1e940278803112e424c10d9094812f1c643a780971006214204bc667052a0b7444b842b012d090e044801f0cce0f6c2f784a5171215fc2d780db01ca1bdc37d8243199e07b4157889687b702bc30b412b8bde04aa174c667052a3ddc44b82e90753055464941dd912e077468d43318b6e3e1411e4303912e0fe484a8ec50b560f6c0df83df09e6005c21381bc85bb199c14a846b0f8d025e04b806f0a5616dc7628acd1cb9025e03882b10796346c02b8ec51e4a007409c401f91520b7404b801f0bde199c5c4811301ca1f1c06982af1c0a3d6a16ec49d11f9044e42d84b5212d025e454801f015e199c08987970606025c07a82dd0e3238cc07287c7181e0ffc157925e85bb044c00f87970606025c16e80af0cce3ddc71687d1094a17bc5c484d301b60a14702879c85bb17bc3338b890b5e3e146508878812f17bc3338df905ba1c6471986330256039406d809709050b762f78667025617bc3338df90b4e1f1c60790951942086a16bcfed0ec10a3e7c287a085071964130cf990c45025e1478096843713e4288907901b5044e00f85ef0cce044c057881510e215fa095c5af0afe11fc37b9096822702bc40a812a803f22a400f85eb015e205433386c10eaa1e5c3a7821b0e32044c254806b01ea3b94464421b8e220c2437285eb0cce2b244a789431fda1d847e580c100d6181c19842199c06) (ReplayFast.packedGroup 6 0x12a02bc20f0cd9012e02d805701ea373402b871900b6012a044c95100761d544b890510daa03ea025c03d0e9e1fec2b487f501ea103c0238ca10caa012c3ea871101122184081c37510720dca025c74f0ffe1ff46e2807b122201f446b80f508a2103c3fd801f0e2a160435f8c6f007a011c25b86a910a21d540a5814112ca1dd4415844102e60bbc02581cb08ce03140818b7882831d3c3ff87fd1b8a01ec07a840f1942195422887fb0ad21fd400f87150b0231bc02384b70d52050412882f50eee02240f881670f4a052c4ce8a03040640dc6e9414b8eaa00ec07a8c11135224fc82880fb8da603ea0a0c0f5081e1604637814113aa26744b289190b0240d41b882ef00c2119c37685a10dea1b5408180c703fd05063aa803b057a24fa094c86117fd0226607821b00de45ea02dc0570e3204a40448711003e1c542c086bf0e9e31bc01e8047209e062c35585690d9e05441b483810f160dfc37287730bf201340a0805b0a621a3c75784990d66005c4f48eff12ea171202dc047007a413c1b4878b03161aac32a801f0296278c65d8cb70916087c02d84030446069434a8c0f2501052e80c904f0f021e1c0a541518f0231bc827818b0ad21b3c80c904f0b021e1c651807b00fa052c4f18a050a6a048449f899d12823c04146414b8166264403e86cf0b02275c1a789b502a2048422f88ed0dda143c27640898252007c044803c8253015c38c874f007a1fec2b4818b0ad202ae3ef8ca0811713e4297405790d221b402b86aa8113022444e8409082a39d4094866d055d02261fa8655088a1f1c3ec815503ca0ce421a8695002d00f601e808b107602243f4408b807a0f8c434886d00af0ddc0a5405590c210ca020c30d098900f601e885f0d56010443481630ec101063a7808910be00f601e801f0082013c1de838310da013a020c3ad0082386c35580890ec21d3c38a86bf0e321c440f987610b021d3c04383bf0ad2104c637904f20321e1c059805500fa2644491805713c61edc26280ab12fa27c202bc9d7136a396422f8120808307240208d6d19e22d0a020cb491d2221845b0403d803e015c124804f0ec21d3c04386bf0e3215a401e87730082413c22240418856022c020403d9fda0cfc01e4041885601045769135209e0772020c3f505761a841a0839f0081092602b80898d5621a202bc0891cc2111433680570ec21d3c63f871880af015c1fa820f10c22fa44364089811207263a787df05ad022e1fa866d0caa2ba40e4808b01b20102044c0470112090e43085248407265c121408987ea2184360875f073e462402683411b1a155415d80d91042128c23684da80af1d0443440478112015c023820304921c643a785690ff6238a10bc3f5042d09263a785690ff6200c0bd87e88407217c02b80470112007c3ef87190fa21d3c04788530ea61ddc3b982f5194207c607a8655016245ec1e7848104f229d443b408f994205ea023c01f01121c543a7872518de015c3e287a30d7e011c0f884090f2e1064207841701ea39d43368203055e1c4442f85690ff609243fd8583011e3604242868b0c76157a047c6cf061a0c3c1b78cbb13c6275c63b808e84931b3c70b8c590926123c186830f002907c604481f10ad233a43a742179cc219b4143854e83e3217c023c0890d7e007c38a87a30f8a1d3c39280570e32160402384090f2e103c07a8e750cda0abc38888610ad21fec3678e9513c604764eb8c77136a023e1458c5c808f007c04487150e4a1c642c086bf0f461d3c63786a9110a011c2b487fb19423a5469f89e30f761ee463b8d53011e1682023c0890e323284044801f00ae1d3c38a87c50f461afc38c82b301ea092438881f10faa04743dc87bb003e1c5438c82b301ea1c441e8830b0b0231bc35488851fd6011c06782171e69047600f87150e320acc07a8711061616047a087d5008f007c39287150e320acc07a871107a20c2c2c08feb019e218436986d501ea1c441e88ca318de1d5440a811d057a0b6c4ea899d130602dc6a98047075d092638c82b301ea09241fe83fb24b2086a124c655003e1c943a787150f8a1e8c35f871905661aa444280b10f8e1e940b382b710c203d43b98fcf05ea1604651803b0eaa0dcc6e68f410daa1b4c6ae80fb0d223dbc228894f12a626dc6c48ddb0492194215bc86104a2160465180f500761d547a086d5057a27544b28f1303de0adc1a483751a390af636986d501ea30446e2878700fa03ec4908ed71b690ade128831d03fe24646068dc508a10ace650818b8caa062a124c55d0a3620d20c5c18b0dc6092410d86970d2a0fe40aa8cfc855f0fd44588f0d0f8d062e40e881b03c2062a14ac1bf002d0a361b882bc83c31a5c00b408983c2015c04487d11af621a443687230e8e0e0c7e28b3884c3054c31342498caa062c37181e48317207440d801702b6062c27c8795212d090e1b88242848b160c31b42438ac6092441a421b981e10ba101c65903cb195411184f90a02425403882d902aa37520f0c057003e07840448da910a5078602b8bf310da0e341c78383165e2c4c5a483f50bda19ac3ad417b8fa2114c32a80b105c213e484a4179884a203a02bc0570ec22e0c6bd8bd88163195444b405780ae02c40bc87f902f61fa20eec67b044505ee058817910d21c8c3a3874510da0e0c1bb8b3918aa)) (q (ReplayFast.packedGroup 6 0x1d600f808700aa1f2c007807300de006c5a78fad0eca1ab4047820106da027a037c7cb01261d8c55c84f9234245ec4e880fa801f01bc007801b114a01bc0438055001e041c461400f80de1e5c007889e80e7021c02a87cb0252015404387cb026601d40399167195101ce84a83c9050e03ec44b400f80de1d540078711061220543cb86bf003e1c5400d876f18de015404388270cf6204c342868700e6217c2b486cf00ea03d420883d1017225744b483b308763734166829907420a4a03ac7cb026642541e18104801f01bc3cb808700aa01d41b48373001e227c039c67b00e5003e3e5800f22f6198c6e4407580de1e5c44f806f010e015405880f50d7e01d42b486cf00760c743aa8797003e1c5400d876f18de1f2c3c0867b0d0a1a1c039917b0c5e198c0388297017225744b489cd01ee364c367807b016623c44848931005e119c79a85870332052471383bb129e31b44eb8c770de603bc12c86b6817325444b881991c4d01be037861500de021c02a80b90f9621b41c6838f1a6a2ca458685ed0cc213e4136812a80df1c5c04380550172041c3e5886110da0e341c78b2b161e17b403784f910d21c8c5d5804d0e3e3b4a095c6610f9601cc8bd40af9722218405741078f9604cc08381298cc204d2083c1bf212a0f1c1e58427050e005c03884ff0cc60692082c0730c4e03ee331807081ef071c1ea843c81731c5c03a884a81631f2c09983f51cc20f2c3318661227d01d604380550f96006c408834d202a11643ce84f9001e45ec331861b0c3e086c2218285055a0a042148347002e036405c853f0379015e6a080f480ab015c02a8761003621842b4886311bd015e0e9805580ae02c402a801f01f60414434886d00ea1c8c1c680f718aa2cb207bc67f01ed041600d805500ae21a4436872300ea0e3462a8b2681f721a4391886d1a8601d41c68b04817b18c433f8c870bea2db448480a913961ac421b886c8153160c63b80a88163006c05e80fb0162218c90040fb817a311a058c05701621c5a05ec05710c61c5c02b88610162006c05e82668163021c02a87db01623984330839501e32bec436405780ae0154047c86d17e21b0416191b080af015438b80870fb6065c2924055803601543b080570ad20014472405780aa21ac02a801b1155015602b808f0036007c02a8bbb172203ec5e4405581e234d4436805517a103c600f808f00ae03c404880fb90da03de31885831136227c5b68e97100e10dc29b86b1121227344e589a1015326c42cf80a90bc1024600d809118b503c60788be680af03dc047884b1a8621a402b8c1f01f61c9c7258bc881f7021c58785ed0fc21984730826a81ef04a40478861010e3524698886d10d22fc43608b5116360da403a8723009a245c6c68e8f20c60fd4148866110420d0a078cbf110fd02464308c12811f02440478863109502be69a8b928123217c047c0910d02006c5d0808f1a6a44a2048c01b17761a7442f801b17761a74047c01b10da21840ac408780361d9a039c661055101b63e8879d0f36292c8d08f8080cb2fc42b2405b8956005a00dc8a90035015e43686150991012e34b8246808f377c5a1403d86d220547e18372806b056c34b8626803b0ddc5a8873f16b5006e00e886300361d3c02d85690ff6238200dc01b10c6007200dc01b003a217c0258035234e20545568bfb0e3900d602588150036011c01e801d006a217c3e885df0ed6389403986ad0dfe38b444a81ad08e21da40c4805700ca2fec5be4065969233545894057809a1122025c047007a006c01a80930e461dac7d440358036086400e401b803a00f402380350fa2012c10b80571f8e006c4318828803703c40bd801b1eee39d4336401ba12a0fe423d80650036132a01ac01d10c6011c00e85df007a016c0368815006a0dca036c06d00b620ec5fd8da5113901ce44b8de70e0101b602d883b1081016e42f801c806b0fd400f876b0962084c4738397193e0f2c19c80ed195202444cc801704e206dc2ea84cd14ce3f4c383401d80b6007443080350e9e03dc07a4035808e00f402d801d010e01cc430803510c21f441b4808f15f617a4036866b0ae611ec517852f137613dc0828367085a1ae2039c3e310c200d4430808f15f617a43f2847b00e621a2047c76b16e50076043803d008e00743e880f1042e081c75c827a803b016c01e8047003a1d3c38c8861103e15a4401808e803b021c02d803d10c2007401ac383108900761b483f501620d0c1a08afb01c6155410688b3006a0074057408780b621b43a78087025603d207bd25b0ad1021e43687190e9e00f4043817b0096200c2b4408790da1c6402d803d008e021c430881f209e023a078c7d10ed638fc24440b187ea17ea047c8610caa33fc20481071cc202c41fb90950ae611ec11f84f10a5d016e01e804700b620541ba84b106e5016e436874f0e321e5c3aa805b1fda1d84650803d0fa2011c32a80b10116003c3bb876b0ed2060c6798626811715cc23d808a80b71e5c01e808f11f9015e3e886e30f3a19b435180f11eed012e01e87d1042e011c3a88d450d5a11ec84a84891496153a01ec04b10c600f43cb874f009622743fd88c8807b012c431805b06ee00f4025836901ee011c40a83730206217c6078b5d0ff623541fa8e6100ae0d0207bc04b00b6218c2ed405b81ee) (q (ReplayFast.packedGroup 6 0x1bc3be4027801e009c0ef402d801e1dbc39e88130b8e1c62015c00f0e7a3d4c379402780e61afc03785690d9e1c54388802b0e4a1ebc394802d004e20544538f2a804f003c2b487290d9e1cf463786a9104e00cc2c38585004e014c0fa80c300aa07f4058864b009101561f7864d1349014e63a8c5c804f003c41386a918de1cf401985810e3216142c387290b2e218c3aa8aa1019a033c3e187c10062009c47b81a70456253c1ab835303460402019c7290d9e04742428093127e3d047ee898513c6192c4ea87c3018e2dc462e81f500a500b639486cf0e2a00b442a832106463202016c00f0e521b3c38a8855023a278c5b889850e7a31bc413802d117616843e187c1134207da016c00f061e0c3442a87290d9e1c5439e8c6f0d52033c19483271c22419c3258a2708d2014a015c06f00e615a438a87110d7e00b440a802b114e20541b487150e2200cc00786cf127e288439e872b0ee601547ee86e71811015606080cd0dca17e4026802110c604fc245871901e63192019c00f0e7a1c54367893f128228844ea871100663f7410e8e93111100ce00786cf0e7a0cb4378859b19f100ae00785790ad21b3c38a873d10aa0c2c186830f06420c8c18f80f500661c8c395877300561f0c69c845707021b942fc88630e72193a015c00f0ad21cac3b985790d9e1cf4637802b0f4a013c3e086e710c6168438c89a11e660e0451381d90dca097467c889f0bf2008432781330c5e19ec035402b80aa289c446864d005634e202acdff13421bcc02a859e8067003c18f832306420c3c18688550d9e1c5439e8c81006600ac3e18f53041500ce00788550646027439e402d801e01bc03986bf0ad21b3c38a87110e7a017c01687c307da07f4197894712822514618893f144e1bcc2ca888c805b017c039806f0d7e1c54016800f0ad21b3c38a87110e7a31bc019807b0122019c0d44091801e160c2dd873d0d52165c67c8863144e1d543cb8951084608b41d3407b801e1c4439e893f1442250410e88890dd20cba019c00f0e7a15a43678c6f0e321e642c08f33127e267401981f680bf003c039806f0ad21afc38a802d0e561dcc39185790d9e1c4439e805f0f860fb40fe8469144e37fc4a286f3066e115c06686e50bf2394202fc0730e220c243aa806f0ad21afc38a802d0e561c8c431800f18de1cf435f871500be15a438c8f3300f5017e186885500be043432680cf012202a203dc00f061e0c3442a87730d7e1c5439e8c6f005601ec2d089a1144e07dc3258cf880f7003c38c83090eaa21542bc87150e7a31bc06080cd0dca17e402680210c9e0e6409f84e10916127c07984870b92142467181f6805b15a435f807b005902c62c38111005600bc2d289db225500b600787110e7a02c4007873d0d9e032438880b918de087405e85870b0a012406181a703ea278c197802d128a07da064c64b0a1902f636789b5127e25c44f189d5144205d4016912b03b102e61f7864d019e4132048c3ef0c9a02442cf40b18f8602be1f681fd1c7901ee35f871100f61c4418481a8815332fc0d5409d821a193467d409387de19340678c7a8123269c4d0894b144e0cdc375888c80f7003c38c85810ad21b3c39e8c6f1e6602444d589e30f7e356c03d80930f3224fc51389d508d20434895802e812716043678c6f06120c341878115002a17242c8845f01fe07ec7068c988123275c63b8c8d034e26d4234810d061e00ac36485a080a7014c017899b016e159c22d848f0979023e0aa8e770265021e32c85df0af201d63668c510c4d01ce678806f008f011c434406f90be003c08987150e32160438886bf0e7a31bc43088150eaa0c243cb833502ea09941c389a112fa1b4c0fe8033004d01b600787550e7a31bc3cb839080c3188c28082d880af218436040558c9a00aa00fc6230c4e028404e401b87562362007c01f0036021c02a800f00de023c3b7871500ae1afc33f8d4101ea1f2c44d889f0fea1024036807280af1c443b78c6f0f02209c0488057075a18c42c1867f16da0b4c44f807512ce272c78c86b10d5e190c21c836b00c209144ce8263086e173203acc771e6e01d2048c6310b0619fc316899d134631dc61889cb16da0b4c78c86b10ab6050c0e186cf0e5207f462e408f80de1c5a03acc770b06167422f834f019202a2039c0591b9501b645b8e7b0eca01b2037c00f00e6006c3b78057001e007c03987150b06006c3b786310cfe01bc1fa8263133a27242cf880501823c2c372407390da0e34037800f00aa1e0404388270036007c0398075164e334c04840759a8218c433f858316da321c169889b017a10dc0bc853b0a5101ce5908cd3015d01be007801b031a1dec007801b031a021c02a806f19a61492037c00f003601cc03787a910da0ddc6a08b5880e71dec0c6406f801e006c0c68b4f010e01543e58e6107ea003c00d801f10da0da41b9837517d20d0c0c782050ce60364290814701c2093c41f8add00bb2eac434400f80aa021c00d801f001e0174083806f00ea3eb403980f480eb218c08387cb0eca389442986ad0dfe22dc09b821108e20c1427f866302a6225c08282f9007e1a9a039c01f010e0154007805d020e01bc38b405d80aa003c04387cb0036007c039806f00ea1c443aa80f500ba1d9471288530d5a1bfc45b821108e20c140a9884d0209) (ReplayFast.packedGroup 6 0x17e413b82d10d9a1fac32981e91fc6109c07285ad0a0a05fa031c0290e9a205c0318101002e02a432b81e90fd60bec362884e8153205c3a6801710c202bc42f80b9015205540d28fd50e422e6c0f583cc81531d343f5837d058a0bec16a80a9078904063a685710d2a02e422e81e881cb0ad415540b98c4e188c0aa815e815f205c42f874d015e005c11d836d1a221fac7ea8657034902be3a685710d2a02bc3de81e8815f1d341f2862702aa1faa031c81700521d342bc85f904ee018c45b845d015e07a403882d1034a1a5428240638bf215e43a688610042013425384e1002e08ec1b682fd0dfa1f9a014c5a90a3217bc01485b31de634f40728e00803f030c020801f01720eb443680bd18de1c442b4871500c61c642c0825f0eaa037c3b0804f000a1b5c6048a2714521e644f9830d05123714799889d0a3a09e42048297078a0f340aa80a881bf1f24047845310661acc00b8fe303d200d2031c86d017a08742b487110172030c35480410b76196406f8761009e001436b8c0901fe28a44b389f30336227444d878f082e018a07fcc8d13de221c3c7862f117d03ee2bc83e081bf1f2404786590c4e195c0f48443050e1fd419d40b9803e030c354886d0e2215a438a805501e9018e29c81e680ab02f4008896707ba0c2c63780b90466103c6e6819b087a329c406806280971f243878f92803f030c020841d10da02f438885690e4a0874025801f00d61c643b0804f000a125436b8889144e28b44a289e511a21c6c12b819b113a3ccc29986a5082a1312025c0bd043a010420e87250ad21c4463785190d5203d4058830b081e00441c3833512ce26140f780c120a6066c6e685b3058e0e9c00285ef092a1f2402a8a77009502fe39a8733163d01ae07d801f8a32107443185d72002196400f80bf0c46037c17380a10fde01ac2ea40fb816e1b7200fc51910c6175c32c801e81e700a40708d3c80ab1d9428c87c91f26038446e847f060a39240a980550b6503863b28e2481bf1fac0c38842817f14642eb86591a7a007a025c7c90ee6107439285190dca3e2c22b85b70e0a3b14525804b0c4d00b60168714815f08045258ef8815b31dc31c8d03001101b611482e280cf197c03840538cbe196c0384041808221b40618711017a009c10e886118de02f435f882701fe03d43aa8797061202fc0ba804f0fe625c44a4889f0b7e22d2020c86d0ad2010438880bd18de014c3aa879705c61c3444e40538186009c43680410d7e15a439487250bd61cac38880bd00ce0874036804f0ec200140778c09189e289c5168dff128a2344029819b1136008c29c851d061a144a036c0bd043a1c443b985eb00ce03d42b486cf18de218c05b87190b121a2402481050dca02bc604889f144e105c20c894519c625f479081151cc5019e41380bd18de0f7407f4041818e21b405e821d01861aa438886bf18de009c2c9882701fe03d40208709015a1d543cb806d06120b8c0338175070e37fc4a881f5014e02fc02787610fe61bb4192826512ce112c06f40bf98de02f403380c110220a8c42f90c30e320ccc37240ad90c2010643687110d7e02f463785690d9e02b438c80410eaa1e5c184825f02ea162c4a889e51d5e0a92020c86d18de02f435f8711043a209c07f80f3015a1c642b486cf01ea030c01380b70d12162402480410ee607ec6de83510f82040431f80930be901064368719004e030c63780bd0d7e1c4410e882701fe03d407980b70b121a241a585690d9e094407d8040809303d405e862f1e06222c44d87cf050e289c51087f5101620343cf897112de138c187812f113d0106128886d0e32009c0618c6f017a1afc388821d104e03fc07a80f3016e1624344834b0ad21b3c02480bf015e010205fcc09113e289c2048dff01c2422437640af8af202dc3d280af011a109c0dc80e10b7211bc23c850320f2055c05f40af8ee215e43d28eeb1b7e213c17f829c8093009c061886d18de02f435f8711043a209c07f80f501e602dc2b486cf020a1c9403a87a51cee302405781670092289a03ac02700ea109c08481cd027a033c0da8059107a1b3203aceeb00ea005c3cd81071f0a3b2a083c2a30bf904162bc8771009a193c041854715a904064458db1144e0e6c51040fb8bd6010679987251b8a12546fb8ba31aca203402040b78a3202da079c86d0ad202f410e80c30d521c4435f8c6f004e164c0278761000a03cc0578e3d064a313c07781f512ce278c2ac80fa816f00d40478301052902b64368569017a1afc388821d104e030c0138863017a31bc3aa879700da0c2421082e300ce097c1c3822b015a07f4080858f024a02dc49d82f720a6259c64688891caa1f0401741018bae146417240ff861600442078967113e414c44e838703360e8416381fb03fa0a4a07dc3851c9501266ff8d2f0dde1bb402481f508b604940908970801f003c12940f7801e0612079c00f0c8103be007862081c3003c5d940cf801e2bc2066c00f0809031e007860a8187003c0ef40bd801e1cf2058c00f080102a60078406813b003c3f840938f86141a048c5190c4501ee32d87cd026901d6775836480e70bf41be406f8a3201d2035c12d06bd017e408879d0eae15e442781611b2d01560c986bd0c4d014e14b81fd14c23c0c7ac80c121121bca019c0db0b71009e00780270e2e)))) (q (q (ReplayFast.packedGroup 6 0x39c00741098682003a083c04703fd04161a1800e81a3011c068410187e2003a07ec33d001d03ee10a800e81c7084c0074085840a003a036c393001d00de1cf800e803b00dc00e808510d2090c036401181c607a46e080110a7a0742079c00f0bc6039c87482e708fe155a071c00f0f921fac1f9815501c6309c7e94085810a003a01bc00f006e007406d84b10a49039600780db0ec612c42f3816b01c222dc03786291dd601c40a6861881c3003c3e488330bce3c5206ec763013a037406fc1e9002103760078763116e1db47d0807102aa038c613829081b7003c45b839481ab003c28c9248803b007406a8524804f023c01380118022003a06ac01d10c21a4a069c7a500be1452008c08f0021009e01383ca817f003c07385f3097216d432f865b08de01c48cc820902ba137200ec0d310d202fc00e40d38186003c04884ef1095007600e886c802308f400884f907a5033e32c8622817f21845d5409b801e081429640999be6003a01bc037018d020e39690c8806f003c4368369006e020c5f58c9d10da020c01b80c317d60dd433a8091801e1d6441c80911cee026a041c861006f21b41b4803717d6020c425405d8132003a01bc0c300ba003c43680bf15f60da434988690e4601b439a876d0af217e445b8b1d00e200dc0e78191205a1b32060c67b05a102fe1c68b2a8177003c0738e69182a0ae4861400793ce001a02ec86d06d2017405c88690e4e020c0b6405d801e030c436836909de020c02e40b9871e2c3a05bc00f013217ac1f385f7046a081406982ff04dd02c634a81e080df1d8c7234049809201ba056cc8d1f6d028e00789d1087e019c2db409f8e9a027440882011df23e4c051809f10be12b439040a9801e11643cd84f90f3a02a403880cd050a02ec1a340a988b2053c90b8152803320443ac834d0f361e7422c8fd5012e006411d80a3002e0bfc34f85ad0d8a189a052c07103d2054c188409d8eda003a04dc00f0af217e4258839f009a245c270852b0139024600785790eae17e41cf804d0042363413984a30116036409d408d83d216b417f8811069a1e6c04584f9076201c2037c00f0af21d5c2f585190bee012c92485af01a608241d5806f08f21de48388697056a34aa045c817217e005a024c00f0af21d5c2f580990a3201bc2fb804b0d2e01240698237102e07b417f82b106f9021610987650a8a378a041d0f1001d01d620690aa808319642dd86a911aa3a3c65387f5101a11643ce879b03ce13e427f8195002e42bc14081e904c201c201fcc55001d007e00785790ec61f240208f930bce1c042388071041a0374183803f002e058400f403980722cba036c0bf17021d2c5954059801e1464048850109f2048c79287cf1e120212025c00f0bd60f9a024c00f041e08147818274808f0c74007c00f018d010632987d3011500ce33d80fe804f0a1c0f44011806a0c0400b400f801e2054430800f008e1c4406a8041008e1c642b48711017a030c007881506960dfc10e8773004e026c392849500661c542c08f3300221d8402786d71812289c67189e50f3235d438d830d059e008a008c7150e4a1d9400889ab04fe037c025401198de02f44138011015a037c07a4033806602a428c80f280671d943e488dd01c21c0406d82112185009e0238711001e0dfc3b980410e3215a463780bd01861aa440a80270d7e164c03687250e5200cc3b085cb064a278a019c0470ad2010438c800f102a030c388837f0ee6009c0368725092a1afc39486cf0bde02f410e834b006603d405b85890d12012466680750f4a3024195889f144e278c20b841912fa131465c40338bde103c0088e971942278c33d86910d1e146404885911f0a14040eb8032808f003c308805900822d14061800f102a3ae4023809b2215011e02c804680db17bc07d8771010619a408240598706003a020c1af001d007e3e48eeb109d003e00f8041001e21b438c80558f2e328200fc861003d010642f801f801e030c020801f10da02f43888569043a02a43e480550e321a242c480590e2a18e482788cb0fea28843cd896f21a9016663780bd0e221c642c4825f0eaa1a243e4821d075a1074392806d00b21b945528f33194226ac20b894313623c84827812f0fea3d5202cc4270bde0734084813d019e370c02c406d8e32107439285890d121f2441983ad011a3bac00b8f031b7e1e6c29884e309fa1534052827d154a328440689ab136204ba02ac56918de02f402a87150b06097c0d4405598de02f42eb88630eaa01b417280550ee502a62b48c6f017a1d8402780050dae302451489f3051205dc3c78b6d1c96008c16584e70c1201f4090860e81371d8c2bc85f901f6008402683990aa6220439d8071039e0e8a046ceeb054501563328669060900a643185c0803f003c06186a9008221b405e8c6f0e2215a407a830b00220f744b380b100aa103c74b8b6d1b9a1c546508335070e436421d8d1d000a1c6406081ef02e20bac1d0802f0f92026c15f863d04f23782007c0c30082007c43680bd18de1c44007885f00521c64372833310ed003e43687110082007c05e80f50022259c4a783dd0e121b84413885f0e3221843aa841b1ede389c07e88d5001e329c299817880c708ec2be40298e9a00a4031869702b6023401a817f0cae057a046c1cd02b61a5c046874d0af2) (q (ReplayFast.packedGroup 6 0x89c017405d81e202f41a886cf08320764059807d144e28b4018897f134227944b883eb038a032c0be8d83016a0464088405981e202f420c86390b0607640598a271442024c4d0896f0196168c3098d830129011e00e80c3000e218c3aa8ceb0fea001415180468087007402080c30042001c2b4804310c61e5c4578129008d010e00e86e50d7e1b3c38a88630eaa0dd43cb8ce50d1a1a2c2f280bd01e218e4026858300fa02cc0498043214501361bd80bc808f175c78181430b5e39dc038851f20f2019201bc01d0ad21d841aa801d017a001402787610ad21afc3678037077204245138a290d0a37fc4f980b315821e3c4c88c96806f02f407886490c8e00c405986851c95008600e80bd000e15a435f80c300421dcc39583510da200dc38a804110c61d54675880b017a03c431c85830d9e0324672868d00fa02cc018839d00870a7c5134041803a030c00388630f2e010201bc01d01ce059c43190c30cca1d54080813b024233ac7de854f0009008600e80c3000e15a4128805d10c61d543cb8041008e1a343458037004222ba01bc01d017a1c5435f86cf0e4a1ebc394842100fa02cc48d803724de428a01bc0f1017a1f0c049839d07d6289c26c8dff0626041c62e4021806e01742f185790ee20084026812d09c2010c2508e770806036409f4047803a0752020c01d0ad2009c4574007803a03d420780410e32328400e8041000e1dcc06180f5021a1afc02380590e29010600e80bd000e1dcc02086e5071615a436880c30d5203d420783d70b76218c3aa85c100f2253c4a88c8d12b625a44958e3b00ea18341d34041803a001c3b980c30d5203d435f811b0082218c38c80bb0e2a3614023c0bd01e2007438c85810ad21cac36780c90da203d40868781008e1fa474b892b10161a445138a29144201dc3cc89a9132a0c6408a801509da117c2264047803a02f407885690e561b3c06487190da20d4432680311d2e1a4434780b2808302f400e85690ee61b4420783d70eaa0dcc2e08ceb129e2544405895b12d205a471d4007803a03d42b486bf0d9e043c38a80070dca01fc3aa80411bf61c62020c01d017a001c03f83750eaa03d42b486bf021e1b9402380c30d52103c1eb85bb1d1e1084020862f0fd2399c40581c103cd010600e80bd0cb21d5407a810d081e15a431381451afe1e94020407f803a02f42b486bf021e001c0238715018603d408688630e323a5c33d80ad0f5e0144300926300da0c0431186270a02314403f835f015208e400b40ad803a15e43b880ad03d21fa43e782ff1aa902b63b8857900da0c0431186270a020e5c03f80a9002e430473b8183020902a603681b301ae1a7a023c0bd003a1c5407a83d70d9e136431c858314760c6418b87e91d2e289c405880d0d1a268452b8014800f007405e80f1021e1c5406180f5081e0f5c2b486bf0d9e02a438c8581000e00ec16f88010f322884348868f12ba40bc1ce83b311aa024c16680b2800f007405e85810236094435f86cf0696051c3928729092a03247998e970d22001c18b8591008e02b44f14007803a1afc367890f000e3192023c01d01e21afc39486cf008e336c2c840a9803a02f4087871501861aa407a810d07ae15a435f86cf0b76218c2f187550076136432c813508423a3c054862f0fd224ac4058a2103ce25640d08e3a8153007405e865910c61d542f180f50602033c31380a10a0205142ea82691afe042c04287a51dd602a209ac5790ee2008402684e1089e100c4f68622821f007407a840f021e04d409bcca10e3104d600e80f1017a043c07a80c300ba1b9420783d70ad21afc36788630eaa00ec1ba84211d1e08c4346868b0166024c31f81c51ccd043e00e80f5021a030c02cce970cf6496402c40878a32175c043410d803a2262084c01d00d103c600e8c6e817b007405e40578fea043a01fcdc50339007600e8057007d02e619c83c71952189a01fc03f003a03c201fc0b9021221a4391803e81d303a43f58140817321b4434801d02da1c9c05c4109803a1b02081c65b09ea188a07bc5d70286170a071c0e30eca04341ec87eb01d20482079c0270185026643183ab02d604bc06185d70286052404c80fb0b85037e08185b6804f037c08080268137325c3c740338066392a043c0870505020e03d808f02260f2c1e38fbd023a0d74084406582be05640388287051d0186036809b02a2041403080e902e210d4038847309ee3a7422a86a7009612ca01cc0f301ed007643487230072007409a8524803b00e4434801d00c900e64308869003a1aac4df815b010600e2081c65b0cbe048407d807080a704dc029833081b341e406c400f8206003a00dc01b001d05ce517800e82e312440074167a1da003a07bc0f7001d058e117800e82c3334c007415f8862003a0adc4b1001d05661f3800e82af1634007415393a2003a009c013001d0546610800e808f011c15340038006003a0a7c447001d053626a800e8297179c0074149972a003a0a3c4ef001d036606c800e828717dc00741418c8a003a09eca13001d010e021800e82772ba4007413789ba003a09ac6cb001d04ce293800e825f18a4007412d9072003a095cc39001d04a61b1800e824b211c0074123941e003a090d199001d04763bc800e82273e840074111808e0c6a086ccd9001d03a6074800e81cf) (ReplayFast.packedGroup 6 0x23846538dc505e2202402180b28043007405e87f301ea00ec805869a803f007400180910bf215e4013805f01ea39dc0608e96802b007407880bd00161c543aa8379008a03143a18581104e03d401d841b24aa42444a78953033e275c63b8989132e0b2425d400b803a002c001874d013a030c07b8719002a001402a40158016000c3a6809d01863c0c2d4807101d2001400a841f02ad0056001800b03760036079809e8017007400287970016001c09b400b817a0074061800d00161b9435f8003004e218404387610eaa0dd43cb871901f201243928051003e1dcc1d580450e8604ac47f894f130a26ac0938359044212341e08dc5014e089400a401f800621840248519006a205c010801f010a025c1208fd50aa2188a00fc01d0f2e007c0ae80b88043000c3ac85190272005c17e823b00c609c468880fd089e16da00fc113113e19ec08182d8801b007405e80f100161b9435f859301ea030c35483d7081e00143aa80070e3234a44a78c8d12b640bc71b892b1c7632843e0816f01d5002e00e80c301aa00143aa8009800e22f438c400790be000a002c861000700742b480070006002c00287150186003438c868900d2007405e80f10d52209c0b08773003e1c9439b827f092a328479989ab135e106420b80810011007e0b087630af203843fa904e801b007401580bd003a030c00180050e2a18e42c1800b000e1f240b0883310c609343cb812f003e00346eb879a801b007405e85690ee61c9439b875504520dcc38a80a123421c140f7800d0dca0eac022825b124e24940998c111851003600685e30baa042c02d8268803f001c00587c910c6058406187630af222dc037814b01ca044c03883ab0299001600e8003003e0014150801d000e000c00f80051b9e1dbc00580e301ee040407d88630239007e00e800b000e000c00f87190d12030c6e1801d0e320a8c78181db02c5007e005800701c61f2400180390131002e00e80bd0006001c07a800b0e2a18e4086892b1d2e058451386890ee6254401487188017007407a8dcd003a03d4001840f026e0074002800702c21fd407a80030016175c07b814301f6218c066811c801700743d44003803a02f40038569104e008438c801f00621c542c080f30ec2013c00286d700161aa401680030e4a1254799814f0ee61cdc12b90a10046278c4f48691082e31dc646898b036211841ce888907d20092016c01d11c1000e00e80070042007c01880f30ec2013c00285690dae002c00180db005a3464019c113078e05541cb812300e100b62bc87630fba194c23d806f02e604c474c82d8801700743b7802d079e002a018c01d017a007c0108719000e15a40718773006200dc3b0804f0dae010439282570066278a020c76308fa03a406f403781e6007a018c01d000e007c002806b0185007e00e80f524b202f400e80f50062043400387c907ae0084016879b08b21b7427c801f23423a5c0a98173014900c600e80f51b9a02f400e80f101ea103c1eb80210e32001c2b487f5000a1f240b0879d0f3643dc3b9827909f21c940518737092a115c06180d50a321b947c589851306256c08b8181076d008600e802101e600ae00288e28043007407a810d017a007407a840f07ae001c3e4816110c61dcc01d81648017007405e87151a4a2274514840913e63642003c01d017a15a435f86cf000e0eb4010871900561a24018871502121e0401b87730e560d4436880c9190a02f4078801d0c721c6434485890ad233946e28ca10bea01f40ec8991144e28843cc896f0bc2184c05a84eb0016044201bc01d00421c64015904f003a02f435f80210e3200ac34480310e2a18e408487810b1215a4367880b101a00dc3728dc506b6125c03b8e63132a1c2c06484eb19423b843e18058806f02f400e80210e3200ac34485690d7e00c438a86391ac61c94061814710cd00c600e80210e3200ac34480070ad2042400e8719209e007441386bf006e1c640188f0302020a1c0ed83c4806f007401b86be806302f40258e3710162034018888711160fac0234031817a03c431f863d00620102025c01d0e321a245138ce31d16012c5528724808300740208718808f007405e80f10e32024c020cdc5016500de05e87190d121dbc23288a3017a162479986350d12142c01b90c51356272c12a868306d6403201bc0bd01e21f0c1d2802f11822722015c01d0ad2008401b800701e61d8400287191b8a3ccc0158041016500ae00e80bd0e2a3ccc02787610d7e1b3c4c8802b00860ee45138a29134227cc04d8d52808702f4078864b0c9a00c2015c0bd003a013c3b086bf0d9e38dc1f48a2901de27cc14d878f1c9634140154041882e008a01bc0bd003a001c01087190ad21afc02080430ee6020c39583510da21d8401b876f023e02f400e8519000a013c3b085690d9e03fc31389e318a2172c6e88724808700740108719000e15a435f8043004e14643b0800511c2007405e806d016e1c943948e950256278a021c01d000e008438c876f1026339c3aa806d024a042403d806700f6044c0304041803a035407380bf0ede014c047885c8043007405e80f1000e0eb42b486bf0d9e16ec01086e50082010c3b9872b06a21b441c580470e2a18e4064805d082a013202ec0f1017a1b3c39585830c723214064838b0da20d4402e804d809a))) (q (ReplayFast.packedGroup 4 0x9c3b0801f005700743cb8755144e254467183590b92015c4704025803a1c5400fc025003d00a605e836124a9008600e80bd018615e400187570f4a23bc069834d011616b434b82ff0119007e05e80f11c6e0e740f1802e8003007405e80c30d7e002c38a80030e12209c08d80070e32160400087af000a1d543cb801f0f022044013801901ea1dcc1b9802104f21e743d28d7f1d2e37340d0868f059a05e2010c0bd003a03d41eb803b0eaa29d41d982ed12ba329c044401f803a02f43cb87550e2a160435f87610fe6005c325864d003e38dc51389a112e2168418a802511e2034200fc0f10051006600e80bd0eaa1c640018709104e1e0401380f500760f5c00c87a51afe40bc74b8dcd03422884347817912b20b341d94019804e000c4088759003201cc0584001817a00740058715000e1c642c080c30d7e000c04880d3000a1d543cb801f0ec21fcc0108001002f007405e80f10fe61d8438a85810d7e0ee444e8ce5144e202440386910a81000600e80bd06e61dcc2bc80030eae002c38a87190b0218bc325864d005600d422b845f0262129c00b82c1003a03c405e87970eaa329c6e2802500fa00bc000900b1c6d00ae00e80bd01e21c6438a864b0c9a008c37981f9005300bc012c01d007e2382011c01d017a1e5c38c89df11a2) (q (ReplayFast.packedGroup 3 0xc0068000801302f400e800100061d3404e80c303d2002c38a80070e32160445b8071000a1d5400780090dca03e400a804f0056222481783cf01ea05540198035052203b400940158186000400187c902c2017a004c01d0002000c3a6809d116e01c406185790bf20374168902d01e9000600e80050eaa002400e86bf00161c5406180010dca001c38c80050eaa1e5c1ba80f9003e1c943d780150ec2013c00b80190ee6008c1254019803a002c38a858100061d640158024802b007439287190d52009c00c80150ee5007e00e80070e32000437280050eaa03e41ba800b00061c542c080c30d7e1d5c010802901ea) (ReplayFast.packedGroup 2 0x18e007400180070e3202ac00e80bd00161c5400387190b02030c00080030e9a02740f48009027a00143aa800d009e003c0088035007a1b9405780f9003600ac6d1400f803a02f4006804f0ec200143cb800b0e2a001c38c858101ea00ec1eb902f1b9a289c510897112b21e341d9400d8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463722 : (runProg 6 (evenMask 217) (s2463722,get4 s2463722 0) p2463722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h63 h122 h123 h128 h188 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463722 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z2817 63),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z868,Z3825,Z868,Z868⟩,(R Z1529 u96 96),Z2273⟩,⟨⟨(R u71 Z302 71),(R u128 Z3096 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z3946,Z1034,Z1034⟩,Z1741,(R u63 Z2388 63)⟩,⟨⟨Z496,Z3434,Z496,Z496⟩,⟨(R Z1210 u96 96),Z4018,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1895,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u70 Z664 70),Z3651,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 Z1387 32),Z4107,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u57 Z2067 57),Z2700⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2854 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3873,Z900,Z900⟩,(R u63 Z1552 63),Z2317⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1071 6),Z3964,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1774,Z2421⟩,⟨⟨Z538,Z3501,Z538,Z538⟩,⟨Z1271,Z4037,Z1271,Z1271⟩,(R u70 Z1940 70),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z701 7),Z3710,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1416,Z4125,Z1416,Z1416⟩,(R (R Z2141 u44 44) u58 58),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u128 Z2896 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z937,Z3907,Z937,Z937⟩,(R (R u32 Z1612 32) u64 64),Z2340⟩,⟨⟨Z421,Z3321,Z421,Z421⟩,⟨Z1110,Z3982,Z1110,Z1110⟩,Z1822,(R u128 Z2471 128)⟩,⟨⟨Z578,Z3563,Z578,Z578⟩,⟨(R (R Z1317 u89 89) u122 122),Z4055,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2662⟩,⟨⟨(R u32 Z745 32),Z3746,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1462,Z4143,Z1462,Z1462⟩,Z2188,Z2770⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u123 (R u121 Z3040 121) 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z980,Z3926,Z980,Z980⟩,Z1704,Z2363⟩,⟨⟨Z457,Z3378,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4000,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1851,Z2541⟩,⟨⟨(R Z628 u69 69),Z3596,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u123 Z1358 123),Z4073,(R u123 Z1358 123),(R u123 Z1358 123)⟩,Z2028,Z2684⟩,⟨⟨(R u1 Z806 1),Z3784,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1491,Z4163,Z1491,Z1491⟩,Z2255,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 Z2821 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3829,Z876,Z876⟩,Z1534,Z2278⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3950,Z1041,Z1041⟩,Z1745,(R u63 Z2394 63)⟩,⟨⟨Z506,Z3443,Z506,Z506⟩,⟨(R u57 Z1220 57),Z4023,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1905,Z2594⟩,⟨⟨(R u70 Z673 70),Z3656,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1391,Z4111,Z1391,Z1391⟩,(R u57 Z2076 57),Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2863,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3877,Z907,Z907⟩,(R (R Z1582 u96 96) u127 127),(R Z2326 u125 125)⟩,⟨⟨(R u1 Z373 1),(R u128 Z3304 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z3968,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1780,Z2435⟩,⟨⟨(R Z552 u44 44),Z3510,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1277,Z4041,Z1277,Z1277⟩,(R u70 Z1949 70),Z2650⟩,⟨⟨(R u71 Z714 71),Z3716,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1424 u96 96),Z4129,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2156,Z2755⟩⟩,⟨⟨⟨Z163,(R u128 Z2903 128),Z163,Z163⟩,⟨Z947,Z3911,Z947,Z947⟩,(R u1 Z1647 1),Z2345⟩,⟨⟨Z433,Z3328,Z433,Z433⟩,⟨(R u7 Z1122 7),Z3986,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1826,(R u128 Z2480 128)⟩,⟨⟨(R Z602 u5 5),Z3569,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1321 u122 122),Z4059,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1994 71),Z2666⟩,⟨⟨(R u32 Z758 32),Z3758,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨(R Z1478 u125 125),Z4148,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2194 u44 44) u59 59),Z2780⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z993,Z3930,Z993,Z993⟩,Z1715,Z2368⟩,⟨⟨Z466,Z3385,Z466,Z466⟩,⟨Z1158,Z4004,Z1158,Z1158⟩,(R Z1874 u5 5),Z2554⟩,⟨⟨(R u6 Z635 6),Z3616,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1375,Z4079,Z1375,Z1375⟩,Z2038,Z2688⟩,⟨⟨(R u65 Z824 65),Z3791,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1496 32),Z2259,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3837,Z884,Z884⟩,(R u32 Z1539 32),Z2289⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 Z3198 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3956,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,(R u63 Z2401 63)⟩,⟨⟨Z521,Z3469,Z521,Z521⟩,⟨(R u57 Z1229 57),Z4027,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1918 6),Z2607⟩,⟨⟨(R u70 Z679 70),Z3663,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1395,Z4116,Z1395,Z1395⟩,(R u57 Z2083 57),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2881 u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,Z3895,Z921,Z921⟩,(R Z1586 u127 127),Z2330⟩,⟨⟨(R u1 Z382 1),(R u128 (R (R Z3313 u96 96) u127 127) 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z3972,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1796,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z556,Z3519,Z556,Z556⟩,⟨(R Z1292 u58 58),Z4045,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1958,Z2654⟩,⟨⟨(R u71 Z723 71),Z3722,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1440,Z4134,Z1440,Z1440⟩,(R Z2165 u105 105),Z2760⟩⟩,⟨⟨⟨Z189,(R u57 Z2926 57),Z189,Z189⟩,⟨Z951,Z3917,Z951,Z951⟩,(R u65 Z1673 65),Z2353⟩,⟨⟨Z442,Z3339,Z442,Z442⟩,⟨(R u7 Z1129 7),Z3992,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,(R u57 Z2493 57)⟩,⟨⟨Z612,Z3575,Z612,Z612⟩,⟨Z1339,Z4065,Z1339,Z1339⟩,(R u71 Z2002 71),Z2676⟩,⟨⟨(R Z786 u96 96),Z3762,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨(R u32 Z1482 32),Z4153,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R u123 Z2202 123),Z2784⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z3934,Z1000,Z1000⟩,Z1722,Z2374⟩,⟨⟨Z473,Z3412,Z473,Z473⟩,⟨(R u32 Z1174 32),Z4008,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1880,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3621,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1379,Z4084,Z1379,Z1379⟩,Z2045,Z2692⟩,⟨⟨Z847,Z3805,Z847,Z847⟩,Z1512,Z2263,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2839,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3854,Z894,Z894⟩,(R u63 (R u32 Z1544 32) 63),(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u63 Z3231 63),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z3960,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1763,Z2412⟩,⟨⟨Z526,Z3489,Z526,Z526⟩,⟨(R u57 Z1235 57),Z4032,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3690,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1409,Z4120,Z1409,Z1409⟩,Z2126,Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u128 Z2890 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z3902,Z929,Z929⟩,(R u32 Z1595 32),Z2335⟩,⟨⟨(R u65 Z396 65),Z3317,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z3976,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,(R u128 Z2464 128)⟩,⟨⟨Z574,Z3545,Z574,Z574⟩,⟨Z1306,Z4051,Z1306,Z1306⟩,(R u7 Z1973 7),Z2658⟩,⟨⟨(R u71 Z730 71),Z3737,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1453 u61 61),Z4138,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2169 u122 122),Z2765⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 (R u121 Z3027 121) 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z3922,Z973,Z973⟩,Z1695,Z2359⟩,⟨⟨Z450,Z3372,Z450,Z450⟩,⟨(R u71 Z1144 71),Z3996,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1847,(R u57 Z2502 57)⟩,⟨⟨Z619,Z3589,Z619,Z619⟩,⟨(R Z1347 u59 59),Z4069,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,Z2680⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1486,Z4158,Z1486,Z1486⟩,Z2251,Z2788⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u128 (R u123 Z3085 123) 128),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1004,Z3940,Z1004,Z1004⟩,Z1730,Z2381⟩,⟨⟨Z484,Z3425,Z484,Z484⟩,⟨Z1190,Z4012,Z1190,Z1190⟩,Z1886,Z2580⟩,⟨⟨(R u6 Z651 6),Z3633,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1383,Z4088,Z1383,Z1383⟩,Z2054,Z2696⟩,⟨⟨Z858,Z3816,Z858,Z858⟩,Z1517,Z2267,(R u63 Z2808 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2818,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z3826,Z872,Z872⟩,(R Z1530 u96 96),Z2274⟩,⟨⟨(R u71 Z303 71),(R u128 Z3097 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z3947,Z1035,Z1035⟩,Z1742,Z2389⟩,⟨⟨Z501,Z3437,Z501,Z501⟩,⟨(R Z1213 u96 96),Z4020,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z1900 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3652,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u32 Z1388 32),Z4108,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R u57 Z2070 57),Z2701⟩⟩,⟨⟨⟨Z35,(R Z2857 u127 127),Z35,Z35⟩,⟨Z902,Z3874,Z902,Z902⟩,(R u63 Z1553 63),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1073 6),Z3965,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1775,(R Z2429 u127 127)⟩,⟨⟨(R Z549 u44 44),Z3505,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1272,Z4038,Z1272,Z1272⟩,(R u70 Z1941 70),Z2647⟩,⟨⟨(R u7 Z703 7),Z3712,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1417,Z4126,Z1417,Z1417⟩,(R Z2142 u58 58),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z2899 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z939,Z3908,Z939,Z939⟩,(R (R u32 Z1613 32) u64 64),Z2341⟩,⟨⟨Z424,Z3323,Z424,Z424⟩,⟨(R u7 Z1116 7),Z3983,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1823 u44 44),(R u128 Z2473 128)⟩,⟨⟨Z579,Z3564,Z579,Z579⟩,⟨(R (R Z1318 u89 89) u122 122),Z4056,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1988 71),Z2663⟩,⟨⟨(R u32 Z749 32),Z3749,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1468,Z4144,Z1468,Z1468⟩,(R (R Z2191 u44 44) u59 59),Z2771⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 (R u121 Z3041 121) 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3927,Z981,Z981⟩,Z1705,Z2365⟩,⟨⟨Z459,Z3380,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4001,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,Z2547⟩,⟨⟨(R Z630 u69 69),Z3613,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u123 Z1366 123),Z4074,(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z2033,Z2685⟩,⟨⟨(R u1 Z809 1),Z3786,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u32 Z1492 32),Z4165,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2256,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z2823 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3830,Z878,Z878⟩,(R u32 Z1535 32),Z2280⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z3951,Z1043,Z1043⟩,Z1746,(R u63 Z2396 63)⟩,⟨⟨Z507,Z3445,Z507,Z507⟩,⟨(R u57 Z1223 57),Z4024,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1909 6),Z2600⟩,⟨⟨(R u70 Z674 70),Z3658,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u32 Z1392 32),Z4113,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u57 Z2078 57),Z2707⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2866,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3878,Z913,Z913⟩,(R (R Z1583 u96 96) u127 127),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),(R u128 Z3307 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z3969,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1783,Z2437⟩,⟨⟨(R Z553 u44 44),Z3512,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1280,Z4042,Z1280,Z1280⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨(R u71 Z717 71),Z3718,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1426 u96 96),Z4130,(R Z1426 u96 96),(R Z1426 u96 96)⟩,Z2158,Z2756⟩⟩,⟨⟨⟨Z164,Z2904,Z164,Z164⟩,⟨Z948,Z3912,Z948,Z948⟩,(R u1 Z1649 1),Z2346⟩,⟨⟨Z434,Z3333,Z434,Z434⟩,⟨(R u7 Z1124 7),Z3987,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1828,(R u128 Z2481 128)⟩,⟨⟨Z607,Z3570,Z607,Z607⟩,⟨Z1322,Z4060,Z1322,Z1322⟩,(R u71 Z1997 71),Z2667⟩,⟨⟨Z761,Z3759,Z761,Z761⟩,⟨(R (R Z1479 u89 89) u125 125),Z4149,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2195 u44 44) u59 59),Z2781⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z996,Z3931,Z996,Z996⟩,Z1716,Z2369⟩,⟨⟨Z468,Z3386,Z468,Z468⟩,⟨Z1163,Z4005,Z1163,Z1163⟩,(R Z1875 u5 5),Z2560⟩,⟨⟨(R u6 Z638 6),Z3617,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1376 32),Z4080,(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2039,Z2689⟩,⟨⟨(R u65 Z830 65),Z3792,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1497 32),Z2260,Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3839,Z886,Z886⟩,(R u32 Z1540 32),(R Z2297 u61 61)⟩,⟨⟨Z315,(R u128 Z3199 128),Z315,Z315⟩,⟨(R Z1053 u69 69),Z3957,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,Z2404⟩,⟨⟨Z522,Z3470,Z522,Z522⟩,⟨(R u57 Z1231 57),Z4028,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1920 6),(R Z2615 u59 59)⟩,⟨⟨Z682,Z3668,Z682,Z682⟩,⟨Z1403,Z4117,Z1403,Z1403⟩,Z2117,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2884 u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z925,Z3897,Z925,Z925⟩,(R u32 Z1588 32),Z2331⟩,⟨⟨(R u1 Z383 1),(R u128 (R (R Z3314 u96 96) u127 127) 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1095 70),Z3973,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1797,(R Z2459 u64 64)⟩,⟨⟨Z564,Z3521,Z564,Z564⟩,⟨(R Z1293 u58 58),Z4046,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),Z2655⟩,⟨⟨(R u71 Z726 71),Z3724,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1450 u61 61),Z4135,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2166 u105 105) u122 122),Z2761⟩⟩,⟨⟨⟨Z190,(R u57 Z2927 57),Z190,Z190⟩,⟨Z952,Z3918,Z952,Z952⟩,(R u65 Z1679 65),Z2356⟩,⟨⟨Z443,Z3341,Z443,Z443⟩,⟨(R u7 Z1130 7),Z3993,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨Z613,Z3577,Z613,Z613⟩,⟨(R Z1344 u59 59),Z4066,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),Z2677⟩,⟨⟨(R Z789 u96 96),Z3763,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨(R u32 Z1483 32),Z4154,(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R u123 Z2215 123),Z2785⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z3935,Z1001,Z1001⟩,Z1724,Z2377⟩,⟨⟨Z474,Z3415,Z474,Z474⟩,⟨(R u32 Z1178 32),Z4009,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1881,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3623,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1380 32),Z4085,(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2048,Z2693⟩,⟨⟨Z849,Z3806,Z849,Z849⟩,Z1513,Z2264,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2844,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3861,Z896,Z896⟩,(R u63 Z1547 63),Z2304⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z3961,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1768,Z2413⟩,⟨⟨Z527,Z3491,Z527,Z527⟩,⟨Z1237,Z4033,Z1237,Z1237⟩,(R u6 Z1925 6),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3696,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1410,Z4121,Z1410,Z1410⟩,Z2135,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2892,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z3904,Z931,Z931⟩,(R (R u32 Z1609 32) u64 64),Z2336⟩,⟨⟨(R u65 Z399 65),Z3318,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z3979,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1803,(R u128 Z2467 128)⟩,⟨⟨Z575,Z3547,Z575,Z575⟩,⟨Z1307,Z4052,Z1307,Z1307⟩,(R u7 Z1974 7),Z2659⟩,⟨⟨(R u71 Z732 71),Z3739,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1454 u61 61),Z4140,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2170,Z2766⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u123 (R u121 Z3028 121) 123),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z975,Z3923,Z975,Z975⟩,Z1696,Z2360⟩,⟨⟨Z451,Z3373,Z451,Z451⟩,⟨(R u71 Z1146 71),Z3997,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1848,(R u57 Z2503 57)⟩,⟨⟨Z622,Z3591,Z622,Z622⟩,⟨(R Z1348 u59 59),Z4070,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2022,Z2681⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1487,Z4159,Z1487,Z1487⟩,Z2252,Z2790⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u123 Z3086 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z3942,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2382⟩,⟨⟨Z490,Z3427,Z490,Z490⟩,⟨Z1193,Z4015,Z1193,Z1193⟩,Z1889,Z2583⟩,⟨⟨(R u6 Z653 6),Z3641,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1384,Z4103,Z1384,Z1384⟩,Z2059,Z2697⟩,⟨⟨Z860,Z3817,Z860,Z860⟩,Z1525,Z2268,(R u63 Z2811 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2819,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z3827,Z873,Z873⟩,(R Z1531 u96 96),Z2275⟩,⟨⟨(R u71 Z308 71),Z3158,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z3948,Z1037,Z1037⟩,Z1743,(R u63 Z2390 63)⟩,⟨⟨Z503,Z3439,Z503,Z503⟩,⟨(R Z1214 u96 96),Z4021,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R Z1901 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3653,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1389,Z4109,Z1389,Z1389⟩,(R u57 Z2072 57),Z2703⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2858 u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3875,Z903,Z903⟩,Z1571,(R Z2324 u105 105)⟩,⟨⟨Z368,(R u128 Z3301 128),Z368,Z368⟩,⟨(R u6 Z1074 6),Z3966,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1777,(R Z2431 u127 127)⟩,⟨⟨(R Z550 u44 44),Z3508,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1274,Z4039,Z1274,Z1274⟩,(R u70 Z1944 70),Z2648⟩,⟨⟨(R u7 Z704 7),Z3713,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1421,Z4127,Z1421,Z1421⟩,(R (R Z2143 u44 44) u58 58),Z2753⟩⟩,⟨⟨⟨Z161,(R u128 Z2900 128),Z161,Z161⟩,⟨Z942,Z3909,Z942,Z942⟩,Z1640,Z2342⟩,⟨⟨Z425,Z3325,Z425,Z425⟩,⟨(R u7 Z1118 7),Z3984,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1824 u44 44),(R u128 Z2475 128)⟩,⟨⟨Z580,Z3566,Z580,Z580⟩,⟨(R (R Z1319 u89 89) u122 122),Z4057,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z1991 71),Z2664⟩,⟨⟨(R u32 Z751 32),Z3756,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4145,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2192 u44 44),Z2776⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R u123 Z3050 123) u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z989,Z3928,Z989,Z989⟩,Z1707,Z2366⟩,⟨⟨Z460,Z3382,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4002,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,Z2548⟩,⟨⟨(R Z631 u69 69),Z3614,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u123 Z1368 123),Z4075,(R u123 Z1368 123),(R u123 Z1368 123)⟩,Z2034,Z2686⟩,⟨⟨(R u1 Z811 1),Z3787,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1493 32),Z2257,Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z2824 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3833,Z880,Z880⟩,(R u32 Z1537 32),Z2283⟩,⟨⟨(R u71 Z312 71),(R (R Z3183 u58 58) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3952,Z1045,Z1045⟩,Z1748,(R u63 Z2398 63)⟩,⟨⟨Z510,Z3446,Z510,Z510⟩,⟨(R u57 Z1225 57),Z4025,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1912 6),Z2601⟩,⟨⟨(R u70 Z676 70),Z3660,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u32 Z1393 32),Z4114,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u57 Z2080 57),Z2713⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2869,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3879,Z916,Z916⟩,(R (R Z1584 u96 96) u127 127),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),(R u128 (R Z3311 u127 127) 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z3970,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1794,Z2444⟩,⟨⟨Z554,Z3515,Z554,Z554⟩,⟨Z1283,Z4043,Z1283,Z1283⟩,(R u70 Z1951 70),Z2652⟩,⟨⟨(R u71 Z720 71),Z3719,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1428,Z4132,Z1428,Z1428⟩,Z2161,Z2757⟩⟩,⟨⟨⟨Z187,(R u128 Z2905 128),Z187,Z187⟩,⟨Z949,Z3915,Z949,Z949⟩,Z1661,Z2348⟩,⟨⟨Z437,Z3335,Z437,Z437⟩,⟨(R u7 Z1126 7),Z3988,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1829,Z2483⟩,⟨⟨Z609,Z3572,Z609,Z609⟩,⟨Z1328,Z4061,Z1328,Z1328⟩,(R u71 Z1999 71),Z2674⟩,⟨⟨Z772,Z3760,Z772,Z772⟩,⟨(R (R Z1480 u89 89) u125 125),Z4150,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2196 u59 59),Z2782⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z3932,Z998,Z998⟩,Z1720,Z2371⟩,⟨⟨Z469,Z3388,Z469,Z469⟩,⟨(R u32 Z1168 32),Z4006,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1876 u5 5),(R Z2562 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3619,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1377,Z4082,Z1377,Z1377⟩,Z2042,Z2690⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3801,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1499,Z2261,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2836,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3840,Z889,Z889⟩,(R u63 (R u32 Z1541 32) 63),(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u128 Z3200 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),Z3958,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,Z2409⟩,⟨⟨Z524,Z3472,Z524,Z524⟩,⟨(R u57 Z1232 57),Z4029,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1921 6),(R Z2616 u59 59)⟩,⟨⟨Z686,Z3670,Z686,Z686⟩,⟨Z1404,Z4118,Z1404,Z1404⟩,Z2122,Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2885 u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z926,Z3900,Z926,Z926⟩,(R u32 Z1589 32),Z2332⟩,⟨⟨(R u1 Z385 1),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z3974,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1798,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z565,Z3522,Z565,Z565⟩,⟨(R Z1294 u58 58),Z4048,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),Z2656⟩,⟨⟨(R u71 Z727 71),Z3733,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1451 u61 61),Z4136,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2167 u105 105) u122 122),Z2762⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2928 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z3919,Z957,Z957⟩,(R (R Z1687 u105 105) u113 113),Z2357⟩,⟨⟨Z446,Z3352,Z446,Z446⟩,⟨(R u71 Z1139 71),Z3994,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1841,(R u57 Z2497 57)⟩,⟨⟨Z616,Z3578,Z616,Z616⟩,⟨(R Z1345 u59 59),Z4067,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),Z2678⟩,⟨⟨(R Z791 u96 96),Z3775,(R Z791 u96 96),(R Z791 u96 96)⟩,⟨(R u32 Z1484 32),Z4155,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R Z2218 u105 105),Z2786⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u128 (R u123 Z3083 123) 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z3936,Z1002,Z1002⟩,Z1725,Z2379⟩,⟨⟨Z478,Z3417,Z478,Z478⟩,⟨(R u32 Z1181 32),Z4010,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1883,(R Z2567 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3625,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1381 32),Z4086,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2049,Z2694⟩,⟨⟨Z854,Z3809,Z854,Z854⟩,Z1514,Z2265,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3866,Z897,Z897⟩,(R u63 Z1549 63),Z2306⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),Z3962,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1769,Z2415⟩,⟨⟨Z529,Z3495,Z529,Z529⟩,⟨Z1269,Z4034,Z1269,Z1269⟩,(R u70 Z1935 70),(R u123 Z2625 123)⟩,⟨⟨(R u7 Z695 7),Z3707,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1411,Z4123,Z1411,Z1411⟩,(R (R Z2138 u44 44) u58 58),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z2893 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z3905,Z933,Z933⟩,(R (R u32 Z1610 32) u64 64),Z2337⟩,⟨⟨(R u65 Z405 65),Z3319,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3980,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1820 u44 44),Z2468⟩,⟨⟨Z576,Z3550,Z576,Z576⟩,⟨Z1309,Z4053,Z1309,Z1309⟩,(R u7 Z1976 7),Z2660⟩,⟨⟨Z735,Z3742,Z735,Z735⟩,⟨Z1456,Z4141,Z1456,Z1456⟩,Z2181,Z2767⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 (R u121 Z3029 121) 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3924,Z976,Z976⟩,Z1699,Z2361⟩,⟨⟨Z453,Z3375,Z453,Z453⟩,⟨(R u71 Z1148 71),Z3998,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1849,(R u57 Z2505 57)⟩,⟨⟨Z625,Z3593,Z625,Z625⟩,⟨(R u123 Z1355 123),Z4071,(R u123 Z1355 123),(R u123 Z1355 123)⟩,Z2023,Z2682⟩,⟨⟨(R u1 Z802 1),Z3782,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1488,Z4160,Z1488,Z1488⟩,Z2253,Z2791⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u123 Z3087 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z3944,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,Z2383⟩,⟨⟨Z493,Z3432,Z493,Z493⟩,⟨Z1196,Z4016,Z1196,Z1196⟩,Z1890,Z2586⟩,⟨⟨Z656,Z3644,Z656,Z656⟩,⟨Z1385,Z4105,Z1385,Z1385⟩,Z2061,Z2698⟩,⟨⟨Z863,Z3823,Z863,Z863⟩,Z1526,Z2269,(R u63 Z2814 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z2820 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z3828,Z875,Z875⟩,(R Z1533 u96 96),Z2276⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3949,Z1039,Z1039⟩,Z1744,(R u63 Z2392 63)⟩,⟨⟨Z504,Z3441,Z504,Z504⟩,⟨(R Z1215 u96 96),Z4022,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R Z1902 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3654,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1390,Z4110,Z1390,Z1390⟩,(R u57 Z2074 57),Z2704⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2859,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3876,Z905,Z905⟩,Z1572,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),(R u128 Z3302 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z3967,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1778,(R Z2433 u127 127)⟩,⟨⟨(R Z551 u44 44),Z3509,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1275,Z4040,Z1275,Z1275⟩,(R u70 Z1946 70),Z2649⟩,⟨⟨(R u7 Z706 7),Z3715,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1423 u96 96),Z4128,(R Z1423 u96 96),(R Z1423 u96 96)⟩,Z2154,Z2754⟩⟩,⟨⟨⟨Z162,(R u128 Z2902 128),Z162,Z162⟩,⟨Z945,Z3910,Z945,Z945⟩,(R u1 Z1644 1),Z2343⟩,⟨⟨Z431,Z3327,Z431,Z431⟩,⟨(R u7 Z1120 7),Z3985,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1825 u44 44),(R u128 Z2477 128)⟩,⟨⟨(R Z601 u5 5),Z3568,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4058,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z1993 71),Z2665⟩,⟨⟨(R u32 Z755 32),Z3757,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4147,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2193 u44 44) u59 59),Z2777⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3052,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z3929,Z990,Z990⟩,Z1710,Z2367⟩,⟨⟨Z463,Z3384,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4003,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,Z2553⟩,⟨⟨Z633,Z3615,Z633,Z633⟩,⟨(R Z1369 u89 89),Z4078,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2035,Z2687⟩,⟨⟨(R u65 Z821 65),Z3789,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1494 32),Z2258,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3835,Z882,Z882⟩,(R u63 (R u32 Z1538 32) 63),Z2287⟩,⟨⟨(R u71 Z313 71),(R (R Z3184 u58 58) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3955,Z1048,Z1048⟩,Z1749,(R u63 Z2399 63)⟩,⟨⟨Z512,Z3458,Z512,Z512⟩,⟨(R u57 Z1226 57),Z4026,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1915 6),Z2606⟩,⟨⟨(R u70 Z677 70),Z3661,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u32 Z1394 32),Z4115,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2081 57),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2880 u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3881,Z919,Z919⟩,(R (R Z1585 u96 96) u127 127),Z2329⟩,⟨⟨(R u1 Z379 1),(R u128 (R (R Z3312 u96 96) u127 127) 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z3971,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z555,Z3517,Z555,Z555⟩,⟨(R Z1291 u58 58),Z4044,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1952,Z2653⟩,⟨⟨(R u71 Z721 71),Z3721,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1429,Z4133,Z1429,Z1429⟩,(R (R Z2164 u105 105) u122 122),Z2758⟩⟩,⟨⟨⟨Z188,Z2908,Z188,Z188⟩,⟨Z950,Z3916,Z950,Z950⟩,(R u65 Z1670 65),Z2351⟩,⟨⟨Z440,Z3337,Z440,Z440⟩,⟨(R u7 Z1127 7),Z3991,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1836,(R u57 Z2490 57)⟩,⟨⟨Z610,Z3574,Z610,Z610⟩,⟨Z1333,Z4063,Z1333,Z1333⟩,(R u71 Z2000 71),Z2675⟩,⟨⟨Z778,Z3761,Z778,Z778⟩,⟨Z1481,Z4151,Z1481,Z1481⟩,Z2201,Z2783⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z3933,Z999,Z999⟩,Z1721,Z2372⟩,⟨⟨Z472,Z3390,Z472,Z472⟩,⟨(R u32 Z1172 32),Z4007,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1879,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3620,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1378,Z4083,Z1378,Z1378⟩,Z2043,Z2691⟩,⟨⟨Z845,Z3803,Z845,Z845⟩,Z1500,Z2262,Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2838,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3841,Z892,Z892⟩,(R u63 (R u32 Z1543 32) 63),(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z3959,Z1057,Z1057⟩,Z1760,Z2410⟩,⟨⟨Z525,Z3488,Z525,Z525⟩,⟨(R u57 Z1234 57),Z4030,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z688 7),Z3689,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1405,Z4119,Z1405,Z1405⟩,Z2124,Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u128 Z2887 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z928,Z3901,Z928,Z928⟩,(R u32 Z1593 32),Z2334⟩,⟨⟨(R u1 Z386 1),(R u128 (R Z3316 u96 96) 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z3975,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1799,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z569,Z3524,Z569,Z569⟩,⟨(R Z1295 u58 58),Z4049,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1968 7),Z2657⟩,⟨⟨(R u71 Z729 71),Z3735,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1452 u61 61),Z4137,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2168 u105 105) u122 122),Z2764⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3920,Z972,Z972⟩,Z1693,Z2358⟩,⟨⟨Z448,Z3353,Z448,Z448⟩,⟨(R u71 Z1142 71),Z3995,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1846,(R u57 Z2499 57)⟩,⟨⟨Z618,Z3579,Z618,Z618⟩,⟨(R Z1346 u59 59),Z4068,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,Z2679⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,⟨(R u32 Z1485 32),Z4156,(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2250,Z2787⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u128 (R u123 Z3084 123) 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z3939,Z1003,Z1003⟩,Z1727,Z2380⟩,⟨⟨Z481,Z3424,Z481,Z481⟩,⟨Z1186,Z4011,Z1186,Z1186⟩,Z1884,Z2579⟩,⟨⟨(R u6 Z650 6),Z3627,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1382 32),Z4087,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2051,Z2695⟩,⟨⟨Z856,Z3811,Z856,Z856⟩,Z1516,Z2266,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2853 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3868,Z898,Z898⟩,(R u63 Z1550 63),Z2311⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),Z3963,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1773,Z2419⟩,⟨⟨Z532,Z3498,Z532,Z532⟩,⟨Z1270,Z4036,Z1270,Z1270⟩,(R u70 Z1938 70),(R u123 Z2629 123)⟩,⟨⟨(R u7 Z700 7),Z3708,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1415,Z4124,Z1415,Z1415⟩,(R (R Z2140 u44 44) u58 58),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z2894 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,Z3906,Z935,Z935⟩,(R (R u32 Z1611 32) u64 64),Z2339⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3320,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1105,Z3981,Z1105,Z1105⟩,(R Z1821 u44 44),(R u128 Z2469 128)⟩,⟨⟨Z577,Z3557,Z577,Z577⟩,⟨Z1312,Z4054,Z1312,Z1312⟩,(R u7 Z1977 7),Z2661⟩,⟨⟨Z739,Z3743,Z739,Z739⟩,⟨Z1457,Z4142,Z1457,Z1457⟩,Z2183,Z2768⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 (R u121 Z3039 121) 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3925,Z977,Z977⟩,Z1701,Z2362⟩,⟨⟨Z454,Z3376,Z454,Z454⟩,⟨(R u71 Z1150 71),Z3999,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1850,(R u57 Z2506 57)⟩,⟨⟨(R Z627 u69 69),Z3595,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u123 Z1357 123),Z4072,(R u123 Z1357 123),(R u123 Z1357 123)⟩,Z2025,Z2683⟩,⟨⟨(R u1 Z804 1),Z3783,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1490,Z4162,Z1490,Z1490⟩,Z2254,Z2792⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u128 Z3095 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3945,Z1032,Z1032⟩,Z1736,(R u63 Z2385 63)⟩,⟨⟨Z495,Z3433,Z495,Z495⟩,⟨Z1202,Z4017,Z1202,Z1202⟩,Z1892,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z661 70),Z3645,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1386 32),Z4106,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2063,Z2699⟩,⟨⟨Z866,Z3824,Z866,Z866⟩,(R Z1528 u96 96),Z2270,(R u63 Z2815 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463722 ok2463722)
