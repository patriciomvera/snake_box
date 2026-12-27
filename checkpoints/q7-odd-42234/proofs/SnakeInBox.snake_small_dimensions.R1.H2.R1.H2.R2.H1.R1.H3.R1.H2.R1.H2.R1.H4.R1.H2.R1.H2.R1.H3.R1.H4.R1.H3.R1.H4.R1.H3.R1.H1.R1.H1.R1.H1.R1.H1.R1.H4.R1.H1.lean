import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2438259 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (lf 132504104607913) (lf 14832738501) (lf 132507057873069)) (node (node (lf 50031738724379) (lf 139650460008506) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719529) (lf 12617996332616565440534) (lf 2039929)) (node (node (lf 11476983971) (lf 1917034) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 123709890928845) (lf 3162371)) (node (lf 102815948431523) (lf 117111478853827) (lf 1876069) (lf 3522881))) (node (node (node (lf 13691617436) (lf 125355600674856) (lf 13691617436) (lf 13691617436)) (lf 11363464596172608782372) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 6241361941) (lf 123158724870216) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 6510256201) (lf 1925307)) (node (lf 125906229436579) (lf 9371810785588751548590) (lf 69825364451415) (lf 3326221)) (node (lf 7315234853) (lf 118210990497987) (lf 136905372803301) (lf 3440987))) (node (node (node (lf 10403094675) (lf 1474612) (lf 10403094675) (lf 10403094675)) (lf 11437233557518980268054) (lf 132506252353743) (lf 1144046262788374702)) (node (node (lf 4228112411) (lf 138552693194836) (lf 4228112411) (lf 4228112411)) (lf 68723570810925) (lf 50033349713947) (lf 69826438225983)) (node (lf 100617059377319) (lf 106115691389105) (lf 140202699612375) (lf 3211559)) (node (lf 3154468903) (lf 1044945627757707400) (lf 1925227) (lf 3457387))) (node (node (node (lf 3691175955) (lf 131953610063926) (lf 3691175955) (lf 3691175955)) (lf 3825655849) (lf 6107586627) (lf 132507191877809)) (node (node (lf 4362346527) (lf 136354072559706) (lf 4362346527) (lf 4362346527)) (lf 7084401006900703232156) (lf 51133398294557) (lf 141304358772929)) (node (lf 128105521160357) (lf 9445602263833815416992) (lf 123710025113761) (lf 3506485)) (node (lf 1450033) (lf 120410416439491) (lf 62129722712109) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 1080969475564863656) (lf 1695823) (lf 139104396091621)) (node (node (lf 10404368998033204142098) (lf 119859653066816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184565) (lf 122060220711062) (lf 140754200363192)) (node (node (lf 55528088969251) (lf 2080894) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405495) (lf 139103322218653) (lf 3227907)) (node (lf 837765199746654370) (lf 125908377182403) (lf 1603336999258325028) (lf 3162443))) (node (node (node (lf 148439304618014) (lf 136350717116456) (lf 148439304618014) (lf 148439304618014)) (lf 11363464596172608667668) (lf 16040714439) (lf 62129856929839)) (node (node (lf 12684861595) (lf 131954818023496) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 696393) (lf 68726792364093)) (node (lf 125906229502117) (lf 9371806279240076607646) (lf 69825364418591) (lf 3260687)) (node (lf 11611234469) (lf 117661167575234) (lf 136904835899561) (lf 3342687))) (node (node (node (lf 3556941843) (lf 138550545711156) (lf 3556941843) (lf 3556941843)) (lf 104465954168998) (lf 132506252353737) (lf 1974385)) (node (node (lf 6375858207) (lf 125358687682646) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 12765561280206010400794) (lf 1720444884026638398)) (node (lf 100067236446375) (lf 141300197744801) (lf 9371954918371161129118) (lf 3162411)) (node (lf 7449468967) (lf 50032947060803) (lf 59930564976683) (lf 3309935))) (node (node (node (lf 47832446984211) (lf 105565599039546) (lf 47832446984211) (lf 47832446984211)) (lf 4362543157) (lf 46734814781461) (lf 141303419314353)) (node (node (lf 6510092321) (lf 1835104) (lf 6510092321) (lf 6510092321)) (lf 9298010295745849426076) (lf 68725987057741) (lf 141304224686305)) (node (lf 8560081976655523119240) (lf 6644359235) (lf 1153045214564942032) (lf 3424567)) (node (lf 62125695672361) (lf 1679437) (lf 68726792478797) (lf 3449251)))) (node (node (node (node (lf 1376393) (lf 100066832859176) (lf 1376393) (lf 1376393)) (lf 3557187603) (lf 6375989323) (lf 139104396091565)) (node (node (lf 120407194820755) (lf 128655746220096) (lf 120407194820755) (lf 120407194820755)) (lf 1116994424628740264) (lf 8120885333) (lf 2089213)) (node (node (lf 55528357437477) (lf 139653681234026) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372703) (lf 9298154428528259072156) (lf 3482023)) (node (lf 1053944579064422562) (lf 125908377247941) (lf 130307766132901) (lf 3457359))) (node (node (node (lf 13825851550) (lf 102266661453876) (lf 13825851550) (lf 13825851550)) (lf 103366442524836) (lf 62127843434569) (lf 69826438324271)) (node (node (lf 14832378013) (lf 117661971955796) (lf 14832378013) (lf 14832378013)) (lf 33539064504365) (lf 991329) (lf 1711436585126035516)) (node (lf 1026919682631049378) (lf 11806208975238779568176) (lf 140202833862875) (lf 3490067)) (node (lf 15906250925) (lf 114912455614661) (lf 132506789159081) (lf 3375461))) (node (node (node (lf 46732801187861) (lf 109963377180726) (lf 46732801187861) (lf 46732801187861)) (lf 1515577) (lf 1080987069898653896) (lf 1657386792662171696)) (node (node (lf 14966595743) (lf 136353804124246) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 14967070923) (lf 17114718431)) (node (lf 10920724719606218145828) (lf 106115288670369) (lf 53332690051153) (lf 3309867)) (node (lf 12819243183) (lf 58829979639883) (lf 13355938164705535475754) (lf 3441009))) (node (node (node (lf 118209782210711) (lf 119859250413626) (lf 118209782210711) (lf 118209782210711)) (lf 8120639541) (lf 14765695172) (lf 8892402629997261095088)) (node (node (lf 123156108132508) (lf 138553498501216) (lf 123156108132508) (lf 123156108132508)) (lf 35738356211743) (lf 105180088500219139439820828) (lf 141303956250817)) (node (lf 1400875) (lf 111063963566275) (lf 1153045214564843680) (lf 3522875)) (node (lf 11216124826914795126824) (lf 6241787981) (lf 68727060930637) (lf 3187075)))) (node (node (node (node (lf 147339658756124) (lf 116559507521576) (lf 147339658756124) (lf 147339658756124)) (lf 3959840787) (lf 14027448523) (lf 9298240007368016167084)) (node (node (lf 1946378261) (lf 139650862661696) (lf 1946378261) (lf 1946378261)) (lf 34638710399019) (lf 794711) (lf 2089195)) (node (node (lf 10773348927599370608674) (lf 138555109113976) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 105015911309487) (lf 69825498701915) (lf 3195149)) (node (lf 7315234859) (lf 1026937276964839618) (lf 129757943210148) (lf 3359063))) (node (node (node (lf 1812127763) (lf 117659824472116) (lf 1812127763) (lf 1812127763)) (lf 846777897163456660) (lf 62128917192777) (lf 140203907735759)) (node (node (lf 8117414157133615939732) (lf 1736788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 52233044189211) (lf 16980484285)) (node (lf 30239724216359) (lf 106115691421881) (lf 123710025162911) (lf 3178789)) (node (lf 8707709976289488486564) (lf 128107132035269) (lf 1080992018976014504) (lf 3539301))) (node (node (node (lf 117110136348821) (lf 123157516910646) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136309) (lf 5704933395) (lf 132507192107217)) (node (node (lf 12819095703) (lf 125358956118106) (lf 12819095703) (lf 12819095703)) (lf 139101174472877) (lf 53332555817045) (lf 141304358969569)) (node (lf 97318121824421) (lf 9445602264933595545776) (lf 123710025212113) (lf 3375413)) (node (lf 12819226791) (lf 113813212455107) (lf 1941613) (lf 3391859))) (node (node (node (lf 270357) (lf 128655343566906) (lf 270357) (lf 270357)) (lf 8120639529) (lf 120960574849172) (lf 811091)) (node (node (lf 2886000675) (lf 131956697071716) (lf 2886000675) (lf 2886000675)) (lf 34638576148527) (lf 123709890977949) (lf 9482770506747171700928)) (node (lf 10994520702001000833058) (lf 55531042054213) (lf 6778806307) (lf 3375425)) (node (lf 132503030849705) (lf 13758980293) (lf 110016382146554406048989228) (lf 3416479))))) (node (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (lf 864788446912544936) (lf 15906480325) (lf 139104127639781)) (node (node (lf 50031738740763) (lf 109964048269376) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184567) (lf 14899929286) (lf 25233924152)) (node (node (lf 93469629776035) (lf 1966192) (lf 93469629776035) (lf 93469629776035)) (lf 69823216672815) (lf 139103322218709) (lf 3187075)) (node (lf 129204227498147) (lf 125907571876035) (lf 59930162520101) (lf 3547567))) (node (node (node (lf 385055) (lf 1376296) (lf 385055) (lf 385055)) (lf 11363464596172608782356) (lf 14966972619) (lf 1957999)) (node (node (lf 6241624093) (lf 125357748158536) (lf 6241624093) (lf 6241624093)) (lf 11584825526706189451290) (lf 8120967253) (lf 1794235)) (node (lf 99517413531813) (lf 9371810785588751548574) (lf 69825364451407) (lf 3162383)) (node (lf 7315365933) (lf 118211393167559) (lf 132506789388489) (lf 3277149))) (node (node (node (lf 10403111059) (lf 128654940913716) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835849238) (lf 123709085556937) (lf 1080995317913600174)) (node (node (lf 6375596059) (lf 139652204838996) (lf 6375596059) (lf 6375596059)) (lf 68723570810909) (lf 12765570287955625001034) (lf 210015244632158)) (node (lf 100617059360931) (lf 106115691389089) (lf 122610245099679) (lf 3227943)) (node (lf 4228243499) (lf 1044949476249747592) (lf 61030211084363) (lf 3309933))) (node (node (node (lf 5838659603) (lf 136351656640566) (lf 5838659603) (lf 5838659603)) (lf 66524279136297) (lf 6107586579) (lf 132507057856721)) (node (node (lf 53330676293663) (lf 138553095848026) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401697964) (lf 68725718605901) (lf 141304224751857)) (node (lf 128105521225897) (lf 5033730115) (lf 141302345490593) (lf 3522869)) (node (lf 35737416622121) (lf 129206509461699) (lf 68726792478821) (lf 3375481)))) (node (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (lf 3691421747) (lf 5436465227) (lf 132507057823949)) (node (node (lf 87421711769747) (lf 123158187999296) (lf 87421711769747) (lf 87421711769747)) (lf 136901614280873) (lf 122060220711062) (lf 17181909176)) (node (node (lf 29140078338083) (lf 131957099724906) (lf 29140078338083) (lf 29140078338083)) (lf 106115691405487) (lf 139103053717709) (lf 3350935)) (node (lf 1053937981860438178) (lf 117111747322053) (lf 13134568224772871192612) (lf 3195211))) (node (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 103916265447573) (lf 16040845519) (lf 69826572574799)) (node (node (lf 14832345243) (lf 136352864600136) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 991317) (lf 208915598770268)) (node (lf 810742502202319010) (lf 1581121) (lf 105784551419033653416149022) (lf 3293455)) (node (lf 12684992683) (lf 117661570228418) (lf 128108474212521) (lf 3490145))) (node (node (node (lf 46732801122323) (lf 139650057355316) (lf 46732801122323) (lf 46732801122323)) (lf 104465954168982) (lf 1008921229322191048) (lf 62129856946225)) (node (node (lf 10805829787) (lf 1753174) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 12765570287405265141786) (lf 1720444884026638398)) (node (lf 100067236438178) (lf 106115557171361) (lf 9371954918370892693662) (lf 3195179)) (node (lf 7449600047) (lf 58829040083011) (lf 61030076801067) (lf 3342703))) (node (node (node (lf 100615985488019) (lf 109963645616186) (lf 100615985488019) (lf 100615985488019)) (lf 66524816023605) (lf 6241820693) (lf 132506789224625)) (node (node (lf 123708011454623) (lf 128657893703776) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 68725987057693) (lf 141304224686273)) (node (lf 8560118005452542083208) (lf 13356277955) (lf 1013431976714698912) (lf 3359035)) (node (lf 62126769446957) (lf 5436448843) (lf 68726792478765) (lf 3473785)))) (node (node (node (node (lf 1638537) (lf 102265856147496) (lf 1638537) (lf 1638537)) (lf 3959873587) (lf 7449731147) (lf 139104127590605)) (node (node (lf 837756402579759250) (lf 131954281152576) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116998273120780456) (lf 712789) (lf 2072811)) (node (node (lf 55528894308389) (lf 136355548954736) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117047) (lf 9298167940976408625308) (lf 3547567)) (node (lf 1417261) (lf 954875284611965122) (lf 128108474179749) (lf 3178833))) (node (node (node (lf 1204243) (lf 105565196386356) (lf 1204243) (lf 1204243)) (lf 103366442524820) (lf 62128917192783) (lf 13503521126143666798638)) (node (node (lf 12684861589) (lf 119860995244116) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 991305) (lf 1711436585126035516)) (node (lf 1026919682631073957) (lf 11806208975238779568160) (lf 123710025195679) (lf 3162395)) (node (lf 12684992677) (lf 128106595147973) (lf 136904835670185) (lf 3391845))) (node (node (node (lf 99516339626131) (lf 116560447045686) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558581) (lf 5839167571) (lf 13577312605488510795824)) (node (node (lf 10671579287) (lf 138552827412566) (lf 10671579287) (lf 10671579287)) (lf 106115557138605) (lf 14967070875) (lf 1153061708313116862)) (node (lf 10920724715757726105608) (lf 141300197695649) (lf 6510338081) (lf 3522861)) (node (lf 16040468655) (lf 58829979607107) (lf 13355938164705535279146) (lf 3457393))) (node (node (node (lf 100066162565266) (lf 123157785346106) (lf 100066162565266) (lf 100066162565266)) (lf 4362543145) (lf 14765695124) (lf 9445818464107209818288)) (node (node (lf 1335331) (lf 139653010145376) (lf 1335331) (lf 1335331)) (lf 69823350956087) (lf 123709890978005) (lf 141303956119745)) (node (lf 58827831877675) (lf 1613893) (lf 1153045214430625952) (lf 3277117)) (node (lf 11216124835161333678124) (lf 6241755205) (lf 68727060930605) (lf 3219847)))) (node (node (node (node (lf 1417373) (lf 117659019165736) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 6241361947) (lf 116561655005256) (lf 6241361947) (lf 6241361947)) (lf 34638710399003) (lf 8120885321) (lf 2089179)) (node (node (lf 99517145063587) (lf 139654620758136) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833775) (lf 69825498701911) (lf 3244301)) (node (lf 4094042157) (lf 1026937276964864197) (lf 127558718357668) (lf 3178841))) (node (node (node (lf 5570256915) (lf 119858847760436) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 12396644407632502292552) (lf 140203907735727)) (node (node (lf 4228128799) (lf 128657088397396) (lf 4228128799) (lf 4228128799)) (lf 68723839311925) (lf 51133398278171) (lf 141304224522429)) (node (lf 1324087980348203042) (lf 106115691421873) (lf 140202833862863) (lf 3195173)) (node (lf 3288719399) (lf 128106595131529) (lf 1117020815994978472) (lf 3359083))) (node (node (node (lf 98966516703378) (lf 125356540198966) (lf 98966516703378) (lf 98966516703378)) (lf 35737953558569) (lf 6107619411) (lf 132507192107185)) (node (node (lf 14966579351) (lf 1785946) (lf 14966579351) (lf 14966579351)) (lf 139101174472861) (lf 68725987057755) (lf 141304358969537)) (node (lf 101716168335525) (lf 9445602264933595545760) (lf 141302345490653) (lf 3391797)) (node (lf 16040452263) (lf 120410416455883) (lf 62129722712165) (lf 3424627))) (node (node (node (lf 172041) (lf 131953878499386) (lf 172041) (lf 172041)) (lf 106115288719541) (lf 1761367) (lf 811059)) (node (node (lf 6644129827) (lf 136354743648356) (lf 6644129827) (lf 6644129827)) (lf 34638576148511) (lf 121510733455565) (lf 9482770506747171569856)) (node (lf 10994736874783114616866) (lf 55531042086981) (lf 7181459523) (lf 3408193)) (node (lf 132504104607919) (lf 14027432133) (lf 132507057873125) (lf 3441021))))) (node (node (node (node (node (lf 141841429446674) (lf 3383707) (lf 141841429446674) (lf 141841429446674)) (lf 1080961229026328744) (lf 15906611405) (lf 130307900350669)) (node (node (lf 50031738707987) (lf 116561118134336) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297257) (lf 14899929238) (lf 141303956185273)) (node (node (lf 1351717) (lf 2031736) (lf 1351717) (lf 1351717)) (lf 69823216672799) (lf 123709890928797) (lf 3195139)) (node (lf 102816082649251) (lf 117111747289283) (lf 1603340847750594628) (lf 3227973))) (node (node (node (lf 647199) (lf 128654135607336) (lf 647199) (lf 647199)) (lf 11363446580124630417428) (lf 16040714443) (lf 69826572574827)) (node (node (lf 10805813403) (lf 1638472) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 794709) (lf 1144052859522465978)) (node (lf 125905692598437) (lf 9371810785588751483038) (lf 69825364451359) (lf 3211535)) (node (lf 90673421238059478307651620) (lf 118211393151171) (lf 132506789388457) (lf 3342685))) (node (node (node (lf 84672462880915) (lf 131953475846196) (lf 84672462880915) (lf 84672462880915)) (lf 105015777091735) (lf 132505178579145) (lf 1144046262788145326)) (node (node (lf 4228112407) (lf 119861129461846) (lf 4228112407) (lf 4228112407)) (lf 95507501207548606221221916) (lf 12765570287955625000986) (lf 210015244632126)) (node (lf 95668787273890) (lf 141300197744825) (lf 140202699579599) (lf 3424553)) (node (lf 7449468971) (lf 1044949476249731208) (lf 61030211084331) (lf 3342701))) (node (node (node (lf 3691241495) (lf 138550679928886) (lf 3691241495) (lf 3691241495)) (lf 8120639543) (lf 1744981) (lf 132507057660081)) (node (node (lf 4362346525) (lf 139652607492186) (lf 4362346525) (lf 4362346525)) (lf 9298023808194401697948) (lf 68725718605853) (lf 141304224751841)) (node (lf 6789194545579406164104) (lf 6644342851) (lf 141302345474257) (lf 3359031)) (node (lf 62125695688745) (lf 981897982156300482) (lf 59930565189709) (lf 3408249)))) (node (node (node (node (lf 13020446866) (lf 3539327) (lf 13020446866) (lf 13020446866)) (lf 3959857203) (lf 6376005711) (lf 132507057823917)) (node (node (lf 120407194837147) (lf 125357211287616) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184553) (lf 6510272597) (lf 16712007864)) (node (node (lf 55528894275619) (lf 136355146301546) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405471) (lf 139103053717661) (lf 3416479)) (node (lf 1053944579064430763) (lf 125907840344261) (lf 1603340847750348836) (lf 3342667))) (node (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 101716973625493) (lf 8781650092566125297862) (lf 69826572574767)) (node (node (lf 10805813397) (lf 138551887888456) (lf 10805813397) (lf 10805813397)) (lf 35738222026805) (lf 8120967241) (lf 208915598770236)) (node (lf 1026915284316102818) (lf 35738356260913) (lf 123710025195735) (lf 3326223)) (node (lf 11879686309) (lf 1646665) (lf 136905372803273) (lf 3514795))) (node (node (node (lf 3557007381) (lf 102266795671606) (lf 3557007381) (lf 3557007381)) (lf 101167352037526) (lf 1080978823360118984) (lf 62129722499121)) (node (node (lf 10805829783) (lf 128657222615126) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 14967087323) (lf 1720444884026638398)) (node (lf 1384489) (lf 106115557105825) (lf 1843297) (lf 3244331)) (node (lf 11879702699) (lf 58829979623499) (lf 58830516477995) (lf 3375473))) (node (node (node (lf 118208171532435) (lf 116560715481146) (lf 118208171532435) (lf 118208171532435)) (lf 3825639465) (lf 12544200348022960848916) (lf 9445818464107210014928)) (node (node (lf 123708011454621) (lf 131956428636256) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244535) (lf 68725718556749) (lf 141304224555201)) (node (lf 8560118009301034123400) (lf 13624713411) (lf 1153045214564941984) (lf 3391803)) (node (lf 62126769446953) (lf 5167996997) (lf 68727060930661) (lf 3506553)))) (node (node (node (node (lf 368669) (lf 105564391079976) (lf 368669) (lf 368669)) (lf 3691405347) (lf 7449862223) (lf 139104127590573)) (node (node (lf 981871590655615122) (lf 136352327729216) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116998273120764072) (lf 6510272585) (lf 2072795)) (node (node (lf 55528894341157) (lf 138554572243056) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 1826911) (lf 3383707)) (node (lf 3288703019) (lf 1026932878649893058) (lf 130307497435301) (lf 3211601))) (node (node (node (lf 1812111379) (lf 109963242962996) (lf 1812111379) (lf 1812111379)) (lf 101167217803412) (lf 62127843418185) (lf 132507192090831)) (node (node (lf 14832345237) (lf 123159530176596) (lf 14832345237) (lf 14832345237)) (lf 68723570860085) (lf 12691900407449786155080) (lf 17249050861)) (node (lf 1368103) (lf 11806208975238511067168) (lf 123710025162959) (lf 3195163)) (node (lf 15906218149) (lf 110514274869385) (lf 1117024664621449416) (lf 3424613))) (node (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (lf 31339772813353) (lf 6107603027) (lf 1657386792661942320)) (node (node (lf 12819095707) (lf 139652339056726) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 999920078253801626) (lf 141304359002361)) (node (lf 10920724719606218145800) (lf 141300197630113) (lf 6510321697) (lf 3178801)) (node (lf 11745452199) (lf 12175256455500821782594) (lf 13355929156955920744490) (lf 3482023))) (node (node (node (lf 117658348609682) (lf 125356808634426) (lf 117658348609682) (lf 117658348609682)) (lf 66524816023593) (lf 14295793812) (lf 9445818464106941382832)) (node (node (lf 2885984291) (lf 1867876) (lf 2885984291) (lf 2885984291)) (lf 69823350956079) (lf 123709890977997) (lf 141303419248833)) (node (lf 58827831894059) (lf 55530505150531) (lf 7181475939) (lf 3277119)) (node (lf 106114751783085) (lf 7315628109) (lf 68726792429645) (lf 3375485)))) (node (node (node (node (lf 1679517) (lf 119858042454056) (lf 1679517) (lf 1679517)) (lf 33538661834789) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 4093911069) (lf 117661166649416) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 712777) (lf 2089147)) (node (node (lf 125905424130211) (lf 139654889193596) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833759) (lf 69825498701903) (lf 3260685)) (node (lf 7315267629) (lf 1468216364308684866) (lf 129757741613220) (lf 3359067))) (node (node (node (lf 82814444134824463330082835) (lf 123157382692916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437260579666835947558) (lf 12396716465226540220488) (lf 140203773485231)) (node (node (lf 6375612447) (lf 131955623329876) (lf 6375612447) (lf 6375612447)) (lf 68723839311917) (lf 52232909905995) (lf 1153060608667254972)) (node (lf 96218610196643) (lf 106115691421857) (lf 140202833862815) (lf 3227941)) (node (lf 4228259887) (lf 1044949476249747652) (lf 1117024664621220008) (lf 3391851))) (node (node (node (lf 116558702747794) (lf 1490998) (lf 116558702747794) (lf 116558702747794)) (lf 4362543159) (lf 5839151171) (lf 141303419363561)) (node (node (lf 14966841503) (lf 128657491050586) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 51133398294605) (lf 141304358904033)) (node (lf 128104447402149) (lf 9445602264933595480224) (lf 123710025212065) (lf 3424565)) (node (lf 16040583343) (lf 120410282221763) (lf 68727060930667) (lf 3473779))) (node (node (node (lf 466965) (lf 136351925076026) (lf 466965) (lf 466965)) (lf 101717107974313) (lf 6376054867) (lf 679987)) (node (node (lf 11208532131) (lf 138553766936676) (lf 11208532131) (lf 11208532131)) (lf 69823216705591) (lf 139103053766869) (lf 9482770506746634698944)) (node (lf 96218878664867) (lf 11953868503918762827842) (lf 7181459491) (lf 3440961)) (node (lf 106114751766697) (lf 14832771277) (lf 139104396091627) (lf 3473789))))) (node (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 1080969475564880044) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 10404224882845128286226) (lf 117660629778496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288703145) (lf 14430027926) (lf 17181909224)) (node (node (lf 29139809902627) (lf 2064508) (lf 29139809902627) (lf 29139809902627)) (lf 96111964126363120197550110) (lf 139103322218701) (lf 3219847)) (node (lf 129204361715875) (lf 125907840311491) (lf 1603340847750594596) (lf 3342663))) (node (node (node (lf 647215) (lf 131952670539816) (lf 647215) (lf 647215)) (lf 11363464594523139899412) (lf 14966972615) (lf 62129856929871)) (node (node (lf 10537361557) (lf 128656283091016) (lf 10537361557) (lf 10537361557)) (lf 12685107371) (lf 8120868937) (lf 2072701)) (node (lf 125906229469349) (lf 9371810785588483047582) (lf 69825364418639) (lf 3244303)) (node (lf 11879686315) (lf 113263121064130) (lf 136904835899593) (lf 3318163))) (node (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 132506252353741) (lf 1144045712696787118)) (node (node (lf 6375596055) (lf 123159664394326) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 12765570287955624935450) (lf 210015244501054)) (node (lf 100066833784994) (lf 106115691323553) (lf 140202699579551) (lf 3457321)) (node (lf 4228243495) (lf 1663051) (lf 59930565173291) (lf 3285391))) (node (node (node (lf 5838921751) (lf 139650191573046) (lf 5838921751) (lf 5838921751)) (lf 35737953542185) (lf 51132995624981) (lf 141303419314385)) (node (node (lf 53330676293661) (lf 125359358771296) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 68725987057749) (lf 141304224751809)) (node (lf 8560118009301034123428) (lf 5033746499) (lf 123709890896033) (lf 3408183)) (node (lf 35737416605737) (lf 1053955576194228418) (lf 59930565189677) (lf 3424633)))) (node (node (node (node (lf 4899282953) (lf 98967321215016) (lf 4899282953) (lf 4899282953)) (lf 3557187619) (lf 7449747535) (lf 139104396091597)) (node (node (lf 120407060603027) (lf 1572928) (lf 120407060603027) (lf 120407060603027)) (lf 864792845495992488) (lf 5839167561) (lf 140754200363192)) (node (node (lf 29140078370853) (lf 138554169589866) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 9298167940976811278492) (lf 3449251)) (node (lf 1053944578930204834) (lf 125908377215173) (lf 130307766132933) (lf 3457357))) (node (node (node (lf 1695919) (lf 100067638165556) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 1712209) (lf 69826438324303)) (node (node (lf 12684894365) (lf 139651399532616) (lf 12684894365) (lf 12684894365)) (lf 68723839311931) (lf 794697) (lf 208915598639164)) (node (lf 1026919682362613922) (lf 35738221944865) (lf 123710025195727) (lf 3391763)) (node (lf 12685025453) (lf 5436416069) (lf 136905372803241) (lf 3195235))) (node (node (node (lf 5704687637) (lf 105565330604086) (lf 5704687637) (lf 5704687637)) (lf 104465886920854) (lf 1080987069898670284) (lf 1657386792662171728)) (node (node (lf 12819112095) (lf 131955757547606) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 14832853195) (lf 17249067231)) (node (lf 26940786663461) (lf 141300197728417) (lf 6510338141) (lf 3260715)) (node (lf 11879702695) (lf 50033081278531) (lf 13355938164705535475786) (lf 3408241))) (node (node (node (lf 118209782145171) (lf 117660227125306) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119913) (lf 121510330671253) (lf 9445818464107210014896)) (node (node (lf 105563922088092) (lf 136354475212896) (lf 105563922088092) (lf 105563922088092)) (lf 69823350956091) (lf 68725718556701) (lf 141303956250849)) (node (lf 8560118009301034107016) (lf 13624729795) (lf 9445746397716005126304) (lf 3440955)) (node (lf 11215908654132681343016) (lf 6241755211) (lf 62129722662989) (lf 3539321)))) (node (node (node (node (lf 630813) (lf 109962437656616) (lf 630813) (lf 630813)) (lf 3691405331) (lf 100949364644900102929465414) (lf 9298240007368016167116)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 8120967255) (lf 2072763)) (node (node (lf 10773348923201055662114) (lf 139654083887216) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200686117023) (lf 53332690034775) (lf 3178765)) (node (lf 3020251173) (lf 1026937276696404162) (lf 129757943210180) (lf 3424597))) (node (node (node (lf 5570207763) (lf 116560312827956) (lf 5570207763) (lf 5570207763)) (lf 103366241058964) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 14832607389) (lf 125358553464916) (lf 14832607389) (lf 14832607389)) (lf 68723570860077) (lf 1794139) (lf 17249050845)) (node (lf 30239321546787) (lf 11806208974138999439392) (lf 140202833862871) (lf 3277083)) (node (lf 15906349229) (lf 128107132035271) (lf 1117024664621449384) (lf 3457381))) (node (node (node (lf 117110136283283) (lf 119858981978166) (lf 117110136283283) (lf 117110136283283)) (lf 3825655861) (lf 5704933443) (lf 1657386792527724592)) (node (node (lf 14966579355) (lf 123159932829786) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 1810525) (lf 141304358969585)) (node (lf 10920724719606218129416) (lf 7121298999747529801888) (lf 12986944728738600452128) (lf 3309873)) (node (lf 12819226795) (lf 12175328513094859710530) (lf 1071986469458493610) (lf 3359091))) (node (node (node (lf 2214780949) (lf 1523770) (lf 2214780949) (lf 2214780949)) (lf 8120705081) (lf 120960574849172) (lf 9445818463007429755056)) (node (node (lf 6644080675) (lf 128658162139236) (lf 6644080675) (lf 6644080675)) (lf 69823350956063) (lf 139103322218715) (lf 9482770506747171700960)) (node (lf 58827831861283) (lf 55531042021443) (lf 6778806339) (lf 3350935)) (node (lf 106114751783081) (lf 100344827939109294114947140) (lf 68726792429613) (lf 3391869)))) (node (node (node (node (lf 1679533) (lf 123156577386536) (lf 1679533) (lf 1679533)) (lf 33538930286629) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 6241394717) (lf 119860189937736) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051482) (lf 991319) (lf 1925339)) (node (lf 99517413499043) (lf 7084410014100092207262) (lf 69825498701855) (lf 3293453)) (node (lf 4094009381) (lf 113812943986883) (lf 1062977070777794724) (lf 3391835))) (node (node (node (lf 10134659219) (lf 125356405981236) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947542) (lf 123709085573321) (lf 1144046262788374734)) (node (node (lf 2080595991) (lf 136353669906516) (lf 2080595991) (lf 2080595991)) (lf 68723839311901) (lf 52232909905947) (lf 2089087)) (node (lf 100616656707747) (lf 141300197744829) (lf 122610245099727) (lf 3309861)) (node (lf 7449485359) (lf 936859236700815496) (lf 9150666052578913616040) (lf 3441003))) (node (node (node (lf 1237015) (lf 128655075131446) (lf 1237015) (lf 1237015)) (lf 66524816023607) (lf 5839151123) (lf 132507192074449)) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 68725718605909) (lf 141304358904001)) (node (lf 128105521160359) (lf 9445602264933327044768) (lf 141302345490641) (lf 3473717)) (node (lf 8781505959783715651750) (lf 129206375243971) (lf 62129722712141) (lf 3539315))) (node (node (node (lf 1269787) (lf 138550948364346) (lf 1269787) (lf 1269787)) (lf 136901614297269) (lf 52232641470487) (lf 203416228479026)) (node (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 121510733455517) (lf 9482770504547611443392)) (node (lf 102816082665643) (lf 112713432342723) (lf 13060772240729089523746) (lf 3473729)) (node (lf 132504104607917) (lf 15906513101) (lf 132507057873101) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p2438259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b1e1558358958b1b0c561c51509052b061d08482957f096441b4abd8b5e1a2255dc5a90d111a3e2d9868e957316cc3464ab7893e22c255ac53509050f8e1f1837095671bd422486749563194435689970f9d27961c685968c3318344f246178c2e007c30c437d8b0e16342bb837c955f1a4c45d4aad84260bf414f4aab927a1b14554c2ef109d186e00e801b0c350c8e06c80dd09090c86191802b06412a9e29486c69007200c49e4aa58a1a142c0104aa38a0e14240104aa181ba0c9254fc235046202cc02e4a9d8d361a8c4404a9b90f20abc44847d98fb219fa54cc1f90c7619d254bc86b094221ca54ac20d04162132549c57512011c8e3f8872295230db41f34a8f841a088236bc6d70d0d195e0f686568f2f1fa43cb47b58fd21ed2546c6db0d152a261798a8895171bc44e54a89841628741298a84950f16843464a858ff61da411f4a83824e0592540c11304491dfe3e9877e94ff297c3a34a7d901619543e9c7d50fa529ee2d189e094f30bbc3624a778bb61e0253ac5a30ced1c9e393802894e70bf410986c714a608fa3d5c7ad0f5529c62ee86aa94df17642cc4a6d856a1aba3fbc26b0d051c3638687f7143929ae0828a3a8fcf1a0c2f687e694d3297c35748038c9e1f3640188050f99299e4f986ae94cb1aac531c9f30d8529863f3868294bf26dc3fd4a5b808e296a52ec057046d296e1b9847494b3188c3614a578bb2161252ac04f0449294e40487698fd21da23ebc2ad053d1c5638a87d70cfd294615586ae949f07b43284a4d8c4a1b0a524c5750bb6292238bc01907aa1e2438b4a4b929e161a524c62514921b0a3c0c5750b0d1c4e38987809493200c38a8a478f62161a522c6251487146c3614a41926228ba51fc067147b084c11f493192621ed251dc27f046128e621c864e88bb11743804a3780ce28d6176823e9467139c3554a318dd21af2517c5e30d5928b62ba8a2b8bb61612382c7f30e0925164a280289453082c11f42f181c60bc419a4a27809a088a512c2ad0665288e135820d055a0882381c5db0e0524ce38b80188fcf24cc3f3470386f21612380c7030e0128862f186aa943f0c4c1af4a1d85761aba50dc04f044528662c289330f691f2601486330e561e9c3e44a1792f6161a50ac2ef0d911e263f8878885cb0db41fc839885c70b9400d82e294271abc3fa8715100624f2508c225044e0944155836093b7111c4ed498385b6260a507c3ff07f6165a506c2810491282e07685090ad9282620280210a12187a503c08d09a928162008392940710041cc47bb8e2a1eec3eb85cf097a19fa500c2d7046527ee29a856889130e8c244475b93f61d6a4ffc503071e11e24fec2f30d8927ee38689f98fca1a0a4fbc2510d1527d635589f392ee1fd24f8c51b13df0bcc3634799900a1e623bac1ed02ad0c1e01483070e521f1c3ba49ed824e16942cc440f881a103a4d5c2871355261e14389868f530b1c118472d8f521c2e014870b0e5927ae15a829e93d309fc34649e786d60e9a4f2c60b00411d163f4874493c725dc3d849e1871e165a4efc60f0c2202b401049dd8c1e19da4edc60b0ced270e30789c293b30c4c4c649d792621d724eac3090495274e0ec803093a3168434349cf84fe1a2a4e6c9c90ef5103e20786c293970a2434549c98ff21d6a4e3c9b90d85271629684848f671fe43d949c38c2200824e0c9b90d8d26fe2d68686937b0e3c2cd49bb871611c23b2c765100a1de2387c70f0fcd1cce3f887329373200c38a87e30d0526de38787e70d0526d62d9897c93671b1c20a86c4936300a404487250e6b1fcc39a49ad935a1d624d7c62b0d8526b638a88030d8d26ae100835e935316ac2cc49a7872200824d2c27f04951d1e15786ae8e231c443a349a38cfe1d6440287d693430e14238499f8c2a00824cec28d0d11266e3ac871510061b0a4ccc0ff0315265e3fc87f6932b136c38687f70d5d264e3798686932324fc3ac498f8a321b1a4c6c27b0495262e29b84849313150c245498784020d824c2c71510061b123b1c7130ec5260e16c8020930309f4126497f8dce1a2a4bec28b0d1925ee3db875e92f31f8c4bbc80510051f463f387e90fa125d626d86ae8e871f843a1497385061a224b8c29d0ed71c543b5496f85061a2a4b6c5a3071e0f124b5c5390ae125a637085370ae1259e13f824c92cb1bbc343474f8f8e1d3a4b1c20d056a08824b0c6d90d15257e02b847292bb0b4c010495b8416200c40487150e1e1d643bc876904460ccc03b823e92b3166c2cc84030c1a00824abc59b0b32100c1c949558aea176c2e849538aea178c2e74951900a1eea4a7c7b30ff21f924a6c1050b39252e02382248f6f1c443db494980ce08fa4a3c483123d2516392870780321c1c38c49438e06012c380c7010009250600280190e021fc438b493f900a1d9249ec2fd0d8924ee2f6893985761ab249bc00500521c143f98724926b1c9401449338d5624c638787fa924f19fc34187d7100a1f8a492c927124924be135884e924f249c4978127109e09d4408492f924e098c12f8127102924b648f8471071e24ae49588c7095a2272495c49709362282494c85109362152493c25104622496491884f04d620ba491c25904be20ca490c8c9092e239a48fc91f124222c424b88b49243128c24888c6923f22fc468848d11dd) (q (ReplayFast.packedGroup 6 0x24f25d3c72f1019170e2e18ba6975709bc5c4c20d171111a633c84690b112ea64bd822488b3115c22c8700974f129445c4ba5901a1c4c5d1c2ef17430ab457c4b9f809e22e25cec45511712e6e1778b75855a2dd436345c38b8623a25ccc51500be12122e1c5c310812c9e13c868283e707cc5934b9196f21dc4231c46300092e0617782751381170e2e1894c96c30bbc4e04b338d2623da4a6cb5d120d179659e86828b87208c484894d1692241c5c08b9111ea044c5248b99100e170c48289bf1205170e5a086c30c5e1b1c17f8301022615d42e08b330ebe1d643db87310b0e16242f285e70b860dcc23884d711b6131c040894496672e6c3618623041a0894023890508e611d4345850d0a162a941ca836b1666120c06d8549083a2d844e1867303fe223a5cccb9111ea2e645cdc2510d1624125ccc1130aea083452d4b4b9696215a5c8c26f041a1a0c3f288f50aea044c52dc7b31392162452d8224929b23a44a689091703146446d4b798af611843b8494d97022de448d88f3123a212c4a684ad172222ba5c9c2ad0445253648d882d04de1a0c3f289c9041a2e4c1c7847516f6011c55282250c2a25325c9c91b095a22ba5bcc8e91702241c5bc84b1108d2e461c78471154a18542cb4b7997262de25c7c1050b312de65c8820d120a208c5bc84ad04de2024452875d071e11c423a8aa5008e185411281050b3d283e507844a96f31b0c311888f16f21824336866f03fe2a945078b8e97270bbc5c986c6972f20a45b38912972b07b41984b9197222e4e404870f120a2d3c4114b91920a12b45bc85a311492e3e4c186bc971b11c435e8b8b8722260a5c4c2b1021e08825c3c1ed0f212e1646d8b838a3223a25c0c8e9126f2e04343408388c611840418936970312bc5b24b7f91060a0c4284b7d8b422d9421c890296f711cc23880470b1e088c15586bc96f32d745268902891b23cc46a848d11852dde5bb88b5091e22825bbc48d15e92dd657c8b738e2620325b8cb69115d2dbe41e8b6d893220e25b5c5a10b312da62d3868696cf07b4133833096cb169c4524b6385fa08fa5b0cb150506224a5afc69312152d76349890096b7246c479849711a92d661c788ae96af125c4694b558b0e24d42f2870696a70c0417f894496a324145a7c26f0d052d36349890c96932d244654b4b92de22225a4c49911d12d1e0428940968b08343b84b3f967e021a5a1cb43116a12644584b43892612944634b4185de26b43cf4b3f8e6a24d259ecb3d04ea09ac4074b3d902a09bc4194b3b90121c3c59cc683166f2cdc131826f105d2cde407825910211e7e156879e966b084c11e4b3388ea0dac2434b3191de136c4704b2f883a109c1e1443785da0abc1984433886e10cc4a24b2d80b20b541194b2b84ca09e44084b2990be178c42d4b2784f2003c0ab48e591e6136c4724b2581a203c2591c61900420e442ce4b21884e108c1b84b1f81d2155a58ec42707552c6e47584db11b92c3e5548b0e96330bbc17e884e95531b1c5858aa896272c4c58bc9110bc623fa58acb0b10c2293442f4b1392222c3447f4b119526178c2c24b0f90d227bc4264b0d8aea1612402c8051216178c47c4b0b85fa1b1a584c8f3095e22ba583c87710ba084c17e829c960b00ac2a54b0381b601d2580cb01096612c44504b0191de12bc4554aff87160efa3edc7dd0fb52bee139825d102120162ee85ed11ed1fe6414887d108e1f6447d47f38962239a3f8c85b0f5e20ba3f4c06710ad1f76258849f118d1e2e3c587dd0d551f8623a80b508e11f7e037824a8fbb1ab415a883d09b620ea3d6c0070f591f6e477849911a11f6615a85ed0fab1ebc3e3c9d70d591e3e00e809281ff03fc3c747af8226258a3d6c0570f4f08d411981b302591e2e3c586aa8f3f0834133811304411e76176825b06611e460748273066d1e3e0d4812a8f1721cc26d88708eef073457d40198eee0062014c7a700511c763e3871c8e131f1c38440058fc2001239ec7e10e7915fe3f9857e8f071fcc3c5474b8fe61d2a39dc7f30e751d263f887488e571fa439547718ff21f6201ec7f900791db63fc879e8ea71fe43b64731900a1e720d2c78303491cbe3c187708e431eb439044178faa105a1fbc7d507ed19fe3ef867e8e571f6c33f47298fba19fa2bfc7af0afd105e3c8841687ef1e3c1fb41a58ea6069201ec72f00791c86398803c80531cac014471d8e5200a200cc72100311c6e38d80188e131c7400c40058e1200124adc25712b524b6340892c933b16a44ce4a0b8dda282a57ec5a70d192b460d48ad095930a1c5644a9187f22a4257dc1a7040d2be6074826906652bde3788abc95eb125444d47cd8f9a1b12579c26510a519d6215841d0ce92bae337841f0ced1f063ea87c08f7b08843aec7e90eb91c963fc87bc8e332bbc31780290e4a1fcc38c8aeb0bd617a400c460187060dc22ffc5ff0c020082578c0a10d5d1c8e391802895df13ac576c2c30d5d2bae35686ab05860b04274801895d3072c0e4823c95cf0134161822295cb02841114ae38966226a38fc0190f4e1c7a570c49b11612b7e2ee86ac95bb226c25688b495b7136c4594ad9851a1a2a56bc5a90d191c1638280048f0b1f843c24ad5837a06ec11e4ad38bb622ea568c0ff02612b3e26d86aa959b27cc3564acb8742121a564c1270f51) (ReplayFast.packedGroup 6 0x20ac5cd851918112e6e613807917f220ac3738b9b1029309e5d98c27120d30fe1368a2717121c1a61ec2ef16cf0ab45b34c3b85de1b1a613c07917f21b9c613880d0e262e8c4474c2784da1b8c3738c3b041a1b1c36289b30a32147c44488df055a2e8c613862d0efa1c743ae8737144e088c024808898771b9c61cc2ef111d30de23984711856016c1b584d5003a1a7c1f3c42107cd30d645f84a511dd30ce3a4817a9503011c5404c31969e24625fccbf911d1177e21a85df0c9d30be615847287df13141f784ca873b0e742404b558c5e2d52616c143049130ae053804100b5309e10682ad15f20a7c609c7530ef5302634a881c95cb08345724b5582262d525e5cbcb11de12ac45a4c0596e230141f8870695cb0acc5724c058d822dc43278bff87ea1c1a5f1c74b02f52f861b78421074d2f2e25284b1117d289e10682b3144d2f161068bca97730adc356819905392dc618082ff126901e603c884096c7084c5b148e585de170a150c4b11079086614e82a1043202222e1c2af0aff03a419940798b8615fc03c88e496b30f2426148e5905a09b44168bb911ca29b43fd875d11e61ebc47f8b59123612bc5b84bb997c623ca03cc07904a2304c136807895b7139c56d40798afe170c03c881f103a309417e82ef102220546028b7f8962207a03cc07911d100de3a9803680f315fc2e18079184a2f146048be096971b1c4038997177101e617e82ef17fe01e43b1880114da136c5a5407997fe0bbc17f82fd0602083415a8b890446309c26d851914da1ffc3d58c0d095e01e45bf4c2785de0bf45a54bff97c2083415a8c2709b629b43fd875d0e1e088c3d780470d062ffa614c38f08e9309e25888e0984b136c28c8a6d184727cc3634be197c222e205fca5f14d900e605f80390111308615a820d183f088c0238a6d183b135c239457f8afe242260dc0c117d92d66461820d056a2ef447f8c1b0ff61d741118047095a2d6423a4c1b856a2ef447f88c314da135c2568bf5115d30661068bb6806f00d401b82a30ee2070c38c457f8afe23a2050c20d056a29b435683f512e2305404d80a1053e305e111875d0edd305627887090f452e9605089b18eb6088a2bfcbeb096e170c2bf8ba513620944609c2710d1620a24d8c20d056a2f144d886c71012201c3ae89970ea62a3c1118a6d053e0a740cb80f5006a13a438d871f0e121cf43a88737022e02245178c11804605ea4d8cbc5041a0ad428f851d1362301a5d2c26d174a12dc5e28c0998122ee610682b514da135c6038bb90d8d2f1610682b5178930263fa897718161b1a603c54f14d92e96603826d041a0ad45d2885318122f1657787fb0fea1d743b58bc4981312dc10682b518121b1c40488070eba1da44cb8753047e29b414f80bf09d22fb2604c4b7041a146c60488b1181f265c5ec4ba5896e08345d286c7181a302a5d2cba512de2212606caef13ae2b9a605c51d0a3e083415a8c0913631fec3fa875d0ed625dc111829f053a1b1402489b09813147428f820d056a29b435684e912e21c1c38f89350f8630243628809100e1d743a98bed053d302610682b50c620714316829d0bf21dbc3ae87ae92e308344b84c07896e22fc1378683041a0ad43f287e3132e27243a9897714da2bbc14f86c709d2147c5f6457f85fa0bbc2bf8811102a12c4602c96f10512c462e08b10980716844b9457f8b862fac136857e97ef2ed4113457f97f20bbc17f82fd060212dc10682b50afe1d745478b8904461ebc083804715ce12bc03c8049180611cc26b8a6d0ffa1fd43ff87c10ed61eac1e58b7f8aae10cc5bf457f896e1dbc3fd880917ee29b43ac854f095e1b0c17782fd096e15fc3158b7f90ba1a2c1418b7f137e224a1e5c2ff0602083415a851d0d821c9c49a80050e0e2f0c1e585e90af6173a601c853110a22dc44d828315f91c662e3817a8aff0bfc180871d126a1cdc53684e9056a1ab457782ff060208343838719033217dc151808900760004001857f0e292fde3fd8bf698030e3c2cf4bff91f611d45fec38f16012fee23988be97f312c44824bf790121dbc53684e915de0bfc180820d056a2a3c5c48bed020e1c1c38f82a3126a1d4428e817b0e321b0a5fac38f08e12fce5478b8917e3041c4a04bef871211c25f6c20d1712088c38480350e6e02225f5c4a511d12f9e10682b517d226cc40488070eba265c3a98bc9171229b414f84ed17ce1ccc4994be9841a0ad438e87230e6e2fa453686ad09da13bc4998971971206644b8875897d308343fd87f50eba1dac5f3829e80a301441134be7841a2f24111804b01112f960bd82a297c709b45f0c4e714da1fec3ae820d056a286a5efc5790aee1c125eec8ed0c4a23aa5edc10103112f663b38807047e2e643634bcb855a2f2a5ebc89905da219a5eac2250aea268a523c715148d2f4e22b817a8aa7154c1994bd1912229344494bcf8ca2193c0f284328d131684344445788ae2f362bd872a9797013c57c89cd04452f2610682b300a2088a5e3c0d106b92f161118099053d2f0e39a874b02f60a8c01a808897831d2c49a4bbf8c0e16725aac5750c622d525dec1130eb62a3a5ddc1130b192ee6404875d176f088c5dac04708e5170e2e18bb38d2a241a4d8c1c513612ec6292852316f22ebe2be8705126a0bfc31886c48b87170c4744bad8c4a))) (q (q (ReplayFast.packedGroup 6 0x31ee255889a98f314545a64c758a2a2d343498c73914e129c45d4c6b85fe2f2631686c4969b2d34505899f8c26267a5d8c37914592e3624d85210d2a227a524c6930d2a23722e6cc47176222ac5248693121a293440681730d2624343128a4d10161f4c2ef869511c208344038b790eda1d4c4048b8d18d622fc22a872b0afa2f240d2893316a617343808085054931ae2818c6f169a176430986150c9e00842178c05815a15ca5c6c69511c21a4c486843107a2193c2ec8b4d117e11540d2857d0e552d362818b8c949323ec0898a4917622d325e4c20d0566020415185cd09952ec6349826f0d061f8c4bb8a4d175712cc45349438aee15e44a147ed922612cc45441e983d2240c3f6890496ab1f3c32747ed920e311c5aa8c470a2a083413786830fca1fac3e987e312ee27245d58c6b1792319422a8c050ee21fb4242805f18e62ec45ae4c7388aa083402580850e4130163b885230eda1a4c466862517621b140428c0516a60f342644c6b84de1a0c3f289c90f6608346358113044a011c637869314ee22ea637c50308e531ae47a8c6911712d56290849116a9318631286c496ab09bc34187e5139208345aa89c10a061a5446c8b9782262ed41124b5598d2270634a88b289bb124445e41e9988e27045aa8906834b132c2618085010213744a041738562043c0f481730bc20692028c20d056601424a1c20d17122f241128943126517be1bd85ef17752d56482826d0d061f8c4bb8a4d16b92706489891504de27045cb89c916a92e5e13789f896ab09bc3d989c704de289c5c4830116aa2d7e25588bc96ab31a45af8b5511f127fe62389ff18d607266378c7318c2083463a889511560bbc15681ed001e2e5c3be877b0ef21d143ae875312ee055c0aa8b89053e0a744d986c5020e072463bc0c3079531d634187ef0e2631d4636888e98eb0bbc259888298e73184106891311260bbc15686830fca1f8c4e4875312ee2e245118223053e0a744d986c5020e030c01a8099038a00a438e89350e0a1d4439b817b16f20222637cc6118de223c638c2ef18da2dcc3634c6f92262e044494c6b8dda318e48c8b4f896622b24ffcc47169e318c4ff86f898c309bc133889493ff27fc106826d187231843418895172e0ab45cdc77d0ef61de43ae875312ee2e24547829f17360a72630c26d041a1f943f187ef0f6627244bb871313661b143168c650a4a31ac636888d126a318461f4c6d855a2e52635c20d18d222e460482ad111d31a62818bf498cf22143cf88b698cb1a5446d49ff922609bc44982ad177a23e410686830fca27241118c09008e27fc45e4c3189e62fd25a7cc650d8e2024406870f0e2630c43768b4f172f22541568b9698cb0bbc4478c638dda241a630c1130bde08942c3804917bd317e400871318b915562aa833298bb09cc4724c5b895e20d253ec62d03ca29f262cc4e90be21aaa275c4eb05721aba62bc2b70be717cc3564c5583421ab253eca7d0d89314e13980e90669313e1b683f90729311e6238840989712b441a457f85de15fa623c079121130de25788f2937b169c4de4c17841a3022608c57b0009302e48d84b111e51c6607d871897db083426b84b908e60a7c0238c16973f1d741114b4b8e3e1d4415a820d169501e603c88e8973726cc3628107018607141e5c9350c4a2f8a03cc82317362fe403c83cb173e2fb437882b5041a30dc4428c0b16e930362cc859d0b4e0e4a5f6cc2517da302c36349d793ae29b25f6c26d041a303415a8809100e1d744cb87531812258c5c48a6d0d5a0a7c14e88bd020e13a42ee871f17da1d446084b9f856a08341778b9f110a30de2738a6d183f1fec3ae8c0984da286a5cfc6f118122e7a60dc9d704453026106826d181a146415a8c0914da1fec3fe87f50eba1f043b5896304462e246254c09841a09b460686c10a3a13a42738551189e22f25cfc2b5041a09b460487fb0eba2e7c1114c09841a09b460682ff056a29b435684e909ce136c45e85dd0be62d4c38f862b0ea21b0c40488070eba1d4c5a5c9631836307a1e5cb9b0d4e2fe403c83cb0dfa2d2c28a85190a363024605c20d04da303428c8c0a98130bbc4448887090630dc13684d709fe29b43fd875d0f5e258c44681050b4225625a5c26d18722d2a1e5cbf9173601e43788c090a320f2c46f85190a3a147c106826d181a302c3608c4716e21fec3fe875d0fa630fc5c485f1179d314634f885e9893279c23a4c078d3e23323a7c1e90be619421e5c51f0a321bc415a820d04da303462483cb180e1fec3fa875d0ed6088c4b18b89053e0a74024810701121cdc3a789770d8a18b4312817a879709b41068c0d056a153c53687fb0ffa1fd43ae87c10ed6088c4b18b890092041c28c83ca989f2dc45a98c3f03d217cc3af87d30ca5313661b84829897012408383ca986f1214239803f186d3126106826d181a146c28c8515119e302c241848505fa2184141806f0d1a30dc27f805b08ea0ecc6134c47852e29b4577878b09d217cc5a94c4589b629b2621c62d02f6310638f8750983f0a8c083817a98132e6c15a820d04da302440488070eba265c60f4c1d808e3072604cbf9173601e43788b0b10ba310413687d905063024257868d16ca228a620cb0b04da21841418c09184f12bc4544c0995fa240c3ec88f4978b09a45e24b9b984e) (ReplayFast.packedGroup 6 0x834041875d08ae088c0258bf281071dbc40485c480f71d6c45e82b5041a153403d87fb0fea1d743b5897712c6088c5c4829d053e1b144d98107008e00d406181c50e4e00a4002847f0ea2237c0bd84bf179901ee45e82b514da2fb40504037856a083453e80370d8e2024403880b132e1d4c3e98a6d0d5a315c14e829f0be21774136875d12c6041c04d87450a9a1c7c38387510f2a05ec013862d03ca070453b8654806f29f413682ff06020ad410680370ff61fd43ae876b0e6225dc4b1822317121b0c52681070c5624d43a5817b0546026401a870717861c14271808316b100de15a86ad0bba17c45368c5705fa0bfc106815116a61c6c38f862b0e861d443618809100e202c3a2875d0ea6258c1118b4b020e00dc0028461079e1cac1b484170276193403d815482a30bfc180820d15ca026c3af87590e221dac4bb82a30d8618ac3258b33020e03e40a84a7d856a08342a687f90d8e202440389970ea629b43568bb9053a0a7c53e875b84ce09543ad4a7d81360fd438f87c30e361d7415a820d0f5e258c11185f9020e00d42e380051722115c60a47f985fa0bbc3adc86111260f2e379896e817f01a4623875b04da1fe405f82b5041a29f429185250e5e1fec3fa875d0ed625dc4b18b89053a31ac362810707951cbe2928523056a08345368c570972138c272829f0e0e1cbc49a880d18d529f605f8a7d056a08344708b4d0ff61fd43ae8a81044622fc023847e969b02fc15a820d0a9a0284540875918112a0615a820d0ed625dc14f8c6b1366030c5f447f984da1fe250dc5ed0c9d1fe605f8a7d056a0a5c3fc8a810ec6200453686ad18ae177450d88e10a462952540ca7d0d820ad4106854d0446011c54087fd0fa62d742918b71169a11d461f838f0be222ac21a864e96bb0834111804711c211fc5a6cc09117d2a065c482b5041a29b43568ae50be21c245a987a30a4630242784a7d856a083413786830fca1f8c4cb89c90ea625dc53686ad18ae08846358ae50be217740838a7d053a310c3624a7d95ca083415a893316961d2425c8be48b8b0a742e286c488d7083415a846b04451d6e03482b5041a311c2a680bf0eb61b1c40488070e8a1d744cb875314da1ab462b829d053e17c42ee826d0136258c083870712661e543a4817b004e079453e81c114ef10ec00781548eb709b417f82b5041a1d6c1118b89008e29dc40488070e1e265c3a9868314da1ab426b8ae50be217745a584df17f529de3ad86c3120a18ac5c482b50d061f944cb8a6d0d5a2b942f88b5294ab138c2728b5294371a7c48649f78fea1cc4261475b856a1d643b1897710021fbc36386c3149a29b43568c570d0618ac48685f116a613942e6c69f11c107260168074817f244c13780bf117a1d6c15a8c16817f09bc15a820d0392088c02380bf08e50726137875a817f135c05f406980d2208a0b9c269143501a60e4820d188e05cc03489f7122a225c17782ad04ce1732524c419089927de52486e50d2a27dc52a89c90ef6223c1778c6c94ab083446d8a771502319c52a82ad18112956106888d02262952540c20d15020ab4111804718dd2a064468a8118dd29de29285231712083453b88b908aa223c17782ad18da2a3c3be877b0ef2041c395875312ee0a7463586c50b962cce5e0817a94ef08343728b330d0d29264498267055a0bbc106869511be148c2928a490eb227243b589770ef60a7414f86c5066212fc0e281e70e2a24d42e580fb17c52926372868704ce0ab4106879f11f22ccc60488bc80d301a448349ff88e611d428087bb87661cb61b5839488ff13cc239406992060834034847f10121ed43ae872d128223d223fc20d0de625bc034847f127a18945ae472d8d2629da295c72d0a5511fe42d8b8d0d26217c31285750bb625043dd87b080d31bcc4fb86f30a2a25bc10689ff10121da4034847f05fa08fc02f8485119511fe379813992de2172034c7690a52149c2908a49171a0bf411f8b3508fe01a409c81370e4e304439549ff8d2627fc28a86f312de2404312893d10a22d345cdc4a910a52e3634a885682e705cc5c68902972f15b42b9841d08992e36447826718e12dee25488849667140c5bd41738392311c4818173120d29de379896f11ee217c0898255044a011c0278c6f117525060898a7682e71a4c557869510121da43ae880d1016201c3498b330de61f4c4b7890102e6189410688a511b621742ef8b7905fa095411f8b3500c204dc5138940966727fc47a81130d262abc54988090f6a161c2ed8900955f293448049ff8de62da20e4c1c91045250e29c87ed8a6a00c2234ca2d03d3278c52641c983d211a40e445cd973631b2234c1e913fe1fb46318c470b9a145423488ab128612a445f47298f6e1ca24a1c503169a282c2b48c6f08e2016c1fd8009072917be3e9864e88d3145413786830fc625dc5c68c7508d21894362893d0bde232442d89431146129c45b4943941631bc242806f00b517be13786830fca1c945de829912a911a6137868318ea1f944e48b3308d2129c13786830fca27245998aae88d308344e487b31146226c08985ef044a11a44a18770966709bc1068503172e2cca63ac26f0d061f8c4bb87eb0fa631d431286c5060231e463d85df18fe1a5463e4c7f8a4609bc34187e312ee31ac3f289c9187e24d263ec4a71165)) (q (ReplayFast.packedGroup 6 0x94c1768a2496bb1454217856896a30aec02784e716a12d662d7828e96a3088c3ae87fb14392d3631787229697103c21d40c7860a08fc06386c68be70b042f9406580ca08fa599c5d914c10f5611a8339046d0d8e1b183d495d31c243b982c4813b0cd404e8330950b18ac28e86c295030c0c57486c494fb0bcc11e4a4b8226292c34147018aee15e43804a778fa619423e3c7c7044529be0f6879c93f71bcc4e549df8e2a1fd23c0c1150f01270630386050041266e16e82df004126163fd86ac8fa3193c3e8868292e3049c2cc496d8576099c089879a929b0bcc1058a8512711fe62ba86250b0a1f2e52787a18f661f3a394c5750e522502072c2bf01ca0cda3cdc7b50eba161c33dc67b0441034606880ee8edf1ca42c2475b824e1d2e3038605046208d405980208e8b17dc35647438af2083c3b8472f84fe0922385c0d300e5195602482110445192e3788c0288d711cc23a80b7134d115e596895c827316442c9840681f703ec32a864a81f70a5c07d86a702720b8c15a820d002211ac2558c090ec6200422b836488d724141368c47052e03ec353813905c61c2c259849f1136227439787fb0e1e11aa397ca6d09ae11cc23880b300b600fc24284870a6a279a385c01104da297c22bc2b5017e311c53686ad09ae176422b413982721956255890482730bbc44781390c9703ec15a826d0e16192c32a84d70ff629b2385c8bf177a22da32ac26d0eba1c3c3d7868311f5192e136864b0ec61fbc319464b84da192a326c99713923082325c20d056a2eda09cc1390ec61fbc5a846338d0624122f7c44113f5171634f8a9109a912d6243842713cd11f6259841688d71a0c45544578dea11242d183c30ae619dc3368429053703ac0cbc1fb006104e662380bf0dea004413680fb056a0bac1068963044604140838047009204e414d819708e611d42828501004207fc1ae855d0ace19cc20984830852279a20bc49d11a1104e209849d1195104e45583f7893e22720cbc6190a0a065a14dcae3117d04e637a830105d611242d1829b0b3217642fd8619032e04e435688bb09f203b426b87fb0fea22cc2b8872b0e6225dc28a857b09861b0c2098bae82731bd417585d90bf618640cb86ad117613e407687f5116615c44bb84610a2a1c14361862f16e103ee05f8c47027203ea1f7c37308e104e6177888f0dde0bf409c43cf8cc615ca1e4c5230d850a6629088c881f70bbc17580bf041a311c07d84ab1232225437482990556260c28384470c1e15a42b98515069a19cc311899b18110a66027826d0d2a1a4c470890d08aa0a6447d811317a90a6614c85a306cb12a445542b3888e15ca0cbc6f50c3203b40cb42998dd2182435e8aa303fe0d742b3867681f70bbc17e82eb017e311c07d8919117e218c44a86e90a0611cc14c898305b6111c2b9834b06d2092a14cc6e90d7a0a644e140fb817e311c07d88b904de08341598bbd06ca23f4341826f041a1f944e48223008e11d41c78b4e86cb09bc1b242b384de083415981130d061f944e48225008e31bc024820d13920894023847f11c6148c5b88bdf14b50ace155851505661ba42818c6f0ada277c35e40fb84de0bbc17e82eb017e311c07d8bbd079223044298885116e1ba43048693079e0b644c18aa3088e15cc2b4834b069a092433981db0856191a1e7c6e90d7a2a8c0ff835d0ace19cc31189c6879309bc05f820d188e0d941378bbd05650d962818473008e26c2159c8fd00220a6c5a742b183fe19ca14dc44912d903ee13789b701f50a66056819786ba19942b940fb84de1a0c40486c30f7e1e8414c829b05620acc17f83010c9203ec0cb8b530e161f2c1f786790c660f342ea83f5098d065e40486c30c5e253207dc365032e0d9407d87e513920aac137820d044a044c25983c90dd21af434a860911b10f2647188fd186222b20cbc047032d0d964e088c0832f11cc07dc50309e6238a05fc025104501f607a819702f501ee03e822680d317bc3fe403781ee045a012c069188e02fc01b807b01f60092050c9850fe900961368024804f026c60a402581420ad4106802506ca02841e48759004d0f2653684df1501009e050846b14d9009601280270a462f9a0aac10514dd028615a820d0a9a055405083658ff61fd43ae876b12ee258c5c4829d053e31ac362810718ed028639780a082ab148c4d989f3014103ee03d80fb056a083460f82ef05fa0ad453686ad09be17740aa82ef11221a7c44441558de605544b78c5081f709b407d41518de615a207dc03705de0bfc17e830100f61a0415a820d0a9a0f3c07d87fb0ffa1d743e989630446041c023847f02a20554291852116e21c8c3cd8c3f0be2012438283c908c21cac25a8365086a0fda0aac8890796215a0a8cb890d822b940a885f107e2193a07dc2fd05de0f3c17f8515056a08342a68a6d0d5a315c26b85f10bba054404b84e515ca026c3ac876b054605542938b710e9605ec07d847d0e290f3e44283cb10a505560aa8473090a0da601f805a82ab301c4624151982a148c5a9407b806e1fe403d875b056a08340a887fb0fea1d743b5897712c6088c5c4829d053e1b144d981070096030c0e28727005200143a88bd282a30ad41068a6d0d5a13b427789710e3e1c1c3e181510bf21ebc3ac876b12ee0a7414f86c51366030c0e2893482a3) (ReplayFast.packedGroup 6 0x1dea560c03100de050c560800c9afb05b40b581ad040d35ee13e8c989af300841c884709aef00740568d75889a15aa6b9c997159d35c60d682049adf048411a4d6d846a08cc3d3813912b92f260948bc90b392ffe0e78204969b18c45a64b8d89be13224aec2d512b9067615d877d0ff620245c68333127228740ce81bf013e2ffa6b5c5b31ad30a143464d6784ee099442740d18ae603442b44d65827e003236bc5ad0dad25ee4a0897b0f5d06ae0d5818c9ac714142ff4cc1932e1d1a629c1ed18a532ee08d82308aff15fc5b98cc098d704842ce4a558fca1f8c4cb897718d632ec52a862b079129561808c5714aa1c8c15c4cbb8fc625dc63587e5132e315c36389b30a4a1c8c49a8cbb0571358600883be81f30bb407c4187830e00c26afc13f0b7935762b586678cce15b26adc4410ad5356616582c90041355e1e689449aab0a4c1184ca98612092253ec6c513661f220d1c1a31951085612d8215026e29f26a9c4ff09f60082652c57519493546134865492e3049c4b8859b08062f226a7c49111a9097e12f86829a9b245c179889281f3097c07c4d4b8ada15c41fe844c81f303e43414d498dde26fa6a3c8e51a8b2f0420a4d43890a350601f80729a7f140428280208313075c0c44d3d871e2fd42cb859b0fc2101469dc1b500412bde1468af69a7310841b783e49a6f01bc1274d35801201d2685c0d31a1534ce05680ee9a6317744214d2f88d2210a696c53518670e8c2414b3584ca20ba52fc0dd1a3506ee52f841481f31fbc38987e3127e1f943a98997055e084c3a3841518ae2cd414f829d07ea026c2ee8933037603e46194d2b8b6219da036c06d001934a622685689a4f03ac2b64d25988e20c2691c56101da17fc3394d218282283268fca7913e6105268ec771100e1b32294ca631441120629486c7018a120268dc52f0061346620a8d1793e630ea68ac831042620ba51ac2531469344e4ef86aa9a2321d408988128fe31fc44084d0f90f617b443a4d0d809e33ca685c04301253426419882f1062341e12e82ed0b853416027886c95b72b6c45a84df11ad32660a08248934711544d1496d83b600c23fcc07109091e064b6882281f7086c07d4025829a0092320c5db0ff102fe35f80be80f3086c03c45e78bce1e0231fc63f005e19020d2c455034903ee0a680fa804b1afc01240bf843602fa03cc6bf00f12536129894c949709bc5254b518aea326238cc26916a106660cc871897b707545ed470b80861c2a601c043180504ae095859c9a0709ec18982489a030bf459a4cff800e048454f4cfd8db6272a67dc4eb16a533e636a868682af003c139815699ef001c02d4cf5953e32ac0038c1e99e70ad43e34cf1809e095c1114cef855e29ba676c2f312b627ba675c2b50d5933a60938ce7850e08c2672c6db0d0d095612a8113177625ec5474ce3825a08da4c2c2bb12da261251ec13f049107c61768a3c837b0ccc19b81bd03e1338600380fd153d337e005839899bb0e042384cdb86f2139c50c4cd9862628323a2c2b70e89335e3d9858499ab272c02d4cd38012016a668c6f1137d333e2d7868c8e8301d460f413b8e8204ea666c2f70d8d332e2f18575145e161c1558cc9820a08c2663c249198b03f40964cc384ea1a0a3e6c6250f9a293a660c51913dd32fe4f38486997b0aec105822299771394271870699730afc65bc4ef0d5d32d629b856a82c3165c2ce81610b7932ce31683030d8908a602782289963048411b4775801e09cc3ba4415855e1ab215ec2bd0661103620684150c9d32be3128a78995b07b419b4cab846a00fc54f4ca9833a0cc2653c24f02be092a652c5e30b0d328e2fa86aa95e327244cb82c315e208a250cc5ed1431328626f86aa993f1edc3fe893a8f4310e41bc864f0f4216124a4c767129126664bb89ae839b0c2413d801b193a029c05682a906ae1a840e689990461327613d8232993708043374a178226285c3cf4c998bb6173a60fcc1f0499325e05a8a05192b002402e4c1385da084c3ce8c1305392f2611a823101662f22649c23119230b341678020991f08d411885990b3602cc2018bc9836e008259fc1bd17910ae635586af0be20ae449944cb85160042231c405016e0082230c46108c5029626a86a30196029404944c38996130c060809b167d323635e8c8b88ee165411b4c89889215a2643c6f103fe0d622a9c6eb040219da2a7c5530a9e1aba2a9c8010e26154a0dfc6c5136602ec0df8934990b112437a8572990700643e285f89903160c33d4c7f8d06253c5164c7d80ae016404a4c7b8416094c11e4c798166016a63bc949119531d629086c298e30fe41f24c6d835e081a633c0a9012530fe16b8343187d318e056835c98a302c40784c43825a08c261fc0ad04652a0e1438a82984308cc11b828b0259307e5ea824a957b0a1455e4c178b5e25924ebc9d712c5301e2908b809807034c03a4bf38a4229325f8c6e50d0d2fb629286c697d301c4127404d858601341144be781d60d7a5f2c35b06ae19a437b40bd8a421b1a05dc0bb017a1b1a5f1c0ef0ae12f560ec814497a70a0c4bf4bcd83da0aec5584bc386621ab45e0c9970ef52ef6075856a838f09f411a41bb838e06ec1984bb789be1aba4f8c80913e12ebe2738a6c97231cf408b470d8e1a1dea5c6c2bb06612dc60878bf0944b)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c404870f0d060944718ccab0499385e6658e31092222ea173c01d003e0b9a6f3c3b306d60e5a099c6a30265327e4028c9f0d8e202440387b5132e1614356888d057620fa64fc8ff1096245c44c8c9f162522ae08f81b88267379c2e2803103ae274c09985930205105e20b88aa9bc7242436389791c55171606e80d50b8904ce34f869b03ae076401581331bce001c1b98a911c2e378c0814e49861e091437e868a9c8f23fc488891710ce096463f4e45893e232270bce1709a9378e082851505d6378c4844e4396e63172720c8ad095e23c271ac8051c6a23f271fc8fd121e11a448a4e3d900a16343568875056a20fa099c6a3026538ee0c281029c73145471bcdbb121223d436388090f6a16144028e35921e176c48a4e07892623424a7c91d129e381a719c903120219044474e1d9c3616c448f86f90ad1386e4828dbb1c3a16243db87eb1c62386c45c4e319036330c4434e07905a330c44c41339bce04cc2c98e070d3e2a42715cc47167221f270ccdc30d8d14c601288468267379c70c83b90766002c1b9839905ca383c00e8e07003e001c04984d50d3e14c40994e239b760bac18789090d8e202440387b5132e162443a88f711fa223447c82af15bd04ce018800705d6388c1908e2b0b6604cc14489cb067e01741194e2b820a001c7158e2f9b7624147138e1c9c5b1bd43394e2b80e6121a714c4a311cd389e28a85890f6238964bb86c705f70bec4614e2383ba14540e8810505d60c3c71181330b6638946dd8e1d1c421622712c5151b7614b44828e210b121fca711cdbb0d2a1454082811b1c3e16b4710858910ea23dc47e88ff111a23e468cc5dd1a31388634a87b10f6e25dc3fe86c7153a247458b84151131387e6dd85150b6e19cc37d852d1c3a16243d887b712ee1fac363882d1132330c48d4e1d916e232470dc491120915063d887b712ee1fac3638683123514c6003809309aa14c42a08b429c33002c1cb83930b260fe4703ce071c1f037406a84d49c0f00c44e981d70205379e3518de70d36381c1d9838f071600b401783291c1e0c9270bce0908e5204e03c887f102621d452588789c1f00b42398e131c1e14fc2978e191c19383e2398e13090638647078e170b6d3866003813f050201d41264e178b62125c70ac6f51911125e4828c4710de125c4394e139bf6016408f80209c13029c0494e07805a1a8c017869b06520c946f38e070b260e446fd8e090a7e14bc4958e0b8b523832704c69f005a00bc1948325000e38247058d5f1c2316a4707c3cb1c1b311c43b4d5f8026357a705c02f005a0c942d0892b08821bd42b780a5068e10943394d87988e21fa6afc5bd1abe0a040818d8702c9382661784d5084310842414e07805a1a8c017869b064a002c0038373072a00741fc83fb0126135434f86950a2a14fc297842b125637441a086f10d1538166238831110234446f14de9841a27aa12ac2b504a9379e351802f005a002c6f485931bce0f6c21084190846303434d83251c07120c48f83498ad20d242b54df79a6608da6f8c8e910ee223c5d088409bcf37a42c986a3005e00b4005869b06520c946f385a1181a0a0c6fb853f0a5e1a542d385a91be208c4700cc471bff21ac6fec49d10dd379e351869b1bce36d46fb4dfb92ba37e613d8230831b002c1c98d5f031937de016800b000e1a7c26a863f012600741c983b3077210b26fac00b000e1354049801d072637ce1d98482831b040c00f818c9bcf1a8c6f4800b0b460e4c01680071bcd37c667f82e89bdf0e4c1dc856b123d37b625888f09bd31a8c017802d0016001c175837307320b941cb801d01261a6c19483251bd216b4246c69b0d3e1a544b784d51b761bcc28a853f1b7a201424686c71012201c3da89971bd716143558db39b6622da6f4c6a3005a0b94003800b0732379e00e80931b6a13526f1cde31b761ed42c488f49bcb37846f1c8090d8d37863da88f51bbf36ec6eec5891622210c0898824925724ac4824ddb921a23ec588891886830d141a086729497178c525494f929e2c4a6ecc91b1b3b36744614dd78ad2247a6e9cdd31239375610186fb0ce5374e48d882d11fe2c5c525884a9ba337344834dcf851632ea6e6cdbb100a240c4848aaf1b9720246e4c7b51b8f161447a4dc5851608c26e1c8e90a36232a6dfcdbf11a93706456849d11a536fe24e88ae9b7b245448e88d3121e23f447885db0b0a278c5224dbb952623d26dcc917121623e42ba86c71b6f278c2c24db58a7e14bc48f4db389ce239a6d8c915123a243c23488fc9b5f22dc46188bb08d222f26d6c8c9119e36ae51688cc9b5320e4423849b1069312e41e8c4b108d369e0cd8c149b4b1aac32783f11829368e2798c8908921bd423f8da19a6615aa6cfc90709be236a174c01d003e0ba20a9c11304ce054a6cec4a311e50bee251849111e614b446a42f985f20bec49a42b38dea0aca6cdc30f06bd190e015802d0c852d1e4f38482810302045a34bcd8bba2f323e5c9410bb61f2a6ccc2b515bd365e00981649b2b11d43f0805a9b27156c2384d779a7e11cc6bb805a97d30c745f44d9185760cca6c7c295049936362b985350899362e22685729b1307443394d8783fa06326c2c311061e00c26c1c73d0e35360630c8670956307b45584a778bba29da6bfc63912d9265615785c3132a) (ReplayFast.packedGroup 6 0xe04006895f043e36722dfc3730a2a38d46dc85bf1c8e397c737821f9b621b1c403899710121ed40a88e3d1c52087c697883e9cdf11cc009805700b205940068123070a008272fc8d5115e126c48d4e198b8a397c6e8ce190a2a0dcc6e84ddf9bbe0032736cd11106139ae1878e5c9c333864734c5c51bb62a4420c83489c330c3c2e282eb06e6327c68d82831bb611cc1b68c4f001a16cc6efc03f183d346e6dd890516b6386440487b51c5620142c28920942321e443a886f10e621ec28d8468892f2c5c34d80d50b8a0dcc24b86f51a360ca40ee81d11c5e19cc2b08e690b5e11cc02389fb0d16094448388f51bbe1ee43b18841152a284411182b51a2139a606a85c50d36346c19481dd1c5e125c0e88b170dea19cc1dc85610a2a11fc0e881dd0ce60fec1ca800905d60dcc0a8825106c2332463c4e6790ce09644254e4784a2054268dc497162e17141878d1b01aa2c5c24b86f50b8a32246278e4709a9399613d87a6892f1a6c06a85c50266125c1948e2f0b8a397e194802f0a9611cc72f83b30702398e2438e61807e003272fc02f13ce35042434497962e03542e28133061e125c72e8e5b0fb5397629f8030892f125c72dc6f112dd125e2e28e4d08e60d0426a836d189e003402b84969c9b0c3c64fc485090600c403783a500192c5e34d80d50b8a04cc1758373064a0c840ec8e2f0a2a2c5c726852d193e36ec70f847312ce015c03a4c9f86e636c46dd85b5193e0e0472cc4731caf015c0064e4d805e1bf42a58e4d0b6a39562dc8e51850a1a2a726c3b30702390e2438de580de003258bc5c50d360c94717851503a20774017832105d60dcc7208e430b5e1bbc4e78de4953b2a7444c884b162e285c4164de59bca21fc47e8897123a21245a0882a9bcb37947014e4381aa171434d832503ba074471782eb064200bc720852d0a2a07647214e47868211fa721c37302a20944239824d007e01d2720c51506e6112c33986fb0b5a16bc7208e219c86388458888a7095e23aa721c875111a23fc41088e71c7f390c61d45c5805a1712717c0d5005e00ac713ca911bb713541a084729b5b010c03a492f91461274464454190f221d443e8c7f10f5112e1dc83fb0895035635180d4825f04bc0dc44d38942231a246c48d10c6094c44a448d924624ba19dc491094e22720a8c54116261b1c404870f0d06376a06ac69502a2393c6f382e502661a6c19d80d509a61e3c018842d091a16b431f448d89a61a6c06a8341091a18fa6b6c4a310e51236241869b064a0ca42d88031085a19742b4849704f635b219dc69b02a20b94175837309aa037419483251b5a0cec2d6848d00610cee0a8869b05ca135406e8325065204cc6d685151c9e0bac1b9839b0062007c297842b0676388a702c8fd121e15d46de4cdb91fe230c48888af123a245c479857519b50cee14182eb0de216bc339812d067608c47024dad81ba36d401844978d3616c424b4a2b9c121b1c40487b51b5a124447d890d1456244a704c8d50922246a516c8ff122228b448b4d9d9236391c4254703868a389a1a0c0411c110546175869b0d2a0d046ce81510e05389e1a1857282a30dcc71c81509c4736ec48486c71012201c3da89971c5620146f541519c9e379c1b984831c6e24240a88dc28e071a6c19081d91b761a5472782e505d60dcc70187030b66389c28a8e210d8e201c4cb8e2b193e38a471182ab14d538ae47e890f14562452714c8050d59389e26a8e1d0ad215ac34280a50086093270ec6fd139e3832381c3730d2a1a6c6dd802b05ca0bac3c784d50a2a388447a8585100a243c46089150e0622b2701c6950d362a746ebc91d11322c5c5898931082936761a0869503ba1a6c0e88e4f026616b42d7867307361bc43778685003e0b9c09682311587311c43684a510e50d066f381d90d36074472782eb06e60d042da85b70776375c4828e03020a0594128834506861a0c2b987e31b3a25dc70c8ac30d8d380e6dd82eb120a380c28a8e2f1c4e36bc2968e289baf07642db85b51b761a5434d81d105d60c8470e8dd70a2a387e7108c9f1c7e2c4a6ebc6f90906375a70ec9051b7609f40b281051c3a38bc713852d0fe538762418e1c86831a540ee869b03a200ac72782eb06e619cc48283411c3e0c3c7168e510a2a367436388090f6a1c3c7298e2b1c9a16c46394e539182128c4784e4d962239326cec69b1b39394634d8de705ca13543c785b10906125a70fc3730d361a5448282e50df626042d8878f09aa14542968e2111ea31cc58888c10922234a589cb13123926064828b3d0d061f943d989c911ea377c43f8849112e1e7c415478f872e0e6c004878e86831a6c4c08e1f06820c82727c3b907f60e6a1a0ccc90d3607746dd81d105d60dcc48283410b620a1c1cd823107f604147168e271c9b38a445b43419b760bac1b985bb07720d0411881051c4e23d270fc69b13020c84664802b05ca135467185b1050e0e5c11980091c11338e0e881dd1bce16ec1dc84831c5a247a664c1d103ba257419f83fb0ce526060ec81dd0d2a1a6c0e8802b05ca04cc1758373061e393400e801f07f60b9c33986fb1302135470f852d04fa332471749818126342c020898119c5393634a869b05ca0dcc1cc839b00120ee42d886730df6387c725c0a50ad5387e34d8695120a253c28a8e1f020a)) (q (ReplayFast.packedGroup 6 0xbc1944921851616e21a4ce350d5603543fd877b0f6a161443a885b111a23e46778820867738d419d89210b0a1edc3fe86ab16ae23c206ace3501a90cee47d89191432244a099c695012610041cd8e4f09ae0dcc34d813301ba0cec0188db50a5e14fc2d683491c090cee26b8a51067520164118e3311e90cee48381d103ba00bc06e851509ae0bac19d854b0ab619cc71a8daf0d56308c704433b83a2077428a84d705d614b40ec890502a220142d886730df60c3c595413386e6024c20082e51bce393c1cd869b09ae120c099833b0b5a16cc6dd863f069210b447e890f123a36f448a882b0062190406788970de615c219dc48309ae0cec48281d911ea178c45d8491119904ce049840107360dcc26b813314a316b4381c907069338d40eccdbb03b104ce6f3848302660cee46088d309222462099c0931b760dcc26b81331c6a07663558dc90ff504ce049840103ba379c0e881d70736120c1b98e4f0d3616c43398ce3120a135c70d86fb020a13e401081b914a21fec3da870f0d06223c13a88f51622209206ac7b3132e1aac71540938d3e024a054cc91046d024e3518695012602a406a859302661a6c19d8389071e0e440ec85a106920ca4017800d152211341d38ddb082e152c37987030d15105e239803f090d0d2622b8e1083b3035419d8391071e0e2434d80930152164c09982eb082e297c19481d903a2003452e8b3b0a2a0d245418d8f0d8e201c4cb8d990d0609446cb4d9990fa243448c89131b32211a6c7c91b1cce1a0a59dc0d501260cec099869b0152389452fc38f01520c3c52f830f071e02a464f8d8e882f035419d8391071e0e2434d80930b2604cc17585a51bde0034713851514ba378c29684171676242252ec95d14b9389e0548e25865200bc7134def81aa0cec1c7809301520c3c6f78a5f9cd6297c495445784f6115c1184d8f9cd224aa65fc877041a0ad40418cea86771a6c04980d50b260cec2d085a9197e332658b8908997f0a24118833f1395312e48486c7100e265c59cc8e9120e2afe35784e711762b7c45e4a83967214c21a4c7e50fc6265c4bb86c7110232fc48e433b8d36389404980d505d60d2428a8a83189614b466485ab120a36e436388090e1e1a0c494833b157d312e6f185ab1896390c36388090e1e2414341825910b93326484890516772cec3634a8382660354049869b1c4a0d240548329005e164c6648a8307720e346c7895d0a961c0c1184a8383a207642de80131505363e2c983b307060034243803f07a9332634d80a91c4a0ca404980d50b260bac6648d8f0461390e48d8e2f915e12b4479434981520ca40178a910b260bac26a834107aa38bc1a48e430b562d1a721cdf30b7938be54884d500fe16944f5c90516721f943a98841152a21dc4f589069c4b024c187869b015203542c98e250b52169c1fc8e2f1c7a297c7054e3d850633d2717c2830b2613541a082351c213896049830f015238947358a5f123d14c643e891b0a6220a2712c093061e02a406a8e251c5e0d261a485ab1c632414570c33b15c2226a1a4c5bd123e0ee41a44e2f8b4624ac37a8569088200c26dccdb9118538960548093026639321fcc3f906da0e4a6f7c0d50152024c099830f0b4616940188b0108821bd42b7834701da0d0c7168c1f084a342c26a4d198fca1f8c4cb89770d8a220465fc911122e366442542e392ba08da049c6950125091643e8847041a0a7a049c0a90d360c9409981d103ae03542c9809307120e44006847300ae015417181b90041024e049851501521a6c192832101aa164c17582450b4216a42d38cbf1bde346470cc87f123a02fc4244d199c323462247ce0f091e229270ccdb90d8e20343898e0f091e240c441886b106a2d9c40b4e0f90de02fc41c4def84fe08c41558dd11182234c24788ac9ba334646dc86c7100e265c35689030bba229c24788cc9b7322bc24788d49a3322ec43688851186346445e4cbf83b20c842968e4912ce34ba122c0930a2a1a6c06a82eb1ba209146dc89050d8e20243878683167a16ac6d4833b04d62212122cdd10d36024c099832101aa14b465f82451ca6246265fc3b30706390a122c52d01520c9401781d103b2164c1758245002605946238c4b10d221f41358dee848b0c841228cbe9bdf16fc6238c4b0d0621a4387819c9ba31a6c0498dd101a92e0628a82fb067621b44428b811031353e6a788c29ba302a419281d90642164c1758e311b1f094428a89050d0638943f1409381521a6c192802f1522135434a834108e6024a6bac9110bba245a054c02d1522383a049c69b064203542c9813305d60c9401781d91522135403f834101260024021808f049a02a46ba8c0d12ce382c34283fb0ad135d61288593125a08dc17380ef1bdd24b66dc89050d061f943878753111e21043eb819d10fd1f5e10687d68153122c1d983a681270c940178a9109aa0d042c9800d014a024c1b58383070e02a411b8483125a16846ba8e0a925b0c9401789051b1e1be4226856f1259363e19281d9064216946c74db99c12230a6c7cdad1b1d34be2df8b179082171605f88768b7f311c4404497805e0c7a06ac6a301a9087e1c0892a81ab1a5406a85c502660bac34d8b17092e374419481d903a238bc70c852d043e1bcc345828d0e060ee42dc421f8a2a38d41b98db90b7e) (ReplayFast.packedGroup 6 0x368c43c4d1b824608c2581c52d090528466538d65007e1be4735852d1605283637c8e510add04f673d869b06e616d41d984731422120c24385430a7e398c018813d141a35025adc17d0205283628a8e6d141a0944701815182a22412508cd1b16b6284417e82ef111e21746b2cca7141a00fc6b24e7d93c638ca73dc9051cf312ac45c4e77994e09f4124815d027e003401f81c69ceb14546d78905094623a2739c5b703f31a7c0fc4dd390d20bcc4264d158a6639aa663c63310112c4e02c805712ba0084455800c958f0ad41514a439132221c521888a952b0d0411b494f952a34520fcc69503f11f6e17e8852885b0bec48d41f98d36024c1b9842d0a2a1f6c0fc83b90b62253c4918908929f24141b98e1d0a6614bc296894f0a2a2b1c1c58cc70dea3214076802116260ac2663c37302a2094459e87ad00ea092a563c3730a6614bc4a785150732007c56386f5032e19cc589c62312da1b0c124880904a226da563c15104a22cf46638cf482a305443418e471c361f943d98b11120d253e6dd803116261edc3fe891d1222246c47f8dd3129e28bc13d86f503f62b1a0fcc69b085a1f6c296851501260dcc1ca801f03f239c672f8e6f920a296413289289ccf21f447d890d1232218c2f18b0b13c62c3252cc1510d06399c3f287b31c6507e6296852f0a660dcc2dd8515194e00c40fc8141141a09241288e03160624140038683031e1f8c0ef897714b139b629f85431bb31f7c0188c2d00191f6e34d842d0a2a024c1b98b01076616c43ed8c349b470bf442f4c359816248e4828e6d10272cac34147db9b7613341b98923071611cc61a87db0a7e150c243806f00620034616814304a224146dd837310261fcc34187e50f6616240828841020601640be8020986b380c6d18dd292470dcc1cc8dd90fb614fc2a1848700de00c40068c2d186a094400e8dbb10261a0c3f987e50f661624082884116ae09ec173448d924612344174e6d8fca1f8c3d98977120e38cc3634e6990d612b44394e6790fe0bf44324e3396520bf4719493191fe244448e8b1312622882216c42d080238743dd84830fb510b62168e690dea399c735c3b90ad139a67348df30fb539a6627839509aa00746858485125538ce719887496532ca442d4e33962221e2594c85f16522c326d1ce131cad26066f9891e885b024c7198e1d06e6368c73483b3077216c42b585690cba19a44c082e587320b9400f84d5014a10b406580070062051c0c781de9cd33874733cc4f072a0e5c1fd8e2a9cbb21d443c8e6d0aea1622715c4d50ad6032c6ed4da386e638ac1dc85b10ad639744c0cda31301386e43a82ef1119368e2398057014a386c6d14e5d87320b9400e84d51ca3032c0774e2b989e0e5426a801d1c551aa66dd85851652384458886a9155a21e2726c4d51a16329a719ce330fb5392643f82ef112d391e43c82ef112138ce6f98c4f072a00742008e3189aa342c2424e2b9a16329c2dd4e2782262122712c1fb0ce538762798a029c3700b45484e1192ce1abc5108a9a9c1f21fc478889717422122703cd091079024e35180929c0b12744674def920618944804de3851208ca6e4c52f085936f672e84829b6b16842d6839483af075c0e881b89b3316143db87b30ffa1f3c32889151442242a6c7c7b50e1e1624341885b04b220fa54bc5e90c6225124a3c85f0bba2182049c69f01251c0e5ea85310922144e70788d4825f290c437409381261334097448f988e2a5a1eac4f9004104ce29684570a2504be0978593012604cc004836b07060e2434d89470e0616a41ea848317aa123c6dc43d588ae0f541908bfd84fe33d25abc05d046d251e099812f07120e0c1b585a10e050f5602e83d48e07120c71844cf867a15c222bc0b5016e08da099c12f0b26024c20084cf09e611bc27e869b0266251c22b832107aa382a22bc5931c16115c381494789e62ff2194c02d065104ce34d8093099e11bc09784f30b2616942d08e0d02660f54190413389e63834200845709e613f41c7813309ef120c4954133874e00b420d8132899f04bc2c980930802281460683b3077216ac2d1869b099e13dc4a344cf8802133c1908b57016a144c6718cc91b1325741184ce386860d142b84b5786420f5466444cf890618fc48f84f916ae0c3c18884ce97ab21b446180bf106d133e267842d00612d5e37c8571019e03ba59dce07117d04be34f812e808b01140064a51856a0abc419496790ea1d1c44646338e1e18ca097c12f099a024a3a0c95d047104ce19286fb03ba3622097c69b012604cc27e846f09e6100426b837314a204bc2d685b303b21c0c144895d04651c0e19083398dfa273a097ca510e82024c20081330d3613f46a984f309ae0dcc1ca800b025e1c0a0c8c2850b7104be0c885af17aa259c0ff86f10d16272c19c812e92cf0c9419080d912ce0766623887910ea21fc2f181d8953b23fc54e891c94a304cc04984010f76120c27987da8e83024c20087bb02661a6c24184fd1aa613cc26b8373005e00ac0ee81d108962944004800b070224ac3a087030de20ac23a0c3210e8216e452ec6fd1ca11d062d786730d0a1d02528c093026613cc20087bb0d36120c6a984fd072a1f6c2d685b314a20c8452e8a5f9396383252ec32103a2075c19f83450372383408f87ad001929461878e1c8653))) (q (q (ReplayFast.packedGroup 6 0x3832099c1331be50e4e35782fb94a2318c418418d8d5e1aac54d85dd10f61d1c449406b8d2a01aa048c86b093621ba035c13d0d3e01ac04885a3031a28ac20941ab80ce2d8a0c6c1ab027a02442d285a30d36063448282fb07f20e4c00e83550a2a38c21aac85d10460d3c1318cc685f70e4c00e891b05f612320c6c13d0122168c495813d0122169434d81ab0b4624141c983fb07f201ac049835505d20634484890510ee2cdc5c08b1909aa01fc49643558d3604f404885a30b4a06ac484839307f601ac1aa86f50ad21454297803103f638b43118b2b138d0d561c983f90b260b9c1aa43f7988e39a443e41ab8d361a7c09e80910b4616940d580930b2601ac51583f688fb21e448788eb1122317441243f787260fdc296853f074e383400e8cf504f60b9c243806f16ad0fde1c9801d07f237d426a8d0b0916093c1d3802f028906ae09e8091120a168c23e83f6831b1bd42b485150a5e36e448286f5006207ec71683590c4612420b1ca070d8d0246035869f0d3604f40498091031a06ac0b18a2b86a62c02210c487090a109c1d343538a5a376c2108a9082c706ac0c6859307f20e4c00e83530b7a28ac37b8e43120a2a0c17480f102c52a0e143848d046214541558a49100e265c7298c73157e2b7c4764a2b8a5a38c2494cadf10c112361fc8e3086a70fec1fc859305ce0d4c7218def120a0d5424686830fc625dc492caab1ba61b121aac23104a21a0c3f18977161e145454a84d486a71be42968568835706342c981ab16760e445158e5f1bde2414494892b08e62a0c1a98515138e09644204353950624946ed8a91083200bc2b580ed06a60d5402d801302ca001c0a54a8392ba339a526c8c10df622f2524cb15149a21e2515c18d0b7906ae0c681ab072224ac72f89051bde1be449285151ace271a492c5691492376a0d5ce5f120a37bc37c8393123e0fec17385690a2a24944e3418d8b2616ac4848def120a06340d583a91ada37cc28a89c704a208c459b43a98a5a37ca0d5c18d0b56241448386f9075206ac54189791b4506ae0c686f907520e3c48485931be614540d58b0f04a2201c118899714550ea62968e6a831b0e3c59d409180d61a7c34d813d0b26024c04883a90b7a063461c82810fbe00346168d5e98731be4580847f0a5a2836699856c93d712cc457418d8b7a0fe41c983fb13d60a043ef800d185a06324f5c01d160214b450684d487530e3c6f98e6d04a206ae28a842d1bde271c48240918d3601ac34f813d0b26024c04881ab075227ac6b2847293d7397c6f786f9120a07e4495852f1bb610646d641f9952200c40fc814109aa092428a849184a2271a1d4c3a90c7e0fe41c983fb0922365c6e4892a8923007472f8def05ce36946d48905092214547264491938e09ac443849111091c0e43d80bf10891bee2ee8adf14e21894328864f01460fc46d3466790f202fc421444b8a2a13520d5c0910b79010e021800c829334c442240918d3601ac09e859307720e3c2d5838d012237ec38140918df2247c2b987031bee02bc068406b8d3e04f40168a91034e01ac2d183a7131230e4015813d00d6169434d869f005a2a440d385a3074e26242c986670c8e024426a85330896375437d8673035e355470040918056052403f8091001a040c0d58d5513d634565eb8b1910ed2f5e5eb8880987324ac29986f51a4d199e01585a5005a2a440d38093049e051400385a3125614cc05286670a66392a5dec87f10e6139c4364a07987221da035c69f005a2a440d3869b027a024c0358391071e11341d38989140e2ef44954a078df2032c49541a781b6069a298c2f310d101ae0168a9100d616ac1d3839307f6281c5de8530940f1be40658531923e150c24581a781a61352035c06b0b79032e2998e5109a901ae035802d152200ac2c983b9071a052468a8bbd0dee35b40658543123d032e26a8a070122032c010800d06ba069c081406b8056164c29885ab031a00340358ca68a6339cc2de859307720e345de8dfb0a6139ce68a85bc949b293443d4d158df20ecc68a891f0a86120a521c56106b904be5218a79025e21ca6d1cb3d188e21cc4188881109a21a46d182bb05e6153a728c0cb0add058e5f2816306b936c615a893d105d07d60fa81b89b5b11cc69985729b4b09f41184da3961e220448b889901f2219a6b6c38f0b560e344ae853197aa311c6b685309b2f0a04018814103ee365a5dec5331779367614e80c10111363e24e88a896772cec55bc4ab156d32b64478cad104505ee151829f038605ea631c2bb10d12ce61dc856a95eb22c457a88b4958b02cc6314a2b85562ce2508c89305da21823dfc7bf10a504f634a813c8f7f0bb444244699c1228ac2e782fd10ea21e4234887a85270a4c3d345cf90b6217c2348860827b1a7c09e43c789ce23a21ddc49f10710d3e43b8b0b10b90cee2f68cea83f300c40a08dad049d04f60fc809306e639cc34d813d09ae100470e89310f7636ec6f7833b01aa201c562413d9cf6119434d8e3506e612dc09e854d0b6a11cc6dd8a11069e14546d889091bde1b0c404880710161ed44cb80d50fa61614356887511f2028c15b8da4869f36ec1c583b9077638d41b98e2b1cd615ac1e38a910df203b41a9834f06aa00bc0108d1b1b3a016c6f78905000e052c0b281051b1e1efc40485cf0d8a) (ReplayFast.packedGroup 6 0xdcc297852d0a6600c443e83b9070216c4216839711ea24140a881631702094440488070f6a1c3c4cb8e17120d10b6299852d0a5e145437a81fb0ce625b403a824f124610b243ec69b025e1a8c34f835501260dcc43e83970a5e14cc018852d0a2a16ec0a88e6f04a2326243ec12f0d361a8c1aa80930a5e14cc018852d0d3e1a6c28a83730b76348473843558a2a164c1c18389070e169468b842d1a62058c403899706aa21f448c88bf112a23bc273874686ab058c404870f0bca0d54341825119e934c648283551bf6383268bc52d08252f966eb888094b3145468b8be514b216c4706827b1869345e37a852f032e0d7252cc5bb04020d741ab86f504a20a047218a591ccd1e862ba86250f41339e41b81131031330e48688fb1226176c6614cc58ba21b1a661c90d11f6244c0f48b0c83eb05fc0fa4c5d90c60bcc44a44a38946129c4504c0d894e21425dec41d085619ca101c2030ce52e062f287e50f6636ec47a88410b122cde0898822965337bc3614b158c761b7c7124b13895622ea582c8cd0936229a54ec85f05e6224252dcdef14c52906713882a83371f943f589970e4a1f4c0cd4a0598221c9a38bcd4d10c1174644782f310b9066e56f8a710bba028c32885d10ba6066c2bd871694070aec56f412f8d4604ba3d6c9971c51112e5208b10882f24344488cc310490d4671d803085cb229424d88ca825f1a541a8806b05ca072434d809306e604bc2d685af1b6a313c00e8401089611cc20b86f112de2814700441788e61eb4718853f074e105c02d47ad8d3e36ec54e87ad13e3241c6238de110e621a442689f110dd1eb602d8c2b000e00fc26a824f028a00bc582444b8b5a36d42d78a8b0802007c00e8c4f06e60b9c2398057089638c42a1853f074e121c039827f1cd9112e34f844b139e06b4484444b8d3e1a141cb8231198a1cbc0d6c47d1b862c3a097c35105ca072434d809306e604bc6278395080206b422585b908e61a7c6b28a050a3b24244838dc31b99112e2398c2b08960d220d6cc4f072a007420083730b7211cc34f8e77170224246dd8e351b8629246db892e825f0d4434d806b0b66383409782e5071601ac2d981c9051225743d681ad08de354c11c811f001906b609782e507162574035828908e601640108231035206b4589412f80d616cc34d83511c1a1a6c1a8806b0b661bf44e7890903920dcc34f8def08fa04bc58785151be511f64838809101a1ed4389847d162223d2211ca490cce20243da8e5d161a02fc41f43978d3e380a1a8c06b0392387434d8373072e16bc6da86ef003a0fec2b485730a2a1a7c345825101a20a241e58351121238b431189071bc220243668e330f721d8c43b82fd0fe10e5e03582e508fe072470e869b06e60e5c62783950b720fec715851508460d243798ad886931a7c4848dbb0691108e02b89fb001a0b9c6e743f994b6201a1ccc8ff1102247448b882d10962cdc43343978d3601ac2d98cc900d627ec172847f039238741dc869b06e6242434f8e351b7637bc2118e2b0a2a372c36142e585ca01ac0e483970b6616b46064349940e387a172c06b03920e5c2d985ad07321a6c04982e506e624241f4801f06920f1c34f8e351b76241c6f783f91c521aac5de8db301460adc2c287b112ee2c5436288e90a3a2d4a1fcc7fb0fea1ed44bb8b29127a21da1e3c2890e5e331467a43498dfa273c34f8dbb120e22e41e3834885cb01ac0e483970b6616b46f38e4f0d36024c4fd837307320fe4484801f04121a7c31f890705ca145471c87419cfa2922172ca0305ca15aa1fcc01f04fe1cbc4fd8cc505ce08c20e4c69500d616842c9869b07f20e440e4846f0e8213cc705474198ba0a243a04c5d89e6135c37e89cf0d16094434f8c5d099a121402f8cc7921221dc6f78aab10121da45b1885c98bb241c4848def025e201c4cb818c940b30ac50284d4987313542b48419152107260e4806b0b521684606c69b1991134605f884088472a44268802d083236820e4c3f9072201ac2c981c906a70a246c441c987f201ac2d385a10b261a6c04981c908461a7c2d3847300b20d4c5c0ce31140b150c29f8d41074e121a1a9c5a10b4e0e445bb8a0506a52dde226802d083a376a502c47300ae16842d385a91c9614546e08dff12122aa46f7880b0fa6240c48085dd1046293c4474423812601ac34d85930b42169c1fc81c917c21a7c548802d08461064241847300b203bc2b583538dfa1a2c12889091bde04bc4048769119621dc42e8b19147d07264d2827f046a015c34f89cf0dfa07240d3835300e9072634f84d117c22a4424181c887f301ac2c9869b181a1a7c1fc88e58b52168466443f987f600742d383f9140a16a42d0859311ca0a2411882351c7a0aac4fd8909170238c428a8c4b16ee21da5c0c9fb12120aac02e804109aa14546258dff16ef0bf442e48e5803a0b9c5ab823704620104128868504fe034426a89090a2a241c587880d0e2623a443b88e5111d2cde2f68254957f23d4411888f0f3e2102541c8a114a312744634a2b906a24b624e88389163223c176885c89a71274443449196ee227426988b0891b22e41e3c3c7120d01ae34a806a827b345c3a3406b80d62412099c74713e629e2035c69b00d604f40998a05091713cc58041338802164c1d9838f0b562adc09984830a5a)) (q (ReplayFast.packedGroup 6 0x1d4c4bb893f10ee208c452890110ba084c13182fd018e24f411e8bb9169a04dc39c811903e6020c35641f392021f8c4bb885d127a084c4118263127e031c5a687550c621f943a9899705fa2ee43f58711055e07ca1eac58f004d0f1e42083c704e21a0a1e3c7e50e1e265c43b8823120203ec65f43b98d0625e41cdcdef0d890e6662e891a872f22b444d84e711410e1e31c867286ab18e4369435393ea1b121a4cd5308ed0cb66a9847085cf265c56f421f9aa6128c27a83d483f304a405441c9804e03562798470811b2cf42f2870f111e21040ce890680d702ec54b40278d2a1a6c046806b004e10040e4839b043e37cc2d981f906e61a8c34f84d705ce36ec49880d5100e2ca46e189fb162d0b9e71a8dbb121237bc06a88070d8a392470d888f1c8e3664196844a843f07240358027080202341cd8df31675072634a869b043e009c200806b03f21a8c0e480090b261a7c1a482e706a625745ab43538b5233221a4c4f908ae0e62173c4d71212241c0c68def0fea25dc447824f94f221da10fc06b0d4607240468b3b06d6120a0ecc65f0ae106b62b3835c825f210c50e889080d71a6c01384f309fa0234200837300d604bc3dd84830d3e1472035c06b004e13cc27e846f011a100426b83730b4216b42d78db50f76002c241869f0d46087c1cb81d90f4e09fc0d6421f95163802035c027011a1004035812f0f76120a097c389025d01ae01384f30d46087c03541f98b4216b41cd4151916a12bc44d40cb904e245447c887b108a044c13689d6814b123c5ea409386ba1a141ab408d899a009e049812f00120db41b581510d3e1a5401384d50d461a6c04680cb014a07e41278df31212370c23e424f8d360dcc3c78cdb034e26242dc8ca71b860e1a0fcc36b06da00242c983830732105c0d389890921029634d86a309aa02942b583b907f61134727802d0b2616a420b8cc8819702341b6869b0d460024052836b06e60e241c08483070a14745bb856a811b0db434d800b0d461354004836b06e616842d685af03f21e3c1cd8e4f005602340d3801f028a2624096824f1212032c1a482e716ae27c21a4c5af0de2297a065c6ef019507e62d785a106da002c35184d5001202941b5837309060e146ae81f9072e376c01581a7028a093c0d641f98b5e16840fc8c2e804f1a6c35180270a2a04bc34f81510016002404983730a7e0d241aa8353084616cc48484531c1a273c37e8283078e006c02e87a688a738dc3a0890688470dcc2dc865d070f336c1c387411c450e1e71a84f712290d4e2c985a9070e0e641a98bfd1212241c43b8b1918960abc44743998b5234ba1aac3490a2a0dcc2968399084616cc28a84530de625bc4fd8354884738d41b9846887330d2429f80090b260e0c1c3802f089a16a429685151b722ca44068713120e0e644478b17084609fc11882ab10ee0bbc6e8442390ee2c6415784230d0a2a7a211c57301be2bec199439986a623921a4c53f005600bc1b5800907120e041a4854b090e16e421183990df9108e345828500e50e660158d2100e50d5671a842307310d2629f802f07020e14226838908ca00ac28a8373096e15341aa86850de60e5c594890706922024403880b0f6a265c3e98e291536332c37d88f886ab0d542b9453f8a2a19a4335847d0a7e150c018466b8cd20dac1b983890a3a150c6de46698a5e14cc018465d850a326227bc90f115a230447e87a111e111f648483731652202440387b5132e241c23e8e351b7637aa23ec383092111a66dd8db91b962ca2216c42d161a210a229c805121110b65868bbb104907d66ac81f50041009e34a802683f325741448c871885009e0a88093025e002c34f80270d4610b42d785ad0b4214541b9869b17ca114c23489cf0e5e19743348145005e39040fc8e4888d3361c0fccbe51c42058c72389e303f1114e5f2847d161d10b62d786f1085a1a6c34582890b7d10b635f8a5e804f1a54097869f01260544351852d0dde14cc2d785ad0b4200241b9802706aa0e6c00e80ef13f625bc2164355801211cc0568cd501dd009e37785a10a2a009c1aa442d920e253c21640278dde15342d08373096e119423985730cd6114c1cb81631012201c4cb87530b4223d43da8dbb0b5e16142c481a108d2273c48386a91c2217d4013446991ea37845204453958a3352216cdbb07ee37743d887151172114c254889c87ef228c25488b686ab393c2b94151825e05441aa83f7085a0fdc1b584f687ef00241b680a5167216d41b5838909062cea1aac12f02a20d541fb842d870226021fbc36d0d460dac1fb84d5085a0d04239878e87ef0db434d86a309aa0dac00485930b4a0fdc20b842d834e2624495441798ce2a521aac12f00120db40a880a51ab907e670d8b111c91054634a86a3025e024c1b9815106aa07e42da83810d361a7c73a41f986aa1a7c34d851506e614bc2968533082e0e046d783730d3e1a6c7048cc31b7616dc6f781f908d1105e2da835587062c041c18d1682a31a7c34d86a30a2a04bc1b98355085a21f41c085b11c1a247c1cb890502a2058c47a82511012201c3da870f132e394c6658416923f0dcc34d869f06aa16c4706838106fe002c049895d123e150c52c89231cca02b459249238a2a30d243ec42d1601128e2518adc885b04bc351869b0d3e0d5428a80090126) (ReplayFast.packedGroup 6 0x210405f8ceb0b661ff445287d3087214743274057920e095448188f50bda242403580570b660a2c34f88a5120237bc21c821f16a9015e48388f504aa240c2f6890900d60adc43b85b910461a7c4808def0c2e115c013888f08e211d4144801109ae13ec02b821f00d2201c2178a45127a0efc465885d0742384c00642b78d36241c45c887704aa01ac48482b710821a7c48087db12060ad456f87fb0f6a2ec405f85b311491f6e47a83798b5202fa15bc255120e242443b890300d61a7c4808def0bba1f6c15b85a90fbd0ade035887704aa240c48489070d3e24046f785dd117223d46dd88050b660a2c452821f06f21f3c403844b1432177c32780a3056e10c45a986c4900b01ac43b825512062424483869f120237bc3ed85dd0fbf208c22b89fb111d1f6e48385dd117223a42468a3300d21fec3fa8b7d08721ed44bb88f5114a329449e85b3020a2ff442e47d581aa009c34f86168f43033c6a5479590fe230448e88f1112e21247248bc48f1f0514397406980d21aaa12ac69f04a91d6e3b48c7684ab01ac2d785a10d36095437886ef10ee208c47a88e912122404483888f0bc6317c20a42558d3601ac2d085af04aa21dc41188f511d2242448089070bc61a2c128875b10820ad43ea475b84a20a246a3888e84ab0954279856908e2198c013425584aa01ac2d085ad10ee23d448088b9114a241c4478379055e112a12ac06b0b5e16842d6875b10ee208c47a89011172229448385e313f60de44b7884104aa21723c6c3a701b21dce00480728eb713cc23989fb08e230ac61c474b8fb621b23a2c315062e00c23a0c1290b39071e09381c6892f0b7421243f3805a125a0f3c3f303cd10960918da486e310a421283710019114e14384528e730ab44d840f991f221d444680f910b51bee4b386ab0d5e343c2f682af11251aa60fe83568cd7230424988d28cd318ec18a86d28cbb100c23845918c7600c22a8c26f0f5d0c7e016802f0c720c7c36943f181da15ba1cbc8ad072e0fc2035c69b00d5152e0ea810102950ea60d981af02c90426447826b108101ae5fc806b021216d448283a90a87127c46543a9875239e229fc69f1c510ea61d480d48a3b1a7c6f744f7896223a2277c0ad015e08ca084c109121113b606e8bc689d307ec31b8d2285b3184416c86bc89bb001c02e44cd850e048c0b244a78502128e51e87df00191246156826b0661123e439820d1079042648281090b62122e25988a4887b1d1467d442384020a1c37a895d06b1105e1668d1a882321dc3a3888e87e321ac3a38882847302d411c40e38f2a038a084c10912090f1e13d824881c724d421e80e30aad0d8e0c188aa865b12c44454305896221ca162c79308790af64ae835a853b09ec1d183a11b0a37620f3c3f50b09042634f81088337079c15e4179858632da084c06b1b76042447b8b1302f21f943d9819b01aa12c4475427589d2328a0cdc37314ae009a0bccb27104904260cd806b0b76208c47a810904ea05e45d942758fca2c9a0bcc21b0f66265c6528b11144228bc08883f3014605e4404870f164d05e6384877312661b0c363862f169a2d4c17b82c4821323d46dd84b7164e1f945d985e30a2a1ecc4cb8725194a2c445108a2f033e042426b83f301461c7c00c89330ea21e3412789530baa18c45a681790a3e0abc4748e15111d093e2088362843f1ecc4cb8cca83371a54483806b120236ec4118841149623d20aec113194901ae484806b1209046653c81ed14ee202a035c06b0b560f54046848b08e102362558ae280d70f54351808d0d3e105c035842304f6058419686950d46023434f85bd075a046434182790956206208ccdef0fc625dc1cd8b29019221dc17f8903120e24042ee83f0811b1a7c35183d500d616942d1808d0b021a54324811904f6058410f8471094605742968ae082c3007c5e4415d8dea087c2b6856901da111c010408d8d2a1a8c34f83c7120d01ae035888f0d461a7c0b08def0fc625dc127406b811a0f542d285a302ba16743068619053a01aa0aec129065a01ae0ae888f0d2a1a8c34f816110ee281c3f287e30fde265c4bb8713117226cc483882312020abc20a8cb904ea17ac035833282bb05740cd8885094e220a0cdca7910121c3c0b0c2770d050576351887682330464483408d8d2a1a8c34f83d5011a16942d58def060a066c0ae85d9111e29e440488070e1e265c341841504d621220aec5ab0b4a0f5425b859d02c204940ae824905d60e6c403880b132e1f4c10f8471094631cc255854d1499023634a86a30d3e02341e38e4888fb21ec49e886088d313bc276893288af0abc5584453824e1d6c2ce440d89ba233a1f8c7e5132e1fac3e987e312ee1aac327840d07e215445a587230f2510d62c8874a884721dc4098def0fc625dc49e885c833737bc25b887f10d621ec43c8831093609c42ee8683138e1f4468c8439086a10c4064819b038614aa182c4b7060a108c6f787e50fc6265c4bb89071b6224f4494885e88471a0c22984ad094e108c23884f3107a096442c4453906a09644284423906e096442943059bde21fc435887b10f220c4426849b0bba096434187d1138e346421c8431060a0c0c29544178b7a21dc6238c31069312ac5ea429d80b20d22131c2b5041a0a720f9c835093620e208cc81304361f943f1870f132e))))) (q (q (q (ReplayFast.packedGroup 6 0x2a9435d8d1a8d9330bc36a86e70b661a1425a806f00e21b2424186e508e60164550899b1743346c0104aa188060e140138697001a152451e802f15411b261b589e7001a00bc51e86970649016e2d984b50b522ff403786c909061eec00e850b00b611ca364c5b3185e1b9437386d517ca145434b8693161237bc4478a0711d2210443b86c916e72dcc5d04c2f952e1a1c34585a905160a1460dcbcd17fa12d625a848497fb2fe401680db168d2fe66a0807308e60024285839497cb16bc5eec6e30d0d2f3623a8d95007e00242104bc98252008256dc60914f523c65d088988f37044c2f6879a89b32b6c47188f109b223025e3c743041e17e42be87708fb70aec3ed447993360e2c23c49e58042267c4f24a2187462882266c4cd004128862a28482873f0e7c1df45e7823604fc0b5421d8f66329408685e7132e15d45108a2f03ce087416187710e36118460a4bc5883e10ac2b84bbf871e1f825d8c4731a7e30da5d3c28916592e7e58789f307251c3615d81ed0e1a0cc25c6c8710a3221ca5c0c1290b312df62f485eb0e352dde13c88148fb31f644364b578efe314a5aac42909052d4e4588df088d3022407a82a28573315c23482b88bc3022415141a98352062a0f5c1eb0bc219425a5c1ff0cdd2cee628835c967309a44a34b3584e22cd2592cb2510ed0ed61da8168964f04a45df445d88ba1dc2592c841056a241a3d6c7ad0fc92c6648688fb0bc62462475c2ed11d6314a54aca9511d12c4e4658b11893a229224ac851092a2152580c499110d105e145841695872afc43b4a95895e2292533cbcd1201297653386c293fb2474432889705e627f21d8c3b10ad5296e5ee88f28a3b106c2b84397872e277429686a30a39139e273888e93fb247447e8915112e20ac12a890e90932b3436341af835e19da3efc20b19e11f3605d83328f2b166c0da859689cf37bc4fe43978d361a8c28e8515072e1a7c2508cd10f2a1a5445c88e91c6a139a3cac39709421a8c4248afc8b8707ec1878a9489cf241c273890914b61aaa250c80511d112361468ad6872f1a8c34a848d072e2964250448d911e208c24682730b851286351851d0a2a297434a87cd0f2a1f7c5878807101a265c389839309ce128252ec6a3072e29745614ae3850a2b5a56ec4a9100a2282565c07100612b1e0068073159529761428cce900b12bc252889a8fbf22d444588f110b220f417987d584161f7a1cbc909072e240a227c3c307820fec2274397900a1a8c28e8515069e0e5c406871311d2223c5038c5310450e5e3518805072e26d43ea851d0a2a2972298c23f16c614c23eac88117ae230c3ea88f294bb253c1a788090eba297443988b5111620f4156817294bb0d3c406871314ba12863a58885106e2e84436439792121a54351851d0a2a201445c88e9198a201c4cb84a1072d2aee442825d10a528d62d4828b1469297655d888e900b1a8c34a86fd14ba273c4028d8694bb1a5452e4ac18b721a3255dca0710822f1443b4ab1850a2aea555c31919312a7e48188231537176c527445788ae2112514c25314512a5e2d98686952b0d7c1ac80af01e129de60d86ae8d131bc43444a5f97821e42365cdef0d9529661458cce94af111433b4a4d8c162792525c59d004e1662522c2bb170d29061058d12946f16ac4b84a35824e23940b7816b039e052a519c28b15ad28060a28127195527c605f868f851a1a3a4f1c8ff0c0624424eec8b90926232a1ffc3ff089d266622289dc8fbf0aec3ef42b998ae0ae208cc625023126260388ac09303153403c42cf88aa2e320e6c2cf0399259e293899881f71afc07d45638ac23582012c21b004913a62b184e8928f08346794931841628d2266c1fd099924ae1068ac685b31bac16c46698dbe19a2494c30f1a41093e1f6824e924709ec500446388de325a1b6c36d18e106de0db84628a3b1a5428e47d785de29e45d387d6900736ec3b847d590962f1444c451d80ae14743ea869b13261a1c34684850dde094402f880304fe1a7c663480380ae1f5434682510d0e1bbc34d8803050a1a7c70c8b17109622041068922900714743ea848500be015c34386ef0d1a264c34d869f04a2241c4a78923100621a4418887b109a21e42ee894c900737bc4478aab1082347c4048803128d248e461884b110235d468647cd91862264425891d11021f34479445f824e369222ec45f08b923960908c8e8a3b14745a1805713251476483869f10ee223c28e88e5121224044818def0bba347a472c8e51685147628e8b42923f09fc57e48eb8eca21fa472c05710f922ae4848289051a2c5a43fc21304ba28da43ec6d90d0d21ae2b885690162206606680ee8a3b1bbc28e47d9916e20dc45e87d910311f5634d87d4900b21dc45c88e9111e1f3442047d58faa2014424c289051a3832402c251091a170a401c76914691f7e134804f0fb72e7c0ce405d8082029c02e47d580ae1a323e6c20d0e31170e43b8907121223a44478a0708222f042e1451d80ae1a1a22bc83f0bb6210a02bc69500ad0ade37289ce84ab176c3e640578d3601ac15b88771212015c1ea85a901aa095403c884084ab015c03582b707aa03544748b7d04aa241c484887712061a7c4808def0bba200c42e847104fe13ec5e48d5280af09544838909056e240c43b806b11ea17b43ea88e900ae) (q (ReplayFast.packedGroup 6 0x2f7c0f1813a96831b8c4e7822a90eb2f742d688a484572f743718875106222e42d6822a961312bc47448759062080c34a8bdd0b5a1f2c420885d1172306c5a08a4d0d222422418cbdd0b5a19f625488a484071a5410183f88cf332fc45943f9973a236a101c6e31abe25bc3718d5f17ba16b469889cf179a12d4037807104060f3e2818c6f185e34cc1e742039abe34c437187cb17ba16bc2d689cf179a1a5c3458203090614541288691161219f433c8c4702c620c443a8d1107f12c265ee85ad0d222c22101cc970f7600bc214841b003e183c1014d5f8dc62f742d687cb0d2a35144658c1b04571a2c54a8bdd0b5a1f2c281822b18dd28a624184871452036c6a084749a8b116c46d4d318d2a2f742d688cb08b6127444f4b418d22082c5a08bdd0d2e1a4c3e5880310ee1d9c2d6897f04a236fc697cb6300ce232a694c74b11852d063e588f517ba16bc3488841111e208c4848697168221da691c28f0d152dce68a886f118e20e4443885516e627ba2bfc885116a21b4156857e9a4300b401586469a330c5c1ae4a4d9196148446d4299853223623e5c5a117b919863e588408163352c00e80b11a51170e01585c28ac3168c52640758626092403a853b0da618e44b6814501d603f41af8dfb19ea1984280856e80eb0c4c4ec81fb0cd2346461683590a6e1584057855d162a01d430c8365195501fe4cb876d0d5e1314155807f0551347e138880e9a3307ec6cd4a318a0628c2683c2d717031bb435e4b2f965e120a390c535074d1856094872080a7014c006453d8c2a2e0229dc53b0a792ec6373899c93c717ec5b5486786b60d840e882048eeb169c4f2453d8a7a00c202acd3d115e220410685810b82015441687750bb2278c303891d056a33ac3fd875d1762011c13682228eeb1dd4349891c8eeb220415a8599020a015441686871a7a22bc106821b04da08843af8711188e1bbc37989170eea226202ac88115c6219c68385970b320e441c48105024a0474010800d00aa11cc26b850d123a095c4eb4d07910216042e085d913c6181c48e8ceb0ff62004389875d123a2b5c44082b5041a0944142828d0446219c44c80471a0e11cc69f88f28c6f1a3434585ad0df918d631a8637006127de4fb86aa8fd31fa4444894d10ad0dd638283750e0d08a615d82289a2f0a044ea4d139572004a687c51914c93436665847317de33ee02a800c99e70aec447478f84fe307c01580d90f1d33c65ff835e99b713bc07843f18dea0fc266cc69f1a72175a66ac3810779324624f88ce8303007c0c08c910551332e69f8d78999314e42428cc7819a15aa4d3c5990b2e04a44d34cc380b214142394365836a04b2046c08d06ca22fa23ec47d122d32fe28c88b4861b0c340184cb984ca219a5d0c287165a25745d04a2d8fca1f8c3d98977149228b265bcd59061a0d725f1c8bf09be238256ac6ed13060d6a522c6db12e5193e50e8bc1148910c6550898b0a6e14140388be285f311c4239838b00b20082032c2130c9e19442188ad505f2019449a4ca78dba14dc3694ca3895a222a5ccc977127e2e645854c999ace26da5cccb9916c5325e1d389e700123652647c5a31a79294e2248a52990f30140684c3189de03ba5ebcc310ad1294e29b8a53154215c40158c3094a7112434e8537063e24962428571019a00c22a3c5470a8a00c221cca531249072e36181cb0d8d01a621c84db00d108ae1158bd68acb219c63a88548997169c57e838f16d2132c1e2856517e9217e412828510bd31e618e803098e70a244bf4c7184fe08ca633caa508e52cbe597844e95a717b45674ab39146176c453420795a622da0d8c1b1040d1d86135819c8e432a8c35e4655840216c45594063841a116c042806300921954390876098c72bf42d38c630d0d094e179825304161f6a631c6850abe0f0a62fc44315fd317622483be989b3134345490f8d42243a626c68d0b5e1bf24afc475080211ca03ac0db12be01d2625c0b70a21310e1fd84010add2b46568877702c930e64e1805918dd30de6a28436986b15a42b88c31816203ba617c50318de31e435e4c218de61a3a5fec47308ea0e4428743d587aa03525fcc01b0a1d231646388d309b623125f2c2f310912f5e37186bd0c22270c307805908ee308400583948aff221442988c310da15fc45946b1855e1ac25cfc53909092a8629b8568909b12d44f3802d1a811f1e0a08cd88e2f251c63187c68d93253c4268515090a017c364839309ae11cc62680470e2e14c44c8c8590a32215a38bc71713222a82364c7fb0d922002426c84d008e11cc26b8b9e97272144257885896a712bc445484d929e2d4c3be85310eba20bc4278b9310992d4e58788090eba2a847248e0e9543253c703822305760ad443445318ef225dc3be8769161e2e642984a29890e120c06d8bf88d931da4389871680b7016c4be868d050a30bc36a86e50dce1b2424285150d2e2424478cb0f101a1c4c5a988768e2f253c38b476581b63502364c05f00b625f4346828504a230bc37286e70daa2f943498697129e1b246f78925101220343b487130e2f1adc298882f109e2e8c42646c9913223cc425886711022f5c498876511e11ade41e888b0d6e216235dc7171126211451488608d6f0bcc514405b985e016c35b847080b730bc34285b30b5212d45fe805b0d92) (ReplayFast.packedGroup 6 0x29ac2c6462793f611c466180d107f60f42293c527135d18462d0896487ff0ffc4f043ef89ae0fba303c4b508e918161428c4c8c07003c52c8af70b5e078c4b286c88bfb169c5f8444d889a00b420e8a0c8bab1b6454b44ed840211242d886550cee17f43048611138628241f880ed085613b41ae81dd0061174e17b8aa68b7f18b4298c2f50d8909164e089a6834f271429684f3034e376a064c599134e04a402c84730a1a354c35240c38186032412245138ba617543148627140911f6006804487a3113420d8ab485d308ec29842298d7e2dca0a8c2670e19025634080fa811709a4114400d81160032020c041001900ce019800c8013002404a4007800e0252039c00700e5023604685370d9e273c5e5408d82a202344b084a082a30544174898904950ba618e89d282a300bc67f8a010909024e2828473015a054202ac04f0b52251c4e085fb012601545e68ae3096a1a64418850508e621346a085390905015602780930b52251c34f89c10c0a180c2fd85d907a23094571887d0d423704174805487a3013c0498a83009e024c1b8c499095e2272174c2e91072215444382f310910ba617485210fd220ea174ccc5100e265c24e88351272220a049c5a91a79013e0278bd70c06241c2fd89c10d3e1a6402783710d42024c17489470c0e17641e88bb308fa16fa1e8c51307a2148441d80bf10e116fe003850508e6120c6bb80ad083615aa23ec6a101260ba44a385d90a2a0f4617d8acd02c50dc604985fb0c06270434c8b9d009d024e4e08093009e0a0c3f0858f0d19013e3018699128e17ec027834d8d423862027c9471082024c34f86030bb202942d3834d07f2236c4118b411942013c13687fb0f2e1d742368beb06e60f2c2cd888f020a08a21a6c699128e17ec3508bd485d31a64484409381262f5c4a3869918360d34049cc1b138218142fd8093184a029633e88b88127180c483869901261a7c4a385d9188e242405286c7100e265c4748acf11b5029634f86a11719024e23e85bf0942024c4c98c1a812716fc23e8c1b0d32251c34f86071382181430185fb0bb21a8417586c105d202940768093040a00bc22680b10ae6145426b890713ea0dc2174c6c10556312c057874f06be094417484d907a2241a174c2e90ae610742b6474f840a00bc22685731c191b0637980a48b7f11f460d8699128e0d362d385fb0d0e1bcc62386a1069a21ca23ecbd718361a64301869f128e270404b86050bf6176461286a10b7e241c3c587fd0fea1f4c4bb834f132203243608b5905fa11f43a78bcf10e530963798505172f03b45cb4c1b8c061a642ec869f128e306c3508d149837241c447890910ba2104424c94d0576017c4248bdd8a2a121452647d5922a245c42288611a9a224c3ea88bc97af169c69e49478d32251a5d9c5051a192ec6176899495f72bec40a8261109d284648a88ed10f6224c508899511bd2e8e090810290db2304459886d110a265445a49478d4227044a38ba7174527d64fa834e9747251c4e086030bf6330c5cec6fd0d0e163c3f04b59903e146440e49478c061a7c2fd85d91466251c21a868c928f0a2413f8907128e2d066cf88b8928f1aac400888f0e26240c43b885d19de208a252c36116820d6a1b8c881118620b4425826d009e251a1a6c4a517a9023e047800c80ab015442541cf8a322ca201fcb5912ba0b4c12489d9069a073c5ff853b147a05643698c430d32190c4b68371007e08d25acc24906b2073c11881591ae126a600d899f024a26a25a0c1d11ae12b7634f88de958f136c687414781fa051a523c6a11bdd1ef612d820b0f7928e6350890a946b116c2ba89568f7b044c3de49578416044c52347bd833a0aec3de4875943a3074129483180b61c42402cc170e2f0e5c34a86170e2e16cc013869b0d2a03544748e35176611c426b86ab0ffa1f4c4848e351bde229451c89028e2f1a541cb8e350d1a0944145828d050a210442e820b100a11fc02389070d461c5a402c6950d361c423e5c6fd0d0d1e862e88cf310911c46343868d051a1bf2371c25710b1078e0f1882f04d2213a33fc36106b2033c62842e1816606cc11782e08aff099c49d82bb0f361fea2bcc2fd18490f464a78d25188e341453b434b805a03ac29c8d4a85d30ba41a58c4b1b150f3e0ad8bc5083e2f5a115c7a102b5080e3bd8c3c82db05b41368269102905b64198273101d056e6a580b101dd055e3438b590d15054e36d896e82a336342b6413b82760544005800915720e841428483090e036c563415180b616a45f8815100b616a45f88adc827704ec571869702ad04ee56b813b00b616a40ad895682772ec42d48bf102a604ec4744153801e0a1455c801302da35f40e88c2d1a6e003209dc5a902a61a5c09d805b17e2055c56e41e384ba095c419415782a62ec42d48bf10d26003c54b86d51a2a01bc1cd880d0e2637c20a9ca350516344a09dc5a900b62ec455d839717e220dc2bf86bf100a01be54b86d51211018e1e88d56801f1b8c115896f04561b8c4e786e30456003c348883117ba16b42d787cb0d2e22e44478877157e210448489c9179a1dec25a8ba300de01c41e788e8801f1a5c43a8dfd0d2a236c43a8b41045608ec1018bdd0b5e1f2c46588f51046223c55f8841001e044c136875f0ec60ab410687110cfe018c0a981570af2))) (q (q (ReplayFast.packedGroup 6 0x190e447885d0ba21ef21e4c2b50fbd0b063128b50850b0b0462a867a83570b5c252823081971b243918b4d079101de43b820d112601dc05888ed0e3222f410d86a704a2237c50884db050a275c0658105137a309a03bc877041a086c4498251122e0bbc05f819d0fb60a143b488610d7606ac03b88cf05d22892320c49b11050ffe11a812908d608ca1e0c38f0b4e0f141e0841b07fd18863158523138d156e2ad81d3954a0b740e9455b8ab6267c02c82df1915156e238847300b20e441c7899b0042220c35e81290a7a08c434284b31129074e552812903a608da225c3890b39074e55281290a1a267c237859c8257007c309812a836312a441b41919932202206ac0d5032206c42ad85010a0a121424183690e5a11d20d8c0d508e211cc0d8836b072a007467b8e61096906c606a847308e2313c1b981910dca1bcc0588483090e10e429a8539003a006c0188d410c420e54005813103621a34142884103a6223c22588fd122a20ac70c8641121d112e44788f50576112c2bf890b0d421c0a2bfc57f1045074e48e889911fe245c2bf882c8363011c00986850b722aac0a08165108221dc56881e103a6175c71a81b1123a2ce444c41b1841a223c15682ef04d2088c4e683308323064424184870a72190c0d88d4110a9190e72a86868873334c67b8e6283231a2c34389ff032221345e680d581aa1a1c490868a8363120c2438539029735043b9839508e90356661801301aa120c24385350a72156c6c9803108e6350413f89e90b7205046bd81d102ca048c08d8021070a379206ac6e513f602c406a89e90d1a09440a584d703621a8405889e90dca21744be89fb1c6a23d46dd89fd1212105e27383a987de201a0d8c85d10ee345448489070426223c6608bd8829711c4426847281ab004c34286431b2611d42388d3f01aa27d42dc8d1b0752050409f8c9e81ab03542808d39090a017c69f86e501621a144fd80131a8600b401585b9074e105c091800b10ee052c0b281e1087219140d887770bad10e642e8e350872247444c825d186d10e66f7888f04ba10e45b146438f760dac28083fb0e42330c4fd8485103215aa31ec909168217562e88def06a614762ee890087e72f0467743cf84160bcc60789388687331440487690ba208fa115c4d11211056e272871a81631b64058861110fa169c0ad8b130a6e120c28e8d4a82b7056c058815310fa169c36c868b068603ac11586d31626120c2428429145508ae058887d0b4e14dc589415b8d3202c443e85a70db218441f985370d3a056c1158643079d056e29b80b110fa169c36c861113ea120c0ad841b18690fce058887d0b4e2c4a1dbc49d102d0c760108d3f0ad20fec23840b1863a02c4589431d816223d436c831d13f61a7434c868f10ee1a2c4df815304a2253c348878b10722a9c40d431d816223d436c86990d3a1a4434589bf0baa21dc128897b139e0fcc48340b18a6e02c461980b10baa21f436c831d0cbe1a2c128853711ea1e34018863d0d221a7471a848310ee0edc2b484d7186a27ec4208907056a240c35987fb0f36208a058c6d9063a21f432f8537090610a4058878d8d32190a32fc5370c7618e432f8924863b1b6434e831d13f6273c4b78a1f0a6e1b4c241822b063e1e342424a2b8ee60e9a50fcb1312df1b6434e831d13f6273c43e868b051626fc4b788f504a20fcc50bc691120d25be36c85370da6120c24283b701b230d21f9c8771162223c46583f31206238e2f6841487e70abc3fd88010ed21c4c481833103da28fc408431d863a1b6434e887711ea21f4471884112de223c50f88cb0a6e262c369869101b20fcc48386990162251c6dd85af142e208a50fc8e3162125be34d88e3063a2174420887d0db21a2c47a828d0b72208c0078a1f120e1a6465389471b76232c6a2895684571b4c1f9822a91c71a4434c85d510fa16b436c868b04a22ad447a8dbb1c6a208c420869d0226161c3dc8763164a08823c5c5d510fa16b436c868b04a221dc47a869b1082238c71a8dbb08b61c543d88b370b0d0c7636c869d10ee23d434c869110fa1a2c4b78251050a0c7418d86d30a6e1e2c2d6897b92f62102471c8e3103925ee4818901120e25ec411478b850a28ac4b78dbb10ee241c4478823128e285a18ec53b0f160c740188c35088229aa55ac69d10ee08344204aa791a6233c4bd88cc91c7238c46f897b11b92a2e075803094d710fc2dc4a1f862a0c5c018853b0882338c546482f84da0984417420581d60d6c1af82d3040902c636c868b10fa16e40588d4b051a03ba506c0bf1065282672d885c87df1ecc4cb858507de1aaa502c3a119a92806107811693eb14e43fc49e18852191a3e6c2f70f991d962398471109a12d43b28482938b0074223840101a127065458bcc935f1bd410084491a5526262728aec92f30ac469f438788820e1a124c28704020c4c494874f0f1609240758d7e8ec31d8434143878dbe0e1a4b0c66f15d6191a4a3c8f50bc62402438cd690c052156280847290931a7443b483b83fe34fa3f4c6f512ba0d6c1ac80ed03fe00823c5c53b0da51d864bc898e83530b1c0e6827b0612275412480d30552075408081a90f51034e3b080d3000d1d8602180d300111d3e3708a1e8e1b03ac68c425984b2082c06346cf85e61d82364c52519991b06038829c8b1b) (ReplayFast.packedGroup 6 0x222c37889d0804f099c4cb8ceb0bb2009c2d08b8f132e0ad435784d700a227241068bf6804f265c15a86af09ae33ac1fa85d915de25d4133864900a205cc3a989c9041a251c2e083c9111a23643788c8303422ee411382fd008e216c23b802712e50f264cb82b512ea099c0b9837b11121bc41e4811315ee20721e4c9c9056a2a3c12b826d10ae2af440e437b932e33ac34f89468677095c5394267932e0ad41338581067638a4476897515b90db6011808884cf265c15a86af09ae33ac2ec80511392083413388e700f216a42cc810517ed099e13386a70d7e01e42d4871084cf265c15a89750a7e2362028c39702e627244cb82b5041a014413388b311b222241b686f30792302442b8ab110390db635384d914d9099e0288173132e0ad410d829704ce221445b836d0b42192c4298579132622d21b6c6bf0d4e1abc5ea843309b1099e4cb82b5176d01464cb82b50d4e22e446d8b4107f21acc2f185f50bee1d4c4e482b5041a2d143a185770b0602040bd8051188105ce0b988b9132e24e41338581128e1a7c133832b06da16044e4821b157d0db61b682970b5e0fb44b2837a87db16bc438437b86da16bc4cb8a1d0d4e23141338997143a1d4c1778de9013624e41fa8263041a2ee44e482b50d1a09444b18c81126603d422e417393920ad4106817284cf265c50e86a704ce11941cb8b4084cf265c49c836d0c9208343a982ef177228741fa8de901362724133871f0f8617e44b182630b8e1cfc07a8117029a00643d28377932e28743a982ef1bd2026c49c83f5041a01e43b8854d097613c2133c36d04a2099c1bb8a8710410dde1b68251199d0db64cb8a1d0ea60bbc6f4809b12720fd4131820d1772272415a836d006a1c7c499873f0ea21ccc1bb83d712760dec1348a8e86f703d41bd811687af05cc45e437b943a026c177821b052e05343818a0316ce01f43bc80230c5a25dc04484b914290dde4cb8a1d041a0ad44e48c1d06db09a4111434d808e089c0828a4a859f272460c40378b0600da0c7c38119a611d20c4c46f07fd054623884750fc2004472b802107421c620a3c5970f2a1872087c6bd191a01644cf40e181c203fa072c6fb13e62c3a070c147009e24241cb88b901c2054407286c3100e265c483810f11e9039645c8625120e0fe46cf88db11ea17b4072810e82a322e4484888f072e237c48a84df027a21dc5238915121204f443b88f90a5228e2070c903009e22e44848147111e0e5c2a683ad120e367c41188db11ea149429185ed021e1fec3fe87f50f2e1f4c3988a4f0cae18b439189350f2610ec1bd83eb059e0fe4070414793f603fa087c5ed1b3e1aaa07fcbeb117103964fb87f50e6213142f686ab0fea25dc3fd87970d861b1c0e5862b018224d43c180e107da0ddc1eb40e1943211b401a8bde809f0e5c0a3890701162da4379804f121237bc5f588bd117622cc32288b4809f022c07085a70512239402785990b2e04a41c6838312ba1b6401040e192121a8458b408b828e169c4848011031205b44ee8b690dfa077c045804f069a166435080ff031e21dc38182fb19b2188c05f865f1065022e0a38189121237bc1cb8841120e05b4481890111b622e444784df14e2200438987f50e6225dc3fe87d30ff61d742ee84550576208c0f68151187a022c6a880e101ca194c17a810f081e18a20c4c39703110c86449886110fe233a0c4c9090312169c0a389e906da0c84483864f11bd0db6483863d11790c8648384df0baa240a104c8dd09be22ea0efc443071a0f120c4c6a1028e013c2d385990b2e04a409081df071a00440c482090bae336420c83c2841310a420f83c283bf0e5c484836d0d4221dc0c485d70c46241c4478b410265062643b817117b606243978907111e240c157882303da304c42e418f98c6120a0a3c697028e21dc2fe8c46828f169c0a3818f0b31051e2d381470706165c2d3818f8d6a1a1a0a3c6970b4e14f43498121031e1dd416f80531bc631c41048bf106422d0c00885a7165e0e8c0a3863f03be00c4036847c8e330ff41df46d980a6378a0a5c483090e036c0a546b1888e1ac235dc5b913d11ac628080d08cf71bcc623465f85de29e405f880d101e1c4c5ca464f872e18f2050c2f30142280a322c5dd158d10ce379899c857f2da457e86fd051a00441e041118d2e21da03bcdef121201dc483811119f101de6f7890902223394480888f1bde01dc484869b0bba02c44748433057e208c32788410c8a09fc32f86b11091197e42e80771bde2424400871319de212215fc65f1bde0a2c55c82bf1149197e4478def12121a6c46d80b111d2210434e8a9504d221dc6b588b113291916088868c886723a426d88da80ef37bc08889170d3633e448a8433148a1a3434e8076886704446f7891719f21a6c0588ce50d3a10ca314c71d00c61cdc04384c888672184449825d1421038617b80e11b2104466f7811085e322a444f88a7102e228c44e8ab310a228d441a411192121a4408888a51bde0afe48480b1161101de03b827f1089044648189010b4e38d44838def0b6618a448488f510461a6c05888db11d22b4c3fd87fd10021ed43e9871302ba329442081050222191442e8cfd1046223c12d81ed0cae0bc421980e7057e32b2322c69b11b6169c47a8ad310021c4c2d9882314760aac67e8b87111d)) (q (ReplayFast.packedGroup 6 0xe6041803900f2053403580f70962235a035c027132e33ac2ec804b020a01ac2cc837a80f7265c67582b50d5e0fd402581a1139208341388ae70962305201cc997004e1a9c0418ceb056a1abc1fa804b0342176408280510ea6083459888ef096e01ac5d78aef117e1c7c3a8815b1052055410087710072218c140816f0026300447d8b19021a28bc03d817a8073012c4cb8ceb056a1abc1fa81a10e121cdc013875304360a5c556803b011200e4061833a82b7086c0a68c4681f72b94106804b132e0ad43578ceb07ea05543b881a10a9a2724111846701ee305204ac04b132e33ac0d082b50d5e0fd401b8753139208342a8809504de37a41118ae5190603ec23381728107153402580371392265c15a820d047a33ac35783f5034205e42a8809504de2b943418c830e1e020a07bc04b132e33ac0d082b50d5e0fd407b815a82f3012c4cb8ceb03420ad435783f51392083413884ab15ce305407b871a82e712ec60a40fb932e33ac0138753041a1dc407d85c704c5012e4e4820d056a012a03dc4bb0b9900de4e482b5041a00dc025c07b151d00de0258753132e0ad4028864915be17cc3578ceb07ea139438f875102e612ec39f820d0ee200dc01289088097012c2328997056a01443578ceb07ea17cc4e4821b02f206640a6826f188e2b942a68c14833305e40e0899719d617b415a86af0be62b7c3a9829882f3265c0138ceb0bb217b415a86af09ae012c23289c9041a238447d834d17f5012e4cb8027050a014432488bf05721d2439981791236070c15a86af19d61d4c4e4820d004a09b41138467009608243b88199053d0a160e1899700a2192467585ed0be60ad456f86af0ea6070414288c3004a0a66136809b125605cc07a8b910e9909b64cb8ceb0bda0ad435783f50be62b7c3a9820d0e121c7c0aa87370e7e1d443b8811702e600ec13642858382265c67585ed056a1abc1fa85f315be1d4c4e4820d02f20ae438f87330e921cfc0b98209044609bc08b800104db03d46ce4209932e05e415a86af19d61d4c106846700961dc404480c10411070615a89c90381066617f830103321782104c2631bd20db40cc41c3932e0ad401380510c921abc67583f50be6272425b8bb709ca2f8c461871b004a03dc0e0c271151d03de4cb82b50d5e139467583f50ea608340e080f680fb01f41314173856a083414f892b038601f208ac641110d03de0aa877080a3009c48289c9056a08344cb805104e2088c023869b0d321abc26b847304110146138869b00a20ad44cb8adf11be27244b18997056a33ac35784e502e62df2028c0510d3627244cb82b5041a192467586af0bb20fd407b81150b8217ac4a3823d04da258c1118ae516fa00643e28285053208340b988b308ce012c6088770853317ac1fa8bc702e6119c459428580a2265c67585d901ee04542e08947047a1934136c6dd043609441378d1f040216941c3866f0c7600c418b8be682e70fd43a982b5041a05cc0e08770847b009c48240f784da09a44cb82b50d5e1a6c01380f717c6135c16740f784da08f44cb82b50d5e33ac1fa86490ea62724106826b14461dc41118ae5050a320407b871b190615ec2e382a3006a0012136c23d132e0ad43578ceb07ea1a6c10688890ee205cc34c889082e715f42f58172847b265c15a86af09ae014436e869b0ea6083411e888908b612ec443829f0a6e262c1758aa10ada329c22080cd0b2108f64cb82b50d5e33ac1fa80510a9a1a6c01387531392083411e8be304d6288c1118ae50342119c136423d932e0ad435784d700a21b74232823d0a6e262c2b680cd1a6611ca11ec0510a9a1a6c013823d132e0ad43578ceb07ea1d4c4e4826b14462b940d0826d982a070438d423d91c2116c46841d98dba1b4c3a28387088207fc1a38d3f0add045634d80270ea627244cb82b5041a076434c894711ba23dc11e86b312c6138c27281150e36070440141d9804e272415a81d9020a2a3c34c823d84e224320ecc0510dba076418b8315006214ec1c38441068e15c20ecc0510dba08f433486d30c7200c42cc86dd01d6076211ec0510a6e14ec58a8449004e1a64582890c838b169464d41738ea62de42e38172838312ec23080f51255014634d8997056a1abc0138b3104e21a6c4cb82b50d5e27241068223008e1a9c028417381020a8a013c027020e265c6758699128d05560d08d83006d009e0138908820f009c4cb89090d3602c40aa85a1020e23b462288de820f265c15a802712121abc058869b020d05564e489970d1a0944675815512c5041e56f86991635014626b847309b1009e01381070de60144345828d017d041e02881731392265c4498ceb0bda1764446810704a22b5c05f41078436258c08285990b522832028c02702e6014408386111119041e013817300a2272460b881504da1eba028c02700a21d4c4e482b5041a086c1e58af704ce258c1118105008e11fc41187af0c2223640e087f1155a0bf4083826283832de447a89e31201041e4e483cb15ee099c11180350132041c0238105132e2dc400283e909c61d3435985d90bd201f40e081c5047a1da440486cd16d611fc1e58299132633444ff814a84cf086c41782571021009e0b989c9056a099c013888b0de20f2447383ed151e09b440f8abd0dc50fb60898af7103d0f261338173004e) (ReplayFast.packedGroup 6 0x7ae03b8a6304d906c61cb88da834b1b6c5b44065920e003c37282b7034a0cac10382a505820194281847108e605d664383fb0899019645281b10dca273c372868b17360a2c00782a30d262404058890904a221dc007869300ee24f4404876903e2018434a88db100e084c5bc82f10e5615f4382880b0fa61db43a9832b00ca07ac2ef817511710bc634a83f885830a9415b8907001e211445482c1095222f2160c6e5001e22a428186271c090a961038907054a02c443b8909001e0de45f842a5834a081c43b82ad041a02c448482ef120e0adc372800f054a0b0434a80d50a06236c34984710d1611cc1b98251008e24bc111875f0eb21edc4bb80bd1b550b061fb887701622424007869300ee1a5446d8dbb041a29e43eb8809100e1cac392845509820b0445d42a5834a081c43b82ad041a02c448482ef120e0adc34980b1001e23e448480770d2a242c46d8575054a0354467845b0a423472152c8bd13460f5a103c697120d06964838697120e0adc0d28207079602942818764840f241c15b81a5040e24bc46584931172140c28b8b8b08e1081e4fd85810d2a1a4c372800f040e035428183cb0d16253c2398251051a011c178892d001e127446688cf1036044c5d48940840f1604058869511b6003c3498077121221dc37282a5117a20dc45d8207041a15d41e5868b0e960a3467385870f6225dc25e86cc854b1a5446d8455001e1a4c37284a9115220d4453820d15b21ca440b42a38b722fc20d2c6951106146c269888d0ab62dea0bac5d90162242443b8081054617240ba81a50992149429184e112890a8e05888770dca0a8c15282ab1a2a185451d44d391062dec2c0800f11060354269451b91b6003c449888310ee20cc10686931122146c2c085db0aea12a444280d50a06221c238845b06e61dba28dc00f10ee2fc4446883301620de448445178dca2fc428186bd0b1e11c215bc90717e216cc0588909001e13c415b851b0a2e203a28dc907001e240c007869309e20adc5f885b30162242428d86970ccd146e5e982b717e2169c05889090a36189441f86611065146e058890917e216cc00785178d2e1712278c6e50d1609445f885b30b4e1a5400784f118e61a4c28b44bd92a21c5425e82c08a2f217447a882312062104480820b0226250439487b907f21d8c4a58c6e89e302c45f885b30b4e242400786970d26345444788f51046240c12a890089db1b240e5893489b31bc44e0814b0d0d0b162078723058912ee661827f19960dec1c481608413169c4c98cd1091a082207ec0fd028912e634c8e3488fb23a4465851b0a2e119e484845d8d36236a1f1c3a507c5104e22e868108fa119c209447d8fba140c518869308d311c41b9846888db23fc4888c7f122d119e35a845d0fba140c349847106e6119c234ce45192231fc24f88cc88cf112460289c288bb1f743408c690825116628689c288a7297c356443b8bda07b45e1413b8c5624d2045c13b001e022c0e98bf488671fb46a1442988a60e445d0412b803a0e440958cf708ed107e06880ef196a1be220cc9831701102e61c8a3087ff1d6c3be43ed920e23a44118e3f111d0d0e02f83430a2a21aa1f5c4271a850616018831918560fa467d80b3030a0aa21f4c3a708710f2613f812919250e1e37789ce86f7379460f414b88021eec0a543778bb622321b6c549168d056e2d58bf5177e267c0ad4355803e2fe21a6c68700b61a34373828e80cf231c42c80670d6d0a161c8828481c72c7c1f5840b095e1c1c07143478b4a09f44b8433b979237ea18bc31b18f10bfe02c874100410b3e09385ab18010ad6170859c8533168c60042858c16167a137c11b00d509b64a386aa84c71b7c18986d284130afc0274049841223d2002c71b0092001211ec5a1044f18644d342099082208c321890683df07bc23841fd9a7e0be20f7c9c50729070e1a78908838316c41de412d99be04b20dbc12903121672006ccfb001a02e20d0c1ff154505ee0cc8ca70c7605ea0ccc54506a905ee4fa803082f301c464f40f5850e03d42d2812705aa25620b9c5ab1a79056e6008125154905562d88c9a823b21044da88a4822f0a344bf410d8c12260c51840fb8a020aca07bc5b108922a6429d8655135e080431c803101d61c340db856e81eb049c11840c3935e13b430789828183250c64f409b84fa28da04ac6131a0d02262d289da81070b5c6fc407584f601d203ec69900ed002651d8c710e5e269407e81450f1e39840ea82a90d46029c004407b967e07ba035c2870f5101460fe80208097008469f89ba8077165c2cc8391023a04945d9802080731a8444040258f621fd42c386ad020a0aac6e2402380a224240118039132e0ad401286af1392086c4c08b3d00f2025407d40238072265c15a86af13920534011827115c9008e4cb8ceb056a1abc1fa804b03421d4c106870902aa1cdc3b8803b060203dc011800108d100ee4cb82b50d5e012c3a982631bd203d425d80228073265c013802519d60ad435783f50096068401b8753041a225417782631bd203d404d871f0e1224cc3e187a300721dc425d8459004605341bb40398342160c2e385f88047012c4cb8ceb03420ad435783f50e3e1d4438d873d0e121cdc3a9820d022e28bc0bd803b0112008c060807c804b00dc01380391226009407b84ab00f5)))) (q (q (q (ReplayFast.packedGroup 6 0x34e346834d051e264c5fe40a780b612344838bfd008702844204041890a121c2138bd7074d001e0038041008630a43034007814e1a8c069800701ae1212078c4bd0f6102b61ba89348157221457c883680ff101432e4055815a11ca004cac711d10006351869d040e236c185800900020a0c1848ca913aa06a402a868915fa1a84078810100fe01c45e683911ab20aa400380a7814e02ac239407f921211f459488cb100e116c03f84db11d103c600082830616015457e800913aa32a43508ad703520c240788145005e00ac0d8836d179906c66018d3505523984164846a81e30754153818b028a006c35480cd01e10156000823b1412002446d8909170a23a426d89090d4207aa000c0550012242446d86a111d2146446d86a7128e35cc40384db095e229431b827f0001015635086a700120c2c02a82bf0d4e242446d88e90a322ca426d833903610156004830b03d2015447441e98b4234f202ac8db09b616844f480550363201c4cb8c5b143a06c202ac5a113d2242446d851909b60006000884080130f2c050800910820c2c13f80551a7e34346b780591995015600f83c8801323d418583cb0b021a844a380a11b76002460b888f108207a402a400991b60f2c0508009070e2102004c30b07961a8405085811212210418689e9119616e44fa81fd1a5a0b34018831900110c3603b8581128e148463a81eb1012201c26b87b5132e11c435683730556163421641e992ee00920aec1e902b90c2e34b821982ae241a0decaa5037906561268ce1183d04f617781bf065e1cd438381950431038e157854f0d8e038c09e42f1874600c20f8c05f03e10b1613d898d06ae01c466d42c18b86151a15bc449186906f666e81bc852b395c14a42b399ba396206ec6590cb61bd430789c313061424076835d0ade077406e842b006102261008088854b11242d1866c80a31bb44c18ad506b203b402842a386160c3201bc03713f10a2e37a8441088e00c44ae8669062a07ec521425384020a1c1ac409580422a8c04a41a98d4206a2124c09f182908465d08501002e1bd4159856904220cf451e822d93423962110c22f08e508465d0820106b2361432e8bbc841f008c4fc4209861e0d72049c01d0125072e06d8cc6837b11c4239838b19f60082092c4d90ec901f63468bcd08ea08b42cd406980fa01a2085c27716ed039e22084470dea108c4ae8987019e03b44e984cc81c72034389855481c31a84480403b8076019204bc0b111d2025c36a8936812f02c44748907009e22e425788a516ca34f203ac24900e9021e2d1838f089200d41e281250021019e26d8a60806b34fc5fa401784f6111c2208d850fd1005625688a48003223c050821b004e311c43b816d11b61a844748909143a200438987ff0f561fec3da86c30c461b1c17b81cb05762ca455780670e461d540008015002e025c07381bd0aae0cdc21782c5075e078401a85a11b0100d647a89471b76044c2c5400189da1cd450e87ff0f561fd439887fb0eba1b1c17b81cb057600d4000820f010e0884263810b01c5019e3178900806b28743fa87310d8e0bdc0e582bb09da1c9c39a8461098a00d453b8211010d009e48480a10d4e223c15d821b009e313430282510412009c033851508fa120c2428bcd0eca0dac02f840109ae2a241ca89910b5203843884067809e028444782bb1212082410d82531012201c3ae8769132e287426b876508e6019c0238cbd0929094e050888f121227bc5c94209872e214c33c8cec804f1a9c05086051212223c15d820908fa009c43b8bd70d42251c5f2885c84131a9c05085b30d0e1bf43028c4d04a2242444786030d4234f44a383cf10b9009e48486a704360a5c62380270c0a201c58741b1910602845a940e192121a8c30140a1911e00ee0ab80b11212086c353803b11ea0284024885d182e094c48180470bda11fc4a687a100be2f72050c03b11ea02846b5857f1a92240a050c03b014202c4484815704361a7c46d80e110ee281c0138807017a232c06a86ef157a1a2c56182510eba0672070c6a10141015640280b112120e6c59482f300aa2932050c03b128e24e43fd88f50f0200ec0ab821b01421bbc55e80e08143201446d8901016224244a389390fea25dc6f7890318ea0284465805590ba35ac06a403b857602c448481570c2206c40a68ae315ae00ec6f782091206028442e403b8b52015401d420990be2a74101c95b073506c630880b11212240c411810710ee1a840d84107820e080a0d8cdef14cd055e02788b8825f00c429a8c34809f013c33e40e18dde055a027c46503621a9c5f580b105160824308846501c2013c6b587d509be0a8c1c98a710d4204ba151cbeb01621a9c232828b0c22013c1048d6b01c221043fd875d111e217415d87de85172fac6a4828b10ee2fac35384650162242407082a318421342151cbeb01620a2c43b8909054602fc14582a317d611941cb88db0d4e02c407082fb054a2eda151cbeb08ca1a9c058884101c326d4070428b97d63524353846517d60a2c1cb88db09be0a8c6108841111e287415d82a58ff61d746b587df10b90a8e353846517d60a2c1cb88db09be11543508947108236ec15183cb14822172151c841128e223c47a82a3130a209a151c57f11e90a2e05889b51a92038204ccbb1102900d601a8099010d) (ReplayFast.packedGroup 6 0x23d4447807b0092001c0008877104600a44838947055e114c0f686370dae240a014c82300f624044478049001e01dc4818a9f0efe00a203dc099072e0274349890700f6013c55d409f800e2d0a04cc009136a2f5c04e8099001e013434f8001000e242443b804911b614641f6409d8012001c13f86990d2618da04cc6990d261a7c48389090002012446d84db0a32039203ec9070092136c57d885d000e000443b8a1101320fcc3a3407b920e013c003800110ee1efc4364063800e1f2a026c6d70011012600388e88087008c403403b800e0dc4541402983da000443b8c530f220bbc1578a171211009600384a080132a54003c04d000221dc058890900121bbc343868b04a2010c1c3885d000e00943b488091552145402b8a4c804b000443b8d2f10b900260048025008626d451980d5119500960048043136a2c42004c0b11212000443b80bf108200244478049004a0edc6c780b11212000443b8065055e0bbc0f6802913d20f5446d80bd101a1c4c1398330805311ec000887700ca0abc058890905de217457d821307fe29ba004c049004a002401488db07aa018c4f4881b00f6233a004c88f000202c44848703001200ec4074009800221dc032888f016224240248025020e20e40b680b1121201940008877023200244214029896e0124012807d0052232a03ec903000221dc058890910ba084c57d8065111e0abc177802500f6206c0048bd905ce209203dc00110ee02c4484885d04262bec032888f055e29bc17488ca80c700045818be1034d00a603286a7016200046618ccb003e0f4401486a48093223c024807b000221dc03280b100c62422024c07b004a035405889090002209c02486bb0e0501ee012825115810096012888f04e6208a012c06501622424012888f000221dc4818063855e0bbc411843b11e90126000887700ca224c15780b11212217468a88cf06421d9c3b489970ea61df440484150df61e7419985d3017a0fd404f813c8087010c032402580ca132c0214009801202c4484800110ee03540128cc31996007c1e88029048a2c9c42e84b504261d941a18685031100a66618ccb025227d413f89e9086a30c425d81b70306040c2b58143128500960008877016208aa004c0650dde0284003885d139e2102003cd49000221dc03280b1121208ec10982fd17b21d944cb84d7082100060038b490012019405086f315b21a8c03280090002001c350885d11b6232c411845b004a36ec4a3895711e900960038065001202843798b6916250026004888f005227ec42040098052002435089010092240c2ed8a930656000442e80b100ca028448484e710820bcc4bb8255004a208a024c007119600a437789bf16210026020820700022174179832b0012201c4cb806300f6012443a86a1128e001c0a4861116dd0126031807b0d42251c0038049169101ee3508947009e001c45d85dd117a01ec3088af480f7001c6a48b4280c7013c45c88f50656000442e82f30012201c4cb893900522104024c00709962c4a014c0071691002600080070d420e6c66288f50c2211f2003c00711ea00a435080090d3a242403e882300022174031888f04b6240431786310ba2003c0038049120e01ec4a38dbb07de1d9c3bd880717b208540cd8cc5042e1454242848300be090c04e87b70ffa1aac26b847308e201644268d430e160e2c15983230302008204ec5870b0a053c19a809d017602b203ec009001e241c031807b0d42001c4a380010d3a24246dd85d107521b12031c07b00121bc4031407b8012003c10c4063801226fc003800102490026103869d0d42001c4a3830b001236ec000885d1212105c47a40098d2e241c02788b9000e1a8430b8907005236ec000885d001202c44c989fb0392242442088db0416240c411890111ea2504078815c8013001c34e800900d900a6003830b00b6018c01486a10e2e236c34e80098d4201dc4838947001100a6003830b0d42016c483894700022bdc52c869d03c600a2036c6a311b50026004890880c7016c4838c1701aa0eb461080a1023901360ab8064800f001c18540418d3a2422003c00717de135c1c484750fc21a840008cd30d2e1a7411e89070d46242403b804118fa350c28a8b210a9200c469f817f059a04a415481d70bb22992020c00707121f8423a8cd317ae01f4351869717de002c350802b064601042428b9f01ae0132020c02b005a1a8c5eb87e1047a1a5c23a86a100021c2c06680db00820136287835500fe062c2ce822f0551010669f8d4b0d0a0582003c001000e2f5c2108073005a036c019c3a7090500a6000890910ba21041e7888e800f001c35080010082017c730806d185211d42398029003613fc28680b70a0a236c483869d06da00bc0c582a905d60c9c5d3848d00661a1c1a2868c8067000448486a110ba168403b86c510121da44748ac70292082c133823e80530104730895f004207e40208e6112be1a8c46d847309ae11d4614806d00be00cc0038001014e034c2d085930b1e1a5c34e890717fa0f4402189070d4200840c986f31ab207d434589430062338c20482a902e200a428e890280531a2c1288909120e2104000885d04160cac350807714ca0d4c355852506061fec3fe87f500521d743b487d30f8225dc3ab82411206194403d8137029e2404289804d00c5)) (q (ReplayFast.packedGroup 6 0x29d20cdc36f07cd064e07c899a800300046ef418b8712165a0a8c38f08e231ac3f081d302a2007c0b8418994f62a52097c12f0d2212e20c0c89306ee2242097c12f0c7618e436887f9006104be420818303022fa40c486dd194e0c5c18d8441025d06263488699128e034a0c1c26304f61b7c03a82c083031a643488947030214dc06941818d2206040c18ca701a5060e18b8247091106060c08247090906066538a94810f12cc41a4035810e00d4306829882ff137c53f41798a8e05e20bbc45513be2eda0bac943186600c201fc27b007d05c625b850e82db12dc3524161896e15220aec4b70a21055e25b83e4811f023c46d415387c2236a0a7c4fb11b5052e27e88da82930f7446d413d8a66236a09ac52f11b5049629688da823b13e446d411989ea236a08bc4f311b5043e1ed88da820f1b74529410388c605d2015c02b04090406143821081f3007435840f7803a2e5a078c3d108a1012607c804881d313dc01440e58dbe03da03ac6dd00e9036e370870c81ab09f42f340c38dda030a069cded00bd03367228048817f142c4dd40bb8a8600a2032cb5f00c902de3f980488163347c04540ad89aa236a000c001052902ae0008292814f000420f40a18002302a04fc001073102760008540813300046aa409780021be2045c001105101f600088ee80f7000444a407780021bfa037c001052101a6000886280cb0004489406380021bda02fc0011231016e00088d080af0004423404f800216f2026c0010b69012600088fa808700042db403b800216ea014c001120900960008d6710c6097444a400f800218ca003c37319ad001665381990b210006003800113f60014474400983a6043a000c001000b12bc0024001801223a400788b90162242400386f3000a0eb400088770d161a1c1e58765051a2f34280814b071236d42684009800a00240148024801300240034029925a02c4484800110ee01940118767041a001c1e5868b10ba094417e8c76804b2944002400f800a013c0328465075a1282002c00f000a226c02780650941003e003800f151a00140078025007616b400386db139616cc1288691000200a4483403b99ca001a014c04f0fb1009600381a5001f0014003800f000221dc10c811718e613c4623400f800e2f4c10c4005801e229400288cb004a00ec0148007002231cc66889fb057e23a4484890311ea208c02182eb0e5e2694038829d090601246dd869f0a9200bc20e80fd15fe37ea024c00110ee0c040038c73120e17b41f780490f9e1edc3fe827518ae13ac21e862b179d010e0038cd112060094639890713f60afc47a85ed00760a2434688e91212000402183ef100e01243db87fd15a6236c02b869f0a2a1b2a024c007005200444e585870b0a04141b98dfb147611c41fe833f077e1b044d2404391ea240c48388e9121236ec34f88db170a308c569403b800e00946688c7313f60afc48388e900522424000887710ba084c17e890311ea208c2f6826117b2265c1f78ad31b76009e34f88da804b00a40038cd11082242401380248053001c1468ab8804f001c000867b10ed0096003800113e221da002c0070db62a341288b690d1e33f40008153129e1a6c46d8cd10d3201dc0008877120623d442088231202044c4a087b10f7225443b18b5112aa2e241128a2707a60f340bb8004801f001c00088770932003c45080b100ca0f2c37989fb12122174345894f106a0bf412880231291003e00780b111d1003e0038cd1001e0004455400f800e1a2c004c6f311d1001e024800916020124004800110ee00940038909004e0ab442e82ed001e2be43bd8023120e1b5454b8370800f00a4004800708f900a601280290002010c00480070451009e0148009008620e2007c04d001e009434d88db0d2201f44474009801200a4012803b1a4600ec0128027111e1a6c46d800f0daa01f201dc00110ee009c34d88db0d7e00a4012804900de241c02782fb12ea2004389803b0f7e02aa01dc0490002009c35f806f0052241c17d869b11b625d440087130ff61da43ae85b3004a253c42e8877157209446848963111e088c08282ed18f624c421b8047026a017c0f08475076a121a013c029000e000443b8c47004e003c00385b31061009e0008007005200944848049072e236c28c88f0804b00a4003800110ee00946b58c47004e013c50b4025804e119401240279172009c03180290092000443b8841111e025c15680e904d2016c6b5803b1149016e65689cd1585009e01380011212281c0148841001e001c00088771be21df43bd875d0046241c02d801100120f045614063801e240a01dc0270d36236c007804900b62b8c48384b900d1009e04f80271ad600ea026c029000e018a013c027008712640244027801e00a4024800110ee20e4443881b119e0ab45c3803b0efa2f5c3ae879f1191003e000800f120e00a4024804d121201ec045885d129e078c02182e9004e3422021c0290092001c000887708fa2db40218aa88117001c302407b800e0134014806380023832014c009005226d448f885d0052169c024800110ee223c411807b120623ac04b88cb0116018a03dc00f120e013c5eb88b8805301ec024800110ee223c47a802910ba22c412e89b5104602640078907128e351c5d884668133240403b890316ae2a6a014c9b504fe) (ReplayFast.packedGroup 6 0x140c00482d7050e2c4c68d82f8810b319434b8c91010a20243878812817b26e405e40c983f226e40424095812a030600482d719d1025600486ed05ae020c13d8129094a03b404a408594921484466808510dd02f645d8d2918c102163128084816711c404981650ad202ae29a89e70871027e63785030012341c041805900fe34ea04ec99f083102165d68564801300a40048e7880fb04d4323407992ee24fc3648a8114f9016e02d823080d30494241405b82462a8a02acc0d10a50116093804e801300a4348800900aa011402d883311321a5c434807900d2056c441406980b60154651405b808a016c3048a7b0d2e01546328e2f0012015408486830fc625dc0a1405b8012015408480a10d261a5c25889b901910116348804500aa0282022c69700aa0024022807b00ae21dc03e82ef18ca14645ba404580aa0cb400481091372002402a869718ca0114081810900b5000e0018367098501160848519091e222c4738873107a011415686830fca1f8c3f7875312ee1c4c14f84910666021425f81bf17be2d1202dcb6110e50116022888a80ab1a44034850300b61ba404e8c6f13ea015404f8d330c1206bc2b6409f80520024281809d08e20dcc02d806913ea31bc34b86e90d2607bc699801300160dac66985730ada03040c9801b0a2a28c409885d90cc6199404f85e50fca1f8c3d98977085a058c47f409f828205a204ec05b16260156374850300a9016e02d8c6f00d227d469980090a0611c40238697013e02cc28a809d015502ce1d88482813f0024034805b18de27d469986970a0611c402381650ad6145404f80ab80f6242402b887704d2083415682ef135a088a04fc009013b242408486830fc625dc0b1405b801231bc34b809d10ee01ec484805700b6083415682ef00ae011c13482230eb225dc05e8c64813b1a4c589850308e231a4004869706e62424632815f10121ed4387809d1b761a0c1358180813b20fc42184571619026624d88ae80ef02f446540698d22140c03b80690dd2015622480d100aa15ca045c01b037901de0348b130dd2140c0048c6f00ee182435e80b301a210e42208c9680ef140c23886e903de0dac5144069801201dc04f890901161a4c02b8069040601ea045c00900ae01ec156811080ef1a4c34b8d150012253c637804703f206441cd884b11321ce4440404591e60bbc43940098d2200244cd80bf152a002416f82dd009600244cd80f9162600244cd850b01b2011416f82d10052022c349847113ea0dcc1fd80ef08da15ac28a809c808b1a443498009133602fc54a8009133603e400482d11a2a266c28580d9055600a40458dbb08e20dcc1fd8909013a0e6c28a8809101a15ac3da871301be0ccc0c040098d261a4404c807718de00240b7814b154a05ac23a8381046e02ac08f8de5090e121402283a301ae05820b7c07708e505ae03b8c6f169101de03b802901161a5c63286830fc625dc0508143820623a203bc059013205ac05f80210a060acc08f869700ee27d4696803102862d6a03bc40b011600a404c8c690a0611c41b9846d1a2a06441cd400980122b6c03b416b8116104c01440998132140c54a40ab846e047c11b812301550266349869101322a52081c51902c503264398a5b14f102665898697013200a4045840b18de01644fa847101de0dcc08186b502ca15ac28a80c908da027604e89b918762f420b2c3fb01e1057e0af8891110e2fcc449415f82be23344678caf10dd057e29080bd1876391c5f9887a81332c4c447802901162a54637840b08e20dcc04c846d0d2e28a41b5839507f633246a185150b9e28b412f409988e231bc02c840b17de332c4cf89a7072204a404c823101e2057c66481d7086503664cd82d10c260e4415a8476811706cc04580bf1529022e0b28503044206cc00e801f04a20094045810b009605940b78ccb0026013406c816b028231b20b2c5030366022c128823102ca042a0d9c08b04a2266c119823100b20084091810a82df140c12886e901f2266c11986bd00b2270a07cc6e901f1059608d822c81b3004c026816e811701ec06c827301150366128802501b2125c552816500b202fc010416588f208ca06cc6911622016c012807b002609cc0458497154a1a5c03d8025036609cc045805904a203641188425023604fe116802081b301ec01281b304e6022c128899b05c211c41c2822d094604fc126816501b2074419241b384a208d411981b318cd085628180290bb2106400e801f00962eaa0c0c88d03021612016c02d07d5084634187e50f66371a103c59d08c608da0b3c16502ce16c400942059976395a09dc62d027507e60fc8b3504ae015a0fccb3500d107d62f8870683db0b241658cca83d70b6c4f241e9822e2fd20f0c9030bba241a01bc90b006e21e20ebce5719862e8c0be8cca8193032422f804e83ab00d423989f517de120c6998d5b074d06160928535128614e429b803508e611c45f789e71cc6050c0b68351024206120d7c5350dd21af463784710166064c4f3804b08920ecc0d7419398de02cc374848703260da20e9c01f003605720e4c3a713ce112c23a812919a506de01a85050a020cec242848306d231220d8c035162506a608c811d0041068637a84490b46158433b81a10831022637a8088834f07ec0ed8672827b04f469341a58892))) (q (q (ReplayFast.packedGroup 6 0x1bd40b181ed006601442828d3f0c3207fc34187e312ee062c2ae85671c5a188c36282eb06b201bc5aa81b683170d841ae830900dd014637a85ef17de11cc01883a703f6014421c40338dea169410080330bde2fbc239805107d102260c28088830f05b40b1803502ae015c0c38185156d061e01a8ab701130224008813b006a168c22486f50786077c1d18155006207ec0284089827600d437a8089040219540aa80ed178a01420c2c0eb0dea11244b5415782ae00a2019cd3f03fe141430c818b0cee2bac2ac803282af017c06e4091841e0242004c47107222fbc23981d50a6a00244f381570bf618d42eb81871cc506060b6816302e300d44ee413b88921bd4642856901da250c30c81fb0349015e036802900ae017c03dc4ab0275017e0c0884080b71bd40928c8900b6047430c405b8dea049464481a503fe06a202bc16d00b605c4484806d00be01ec02b811710ee08341778bb50fb505c6036816d02c600d40c2868303e605c40c7418580b605b408b816308e6049402381d51082037417d894f1361016e014816302da016c01a8185031f04c424d812a830b05b402d8163006a01b40f981818d0605c63f2802310ed05be2fd80f682db03fc014801591d2058c647801482d7135c59941658dba14dc21884830836325a06bc0d7061205941d284a682d325dc3cc85270739059668b89291595058e0708028801300240c241618012074a0afc00903c10576004816c82b700240b84155801205720a5c009169d029e00480a6828f00240a340978012025a031c00900c5050e004886480bf002402f41418012225a09dc009118104d6004891c82630024456412b8012234a089c0090c3d0446004882a81c3038447a405b822e1bd403481250ada15a464480ed0882279c02d83a681c3038427b40d38012034a086c317088210c2081c009093e234a070c0c101ba2104232854d0d061f9410e802301c221da07cc5f70d5a067c2c340d79252035a041c6f50106358c4d740f78dea18d4336866f0882065a077cb4b0041037e224897901050376004890681b317c42718a6081af250c24140cf8a421f943f1899712ee26242f986ad0a4e07d427640cb91162164179819c8187220c3678850817f1b245a68531019501460768050815724d409d840f1435027e10086550dea0a040598167028225b44a18c32813b0b0c5d28a68811700243354083889232242b984e912850146165809e80130274004808305ae03a402886090342341c5518129040d020e00480e900a202ac045810d0105022e07480510156140c045812a8157027402880e9001218240d080a480a300a407480ab00a2033c73c40ab805223d404580c101d2014405885030d2e02fc06184730156011c238894f06e6208c0048693022608943af87b7177616242ba82148187030406180508157002428186ed0156270c35c80ed141615cc4a186650411030e00480e90a06030c4e180ed190a2c4a061c0090a060b6437686bd05b602f205fc0c101d20eec00480510a0602ac4e180ed190a021a055c503001211c423982d90dda1af420c82db017e02ac18e40c19cf200a2045c009013a022c06080c31625033e00482d70815030601487dd0117002404e82010d22033c04586090b4a1a4c2a980c101b20024375860915d6283a060c0090dd61694349860901820712067c0090dd60b5c1438253130e30fc06789c30d7a08c40918aa319b5022e34880d70142002404e80dd0dd6035c10080df01162a5206fc0290012027406e8c650dd61a4c06b8691040207e454a80d908b2270c2398ac505d61d84474408b811616c46c286751865037606b80fe81b3002410085b10dd626644c1815512c21af469081dd1675035e004809d0dd6030c06c850318de0b6423880dd01ae282c18e40dd909a28a206cc09d0012030c05240c18012080437580dd12c2154c0ee8447130606b420c40b381d60c441af409f85460d7204ec02900a31a44028408f8712023a04ac1731529022e0048281094628f4045818e80a3014427b408597060d3a02dccd308ed0146484805b0d2e021404a8b17010a016c0418050810b027402d80830d2e1a4c042409d80b6002406081f901061a4c37689dd014a26a42d583b913ca07ac17580ed14160d740fb894281070024376850318d211c407b83910139016e349805b013e01444ee80830a1202cc004892304f6325426e837a8107027c02d8051010602ce34b8348810700243768923010609ec0d58d0706ca03b426e405193ba029406b800905021bb405985690a0e01446198d8481af0024494894281670024140843f0886035a04fc05b01be027c00486ed0a0602c40778c6f08e202cc6dd837307160362077c469016309e405840df80b6027c28180090dda02ec63789f5016634b4494803081af361402840bd80962c4a02dc69300b6035c34b808592062cac05e405b80b607e406b80650d2e02f202dc0d7010a002416b8697050e016c00482d71b76341c11985d90c3608c464a84dd020a39842428515069e20243da858711e902f625580bc81af37bc34b80d712062c5c28180090dda341c2ec8b2b0fa22d744e340d7810a140c238837318de36ec00486ed01ae07e405980bf01b310642ec821081af140c0048d07019301fc5d040858d2602144ee8c650d2e035c0648c9081af) (ReplayFast.packedGroup 6 0x1f944cb802301ea03fc00888b91942014c2ec80a50dea168c22481a5054a0f0c0fd89e080a702942d1818502dd010600080f504f6005c67f819519ea0dec038815d0bf605bc31a85931c5a0f8c0cb401d805a1a0c3f1897708f6008c042854d008201a4000812504f600ec67f8055003a0b5408e8c9d08be0174029804f015a009c0a3815315210156000827b19fe049419d8119004e0e6c175824b01323792020c6830fc621dc23d80850a9a0104016802300b6015400080f5024a09ec00b819519ea33fc1bd812903520fc419d80999a160524056401b800209ec00d82d509de117c433408581fe00b63418877004600b4042809714aa240a043c001071e2fd40438c28812f00046618ccb003e0cec16981290dea18640ff844b0372152c17181d705fe250c4ac846f0bde2a2c6ae40858fc625dc0118099010a000413d8b2d0676025c04e804f048a057204ec00117ea10140a84097812e057204cc001004603d404c402d8046022c54a8019824a006408b8bef08e6120c01683a6812f10a400040959cae0b8a045c001071e2fd46148015010f05ac17f408385660002011c0230175010617e821312ee24fc0208b0a80d321dc42e82fd042625dc49f81c300832a044d980c70a55008e0118e78807700044fa829d00d1008e01180dc806f1bd40008cc313ea00dc6c2830f0a6a17bc64f831d0a02047c6fd40378002005c13d8cc3078e1fa400f807f063a069c4a14023921200ec01b86830fca1f8c49f897709ee008c43b8a550066208c42e81c3042624f46808b630a462a043e4813700c224d45bc87048077242427b80190d061f943f787130fc625dc4cb803b10ee223c157804114fd00ee00084f7003227d401b86830fca330c13d887714aa23d4481821f0dea24042ff863501ee037c01d4019822e11cc00c8470806f00dc06e405f8002048c08d8d3f027d00e60008201050e108c12989ab088e140403f822101d617bc716896d02cd00de48486830fc600dc43b8b9910b900de27b8877006e1a0c48487ef0e261f8c4bb87e5132e295401c82af0e8e010620a82ef06620ccc27284e303461c1c0df40398002223c0808902806f13dc34180238fca1ecc08b847106e6009c4a38dbb1b8d006609289f500d20d0405680271522043c0cd4015829e26ea001c21b000300a406e80230002210400c800302121a7400a87f70fca265c5018699006d008e00080031082042434e8015041e21ea00cc001000621040a081090d061f94011869d10d1000601489090002000c0f180dd1082017c42e89b70d9d000600a80030002226442581350fee1f944cb89391aea008c01c40019cf2037442084650032153400181090002010402f82bb01061a0c3f287ef132e1c4c2f98a1d12720fd44658cad019e092202fc003111d01060008003021203842c08015029a05cc34187e50fc61fbc387899712ee1c4c02082bb143a24e43e683f5033a0bd448185f31196259c49a89450e7602745008af08083000c08a4001800604240708019002a025c02f80010081017e00c80030212038400a809702e60106049868319961f9400f899701e2034426b8a1d111d006601480dd002a028400181090082210448186830fca1f8c387899712ee17cc66280cb15de147c00c8cb30b7e213a020c0ff000604240708041152a00060018bf5185202d46698cf7000101060018109012a0382001c003005100ce1808bec80332a1449a8c590e0d000e06e80331082017c02080870116232c29089c7010e022c465852108b6017c14b80830c5a18ac34187e50fc6265c3b689770f3203642f9898900ee00644a280c50f0e120424d800302d1022e02f80830116021c34e885d1212082c34180d90c4202743f287e3132e25dc49f85f3196609644a2408b80be0a5c04180e90656005411d869d121201b406b86a10d06208c6f789010fd61f8c4e3815f0fa625dc31085250ca20e6c0f28306810f01b402f4083802a240a019c27110810056014801500660eea00ac029011600540fc8109016200cc0418131010d020e00a81f9016203040438449010626bc048809f0382100c0da8112826311244d78091013e16540e0408b811600a2048c3a107463614253408b854200ce1388015805200540b68163006604ac24d8131006a022a019c01513ba05b40b18035002a00cc420869d01210056019816d0dba1a7429b801502760c7c0b28181820e02920b2c0330a6e058c01a8c97090504ee01986dd0a6e04ec0adc0a502af27d415b413b8066058c01a81648133004454a80518b4630a41c78bf5016a0f14222815a802b00a400a89dd0132005402840998fba0056019801501860262077c45d089204ec2b0896901da0552061c5370cd20294241818505e1026607f8015805200540b18033191e1b7c29b8483192e18e42f785050c320762044c3a10c0101be30c80ee80af159463a893d10dd01460d88162806700a40198b13030200ce484884102da015c4fa8051006601bc0a5405792122104028803300ae05b40b180dd111e0aec3418a690e1e135c26f819d117200242e8406f896626dc061405182da058c01a8e78806705b40b1803300a2235404c80351a9d0146019816302da015c0ab808913d500ce0c38b13030e055c0b68033014a14e407586f501f615b441d8cb68067061c0ab80a502da)) (q (ReplayFast.packedGroup 6 0x39e40008005001213dc1288b2d1742007c280804b009a004c06a822c80430e4403f8020804f250c2424009800a002400bc277111d0026004800504f204441328143002e00b403d401781a60026002802f1656009c5898005005e0044013800904a22774005c001002e002c69f850105a61fa46fd8c9d1b0a047c237839f1cad002e00086f51912020c0058b1d18be25747098c9c805f009c0048033005e277201ac26510b900ce01382e4805f000406489ae805b04040004027800a00b4595802d001200141288037004e01040528001002200dc0c2829d18ba00bc0b0840112ba05540968238805f00040c2829d0022317437a8c890bde250c6c28c2d0fd20dfc1bd4027806e009a016c009000a0944016802f09562bca017c00104021bd4661805f0072059c19489d301d603ec5d0402d8402002437a800504a200dc059892902ea0292004c7dd060a00140048b2b01fe001454a8001040209442d88cb917420054222838b00fe2814338847108ea188c26b82050556284c02e8a5c80132a540048005001b09e45bf4009800216c404880ff174211141c583bc800b03740048699000a0024006845d0d061f944cb88b909be29c4480400f80021b8413d83131a06276400d803f011a32ac19d874f0166049c07e838d1a6a00bc0ed83ab0ac61b4a002c00500ca003600680050012003c01680330d061f944cb8b130002262c6618ccb003e03c434c818d09ae072c0534033805a0014007800d071e1a0c3f2899717ea000426b8d3f164e0632016c009000a003c34187e5132e1f8c49f800d005a012401a803310ed00d643d8893064221840f8898a805b001400786830fca265c004802d10ee23d4019c8e3111d00b6001887b112610540978c9080470004370801b0676007c025400f804600340028009001e00b458980010dc214dc4c5809306960c746a0812905a608da016c00d00460004043801f03f9003e00086e104f60c4c00d803f06760d6400f83910556012c00787fb0d5a176401040238916000400286830fca1ecc4cb8009001a008c232845d075a00b406c887718ae23d442e85ed0fce084c35684d709ca0aac04189330e3603cc3c2846106fa249c08285770e0208dc0408061008e00f2016c0051205008e00086e104f60c4c34c803f06b20aac00ec7ad0d0500360698a9501fe23a400686830fca0004004845d132e2b3c2ec82cf02a21f72006c0090d061f94474899708ba136c34c826c800b003400e80050012052c01a8102800b0034004801d00460014016814a800b127c09580050185008e072814a803b034c006c01d162600743ee8171001900760008023001a002401986dd0a6e00d400e84830076330c18f86190392332a00ec00900460074019403b8dba04340bd40358a6e1b740ab81068067003454a85a31a7a03fa011c03316260024011800d012e030a019c00900460034016c03501de2772011ca950002003407a80110012117402880fe803300643ee400d801a002434c894710ee06ec447401d83021b7429b815a801b0034004801d0186277200ec0ff001b002434c894708ba003400e80050175007603388e8801b003400440058002330c03a86df0a6e262c18e82d303fe036c14580051a8601cc67187a68033000436f83131a0627640c18071033225b2006c001050e1b7c00680e519862c4c009805f007214dc07384cf0461003600082010dbe2e8454a807f0b62295a004c0dd1212002400c88771206295434140099212192400c800d0046002468a8877111e217401682af0426007445c84df176e05dc09987f50ed601e42e58b06803b00d42454009803200340118877111e00b4004817f11710026000888f068e00d44118c0714fe232c26b89f50011006673c8023003a07a400c8b12805b21dc4478a0701c623a200ec01d0045003606e800d1211009e01d80a4803b022c54a400d90ee00740068027005a1a0c3f1805b12ee0bf403b402d804e00b4006801d10ee008c019868314aa1032019c00104f62cb419d801f0179009e011801d005a27740f48b12804300044d380450b39003600e80270fba277400080230d061f8c4bb803100ae188c01080ed05aa01642828cb108ee0e24042800d02de0572010c0010dea1864019839112ba01bc010808503fe0d8c0ae403380021864635859d025234fc0108477088e395c20383df02b900c600086f504f6005c596861906760e442808c6b08ee101c72b83d90b3a3614117835b05360d62013c023003a00b40198ae100021bd408b802700aa18640298c6b02420e44591895d03fe06e40be8069088204f401840698dea0ac403e856880a70154029861900d2021600083910712164c04a40698002045c2ce847705fe395c223814902710156000811701da0b5402c80b908ee32c40474053844e0002019c01d005a05c4011402d8fba007643b86830fca1f8c4cb8977127e00b400e803300a601541a7852300b6084c17e893d15020e6c45c87230b820ae43e4405b94aa218202ac02310ee1a0c3f18977005a0074029805502ba000413d8cff014a000413d809b13ea00441bd829d0706022424183bf07c60f7c2b1855f1b0a0af202ac06300aa0bac02d82fd069e017628c885880b7000413d801b0676007c1e3898d00e232ac66d812719e101564c788e880a7000400e802d0d06) (ReplayFast.packedGroup 5 0xa4002869d01ba00040038003002e094401e8005003600cc0118b2b00763254730805480030004003825100060014004810b004a004c0248041007200b40104009800e00042328003000a00cc5958309001500060038003000a0004595810b007600c430c8188800f242473c8003000e003c34187e312ee00240e788e9001a007c043848a8017001400d8033005e00ec028802b1172002c0258ccb17fe005402980630cfd00360228cca8017007c00c80388003004c2d28001050a1864016803e800f12ac00188b90966323c452400381ba011c01a8005052e003c4a38dbb000e23d4013801d14c21a0c05187e50fd61f8c3d989970e4a1f4c4bb80f90b0a079c383800312661e244848def16520e6c005824f05ee0bd44a980ab1215001e0038e78801702fc4804007801e36ec4a38035000e042c0214007801e36ec4a38035001a2c4c3ee80cd000e0044128800b165500360078dbb128e00d400680371656010a006c00f1b76251c01a800d000e02da01ace79006a150a023c69d000900d602b800f1b7600d402d4043800e23d201ac057000a01340218047006a0162023c0470612013c0ac805080b723d400b800794c21a0c26b87e5000e11c202cca6109ae014a027c01b0612035c0274057801e251a000c9ed000101560ca800080a708b40004051878e0002027c2c500010136137800080970cec000404981360002023c06b00010116661800080872e840004041838e0002001c00315d100fe0548000807b33fc000403b839a000201ccc93000100ce5648000805f09ec000402d80b20002015c2310001008e119800080370b1c00040198252000200ac1210001004e0938000801f1a84002400980da0016002801700020024002825100262cac1898d03003200543708075007e006c1ac82d3001e013c472814503b61b4c29b8ccb15c1003e011800e802b03fc54a8001000a004c1288b2b00322cb419d80150fb90066000800900260014595831304a2006401586e100ea00fc1af8359015e0b4c052802f162500ae54a801980020024009800516560c4c008825100321b8403a802b007e010c1af8359015e2574169804b0886277414e83c280330004002801300122cac4ec801100321f74038829d1442010c2274013805a004a017c537063900b6017802d13b900be000802d000a094459680011742007c05e87dc805b0004004800504a20c4c51e87c702f22762004c0050012005a00ac09d002900260048005004f09e441140098012004e01a80048013004c00489dc802700040048013024e13dc0028251125232ac01340098002004c22f895d05aa00240b980208027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438259 : (runProg 6 (evenMask 217) (s2438259,get4 s2438259 0) p2438259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1463 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h76 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u12 := (R (R (R Z4026 u51 51) u76 76) u115 115)
  have good : Claims4 f s2438259 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1207,(R u70 Z1949 70),Z2783⟩,⟨⟨Z590,Z4089,Z590,Z590⟩,Z1406,(R Z2196 u59 59),Z3052⟩,⟨⟨(R u65 Z830 65),(R (R Z4153 u51 51) u115 115),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2366,Z3317⟩,⟨Z1035,Z1721,Z2541,Z3619⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4041,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1291 u58 58),(R u71 Z1997 71),Z2805⟩,⟨⟨(R u6 Z651 6),Z4105,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1452 u61 61),(R u44 Z2234 44),(R u125 (R u121 Z3149 121) 125)⟩,⟨Z880,Z1582,Z2394,Z3380⟩,⟨(R u6 Z1076 6),Z1774,Z2684,Z3737⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4057 u51 51) u115 115),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1346 u59 59),Z2045,(R Z2854 u115 115)⟩,⟨⟨(R u7 Z700 7),Z4121,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1499,Z2294,Z3231⟩,⟨Z929,Z1618,Z2420,Z3500⟩,⟨(R u7 Z1122 7),(R Z1849 u108 108),Z2700,Z3806⟩⟩,⟨⟨⟨(R u12 Z477 12),Z4073,(R u12 Z477 12),(R u12 Z477 12)⟩,(R u12 Z1383 12),(R u57 Z2081 57),Z2895⟩,⟨⟨(R u12 Z745 12),Z4137,(R u12 Z745 12),(R u12 Z745 12)⟩,Z1528,Z2336,Z3300⟩,⟨Z992,Z1639,Z2470,Z3569⟩,⟨Z1163,Z1889,Z2757,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1215 u72 72),Z1958,Z2790⟩,⟨⟨(R Z602 u5 5),Z4093,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1414,(R (R Z2221 u108 108) u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z849,(R (R Z4157 u51 51) u115 115),Z849,Z849⟩,Z1561,Z2371,Z3321⟩,⟨(R Z1051 u69 69),Z1727,(R (R Z2565 u52 52) u58 58),Z3661⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4045,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1295 u58 58),(R u71 Z2003 71),Z2810⟩,⟨⟨(R u70 Z667 70),Z4109,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1475 u89 89),(R u44 (R u12 Z2238 12) 44),Z3178⟩,⟨Z889,Z1586,Z2401,Z3386⟩,⟨(R u70 Z1089 70),(R (R Z1796 u67 67) u115 115),Z2688,Z3757⟩⟩,⟨⟨⟨(R u12 Z424 12),Z4061,(R u12 Z424 12),(R u12 Z424 12)⟩,(R (R Z1370 u89 89) u123 123),Z2054,Z2859⟩,⟨⟨(R u7 Z706 7),Z4125,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,(R Z2301 u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨(R (R Z949 u67 67) u115 115),Z1623,Z2432,Z3517⟩,⟨(R u7 Z1129 7),Z1857,Z2710,Z3824⟩⟩,⟨⟨⟨Z490,Z4077,Z490,Z490⟩,(R u12 Z1387 12),Z2126,Z2903⟩,⟨⟨(R u12 Z758 12),(R (R Z4141 u51 51) u115 115),(R u12 Z758 12),(R u12 Z758 12)⟩,Z1532,Z2343,Z3304⟩,⟨Z1000,(R u1 Z1656 1),(R Z2482 u108 108),Z3575⟩,⟨Z1176,Z1905,Z2761,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4033,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u57 Z1226 57),(R u7 Z1973 7),Z2794⟩,⟨⟨Z619,Z4097,Z619,Z619⟩,(R Z1425 u76 76),(R u44 Z2226 44),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z858,Z4161,Z858,Z858⟩,Z1566,Z2380,Z3335⟩,⟨(R Z1056 u69 69),Z1736,Z2580,Z3684⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4049,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1317 u89 89) u122 122),Z2017,Z2821⟩,⟨⟨(R u70 Z674 70),Z4113,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1486,(R u44 (R u12 Z2242 12) 44),(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z896 u66 66),(R Z1609 u64 64),Z2411,Z3408⟩,⟨(R u70 Z1099 70),Z1826,Z2692,Z3775⟩⟩,⟨⟨⟨Z440,Z4065,Z440,Z440⟩,Z1375,(R Z2063 u72 72),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4129,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,(R u125 Z2316 125),(R u125 Z3251 125)⟩,⟨(R Z973 u52 52),Z1630,Z2437,Z3524⟩,⟨(R u71 Z1144 71),Z1866,(R Z2722 u61 61),Z3828⟩⟩,⟨⟨⟨Z519,Z4081,Z519,Z519⟩,(R u12 Z1391 12),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2908⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4145,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1540,Z2351,Z3308⟩,⟨Z1004,(R (R Z1687 u105 105) u113 113),(R Z2486 u108 108),Z3596⟩,⟨(R Z1186 u8 8),(R u6 Z1920 6),Z2767,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4037,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1235 57),(R u71 Z1988 71),Z2801⟩,⟨⟨(R u6 Z638 6),Z4101,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1430,(R u44 (R u12 Z2230 12) 44),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R Z870 u2 2),Z4165,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1571,Z2385,Z3373⟩,⟨(R u6 Z1067 6),(R Z1744 u66 66),(R (R Z2589 u113 113) u122 122),Z3716⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4053,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1321 u122 122),Z2028,Z2840⟩,⟨⟨Z682,(R (R Z4117 u51 51) u115 115),Z682,Z682⟩,Z1491,Z2280,(R u125 Z3193 125)⟩,⟨Z903,Z1614,Z2415,Z3488⟩,⟨Z1105,Z1837,(R Z2696 u115 115),Z3783⟩⟩,⟨⟨⟨Z466,Z4069,Z466,Z466⟩,Z1379,(R u57 Z2074 57),Z2888⟩,⟨⟨(R u71 Z729 71),Z4133,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1522,Z2330,Z3296⟩,⟨Z978,Z1635,Z2463,Z3563⟩,⟨(R u71 Z1153 71),Z1879,Z2753,Z3835⟩⟩,⟨⟨⟨(R u44 (R u12 Z540 12) 44),Z4085,(R u44 (R u12 Z540 12) 44),(R u44 (R u12 Z540 12) 44)⟩,(R u12 Z1395 12),(R (R Z2169 u108 108) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z804 1),Z4149,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1545,Z2359,Z3312⟩,⟨(R Z1025 u5 5),Z1707,(R u57 Z2497 57),Z3614⟩,⟨Z1196,(R u70 Z1938 70),Z2776,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1210 u72 72),(R u70 Z1950 70),Z2784⟩,⟨⟨Z596,Z4090,Z596,Z596⟩,Z1408,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4154 u51 51) u115 115),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1552,Z2367,Z3318⟩,⟨Z1037,Z1722,Z2548,Z3620⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4042 u51 51) u115 115),(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1292 u58 58),(R u71 Z1999 71),Z2806⟩,⟨⟨(R u6 Z653 6),Z4106,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u61 61),(R u44 Z2235 44),(R u125 (R u121 Z3150 121) 125)⟩,⟨Z882,Z1583,Z2396,Z3382⟩,⟨(R u6 Z1077 6),Z1777,Z2685,Z3746⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4058,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1347 u59 59),Z2048,(R Z2855 u115 115)⟩,⟨⟨(R u7 Z701 7),Z4122,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1500,(R Z2297 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z935,Z1619,Z2421,Z3501⟩,⟨(R u7 Z1124 7),(R Z1850 u108 108),Z2703,Z3816⟩⟩,⟨⟨⟨(R u12 Z478 12),Z4074,(R u12 Z478 12),(R u12 Z478 12)⟩,Z1384,(R u57 Z2083 57),Z2897⟩,⟨⟨Z749,Z4138,Z749,Z749⟩,Z1529,Z2337,Z3301⟩,⟨Z995,(R u1 Z1647 1),Z2471,Z3570⟩,⟨Z1168,Z1890,Z2758,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1220 57),(R u7 Z1962 7),Z2791⟩,⟨⟨Z607,Z4094,Z607,Z607⟩,Z1416,(R (R Z2222 u105 105) u123 123),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z850,Z4158,Z850,Z850⟩,Z1562,Z2372,Z3328⟩,⟨(R Z1053 u69 69),Z1730,(R Z2566 u58 58),Z3663⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4046,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1307,(R u71 Z2004 71),Z2814⟩,⟨⟨(R u70 Z668 70),Z4110,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,(R u44 (R u12 Z2239 12) 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z892 u66 66),Z1587,Z2404,Z3388⟩,⟨(R u70 Z1091 70),(R (R Z1798 u67 67) u115 115),Z2689,Z3762⟩⟩,⟨⟨⟨Z431,Z4062,Z431,Z431⟩,(R (R Z1371 u89 89) u123 123),(R Z2059 u72 72),Z2863⟩,⟨⟨(R u71 Z714 71),(R (R Z4126 u51 51) u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,(R Z2302 u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z950 u67 67) u115 115),Z1625,Z2433,Z3519⟩,⟨(R u7 Z1130 7),Z1858,Z2713,Z3825⟩⟩,⟨⟨⟨Z512,Z4078,Z512,Z512⟩,Z1388,(R u44 Z2130 44),Z2904⟩,⟨⟨Z775,Z4142,Z775,Z775⟩,Z1534,Z2345,Z3305⟩,⟨Z1001,(R u65 Z1670 65),(R Z2483 u108 108),Z3589⟩,⟨Z1178,(R u6 Z1909 6),Z2762,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4034,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u57 Z1229 57),(R u7 Z1974 7),Z2796⟩,⟨⟨(R Z627 u69 69),Z4098,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1426 u76 76),(R u44 (R u12 Z2227 12) 44),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z860,Z4162,Z860,Z860⟩,Z1567,Z2381,Z3339⟩,⟨Z1057,(R Z1741 u66 66),Z2583,Z3689⟩⟩,⟨⟨⟨Z368,Z4050,Z368,Z368⟩,(R (R Z1318 u89 89) u122 122),Z2019,(R Z2829 u51 51)⟩,⟨⟨(R u70 Z676 70),Z4114,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,(R u44 (R u12 Z2243 12) 44),(R (R Z3183 u58 58) u61 61)⟩,⟨(R Z897 u66 66),(R Z1610 u64 64),Z2412,Z3441⟩,⟨(R u70 Z1100 70),Z1828,Z2693,Z3776⟩⟩,⟨⟨⟨Z453,Z4066,Z453,Z453⟩,Z1376,(R u57 Z2067 57),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z723 71),Z4130,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1518,(R u125 Z2318 125),(R Z3262 u123 123)⟩,⟨(R Z975 u52 52),Z1632,(R u44 Z2442 44),Z3534⟩,⟨(R u71 Z1146 71),Z1869,(R Z2724 u61 61),Z3829⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z4082,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,(R u12 Z1392 12),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2909⟩,⟨⟨Z792,Z4146,Z792,Z792⟩,Z1541,Z2356,Z3309⟩,⟨Z1013,Z1693,(R Z2487 u108 108),Z3602⟩,⟨(R Z1187 u8 8),(R u6 Z1923 6),Z2768,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4038,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,(R u71 Z1991 71),Z2802⟩,⟨⟨(R u6 Z642 6),Z4102,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1431,(R u44 Z2231 44),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z873,Z4166,Z873,Z873⟩,Z1578,Z2388,Z3375⟩,⟨(R u6 Z1071 6),(R Z1745 u66 66),(R (R Z2591 u113 113) u122 122),Z3725⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4054,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1322,(R Z2033 u8 8),Z2841⟩,⟨⟨(R u7 Z694 7),Z4118,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1494,Z2283,Z3200⟩,⟨(R (R Z924 u3 3) u51 51),Z1615,Z2416,Z3489⟩,⟨(R u7 Z1116 7),Z1841,(R Z2697 u115 115),Z3801⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4070,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1380,(R u57 Z2076 57),Z2889⟩,⟨⟨(R u71 Z730 71),(R (R Z4134 u51 51) u115 115),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1523,Z2332,Z3297⟩,⟨Z979,Z1636,Z2464,Z3564⟩,⟨(R u71 Z1155 71),Z1880,Z2754,Z3837⟩⟩,⟨⟨⟨(R u44 (R u12 Z542 12) 44),Z4086,(R u44 (R u12 Z542 12) 44),(R u44 (R u12 Z542 12) 44)⟩,Z1402,Z2170,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z811 1),Z4150,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1546,Z2360,Z3313⟩,⟨(R Z1027 u5 5),Z1710,(R u57 Z2505 57),Z3615⟩,⟨Z1198,(R u70 Z1944 70),Z2780,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3881,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1212 u72 72),(R u70 Z1951 70),Z2785⟩,⟨⟨Z599,Z4091,Z599,Z599⟩,Z1410,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3096⟩,⟨⟨Z845,(R (R Z4155 u51 51) u115 115),Z845,Z845⟩,Z1553,Z2368,Z3319⟩,⟨Z1041,Z1724,(R (R Z2562 u52 52) u58 58),Z3635⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4043,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1293 u58 58),(R u71 Z2000 71),Z2808⟩,⟨⟨(R u70 Z661 70),(R (R Z4107 u51 51) u115 115),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),(R u44 (R u12 Z2236 12) 44),(R u125 Z3155 125)⟩,⟨Z884,Z1584,Z2398,Z3384⟩,⟨Z1079,Z1783,Z2686,Z3749⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4059,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1354,Z2049,(R Z2857 u115 115)⟩,⟨⟨(R u7 Z703 7),Z4123,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1502,(R Z2299 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R Z947 u67 67) u115 115),Z1620,Z2425,Z3510⟩,⟨(R u7 Z1126 7),(R Z1851 u108 108),Z2704,Z3817⟩⟩,⟨⟨⟨(R u12 Z480 12),Z4075,(R u12 Z480 12),(R u12 Z480 12)⟩,(R u12 Z1385 12),Z2117,Z2901⟩,⟨⟨(R u12 Z751 12),Z4139,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1530,Z2339,Z3302⟩,⟨Z998,(R u1 Z1650 1),Z2475,Z3572⟩,⟨Z1170,(R Z1900 u69 69),Z2759,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3886,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1223 57),(R u7 Z1967 7),Z2792⟩,⟨⟨Z610,Z4095,Z610,Z610⟩,Z1419,(R u44 Z2224 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z854,Z4159,Z854,Z854⟩,Z1563,Z2374,Z3331⟩,⟨(R Z1054 u69 69),Z1731,(R (R Z2567 u52 52) u58 58),Z3670⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4047,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1309,Z2005,Z2815⟩,⟨⟨(R u70 Z670 70),Z4111,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1482,(R u44 Z2240 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z894 u66 66),Z1589,Z2409,Z3390⟩,⟨(R u70 Z1095 70),Z1799,Z2690,Z3763⟩⟩,⟨⟨⟨(R u12 Z433 12),Z4063,(R u12 Z433 12),(R u12 Z433 12)⟩,(R (R Z1372 u89 89) u123 123),(R Z2060 u72 72),Z2875⟩,⟨⟨(R u71 Z717 71),Z4127,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,(R u125 Z2305 125),(R (R Z3237 u59 59) u61 61)⟩,⟨Z951,Z1627,Z2435,Z3521⟩,⟨(R u71 Z1139 71),Z1860,Z2719,Z3826⟩⟩,⟨⟨⟨Z513,Z4079,Z513,Z513⟩,(R u12 Z1389 12),(R Z2142 u58 58),Z2906⟩,⟨⟨Z781,Z4143,Z781,Z781⟩,Z1535,Z2346,Z3306⟩,⟨Z1002,(R u65 Z1673 65),(R Z2484 u108 108),Z3591⟩,⟨Z1181,(R u6 Z1912 6),Z2764,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4035,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1231 57),(R u7 Z1978 7),Z2797⟩,⟨⟨(R Z628 u69 69),Z4099,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1427 u76 76),(R u44 Z2228 44),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z863,Z4163,Z863,Z863⟩,Z1569,Z2382,Z3341⟩,⟨(R u6 Z1060 6),(R Z1742 u66 66),Z2586,Z3690⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4051,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1319 u89 89) u122 122),Z2023,Z2835⟩,⟨⟨(R u70 Z677 70),Z4115,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1488,(R u44 Z2244 44),(R u125 Z3186 125)⟩,⟨Z898,(R Z1612 u64 64),Z2413,Z3443⟩,⟨(R u70 Z1102 70),Z1829,(R Z2694 u115 115),Z3778⟩⟩,⟨⟨⟨Z454,Z4067,Z454,Z454⟩,Z1377,(R u57 Z2070 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4131,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,(R Z2324 u105 105),Z3291⟩,⟨(R Z976 u52 52),Z1633,(R u44 Z2448 44),Z3545⟩,⟨(R u71 Z1148 71),(R Z1874 u5 5),(R Z2725 u61 61),Z3830⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),Z4083,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,Z1393,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2910⟩,⟨⟨(R u1 Z798 1),(R (R Z4147 u51 51) u115 115),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1543,Z2357,Z3310⟩,⟨Z1019,Z1699,(R u57 Z2493 57),Z3610⟩,⟨Z1191,(R u6 Z1925 6),Z2770,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4039,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1274,(R u71 Z1993 71),Z2803⟩,⟨⟨(R u6 Z647 6),Z4103,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),(R u44 (R u12 Z2232 12) 44),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z875,Z4167,Z875,Z875⟩,Z1579,Z2390,Z3376⟩,⟨(R u6 Z1073 6),(R (R Z1769 u3 3) u51 51),(R (R Z2592 u113 113) u122 122),Z3733⟩⟩,⟨⟨⟨Z391,Z4055,Z391,Z391⟩,(R Z1344 u59 59),(R Z2034 u8 8),Z2847⟩,⟨⟨(R u7 Z695 7),Z4119,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1496,Z2287,(R Z3210 u122 122)⟩,⟨Z925,Z1616,Z2418,Z3491⟩,⟨(R u7 Z1118 7),(R Z1846 u108 108),(R Z2698 u115 115),Z3803⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),(R (R Z4071 u51 51) u115 115),(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R u12 Z1381 12),(R u57 Z2078 57),Z2890⟩,⟨⟨(R u71 Z732 71),Z4135,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,Z2334,Z3298⟩,⟨Z981,Z1637,Z2465,Z3566⟩,⟨(R u71 Z1156 71),Z1883,Z2755,Z3839⟩⟩,⟨⟨⟨(R u44 (R u12 Z543 12) 44),Z4087,(R u44 (R u12 Z543 12) 44),(R u44 (R u12 Z543 12) 44)⟩,Z1403,(R u44 Z2171 44),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z821 65),Z4151,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1547,Z2361,Z3314⟩,⟨Z1031,(R Z1715 u2 2),(R u57 Z2506 57),Z3616⟩,⟨Z1200,(R u70 Z1946 70),Z2781,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1213 u72 72),Z1952,Z2786⟩,⟨⟨(R Z601 u5 5),Z4092,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1412,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z847,(R (R Z4156 u51 51) u115 115),Z847,Z847⟩,Z1555,Z2369,Z3320⟩,⟨Z1043,Z1725,(R (R Z2563 u52 52) u58 58),Z3651⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4044,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1294 u58 58),(R u71 Z2002 71),Z2809⟩,⟨⟨(R u70 Z664 70),Z4108,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u125 Z1463 125),(R u44 Z2237 44),Z3158⟩,⟨Z886,Z1585,Z2399,Z3385⟩,⟨(R u70 Z1086 70),(R (R Z1795 u67 67) u115 115),Z2687,Z3756⟩⟩,⟨⟨⟨Z421,Z4060,Z421,Z421⟩,Z1365,Z2051,(R Z2858 u115 115)⟩,⟨⟨(R u7 Z704 7),Z4124,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,(R Z2300 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R (R Z948 u67 67) u115 115),Z1621,Z2427,Z3512⟩,⟨(R u7 Z1127 7),Z1852,Z2707,Z3823⟩⟩,⟨⟨⟨(R u12 Z484 12),Z4076,(R u12 Z484 12),(R u12 Z484 12)⟩,Z1386,Z2124,Z2902⟩,⟨⟨Z755,Z4140,Z755,Z755⟩,Z1531,Z2341,Z3303⟩,⟨Z999,(R u1 Z1653 1),Z2476,Z3574⟩,⟨Z1174,(R Z1901 u69 69),Z2760,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z4032,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u57 Z1225 57),(R u7 Z1968 7),Z2793⟩,⟨⟨Z613,(R (R Z4096 u51 51) u115 115),Z613,Z613⟩,(R Z1422 u76 76),(R u44 Z2225 44),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z856,Z4160,Z856,Z856⟩,Z1565,Z2379,Z3333⟩,⟨(R Z1055 u69 69),Z1733,Z2579,Z3675⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4048,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1312,Z2011,Z2820⟩,⟨⟨(R u70 Z673 70),Z4112,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1485,(R u44 (R u12 Z2241 12) 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z895 u66 66),Z1601,Z2410,Z3403⟩,⟨(R u70 Z1097 70),(R u44 Z1810 44),Z2691,Z3767⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4064,(R u12 Z437 12),(R u12 Z437 12)⟩,(R (R Z1374 u89 89) u123 123),(R Z2061 u72 72),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4128,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,(R u125 Z2310 125),(R u125 Z3240 125)⟩,⟨Z952,Z1629,(R u44 Z2436 44),Z3522⟩,⟨(R u71 Z1142 71),Z1863,(R Z2721 u61 61),Z3827⟩⟩,⟨⟨⟨Z516,Z4080,Z516,Z516⟩,Z1390,Z2161,Z2907⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4144,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1538,Z2348,Z3307⟩,⟨Z1003,(R u65 Z1679 65),Z2485,Z3593⟩,⟨(R Z1184 u8 8),(R u6 Z1914 6),Z2765,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4036,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1232 57),Z1979,Z2800⟩,⟨⟨Z633,Z4100,Z633,Z633⟩,Z1428,(R u44 Z2229 44),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R Z868 u2 2),Z4164,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1570,Z2383,Z3372⟩,⟨(R u6 Z1063 6),(R Z1743 u66 66),(R (R Z2588 u113 113) u122 122),Z3710⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4052,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1320 u89 89) u122 122),Z2025,Z2836⟩,⟨⟨(R u70 Z679 70),Z4116,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1490,Z2276,(R u125 Z3187 125)⟩,⟨Z900,(R Z1613 u64 64),Z2414,Z3446⟩,⟨(R u70 Z1103 70),Z1831,(R Z2695 u115 115),Z3780⟩⟩,⟨⟨⟨Z457,Z4068,Z457,Z457⟩,(R u12 Z1378 12),(R u57 Z2072 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4132,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1520,Z2329,Z3295⟩,⟨(R Z977 u52 52),Z1634,(R Z2459 u64 64),Z3550⟩,⟨(R u71 Z1150 71),(R Z1875 u5 5),(R Z2749 u113 113),Z3833⟩⟩,⟨⟨⟨(R u12 Z528 12),(R (R Z4084 u51 51) u115 115),(R u12 Z528 12),(R u12 Z528 12)⟩,(R u12 Z1394 12),(R (R Z2168 u105 105) u122 122),Z2911⟩,⟨⟨(R u1 Z802 1),Z4148,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1544,Z2358,Z3311⟩,⟨Z1022,Z1701,(R u57 Z2496 57),Z3613⟩,⟨Z1194,Z1926,Z2771,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4040,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1280,(R u71 Z1994 71),Z2804⟩,⟨⟨(R u6 Z648 6),Z4104,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u61 61),(R u44 (R u12 Z2233 12) 44),(R u125 (R u121 Z3148 121) 125)⟩,⟨Z876,Z1581,Z2392,Z3378⟩,⟨(R u6 Z1074 6),Z1773,(R Z2593 u122 122),Z3735⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4056,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1345 u59 59),Z2042,(R Z2853 u115 115)⟩,⟨⟨(R u7 Z697 7),Z4120,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1497,Z2289,Z3211⟩,⟨Z926,Z1617,Z2419,Z3495⟩,⟨(R u7 Z1120 7),(R Z1847 u108 108),Z2699,Z3805⟩⟩,⟨⟨⟨Z474,Z4072,Z474,Z474⟩,Z1382,(R u57 Z2080 57),Z2891⟩,⟨⟨Z739,Z4136,Z739,Z739⟩,Z1526,Z2335,Z3299⟩,⟨Z986,Z1638,Z2469,Z3568⟩,⟨Z1158,Z1884,Z2756,Z3841⟩⟩,⟨⟨⟨Z580,Z4088,Z580,Z580⟩,Z1405,Z2183,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z824 65),Z4152,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,Z2362,Z3315⟩,⟨Z1032,Z1720,(R Z2511 u51 51),Z3617⟩,⟨Z1204,(R u70 Z1947 70),Z2782,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438259 ok2438259)
