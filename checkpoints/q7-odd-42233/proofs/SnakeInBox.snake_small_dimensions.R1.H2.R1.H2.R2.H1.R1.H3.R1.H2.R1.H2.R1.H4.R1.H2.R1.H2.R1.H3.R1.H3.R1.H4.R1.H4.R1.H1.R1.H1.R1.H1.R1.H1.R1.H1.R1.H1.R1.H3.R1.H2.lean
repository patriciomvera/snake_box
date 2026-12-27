import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1825355 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 7315529805) (lf 59930565173291)) (node (node (lf 10256777031044749778962) (lf 123157785346106) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1080969475564863656) (lf 1761367) (lf 132507192090799)) (node (lf 4228128799) (lf 35738222026805) (lf 68725987057693) (lf 3416479)) (node (lf 125905424130211) (lf 1597507) (lf 8302034753247350751392) (lf 3350935))) (node (node (node (lf 13691617436) (lf 3441023) (lf 13691617436) (lf 13691617436)) (lf 12684992683) (lf 7449747535) (lf 68727060930667)) (node (node (lf 119307817394325) (lf 1736788) (lf 119307817394325) (lf 119307817394325)) (lf 12148056213) (lf 1777753) (lf 16175194349)) (node (lf 14966579351) (lf 95507501207548606221221916) (lf 123709890928797) (lf 3260687)) (node (lf 6912532515) (lf 1459221259950268482) (lf 13134550210374361710628) (lf 3375445))) (node (node (node (lf 1220755) (lf 131951596797976) (lf 1220755) (lf 1220755)) (lf 4228243495) (lf 1712209) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 138552693194836) (lf 120407060603027) (lf 120407060603027)) (lf 4362543129) (lf 1008925627905638552) (lf 68726792364093)) (node (lf 123705863938201) (lf 9298023808193998979228) (lf 6510338079) (lf 3522851)) (node (lf 89464347826474012186542088) (lf 118211393151171) (lf 61029808365639) (lf 3318163))) (node (node (node (lf 117108525670547) (lf 105565196386356) (lf 117108525670547) (lf 117108525670547)) (lf 62125695688745) (lf 6107586579) (lf 9298240007367613317292)) (node (node (lf 4093878293) (lf 128657893703776) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 999920078253801626) (lf 2072817)) (node (lf 11476967587) (lf 105565935583406) (lf 1008928926440472734) (lf 3424565)) (node (lf 8560118009301034123400) (lf 129206375243971) (lf 1908841) (lf 3457383)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 14832738507) (lf 13355938164705535475754)) (node (node (lf 86871620378770) (lf 131953878499386) (lf 86871620378770) (lf 86871620378770)) (lf 1532067) (lf 12617996333166656897094) (lf 131407411994799)) (node (lf 6375596059) (lf 33539064504365) (lf 105181121531399715726917660) (lf 3547567)) (node (lf 125905692598437) (lf 5033746499) (lf 6778806307) (lf 3522881))) (node (node (node (lf 148439304618014) (lf 92369177608216) (lf 148439304618014) (lf 148439304618014)) (lf 12684992677) (lf 7449731143) (lf 68726792478765)) (node (node (lf 7969714099905612644488) (lf 1867876) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846777897163456660) (lf 53332287332377) (lf 16175177961)) (node (lf 53330676293663) (lf 106115557187741) (lf 9298167940976811344028) (lf 3227925)) (node (lf 127004935774371) (lf 125908377247941) (lf 130307766132901) (lf 3359063))) (node (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 1513271052884099148) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 126458199326806) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 51133398278171) (lf 1711436585126035516)) (node (lf 1008911880453079196) (lf 4362592303) (lf 6376054863) (lf 3162407)) (node (lf 128104447402149) (lf 117661570228418) (lf 13208364209916567371814) (lf 3490145))) (node (node (node (lf 117110136316053) (lf 119858847760436) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 12544200349672429731908) (lf 7584211047)) (node (node (lf 10537361557) (lf 128658162139236) (lf 10537361557) (lf 10537361557)) (lf 1414163272302936090) (lf 53332555817045) (lf 1974465)) (node (lf 1400995) (lf 1581121) (lf 12986944728738600517712) (lf 3408183)) (node (lf 58827831877675) (lf 129207314800843) (lf 62129454227497) (lf 3457387)))) (node (node (node (node (lf 1245321) (lf 3416479) (lf 1245321) (lf 1245321)) (lf 7315234859) (lf 15906513101) (lf 131407411765419)) (node (node (lf 18143619768341) (lf 117660629778496) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674337476644) (lf 12617996332616565440534) (lf 1080995317645164718)) (node (lf 10805829787) (lf 68723570860061) (lf 123709890977949) (lf 3195149)) (node (lf 1026915284316102818) (lf 13356277955) (lf 7181459523) (lf 3162439))) (node (node (node (lf 13825851550) (lf 1245208) (lf 13825851550) (lf 13825851550)) (lf 1433647) (lf 16040730831) (lf 68727060930637)) (node (node (lf 7969822190145161560200) (lf 2064508) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 170428060712982) (lf 119311441764505) (lf 811091)) (node (lf 10625612834976808796184) (lf 106115557138589) (lf 53332690034775) (lf 3227927)) (node (lf 126455112851618) (lf 1026937276964839618) (lf 129757943210148) (lf 3490135))) (node (node (node (lf 29139004497941) (lf 119858042454056) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 5839167571) (lf 139104396091565)) (node (node (lf 1286173) (lf 123159932829786) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 12765570287955624935450) (lf 16980353213)) (node (lf 2617548835) (lf 4362592287) (lf 123710025195679) (lf 3522857)) (node (lf 97318121808009) (lf 58829040083011) (lf 131407277777095) (lf 3375461))) (node (node (node (lf 954862087250813074) (lf 128654940913716) (lf 954862087250813074) (lf 954862087250813074)) (lf 106114751783081) (lf 12544200349672429617172) (lf 7584210991)) (node (node (lf 14832378013) (lf 131956831289446) (lf 14832378013) (lf 14832378013)) (lf 12685107371) (lf 68725718605909) (lf 3187075)) (node (lf 55528894275619) (lf 11806208975238779568160) (lf 15101321437) (lf 3522871)) (node (lf 10994736874783114616866) (lf 1053962173398221003) (lf 16175145191) (lf 3408241)))) (node (node (node (node (lf 147339658756124) (lf 3539325) (lf 147339658756124) (lf 147339658756124)) (lf 4094009381) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 84628054252200188107194376) (lf 126456722931776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 11363464596172608667668) (lf 122060287959238) (lf 13577312605488510992432)) (node (lf 10671579287) (lf 68723839311917) (lf 139103053766861) (lf 3326221)) (node (lf 2751782947) (lf 1613893) (lf 59930162520133) (lf 3195211))) (node (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 14966972615) (lf 110016382146554406048989228)) (node (node (lf 10404224882845128286226) (lf 125358553464916) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543157) (lf 15101272277) (lf 1777849)) (node (lf 123705863954589) (lf 139100905971869) (lf 53332690001999) (lf 3244315)) (node (lf 31338833174565) (lf 56630687883331) (lf 1892455) (lf 3440987))) (node (node (node (lf 10182981046451145187346) (lf 128654135607336) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040583343) (lf 6107619411) (lf 9298240007368016167084)) (node (node (lf 6241361947) (lf 131956025983066) (lf 6241361947) (lf 6241361947)) (lf 12953526425) (lf 121510733373595) (lf 25636487230)) (node (lf 6644097059) (lf 516143) (lf 122610245099679) (lf 3309867)) (node (lf 6789194545579406164104) (lf 12175256455500821782594) (lf 130857454854310) (lf 3539301))) (node (node (node (lf 2080579607) (lf 1523770) (lf 2080579607) (lf 2080579607)) (lf 132504104607917) (lf 120960776315076) (lf 7449927759)) (node (node (lf 8117414157133615939732) (lf 138554572243056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 53332555767885) (lf 3260675)) (node (lf 55528894341157) (lf 12953575613) (lf 15101305049) (lf 3506491)) (node (lf 129204227498147) (lf 6241755211) (lf 15638241449) (lf 3359091))))) (node (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (lf 837765199746654370) (lf 6241755205) (lf 61030076801099)) (node (node (lf 118207768879251) (lf 125356808634426) (lf 118207768879251) (lf 118207768879251)) (lf 1532085) (lf 48934106488855) (lf 132507192058063)) (node (lf 6375612447) (lf 35738222026797) (lf 68725718556749) (lf 3449251)) (node (lf 125905692565667) (lf 4765294659) (lf 6913040483) (lf 3375425))) (node (node (node (lf 385055) (lf 3473791) (lf 385055) (lf 385055)) (lf 15906218155) (lf 5302214727) (lf 62129722712109)) (node (node (lf 119307280490633) (lf 1753174) (lf 119307280490633) (lf 119307280490633)) (lf 103916265447589) (lf 53332287348821) (lf 16175194345)) (node (lf 14966841503) (lf 95509714830349899919622172) (lf 139103053717709) (lf 3293455)) (node (lf 6912598055) (lf 117111747289283) (lf 13134568224772871192612) (lf 3391829))) (node (node (node (lf 10403111059) (lf 138548666662936) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 62128917192783) (lf 130307900350669)) (node (node (lf 120409073885339) (lf 119861129461846) (lf 120409073885339) (lf 120409073885339)) (lf 3825541145) (lf 1794139) (lf 208915598770268)) (node (lf 123708011454617) (lf 1564735) (lf 6376087639) (lf 3178789)) (node (lf 97318121824421) (lf 127007486173379) (lf 61029808365607) (lf 3375457))) (node (node (node (lf 117110136283283) (lf 1474612) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446959) (lf 1744981) (lf 1957999)) (node (node (lf 6241361941) (lf 131956428636256) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 120960977551514) (lf 2072801)) (node (lf 1351843) (lf 105565935583390) (lf 1843297) (lf 3473717)) (node (lf 8560118009301034107016) (lf 129207314784459) (lf 62129454243941) (lf 3359083)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 15906480331) (lf 131407546245323)) (node (node (lf 117657945956498) (lf 138550948364346) (lf 117657945956498) (lf 117657945956498)) (lf 1532051) (lf 12617996333166656897046) (lf 1080995317913796814)) (node (lf 4228112407) (lf 33539064504349) (lf 123709890978005) (lf 3383707)) (node (lf 125906229469349) (lf 5570617411) (lf 7181492323) (lf 3547567))) (node (node (node (lf 1433759) (lf 98966247473176) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 7449862223) (lf 68727060930661)) (node (node (lf 7969822190145161576596) (lf 1884262) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396149973103722518) (lf 1549287205854937112) (lf 16175177937)) (node (lf 35736342732825) (lf 139100906021037) (lf 9298167940976811278492) (lf 3277077)) (node (lf 127005338443943) (lf 116561924366530) (lf 128108474179749) (lf 3408215))) (node (node (node (lf 29138736029715) (lf 1376296) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 131955422773452) (lf 132507057823949)) (node (node (lf 837756402579759250) (lf 128657222615126) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953443865) (lf 52232909905995) (lf 1711436585126035516)) (node (lf 1008911880453079192) (lf 4362592287) (lf 6376054815) (lf 3211559)) (node (lf 101716705222823) (lf 126457663250626) (lf 13208337187768711561254) (lf 3514795))) (node (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681343016) (lf 12544200349672429731860) (lf 62129856897103)) (node (node (lf 12684861595) (lf 131956697071716) (lf 12684861595) (lf 12684861595)) (lf 1414164371814563866) (lf 53332555817037) (lf 1843393)) (node (lf 1351717) (lf 35738356260913) (lf 12986944728738600517664) (lf 3424567)) (node (lf 58827831894059) (lf 129207314768067) (lf 132506789404901) (lf 3309933)))) (node (node (node (node (lf 1376393) (lf 3441021) (lf 1376393) (lf 1376393)) (lf 3288703013) (lf 14832738501) (lf 130857723322570)) (node (node (lf 13745439023113) (lf 119859653066816) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674337476628) (lf 122610110881991) (lf 1974385)) (node (lf 10805829783) (lf 35738221977645) (lf 121510733455565) (lf 3244301)) (node (lf 1026919682362613922) (lf 13624713411) (lf 7181459491) (lf 3227975))) (node (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 13893198023) (lf 68727060930605)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 1396149973103722518) (lf 15101272279) (lf 24831082578)) (node (lf 10625756950164884652056) (lf 139101174472877) (lf 53332690034767) (lf 3424537)) (node (lf 126455515504802) (lf 125358554316997) (lf 127558718357668) (lf 3277145))) (node (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 6107603027) (lf 139104127590605)) (node (node (lf 2214830107) (lf 125358956118106) (lf 2214830107) (lf 2214830107)) (lf 12416622761) (lf 12765570287405265141786) (lf 139104060407996)) (node (lf 2885984291) (lf 516155) (lf 123710025162959) (lf 3162411)) (node (lf 128104984289445) (lf 58829979623499) (lf 128108608413863) (lf 3391845))) (node (node (node (lf 954862087519248530) (lf 131953475846196) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849705) (lf 121510599237829) (lf 7449960551)) (node (node (lf 12684861589) (lf 138553901154406) (lf 12684861589) (lf 12684861589)) (lf 12685107355) (lf 51133398294557) (lf 3195139)) (node (lf 29140078370853) (lf 11806208975238779502624) (lf 15101321433) (lf 3359035)) (node (lf 10994736881380318609451) (lf 1679437) (lf 132506789404841) (lf 3441009)))) (node (node (node (node (lf 1417373) (lf 3359103) (lf 1417373) (lf 1417373)) (lf 7315365933) (lf 1695823) (lf 130857655943338)) (node (node (lf 88520954929301) (lf 128655746220096) (lf 88520954929301) (lf 88520954929301)) (lf 12416622757) (lf 122060287959190) (lf 13577312605488510795824)) (node (lf 12819095707) (lf 68723839311901) (lf 139103053766813) (lf 3162383)) (node (lf 56627600613411) (lf 55531042021443) (lf 59930162520101) (lf 3178833))) (node (node (node (lf 5570224147) (lf 125354526933016) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 16040714439) (lf 132507057873125)) (node (node (lf 10404368998033204142098) (lf 126458065109076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639465) (lf 123709622493337) (lf 15638143161)) (node (lf 106113677910169) (lf 7084401006900703232156) (lf 6510338135) (lf 3277083)) (node (lf 31339370061861) (lf 56630687948871) (lf 57731273482279) (lf 3490139))) (node (node (node (lf 86321931657363) (lf 131952670539816) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 5839151171) (lf 8855504637150434525356)) (node (node (lf 2214830101) (lf 138553095848026) (lf 2214830101) (lf 2214830101)) (lf 12416524441) (lf 122610245001371) (lf 25636356158)) (node (lf 6644129827) (lf 516127) (lf 1008928926708973774) (lf 3211569)) (node (lf 8560118009301034123428) (lf 12175328513094859710530) (lf 127558852591782) (lf 3359079))) (node (node (node (lf 5838675991) (lf 116560715481146) (lf 5838675991) (lf 5838675991)) (lf 132504104607913) (lf 120960776315028) (lf 7449927727)) (node (lf 1302559) (lf 12550758555) (lf 68725987057749) (lf 3293443)) (node (lf 10773132750418941878306) (lf 12953575601) (lf 123709890961569) (lf 3522875)) (node (lf 129205167038635) (lf 7315497035) (lf 16175145129) (lf 3391859))))) (node (node (node (node (node (lf 141841429446674) (lf 3252619) (lf 141841429446674) (lf 141841429446674)) (lf 1053937981860438178) (lf 7315628109) (lf 61030076801067)) (node (node (lf 118208171548823) (lf 126456320278586) (lf 118208171548823) (lf 118208171548823)) (lf 1482915) (lf 52232641470487) (lf 132507192058031)) (node (lf 2080595991) (lf 35738222026781) (lf 68725718556701) (lf 3482023)) (node (lf 125906229436579) (lf 5033730115) (lf 7181475939) (lf 3408193))) (node (node (node (lf 647199) (lf 3506559) (lf 647199) (lf 647199)) (lf 11879686309) (lf 7449731147) (lf 68726792478821)) (node (node (lf 119309428007061) (lf 1785946) (lf 119309428007061) (lf 119309428007061)) (lf 101716973625493) (lf 48934106603545) (lf 132507192074417)) (node (lf 8191210140627843104918) (lf 106115557187765) (lf 139103053717661) (lf 3326223)) (node (lf 10847144907794660253730) (lf 125907840311491) (lf 13134568226422339960868) (lf 3424597))) (node (node (node (lf 1237139) (lf 98967321215016) (lf 1237139) (lf 1237139)) (lf 7449600047) (lf 62128917192781) (lf 130307900350637)) (node (node (lf 120407194820755) (lf 123159664394326) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542185) (lf 52233044189259) (lf 208915598770236)) (node (lf 864779649745649816) (lf 4362592315) (lf 6376087631) (lf 3227941)) (node (lf 101716168335525) (lf 127008023044291) (lf 56631493189671) (lf 3408225))) (node (node (node (lf 99516339658901) (lf 116560312827956) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 51132995624981) (lf 62129856929895)) (node (node (lf 6241624093) (lf 138553498501216) (lf 6241624093) (lf 6241624093)) (lf 1414164371881812010) (lf 122060489179290) (lf 2072769)) (node (lf 11476983971) (lf 105565935485086) (lf 53332690051153) (lf 3522869)) (node (lf 1400875) (lf 120410416439491) (lf 57731273498665) (lf 3391851)))) (node (node (node (node (lf 13020446866) (lf 3375485) (lf 13020446866) (lf 13020446866)) (lf 3288703019) (lf 14027432133) (lf 131407546245291)) (node (node (lf 117658348609682) (lf 1572928) (lf 117658348609682) (lf 117658348609682)) (lf 102266662305938) (lf 12617969311018801217558) (lf 1080995317913796782)) (node (lf 6375596055) (lf 68723570860085) (lf 123709890977997) (lf 3211529)) (node (lf 125906229502117) (lf 6644359235) (lf 6913024067) (lf 3178821))) (node (node (node (lf 1695903) (lf 102264782405656) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 14027448519) (lf 62129722662989)) (node (node (lf 7969822186296669536392) (lf 1917034) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 170428463513638) (lf 123709622509781) (lf 16175145169)) (node (lf 53330676293661) (lf 139100906021021) (lf 9298167940976408625308) (lf 3162391)) (node (lf 127005338427555) (lf 125358017388738) (lf 130307497435301) (lf 3424599))) (node (node (node (lf 46730922074131) (lf 116559507521576) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 131956429430990) (lf 132507057823917)) (node (node (lf 981871590655615122) (lf 131955757547606) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 12765570287955625001034) (lf 16980484317)) (node (lf 1008911880453062808) (lf 532543) (lf 123710025195735) (lf 3309863)) (node (lf 97318121824393) (lf 126458200178887) (lf 13208364209916567142438) (lf 3539297))) (node (node (node (lf 810733705035423890) (lf 125356405981236) (lf 810733705035423890) (lf 810733705035423890)) (lf 97318524526761) (lf 12544182333624451366932) (lf 62129856897071)) (node (node (lf 14832345243) (lf 138553766936676) (lf 14832345243) (lf 14832345243)) (lf 12819341499) (lf 68725987057755) (lf 138554573062336)) (node (lf 29139809902627) (lf 35738222010401) (lf 12986944728738600452128) (lf 3473719)) (node (lf 58827831861283) (lf 981897982156300482) (lf 15638257893) (lf 3285391)))) (node (node (node (node (lf 368669) (lf 3473789) (lf 368669) (lf 368669)) (lf 4094042157) (lf 15906480325) (lf 130857723322538)) (node (node (lf 48930482233365) (lf 123158187999296) (lf 48930482233365) (lf 48930482233365)) (lf 1387139475112755220) (lf 119311441649815) (lf 62129454063665)) (node (lf 12819112095) (lf 35738221977629) (lf 139103053766869) (lf 3260685)) (node (lf 1026919682631049378) (lf 13624729795) (lf 106993846205060452603936802) (lf 3342663))) (node (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 14966972619) (lf 68726792429645)) (node (node (lf 50031738724379) (lf 119860995244116) (lf 50031738724379) (lf 50031738724379)) (lf 170428463366166) (lf 123709622509721) (lf 1908953)) (node (lf 88521357631641) (lf 139101174472861) (lf 6510338139) (lf 3162395)) (node (lf 1384489) (lf 1630279) (lf 129757741613220) (lf 3359067))) (node (node (node (lf 46732801187861) (lf 125355600674856) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 5704933443) (lf 139104127590573)) (node (node (lf 1946378261) (lf 126458467762266) (lf 1946378261) (lf 1946378261)) (lf 12416622745) (lf 122610379350219) (lf 7449862207)) (node (lf 6644080675) (lf 4228341807) (lf 123710025162911) (lf 3195179)) (node (lf 128104447385737) (lf 58829979639883) (lf 131407143297191) (lf 3424613))) (node (node (node (lf 1237015) (lf 138550545711156) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 119311307415701) (lf 7449960527)) (node (node (lf 14832345237) (lf 131957099724906) (lf 14832345237) (lf 14832345237)) (lf 12819325099) (lf 68725718605901) (lf 3219847)) (node (lf 55528357437477) (lf 11806208975238511067168) (lf 15101321425) (lf 3391803)) (node (lf 102816082665643) (lf 5436448843) (lf 15638257833) (lf 3457393)))) (node (node (node (node (lf 1679517) (lf 3383707) (lf 1679517) (lf 1679517)) (lf 11879686315) (lf 5436465223) (lf 1941613)) (node (node (lf 101715094462613) (lf 131954281152576) (lf 101715094462613) (lf 101715094462613)) (lf 12416622741) (lf 118761685827734) (lf 13577312605488242360368)) (node (lf 14966579355) (lf 68723570810925) (lf 123709890928845) (lf 3211535)) (node (lf 56628003282983) (lf 55531042086981) (lf 13134568226422340206660) (lf 3211601))) (node (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 16040845519) (lf 132507057873101)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (lf 3825639449) (lf 14564368537) (lf 15571026104)) (node (lf 123705863954585) (lf 9298023808194401697964) (lf 53332690001951) (lf 3178785)) (node (lf 57728185999397) (lf 1468220762757849154) (lf 61029942616135) (lf 3277149))) (node (node (node (lf 99516071190675) (lf 138549740404776) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 5839151123) (lf 9298240007368015970476)) (node (node (lf 4093911069) (lf 125359358771296) (lf 4093911069) (lf 4093911069)) (lf 864792845361676440) (lf 122060556427466) (lf 210014103650366)) (node (lf 10699552938607316860963) (lf 106115691405487) (lf 1008928926708973726) (lf 3375413)) (node (lf 8560081976655523119240) (lf 113813212455107) (lf 1071984270166769830) (lf 3408231))) (node (node (node (lf 5838659603) (lf 117660227125306) (lf 5838659603) (lf 5838659603)) (lf 1080969475564880044) (lf 118761551593620) (lf 132507192090855)) (node (lf 2214846491) (lf 855787295844155546) (lf 53332555767837) (lf 3326211)) (node (lf 10773348923201055662114) (lf 12953559217) (lf 123709890896033) (lf 3178813)) (node (lf 129204361715875) (lf 5436448837) (lf 1080992019110461608) (lf 3424627))))) (node (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 1053944578930204834) (lf 13758980293) (lf 13355938164705535475786)) (node (node (lf 118208171532435) (lf 128655343566906) (lf 118208171532435) (lf 118208171532435)) (lf 1482899) (lf 47834326425623) (lf 131407411994831)) (node (lf 4228112411) (lf 68723839311931) (lf 105180088500219139439820828) (lf 3514795)) (node (lf 99517413531813) (lf 6644342851) (lf 6778806339) (lf 3440961))) (node (node (node (lf 647215) (lf 3539327) (lf 647215) (lf 647215)) (lf 15906250925) (lf 6375989319) (lf 68726792478797)) (node (node (lf 6789122479188201341064) (lf 1835104) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996881045) (lf 53332287348761) (lf 16175194289)) (node (lf 1318945) (lf 106115557187757) (lf 9298167940976811344076) (lf 3178773)) (node (lf 96218610196643) (lf 125908377182403) (lf 130307766132933) (lf 3490133))) (node (node (node (lf 1269907) (lf 102265856147496) (lf 1269907) (lf 1269907)) (lf 11879702699) (lf 1513262256791076940) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542169) (lf 52233044189211) (lf 208915598639164)) (node (lf 1008894837821505688) (lf 4362592315) (lf 6376087583) (lf 3309861)) (node (lf 92919941079177) (lf 127008023109831) (lf 13208364209916567371846) (lf 3440993))) (node (node (node (lf 117108525703317) (lf 117659824472116) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 46734814781461) (lf 7584211051)) (node (node (lf 10805813403) (lf 126459138850916) (lf 10805813403) (lf 10805813403)) (lf 1414164371881811994) (lf 1810525) (lf 1974497)) (node (lf 1368227) (lf 105015844126878) (lf 53332555800657) (lf 3359031)) (node (lf 32438747504683) (lf 129206509461699) (lf 62129454243881) (lf 3441003)))) (node (node (node (node (lf 17717067785) (lf 3391869) (lf 17717067785) (lf 17717067785)) (lf 3020251173) (lf 14832771277) (lf 130307900137643)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 12617996333166656798742) (lf 1080995317913600174)) (node (lf 6375858207) (lf 68723570860077) (lf 139103322218715) (lf 3178765)) (node (lf 810742502202319010) (lf 6644392003) (lf 6913024035) (lf 3342661))) (node (node (node (lf 1695919) (lf 105563317338136) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 14966989007) (lf 62129722662957)) (node (node (lf 7969822190145161576584) (lf 1966192) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 170428463513622) (lf 14564384981) (lf 8892402629997261095088)) (node (lf 53330676293657) (lf 106115557138605) (lf 1826911) (lf 3211543)) (node (lf 95668787273890) (lf 125358554259650) (lf 129757943210180) (lf 3473751))) (node (node (node (lf 46732801122323) (lf 117659019165736) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 131956429430988) (lf 139104396091597)) (node (node (lf 981886983818403986) (lf 138552827412566) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953526453) (lf 12765570287955625000986) (lf 16980484285)) (node (lf 1335331) (lf 4362592303) (lf 123710025195727) (lf 3424553)) (node (lf 128104447402121) (lf 1663051) (lf 13208364209366475784230) (lf 3162467))) (node (node (node (lf 954848893111279762) (lf 126455917625396) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751783085) (lf 12544200348022960848916) (lf 7584211023)) (node (node (lf 10805813397) (lf 128658296356966) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 53332555816989) (lf 3162371)) (node (lf 55528088969251) (lf 11806208975238779568176) (lf 12986944728738332016672) (lf 3506487)) (node (lf 10994520702001000833058) (lf 1053955576194228418) (lf 128108608659625) (lf 3375473)))) (node (node (node (node (lf 630829) (lf 3506557) (lf 630829) (lf 630829)) (lf 7315267629) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 84628054252200188107210772) (lf 125357211287616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1387141674136010772) (lf 122609976533143) (lf 13577312605488510992464)) (node (lf 14966595743) (lf 68723839311925) (lf 121510733455517) (lf 3293453)) (node (lf 1368103) (lf 111063963566275) (lf 1876069) (lf 3162443))) (node (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 16040714443) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 123159530176596) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 14564384921) (lf 1908921)) (node (lf 106113677910173) (lf 139100905971885) (lf 53332690034719) (lf 3195163)) (node (lf 26940786663461) (lf 47834057990211) (lf 1062977070777794724) (lf 3391835))) (node (node (node (lf 10182836931263069331474) (lf 126455112319016) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040452263) (lf 5704933395) (lf 9298240007368016167116)) (node (node (lf 4093878299) (lf 128657491050586) (lf 4093878299) (lf 4093878299)) (lf 12953526441) (lf 122610379350171) (lf 25636487262)) (node (lf 2886000675) (lf 4228341791) (lf 122610245099727) (lf 3260715)) (node (lf 128104984289417) (lf 58829979607107) (lf 130857454854342) (lf 3457381))) (node (node (node (lf 1677910035) (lf 105565599039546) (lf 1677910035) (lf 1677910035)) (lf 132503030833321) (lf 121510330671253) (lf 7449960495)) (node (node (lf 14832607389) (lf 138554169589866) (lf 14832607389) (lf 14832607389)) (lf 12819325083) (lf 68725718605853) (lf 3227907)) (node (lf 55528894308389) (lf 11806208974138999439392) (lf 15101321377) (lf 3440955)) (node (lf 102815948431523) (lf 5167996997) (lf 16175145189) (lf 3482023)))) (node (node (node (node (lf 1679533) (lf 3408255) (lf 1679533) (lf 1679533)) (lf 11611234469) (lf 6376005711) (lf 62129722712165)) (node (node (lf 119309428007063) (lf 138551351017536) (lf 119309428007063) (lf 119309428007063)) (lf 12685058197) (lf 122060220711062) (lf 13577312604388730732592)) (node (lf 12819095703) (lf 68723570810909) (lf 139103322218709) (lf 3244303)) (node (lf 6912548903) (lf 1459212463857246274) (lf 13134568226422340206628) (lf 3342673))) (node (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 8781650092566125297862) (lf 132507057873069)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (lf 4362543145) (lf 15101272217) (lf 2072701)) (node (lf 106113677893785) (lf 9298023808194401697948) (lf 6510338127) (lf 3277089)) (node (lf 89464347826477860678582308) (lf 1468229558850871362) (lf 57731273252903) (lf 3342685))) (node (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 6107586627) (lf 9298226494919463764140)) (node (node (lf 6241394717) (lf 126458870415456) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 122060556427418) (lf 210014103650366)) (node (lf 11208532131) (lf 106115691405471) (lf 1008928926708908190) (lf 3391797)) (node (lf 8560118005452542083208) (lf 120410282221763) (lf 130857387475110) (lf 3424615))) (node (node (node (lf 5838725143) (lf 119859250413626) (lf 5838725143) (lf 5838725143)) (lf 1080969475564880040) (lf 120960574849172) (lf 132507192090831)) (node (lf 2214846487) (lf 1548349) (lf 68725987057741) (lf 3350935)) (node (lf 99517145063587) (lf 7121298999747529801888) (lf 15101304993) (lf 3277117)) (node (lf 129205167055019) (lf 6241787981) (lf 1925227) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p1825355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a861f38396936f116445a46598d321b1440787f08c9b19344db46578cae007c32c479190121e4254fc5830cd2172254ec5e9141d2a6e1a982e69533007400d865a86c7047c091896286c30d8c0158360952f204c3e385010d8e03742b54a9586b6152c36d4a93879210b421d86ae952314942918020951f007400f833a951b128c5064a8b910e0c1c44d4a89857e2a1e1a282ac8ff71fec3594a8585a6218a541c11f093d2a06004800b051929fe2c1858511dd284e3598a130f511c6e404871a94fb0e4c1f747258b8e1c942ce4a7b8d66284c2444a79895e11ea53bc0af016200f40464a758c4a1b0a34fc2690d3d29ce2f1859c8f4b201c3d247d5900e1f52399c8070e6529c61a68a6f94b20ae45354a6d8c5626c451d86c294d7204c534c76b055d1dc63c5877094cf011c0654a6580120f14044849e94c705dc14a47af8912171c3f087ae94c3178c4d88a150db5297e50a86d694bb198c36c4a5b8bda176252cc3170d8d295e411869d0feb1fdc3fa4a55831617bc2d94a53868e1b62528c61f14a11dbe03d82c10f520d343b782ae94a316142cf4a4f855e250c156471f8e3e00a2526c5eb0b5d26a64d4856a9497285c15747c98f961f22524c6210d85291e3c28370940b00240648a04948b0fac48d82fb09c9290e30e85b094830bc430c4a3f861a1b1a51ec6690dad28ee4b4880c947320643b282909037206c51bc81d0fdd28d63488612946701a40584a31938e1b1a517c9c70dad28b640787c4945719942c585c692fb01d44be4a2980920e6423e4a27836e1a62512c61d0b39288e2548a21825e15aa50fc053052928760cf85c88e03067c35985c90e021fea50dc34d138228661568a1790421dae403876a942b20843efc8070fbd1ec6412870708d11dbe3d887cb0edd284e3d588110ff524e649c8a0694230b5405847a980f6122a385c7a100f61c2c3d4848a9417282c1494a0f84d21a62506c45108d1282e4de875c9413199c36b4a0788a211aa502c3ef09c926161a389848f13209c1b887098e121e22501c6730b8d280629d86d6920b24143ea49ff8ce617224fec45b0ddd27ee1a282ae926f189436246f390161bca37ac6f5073624da490c921005127e603d82b093ef0144149446d80a611b24fac30106e11c3e387801893e71144378c05308d51bbe37886ee93e3014c149479783d207b426784cd016a02dc1ebc3d707a6246236ec3470db90ec64048796867f0e4c20383b0867b0cfc00d833c93df1b1c4f6c80d13d71c2c40d8910882301140444333866a0cca206c411081a16ba4e9c3c713a527a620983aa93cf002c1e289e58bae278e2ed8685035d278645384b31145277e457884b0bd222a24eec8c70bc623224edc8ab0bca212a498c51b126127660a180ae93af12c424e49518d0a25424eac27503c5274e34185d693a318742d749cf8aee02ba4e6c3531359272e1a686d893931b0c4e3c977101927162d786cd08f1270e29d89c1869a1b6a4dfc97109111eb640387ac927324e424449bd903a1ea2392c9690fa1108620f84208dff00a437f872493770c3417347a38f4620443e249b987220f2a33cc6790dad26de32580208ea31c243a8474f900e1d3a4dac9770fa119464d986c68c9f193c32849b3920a1d824d8c669135f160c2e349ad8a761b6a4d5c6d7135325dc3e149a784aa00c249ac93510352696276856a8efb1d7c3c2442188421b5a191c77d06451d7e408875e9347153424d49a192ee1b623e9c8110fa5194632880208ecf1d9c40e87828e6b202439a499f8db610ac36c499d805202ec38e873790161cda4cdc3eb09c5266624484290dad265e1d4802088db11442364995860e1b1a4c9c55707d213924c8c6550041263e39b880b0e5d203e408880e931b25dc3ae498b895e1af24c4c2ad130f24543ae47018e021f724c2c5350db5260e297849a9303156424f497f8cc617623d3c50b09bd1d96384876486670ccc01047078e0e1e9a4bec3b5093925ee40887a292f30b4c35e4977903a206a4bac4ed0d8d25ce17287738e161dca4b8c7ad100e20823c9c8050f2525be39d87578fda1d5a4b6c30d052125ae15d819f052a172c3ae8969903a1f6a4b3c5830b3d259607b852b0812105c30c432f865e00824b1c4af09351c0e40d88210e161c0c3ae87830ed60a4c1b88091055d258611981ee92bf16cc2d884150c9a00824aec5b30b6210541d5495b887625224acc43b0061255e100861a92ab161430f860892a706a42fa85da92a31a0c018494f8cfa186a4a6c5850c4a181a4a5c5850c4a2434303880d0fc720743f1494984b200c24a3c2f309bd25160fa82fc928701fc03e893e92831db43f0c7f70fc124fe0d081a31213242400247d78192137a382c7050fad24f603d82ae9277067c1564939926a1ea249bc6f3000924d638587a0926716d42d785f9031d245e0028179122d24c628c8020925f0cb4489492d865a24ae195802092530a24493c28b00192496205802092470f8c01049218e3a247e00c86f50e21247633285c88ddf1bbc002491b87d6186248cc005122f006437788090e1d245640e876692271924323802092230d4c36c490f8c56243618b86c492170f941cb490980521bcc405871c920f1c7401449058e06204a481c3930c2524060d485da91ff0e9c23e48fd80d211f247dc0e90041) (ReplayFast.packedGroup 6 0x2f76439866910dd2f6e438866710e52f662c485870de52f5e29d8ba297ab238c33388e096ff2dfc3788bd388aa115c3794bd1873216ca5e7cb41078a25725e6c1650405260e3b4881f055e1b6c03a8982979701f43774ba986022ea25e4c7210fa2167a5e3c55700612f161e3803097870b9c568c0b309bd090e11c8243037d1cc61578ad10e6202025e0c4210ad12efe4bb8b00977b00643c783a08c9f193c4898bb4977719a444c496f817625bc0f84bb985be2c125dbc89716f217dc334889c976b226c333889c97670d1c4464bb1861205cc1484baf8d321a5c1308b1a975b1ce439d875703e21bdc5d5c4550b221c8a5d4c05315ce1df41494ba792262e960fc8614974711442454ba1860204a41b84b9f80f620a25cec30b173701541494b99852603541734b978e6e1d540f882e9006e02ea5cac755120d2e4e32285b4972317ac2d84b8f8c5a111434b4b8d82ee16925a6c8270e12207c3ba88210ec20d1c1808b4c933b08fc4ce4b4b806e2d2a5c5c43514f92e265c182e6970f19f42eb4b858cce24425c1c77b104d2e0646f866911c52dfe27e84f9123d119e14a86b108ce16825bec66912212dee22a84570ddd2de644b85ed11312dde22988a08de312a43784b758a5e01d44b14b7396da1edc5b8c4610ded2dbe1b78291036e0ab2514c7d30ebe1684514829496db16445b5c45f0f6d2da6180829296cf16cc2d7822b031d2d96134836e8ff309a43fc4b63833e27fa5b0c3db07630ec43874b358946114441088250f4a1eb459a872296bf1f242b44b5d86a60ab25adc00b02be25725acc8a7094622825abc9710dad2d564d68ae716a71c244134b5184d20b141b74b4f8bda22aa5a6c29305ce2b9c1b880d3006e03f45a5c0bb00b21ca439c4b4986a60aba5a3c58b0ce62d163db881f0dad2d0e21d83c8968317b42eb4b3f874e0e5a59ec35706aa248259dc0b712312ce63948712966f0164377872696531ed459484cc966b1f242448b2f0ad11f3e13487ce96670e84002878e965f0e3420e846b08d2013c1fe8b2e9653122459487b6966303fc01c80d301712ca62c1858916510cd619a8912965f0e843c687910dde163c1df47318e621c7a596cb0116571edc40f4b278b12161c2c18a07009e2c9a39fc6fd0e7d2ca62118b27877e00143ca4b2589f20e742344b238b061eda4c6c3471002263436d480186022002590cb2111a2150c4624b218a6a14ec4614b1f88fa0e4424e4b1d868a0c1c1b74b1b888a110c4904b1980f6123a58bcb0110f12c5656b8612962700bc21a8b118c361fec1014b0f887210d41cb442f885e11324ffc58b13fd2c165808b04961b19943034b0b823a032a584ca7f160f18942ce4b05938221da581c5850b392bd657a88f50c4a23aa580c3530db52bfe442835305c92bf62ad843d0abe00ac09086910ba2127257dc43d0d22157601585608ab71574016855a8d531a8c354861295f30484046419185520a140c84af7857e0b044144af58c4218ac4744af391ba13b44694af180f620da574c8c309da23123e5c7cb15d21b0a577caed0a5611e2576c47d01ea11e2574c6c5061a21ac2768868956b0e4c1d18808936328fc361881d8c5621b2408c30d0c56201c4d986c4901700740654487890e0ac2404c6130ff619823f6c1610fd9201e0bb896c900b178c42b480387d60f8c26a83ad08f11f2e3e586c290030b140bb82908fff0d1415f836e8ffb0fac1cb47fb8c26088c30d47f9825e0b2c1bb47ed843e063a3e7c345057e067c156876706dd1f2e44084ed10fd05d60ba89668f83178c4d84781848e2ba200cc781003100163c0800480531f0401446fb8f821bea38ac7ed0e291bf63f686fc8df31fb437c46f7900a1bda3a2c8050e891cc640287308e532014394479990161e623aac80b0ea9165640485948ea720243a9474990121d22396c8090e591c8e40387228f6f20443fd47b590221eda3bac8110ee91c8640e87208f1720743da415d8f1605723bdc78b0ef51eee3e587ba8d67200c359474190021aca391c7fd0d651c863fc86b28e331ffc35945958f9e16520aec74102b900a639180288e2b1c8401440198e320062389c71300311bf638a8018800b1bf400246fb8df6001237cc6f900091bde37b800494db178c5364703857a1c0a392c5830e492a7e2f18a9e92c3087c55a420d841a258253ec40714f92bae2fc86bc95d3087413e4ae7825e0b1c1b84ae581ee14b4571c01f06812b861f484dc95bf0f1c2ef4add90361b623fbc3e90d0e184a3f4c7f70fd12b6e0c481e295a70a443b0c8070ec11f962a188b48e3b20443f2471183861762314cad50cea00a438e880b0e222b4c314862700312b663218613080e16ba56bc63d0c7e008238dc71b00512b56280831f0d8d2b4e36286c3063e0c7427f801895a3091412182ac959f0d6c2a086da80a3014418f8292959b038c149471780321f0438b4acb8a8611642444ac98d621672563c6210d892b1627688b4958709740f14ac1901e1eaa55fca09157b271c52446f38de6001255dc04905252ae630f88bc956f00fc0748072956b05840ca4ab390361a62558c4ed0d852abe273856a955b065c0ed4aab92e21ea2554c9c70d892a9e0d0858f0b912a96205865c954719cc36b414784ba065c0f040e78222039c0a34a378022078a3edca370fb5)) (q (ReplayFast.packedGroup 6 0x1b6c36b8a090cde19a45cb835506ae0b24028898d0ec22ec458d877909da159e51f8a2d0ad106f62768a3e83770c3435c8b011042207c3b0880f052628fc02484e708f506e6374825f061a130c5d38b011042207c41187610f5a1f7c40787750fea28fc56a86c509ce13fc5d48bad061a1b143158633147e13fc2738ad50986118c1a98c0b05ce302423d8049052e06f40dc81bb02da27dc33485cd0b921a742c684430ace1c4c3c986f717ea0ef25d6c2b706a6302a5d4c841097a0b6423d804902e60a4c14b8717037a06e40bb87eb11d618e44ff86bd0bda23c200ac01501b6034c14b82e902da07c25d3c4c30dd2097c18682c900a22c04410881f0ec2203c3ba896d05262ec451f8c0b0d8a05b4024804b09ce13fc1ab835514f22fc438782e90ea62fe40f887b70c42233422d8bf6974317b435e4b97894227de35e8b4f11511de6164896d02da2ec4186829306aa0d5c0288c2516361c9c5cb84ff16be1de24c6c35506ae0b24028830d102628fc362871b09fe18cc3874797858e2ea2184c0ad015e03bc0a4425f90960c2412f88b08c9f1144244425f8dca1b8412f864f111a0d1c18082c504d20dbc3c387850f061d843ba897705260a445d882e70db61b644cf80d502da042429a86710cce2e5c483464f917e236444e8c510a6a114c27483470602207c4c687750f6a23ac1728797099a079447a83cf0c82186212fc4c30c9e27dc410881f104e1dd4384825f16da223212fc761117e22741a38301058a2e841b7829305220b9c1728bb104be00dc0b68bad17cd27de26189f717721504446834706020b1413486d906de19c433387870f0a1d843ba8bb105260a4417382e5006e03540b6896e93ef130c45f889d10820d1c18082c50db626b436c899f119a12dc4c1875f0eea2e74027464f8592193c61882c9176626b436c86630cd227dc3b0888d06022ea44008291116622ec45c816b0bda2f3a4fbc787174d193e45f889d068e2ea2184c3090c9e22c2393c2c913ee2ec448f464f88c61b94370864f18ae208440f88270ec21c243938c4d16db0d1c5a8c30116a11c9e3ba88d9113a0d1c18082c506e20dbc149829105ce0b945d8812d04be00dc0b680590e4e1d4c3778b6d03e1315e37086e518a231341a38301058a09a436d836f0a5e2c843c389630ed601d41574c5191b2261444e4c4f868e1b6a327c6e50c9e30c64138709174f310c446464f85921b843728c4f0db61b644cf85350a82224c46c8301188630c433887870e2a1d8439d89f70526012c05d43099162314426184630dca0c2436c8b4d11190c2628a86e50986118c16f866306122e9c4108b4d0ec220bc25e82bb08f6012403382930c9e0bfc3694ba78a2a1b6c4d6852f17f6137426f847b08f2101c1c98c3500ce017c47d80cb005a00345d38a7c98ab2c2c27143098dca0c244464c53986a29e2184c5150986118c5a68c310db602cc29784de82e70c240b94c519162313e1a38c4d8dca2232625ca79186a137a61dcc3b09b9312631d85ae988f16d4622c7ed0c3130fe2778c3e826315ac2b480ff0262111439f4c43868e31061808ae6969b0b145a64c3f816a133a61ecc3509c530ee08e84e298730fac0064c37871a122261ac0e9007e01b2619c0e908fd30c61808ae705ce30be3ba8784933b067c478404f85260b9c172804f02122672566c6410da50c2e1858acc985b101448f4c2b8eaa07c24fbc30b13ed30a60f28614984f0c3c362821105c930961ab8355120d308e1a38c21860e307e0978370958b13ec5624c1d947e306e27688a4983313b429a8a3f182f271c36d4c1582621cf638d873c9827041401c80ba9823067c2e64973861a28fc362840512e61ef406c80e305ce0a4c3b087768f7b141c37e87bc981f008c0f84c0989422fec38986fd0e521cec6044c0d852e00dc02c4c0b97320c3451f86c509ce13fc4b98c030db6208440f88250ec21dd43e4829105260b9c172816d009211ec250891f0e2e2fc43ce87590046009407e81f10c42302a601cc0317330c345cc4c0b889215ba604cbf500b202ec14b810502da123c245838b0ded2e6656a8813101a1d843b98b98980f130c1868c070db6208440f87610ed6203c3ba82af147e0b9c08284ff17e1301e261853b18063014459880f106612dc4c1405195aa26cc0284c058a7e15041868c03102620343b0877312ee0a4c17382e50db2012c4ce4c038a7e15041868a3f0d8a13fc4b9891f0e2e241c3f58c030db2208440f87610eea2fc41734c03861a19dc11f867105ca18e43bb8761100d2ce659c80589803205c3e4856a97ff12f4418417382e60a5a5fec3910019189e0248a7887a30d541ab830d0a7e1b5438f89070dee247c5cb83d10c4e16443034bfb895e12f441a4bf98c0207c25fbc291176205b448c4bf588ba00e42454bf3874e11e25f8cbb105261bf401b873b01752fbe080856a8c0b204c40687610e461dcc17382e502b618140f8801502e602ec027829697db0c345f4899f1042207c3b0880f0eea2e745d88a3f05ce140c5f38beb8e6a1c3a5f4c30d0e2a1c6c39d8be9147e1b1428185050e1e25ce5d8821112e61d725f4c813101a1d843b98be705cd015602a829697cf2e74149804f01752f9622b804f08d52f8e3f08718933315244cc4be18a9226fc33c4bc18a7e2f025efc58510e1) (ReplayFast.packedGroup 6 0x25ca1dec66904d61b5c21386d9046e043c2f185830c561a5c38d86ff0f361e541de859d0e0a205436183ff0aca111a1dec42707060ff41de853b088d09ae33485e30b0618ac410881f10461f543ef880f0fea259c2ce8a9f0ec61b0c362869904320544201823501ca247c38b875b0e8e09ac486817a92e7247c4b942378cd2178c3158241046e2a7c3ed8698934304640444973884e24760878906900f162c48e4143828602c23bdc49d087226e23aac43b137116561d48a4c89ef150c46344f588a6133a164c03d00d908fe001884a804f054c10781f0800708fc3ab8003115e0d4c013416d93422032013c2bb004d015606c87bc804f05b4186802700aa05b427a875d059113d651f84f117d10b260b68a3f0a0a140c18684f11712042408682e714d21dda013c025004e15145f6417382d6290a0b6c30d0ac605cc1648055902620343b0877312ee25b45d882e505ce0d5436c816d02120152164c4f512e505ce2a2899f138e25ca001c30d0006128425f84b9096622bc1a986db1042207c3b087ad101e1dd451f86c50f660b9417386310c42036437e873b02e60b24419883509e22fe20b9c30d01b21c5c3ac896d02da07c40118bf109e22282001c30d0ac613dc51683530db6208440f88230ec2203c3ba87f5147e1b143d982e505ce1874318862b0c42036437e8717123e1c3c5b9873b0eb21e743bd84f102e6201c0f88b7b00461c8c05d80030b2a179c2238754900f1d840b6815b052e11943914173804a009c0b980ba8ef728b406c870f0fbe158c3bd87bd0bce19a40cd880696e71d844b6816d02d603642b18717123e1d643ce81f1004e19c41308b730bc2300e223869c96e716c43758896900f02dc26486ef0b1a1c8a3bdc2b70d7a1bac5bc44f7861a158c1a986db1042207c4078775147e1b1461382e505ce0aec06c84050e2e1fac3898761061a201c4b682930c7205b401b86010dee2dcc5d587bc89eb151c2a2830d147e1ecc26384f509ee0b9c48f877b120e209c1aa4b89861a2fb45f88b8906a92fa6186877312ee0b9c1aa899f02122fa25fccc1317452fde406878b09992f9e3bd8818847f08fc4254bd38e0e1d025e7c5850e4527c616389f0975b004c0574b6f88a2213211fc75716de1bac37188f9113e0d1c18082c5047d2ea61c883ac8eab241c6128754974f142c23d4b998bd229425cbcb2b0db12dbe5b28b6f111a28b61628a2c96df22741a38301058a1b6c41088270ec21dac3848b6e96cb1bac3ab4a5182ee29425a6ca0911592d2e36b8a090cd223ba513c5550aa600c24dac9b5141108fe11f8a2693231c1438c435586aa19c436c46538ca6264259ec7c111752ba62c587b68f3f00643cf4a578c3e1672516c347144e2d4c36d423f8f0e1e143c187610eea25dc5d8829105ce08fc1724a2786022d924fbc80111a5263e2f886bc931b0b2c61147558ce209843aa48118f661f2c38784ff0c621b0a3e5c50106221b1a3d9c30f0ef318cc3624763953e18ac51389668eaf0054431475594ae1b6239ec2cb025e0dd2394c62f0d31066e2c7819b0b911c9e1c98715880e0eb236acc3508fd1a6e1a38c1e810300d40404605896211ea255c51508f50f4639e813286af056c5fc42658ec20a4a12fc6310d2d005600a88a6847f267c36c816d021208fc02ac9070cce30aa028c80f0ed10056425825f061a00541a98c1900a21ba413284fb147e20343b9897705ce1b6c4cf86d902120152132cc19111e22d4162835680a33064186805104ca150429f83d109f628fc40689770db20156406877305ca08fc17388130ec200a438a89070eb21cec302845717a602ec0b6805487a3306445a82bb06af2e646034265861a1b6c410881f0ec2203c3ba8a3f15aa1b1417382e5184e13fc27d8ac50c3a079438988bf0e52188431588bd1172246c30c83e3037205ac60641b9875616d2028cc1900a206e436d4051859201441868821103e1d84407877504ca25b45d88a3f0d8a0b9c17288bf02da13fc310871717e21d646074265859227c20ddc69d115d012e4d98292802b097c18686bf08c60054376804b0a6a15041a981b905762e646058813101a1d843b9829316960b9a0dcc2c900a214d4602404b88c60c340258bb318321b6c410881f169a1d84407882f147e12f42738c0b08f60adc024829702ee1af42fb889680970b245d98c190db6207c4078c0a802b097c00a853b0a8214d4186804b06a60aec6018b99102620343b0876b0ee60a4c15782e7006e02044c78c1282e7000401b817303e1012e2a085350dd20c341648051115e06e46018813101a1d843b9829312da2ec417382e5009605b405d873b0eae25dc36c86710cce07c20dcc2c900a20c340dc8a3f1026205440687610fd21dcc149896d1762012c0b6853507a106e636a82c900a214fc27f8565184a2cf439382650c661d8c3fa869a802b097c0dc8015103e203c60e40158ef21b5c33786db06aa0d5c504825f037206ec1b48463061a1f2c409880d102e1d843b9878b0f92306c4528715184a1ecc3aa87990956005460a44ab8ada15ac22284ab08b21c8c266838f07b51f2e16f8a3f15aa1f2c27f863316791de637488ae83771ba418682c900a222bc0dd87791042207c3b087ad101e0a4c51f80490096139c27f8a7915d22fdc253845b186e1c8a3bcc2c91022))) (q (q (ReplayFast.packedGroup 6 0x29ca67ac86f11be2264632883c99d3171c2f285e310b52b1656288b709e22342666c25d03b51e8e19f84e509ba03b4209852c8d672f8c515434b895204bc3d186f0812f014c163809682bb0ae425184510bc6160c62c86b30e321edc3b883bb07721d943f087ab068a0d241a58ba30e3e00a403e89430dee1d6467f81710cca0574148477188a2128c53d86b307760ee43b88a4e8eff1dfc49e4ccb84ae00c2597c6b1165d30de2f38c36800706d40014015851e0052584c2c119d11a362ff8b088d170af449e45298d1600bc34645278a4e00742944b2988b22ca211fc28f047d0f761ee8ccc8eb70ae43ad4a0b857a282a325c585199516563258594962710f45894a038b16280a1cfc6730db10d5e1c2839e842308441ab4bcd849e2f3260fc43319e924760b48c1e82c3058448e49a180862682690c4fb1519347e18b8d1d85720a4268dc53b1411346624789711359345e003806c9a2b0c346304d1380a60af41494d11860e3012687c34d0e062702480c3c91201343618686c49a170d346574487890e1ea2564c97b0fa62b242344d09801201b2683ca310db1341627d86c29a0712f44c74d018a76114427d848915821b0a67fc5830b9131961638c6499fb13a42b54bd789462f5a67dc62f0e1d335e1a685830bca067c66b85c895bb199c56e8a9c99f313b44e48cf78a6a270267ac395079533ce3d6882113852ad618b829284c70e9c55a409984c60262678c2c100a60c5c3bf8ce8933326f44bb899899df208440f87a5101e11a44e8c6c307322742676c3070d89107e20f842b0d2d33ae0b5896699d30d3449e4ce787d61372672c2030c35338e4bb86da99c3085c1b7459f8c4a167a3cfc79f089133563158cd50b39337e642837099bb270466dc12f1351336606484e299af285436c4cd58e0a20543614cd388b22cac6484cd182ce06ba667c06908f5333632183a50c2610ec1cb45f38bde17ca665c61f0c0d1c56481871499932d8c4434c2f81ea27a4004806e8fff0d143ff8c2f05c9331e1008618998b17d44bc4cc38d861b1c31883110e1d330606180f893e712944f94cbf8f76209265ec4af08f12dc620b80f70041117e22f8b7099771ed426684f50db610940838037048a241c5ec87b6997306ac2ec4cb78242022265ac28519670a1c00642398db2267c0808239120d2a1e44f8a87111532c61438285001a0a0c588840b07260e542eb85df035e29542f9c5f30cc1166e2cd829096e72dcc26f4caf85720ab2656c44509f2090a655c12d09fa15aa654c0f300d9329e38682ad055e067c03d883c96ff2114437887310c21f3c42f470d9276232214cc1dd0d76076204cc2671241003e029812f19360a6404c8b7f0e1a003a652c0f701da0bf2651c415075932862a186d6993f101c1f64c1f8442307a64ec0eb0195247610f82028d97107c48e454b8a960d4436f42438a7615a211bc3170d9505d61ce839b046d05be4b3817502dd06760ce82430b9105be0b78918993705c414a4c998d12307214cc31302f20a6264bc559093519e62a48678992711646494c9584ba0dba649c5430915025e09780969923150c36d453188b214c42454c8f89f62832646c4dd020710f430941018202040c36d4c8b849609f232cc269062e1962644c36f0d8a32164078784848309046424c8782a20a42642c23506dd320e22b87b6990300d448c4c7f894a1ea263ec4f10d8d31ee22984f108d5084e189829103e7084c1b7415d82ba0c4c0f94c7989f628fa63bc1ff0c3531d612c836498e70c5c1a682b91042209c638c7610ed61c2414882ad036e31b2637c4f10a86305c52c4c6d862e0dba635c2b9069601fc1574b9b862a2e6a4fac2b9068a27d2634c6670db1044e089808c98cf17d435e4c65862e014c27d82930ec2318e4098a588e17114c25289f30a861c2a630c04b0d89317e333895498bb06bc2ef46758cea1c6a086c35b055e043436d4779863a1de262dc35b00f20aba62cc58314f52fbe28186c28eff261c1494143897e050a1ecc38507b114f629e8bee86431bf43bf832098af17a418d4c5185b2029a61bc6651863162c38043ff87fa0ffc5064c2b98560dc406f80db140d30ae07280e1140d307e1788202983b07fc30a4c1b869a0ab22ccc80f0d8625ec3db859908d13066091811d05f9303e5bd874302f5303604281489817161c2c486ee9813077c0f1824904f9301e35a8580980b09a43ff4a0b88a212940298a0b0f512fe6252876e97e302c4056811302911e8e3d1856a97db0f242ef4be98e4220325d8c149022229ac26f4b898d0e2c425b9c43509c529b657c80a714d7045c0a44a698c6e0c6436544ad895a11ea528c6450c86008232fc01d0036197a526c3b907762422521c33706720082516c7710d65264620a802092e7030c2714917831616c2401c317058a1e560bb8ad28ec70a24006475b869a29ac48646ff953a1f4c3f8431b8b0a2644528412b863604ac1bb4565974e142c61a84df1006138a1cfc3f7073d109e4c8859c884303cc01043bd88120082135c5890e4508de0b88916821f18ac2c185e30cd209ac36c86d7021e08dc1de85c70e4a29b43ee87df08061f4c40787f312ce1b1434b80e504321c3c210871a877b19a413586d9046e1b5c2f185830c560ef43f987f10faa203c4b3859d0d861b1420180e50432) (ReplayFast.packedGroup 6 0x394647b88f316c62172727c6c709f622f456388be9c9b393c72688669c9f08fc4438de3110a211c61b88889c9b21cc4388865108a386c4374e4b893e126425b89a09c930aa46fd84e29993221466488469c8f113c21f4e45911608fc43a4e43880e0e4c1d5470d8e1a213a720c8e311be238440388529c7f18844564e3d8c42232a71dc797108538e650a8a029c6f221c31088889bff00b453e8dfe9c6b0c041734e2f90c638b611f8878867f0cfc17b8dac9c530e4c006433f867e35741b38e291c5a35741b3802f1c5d38ce6cb849c9c6338c42704d5b9ab621ba718cdfb08f538b625c8e2d08f538be2b08a791c5b37ec6d64e2b9106225c42a88dd107638367068c4e9c5300bc53e84dc9c4f0e441e44e2591ee388e33988f29c431c9c26e4c5d8bea317270ec0c90019201e0cf8806867f387419f8e1f85ee138a70ec33f1bfe202c19f84e298af114462b4dfb807e37ea70dc451186d38666e286db1042207c3ea880f14ae2bd46f04e179016138252bc8ed11ee295c47c4e1595ea1b12405c3af076600244054de78512379a707c7d50b3937f644b831710d9379e6f38dfd1aba00c412882590c2a1ad47074e1389260f22708c269112d383e0038dad1bf611ea706cb531319382657a8e0911d9169670685a51151383667187d09c1700741d64dfd851237f2704c8f70c3e23e2703c85511ce23a41cf8e05942a2d8a701c6db0db2373c3348dd09c03096412886149bfb002c1d5801d080e37f46ffc123023613826fec0070196138a6fdc0e9019537e62fc8de49bef00bc1b34df591ee297c4794df38d6a11ea6f8c58b0b9137be46f8885113221bc620883c9bdb222444e887311c61e5c4204deb917e11444664de9917a162c45d4de7851200bc01683669bcb1d5c43c4de390fa114443d4de18b3a1b0c6e0cdc11171377e3ea88a91b8a1684346887102ee21626eec8e90ce6239a6edc19f14bd37664588dd79b8a2bd44578b4b10421f542ce88a8821723b4479885d021621d26eac8cf0a7623926e9cdd1021e370e6e188c69ba3237c29d88c89b9f233429d88e29b9b226446f88c910ae23bc41e8d1b16a6361a6e5c8f114be23d26e4c48b1b8f01ec4184dc594fe23a42c588e69b8714ec46e4dc189f623726dfcdbf1b8220cc25388b69b83128c25288389b7f231445984a9106936f61418c349b77105c3094db980420f8c58a4db78232010c0464db58a2e29e26d9c8f309e223526d8c0b115d6004a6d7c18b059a0aa2359c58b0d65121e3d58769090d36b65b98a7d09c5351e0bf8d469b5717bc6d4c18112b912c62588da500d211ec2098a911486369e0c382a89b4b01a46bd4b3b8bde176205ac0b516751bfe5cc861f0dfd368e1868d0d1b432f9c1734d9f88fa2bb40364d9b8ae6366a6cec4e708f1366e2b884789b331e5c41e4d97878a0032587c3c50bbd0fc61cb8b0f07e1252621e812312913656344868700611d163a287129b270fac1014d91932a0b9c2738ad09b1f0c1c6108785101e25d26c6c0f500dd362e0f081df044a09f26c4c021075211e26b4c4bb1ae611ea11cc5511ad1083e0a8823b041e08e24d5c9ab0ad930b60b3816303b929ee142800c9323114453d46758cee19d2197c331065d248e53c8cbd01e626423a4c4df09ba030c49141b7862e09041b78291042606dc11cc1a50e9205f2071c34d0b8616340714217862e1e1c409882118da0dc44868a59042e08e406f8c2c949f1dac391858d149d3206257849881c70c5c15c86d91042207c41387610ed6203c38482ad055e296448682130526321c07184051901297e3398a5f13fd361e134873c968717645a185da83fb07f4018432986520c9c0104d85925a1b4a1e9c3d31241338610d8ce083e708640f94d83857e066460d4d81887a00c26bfc67f0d0200c2190c21b064135f628b8513004135ee258847c9af301a44b4c0f108f5167e2c2859e8fb3105420b847e8ecb0d3444e4751833e237a2e5c22d04560aa2214cc8519d90dae27d8a748647244c30a421581da34a20dfc49b033b00f4044410b8576067c2f2858302ee16843e887d912d224543a8876519fe172c15682b1033a06fc14882950852042c10a836b01c21c6c1914d778bb6175c6bac257035d35ce28e8521004135c628984e29adf0d3436f42038c32184c12982028e53099c3944d6d84a2080a54bc8210f8e14ec50084fb159e19e433d8569152e1b1c361890707fe086c48f4d6b88660e541f64d6987c6008428880bf09bd359e2fa85d89a5304646944d6581de05126b1c62110e135760918d5c9ac317ac2ec4d5f89e21b0a6aec11b09bd356e33988708e931d243a14d598b16181a6abc31904ce0dba043c087001935561ca83c88f3f13ec29d84a308a2208440f88250f4a1eb440787c9141a281c24486c30d8e090c1ce80e1077618dc3cf4d5386a60ad26a8ca2f0d85353e3618d4d938e27026a5c10f10e5352652989c719d9351e0d481de9a8b12cc24c4d43945e29d26a0c0330ddd34fe2a780309a7b33b469dc9c7189d34e63398cd6960f161458349d9897e0b644ec4d3788120fba4fdc2b913f534d62288d3397d21b0a698c86110be0c1c5bf4d2f89ca137407680ca9a5b006c2964d2b911218ac4414d298086032a693c8611056217c692c2c11845348e2f188ae99d3160c6744a738b06)) (q (ReplayFast.packedGroup 6 0x20843b58d5313f62de40cf89fb10913c1e77a88ae9e0b28ec5244f03847e21cc43788451056067c33482c306a628644884eff91622b846fb881f101e3b7a1bcc5f9196a3bfc1bc4f01943a211277fc6eb1bc90de665a85f90bda17dc1bc4efd90de21143e788609c5b3a4c6d68a7d005a37ea1bcce2d06f13bee44d88ef0f9e216251aceaf191a28d277cc451114537ce39383ad08263a4c6f94ef791ce215c44c880110dd3bd63ef8ef3915a201c42543af875e3bc64f48e430b5606e4777c01d14cd3bb65ac88a29dd73ac445d4ebb9d76233a774c8f909f6238a758ceb111e5299e2718c3b14cd34ee69d89949dcf26544e38a529dcb19a45294a89833e2a22771c6c71cd2217c52c88769dc339a475e885e9dbf1b1c3618a8b0c4222244ca889c9dbb313c5dd86d69cb7394450a8e5a98a3237c4408c5111293b6e44388f711c2226c42c898d107d2ece5d98878867f1b6c19f86731d9d3b6621c83ca9daf188434c4e9996023a644434ed5911208fc4394ed3910e08fc4384043808600326b1cd6310e53b46445888109f621ea767c885068e2262766c12102321382765cead0dad3a6650488889bef3a645298df7110132361f48c8c9d9309bc117410387d2040a763c53b10f92eee5dd889c9d233a446fd430b86161ef2762c0eb14cd3b0e13487fe9d830fa42a784dc85d323243d4883c847b30dc41441f185d20b9c11e81f09d7f21f475d8a3e9d7b0c5c43b470d90fa22441a2870c9d6f3adc43d4ebb918a13ec4594eb99d5e00c275bc30d10c905ee3a2817a9c23384442a4eb5834601f45264eb3868a223a758c4fb11bd3abe30982530c313ab6755866916022222755cb01110911b646788c110ea11b44214e9180561a447484ea980561a42753c889147e21ca752c0c500193a8e3158d0c9d1b043c44e4e219c4236b4746847a9d4310dc53e4d3f8aa234fa74fc34d10ed3a765c182e49d3700f400641fd83fa18520fcc1f90c313a4605f80c51d22008274cc8911402225274bc0211d2b01840064e9389ba3a342714e91974a0032747c8cb11c20cfc4d64e8d823a37ea745c35311152c1e1a98b06822702c414381130159396e44588f311ee19cc4884b0791062c1c4434e558e4e0eb420984dc9b03222c1a3889e98a319cc529433f910e0d1c44d433382ee21d2177ce670d8e29d454542799116239444f88751882210a125cd2710d506ee1cc85e106860cfc20983331d1a0e4c1c88d811cc2092c2d583a70bee17b42fc852904f2006c177803106ca1b94193852d0a9e139421f82f9088208bc12e81bb15c32b84334866711dd06ee36c88230fea06ea570c8f10ce623d2177c4e70686094417f82ef0656139429788b1182e1b1a13cc0130012139c1a189310042030c07a80f10a221394141852f0db6208440f87a50fbe203c7208e511cea2964446835d0062155c0468c511ca9092e1998e8d1b0239841c8839300160cfc27383430732178472d851504963824570803104f2317421e8e8a95c338241a185e104b209542ef827995c222c2125c3330bf639fc19f8e5b1afa0ccc7468d811cc2092c1b282791cc5092e2fd824b1cfe398a746c92906652f1e5e38c809d170bdc2724e7f850639fa744c5f707590946128824b045d3a1e310889c9b030e4c30c8e0112060be427281231b013a162ce87050fa620543f8869911f229d447a4e8383f61862740c8cb0a762382730c1231cc139fe14481929cd7233c43a868b1085398e17a82ed045d37e626a8613087a1a426fbca0110f934c67348e6b147d0de669888748667398c2d5833f08260de40918df9074e17dc2fc83331bee153c288803100420944125822f1c5e0cbc1b04df7824637da199c00b0012048c2a68e7f066624c273fc52d01ea03dc14682a9059e0d8273ec511004138de0918557134e00c412c85de86cf39dc71b86c286670d841b3833306f609441174e7b918211444674379867e0de46fc4e7990f608fc4324e6f9cde22f273bca3f1ceb21cc52488709cdf0e7c45d4df99cc60cfc737850b196a37e2739c32f1b5d39c653384e49cdf27a419f4e6d8a763542735cbe705c939a6186830710c1399e4418995112d398e19f8e5b0a16398c0918e671bef37dc2b04e679cc6048c19f8e5b1afa11dc2098557134e00c412c8e6706c22ea41d685df0012002c2fe828d05ae061c19782a89ccf1ba41b04e65916222bc66a88a89cc70cfc731837980120e4c1bc4e63867e104c1d647159c121c521bcc37909c93986016811b14fa139272dc33f1bcf104c1d94c8794860a32570cdc50d86204c40687d512ee16746ee86d88e2b1f4c40786c314ad0de6076811b01950cfe6f3833f0e2a0de47008ae1074e35745898c8700192b8672d8715067e390c5704e5f90b6227463988729cbb31cc4e04e5b8e2a0cfc6f38e1f99ce2c4e3eb800c95c3252430b82f909c51c566f38d5d067e38045708e010e292b8658980308e2b2b84018437986f20cfc6ae8e21006210f438a861286f30cfc12c871504b2184a19fcde7067e0de470f8e59874e395e70e8dac9c3f0de47218e1e9cab22846df8c8f114537fe50a839e99b31f5c71484dc990f00c421a8cd8836f321c0db437986c20cfc2d585f70bf238bc6ff8367005e29f416783791c9138f66f584511c79394e36d8821103e1f7c4078e411c9e) (ReplayFast.packedGroup 6 0x284428789311e56002c2ae86a9082616ac2f685f91bf22d3410486e504fe08bc5218de4969b06c450885150d5217b429785e10a1e3cac2ae8df90bf2004c004851b05061b940398af90d6a1adc0568dcd115e3c1c4108b4c942306c42098a11076637842ae81b1082628445d486a91e56002c7778f351e3e317279acde1036235f47958eef0bea004c23b847314221aa429784e70376240c48d81030cc607ec110821d0ac2048408b80a91e2638ae6fb881f101e22c471586c31a5618ac69d889c9e271adc1bf4eef9bc206c46be8a110d5214bc2738afb1dde22c44568ae11a8622a2777c1b109aa240c30b81fb075d378650881b10826142c1d94a118d5206c426a852f082617b42fc8a1115f615743098e531bc20eaa729c3a71e5528462b881b08d5306c426b84d50826139c0dd83990bc217dc2fd85f11d122ea41d980130012002c239851708ee35f428a850b0d5215645e38b1f1d5e394c14686e9011229ac5084e5385be07d41418e7f02160bf476482ff1c0e1b1c7898f351026216415d87948d5306c42fb84130766142c28a84770a2e11cc74480090bf6004c2f883990bc21aa47298af90dd229ac0548b7e9ca714bc16f82830dd2388a354c1b109aa1aa2724cdf71c7f2084710c76b1c3321e442588ab1512223262ac253049e177a4a2c32b1289200e401881283633cac00483930e0a06c426e4a57897a333a356c4b90d591c1636984e318760bcc64e42819c9e0a0447042e198ca20c2140cedf158e3ba20d8c70518aa14bc7958393191a06ec170802b1c4206c41408eef07650a061c985e10b5617b42fc83a5040e0a04405ce5b1d3220843ef8cc906a6394c183888c85030b3c1978e48840f17e471741b19c420b841c981b10056202a0d8c2e10726002c00485f90bda1bac29484e31616006c10382810362096a170c52f0732178469f8f1f1c4238fc6f085f515c23c9c4578a5710f222b470c881f05c21c744aa88a89e97155c2ac80309c430e9c7104f1f887a1a3a710c6b51c4137662a88030971b13ec4534b4b8506218a382c7051bb23cac1c984e3018631542978c8d03760e642f08b4b1ea23c7c5c685f51c1238643b28f191162043c7ac4f1f8bc217b42fc82831e7a208440f87df101e394472088631e3e393a5a5c393187614bc1cc85e1006210f42ab8b4b1c7e3d542978393187600c421e8557169638fc5c6c3990bc22e3271fc5f91bc12d2e1c8800b073217841d38e3e8e0b3764795839309c6030c61d8c550a5e32341cc85e11ea63d5c7a58e090e0a17d46e288af169622c44108e0f1eb11c167a58e090732178414188af11623d6458187d10e0a25dc40a8a091e2a1b0a7acc8e91b82199c6a84f578a5e0e642f08031087a155c6f085f91eab17d46e94de18722002c62e83990bc23c9c410881f0faa1f7c4078e511eaa38246e28de09eab17847838b4e9ea73764795839309c6030c61d8c550a5e32341c8800b03760e642f083a71ea200c421e85571c7f31746e94a0b917e233450588409bb33cac1c98c8d0376315429783990bc21bac71f85f90bea376271fc3931876153c01884e3018614bc1cc85e11c7e2e3629782831e7a3824410881f0faa203c58188ed1ea623aa581cb8d160621c27a9c8e910da3c5c44b4e3f801617842f683a50a5206c40108f3d15c207d4411825b0fea097445882831cbe38fc34c4f5187220e642f083a7074600847a785f504da14a478e82ff14ad3d3e0fa85fd05e639fc1178f4d849a09242ef4b8d96062e3442c4f4b8b560e94764c3291d92008279cc559178d315679583931e7217dc0048f4b0766007462a4f4b8d6a3cac1c98c8d1e7217dc7104f398dc23cac1c98c8d07321ba416f85f10bf617dc29785e10506388e703810b1bbe208436b8eb91e72388a405c80b09c53d264518f47894a20c27a2cef911413d0e36b86731d713d062c288f68d5b1ab42c049f993f220ca19fc33f0dad24ae36983a31255025e43888bd1136238404b883e9e7f0c9c7644f3d8db63ae450487649d9307d47644f3b9382225a79ccd5b0ce623cc18b88989c473c4c7114f3789f6354279ac86d10ea3c4c4384f1d83ea3c741174eb99382226a646cc3b191a3ae252bcdc515c21b5c410881f0faa203c70a8a569e67232c505883e9e6318944564f2f8d2217b43934f2d85f61862795c929075d3ca642b867310b13c9e57086d69e4b0d3444d4ab39412199c5594f23887210f42ef4f2195c228ba6e6c8f11e32373278fc31711193c760e4825a86670ccc42e4f1b8ef2248278cc34d11313ba677488be9e2f0c5c5634e07912e0d347034f15914e13ec45e4f138d1a241449b4f119192213c4488d3911953c3e45d884d111e34e445e4cc7998e00326f9c6131d5e1a421d7c3791be60eba786c7571da63b54441884710be21dc33386fe8abb00bc2ae4b7f96fe37dc7478b050ce637426ebc09b06fd374e45888af1ba6375a785c8f311da23e442e889f0cd2335a784c10f11052dfe72d8821104e1f543ef870919923b6c3468b7e9de308fc4364e918e4e3a4a5d2c10f115d2dfe1a98e0686f3165c2fb85ed0bf2004c1bc8ef10a2a1b4c1d486e50d6a1adc37182ff148611ec71680f3008232340108bb1001a01b474880af174a137c03a8b7f0cc614bc7848847110a21dc0cf8d6f069a285c6574f099222)))) (q (q (q (ReplayFast.packedGroup 6 0x4446fd4f8f881213927c6c845033e21ba7c5c61502c216d2581cad716053e26183880f0eea33b4172861d18513e1e00483ee9e2b3c5447b4f859142228c22887209f070bbc7688dc11e2a1894676888f06d622527c0ce690d893dfe0fd8614991b0fac6464e1b8036386a346c8b11cca1a327bec8cf1d7622444ca887c9ef71a34458466d918a233c43e8c21112108d6041800c82671f843fa866d19fe08d434c413182622e8a07fc0ff026533ae749847e8f131e241cf41758b06259c0ba859c968b11445a24ab38c3e3c9c52f8ab31042065c12e87d519d607627bcc24f02ca06ca7bbc34f16353dd60338ba69ee719243c0826d0646186421b86909d8f3b1c6284f718b9635f27b7c10f11c5142600c87bf0a113b9647c889f1dca222a7b6c82d105e26544214f6b917e043c4604f69919a043c46744678b0605dc15d8b6308ce1f727b3c049140d119e3e9875f08ce1eda7b2c93109aa3a0a71cc8a30a76229a10cc8ad0ce61b5c10c8e389ec721c418688869ec31b0c6868ed083fb2c0c0fe80309b27002c6c941fd8d0207f27afc3eb0ff53d76442899511311a3643c8995111915b61f58b03183a0de2224c0c309c90ec63ce844882df18942c18b630fba1f4c4078c830d1a0ec453a839b0a0a05ba224c907089204a42b6441d883a171a7adc56b0ad2040438d879b08920e74200859c944b290c36943198c6e0c6436246358a1a10622cfc9310e910f661f18418821717841cc8a2502150ec61ce86350b39086636b881f0e3a203c41087d51a86167c3468937129a100c10c80e508460ec41ec4f5982ee167a6efc71d101e29d46ef894c9eaf018c23f4f559eaa06344988acc9eab08a4320818514860f8c1014f53922222227a8c55109bd3d3e3f488229e731414281870e9e6b0fac7158ce71e5713940768a509e0f16a43218a51065e3bbe03282a89dbf39f46be86d49c3701ac70d4ec9861a0b92744c5a7021519d633a870e9d0f0c344f749ff8db61b5c3b286691e31107e2c58665149235446998813102a203422a84570fbe1fd44bb89ff083e1b641ad893e9d0b2234740c90d10c539f66be84de9ccb2e344584e5b872e00325c6cb8d1141394e17b83e509c925060cf8b631282306a724c97719c637441cf8e809c570fac1cb8613087637ca711c9c90db1386e6be847e9be3137c26e80c307be00820d3c1a70061377e27383cf09b937364078ac683771fb40dd818e9a5b32942964c1d8d023072694c50d1cf9332660f849e96070fa433f8612863b0c74363469d87ca00c2220c01f1a59091e4298b6311c1088610b88f683ef139406481f703ea00341e08378837708a417e41b1821617d400981b108261aa428b85ed0e4e091c27284411a5211dc23983ad0012032c08880a9005600b40058ba91902142c28a8d7d0be2139c0dd869d1206246c3318221043a3c4c7158dcf1baa37dc40f880f0d8618ac733469d8be212d63478c5c8883042c0d884130d5217b4393824709ca0eb400585151afa2ea42fa85f109ce0e642f08f2d1e9e0a0c73f82f305f6382462e822f0cc6097422086c311ee23b42c28e848883204c3ea8b0286f300c406384e484ff370c79d426f893212d4532410b821606c420983b303621a74085844106f2091c28d839309ca104c13786e50bf20024065802b04fe002c01689310b5637cc1048c87045d1a760d88413048e042c2208379072609bc2fc800909ce178427280ed019614b40168df30dd6396c76f8ae1102620343ef8977111a294c664457d909e2324465819f1be111062fb85ab0216091c0d88413037617842fc81b90026390c1c884e501da031c0108e830506110428786e502921ad435b8e4b14ee373445788a30afa3c1c29d88211e7915f645b88531c362382220c0ed0a52139c2f0852d1bbe0ca47648031087e11042be8f13115e09744588e2315c21a72711c7f1101e29244564ddf89ce374e4588b071b9720344bb888d16ff2b844e54b078d8e1b0c73a8905062e3a1a508c19f109924164388a5911350ebe4078ee28217091c0d88e530216145428b84e70732178448283af00120e4c27280cb005a37cc6e28e64920b091c0d884131ca62ea4640850b021614541cc85e11ba635f4352c92903f6246a085c2470362104c2fb8ba919023a2400485fb00261c9c285851508ee145c23984e70732178427286a5021634a4065811101521ba45bf410b85be1ba41418e071e22042c6ef8e23102614ec53a88e08d4b17dc393824709ca06c42098ba9190217ec744850b1afa06ec481891b1d5e3a0c331867f0d4a088401881111e263922405c4e505120a2c71446a98bda0eca137c5f70765091e1378a110ab2155c2a686a90362135c26a852f082606ec1d985ab0bda17e40188df3048e24c437289451c7e3cf238ac85b11e2067c6e542478bf217b42f0852d01ea03dc123820705520b3c405424781ee03c427385e1194a091c7898f271042207c3ef880f1ca216965a58a59111909be0d885151afa28442a686a909ae135420984e703760e642f08e5317520eb479c800900163abc38a8c550dda3784376826f18aa1694197828c8b4b3824297822f02d6169474586c3120a2c1a6f0c32905f91c562f08dc50a5e1c5440f8f26969b213445e88b9111e1bfc4324b03960622a2508c1b10826284428a83b30362) (ReplayFast.packedGroup 6 0xb0445b88b3111e20cc61090098ece08ca35dc6bb11613ffe15c8ffe8d771aec4544ba58ed62a6c39182e5182608440d18d528d7722ac35d8ba4a00f0c1c7fc4233858208ca35dc6e70d75401615c82bd105d0156613805505cd3fce4478eb31fe5400e45c894d11793dbe47288dd1ede237a35dc6bb115533d64648dd10946114469a848917822c9a5a2c8cf1baa2d1235dccf50d753dae7b588b8a0031c8c10b4fff842e1dac4fd4ff9858e014c132c265042d3fc625b86bc9fdb3bac7f64fc79cca3fc267accf51f6e3f1a0f3c1e70e3d38ee01f80e900dd33d63748cf51c76229a67ac16f09ce23cc7f688bb1ff23f5467a8ffd896e3fee16d86bc9ff3139c7fc86bd056e0b547fb4ff99132139c25b8ff7058220f271dcfc71f7e21e47e384b70dd2139c7fc8e3b10c53fe645886e906a6139c4468307132a3b9c406877305ce02cc7dd828509ca0fac6594fc78dd23f1a7f7c86710ea3fbc4304ff19fe221ea71dce3b10f6222c7fac87718ca20b271dcff51ff2227c6c08e3a9ff30b844464ff7910a23cc46f88991d9e20f47ae8c8518413fd64608833111e21947718c8518853fce1608c209fe32304459888f1fdf14ec69d4d3991ba214c44a8d3911c13fb644288f31ba234ec44c4feb8f3e270a7e3c8790f4e22c24edc9db115105be0b78fc70a2a1ad423d84df08f203a40d889131c593fa643e88b3118a22443cb88349fcf231c4338891109e1bfc4654fe590da187c4384fcb90da211454e88609f8f05bc371816f1f8e3f2c7f04fe3857e25027f0c5f91bca1b942fb85f91d123f84763cae1115a38844108f3d12223b1a7f0c6411f993f1e0b786e31f963f1a7eccfd91e3222146ccc8bb10de237c6cc88989fb319a47f18fd9110221ac41c889506a63f827f1c87b10ca223c75988331fc324447efc3010e0537b645f87651bd93f7644b888310da22e446e883b068e1e5a7edc8a71fb321e44318bb310621e5c4464fc791523f1c4558fd78cd222842c188a31c722d127eac75711093f1e7e385fb115d3f4e4548f9990f2172633485831dda244441087ad0fbe22842e385c91c72228c7cc8ba287b30f645124fc98dc222ba103c2070b953f1e0b786e10bf92b7630f8adc8433067c15f8a1a840f0104037416f915605bc10c82071f8d3f060d884789f6f137c26e8c1f1c953e4633488f89dff19a44754ef5897e15fc0554ea9805a3aa272ac88b11822394421889f10ea36043cb4d9d9f22210a515c4170cc11aee70688b0843328ac10c8e891516386c0b78fc11f92395435d82cf1b3a3bfa72ac21914563a2472a8a2b04320a140b78e891c363f047e485e10bf22a2c7db8d7d031a3f4c031800d019616d41e6861d167e0f3c4568b0d1dea1f9a7e9c18d0b9616d27e4ce8914a23f3272ac6b508f108667e48a2b02de178472a865703622a2c7e084c3115208644584e5585a605bc7e987271caa06c426e83a30cc211dc2e54fd39f82386c65a87fd01960f327dbcdcf0e293d4e1bf86ec97c7018c0064a8b8a1612e423c4a2b91622f8c7e98fc70bf205bc2f0841f95c2107c3758d45076a3814545862114561f843ef88230fe624447db4a8b9516221a20fcae11c0a22844568b8d0c42107a702c8f510b638147a94be39fa63f1c2fc85e1114622b42c58be29fa73f1c744816f1e6b3cd465a4fd185aa12fc03281411b613f3e71c8b8d1aa13f362da8e2b030a32ca7e5c6b51f7d3f1e7e388b09f9305bc2fe4fc782de3832784cf09111138365d288a8957b23ac47488dd1b82231c356cabd1a3505be45588b102de1ab47e086e90bf621e400987570226212c44688a71c723834418411380d20b5425e81129f8312bc7df416f8dce05ba6efc15f00191e9e4468b8d1c7234ea0b7c7a702de21e434988a71142228c71c879f16012dbe5b7884e82df17dc0b785fb1f7e1aec6ef8de49f7f3f0424d4ddf850a377c60f84e509ba03b42208ad70405377e14287a3093e392c3fe821509be3a6c1f184410a5a03dc0c847a78bee22a2392ce8f0ce637da0b7c8ab116217842fb87a702de22a42618725043338e410c472599020ed445686250ce6280c39287dd0732203c65e84e70d8505be45588b10bee22a42f085f70bf6377c425816f1159377e45e88b9109a3ee46ef87dd16c537ee00480888f4f17ec2fb85e11f863efc356c50b0f4e12e43568dfb08f53f161a9887a9f7f3efc4514fc38966268c7e0c499183e08527dfc8ab1b8a2f8e42588ad114211445f18b629f7b19cc4654fbb8ce622b27dcc6731179085626e821509c934d627d8d349b430c1c67683451b413ede4428889110e19944448847141e21da7dac88f10c2287c4174fb3886e0fba7d8c8f11f5f2274544885a9f5b23bc44d8a8910b13eae465893d107d3ea654c86d2819700b400483e5019613924b7cacd09be08a4075802084670d1449e40fd86de0dc411980fd12dd3bee436858310dd2a2e5458efa9cb710ec21b8e5a9f4f110426f4fa599ce1104795421f843e246a7d1cebf10cd3cae1f58ce71e56364a7d0ca4911dd2c362c58b0c9f3f145c6be8a511726087c30a4f9d87d21fea7cdc3e910113e661dd8e678772250a695ce670d861b1c695862b060e22720bfc2cd02fe0aa27cbc8f111ce3bac7cac62b0d853e4e6f587b69b770f8c6dd4f919182233c4f988749bf7)) (q (ReplayFast.packedGroup 6 0x2444410881f104e1ccc3ef871d0e1237bc3e083b51c96127c2728075079e192c04b47898a1240441a9813108a21edc40f8e028eff1b84002450990f6220443e8de310ee20b429d8bf882633fa44334005800a3f0c098850900091aee4ca8c851845142635c8fbe883f04bc3c44131826222c21b9c5af154a0e5a098c8ab083e001435d83730dd204c47d28fb713d23cd220fc0050d7605bc1b981310dd21af425b80110a12107c3b3c8af0bce212a284c2850316078c0ef827103650dce458816f0d76001409886ed05021af425b801106e6220444a88e118a220843b588df06162a24429437390f205bc35d80050d7a12dc00881310dda0a0428484fb0ece2264767883d1fee3d74183812f0596206442b870906e51d9e0b786bb000a1af425b801102621bb4140850909f60044185877f1f5a1d9c76d477f8ce63b9c446450990f622ec45b888f106622f47dc8307068e294c0978789104e0b2c384884d06e70dcc0c58ac2826322c4002816f02621ba428486bd090222844f083af875e21e2284c0050d7605bc7d2895d02c60034023804513260f2c24f43af89f6218c5708e86826322c4002816f02621af425b8fb709ce0ebc4318ff511010ebe7348ee3102620643b08709049640141498053106104c6460887b000a05bc35e84b7106622dc7db8ff309ce0ebc3c24005800a1bac458813111451236334887d13de244418783111042207c3ef880f14921b0c465861d0c62245c2d88713109e06342f38a1d0336364c2c6800d00661bda0a0c5e710a504c643c816f0d760504450813107fa237a098c16f0d7600140a088a10a12123404783690cd22444410881f104a1eb440787c90262229a33cc45d13f904c63d984fb094614ec3e58130891b11446df848d110a2204444882d0a7619a455586d6891b36fc228848d11be374417485c592e22732246cdbf0a1219a448888210f5a1dac228872307fa20e41a9807b091a171415a450987fa238a236c451147e33bc4098e030cf21e943918c2517ca16342c786f2880711b420185088e4b285c36c46fb80a60af43bf46f98ce62ba440f86d887fb128c22884fb0a7633bc7568a0084c3221c29d8b4682831ba4002c0051161005e00b8d30800b1aec00281410dce05bc13088851bc621dc4448669069a1b64410876b07fa407c4238483833e0afc15643fd90ee0d3444486690db2207c574888684c305bc35d800502821b9c2b183fd113222744478891177611444888821103e208c3b587df0e462ba43fa858d0b1e226c80f88490bce067c6a985cd00fe01f424183bb149a1bcc67782610f3a140c60143fd82de1aec00281410dce0ff480f83530df223c442b8d110f0a1e0c7c4897714b91be61a986f90cc619a47c487691f5d1be6183872487fb3e1480383fd1bd638f43348d4887fb401c5708a531a92208430e891720450c2e0c582d3050a078c0ef8273036505067e380050d760ff40a088851bc621dc42f834d0df105062618e690282226444e888f112221845dd845106a624444f78821103e1414281880f0eea1de4686870f0e6a1d4c5d241419cd205bc0a0830b119a219c33483450572352410b861d0ec216c40b58d1c828339a445d886f18523b3c11f82b9107a3ffc10b84bf05b601d43b08d1d052605ac02485b101560504528430b9cd2158c0b784c30616114437d88730cd21f3c5298d491dce2114410861d0c6218cc27385050e4616c4673870f0b1a163c0c08d4100191bee26185630616114437d472594a63b9c40f84e70eea2f0a37dc3470df30ae410b876b0e46038c657430b9cd2219475988bf0cd227bc15c82171a9210143b0863306150ff61fe88851bc621dc42f8887069a0ae437c43fd9f8e0ff444c888f11222eec44d84510df624421fecfc71c9a001480383fd119a3ef439288ca87fb05bc1fe84bf1ff5401e47788f115c21c927c2c8bb117e22f47dc87258c4235221fec7251f0a0ff27e3c6e700093e164378c29107934c631d8c8f8b5e16c47218c448e4b27c43924c29868e401a4f8d005058220aa392c72510f6217c39dccf110591c9673483fd068a114439282330ed21d7c57489f110e11c96415883f0df3404c10b43fd90ca3acc419807b1ffd001645888ab0dda21e40b786bb000a0a0477688a1021223142288724850318ec2d785b11c8606340c28202821313ec80b8109132a204c80a876b0c762a2448b884e821313ec80b83fd1329001608488791dda1aec0b784c311420a044538e6909f63b8c409880d0f4a25dc0028b7d1199042643c86bb02de3bb408486f9114d1c9639288e10df72ba440f46f989f63b8c40689770df2224443383471dce1c9469886630c7630a237cc4fb1dc60ff6406897710261e9464783990b5e18ec39241099f8e22da00bc63b0b5e16c472181890302080a002c5ff0b2e323c1cc85af14a203443b984fb10c63e145f2858d0b1e1be400286fb0e761e3c3ac83a1002e0ff40f88567021202ea140ce6911460a042288813204f1c8c812c58b1159408e3b587230b163eb2810c18512b9407e0c5891712ba1914795501d9c86406e75781610c314066251901789f622442288cef1399405640689770e49404e2c58722a02322dc459888f10ca403e419834718862d4c4d64bd182d62f42806c0f10249402e44a823310713086759888f1066) (ReplayFast.packedGroup 6 0x34ec69e86db0a06141440f880f0eea309c76487170eb2084200bc52f0a9e0a3c2c1858b002e08fc45485f911623b7440f880f051e3e0430e85af1c8637cc4564017915217dc00b88ac8aef15dc53b40e381c6306a22ac87904c21b8c00182610a5e1bac2b184c300aa11b444888cf1a760d1c18085030a0a313c410881f0ec21c8c407877508ae11542328c2705ca0a5c38981530ded11b622887b7103e2ee202ac88f11820c0469d83471a7a313c202881f101e1dd402a4261800619ec455852f051e160c2c582610dca11b443e887b1102220c4438ed1166a1b5c3348c2f111111b613086e90a5e11b446688cf0cd228bc75f446d84c2160c374828f0eae228445485f91162229c776846c98a319a4457446d89f611b2130c26110f130be2fb801684c315742c585830a5e0a3c6178afb0eae098460188c71196233c2fc864103e2159e0b0861484c30a3c61787570b16160c2b382610bf207b4456426184c223aa2b3c8a10a5e159a617c58b0b061b8414788a10eae17ec6178017202a23dc63c88e0985f1e9c4764c238b0622a22b3c8b10b06229c358828f094613ec771856710261e943d68b2f091119ee45580030a5e0a3c61186e90cf6233433486d7103e203c7d186e5119d19ee43c88a10dca19ec4584c29938e2c02611c879000622842978c231145309623282929847223445383450ee30ae43b84b37857234741498171166d300e35f8ebb1a76224233dc4510cf6229a317c62f02f2259a5d2c35317492fe62298cba952f0c5c7fc467789462a5a314c6770c512fa63d98cc297c319247414923878a38da403c5e7100d12c616884b088571dfc491400f858e003a027c42b009d2f0e1a68ffe975724b46434b8387762f82099c5e3026509be1e2826e96e310dc7974aff894632b2574c4771c592b462318e3c9593002c6d54aad801635da25dc4bb1ee9248e116892293e30da44f84aab8a2a11e2552c4391c25297623b8c2e92830bcc76249098726327a3bfc22d16e119ee27d8be9147d07c632085b082630d3c33d86de800b00dc0f8400390f2001400186e502de1b8c4a0809702623edc498877f1f7e12dc455816f0cd224223bfc77f115d25064a088788f2f1e5c41849418efe001437286e302623efc25b8ded06a636643348911104e1c2449fc8a7111a218c6218830826322ac3bf8005000605bc0f681308b9322a469185c884c33f5c45441ed8c8216bc80e85b083d70c0468e40978c823d542d84003812e000c25b8fbe80f30d1c5298b831c69000e03c80050dc61b943bf8ae10006221445d88df113223244788ecf1ba223bc48884a308a2208440f88250f5a1dd43e48bd7091232b4655807f00fa137c05982e705d60c0c0f581ed0e2624841db86f6800709840b780050efe1b94371800300f224fc0c58ec6927f137472185b284c300143bf86e3026324fc4574003800a1b8c130877f000a1b943718ae114ba0d4c48885971042207c3b0876b0eea04c444c886f0602000c6578d1d041e2bfa098c77f000a1b945708911103e1dd41a98079026222444338ad11c6904c63bf8ae1122220844508451204d025e03c8fb7000a1b8c3bf8aab012e01e400286e30dca1dfc1a98e031042209c3d687090f122ab444888c5106a04c45528d8705fe213c0c582d312812ab63bf80050dc61b941a98e0310421dac4ee87ad0ed61b8c3728831046601ec5eb889492830aa471d84de8f1336fc6f588cd1082373c3d4409780f23edc00286e3012e371403c86e50efe05bc5708aab12221e24410881f003e1dac51289dd0456089c7c98941112e20ec11988c69283244441087df128223247888a9f05a62ab2555cdbf110221f46f18889105a221c29d8aab1a351e263bf80050dca371457086e312222084413876b0e121e2417f89dd12822a9644888c5106a0b0434d49dd9166223c11988328f131dfc00280790da62a64533840b0cb501e600286e30efe05bc49886cd0f1201e416a8ff10a122974130c885110221f46f1826092831144391493f9fa6178c45440798f120014366893102de01e4284c18d0b6101e63c480051262139c37186e50efe05bc03c887915c20d4c28488ab1213244441087df0ed622a454f87c1032e0ed424c86b9002238640c381de8a132b8448888250f9220843b5881f1b8a238c47888bf113a210447a84a9025e0b045d58c830ad60ab462d853f127d01e627386e30dca14245708dbf12822a941a989111042207c3b587df0e3a2ba446489dd1196224441a88c719fe1f0430f864b05820684157807900ee068c5648423070a2422574c911104a1f2441087df0f5a1dac80584510a762f5c121848908861ea441e883b0bc6399c67f4aa59b7e22dc459888f106622f429d8cdb1a352506471889d1082373c66d8a528f13001449886cd0dc61b943bf816f0f122a945618ed51da61d5c7ea887710be211c15c85e712812b0e0c485b0954b3c3416d8ff114ba221443d8883110221f443b885f1112057629d815c94bb2b846e289111042207c3918f9314ba22823c4c0050d9a24c437186e50efe05bc04b85b103121d5c4428877108e221c3b38af71281025e00286e30dca1dfc6e287891f7e1dfc00286e31b8a1b943c480971fb9297622888c9118e348c7cc4a4d97661b624fec8f115c2381204bc4a110f21dfc5708ded06a6))) (q (q (ReplayFast.packedGroup 6 0xa243cf85c111c6003433483eb0f4e187452880c309c61394273852f1aa1170604b82890f3e025c14585c10c3a1e9c00645c18a7613ec2518d351a0217046a847af818629423d3c3eb148a2bec309479f82621b94458477199ae212a399cae10db11ca647388eb10aa179c703470795c21b7a37ac283012d1a5622889388cef22c42dfce0d115516f67b588ba8adf0fac51a8e2b1d5e37e43d1454b803a006c32e4131812e0a0c09843dd803606344af43778c860f8c7578df3146a37e41ee84e50192331a10cc5b5036216c2100c4d905f904c645188ab114e025c0988377040222842a5889f094611442cb853b0ce62eec5db889b04d608641cc87ab1a4212243d085c10e41152e450809702620ddc2a586630ade356c5ee863b04d6240c494456f8a7613ec2de454b812e04c41bb82010cc63e442fb8e2515b209ac31d89030755080633186e115c2190430986151c8607ec100893286ef229c1bb882114010ee629d8d6e86ef223443188a711420ddc251845105721eb43b5853b183616fc2444377914e228422884a30fbe2a9c29d834d076109ae2fb8c4881c70ae4071867682bb0b1c097856f0d2a0ddc1ba8313062a0d447bb413184d60574437886710ca21ac430886d1df621cc2f1845109462f7429d87af07721f1c655813087730ee41dd87ad0fbe2f5c4a18a9e82bb22a444688a31156229c450815d04d622ba007c7a50e661d8400743ff87d60de21a7c3eb0c3504c62c184a308a2178c3d783bb0f8e1fcc4108aff0262152c38d87290e1d0c462208a2a84d71b8434983ff069e14bc13588f311da160c188426b84d63aec44885bd9a9a2962135c6930dea22a4228826b08a2160c2de867711291bd645d88b90b06223c18b88b7061e270c1a686770e061404410845b08ba1d8459b434f8d260d3c1ffc86f10ce2194435886110da3fac43a434f869e22c21d8c2b90ed61eb46358caf055e3ad4244434f869e228a01dc34d057219dc56782af0db2267c01d8730869f0ffc45484510d261bd4135c8df11323bac2518a59102620343d2826b12ee26645f289ad069e0ec237ac6930b7a229a33bc34d057240022dec4fb091b1e7c50089ad0a7611442518b830b06316439187210b7a0d643e387d11eb50ffe04b88b3117622e41ff830f09ce11b63eb844999ce1d8a1ffc8b7111e3ee445e83171402271c49b43fd87d2112458143b18a76128c27d845114b2204c40b87a50f922c9469086f507610c4646788e511e6230444f8dd5069a1dc2187c8b3116e223c46089c3138e2962140cf69118d00ce43c886300661b8c001854f0a5e1b9c76e881f101e22bc458888d060e33b4563861d115a3f347218df283fb17e448b414f8bf225e2019c281113200cc37188f2806722ec4738003119211442a8852f1a7634f427385030a0a187431586250c6e1c3c47888ef03fa323400680331816053a140c6e30502231c3738f688503000c450852f098611441408583112e23b41838d3b1a7a0d1c62785030a0a208440f880f0eea309c38787350ea62e92140c8a108a2000c2978b2c84c33a3444b421989f625ec40789d11a4106e60c582850213078c0ef82490365040e498818703c6077c142826d0365025e00b80030a5e025c08486b10dca218c08188df1176232475888f3094606e44bd880f0b32348468288e7073218742d785f71f9a3e8447841b9903e3aaa081c0970dca22c400b8097021208640018afb0dca15742c5852f184609844668ebb119619a46a8861d020637cc7c589030c2a0f8c0b081b884c32284453800315f615744578669115a0ff47e78e890c3a3e2a10cc017012e0424431858b0b0622a42fb82811159042608488aa829f2cac755410990c621e437288b100061ba457d86e50aba14bc08488b3119a3aec7b4866913de354458088c7061e0c4430e86310c42208438788cb0e462dec7c5814f03621232084c8a108a2229c3a087210e461c1c4068676812f000c297801709860984358809711be22ec4648885113221bc251810911e23fb46278821103e2094413876b0f5a1dd43e4870917ae122457f8cab071a01f410888e714ee215c6c18c050dee0c0c38942118b12302c37b870f0e720c0c6098a9a82131b847f6409790f209842c585830d62000c29780170212084410c88a91fc2025c19f882114ee408a10cc00315f614bc450821907fe1e9c44f43ff8b160d4c1ff88e111ca313c7c4881e842321941088efb10e23f840f643ff9162128c2c7858d0b060c1c27d86c71026205c3d287ad0f9234845038ba30ad200d41ff8b328213000c297846d0dc2228408482199806233a084c583185e17dc08488952032227a084c583185e17dc2c586b1190e245c084821910a504261a985f70946042442e8c4f17060afc5278820990f187431d8d3d11ed30be476889711ba13ec69d446d90ca1b841084261915621e41308003114211b4600c52f177338fc4ff45c9900e2122130c017114211b443182610b9229de16980030aba3f840c582850366076c13e8227122d172600188a108da14bc2e489ff1f26207a130c261000519ee0978c0088db000c370826088ab203c34642618a5e22c42368c02842321ac43a84fb1fdd01562f18a9d0fb6287200bc00304c2115443c86eb0dc6153c2a885630a5e130c02a80170062226447982311d9e) (ReplayFast.packedGroup 6 0x20e4435834d152d1b7e08186e1012e115457584a10bf63ff4008830b073e207c4128827101e1f2438486df1f6e14bc50cce6512cd1b7e2738a190ce61b7a50cc4e70022223449c89f1069a0dd412e81e1032e12324b3c56b111a24e6097882b14b2210a1cfc1030dc222341a68e6f0db20e7c6ad8e2518ca20fa36fc9051c4911562fd8ffd002209ac31d8e43183a0a2430981b3085f1a9c0f043d99f6222220e7c2d51fe1040e0e781031802000a0f4c2af16923a7a0bacead16023a7c36f410382061bb20aec455103d042e7cb88f28207073c001852f0216057425081e902062c14410881f104a05d44554103839e000c297810b02ba07a4008842f12720a1416986b5020604240b588a91156348c1ec87d10b4325dc58243d98b06259c2d0861d07320f620f4c01103d2250c50c49fb911e0b0441949438bf20b4c0dc415d8216025c0e780030ab214bc4fd8a4b12860572525caeb05a6286650c8881112a20e44358b01068e3f7a50cce99104e1c247ed888f10662194621887a93f7073c0f4810b0006025c2ac852f115622bc44688a910f20d1c5308943876a104424e49399fb237b20f4c5f903d9042e0e78003036a14bc04b84b705b63fc457585e102161c1c570882111561f7c52583b5093a01d40f9828f114222bc570870710421f7c5538dc50faa207c43c88ad11521c7430f895512ce07a460787b683e71c1c410876b03e509b644781d710c907ce136888c8217178426185ff03e60a1444688ab115e21e4580834710421f54454858314c20ed424e8083001a042c3fe41f3914e223445588af10f22c04410881f104e1d843b587df0eea1c2443183470cd20c0403c82e513ea27ec68e8aa7057204b401c81f301f9073e0e786ec8d5b2a7c38a429989ca34dc26f41cf8d5a250c14581cf15c222ac14c87290ee2223214cc097115612dc25082990a5e1c1c410881f104a05d63ea87c900223714454888d115a228464188a7195622bc691861f156605d45424299812e0a2c7db8519127224b41da8298927322a444688ab1a4622b41a68528853312dc0088e4b093e0224015811f05fa0a2414189610f0206cc14c444f89ba10fc28c844e839f1ab44a18097039e24e42978559011212741da815d0e522b84383882110461f7c3fa8ce911322864477415d95c21c1c4108825104e1f7c3e48709149625e40ae88bb11721f0445f415d95c237140ae88ab1a46171a0aec8e7112e2374475886d1076171c254815c949737142f089a18b8e22aa49cc49b1272268404484e509be00b469b4a35969a22fa294cdff1405073e3568943012e073c2944a1991e2215c30f8a9c92fb23bc66b88588e4b0ae415f88448a5337144ef85fd0d7a2b8415b82d5111a0d34294852f0e0e20843b587df11563c042e3897d03ad14a61a6849b00ea14a40eb8f8d056514a65708724839f0a0c35689430a52073a136c34d03ae218a12dcfe510e5075e15c82ae839f2b8404b82db1fe23714144800d143214bc2ac8f4b0e0e207c38e826d0c3a2a643668a35115a01cc5d883cf0c1202c427181e503ae073c17b825a84db0b6c382851b1262135c0398149128a09b473181d5016128d65708707103e1c7430388ac94330a24006849909361ebc1ca83c1010a00c428c893117561b34272826d05ee3c724afc1890b6d107e1a6841e8e0f1c1c78c870715463c924a1c09705160a2414186ad12be286425b8071146a15640a589291e96250c29787051262135c4a28343149e1d9e3b388aa946b3edc28c86b516ce38a41d584e50722392a50cc95f012e0a2c14482830d5a286429785571e96292c49884d7128a28d41a182dd0d7a1784527c70710421f7c5278a77153f3bcc4554a35812e1ab44af828305120a2c50c852f0aae28d4525c28b0512003414187050c3a194c06184e314fa0e545b3849d0bc201d45708a4f149629de478885b1fc623d2527c8991092376c44d4a4b9ade0d3441088230ed61fd41578a0f0572211251ac95f0026025c1458289050628647a5852f0d5a146428d89311756135c0398a6b03ea0bf46d880a906860adc03a8a4b0e0d1c1638286d307be24b250cc00d0932126c49c8391072a02145b384dd09ca146c55b81490d6e36c24afc09705160a0c2fc895f096e01c449489991f6e15640a589d10ca60cb466049d18b5e1b4c1d2892c9333146c49886531585257e2fc828b05122bac00682db00e224e42ac814b011212741c885af1287194c36786cd198124e624c849b072a1f1e4d084e48f5f126460f84dc8d5b1ab435f86ec8f4f28c44ff479f849a078237ac41507651ab64588289051600341f586ad12261b344b946ad991a3d9452245c1869a22322a4ca350f5e138a100c2011d05025e04b88a2891b286436c435980961b1a098cbd30de1025e09886e90dea025c09886e51ede16f445884fb08a2128c1ac886f11ce23c431585991a0a1eac3e2881f10261e9467a435989f60d6424688ea86b314ec27d8669021e280459a886c812f025c14183588a0b14ec793450387d2138a1acc1310dd2170409886e50a060d64450450391be23c447788f31dd61ab21acc1310dca17043cf886b11c6238447286210b16114437c8b470e4634cc1ad83590a92204c28185051e351e7e2cb8ae10a761b5c40f880f116213ec59a8e748b83228445580970516)) (q (ReplayFast.packedGroup 6 0x51425f86b7015915b6007846d0a2234a452886a487ff0a241d7c3eb124d069e2d9822b0b5d025e00786e3018e025c458837715ea372c36184e709bd04f615c8358812f003c37180c7027a025c1bb83af0686223457081a6875f031c145808b024a15ec26f4377925204e6015802d07fd025e00786e3027a031c04b8ae102720d0c44681a78db2207c40788b11ea2139c52c8b4a8273031c145808b024a15fc26f4097805a00ac3488377012e04e45288f7f004104f6007813d018e0a2c25f810b0026137c27282890a22390c141807316ce1adc058410b85b62baa04bc02d00561a441bb844b0b0214446948a511efd00ee4d88ea6801f003c374800f00761b9433b403b8076042c04b80030ab2155c297800f0dca15b474c82d715d617e441084b70ec200444a188a1075e05ac0ef81a702110ebe4b38863075e220441c856f861a344a085c00f0dd2042c49c800f0dca00ec2b78cb4821724e400786e50076000c297810b143321bc43a8d4b10d9042e7b785bd116213ec50c810b147e3c2249cc00f0dd2003c01d89391bca0b3c142828714ba3a247e68a510b520cc415480f518723a4a52ec097001e00ec00189391bca29841438285059e155c35e8493001a0fac3fe8df3074a16b419782a914ba3a4a530c2cf1fe23a247838fcc9273003c372803b000614bc04b82d715d617e425b801112863d2c13881e1032e093c12b86150c3a24e45308a77061a21944358bdd1e6d29de44288891da219a46a84a618d8a286640689771d9524e6479887510863e4474586ad857a12322b7c3eb0ade0c44533801d0036198231ecf210d850dce479885d033e37d2135cfb9117500ee007803b04d60dcc29786e90adb1d9c79388210fbe1ab222ac4b709310dee51d8a0286e7003c3748373012e3edc220826b007619dc17082890506063c2d88e8912650b8620b865c84d70dcc04b826b06f60b84494437b85160a241bd863d0ada0032135c37304d6025c2de89390a5e155c2ac828908a924e6135837305122862135c09706e60a24135837705160dec2ac8557001e24e4525c35d006124e604b8373051209ac1bb828b06f615642ab800f065200c40ff800d05fa0fac26b854886f7025c49c8fb686e71b94007403b8506025c00786e505ae00ec374837b0cee2bac2fc8289096e124c00881090312249c7a5835d1e960dcc13883a503c20ca4010824f01860bf24b3c87510861dc615e8a1e86f7025c00786e90ab2155c29786e511420a241bd84559ede00c40ff828b001a0fac48d861b0c3a198c79b88b086f7025c144800f05ae2bac2fc8455096e0ddc00883290212062401080c31e960d740ff82fc8077003c372803b0dbe025c16b8fb70dca2bac2fc8289096e00443b8835d06f606cc0f04771812e0a24220828b0ee20224664849f09ca003406183910a5a105c2d74771805a00ac0638379040a10246f0403b812e003c37282d71f6e1104144877112ce004450c85fb0075286604b87a31f6e0c44715892692cf025c144800f0dca1ba41458fb706ee24e629687c7818630e42724771812e0a2400786e505ae12dc3408aeb09361e8c041800d1f6e0c4471546df8dd219da0aec19f1091040e445889f15122172007c1030dc2003c001852f02ba2c12340c5fb1ff90dae27d836a85c30fac7a5868118ed09ce13988a8801f0a0c007427391563eec3b8400f801e0b84081400f911a228408186e1001e025c45884b70dbe237c43588e10b1609ca36fc1030dc2003c45884fb0dbe14bc3e3839e8dbf040c370800f012e22c425b8fb70932110460f84e50186008420b84130dbe371413988628dbf17dc2d7400f8206003c170c8a10dc2292c458888d05c2218a007c1030dc2003c45886df0a5e259c49c888f109a39744324967912a214c72e886a9273223427d89c10f8f207c4078a5910c51b7e04b84b71f6e126424d8441183e02146bf84e5018636e2007c283001d0c2e36386c51e2a18946e040519c961392007c30b020617ec370809700a23ff4007441f901e260a139c317069a0ae44c1880f0ebe1edc61286c6801f292c00788bb113220f44378c6511e5003e525800f111e22f441988c110ca27ec18b841e801f292c5278011020617ec0da80970902003c2738f1509f63edc339884310ea227c29785570ab21b5c1638272801f22c4007881f101e0dae482836b0f8e225a028c5fb0dc2025c7fe86df1142025c2fd8ffd0dc2292c52781b50902014429788b109f6003c40f8825101e1f244b340519496293c04b84811f6e139c458800f103e203c361861d0ada24a2007c00f111900ee0ca8108801f24e42c1800f10562964028803a927320ec632886c8f8f1b0c52c89050c4a21b2007c4fb10c622a40078c62873f3d0c78c86da84e720943e4881f101e20841a6839f04e624e42b5439f9066230443283170e0509ce3b5876109f6210c43a8031195e09cc50f819702d60772185c097020617ec7fe86e100220c2c1cf86df9176226478c883d10de2a5c479439f812e040c2fd8ffd0dc200441858a4b149e1b7c1cf881f104a1f243e3852f1431293e45084a9106128664078a1914951f1e35c87c6873f040c370809704d60e7c52547c78932126c60f87c684d709ac31d8e43183a3cb47a584e48dbf040c37080970bf63ff4008830b0dbe292e45b889511ca) (q (ReplayFast.packedGroup 6 0x17b42bd8bcf05c216c42d7815f082608146964bcf8d0e0a245a083c300192ec65d8800300a21b941dc8a6188820b845e78e0909ce22c453086c2979f17b42d78257072224a25d8c3b9000601443728b7b06220dda5bdc37714a2030c652860f09c90ee65bd83b89757238446588f71e2a39b25d2c8b105fe0c2c530c80d12ee11b645188a7115e346c456444f889e22f21dcc0510006137426f80c708da00c41dc8928889f23844658d0111ed0ee63728df1072a095c3b785ed1cfe195c79f4051800601441dc8ba5089e0a2c18887a317561fdc5304bab80060ee4227828b00a21e8c5d2831106ee2986144880b888200346cb8397081214b46528c550409113e00183b9174a014422785190402281414489291322365c4058a6104ad2e963eb8b8389be26461448d971c951a764f8864884ff22e446388dd1b8621b459a827e87730ee402880031706139c5d2844f1c122644458444f800600bc016851907660a2414589291cb60f0c34e844e974b1fdc100831097070ee45bdcb7b12512dfe7048fcf11612dee017802d0d3a13724c8c6c3101a25dc71c8f3c861f0c3c432437786ee326401842578bb6175c12b868e87730ee4376476f8bea06ac2ed459f8d1200c21dcc59f0402000c49482890a361464502805113220a0c039801307660ee4530839506f213940158db702921ad4054876e94c324c4100839709b2251425a43b98b3e0804001892900a226441418aad076a26fc1dc4a358cce22f24e8c66711590ee651a83b9112221244308897113a315c44d43b98772229a324c34d09190ee651a8eed0c9223346f583b88c933bb47f384510771167e2cf899100a2004c3eb800309be192414186b5018636dc35b8073015a1dbe3b789bf915a199c457476f946a223445388ad1dda22bc7f3845113861dbc5e788208403146449689310a36244c0fd8200877314ec1dc476f918e370c3b7883a8c93137426f89d11251167e2cf89470c921b4a4c8c0030bea014453084e70a3614641d9828905160a0c0068a45132224c41ca84d90bae25143474991800617d41bc839703560ed42ec8663111a26fc45088ad1dda16144518e39132126fe5bd886c877326fc1dc4b7b9172231c46e8dc3166a0ee25a3c61f115929de45c88c71b86193a522c913148929862fa87d706f6137426f89d1872a031c2bbc5db1996175a1bdc3c912a60032028c0030bda0dec144828b001a365c2ed85d700a22ab40d5843707d61a3a1bdc6ed000617b42bb857b005e0dec6684749886e10cc2eb457b8bb210ec2ed4577800617b42bb857b000617b428c8931034e0eac7138aac8af71f5c26f80c30ca616c42d789d11c4e377c2ed4577800617b41bdcac913321f5c0068df10caa27420fbca611bf9005e00f850d0e91000e00786eb001e005c2a680030dce0a0c00780170a9a000c371837b09661ebc27381f7116215b453b41f7801e005c2a680031a8a307c27280c909661ebc69481f70dc60dec144800d1236186c30e8663116215b42bd437b851215343718d45076a12cc3d78c1f09ce1444694857709ca03240068391034e17842fc8a1506f629da352c6a510852c1e0878cd710b52bd65bf8a609567162c3044aa98bce283a50ac8f311f2227c42e88f716fe28544034a9f91da23e444f885d15ba23da54bc3df08312a26479889f10ba3e443928a85833e123253bc733103e203c5834403919e230444f88751086025c34584a5062a0c4c3b4897b08063672530ce8d1131025e44f834d012d2976525890d10ce282c4154a4b912220bc505c45118fd1d1655486da88cf2264424886108ce226a37dc31710c51b0611581948a9334a46f8414580f620ba06fc8cb1122219c463894b119d025e46788c110ea1bec4214017801e1b9c00b403380162d9a00bc00f012e005c3758032812f003c375800f012e14bc2a4850f028a003c2a4850f1a52025c28884d50a5e165c2bb828301bd15de0fd8a510c31152604b852f0a92003c371814591620a0c2de89ff0502208440f8451101e218c3918c231132239c48788f081bf22c44ff8dd31496208441384051ac61b043b0876b0e1205141a68c73195e0ae468e815106e233840be80df0e89152600786e3012e14bc2bb80110a9222845708f2710421eb43ef8a0b12861d9c38a857d1e8e114477982e894173c9c40f880f116222846e98a4b1ac61b045058ac71e65292e7938707903e203c7424577801e1b8c04b85510a5e12fc2a4810b00261d9c45887070e2a223452582d50aed292e40f880f10c63c5c63988588a930a241d78548924b069c49285ae936330dc4564939803e102c4994097801e1bac04b428185022322352c83d1082043c41d465986be292a1f2cd290e91025e00786e3012e22c432c8e090ada0a0c1f2456d9e321d941a6856c8cb30a24145800d07d6339c28683b310121ff472d83cc8af71b6440f880f10c62434130c261113115b60878896812f003c04b8d2909ce15b437182830af617e40c485b10c3a22c46e586c28af71d9c57088b110c615ec3b28f251096188432c888c8af722c457083e50db2397c6e5862112090dee78c87651e4a0dec52443e595c21b6440f880f111a3a044584145913a226c6e58ac6812f0a2466c84df018613743eb8097001e023400683e507be37c422581a7050617e46038ab70026) (ReplayFast.packedGroup 6 0x252c470427f90ea342c44f4259924e17c412880090dce15d2128c439087a175a100c289000609441458259002e14bc1418403005615442ac80c702460034100868f0df631742f683b5072a09fc61d42018402266a37dc251002e096420185590aa2000c145800d00560a0c297868f04ae17641da8395035e30ec4cc827f89ce14644968c1903ca3bb479e827f1042207c3d6871d0c7e317c456463f919a37ac24444038006005c1458403001a00c437185611b2e248c62a86fb128a0bf4498863f12591bee001828b09ae136c38283970d531054354463f87be138a201c6e30ae90946144800304b2100c2f6863f04a218d40188311851600341f58c3b0622184c0d885d10ff91a2e1e289288c7f000c12c801704a2376431ac68903fe14361ff861a84a3005c00184030bda17d4141852f0fae143470a8dfd04a221cc4388861108a0d3456e42518fae094479e440388061bb22bac5611b2e15da25acde718751126363862b1bf9100e001828304b2005c26185630a9a15442bb8dd9075e12d4145800d07222d9c2d985af02d6187422484030a2312fc08544498a5e15cc575810b056e11221d7c68903fe0ebc30d44b58006096400b85510aee0a0c0188253051600341c88395049212d40c986571c12005c297850d0fae1b0c70a84e705fe138c11780c3004215d420c4249849a09242ec450d901a25dc79e4253849e094c2ec44b5802e195c70480030aa209640188577050606ac6b3824d04a60a2c0068391072a15c427180c305e615342b1852f098615cc2ba86bd0c6a0adc16d8021080608bc0b584499e7a208440f87610f5a203c7da8a5d121a219212cc017000600bc7918439087a175c2fa8cd080a30964006401780a21b9c00b43b390da231c345883a86f33f9c46642519c12207c407890d1119005e144801681bf28d445f4097878e351200bc0510dd6000c00b8051012e1b8c06f85ed0cae06c40fac90b1251037e02886e30006005c141802f005a130c2bd874909ba13942868d2901922adc00681f507860e5c0d785d70cc60e6427381970ac602344ad840300220ecc0c485b10c3a089c36181e310260adc3d2876b01be094434e889084a33d1c50640df93f222ca04bc3e90d0e3e7469484dc802f0144373801680e707ec31f8614802f0a2402886e3002e000c03985ed0cae17d414182590326003404b85491e7e0c9c01880c701bd07d66cb8d44812f01443718003002e096400680730bea17b414181930cae38242f080970fae037c06382fb006207d42738d290d8608bc40c825d0e1209443b28873113a216c15f8c6c84a31b0c40a87f513a21a620facdf109ba08bc1ca8f4c81bf096400685f50bda0a0c0c986e30cae139426f83951a5212d40fa825105f9025e02886e300060a0c00b85ed1c1217d42f082ff05e6251c27284e7079e1f5c36388150fea1fa44df80df0eca1a64708894d1e4901ce00b80510dc6000c12b828304b2365c006844907220e542888d2906f21394039880b034e1bac02886e30cae382400185d9049a198c69481f509ce0a0c2b184c3128208bc0b581931b6e256c00881e1056e025c20186c310261d8437d8fb48807227c1a68402812f025c3638d0710261d844c8c34d1f69256e16d8ef4928300ac4a0480b83ea00ac141824903562d9c32b8193128208ba3ebc89f069a2a7a00bc289002d037e06f87d710d9037e06f87d78db2207c72f880f07cb18ac36240df912e037c42a43778792175a00bc0510dc6000c00b83e510160a2c1bb800d0c8a0fac01886891011096606482590fad0146144805087fb0ff44604599803a2b8a1fec8e50946233a12ac895195e21aa06fcc730db1014600182550be2014434187490bae13941e18e1c80a309543708051000617c43e3835f023e031c1fe83430506398427284df05160f3c273800d072a175c4c08663061e255c06f8b590db2037c13f8821103e114439185991e81255e2f886a10b5d0ff600185f107fa000c40587c687730fa41dc4255851209523b1c5850cce181a1dcc68712ad0be6017802d06c9095602882550516394c00642599f1e281212ac2890772000c4ad85ed05f2014412c8255018e03244d385df1b2e26fc5bf4255800601444ad82f904b2139426f840907de0e5412a84b485f3000c2f683b900a21d8c06482f9001a339c188891a92b7014400187c71016095c06384e5072a24a2405c0c70ec51f1e2bb89a712b617623b1c3af09c90ee6028800305120ee212cc2590d1d181e3038f4f0db10ee614583b905ee137c272851b0ec600341ca84b504b2095612a85de8ec7291400643b9801a112417b851b09ca29141ca825680a3014414580030be20ee434185d707861d8a357cd0111451a1645988b71386223a207cdd511ca233c44f8cf309110ee637482890dc20a2c00185f10772003422482e1072a0de42728685018617642968249082e103c357444989ba137c0638577072a00321dcc28b06ee1f1c56b42e18dc2110400185f10bb6175c3428ccb040a031c1418ae505f90146001828b05c2014401683c70932127c25b808880a30a2400180510dca0b8414583b908921e8c4058b8288930a2c0018377062211221dcc28b0bda0a244c88d9709be2dec12b42e180060144372828b07722ec41708289000600343d1890b8786242a170c02f0882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e37186e5095e147c24e849900ea020c042852f03f207ca2e3c86b112a0d340eb41f98036244c0fc81b1155507e600d89130abe10d45f081f88a53139c65e451f803e178437186e5095e0ed460f8ba90fae32f455586cd0a3e3a0c6e28ae113421b5c36c834d112a14d4449451f803e2ea465e86cd183e0ed42f086e503f22b84146800b079610e44b180750a52371428f452990ee226c29488988a3f147c410876b0fbe171c78c81d710dd147e36b8a530a3d07e654081f90019318e2fa85f90bc21b8c37286e1095e318c65e8c4915561b341418c7112c612742978afd076a307c3098dc515c23192638cc63197a2a442fa84af18921adc0c38011050a0a0c5558aed0bf2178437186e50dc210440158121036632040ec83b51ee63714638452986a614a2638cae118ca147c48888210fbe171c46a853511bd319658289a190421f7c4d04c638bea17e462fcc5f0ef531065a98c40987b12ac28a8c3c8ef712bc3bd896298bf12bc62b8c59805a04844dc8c8098af0674044847b0012148c1d64c4988fa367c01e800912c63b6424e4c3980f6129c29847d7897a1f5a316c62d19f530be0af8b42985722e446984e911b92b1656288db11ca13a44604c25949e229a132c31704c9206e507881b1221308643e8da1112130763a483ee982707840ef827503291d36229845111851d2e0d5827103c11bce1978da7004114e6004808c876f249c00981a580d60b5425e8d79016100a60d2874b0e9a1bcc014845b0a720edc2444bed8bda15ec5f64c0f9d3a2c02603c64103da301c21d85d10d22307c7574c078c2618541ca8c1f1c8617bc2da8cb50fd9300e58289c71dc5300618b834d14b2085c638881897df1dac10b43bd82ce15ec2ec86890c1630ec018420394a216d40c68185077a080a28fc5150a3e21fc29a8880843f087c6c94be98aae124c12b4a2d912e28b44174bd3a00a0ab25e7c5ef122d2ec63188bee975b39a442f42ab868a0ae41554a2d9122226c49e85851459255e40787751f06255a2f5c5eb0bad2c96759862294d31ecc79c8be882cb05940d74623916e223c4328c411065015e615880f12f611445928a690dfa1cac157893d00fa015a133c2670c461a625d2c12f10612e660d4857a97072e0c4404b93860e36425c1c8e511c2225446e86251b412dfe1ca8d2e96f71ad45d64b598bea136a585c87b15cb30844604ae39732225a56dc8e111ba21ac5cc8852886710cc2724ab791da26bc4794aa980820032219c433072a0a624fcc9f911092a7e47b858511d929864388873158e21d252ec18d17251b5636a84de949719e43db4a4584ea2b6a51ac277030e078a518c013014d255e4ab887482e73e040b9896c941b060c2d84a058ca6008436982290b6127e6437830d11e5266e0238c9d1f522c2a062c0c5053125a63a48a7d0b5e152c4924901920200322d3c5a70361256e4468c051095255e4458e35113d252e1d38928928f145423f412d825a0dc24a2c3950bad250615e8d14846f22a44258b9910c504f618b813c80970c5c11b82b90095249e25e810a92471f6c55448fd829203bc4b4480b8bd233523cfc03119961e7a3ebc05f08f91cee25e8ccf00d20b547b884bd05aa23f40d886bc890f204c40787ad090e2c62388c01112851c168048d248c7f204c40c87610e1218fc12546fb9a2a21e2354c7270c351a2e77b88848c7f0c5c148463584a21d2427244db8d1232e225ac3c90aed11564ae8b67031e007c1d5440f90be21ec39d887688071d241ca857687fb000c35481b087730f1422a8a64875f292c44743118c3a16bc704430f8d12186a170ce1106dd09fe3b581d6839b0804374801704fe0b84144800304021b942a881cd0bda0c420e6c017040209fc09182e105120a0c08b81210ab21544001830f051600341f58c3b039a0e442d985af16ce29443bf82d7194a0dfc3068710839b1b942ed8aad072e0b5c1d28aeb065214b4260837f01ea0734053430f802e09fc2ac820105c21b942a8802d0a5e0ebc1da83c9072a30ec27384411456184c331830e875f09fc1708289124e0fac25a839686d728c436b430f9dda22c436b8821103e1eb4407863f1f2a29da170c2890006080400b827f02461b9408b85590aa200ac17085ed174a3064789821d04090b8600b827f0ab2000c49482010dca00b42a88257072a298461d427f84fe000c31a82e1077200c2170c003002e09fc170830f0c6a00c431a85f506b90c3e12885770d161582170c0030512153c1d78dd884ff08043728289000609fc2f686570362080400b830f05c224a21aec1af1e450b86004890b00620b846cb8560861f1bac10042e186ba31541cb84db07be378213fc2890006005c128828b04021bac2ba42018512080212cc3fd081d08060018017040217c412886e10a5e0a0c12c867d170e17641da819705c215442ac828b001a0fac61d86131dda139c30e827f061d0c2e1a6889e84ff0c2c410881f0ed6203c361827e86170c2c40786c31382227a185c769138209fc44a8d0111210b861d7803084b3000c10082830dc2005c12c802b0aa20a2c00682e1072a30ec2208ae5040a3062170c003002e080412c80c702461b842f882830aa2094429785d70bb60b84331819709c60f3c5c589570dae208440f876b101e1c7413f900306160dac6fe889510d6) (ReplayFast.packedGroup 6 0x2ecc7fe8011146a210c472889f11820b0409784f909fa051c36c8acf0cc6359c0cb8bcd055a1dac15a88f7196a0fac4a74147913e2084413876b0e122a1c0a38374856b1e1c410869b0db20c0c33a425993ca1b842f889790dce005c37482b5097a2b140e68ed108ae39ec12c8dd5076a0b9a22bc5f113ca25e415a84bd002e1b9c6e086e1158a07343748b13112a115c65a8ed1060e2b142738b7f1a7a1b14297881319ce1c8c2c28f1496ff18743128c8d11c12c4e4f286e10be225e415a84bd0dce2b140e68ed10dd22ecc75d801709ce13ec4478685060e14ec40f8745101e18745fe8f82856b0a0c15a4b0b9be22c4a2eecdd51616270215ac2b50dd21b9c4f288a7176617c44bc84a105a61b8437386e9002210bc2ee8835108620b44e184ed103e2dfc41b45dd8bba21f4607cb0b1385177616085dd119e19b4276878511862dfe4078775172517764e18a17046510be417889110ee14ec03d89cd10421dac3d6842f1aa50ad62f886e913ca0b4c4bc84a10a5e2dfc417889100f600441418bb3160a20843b587ad056a10be58c8197076a10bc2ee4b7f8a5e2704373855b0a5e1b8427380170dd2207c4078b7f1076210c141882d060e34f449b861d107e2ff66468cb496ff209c38488210ed60d341608b09050619b2585c8210ed62c224f2c4e700ae2c2c4f24b6f9196189461049e58be211ec23c828500c62792585c6e90dce015c45384af097a2c2c417884911220b0c03d853b05062c1443b88210ed62d22585c4af097a228c572c9c310421dac584883093cb2ff44f249e7872227924f1c7c312ee33da4d4ccf711491cc64d48cf680af17c402b89e71969168601c873085cf2e1c54f8b2c80af1b9c45388a30dd20b9c0e686e716421b844f1888d0dce2b1400b848f051e270c1a68821103e209c3d2876b0e1216846df88331076210c57b805708d5168641287c9103e203c41087ad0f4a1b9c5628017091e17c416a8eed0026122c244856b00ea0ed40938b87014e012445285a1118222e453a88bc93c70b9c0e686e10dce2b143748b21051e023c5f089e3113e224444983af04ff1eb4410827e93c7023c6df8cdc8c6f1f0c4bb89c085cf1b9c00b86e913c62ecc5b78de30dc239ec22b82e7011e0b0c572845109f61aec4484457918a114445b42e79cf6123c2618de308ae223c459868511720c1c15f845d0a76208440f88271a7a34ec607876b0eea1c2431286370a02360c07e82e688af39ec6f1845108ae13ec4488f7d1dce34ec15f88130a7e15043b5873093c71b9c00b85f10dd21b844518eed114e2ecc29d89ad1042207c3d6880f09120ed45c38f83153e2cb444549b78a7626b44b8864e8e9b150c327448f891e1d34459464d903e29322f5c76b104229322d0cc7b11610f762788e22854b1b6436b82a3811a150c451408d869a224a00bc285196616841e28cb30b420e4452a85f10b5e1a846b081af0056065c326861d0b661b841da83dd0dce1ba4046898f056e0b5415182a50aba052c2f5801717c222c45858d0518be204a2f5ceed0a4e03e40598c71119e23144488cf9118516862f885eb187a278a046c6e70be232cc1ee84c10d723bb437080090dd229542d789e3002619343508065050635840d7802b0aba0234053812716fe2b1459088a70ad616843e1448f8e9a26da1eec6e7196617c41ee86e90b2a0e9c01085af15da01ac70d86a1094212bc25e847f16422d0427383b505062c1441088250f5a1f245108489091e11645784a21906a2314510889098e322942a1845909121eac3d687b51042133c4e08c65913e13c44474c639842233a62fc76b16ba21e24f1c9e30bd51b2636d8821103e1eb440784890d92233a62cca4d10421dac1598d531d3d315e2aa84b3093530f6350891697c31b9c45349b98bf625e237dc6fb10c5261e3bd89b9005a067228fcd151d7a318213fc8130f722c042768459099e133436186c707f6035c19041f993820d3413f8820810707e4297896300ea147c77184e714f2012461681e9130e020a28fc51f102507e625781f9009211ec2738c02807b12bc01e8b1f88f611f420983ad00120e4458f808904f3048424c403d895e09e42978c8112c600f46cf806d0722382a13cc2790eba25dc25786bd05ae12c64e0888c84f309e425786bd05ae223213cc041095e1af415b804910c60a4c18b88b083f330b458288210ec2020c6c082788107092c1498317061a21da020c4af0dc6020c7fe897903f212c45f085230a2a12bc61e82510abe048424e83c5075a11f40208d9e987b12bc6408963078a01141d68d9e985b1e0c4bb87870ed62c145ba81e897c312c40418ffd095e25e465e8a7913420e441d6801d008201b2561cf3d10421dac60d82ad06a621da4d0c49d0932048462b47d7803a007c0368007032912c60418ffd095e1b8c0fc801112f21b9437084b107520e9c3eb8a791342258c24e8439158606240c08e9695870e9c0f885b11716194c32a8c3d00c2157c0068c2d005609f24d0ce9b033a06045cc81a9005607c43478b3a83f3020c7fe81f909621dec3eb8a7912bf31640ce47d795221b34561451f8ed607a2258c083197a2a44366895e83f3020c7fe84af12f212bc62f8c4881071b842fc85f518c612c43728083152232f453c806700be008420a83a3001a0a240f9ca8f0da5)) (q (ReplayFast.packedGroup 6 0x77c051897883a3359c0bf8395001606ac1418b1082ff05fc2fa85d682ff046c372833114a21bd430583971969047e08f813b059a1b942e58143005e1a1c658414396b200c208fc2cd0dca0cc4379840b055229442e58a2b023618740bf827103a6070c0e885d90bb615ec05380b10cc618340188ecd092a047c08c82fd02862b145908a350dae272474541c98bae07242ef417f859a0dfc0bf83430506299c6b6861b0cc61bac51acac51c4622c2198c01d00360cc40328daf0cc127566cb87d98bae396c12b465f8bb215ec34744db850a38ca19ac123150509ee01884031711046e1668285050e17d4006811b0dca09ec1d384150cbe1bcc03482a10fb109ee37285f502360b3452a865704f60cd420b847f00d20a8451b43358dca17d408d8a550cae197c16686f3004201a40088a348237046c150828500d6244c0348063059a00343ec833509b5264e30585d68fb3105426dc0210022275219ac4db003e102c65883970baa00440ef411b8bea136c08d87d902c30b342e58e730cc219f4658411b8bea0b342e5864112260cd454882a902fe0a0c143800d02c211fc1c886a90bb61a1c0e18ccb026e03e408d837e8fef02fc271448590be121439040ed93260fa42ab84dd01da1a1c3fb87fb1606244c5154bf99d2636f4271448592ee2454580848516912f360048d9e967332444b88c9281c305c40008c9b0522038459c49b3979a186a2bac89f111e31942298bf71abd152626e8c3b0ae615d20b9cd7d19d502362fc8aeb05a6218415b810b0dc6023444f8bfd1122152443b8bb302e6260a2a4c6e3113e2184417828b05121524006889317f20e4444785af0b6618740b58d5f1366287a5fecaeb05a617e4371889f011a042c41782b700f62ff41458289181a00345dd897f072207142d94bfd90c221dc0f4876902e7203c3af8172811b2bac16988610dc6227c085882f056e02345fe8bbb112201ec60685eb03d13036417828b05121524006889317f2278c252888e97fb351424e855508212fe61d38d9e8a930a24145800d039a142c5f9408d8d7e0a3c63385f512a60b6c2ed85d7105e1bb40cb866317f20ac42468c590ed60a2c410800d0dae14bc24c8891194202340e68549174e006c0364bf980ea127403d8890848b1b5c12286da97c317c42fa823e9783155404449f7912627dc4284b87875a11f25bfc8cb15ba213a5afcce30f852d5e2ad8e469627105423c4b0b88f211ec20a88fa95cb16a47774ab98c562ac2543cb47115129d655c88b89453190462345ef8bde176a503c22704f9279648986d293c7324c2a18b5693c305dc51447b188a61ec467b4265869a0ae4132494f803607ec191494d88f2230e26a8396869f36541a740db85a6036a3d4c2db0d771af42fd86ec8d37126424e855908211a3623e841314f10c8619088ce892f125c09085768697218c44684630ac620c47ed81cd114a114c274853506951a162358bf90dad09e614284111b2e09e227ec4af05aa069403484fd015a02c43728c0c885310a458e467b968235d42ed4675874e11fc3bf85b48cdb0a1c1428283001a0e9c1018bf28c6f12bc65e847b0ef6261c0ce8559093117765af88248a7b169c54544fd897a069439d8da5199e104c295445789722e9a217c01b0a55037614180dc85df33dc4464147987220ea06ec0db05a6015c16a82b70dce1ba445380dd028e005c2f886e90d860bbc30e8b870cfa32d41ca861281bb2ecc4068819101e25dc38489ad01ba20d45fd898281bb2ecc35f866d095e260a06dc6e111621ba444680dd10f217c406d81cf1062051c4ca88190e121b9c200cd25114d036e3738e3901b5037606d80dd039a2f8415ac535114909fe29a88da81b7036c4c789e101b6228c2f886e90dce051c4c786e101ba12840e78283111a20c433d868c81b71ba43738147131e128406e827f114e023c24082b51026203440b87a512ee1f245e08a01135a0914342853d0ad6281c06d834d18290ad637481470dc20a0c7bd427f890203744c786e70981037637388a71a0600442f8827f1a8e28d44c784af0dc2051c37386e901ba14bc5908dd51afa14ec4488bfb05821aec585887c81bb263c2578d0309421b840a386e70dd20ad406e832188ae210a06ec5f10dd2051c4c784a11a0612bc008827f051e13f42b5856909f2207c40786c70d8603742008321132a04bc141882c864310bc16f832089fb1ba43e1897709f30a0c58242b5912218dc510427f851e1ba43738147131e1b8468184af056a229c59084a1114a09fc44889e3144109fe5908ae508b2227c417827f0f510dde44a88390466220215ac98f095e340c2f886e1028e1b9c00b86e9056a0ddc331867d05062ecc36c881f104e203c3848edb09f2231c53a88ce89f30bbc7b684578bba227a1bbc28714f612bc00585d70bb20e441e18e1b06ee15841418e7086ef00ac0d742b5931e12bc2f882b5060725143a48376856b005c1e7898f1a061b8437386e90cc619f414184af1bee207c413871d0e123b6c458894d11ba225c41d8855131a220a12cc8c5119e13b446141478dce005c2f886e913ca0b4c4bc86e104b23ff42578ac5002207346a38ed1028e0ad46148f83170e0b9e1e28cb4856b2b14273852f09be392c1438d96828f1b9c4f282d30dc217c44bc8259095e2b140e68ed10dd2) (ReplayFast.packedGroup 6 0x30d41538a1e84571b8403c8aab097a004406486b50a2a059c36989471d26102c32d822b0d72089c0f189df0c3a0f3c3728f57050a1f645d9872913fa1d8c456416780f22aac25e80c9128e1ad437286e10d9e059c2db829f0a2a3a4c61a8a1f151e0a9e5b98f8682cf03cc11482a7067501e662680c90a2a1b845748dad095629e405986b50d72266c1d481671452290c03c4a298a2a36b40b380b315d21b4c2d682a900f3218c43c8ae100f1266e06485151b5a1b843938c3b133613720b3c515074e0ea45a18a0502ce0526060800c81931b9444688ad1f921b8c1418515019212bc25e8149128e1b5461a855d16e615846ae828b00da32a400d82fd0512081250fc06d19523ea20a4c0c90d6a12bc37185150dc20e646d680c3018e287c39384dd0a5e15742b08f1f0872175c0a440c98a2a1b8423c83991b5a030c50f80c90e4e137429781499e4e20843ea88a90c3e29cc45540c98a2a11e46d680c3143e031c37286e3029212ac1418c350192199c1448cd9001a14bc1c881610d6e17d400980af00ea07e44228b5310d9287e1d486531b091f6600689470fb20e545fc46498cd219224f5c5b910c221145ee8953869a2a124a1c5b905720d34544848d062e28440cf8d0709e2214249cc2c518011e56162890f062e1e54409477d8dd6229a130c261113d1d5677288f28e231e145b64435847e20b21a5c85311c230dc471429b91b214d438a423d907e08f441e4203914e0d2c450416983d61b8432081ed0bda05a400182030d6a1b8c14d8641183e28a43aa86128537126424e812115fa157c21a8612840705a40f686e105061ad46038499093a0a1c65b416983da17b432086e1095e05a465e8c4915da0a0c10141698bda0e9c3bd8045001a05a404486190c2a00ac5b841ed8c8207ac37181f10e2207b425786bd0536058c554892909562c420f6c6410b5e07c40f68e4305063112388c6410b5e07c41d383a5072607b41418acc83d7010445086e3114e1b940f585f91ffa00444a1834a892717e46d4441993e24014430440d8bf23ff438841eb808207ac145840d15920032206c1eb050601042fc86e3056a3ff4370800b078a175c3b78299171219041d2840d1272106214ccf1f0d1e00b453241eb8dca17e47fe80410dc207ac5a0876f12a600440f68bcf1e3e127c5408045001907ae37080410bf21b8c7fe83c512ba05ac0c58299078e296c0088497056e124c3be8fb503d6287c43141eb905607ac416477d90f2198c4f5875c8927223c432887b06022c943be8290853301042fc83c512ba062c564800d078e3ff437181970baa07143728aeb09262b64370828b008e0a647ed89fb03a22b0a1eac2871b2e35da1e9c3d507a5320e3ab884683a3074445a4c7f91aa114c45d4c7790a2114c42649a1893212744d08121033a11f2620cbb310fa231441a8867112231044e04c7196ee2292621c865111e22dc426887b106620043be8c4298bf138c26f843515020fba5efcbdf10d931661a98878946328c42604c099192150c46a44f789ee234a5a9c6ff10c5261644488d9119a150c627473d868e26145a9873c929f0b0c54249099d06253c21b89088bbb17746274ad995b22e225e7c2d303162f3c0f182271811311e35e84b30dd92b965728a509813062c6044c3d80164082614ccbf099930862748ba58ad62e944464c1583162f3c32986cf1ddd142632a8508981b2d9c33d84550786389a5fec2d5097e2e825fbc43d0ac106e62fc801103712b3630c901b0fda24b415a8acc971317b40f681f10c820a0c49685af0da6390c15a8c4496d717d47fe49258bda249258bc00b16852c462d785b120361fb448484370c292c0e1448af192962d9a019c57b0bb62d0c71380328cd72fdc361441d8bc619ac20e869687cb1b64683881f09e2203c46c83e511a52b7e434886110ce21942a184f11a9d2a0e578875b112529ee36c89c71f0128d63438ade87db185430d840b07d925e659589c08f63019c07b847a8a4f0f1c1288c80856b229c141897911420d2c45087b1039a149c370897905b612dc5758c67056a073445289ff08a6265e41088a91156160c39147b18506218c0e6897909ce22844538b211dda223445187b11149264e3348ca08f6333dc3d881f91042207c59a839b00fa1eb459446f18de220c24bcc1cd0dca149a3cfc5351aa11bce25c833108f62fcc74a41f7862e07da364c4ed17ee2ac22e5cb011101136e2c68b6a892f362c015879e892b0f1420ac4990aa60d7624e849709310cc66b98d88864b16c42d7818d132d0b36035852108f5046e143811a84f3199c41f41d386ba00c20b0c2510aed046e13c84da80df00bc3438ce480bb01742fa828503a601bc2058d6b132501be02e8285059a17d435e86eb023601bc20a8287001a0e5c1e284c080df017414281d30dd62d64372811b059a05840248ac50bea1af4250861d050e01bc00d866114aa0e6445084710f4a204c4528d5f1161074e2fa8b590dca046c0e68287001a09ec1f58c3b082e36340b041d18a6a22da0bfc535114d047e46e853511a50176372811b059a1874198805d05fe0cbc3bf8325081617d435e8ffd0dd61284533848f16422b1408f86630bae0ed43648e8b0d8a20344bb8b16823f2b144588b2106d5017608f805d14f6047c150817f023e0b340e885d10baa))) (q (q (ReplayFast.packedGroup 6 0x12dc0428c968407293440f880f1f060932075c08900f20b6c001809701bf12fc6334097808e1bb2044c07900062dac02386e90dd607344588abd1c1202242c288f513a22eaa044c8a1114634d42288bd511022cac488407980f21ba40e68215176601e40238011012e097404482b70dce39547c188190e12092c636888c812f004404b81cd042a000c03c85f5008e07840ee82b702d61b9c72a8f83102618fc3b08fb4812f073410a8bb300f2011c04b4089839a000c10a8bb300f217d4023808903be025e0cb86e71caa3e0c40988190ed61c245e9824a811301e400181c30d4e359a03cc079008e382410a81cd1162022406f809701d6210206fc88f10f6037c1a38a7a81d709e44168d49105d025e029888d058e1bea044c86117b6352442f40798112000c2fa82d700f21bac1508097146e00240038215039a011c0ca801f003611041f78a66812f01e416b8089000e085400185f5008e155c1e380971c9600440f18fa7032901e616b8089000e085400185f5039a011c13886eb00f203ac00888b100622f146098557093e392c0cb807509be139c1b388130ed6354c43c40eb8ab2031203ccdbf00f2080c54f80eb1085080e1018f62818b002401680c48113073400182491ace065c10a8047011223dc42188f91d1621d433386ac81130734044800305320a840238e09042a08243758bb314f608aa104c215008e382432b80030bea022406482990542002c1248d67039a06ac69f8209045e00445ed830303c609743758bb3176a24344f88c8518d90c0e5ed816b054e1bac5da42a7921a0c5c4f88a38845f073402382d7038a072c19e8bb3045e34a427080b318c6103c53d8da317b50926001808905320a840e68215008e38242fa8663054e06ac124801103c2077415b82d702d62ecc5268821103e1d843b5880f1f6a39ac70a890d17590a9e00185f50192073469f868f005a242c6f38e168533002c2fa8d9702ce1dbc14c42a1808e000c70482150bea07346df82a1076a22c422782039b7e080c03c42a19b7e38242eb866300f22eac101824d953e2d1446042039c122af42c28eb704060c344358d3510cd080e416888110be3b446f181308113000c2fa800d173206a42ec868f0056080c12684b30112268a126c0030bea00345cc837a8457103c43e4203800617d45cc81a90bb21a3c12682150022078416b8202842b000c2fa80db198a0a1c10a822b17d21302115c003050e32d40058215198a036c2fa80470f462754260421585a6000c66285f501b615cc2bc80111a8e003426e80c987be0322075cdd501d5081e1a98303115d01e6704820700f2373a103ce99103e203c70a8a9f108603ae73d8a13119d01e66ea86c5101a25dc03c853b17aa24444404079919621f475d866713dd011e03c80eb126208541038337008e061c16982a9050e3632065c28507a9011e3708079008e1b940e682a6808f03ac28c851b12621b8403c8003039a17b432a85af141a011c1288257072227a2023c0470722032c12b4047983a003402384e4840f1b94075850f040e085637280eb1262100c03c8003050a0a1c65a82a11bce085425b8d971186126210ac6e100f2000c075893108060a8428781cd042a08aa150c5ed0a11085603c80eb1262100c19b81cd0a361b840018cb509ce143c205821505520a840658eed176617d460a8257076a22844518451136e22b4440833b11b90a8677680490dc214bc2ae8f1f08aa17d42eb83b50542228222ac55d1e3e14bc776804919a222842ef83b505431a544514215880603ac49882870816143c28d81870542004c5f884b714da102c075850f0a321b8403c8003039a1ad40648d2f042a13940888a30880703ac28786e100f2000c2dc81cd1bca06d45b585f5133222b422a8889080623aa22ac86310f22ecc4468c6910421dac657881f0eea1d8445083011df23474172833b041d102e075850f00f2073416d82d51bc907ce24d8a6b015103ae37180eb00f2000c0e681f316d6102c2f681cf150210de4ae816308a9102e03c81cd01d607cc37286e100062dac15341f380f23d1403c81cd10f21b8403c81f3039a1b9445688a906772ecc201858516560cea0f9c0eb00f2000c20586e505b6073460a8ac9051a011c27181f318bd102e37280eb0dc201e400181cd045617b443c875705aa30f45d08d77050e32d41ca83c30a9108ae5d9822b110e2224441887715ba211a115c8a9176608ac201c8f51b9e37ac2c28b2c867731a4747430398d222b2153c8af176608ae44688a9115a2b7442540eb81d608ac0048cb484571b8c372820780f2080a0f9c40b03e503ae03c8003040e03ac115800b0bda058c4ae422b8bda003461d84dd02c209441e286e30ac103ae370820704562a6436980eb09c508ae1038079039a299a103c6e100f2000c11580c907be081c36981cd0dca32d4547422b840e01e400185ed0bea1b8c372822b144a0f7c65a42078dc201e4001840b019217d42f6865b15321b8c35b82070dca08ae03c81cd1fba3f6c62140c98192251460e4167878a175a064c4370d1e3ecc015840280f31b8428a80c90dc601e45558cbd128e12f435a8e93079e059c369861d0456194c32a806b1dbe14bc2ae8f1f06062b84793881f0e3a22b46ac88aa845714540648079128e3a4c0b386d308162aac25e86e10456) (ReplayFast.packedGroup 6 0x3d2c62a830e80b7065402d8645018605cc6be807114a217b403783bd051a03040308e7d08f636d409f856080b7016c0ca86410c7601c4061861d0bda03b405f8e450eae39e411c8ed110be3414254805310261e943b0847117a21dc205fc61d0c82030c038863b032a016c32285ed00de29445ac8031017e03ac2608ac90ab23cac27284df12ba003430584e701e205ac0228d67024a065c1a18277118221d44218967057a262213bc6c310261dac1568831057a218a075c0eb18cd03b6440886b11ca20e445b80531281016e02d807101863792037c3e90d0e26cc2bd405b832a190431d80710186191432185970be6218c02d88e5118203b416d8ac90d7a37544678b5900de00c47458a81027e1b6c2738b34827f294405f87f709be182c5528b4080df0fa4037405b8c3a190406180710c763d8432186450be6294413b80ed05b62b24376813f04f214bc795895d168600340e3805b008a029a13cc80d12ee172a13bc8a109f6187432080c300e218ec7b088170f92204c3d2859701da3bb44518d0104862cbc69a41958c7622bc5288195000612f413841958006190403880c30c8a18746be8279032a3d2c625419584ee221447989f91ba2065213bc277116109e63228d7d0c8201c431b855d116219140618d7d09be02cc30e8279110a21bc1a98da284f3030c30e827790f219a4488881f101e34344314239886a20aa0b9c3eb074e05ca038c6451a52294403880070012030426f8ec10de615342a880030bda12d2038c6451a5201c40068ce707d634fc37980030bda094c187407184720a1403842398c8a34a432188fb08ae000c2f683bc80e319146948a5109c6137c76082390c1614bc2a6803104ee000c25d807108ad09de00581ad17d901c602486451a523b0406186410c7618740388a8b1c4e2d0437588631d962ecc20c88210a3e1dac73540c3839a294406186451afa09d61ff84e284e3019c28b847a8227004c10b8112849b1c9c126425189da1e7a126c2631946184a125c583057617944f0424997de32ba123c2bf048d064619c8190848f05dc106422f82ee2f22112cc0d16b600ca10bc2d5096e333c27e857f1465082625b82d90d7a2e84372820905160a244948d9707722f1c4a68c5503620d3c32b42158ca20a42106c217062e2b4a0f6c1ed008d0806100852712520f141ae420394b2099427386268287002c1e2867a81db12dc0858003041207240768142830701040b0406d8f1a1e3c3a9871b0dde0064106853708c230fa031c0030d7a011c29e85f70dda2bac03180030b4e11e427385f70bc2011c03688e311be23944708f05048d01b600185a708f211f457688ad0bee2b8402480031afa139c2d385e1169e162c10182150fc205ac3f68229044a060c41185051e4e1b64297834302de0a2c17e8f1300da003426c809b072e258c1da886712d6213a10ac5f715c2169c2f0800304061f8441185051e4e1b64297834302de0a2c193806d0b6a089c789809b12c6228a101cae10006011c7288a03076a080c38a86210c79080e297853b190215f2031c0030d7a169c23e85f70bc2018c141828502de0034297894d1d320ed441087df115a280c5a741f7839217f20f0c06917e1077e37381c8839712bc4dc40c99546032450141c9808e01e433b41c38ada07dc3a24161895e1af4075c2d70dd9032629783b5190101e603c80470bea022406f84b9002203ac06d82d31a8e195c376874b02c203240f1419586a61d12064c287030e35f400680c9032a11fc1c884dd1e3e07220cacd7d00d611d4010890b089a2a5a0b0c27506fa35f432f81c3055232d40648bf881d701e406f84af0bea022400880eb05ae05840cb86e910c6065415e8830832b12bc25c8831032a0ac403d88a2832b1dac410846c82c32c5c60940eb80f2022406f8011097212bc02380eb0d7217d40ca86ec81d7037c03c8089032e12e425780eb008e12bc25c8321094210640b081cb113620bc44a88910a7601ec24382b10c521dac4108a94839712e4257804718361da43b5880f10420c5c36289c1069a08843128dc2832b07840ef8b1704ee06520b0c4af09721a744178895112201ec5008a17056104761a6886081d721844158867181e21aa06fc0df0cc601e42fa8c6705ae3314044804702c222c4376868312a203ac08e85db042a2d0a08ec1cb0a5e0474517820309ce36b423c422b92ee1b5a101c6c7120a350c6fe41cb8352072c062c0c509ca38a46cf41cb818e080a0b0c0df00f217d4662808908ae2a2c2858c351d42138412885510a9a389c0b040df8bea01e40758cb901bd03ae66280890bea00f206fc0790bea319c16b8047198a022406f88b10dda0adc2ec85d70352072c075802d079208567138bcc81d700c4128874907860034549828b0c3a328c718847d09ce0124771851f101a2f7c242886681bf115c545850b186a1c9c69f84e0811312f416d8c6680f3000c07580790356359a03cc1cd000617d403c8089045600c406f809701b603ac02389d30bae18d477683b50166085206fc2db01bd08ae03c82db0006037c0018079041202242fa81cd008e025c06d82030a5e2c1440f880f1f062a7c4458e7b165908565d98b8312ae1eac40f8a77160a26b45b78dd4840700b40628a81120103ae044807900060734023866301d61b9c4a882030413)) (q (ReplayFast.packedGroup 6 0x3437586e30d7a22bc7fe81ad066e0b1a1f7cadd10e10f661a6841f12190cde13c8a19081618ac44b88550606239a13cc495125106b615b88af10f22ecc722841f1f0218ac778400d915e12cc08583370dd61b8c35e82b704f2105424a83c707b2003427385711ae6126c03a8085046a00c450681ad0c3a0a2452d8bb30cc6218c1f78e23113d0fbe43c83ef178621721f7cbb307de21e2006c6e309661af424a82b70dd6042c53c804900ce00341988a0d0c3a0a244318bb310f2147c44f885d07df30b45a843d9866e12cc457810b04f2125421b427f81e60bf213cc4b30d7a0adc37186eb04fe09e42a687af0a16000a13ccb0304f2187464783fe866f12cc0858013115e1b8c37586b707ba01d419b422384460bf219bc3d90bc217b4206859709660cdc20583ef14e2139c5f98928881b2184437872513d50f662f6840b0b2e0f64201440b86162a22201c86110de2114392819f0c910f6600185e108060cde5dd8b791092067c15d82b107b21db429787e1066e3512201c34d14de0a1c18180ea87ff28546b1862110b223bc181889a87df21e4722823f1cd23bf21eec9cf093509fe13f887887b327fc410876b05620abc1a6815d1e3109fe11f827e87ab18ac67643c991aa22ec44c83bd89e226521dcd0250f6d0a9e1538a3e876f13b422c86c90c0634ca1bec7d3101e167436183990a510b1e454884b111a0b1c43141f3846a07ca1bdccdf0d8d00f62fd81cb0d0200f21b3ca171399010e79888a8800f010c08c80068087010c08c80cc869f022408943258b620c940c6818503290cf625e8d08867727cc49a8992866f0ed42e643038cd20c0a041c4af0dc21a044dc86e908321b9c041432f897a1af2187c73b00050c0e1628952858f200c48642c394a20c92153cbe71d910a860908d94809f2e7402742498572092214cc28f054d0a362c1841c84f7002c13d428b8a76346202ac58300a9036e00589e6819f002c249405d81b6017202fc5e30c5d015e06d8056801b017c006403f807e0032004c009019d033600480cc811700240454007800e0332143c85109e2213205fcc651125023602d86410c76187404980c1011a0a6445888af0dd62b7c05f8669050e2434406897713950a1e449889118ca150c6a8408d8c8222c4320805b0182023414380930c76187456285f91ffa1b0c40987a51142309441888a518f6014c5ee818384a221aa046c2870bf212cc06086410c761bac62382b700b63ff404986430c3a060c2d9816b051a0234145428d91820c2c4b3875f13050236153808c85170474146418389660eac00483911a8a2f0424e40c1850e17e40498a510c7603047fe84af18921dec0c18521095a261c0ce85551901030614389270126016c320863b0c3a0a2c37580c0853322c44578b21114e2294558880d12ee28f4455428b914e1904458805b0c76187414588ae818322c414c8867119a22441a680c085330a642a18a8310d10a6638389fe851b21a45ee83dd10c90a1e31d82870dd6016c320861d116222bc453828b915622943348250850f190430e863b00b6024c13c85c115120a1c5dd889910c2212415d8a84850f22bc39280c104ff27ac43740c1921a1d6c18b880d00ea1d144bb852f0db2258c0604279915e170454482790e4a09fc5ee866910ae03ac600427f84f21c9471180eb128627aa13ccbbb11263194711427790ae22646028884838323242f3884e8373283c4464045808a022a0cac5210de505ce1a28d8e827f2bdc41782c31091040e4ad887881db230445a887b1066223c6c788b6817f23cc44c88bb1b6630246a740938506190402d8a510c8618ec30e809300d602fc167832f1ce60aa41db85ad08fe2bb42738521095e2c8407689c91d9502fe049805b14a2190431d80bf0dd9030e478888511aa215c41e889911be09a439e40bf80d6148405f84ad111a22ac5d98e2110421b6433489848127190402d863b0c3a024c37680bf018601ba05fc2d3037212fc5754093850a0a1c00683810c82016c31d8597059e024c47c888b11e6230446d866908a602fc35e86eb0942244456288e51042207c412827f0f4a1c8c3da87c9099e13342b4846b08d2163c01b83f5166502fe321832f059e190431d85f915ca03b2049c643065e0b3c320805b0c76187404985e10bf216a457282a900921bac56286c31026212c3ef87a5158a1b0c40689771d960744612846b18f61ac40814093865e0b3c35e86eb09422b143618813101a25dc05f8ecb081a12dc09f876700920aa40b581730382024c0ca8751047314d446a41c190a614d44284195833e024a0b9c8390a6a20da049c76b0e9e0b0c0e08093056104fe56286c3101a25dc40987df0f4a3b2c0e8876708d631ec3588c77020731fc46c8669143903b6479885d10863a2c7c8894e81871d9c5d988a1018613c46d988d910a221fc4498669103503ae6d988ba81871b0c711881310322eec3b5870907b219a44428d1110ad03063348c08817f2b14590848f017e3b2c6778fc4817f380c56289c880df23cc0818a170ea9018671f8e0280b71914061807100b6018405f800e80c3016c03880c30c8a294431d80610bda02fc143806f018201741678ba1050a00341f58f2b0a9213040098af90ac2045c07a80a68183190431d80710dd902fe0b98cb480c332d41f58f2b078a) (q (ReplayFast.packedGroup 6 0x644078a590eea0d1c4dd80d9121a10147648c270ebe0c3407082b712da166c38781531495038662788270e1220843d6876b101e243430e8775068e3b240f280230032165c0218027061a24dc52c89bb01b2101461383690ebe0b7c35e832f09420ae41bb8b0917ea03840de80fc804f203c186846318f231f401381b30005009e37388d08033008c349880f14b21dd41a389bb01b22434202861d184e1d7c18686bf057225b4149871702d61fac31c85ff00862e4400c846308ca000c37c80ea8033203c48680230d261dd41a38c2714b210144dd80d90ebe0ae438b87eb0c7225b476486010e8e054c0be81b500321efc4078a590eea0d1c4dd80d9121a101400a87b70ac613242834023901e29643ba83471376036448684051d92309c3af830d058a00dc38b870f0e8e1d6439a88af121e34740a9817d14b203641a388af1e2e2d440138783004619c44bb80bb098e1b72162c293052e0b140a988af0e2e243c1f7443589921eda210c049052e05ac10c441d88ee11cc02c440f99b22e2c271440b888614cc2b44149829208621ffcc3b0ac213721f7c74702f90f9628580c71ea1087e114842082c7086410f83e502c62aa425586ec87cb12bc1f241498302062401081491cf90f9625e80110432406c1f183e90dda1ae435a85151eaa25bc50286d30aba058c48e801b0c2a063c3318497032e10645d9848c87bb34ac4e38b0487b70a0427b8c090a86043c46d439b8c561b0c406897710261e9436b86db048a19bc08389070f320f741fb839b07b50f76405846f006e2f621e8c8d90a6a238a1e5c7e511650f2623d847900ce244c495435580d201620c2c4af1902127409081848497092c3ee434b90de219c434811d108a324450b893a82db0d340b68f16866f0d2c46f41c1838215f218ec6211561057e2d9815f16cd0c6e16c832e860b0ed434d42c985b23fc20b3c1671969040e40c870902050b063d089bd19250a1e7ac885a84f333f4450426f915e2294456884b1152228c5438863045f1164117426191a2214c47088dd10d6116418d422f8b0a08ba0f0c89309da227a0d2c2d5097a06940f0424791323c6412342358966351424e85551bf5050e2f68142844317b42d741dd895e12cc5c641bf996a032c1f583c507fa0e5a0d9c67d0c2906b6333864a80b311f41d38cb4800b06b4154400180b2000400241ad8cea32d20c6c4ed0639061e0c481dc820301bc2598101030e15c428e852112c632041648ba908f9061e08086e30dd601bc0088cbd095a012461a818707220eb400e801f0fae166468b8e9b12c61dec62b852f178a06342fa8b590356106470481dd19161e0417e88791e7a208440f8761101e3e0443a8b69113d06360c38101197a0e444948e2e830f01bc25684b31a8a12742aa819c830b06746fd8b86820312cc03781011a8a12742aa8571033a12b2080c6e3020219da0aecaf506fa207a080c4b30202125465a4101896601bc0808d9b08fa11e4545851d1ad612cc4b180751ae61b8c35b86eb002206fc016802b05ce17f435283cb0506061c0058879036607640ae8691140e1e0430b415d95c2098416085eb169104061c88cb480df12cc0d682d500de333c6d280690afe15c428e8db117523202037c1ad039e178425986e305aa1bac45781010b2e042c5fe8fd10026000c1418879176601bc101808d07ba08840c2818d0b5608d401083e1072e0ed40ae86630cd22edc30b8857060e0794761415d80de2934410881f104e1f7c407870907921734137830702b909be68382871a2202fa110c8af0dd606b425986e30202042c5fe8003050601bc0e785e1040602342da8cb51c86240c1c88eaf1a8a154c348420395c2080c14380bf01d609a411084f11bd2284445e834d14be188426286068443235c76b87db16c5080e1018f19069a3c9478285c884072b843998e23104218843b5889b11de120c42c4101835a0a0c080810d8dc619da080c1ad039e0b54375888d0bea004c08082bf109504062fa88790dc622bc25981011c2223b458e810d0f0d0406080826910ba0f54409810d8ed6080a080cbb3011e12042b1810d060a080c3b5878710420dd44cf835502020f42101cb4900ea0f72086c36f0f0e1e143c1876b0eea25dc5a48a9b021a080c48841ad8dc606b2101c99f0b4106b600681ad0dd609bc2fa8a190966098415c834d13061bac00681ad04de17d41308279069a286415c85e1115e12cc40782031a8a126c1da8c1f00ea02140eb876d0ed61f844108c6904420a2411a83c1006207fc757861b0c3a198c4868ab68407098440788af096614bc4ff88210ed60cdc48788e714b2038c101826508ca16f219bc7df0ed6098447688f30f820ed424e80750616075a13cc8b1001a06b4375826f0bea28642598ee1115e2ecc13082b907b2260c315880f11ce080c77f800307ca22e2137ce2f035a00342fe84b3002622bc13c833707ba021444684b30e4a0d341378e0907b20fbc436426f925236541e2826f0bbe14bc0cb8a1a866f12cc00681ad0bfa09e419b8e09058d0fbe1f78844866f0adc259892905120f1424c849d0a5e15342aa81d3013a365462a8c990c36177c30e86a9079e065c6bd8a1b0aea224a13cc875113e24a41e28499093a14bc03a81f8835b003425986eb0dc61af47fe81ad066e09e478543378966) (ReplayFast.packedGroup 6 0xf964998355897a0d521efc4a71b910f3625581a686e730642af435f80d22a4436882d08667007c217421980b60862168c2d11b4d085e10b84af02350c9e343861a864301044c586e505b90c2e4638b7f1121088e0178cd10af5051e0a388d2843b21842278866834f20e4462807b0b8d061e0c385e91009061e42d85e511e104ee41888a7111a303c451400580d20b440c5800481bf270442440c799ee285c60d40c5844e061a054c06701f102963318615137d012e14180c5008e031405289290016069c1f280c7005604e4025852f022e048406f813b103e203c054840f08f102a627384230642087423b80a901560b6c009413b82760e7a06fc92900160314063802b009604e429780a507ca069c01684bd0642037c61d84e708e6108c1cb880d079a25dc09dc0791e7a1b5c0d785f112fd037e0628929005a135453e847f0446006c684404b8056031c0628139014a0f940d38929001600b426f84e50866139c28b8a7d027608740218423101a012c25e814d024a0d0c7118e490cc626fc2f885d68097108c4068977008611f402480df089211944e1804b10d5037e1cf8f3d01be17c46bb421d9baa21d4190830b113e23b436d82b9097a208423e876100920a543d483328277022c25e809f065e1aec2f086ed131e11346ea837282733d2c2198c80818b24a409c83eb187635f40fd8e83045a3062052c9290016069c06382830912029426f84330a2a087409d80c50dd21ad40e48d770ced08761af8283018e029426f85131bc239f410e8489005a139453e83271252002c092837f013e1ae4062409f813e027423e40a589120d7c14189290016031c08b84b51876103c1ef847f08f2088c1948de10036087468480a506fd12d6244811706be031c01581a70a2a35f428983271bc208741bf84b505ae334225ac11700561b7c78986e90cbd12261af8929018e0fac61d8d711afa07ec6f0442380861b0a111c00b005635f41028c3b08fe30641ef892d01e60ca41a041a7818e00ac14481a71afa39f461d894b08fe24a41ef83eb004208140798c18834f252c14480c708460a0c0d385f9037616d4116822288470f94063834302460d7c1b184df034e139c28a85ed0bee17e47548f9f142a392440685a487131ed44078ac514921b0c36384cf099a18cc31880d70712108c5b0440b964227fc41087ad091e228c39188250f9222bc77688a1114e122445284e90816218c41087a5164e2cd2256c48b0b8e128c447834d04d912ae22188a2825b0c5409644a990ce1164434401980322322249cf0310f1121e47586e111d912161a6807b19e22ce443444718906212a236c8e7112e2154181886c848f091c473446b833e212a232c8cf04ca219a22ac857021e21521edc2810a860f6c46c444f981e20aa226c0430d8610d44068977073e374429d8d388893225429d8890888720c4607888c886f139c210443590ce213c4488939119d108643188b1109624e4446440790da225c42a893911d9091e4378857048e23ca202c17712d50fbe51a859e8767001c24e439b89e2114c315866b0d8620344bb878b14120e6c267401785aa2ff400b8c150dd90dde45984e911890b065f2807d05810b166b58808817f175c7cd8d551011008e15080bf121e008a150c4490d850a5e15281cd149907c64b086c10c2907862d9839112b906f655c88a8832b0f1411a418983e2142432085af2036101c7218a91144906061e285df09320a8424e416187d632347418d28829335f41ff40eb8b5e16c41d481810312065401040e18302062437940d980ae1bb2013c3eb187609ea011c8b909e2234a00cc583118d005616b8aea8003038400080190dd22232000c80f00023a8c4574001901e1afc686861d061a1b1c011801905be000444a889d112e07845638163113500064538001101e0c3435f86c709ce343430e80230ebe0b7c4ba85bf002a17e40b088a5084211fc1d483a7004e05242d88afb0aba159a013c023101e0c3436384e712ea22943af8d0d0c3a108423f8775153602cc6d640018d7e008c147802700020d4c5f08015063605841d98367118d00064578023061a1d7c4078d0d0c3a17b42d8816b05220a5c3638501080a118c3ba8ac70ef2204437e87530e560af40004027901e343430e875f061a23742f685b1063605ac41c82bd0521008e407830d05be009c00180d901c2008c0758c7911ba1ba44718ac71a1a238430e81b38442407410c40eb81c203644078ea30dd21afc7748a3e8047038406c8027101e22dc0758ea3004503ae407830d1a1a187400182df117208842f685b10dd2407472740e18dd6036600c888c804f0064407802711261bac35f8ac5147d009e450880f061a31f2011c6e9117d00663ba880f121a0d1c52c861d1d9226ec0f280230032165c02180270366036445d80030b0610d445a40d9901e2964486861d0eea0d1c76481e5004600642cb8043004e1d7c40089bb01b21014613828f05be038426180eb0f7a158c64140eb868e1dd440780e1172614bc52c84e700460da43af830d051e17ec62788270e1203f425c80ea81fb1af423d82b7157503ae25e893e81c3203c52c890d0c3a1dd41a38ec903ca008c00c8597008606cc4dd836901c2165c3af828f05be27dc34584c91645038601182df01061b9c01185fb101e296435f8b2104b2))))) (q (q (q (ReplayFast.packedGroup 6 0x6f2067c663032e359a051c6e7001d021e40784b3020e2232029c00f040e229427882450dce01bc37588af0832021c0518235101a25dc39980530239028e0438245001e12cc373806f0dd6106410388a509e2028c7718bb3083d021e007824509661b9c23182030dd622bc57580cf0bf201bc10388a5092a10540e281e10cc617540b5824f07de021c62b424f89e2118c11a880d12ee204c3b0841913221b6211aca491209080e122800f09661b9c03782030dd60b745d04203801e091435f8463040e1b9c037849301461d9c45786eb0405028e373808d1252028c11a4245801e1b9c10388a50542091412742a1801e1bac28881bc848b0a84177820708c6089412242ef840e229427886bf001e128435e86eb037a0b2616d84208543081c45284f1001e1afc2fc86eb0841093e45284f10d7e003c3758434848b22bc00988a509e21afc0078863115619a419d89e31062108403a89d880a720c42788053111a0c5c1ac42258bda0892103c00f0dce081a0e2c5ed16762d040e281e0840f118c0e6800f0dd63b8443c805b137e193435f880f000229820dec4c3037a2184433882b094a12120dec1bd106a20bc1a68c6e837b13c4029813d0e1622420d9c1f10c26281c0f14147918e213c3ca889081bf13c4150880d12ee1afc21a84070a860e6c06f4107869a0ae44c140d9915626c442540d5828e231a027c7f5037100ee4ef826e801f118c45380d5114a073443c800309f6003c02b87570dd2300c7718ee106a638e4409880d1032341c34087610ee61c2420c804f1a4d003e231803b114e0354452805b039a21e400185ed09f61afc4df800f06220d4c711400f88c600ec45380d5114a016c4df81cd10f213ec00789ed1ced003e45380d91c7214bc231803b01aa229402d89bf000617b435f8969039a21e40078c3d028619ec1d589e9078e0fcc2708ea5006208c448885410a7e13ec40f880f0d861b1c3e5821b12410366231803b114e0354452805b137e000c2f681cd10f2036435f84fb020e3a641b5881f061a203c73a800f0195016e00181cd00b5041e27d8b01103e33bc4078ad10d8503662508eed149e042c0e7875681ab00ec45386bf08c613ec22980d501b217b467781071dda093c52740d9914e13ec06a881f101e1b0c29a84530f6a13341fd86c70436133c06b803b0b2e036408380d510421f7c3d2881f114e14d422984c300761afc23184fb08d21284527810b115622bc42587670cd20e24608410781aa20843d2881f08a600ec45384fb08c61afc2fb810708d212847768a4f02160b240e78420820f13ec40786c30a6a114c3da84cd07f61b1c10d84cf01ae165c06cc38517790356453853501aa1b5c0de82ee81ab229c01d80d908a6165c23184fb0bda035430e8221073211a47768a4f05920bba06ac535048a1b5c36d845309f62ac4364880d084a1e2c26781070e36241c3c68737160200dc237838507ee0e8201bc03701aa02e206cc53508a613ec3d087a50f16204c36186c70436133c06b84cd07f61b6c36b8245020e1094490403b81b200ec45281b308a6265c45385350dae06f6374844c8367229c01d88a501b21ba40de853503661b5c1228207115e13ec36386c3043619bc55c8bb110da2b3c56a8920840f14d40d982450dae1b6c27d81bd0b72114c409880d0f4a1e2c45784cf0cde041c45488630e3e0e6c31586f10f26212c69982d90bea319c7fe858709420efc35741bd8a6a118c02b81b30db60a0c62c41b3903e203c0de88ae80bb26fc51784228077036435f84630006073443c803b0366015c2208207000601740df444188c600ec0e688791c722c0202ec003039a017465a8441191906ce06c84630006073443c886300762f844538c7910261d84580856f1c720b24418403b9152118c0e6887901b2229c27d881f101e1b0c31581b30dd200ea0d9c00300ae22ba06cc8a708c613ec0d984d9114a073426a8bb31032203c4d68709039a2ecc43c80030d7e22344518d25106212dc4c182b901b2218a26cc2ef036713ec40f880f09aa06cc45244d588c61b1c00181cd1dc2015c69541b389f614d44468d3b10f213ec40f880f0b49016e02d81b28997118c09784e9184a05fc398414d81de0532213c6e31161026604c836e874b1f8c39084cb03590e0e3d587ad12f6208434243678cc6175a146c3671691092e2c1824b1439093e7f882d90dd901b62f185830f6e1c643598741084e1f743f887e902660e0c3dd8aa7051a099c0364165849e0592007c00f0bda25a40e6891714aa152c65a83a50a5a299a0b7c5ed050605ba264c2890bda2bc2220c4411b25131631087e710262c3426286c287c736ec1f184dc82c7016c0b143c191be238c42989231c8106e60dc884a84732e041e8866904710d5e1e08aa08233044408c80ae80db19945868ab3171e1a640368356898f2dcc2b044338c5609a4644418b997a10cc53c410985b60cba051c395098d005e2fc80cf05a6062c0a781090022028c00b82a9196a07f42d9822d074a024c32e4109831617e41698bcf0211131e1e08df289770e5c49444b5985e16c2244c8311146229c382888c889f14bc2708b20889b22bc33488aa88931dac584888c87bf0f7c418443392be1dea217cb0116ea2d220d5c527035206ac5138031010e258a209c41317520612207c3070ffd) (ReplayFast.packedGroup 6 0x1cc49486eb029612f4022855b05f607fc0c6847f04fe184c1f083e700424034018427f818e063423f800703f601cc49486eb029612f4022855b0dca0bec0ff860f082e12ec01080f1024a00c41e1808d0dd228aa0c6c18d1251052e372814b04eb11e457784170812184a0c6c6e502971ba4131412380f62ffa08ac55b087d01ce0ff81fb009635f401882fb16e5001e286800700e6031c14189290c360e4c23c84bd1a1230d413f400780e6012445280c709ce329423b812300421854116891315ae294417e88b10a560a0c0038c350c360b1437589d7031a04741a04073822a01cc091c4170812185a039c0c7022a3294039411588fe252c3544073804224a4191807304c611fc23e84b90a55031e17b80c681a709447b740c784ea0c9c49482f5018e0d8c63a861b07260e541f38cbd190215c42af40c792520bd41768327050609d4452834305be034c37086e3164222bc17c86db103e208c41387b50fea1c2408a812309ce1b345488e010c2a186448480310cc61a441e7839501f6088426684d108b2118425488c5118e224415c80c7025a065c05c85db0e6a17842fa862d0371048e37186db10421dac4f280a90799045608a88fd097a052a069c92905ea0c9c1418275114a0d0c45883490c3618643318c750c3a1a8401681150246034c152881f101e388c27384790746112c188830a869322c449482f5064e0a0c13a88a506860f841c980d308f22bbc576847d09ce01241a0c3cf114a063443384a90a8630a4648418d879e025409e86e7124a225c44e88910c5611642a1866a81a722c416f84a1097212f471c86db182e2084412830b0ed61f2430e81a70c2a13b410e866314420634069433b827a2232193c9290dca22c432c8275114a0f9c17a861b0c320c9c331867f0c3a023412886eb1edd0c56257868c862312e42c0427584ea196428183e91afa13944a48f9c84eb012c63a82751afa3d7c49441f78bf217ec2fa81f681ef03dc1a040d38a6a116465088250f76133426787c913c615ac2b480d316620fd45f5430d91621b840c3848711ce179c42a40c98bca032211bcab1102622bc3ea823711590c2e55886c510d60c5c44a40c986fa0322177c6e702010b9e650881f1046203c3fa890d1f950b8e4da8f588183030464842cb809e22ba156c04d11610a86471889511ba21ac45686ff10a509de094835106e1099623c833d08fd013e027882284bf0c5414942538c3a139c369424f8b1a170c3778697088a1c3a124c6cd0c2a07ec5484245888a097a11ac6790e85084621e8ea90abd03fe39f80fe840f161c10841b7862e06dc124420585fa094c1024203847e21120facc8d125107a64a5847e83c3361c17187f8838b252c0fa41bd88f611e403383a9140904262fd81088347068c1a482ac82db025435f888d062e005c35d82b702da06f42978e390936062c03a84e714e106f600b8095111a0c5c0b684b11042207c3b0880f14b2139c23d8049156905b6001883303a2343a064c7dd103e0322095c2b705762bac42441038fc21f7c41184c51e4d025604a888c819f23fc49440c192e22b2a04ac6e7012a16fa05fc101050102560268095017e17e406080ea817f013404a89270dce0c5c06788410eca02fa067c317009a1b9c04a8927019e26fc0b640cf9e4a20fc05fc7030e6502960008710812b0134373823f10f20254051c94b1515025602686e7062e12e414786bf114a021c2738a590f4e203c2a181070869021e132804908f5013600b88a080471d246aa4017801e1bac0118463001e021c2598017114a000c2a682e70931005e051800f010e01bc2598017014a204c40a88190f4a1fd438488a9111a028c011800f0b7e33144ef8563106222bc425862b04d20b2c54e869f025619c4337804d073a111c3cd879d0e36247c1a88d56809b0b2c13484f108a611a42378cd5009a02545ec83750d960e6a052c4f10046028c00b82831a55021e00b802308c6003c04380bf097e0b54067800318ce118c0e688790146040c44b88551c220afc688840f08521e0c0f2861d12ee029414b4103911a0c1c08183d4819f033c4514035806a0aba067c8a509e2008c051854305060f7205fcf49017e229445185c11b8e2ce205fc087001e005c0518463039a21e45d980bf008626fc0ef830b1a9204fc2288a2c817f223423181cd10f22ecc0018087002e028c35f80cf0cc63e243b48785103e344436d852f017e04fc414893d109d02fe2fa83e3017d033e23182971a922084315876b10762c244634087814622ba00bc0a3115e008c04385ed08c61afc05180170196033a06fc7c704a60bf2067c8a3001e008c0438bfd08c61afc0518017027e114406788a5039a016c43c8bb3137e2444410881f0ed6203c39181e91f5629a42c985911795033e228800f0046021c5fe8f490bda13c42a18cef09f1021e44680a3115e118c00188a509e21afc01180a3002e0a0c43c83bd060e3b9c40c86690e1209da011c00f0dd6008a029cc231155008e00786e710c6014c35f8463001e22bc04384bf00de033c0e688a50046037c40682db12ee319c1ed89fe819f003c0298863010e01bc25f86bf08c621e4717800105b6207c6338b0500060f6a043c463115e10640438003039a21e45d980010ed2207c1568911019e08fa043c6bf08c6003c4528023010e)) (q (ReplayFast.packedGroup 6 0x2140664067850622c4144801d000e198c37682c500ce012c70f8ec1006214bc34481c2808b0a0c01f82f3018e12e425e80e7008902165fb8e1e808b004445886b90d6a0dfc0f182c68033001c305803f05f60a0c00e8663018e006c4b98019017a12e425e8d7f1642198437286d710421dac1e6403f800e031c4948283007e183417e822d0efe24bc02283a3074e1a84330404588fe11e4079833c807f031c4948289007e033c042847d08fe03bc25c84bd008902161d1809d004101162508073114a007471c80450506001c33180c709ce11cc295833312660f8475784bb076a021409386d7104220943d687c9159615ac46240d788f611f41d1852a819f0a240638007125201cc452803f05060e0400e80491a1212f405880f11c72033c07a81fb03fe184401083f3074612ec23c893309ce10ec1da866301ae0c6c35185d10d21035e22c88b10dae208440f8d5106d61eb439187b5043637f424884cf0b1201f406b891881eb0bf430c8965072611e2039c0731235033e06384bd019e03c61e480ef8da22a440fd82fc819f229400e8b21118a0a0c0038663018e22c412c846506d6224436b82ff0636207c17e86a3101e07ec4578ab90042231c1d1893281630a0c00e80070cc61b8c0b086eb01170b14033c8a50a86019c115875c80cf1b8c25e828300ce022c39282b90dce0224058408b80ce229437586e3084e12f41418ab501160d2c37380b182162862045c6eb084e1b9c04488af0992207417340678dd6109c1418861012a02242648849112e0aec531403f818e001c4948283003a198c01f804901e603d403380ef05fa07d4369804503fe1844458808b074e0e4423a8085013600c4092852f0dce37cc37586d7083220843b0876b013e065c2ed85f510c6397c0a38ab5089220ba04fcc1b05620514448409b887a10c42c0408b818e001c00e84bb15da10ec25c8263006100fe0638007125200fc1c98611194a11fa01fc01d018e001c494803f097a011425c84a10c3201cc45282f11d5e0a0c331855b1642022c36980f908fe22c409383a7013604dc36b882103b2209204dc4a10cc635fc01886870502023609189e2811711cc07884bb024a256201fc0c7000e24a430c80731d5e006c00e847b019e139c5488d7301e200fc042c55b024a35fc01886870ced00fe141801d000e14e4045802d007e1af405886a3002617d46f9403f85b20b2200ec007007e24a42578aed003600741d38391030a127424c827100ce35a4042843d0abd00fe4948289011a026c0108315007e12bc003866307460f841418cbd09760d5c4998eaf1ae234242738a911ae60ed41e28031010a258c297811704221b5c34088210026276c3ef80af05b2101c4d78246807f00fc1f08f2c81370234257809b08f2027649483931d05026e06384af011a026c19581fb003e24a4741891b072a14ac2b88498813707ec17e89291d06246c1ca83b2811b12bc00380c701521834305842b050624a417e80190042244c56b8a51044e22c404684e7013612ec23e83c5009230d408083331432135c4b1833b013e375a04dc4af0722040424c84d706650236257847914f20e4461a8101093a027404d8f528033006c6528b0a800f0a2400381fb03fe01cc452828312520064257808d0c3a02a40108aed074e0e4424e8499030a048451380670c0a052c2738a91144e0e64458824d0d020c2c0e982471026101c4ed85831c1d02a620b8b12811b184c48183e115da008200cc00705f624a4063807303fe07ec00c861312060f841f3802100622bb425c84bd008a156c09280f101de11fa00cc00705f624a4063807303fe006401880a90722045437182491226156c23f808d01de01140924115925202a41c8800703fe0064018818d05f6031c039811508fe11e425c84bd008a05341314115925202a41c8800703fe006401882fb018e01cc0fd8d73082e09d401084bd01e204d2054c00703fe0064018860f0c3a063417d82f112520a0c063807303f62cfc1cb83a3004206cc458824d0152139c6b98114826b011413140a983e204d405441f1914a01140f886e708f603bc131c55b024907c625084b908ea38e407c81270616204c40b81d98ed61f244d281a6836724a4003860f167e07ec1cb83a300420e640ff8019006218740c682fb0506031c14480730d7e1b843718249089e156c046804500220494077847b09421ae435a81b3155a22bc236830d13fe20843ea87ad0b3a29cc35882e8811b12f41e44019803218740c68929000e07ec046839108fe139c5488d731162045671c8d4f11190236003860f125201cc59f83970746023435f81150499023645884270dc22d5a00cc0070c1e063417d892905060a2403988a503fe07ec024808d0d7e1b8437182490c82244c323827d089e156c0f880671c8e0ed41c883c3002211e47bc89ff09421ae441081d90f5a0c345658018811b001c307861d031a24a41418073116209fc13184bb078602341ed81c38386286213fc8b1009218744528b1501ea03bc08a827f058b119444841158dce1aac08a427f876a0e4421c842d08f20c442508acb15820c2a0c6c00705f624a414180c700e607fc37286eb0ab6052c25e8045031a11d4684801d01de049401883e70c2612ec1e1808d0dd2202200cc8671192231c427801908090636063800703f6) (ReplayFast.packedGroup 6 0x52202fc007116238e44df86d7103e203c452805f1196233412c8a4880bf1284046403d805a00ac2fa82d71316001c37288b10dd638e437489bf0dae207c4078c67094201e421188a5011a0962015c05f005600b425785f50112001c008803d0dce04040ca81ab01d602a4062865c807b00b42fa84af0dda00f42ca820112962bba017c4af163d00ae02f802d011210642fa800700ce12e437389bf010a0a94410876b005603ac008854b0662022c062402b80ce001c01686e7137e0214152881f101e017c45880430d8a0bfc21184e710421dac25c8089083217d423d8479186a00ac6b2802f0722175c04d8576805700ac32f808b832e027a017c5f5011600bc06f408b8dce17d4003865f06ca06a4102801f075902160168007014601e2022c7ad008901ce409876b0832027a033c02d011204ea02fc02d011210642fa80070dc2011c3718041137e0a94410876b013e065c01c8b3b0bde15ec0088e27092e1ae44e240398832001c37089bf008e0a94410876b034e087404f88270e12207c38e87ad0ec2229406a8039008b116461c87230b0a20fa01cc8cb119a224441a8955035a0d34109812d18b608ec1e9403784c22312016c8a1002e22c4372888d1142005c45886e1000e26fc14181cd114a114c16f834d0db2208401684e90a6a00da016c8a1002e22c43708283084e22bc3ea802d000e2b6c1128143125100b6450801711621b9444685f51142005c45886e5084e229c0e6801711621b841418007137e0d3436c88250f92229422982df09d214d4511803900623ff4415402185c616141d287d08033013421340078032109c00b80071141006600c8007055900660038021005a0a2400c86e50dc2011403986d3056a019c4108929010a326402f4085839a1b84141876b05be103444688a50062342c2298a1118fd01ce00c8929125a0f84520406793fe1b5c64c8663125206bc58740458512008400c86e505061b8400381cd114a0f4429a886b112a011436982b510a60c0c46f8c991252017e0d783c503021ad46bb40458dca001c0e688a50a6a22541a6828310d60ae42a385450dc20f440e882ff125a0fcc02286d91042209c3b0870917360262022c32d008900b6010848100321b941418007039a2294273803f0da60bfc196892d07e60d3401686d9008b198c1788322805b00fc1a68821104e1d843b58709005a22dc43585c71a2613cc15c821301fe0dc2016c8270e1220843b58761069a13bc274886504da0ae41098703052609dc48f872f0101008600c86e505061b8400381cd114a008401684e70da60bfc01f834d138222bc4138709003a1c941b7826910a613a4426401d914a00fc4e088270e1220843b58761069a007443581a704aa347415c840b05b6065c0b5836f0bea333200ec1b5114a0ddc247803f138220843d6876b095a01f403f88270e121d8427488651a3a0ae44bc8d0b003a05541208eed005100fe44784e9112900e60e6848f114a0b7c44680378062218a016cb4b0042001c0e6848f114a0b7c0188007039a22945a5802d0042123c00c86e50512223c44888951132128c1608c99006e1eac40f874d052e0ed4331803e806f128c4bd87b7151a0e641c38221112e0e0c5944031857227040fc89791436208440f81590ec21ed426784cd007204141c786f70e7200dc12f80b8805b001c0e686e505061b8400e4021800e0734590401d8b72102a00cc2890c820a0c3708007039a1b944948019004200bc02286f506ad00664948007039a2294372891301a21904497861d05061b84331860b0c1a00741b98031005a3aa402f80190a8e0ed436b8821103e208c41387df0f6a1fd438488af00ce2cf445c402d878a00b2018c007039a1b94494860b0cc62294320829710421eb401683b51dda2b2c451402d8dea0e5a00ec02d087a10ec343801c8043244c06886410c3a0a24003802103fe00c407d89290dca0a0c37081cd008a017c1e2803e80bf229402f85350472074408f889511be114c1a68583172d017e4ff8821103e208c41387d50ed61ed43fa8709115e019c45b8865111e22e445d82b90346178c02f8c5116361a5a033c8af0ec2229422987231df622ac452858f0b06225c46e8c2b069a07e415c8a1b099e084c01c85bb049d0116452840b007e0ed477688a30b820302010c007039a22943728641122624bc14482830dc20fb41b9861b079e0e5401082fd016602f47258031091e2c8411884d30f721ed43d68723103e22bc14b86db1e762704337835b111e224444a890717ae01f45ec4021839a00840158335081600fe62e85d68043269c2ef801d8816006624c849f096e1042003c929007e031c17d80190c320e4c0038ca51865001e01f82fb003218641c983cf00e60a0c059802104ca229400e80070cc6139c59084d1197e1b5a010c03f05f6006430c8393050612e423e80490162342200cc03f05f600740038663018e187400c8ca51226011403386eb0041019e45884e70042115c6a882a31c450116063803f05f600646528283122622c4273861d003a001c33180491a1211dc02280211516022a010c8b109ce0082022c6eb004338e46a84019850600fc00c847f08f203a419e40198c3a00fc17982830512007400380c707460e9c360801912262b5c0108227008a11ec0248d0900ce0c6c3758f130222))) (q (q (ReplayFast.packedGroup 6 0x37141a68cd712fa388c36c860709ce208440f83f9197a021c3ea880f0e3a0e6436283190c12168c072815302f500de00f86e1116200c401684af000e002c02180210056091c78c8e2309ce333c0c540318dd2007e00f84af0062001c4df802b0016008401b830d050600f401c889910c2092c4244039807a00e40058007137e00ac018803711620a0c1508047114a0084186829b12fa33dc30f804e807b002c003802b006200843944037800e002c021801f006200ac0108dc5006e1ca201cc01f006200ac0108007001637142138729008600de0c3815c803f00c4015800b0042001c00f84270e52005c787401f839a22940158021000e22bc01b88b1002e22f445d884d003e22da01bc8af0062001c4df802b00160a0c5a6802b0042001c0e688a508a60cdc0e688a508a60084015800b0d7e0c341418031000e3714394853512f2119a018c031095e00ce37282ac80631b9400580211162005c2de800b020200840058f6f000e382432b88b1137e00ac01888a5006622bc18d8283010a11542f081b11432139c6be82bb1af6388c361820b00920d6c40a8c610fea0c7c5d74033809600841418929082212741c88c488057002c016804105de00ac00381c9114a00c600389bf1162010c01080d2805700c4010800b005a0bbc00380411162010c2578dc50dd204244dc841910e2356c08e802b1c46181c45284e7079e314c2714031805a010445884af004200c4374810902d900c601680411162008400582ef000e010c4df81c901a62292016c8a10016003e00b88b10dca001c37081cd114a114c0108dc5111a0d345958732801b22fc18e88b68017002c0e688a50042001c018800d084e005c37388bd117637a442688bf04d61d9c0818a1c801b00c4006800b005a1b84458800f114100b60e688a50042001c4df8767050622ac01688bf11ea216c2298c30805b218c4508453066e08f42748131005a162c42c4031801607ac156401f863a28ec403400d801a1b9c037400d801a12dc00586e5003e008437088af000e073445288ab005b2ddc4d8401f800e042c0e688a50042212442c885718ee214c2c587b7103e33da006c8b1002e2284005c007095e24a400583a717e62bb423e804900620d544938b670bee004c006801f005a011c32986e50d6e16d4019811906c606ea019c021000e22bc201800b019a0c240dd807506861ccc410876b055e075c095401f803e02a41f2402d924e0d542738021000e22c4295806305b200b2018c4af12520e9c23e8aed05063422016c02106761032015c021095e001c01583d9111900ae6ad81828043008430e802b005a252c110402b8066008430e82830056001c16f80431162109c37080470dca1b4c4df825b114a139c15085350dae20843ea803706f21164457803100cd00de01680070042010c45880330c3a1b4c29185250dca109c01584af051200dc23e80390d6e104c0098bf0807312bc23e83ad072235da01bc02d095e00cc010861d0da6148c003804708ee24a41e283f1093100ce010802d000e00cc02188b1125a148c01b8cbd074624a201bc02b006e001c0108033008622c42f086e1008e0a0c1374037800e00840198043116200b449685230dc226fc02388a5084e00ac14186e5054214d436b88270e1220843b087d504b60bfc01b8039115e0cbc03382b7069a0dbc70882690077187c42c4037895e03f2019c0210c3a0a0c015802d0bda08842d883a9074e087c114818f065224b425a80f714f10086010802d050600ac2644021804217c4019802b005a001c01b88a500960a24111803b13161584028802d004200dc452804b006600ac2f886e9044600ec4c585610dc222c419789510506036c2ec86d5032e139c03986c2807700b4015828300421ba437085f10d7224a406d843708f100de01d80210dc222c401b86c3102617c4019804506d200f445340458ed60a0c015802d000e0b74203898b034e011421a403d80421ba414180210dc222c41288535007600dc2f8802b005a001c16e889b13160edc21a403b8506008437080370be200ac016831b084100de26180210dc222c42f88033050600ac0168af309da21ac4298177057600dc18d8895069a083201bc4c30066008437088b115e60a0c276886b0056214c0bb82990dd22252010c007006e011c0108283005600ea01bc02b13be008401988b11c72001c32b8283137e017436b84e71042208c3ea87f500f2022c452803d046e00da045c283005600b40258085011611fc36a808d986a131a045c7270362088c1ff4085897a3f0418d4021804222940428283005600b41448193000e011c32b804b095e08240178c35033a04e424e8f3f078a35f472b8478810b00844528033000e025a03cc9df037222b4439828711d500860038033050600ac03c88b1046e277c47088e310d6214c46e802115b501e600389bf00660a0c01589df0dca0a8429a82cb0dad00f643988f5119a23ac117885a806700b437384b9050600ac01e85ed0dd62e8416e800d0066252c0af403d805a0bbc01e88a5000e1b9c4df8427050600ac37582a506f222bc41082e70faa2184033c84915c6226a01ec02d0dce1b8c003850b1516028c1448cd91cae195c2a783910362095a015c2830bea00b4044800700561bac37282d70dd2262c6338011007a25a4522805f038a) (ReplayFast.packedGroup 6 0xebc00b84511746282c57f8cab11622cb403e8207008e20ec2f6818880730d3c221801e806f129c4184031895e060465a402b81ba22c2013c00d008212bc35d4021800e009a00fc00d114d00660038783185a25dc00189a880171b8445880171142002c006c0190dce0032007c00710f2329c5a48b9f0e190036006801f0042109c00388790972003c5d98927083200ac4c1800110c5003e006801f004212e4003800f18ce02245d982b7020200ae21380071dc21afc43c889110ce20d416280011786024452340218972109c35f8cc5029e02fa00fc4270d7e12e4006801f029e331433b401f801a12e4213800710f2007c0078c6701122ecc15b8021011212e42b281de803f0034213800710f2249c5d98419003e00864528c911042207c3b58001127a20aa00fc4b9000e2e9c2858a8b01c20864574400d800e21e411f8863001a223400f884b115e0d54240800710f2109c18383470b2e04fc60287870f061dac4bb8ca704662e1464885ed005622940388324801b003444684b9000e21e421388af0042213c4228001020d00860038879084e22340528862801b007c1aa800710f222341a38013027e008442d88cd001a26fc24682171339008600f84b9000e21e41aa813f084e223418383470042213c00689831b9a2162010c4b9000e21e4166801f06aa04fc213888d060e30143e78783185a23244bb85ed14a60b0c4df401f911a22bc00f8101000e21e42138347060e00844528031109e10cc4634031860e0d1c2a18c911a7a209c315870905c1008600384b9174e142c7488a8a803f22340038879057e080c089813e801f109c35f80951431003637384b3020201bc00682cd06620b0c52e85ed083a062a006c0071c5d002e00388790016003409f400b800e21e4005800d82261d5a005c6e1000e21e425783531306203c616818b09ce3db444686e11162001c2008878800f007c374800b006238e40078021000e26fc79388210fbe22bc0e0800d11be0504720400d806200e4458801f000e002c0108e391e4e207c4078b4b15aa00344108779006e139c27f84ed114a00ec0f48049007a20c416c84bd00c500f63d6876b0ec2023c253807b057a2c641ef82b1052a1c4c1c5845d02a21bda01dc0391162001c00580210062007c71c8f27103e203c5a58779001a20843b5800f1b8a195c22a8723010a0aec22e845b0d4a01ec38982b103321bda01bc031007222c4003800b1c722afc456400f801e2234019803116960a3c007800b000e00dc25e80110072223416b86e900be012c0e481f7148a0a246be8e591afa11fc0468ede8073003c6264037801e00dc62688b0806f003c01086bf111a005436f40318dd6007e007888c801b005c00381cd117a003445a400f806e00c400f8597001d00de01881cd114a002c247801f0b2e008400388bd117600dc35f86e1084e26fc45f88b714ea01b201bc0310042007c2cb85bd000e007c4588031004222f40e6800b04d60f2c6a186e7158900c601c80310212002c01b8369027500e6003801f0b2e008413940378dce00c600f85970042043400588a3003e165c00380370392229422c8031115e178c01c89bf004229fc16f82830076238443587230f6e1c6435987e70fe61da43ee813307762acc1338c6b154e2e540f7403b803e165c00380370392229422c88af007226fc018846300da22b201cc8af003e001c5a34037800e26fc0188021003e29fc2cb83690016061c01c80371c12011c14188a506f21164380803b10b500e65838426806f008400f8187000e26fc1e088af0062007c01b810f116100de003801f0062002c02a884f10b2118c02388a508b201b2016c6e10559007e1b480210016001c00f88b1084e1b8402382830816002c0108007003e109c1a688b10dc2380c413870910421f7c3b58047115e2c8445289bf169632bc0eb82b9005a232446388cb118a07040d181a10b1604b4493883515ce316c097807705fe0c4c1eb8b1b0c0e094c4d5402d805a00c601088aa805b001c00f88b1008e2294010800b084e0d343708e03103e11641dc401f869a0da40168821103e209c3b0876b101e1c2400f804d006e00c452c82b9062e31cc6578d1f042606dc27387030342038c0be8087046a2fea018c00700860d341b4800b004221bc6b186e7006100de1b4834d005a208400f804d000e010c1aa800b007204ea00fc34d002e00840058007003e22a41b4834d005a207c407890d104200dc431803989721dac1a68021029e11c4455403786d20d34016881f101e2434410800b006e0d5409d40378ed60d341b4800b004221bc018c86b090608744938844805b008400580070e660e7c3738e38805723a41aa883e803f073445a88b31bd2334a005c021000e002c6e2802b003e1b844588043005a12bc0188037112e3774703885511ce0d3415f85e1033e388c36c83d913161b9c410886d05aa2bcc3ef83050b9d00de005802b0042276c0158007003e008401b8f29006200e444c82bf1e321b8400588b1005a12bc0218dc506fa260a01cc02b000e007c01080371e5200c4016800b0dc222c40218dc50ce6067c2f2889b1e4a0df415f8769103e0acc5ba8eb8806f00c401680070016007c37088b1008600ac0108dc5006e00e444d80c9109100e601b801f0dc222c401684af000e002c02180210056)) (q (ReplayFast.packedGroup 6 0x1c43c8301068a002c0da8013001a14ec4e6828d1042207c413807f00fa286c3b0877500021c240cb824105ca22c41b7815704ba00a40138021114a116401b87ad0031009e4e688270e120ae4180824110421eb4146807d00fe0d140138dbf08a20062014c5f905b6076c0b582908043003c006800702c6011a00cc3b10051004e004800d000e21e43ab802b002600642dc80030bf207ac7fe80208057001c00980190b72000c452801f0a6a2c14410805318e21c8a00cc8ab001622340048863000e21e400f801317662dac3cb88a080272234007800d002601043764013800e21e400985b90012003c00f8725081a0064180895b115d004e45580170056165c2578481001200342f6852706ba0f1401688a5005e22c40208321138a06f40098477152214943668a0d03e500be003887905720c041a2800f003e0004276817306f61da43c2813d042a0a9c4578129180a355c0a9820f02fa0aac3a1872d010100b6007800d03da1bb2015c017000e21e418082b9005a0a4c024802a805b001c43c875d12ee2454217402b895e0024003831508fa2a041d64027911e403c459401b868e2d5200bc00910c5003e0038879001200343ab800d0dc222c400b800710f200240078865111e00041a38785103e188c6278e39096e041a007c00f0112001c37088b1010600ea007c0070dc222c4004801f005a002c0848419007612bc616816d1a4d002e0068009000e3792004c0090dc222c400d804c8013002400d8003001e26fc005800d004e073c2478b210dae22ac1dc881e804f0024013801b0006003c4578c7101b1009e2fc80090036000c638800f1b8a2294006800710f205fc596401b80160b5400681a5065e12f4034873b0026075401882a9196a1ec406b400b8012002c169803d0056009c00d402b807a002c004800d000e21e437089b9039622c40ee8003002e223c0e88d3a8023003471c400b8012003c008802f001600340038e3900560cfa017c0390023001c09f800f008e002437089bf001a2ecc246846b0185003e44680090022003c00188a5106200bc00f800d099500be00788a0804322c4010801713f5006e00188a5003e00340038879003614d452784e9007e20cc1a3812f16be09e200dc01f0006229429a8a4f000e05d400d8824801f0044004800f0dc2010c02081690bfa00bc14e898a8087004401ec4ab003d00ee0068007091221e2007c01100120034376800f0076009c005403b800e21e4458800d00221222015c8b1003e001c43c88270e12212c418898d1119003e0038009001a0adc169800b176638e40078a171609006e3e48ba48023007c006800710f200441aa805b114a14d400d8007003e00240088355012607f402d86e1114a14d45dc4011800e21e4004801f00220c3c4528535005600c40298c71165900c61af8a5680570b5400688b10d76005c25e88a0803722c456280171a76223a008c011000e21e40068009003622c400b8e39160a207c40781130006223c56289948037001c5d98009002200343708060802300240e7800b0bf9002601586e10012004433189bf007a17d401885ed05aa00ec191801b00ca064201dc165161e32d2018c02b0012004401e86e1137e05a401d85f50062229400f8a4f000e21e429a88a109d22e945df87c2807b198c0b34011801200ac00881eb0bda032a008c02b0dc20044457403b895e0a1401789a1078a2f8a018c1bf008d0046004801f000e21e40188011039e2dac2f08911103e208c3da87f503722a1c0df88a5114213a429a845309ea2cb461f88a9016e302c31640118056004402388a50062007c5278007007621e2008c00900561b840088031003e293c0038879007a0b4c2fa8b591766362c65a8911032e0f1413d8821104a12343b587c913f6354c03a849f130214bc61088a4807b0024018801f149e001c43c81bf114a00ee29a88a109d22e9401e87c2806300240158041095e0d3c01d80311342174c065403b800e21e4015800900821b8400f8047114a14d401d87ef007b25dc36e888c8077277c54381b880130024451402b805600e600686ec804322c400b800d000e21e475980ec801300e415686e1115e120401c800d001236fc00388790042229400f853b0982331445084e9174a1f143e687b50e1213d4418884b03c22232004c039001a120477686e1115e0b54010848f114a007c29d800710f22ecc5808b2d01822ce4410881f104a0e341da807500fa01fc3b587750f9209e4093803b0bb6065c5ae800904ae106c446836d007a11142758242807b2a6c172815b0dee079c05a40098042229401c800d09023bb40038bb3167201d400f853b10f22c0441287c904f2049c06083b506c2156c1428008807717d45bd400985aa001c65a803b198a17d45ac85db04f600f40538125038e002419c82a8807b01940508009024900ee16a80131aee1ad405680af00ca0a7c0938aaf13c9008601c8057001a1bb400f853b000e21e40068b0110421eb43d280390076011c2408eed050a32d401e804316b2008427389310da222847b382d0808712047768d77076a193c450403d808e0fac1fe87fd121617441ff87fb126100ee01c8057001a007c29d8481000e21e4580803b10421eb43c4403b904a1f2440f877510421eb43b58481007200346df84c3003e14ec003887913ba) (q (ReplayFast.packedGroup 4 0xb3c4c584af0bea002408d4001800a228c001800710f2218c37286e9116222bc000881f001a262c003887916fa2f84455400d800e21e443180030dca22c4000881f0ed2001445182b7085d002e3758002800b000c002877c8013000c0038879069e2d92002c53b0006001c43c80090dca22c437483530db6207c0008863069e044c00286768013001c43c853b00061ba401b8831115e01ec00486e511620d4c36d828b1042207c3b587ad101e1dd46a9848b08ba116c40887cb0e6a1e4433c81a102ae0efc17580250175002600388790b8a14c2001c88d002e001c43c8301068a004c007800d00061ddc41082e51c06294c0f28be10cc626fc1b380230c35000e00988a3002e004415c800710f20c043b0829102e20d143b58293006a306c00f800b036a004c006853b0036273440f88270e1204b4001802708c62cdc22d85870f6d000e00b82b9000e21e41a2801f001e0c044e688270e120dbc12e89f5024e1d84008829102f21dac635800918360904457812d163614ec0cb8b4900ea05ac14980490016004c00682db0156076c25084bd0bea1774001801c802322a4003887900222c0400c88208023004c0084019802e0ae400480070ed6306c0cb8761003221e418083450016004c0068b011882209c01487091929006600f80170572) (ReplayFast.packedGroup 2 0x18033000a228c25780030016229c00086e9059e1b94457898b1162178400488ab0cee19a400a884b001a1b5c410881f10461f7c3fa819b048a003c45284ed0f6a203c00388790f661f2c389845f099e136c05a400f895e000c167805900d619b4031400d8a5e14d40b788a48013001445180030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825355 : (runProg 6 (evenMask 217) (s1825355,get4 s1825355 0) p1825355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h36 h58 h59 h60 h61 h63 h64 h91 h100 h105 h113 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R (R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123) u125 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u27 := (R (R (R Z4065 u36 36) u91 91) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u25 := (R u89 Z1216 89)
  have good : Claims4 f s1825355 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1048,(R u6 Z1921 6),Z2707⟩,⟨⟨(R Z496 u3 3),Z4082,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1215 u72 72),Z2170,Z2836⟩,⟨(R u7 Z694 7),Z1482,Z2345,Z3331⟩,⟨Z875,Z1640,Z2483,Z3613⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3883,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1091 70),(R u7 Z1968 7),Z2755⟩,⟨⟨Z566,(R (R Z4102 u36 36) u100 100),Z566,Z566⟩,(R u89 Z1303 89),Z2223,(R u128 Z2887 128)⟩,⟨(R u71 Z730 71),Z1502,Z2368,Z3386⟩,⟨(R u27 Z913 27),(R (R Z1716 u2 2) u36 36),(R Z2565 u58 58),Z3707⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z4028,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u7 Z1127 7),Z2011,Z2784⟩,⟨⟨Z613,Z4121,Z613,Z613⟩,(R u27 Z1381 27),(R Z2271 u100 100),Z3178⟩,⟨Z778,Z1533,(R u63 Z2392 63),Z3486⟩,⟨Z975,Z1783,Z2606,Z3756⟩⟩,⟨⟨⟨Z454,Z4050,Z454,Z454⟩,Z1170,(R u57 Z2083 57),Z2805⟩,⟨⟨(R u6 Z650 6),Z4142,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,(R Z2326 u125 125),(R u128 (R u124 Z3301 124) 128)⟩,⟨(R u65 Z824 65),(R (R Z1582 u91 91) u127 127),(R Z2433 u127 127),Z3566⟩,⟨Z1002,Z1884,Z2647,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1056 u69 69),(R u70 Z1940 70),(R Z2722 u61 61)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z4086,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u121 (R u89 Z1260 89) 121),(R Z2191 u59 59),Z2845⟩,⟨(R u7 Z701 7),Z1486,Z2353,Z3339⟩,⟨Z884,(R u1 Z1653 1),(R u57 Z2497 57),Z3619⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4015,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1100 70),(R u7 Z1977 7),Z2762⟩,⟨⟨Z575,(R (R Z4106 u36 36) u100 100),Z575,Z575⟩,(R Z1321 u122 122),Z2236,(R u128 Z2896 128)⟩,⟨Z749,Z1510,Z2378,Z3415⟩,⟨Z928,Z1736,Z2580,Z3716⟩⟩,⟨⟨⟨Z421,Z4035,Z421,Z421⟩,(R u71 Z1142 71),(R (R Z2034 u8 8) u36 36),Z2788⟩,⟨⟨Z625,Z4126,Z625,Z625⟩,Z1389,Z2283,(R (R Z3182 u61 61) u64 64)⟩,⟨(R Z789 u72 72),(R u27 Z1539 27),(R u63 Z2399 63),Z3498⟩,⟨Z981,(R (R Z1794 u67 67) u100 100),(R Z2616 u59 59),Z3762⟩⟩,⟨⟨⟨Z463,Z4054,Z463,Z463⟩,Z1181,(R Z2138 u58 58),(R u63 Z2811 63)⟩,⟨⟨(R u70 Z664 70),Z4148,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1453 u25 25) u61 61),Z2330,(R u128 (R u124 Z3308 124) 128)⟩,⟨(R u89 (R u65 Z835 65) 89),Z1587,(R Z2456 u64 64),Z3574⟩,⟨Z1013,Z1892,Z2660,Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3875,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1067 6),(R u70 Z1947 70),Z2742⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,(R (R Z1291 u25 25) u58 58),(R Z2196 u59 59),(R Z2857 u127 127)⟩,⟨(R u71 Z714 71),Z1491,Z2359,Z3373⟩,⟨(R Z894 u66 66),(R u65 Z1670 65),(R u57 Z2505 57),Z3642⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4020 u36 36) u100 100),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1110,(R u71 Z1994 71),Z2767⟩,⟨⟨Z579,(R (R Z4111 u36 36) u100 100),Z579,Z579⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2253,(R u57 Z2926 57)⟩,⟨(R Z760 u8 8),Z1519,Z2383,Z3425⟩,⟨(R (R Z948 u67 67) u91 91),(R Z1744 u66 66),(R (R Z2589 u113 113) u122 122),Z3722⟩⟩,⟨⟨⟨Z433,Z4039,Z433,Z433⟩,(R u71 Z1150 71),(R u57 Z2067 57),Z2794⟩,⟨⟨Z633,Z4132,Z633,Z633⟩,Z1415,(R Z2300 u61 61),(R u128 Z3200 128)⟩,⟨(R u1 Z795 1),(R u63 Z1544 63),Z2412,Z3515⟩,⟨Z989,Z1858,Z2626,Z3775⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4058,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1194,(R Z2143 u58 58),(R u63 Z2815 63)⟩,⟨⟨(R u70 Z674 70),Z4154,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u89 Z1459 89),Z2335,Z3318⟩,⟨Z854,(R Z1610 u64 64),(R u128 Z2464 128),Z3579⟩,⟨(R Z1027 u5 5),(R Z1902 u69 69),(R u124 Z2678 124),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3879,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1074 6),Z1952,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z553,Z4096,Z553,Z553⟩,(R Z1295 u58 58),(R (R Z2217 u105 105) u123 123),(R Z2881 u64 64)⟩,⟨(R u71 Z723 71),Z1496,Z2363,Z3380⟩,⟨(R u27 Z900 27),Z1693,Z2547,Z3663⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4024,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),(R u71 Z2002 71),Z2776⟩,⟨⟨(R Z601 u5 5),Z4116,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1376 27),(R u124 Z2261 124),(R u128 (R u124 Z3097 124) 128)⟩,⟨Z769,Z1526,Z2387,Z3445⟩,⟨Z953,Z1760,Z2594,Z3737⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4043,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1156 71),(R u57 Z2076 57),Z2801⟩,⟨⟨(R u6 Z642 6),Z4136,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u124 Z1420 124),Z2311,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z808 1),(R u63 (R u27 Z1552 27) 63),Z2421,Z3524⟩,⟨Z998,(R Z1874 u5 5),(R (R Z2642 u113 113) u123 123),Z3783⟩⟩,⟨⟨⟨(R u27 Z480 27),(R (R Z4078 u36 36) u100 100),(R u27 Z480 27),(R u27 Z480 27)⟩,Z1204,(R (R Z2164 u105 105) u122 122),(R u63 Z2823 63)⟩,⟨⟨Z682,Z4163,Z682,Z682⟩,Z1468,Z2340,Z3323⟩,⟨Z863,(R u128 Z1617 128),(R u128 Z2473 128),Z3595⟩,⟨Z1037,(R u6 Z1914 6),(R u124 Z2688 124),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1051 u69 69),(R u6 Z1923 6),Z2712⟩,⟨⟨Z504,Z4083,Z504,Z504⟩,(R u121 (R u89 Z1249 89) 121),Z2179,Z2838⟩,⟨(R u7 Z695 7),Z1483,Z2346,Z3333⟩,⟨Z878,(R u1 Z1644 1),(R u57 Z2490 57),Z3614⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3884,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1093 70),(R u7 Z1971 7),Z2757⟩,⟨⟨Z568,(R (R Z4103 u36 36) u100 100),Z568,Z568⟩,Z1306,Z2224,(R u128 Z2890 128)⟩,⟨(R u71 Z732 71),Z1505,Z2372,Z3388⟩,⟨(R u27 Z916 27),Z1724,(R Z2566 u58 58),Z3708⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4030,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1129 7),Z2019,Z2785⟩,⟨⟨Z616,Z4123,Z616,Z616⟩,(R u27 Z1383 27),Z2276,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z784,Z1534,(R u63 Z2394 63),Z3488⟩,⟨Z978,Z1784,Z2607,Z3758⟩⟩,⟨⟨⟨Z457,(R (R Z4051 u36 36) u100 100),Z457,Z457⟩,Z1172,Z2117,Z2806⟩,⟨⟨(R u6 Z651 6),Z4143,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,(R (R Z2327 u105 105) u125 125),(R u128 (R u124 Z3302 124) 128)⟩,⟨(R u89 (R u65 Z826 65) 89),(R (R Z1583 u91 91) u127 127),Z2435,Z3568⟩,⟨Z1003,Z1886,Z2648,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1057,(R u70 Z1941 70),Z2729⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z4088,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R u121 (R u89 Z1261 89) 121),(R Z2193 u59 59),(R Z2853 u127 127)⟩,⟨(R u7 Z703 7),Z1487,Z2356,Z3341⟩,⟨Z886,(R u1 Z1655 1),(R u57 Z2499 57),Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4016,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),(R u7 Z1978 7),Z2764⟩,⟨⟨Z576,(R (R Z4107 u36 36) u100 100),Z576,Z576⟩,(R u27 (R Z1343 u25 25) 27),(R (R Z2247 u36 36) u60 60),(R u128 Z2899 128)⟩,⟨Z751,Z1516,Z2379,Z3417⟩,⟨Z931,(R (R Z1741 u66 66) u100 100),Z2583,Z3718⟩⟩,⟨⟨⟨Z424,(R (R Z4036 u36 36) u100 100),Z424,Z424⟩,(R u71 Z1144 71),(R (R Z2060 u72 72) u100 100),Z2791⟩,⟨⟨(R Z627 u69 69),Z4127,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1392,Z2287,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z790 u72 72),(R u27 Z1540 27),(R u63 Z2401 63),Z3500⟩,⟨Z982,(R (R Z1795 u67 67) u100 100),(R Z2618 u59 59),Z3763⟩⟩,⟨⟨⟨Z466,Z4055,Z466,Z466⟩,(R Z1184 u8 8),(R Z2140 u58 58),Z2812⟩,⟨⟨(R u70 Z667 70),Z4149,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1454 u25 25) u61 61),Z2331,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z845,Z1589,(R Z2458 u64 64),Z3575⟩,⟨Z1019,Z1895,Z2674,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3876,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1069 6),(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,(R (R Z1292 u25 25) u58 58),Z2201,Z2859⟩,⟨(R u71 Z717 71),Z1492,Z2360,Z3375⟩,⟨(R Z895 u66 66),(R u65 Z1673 65),(R u57 Z2506 57),Z3645⟩⟩,⟨⟨⟨Z368,Z4021,Z368,Z368⟩,(R u7 Z1113 7),(R u71 Z1997 71),Z2768⟩,⟨⟨Z580,Z4113,Z580,Z580⟩,(R (R u27 Z1347 27) u59 59),(R u124 Z2255 124),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨(R Z761 u8 8),Z1522,Z2384,Z3434⟩,⟨(R (R Z950 u67 67) u91 91),(R (R Z1745 u66 66) u100 100),(R (R Z2591 u113 113) u122 122),Z3729⟩⟩,⟨⟨⟨Z437,Z4040,Z437,Z437⟩,(R u71 Z1152 71),(R u57 Z2070 57),Z2796⟩,⟨⟨(R u6 Z635 6),Z4133,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u124 Z1416 124),(R Z2302 u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z798 1),(R u63 (R u27 Z1547 27) 63),Z2413,Z3517⟩,⟨Z990,Z1860,Z2630,Z3776⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4059,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1196,Z2154,(R u63 Z2817 63)⟩,⟨⟨(R u70 Z676 70),Z4156,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u89 Z1460 89),Z2336,Z3319⟩,⟨Z856,(R Z1611 u64 64),(R u128 Z2467 128),Z3589⟩,⟨(R Z1028 u5 5),Z1905,Z2680,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3880,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1077 6),Z1958,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z554,Z4097,Z554,Z554⟩,(R u89 Z1297 89),(R (R Z2219 u105 105) u123 123),(R Z2883 u64 64)⟩,⟨(R u71 Z726 71),Z1497,Z2365,Z3382⟩,⟨Z902,Z1701,Z2548,Z3689⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4025,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1122 7),(R u71 Z2003 71),Z2780⟩,⟨⟨(R Z602 u5 5),Z4117,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1377 27),Z2262,(R u124 Z3098 124)⟩,⟨Z771,Z1528,(R u63 Z2388 63),Z3446⟩,⟨Z962,Z1763,Z2598,Z3739⟩⟩,⟨⟨⟨Z448,Z4044,Z448,Z448⟩,Z1158,(R u57 Z2078 57),Z2802⟩,⟨⟨(R u6 Z644 6),Z4138,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1421 124),Z2317,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z811 1),(R u63 (R u27 Z1553 27) 63),(R Z2429 u127 127),Z3546⟩,⟨Z999,(R Z1875 u5 5),(R (R Z2644 u113 113) u123 123),Z3784⟩⟩,⟨⟨⟨(R u27 Z484 27),Z4079,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1207,(R (R Z2166 u105 105) u122 122),(R u63 Z2824 63)⟩,⟨Z686,(R u89 Z1471 89),Z2341,Z3325⟩,⟨(R Z866 u2 2),(R u128 Z1622 128),Z2474,Z3596⟩,⟨Z1039,(R u6 Z1915 6),(R u124 Z2691 124),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3854,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1053 u69 69),(R u6 Z1925 6),Z2713⟩,⟨⟨Z507,Z4084,Z507,Z507⟩,(R u121 (R u89 Z1251 89) 121),Z2183,Z2839⟩,⟨(R u7 Z697 7),Z1484,Z2348,Z3335⟩,⟨Z880,(R u1 Z1647 1),(R u57 Z2493 57),Z3615⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3885,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1095 70),(R u7 Z1974 7),Z2758⟩,⟨⟨Z569,(R (R Z4104 u36 36) u100 100),Z569,Z569⟩,Z1309,Z2227,Z2892⟩,⟨Z735,Z1508,Z2374,Z3390⟩,⟨(R Z921 u3 3),Z1725,(R Z2567 u58 58),Z3710⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z4032,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u7 Z1130 7),Z2025,Z2786⟩,⟨⟨Z619,Z4124,Z619,Z619⟩,Z1386,Z2278,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z786 u72 72),(R u27 Z1535 27),(R u63 Z2396 63),Z3491⟩,⟨Z979,Z1786,Z2610,Z3759⟩⟩,⟨⟨⟨Z459,Z4052,Z459,Z459⟩,Z1176,Z2124,Z2807⟩,⟨⟨(R u6 Z653 6),Z4145,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2328 u105 105) u125 125),(R u128 (R u124 Z3303 124) 128)⟩,⟨(R u65 Z830 65),(R (R Z1585 u91 91) u127 127),Z2437,Z3570⟩,⟨Z1004,Z1889,Z2651,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3873,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1060 6),(R u70 Z1944 70),Z2730⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R Z4090 u36 36) u100 100),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R (R u89 Z1263 89) u91 91),(R Z2194 u59 59),(R Z2854 u127 127)⟩,⟨(R u7 Z704 7),Z1488,Z2357,Z3352⟩,⟨Z889,(R u1 Z1656 1),(R u57 Z2502 57),Z3632⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4018,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),(R u71 Z1991 71),Z2765⟩,⟨⟨Z577,(R (R Z4108 u36 36) u100 100),Z577,Z577⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2250,(R u128 Z2902 128)⟩,⟨Z755,Z1517,Z2381,Z3422⟩,⟨Z937,(R (R Z1742 u66 66) u100 100),Z2586,Z3719⟩⟩,⟨⟨⟨Z425,Z4037,Z425,Z425⟩,(R u71 Z1146 71),(R (R Z2062 u72 72) u100 100),Z2792⟩,⟨⟨(R Z628 u69 69),Z4128,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,(R Z2297 u61 61),(R u128 Z3198 128)⟩,⟨(R Z791 u72 72),(R u63 (R u27 Z1541 27) 63),Z2409,Z3505⟩,⟨Z983,(R (R Z1797 u67 67) u100 100),(R Z2619 u59 59),Z3764⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4056,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1190,(R Z2141 u58 58),Z2813⟩,⟨⟨(R u70 Z668 70),Z4151,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u89 Z1455 89),Z2332,(R u128 (R Z3314 u127 127) 128)⟩,⟨Z847,Z1599,(R Z2459 u64 64),Z3577⟩,⟨Z1022,(R Z1900 u69 69),(R u124 Z2675 124),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3877,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1071 6),(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z540,Z4094,Z540,Z540⟩,(R (R Z1293 u25 25) u58 58),Z2205,Z2878⟩,⟨(R u71 Z720 71),Z1493,Z2361,Z3376⟩,⟨(R Z896 u66 66),(R u65 Z1679 65),Z2511,Z3651⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4022,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),(R u71 Z1999 71),Z2770⟩,⟨⟨Z590,Z4114,Z590,Z590⟩,(R (R u27 (R Z1348 u25 25) 27) u59 59),Z2256,(R u128 (R u124 Z3095 124) 128)⟩,⟨Z766,Z1523,(R u63 Z2385 63),Z3441⟩,⟨Z951,Z1746,(R (R Z2592 u113 113) u122 122),Z3733⟩⟩,⟨⟨⟨Z440,Z4041,Z440,Z440⟩,(R u71 Z1153 71),(R u57 Z2072 57),Z2797⟩,⟨⟨(R u6 Z638 6),Z4134,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u124 Z1417 124),Z2304,(R u63 Z3231 63)⟩,⟨(R u1 Z802 1),(R u63 Z1549 63),Z2415,Z3519⟩,⟨Z993,Z1866,Z2639,Z3778⟩⟩,⟨⟨⟨Z474,Z4061,Z474,Z474⟩,Z1200,Z2158,(R u63 Z2820 63)⟩,⟨⟨(R u70 Z677 70),Z4158,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u89 Z1465 89),Z2337,Z3320⟩,⟨Z858,(R Z1612 u64 64),(R u128 Z2469 128),Z3591⟩,⟨Z1032,(R u6 Z1909 6),(R u124 Z2682 124),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3881,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1086 70),(R u7 Z1965 7),Z2753⟩,⟨⟨Z556,Z4098,Z556,Z556⟩,(R u89 Z1298 89),(R (R Z2220 u105 105) u123 123),(R Z2884 u64 64)⟩,⟨(R u71 Z727 71),Z1499,Z2366,Z3384⟩,⟨Z905,Z1710,(R Z2562 u58 58),Z3690⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4026,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),(R u71 Z2004 71),Z2782⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,(R u27 Z1378 27),(R u124 Z2265 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z772,Z1529,Z2389,Z3469⟩,⟨Z966,(R (R Z1768 u3 3) u36 36),Z2600,Z3746⟩⟩,⟨⟨⟨Z450,Z4046,Z450,Z450⟩,Z1163,(R u57 Z2080 57),Z2803⟩,⟨⟨(R u6 Z647 6),Z4140,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1422 u91 91),(R (R Z2323 u105 105) u125 125),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R Z814 u25 25),Z1562,(R Z2431 u127 127),Z3563⟩,⟨Z1000,Z1879,(R Z2645 u123 123),Z3786⟩⟩,⟨⟨⟨(R u27 Z490 27),Z4080,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1213 u72 72),(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨(R u7 Z688 7),(R Z1478 u125 125),Z2342,Z3327⟩,⟨(R Z868 u2 2),(R u128 Z1628 128),Z2476,Z3598⟩,⟨Z1043,(R u6 Z1918 6),(R Z2696 u100 100),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1055 u69 69),(R u70 Z1938 70),(R Z2721 u61 61)⟩,⟨⟨Z513,Z4085,Z513,Z513⟩,(R u121 (R u89 Z1252 89) 121),Z2185,Z2844⟩,⟨(R u7 Z700 7),Z1485,Z2351,Z3337⟩,⟨Z882,(R u1 Z1650 1),(R u57 Z2496 57),Z3616⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3886,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1099 70),(R u7 Z1976 7),Z2761⟩,⟨⟨Z574,(R (R Z4105 u36 36) u100 100),Z574,Z574⟩,Z1312,Z2230,(R u128 Z2894 128)⟩,⟨Z739,Z1509,Z2376,Z3412⟩,⟨Z925,Z1727,Z2579,Z3713⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z4034,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u71 Z1139 71),(R (R Z2033 u8 8) u36 36),Z2787⟩,⟨⟨Z622,Z4125,Z622,Z622⟩,Z1387,Z2280,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z787 u72 72),(R u63 Z1538 63),(R u63 Z2398 63),Z3495⟩,⟨Z980,Z1789,(R Z2615 u59 59),Z3760⟩⟩,⟨⟨⟨Z460,Z4053,Z460,Z460⟩,Z1178,Z2126,(R u63 Z2808 63)⟩,⟨⟨(R u70 Z661 70),Z4147,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1451 u25 25) u61 61),Z2329,(R u128 (R u124 Z3307 124) 128)⟩,⟨(R u89 (R u65 Z832 65) 89),(R (R Z1586 u91 91) u127 127),Z2446,Z3572⟩,⟨Z1006,Z1890,Z2654,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3874,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u6 Z1063 6),(R u70 Z1946 70),Z2736⟩,⟨⟨Z527,Z4091,Z527,Z527⟩,Z1269,(R Z2195 u59 59),(R Z2856 u127 127)⟩,⟨(R u7 Z706 7),Z1490,Z2358,Z3372⟩,⟨(R Z892 u66 66),(R u1 Z1659 1),(R u57 Z2503 57),Z3641⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4019,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,(R u71 Z1993 71),Z2766⟩,⟨⟨Z578,(R (R Z4109 u36 36) u100 100),Z578,Z578⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u124 Z2252 124),Z2908⟩,⟨Z758,Z1518,Z2382,Z3424⟩,⟨(R (R Z945 u67 67) u91 91),(R (R Z1743 u66 66) u100 100),(R (R Z2588 u113 113) u122 122),Z3721⟩⟩,⟨⟨⟨Z431,Z4038,Z431,Z431⟩,(R u71 Z1148 71),(R (R Z2063 u72 72) u100 100),Z2793⟩,⟨⟨(R Z631 u69 69),Z4130,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u124 Z1414 124),(R Z2299 u61 61),(R u128 Z3199 128)⟩,⟨Z792,(R u63 Z1543 63),Z2410,Z3510⟩,⟨Z987,Z1852,(R Z2620 u59 59),Z3765⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4057,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1191,(R Z2142 u58 58),(R u63 Z2814 63)⟩,⟨⟨(R u70 Z670 70),Z4153,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,Z2333,Z3317⟩,⟨Z849,(R Z1609 u64 64),(R Z2460 u64 64),Z3578⟩,⟨(R Z1025 u5 5),(R Z1901 u69 69),Z2677,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3878,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1073 6),(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨Z550,Z4095,Z550,Z550⟩,(R (R Z1294 u25 25) u58 58),Z2214,(R Z2880 u64 64)⟩,⟨(R u71 Z721 71),Z1494,Z2362,Z3378⟩,⟨Z898,(R (R Z1687 u105 105) u113 113),Z2541,Z3661⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4023,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R u71 Z2000 71),Z2771⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,Z1375,(R u124 Z2259 124),(R u128 (R u124 Z3096 124) 128)⟩,⟨Z768,Z1525,Z2386,Z3443⟩,⟨Z952,Z1757,(R Z2593 u122 122),Z3735⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4042,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1155 71),(R u57 Z2074 57),Z2800⟩,⟨⟨(R u6 Z641 6),Z4135,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u124 Z1419 124),Z2306,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u1 Z804 1),(R u63 Z1550 63),Z2419,Z3522⟩,⟨Z996,Z1869,(R (R Z2641 u113 113) u123 123),Z3780⟩⟩,⟨⟨⟨(R u27 Z477 27),Z4077,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1202,Z2161,(R u63 Z2821 63)⟩,⟨⟨(R u70 Z679 70),Z4160,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u89 Z1466 89),Z2339,Z3321⟩,⟨Z860,(R Z1613 u64 64),(R u128 Z2471 128),Z3593⟩,⟨Z1035,(R u6 Z1912 6),(R u124 Z2684 124),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3882,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1089 70),(R u7 Z1967 7),Z2754⟩,⟨⟨Z563,Z4100,Z563,Z563⟩,(R u89 Z1301 89),(R (R Z2222 u105 105) u123 123),(R Z2885 u64 64)⟩,⟨(R u71 Z729 71),Z1500,Z2367,Z3385⟩,⟨(R u27 Z907 27),(R (R Z1715 u2 2) u36 36),(R Z2563 u58 58),Z3696⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4027,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),Z2005,Z2783⟩,⟨⟨Z610,Z4119,Z610,Z610⟩,(R u27 Z1380 27),(R u124 Z2268 124),Z3158⟩,⟨Z777,Z1530,(R u63 Z2390 63),Z3472⟩,⟨Z973,(R (R Z1769 u3 3) u36 36),Z2604,Z3749⟩⟩,⟨⟨⟨Z451,Z4049,Z451,Z451⟩,Z1168,(R u57 Z2081 57),Z2804⟩,⟨⟨(R u6 Z648 6),Z4141,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R (R Z2325 u105 105) u125 125),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u65 Z821 65),Z1563,(R Z2432 u127 127),Z3564⟩,⟨Z1001,Z1883,(R (R Z2646 u113 113) u123 123),Z3787⟩⟩,⟨⟨⟨(R u27 Z493 27),Z4081,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1214 u72 72),(R (R Z2168 u105 105) u122 122),Z2835⟩,⟨(R u7 Z691 7),Z1481,Z2343,Z3328⟩,⟨Z873,Z1634,(R u128 Z2477 128),Z3602⟩,⟨Z1045,(R u6 Z1920 6),Z2700,Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825355 ok1825355)
