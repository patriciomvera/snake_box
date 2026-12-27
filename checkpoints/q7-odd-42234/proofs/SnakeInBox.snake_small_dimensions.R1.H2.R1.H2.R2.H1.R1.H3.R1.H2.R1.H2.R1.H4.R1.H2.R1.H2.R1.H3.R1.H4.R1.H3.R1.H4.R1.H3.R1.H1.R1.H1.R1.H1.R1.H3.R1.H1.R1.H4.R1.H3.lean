import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2115161 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 10201735192) (lf 286739) (lf 286739)) (lf 129204361715875) (lf 16040730831) (lf 1657386792661942320)) (node (node (lf 270353) (lf 117659824472116) (lf 270353) (lf 270353)) (lf 103915996881045) (lf 119311441666201) (lf 3416479)) (node (node (lf 119307280507017) (lf 136354072559706) (lf 119307280507017) (lf 119307280507017)) (lf 4228341815) (lf 140202699579551) (lf 3391829)) (node (lf 12013838499) (lf 118210990497987) (lf 130307900334283) (lf 10201636888))) (node (node (node (lf 1122437) (lf 14630920282) (lf 1122437) (lf 1122437)) (lf 15906218155) (lf 123709085556937) (lf 15168323762)) (node (node (lf 12013723795) (lf 12214648886) (lf 12013723795) (lf 12013723795)) (lf 450613) (lf 14967070931) (lf 3244303)) (node (node (lf 102815008776339) (lf 17046683750) (lf 102815008776339) (lf 102815008776339)) (lf 1144019321196298414) (lf 17248821465) (lf 3473761)) (node (lf 125905424130211) (lf 119310502125705) (lf 59930565189709) (lf 15033475168))) (node (node (node (lf 7379382255801213173892) (lf 98966247473176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 22817710148) (lf 2105581)) (node (node (lf 117110136283283) (lf 116561655005256) (lf 117110136283283) (lf 117110136283283)) (lf 991257) (lf 1843413) (lf 3326245)) (node (lf 12684861589) (lf 15235342531) (lf 130307766132963) (lf 3506539)) (node (lf 56628540153895) (lf 120410416455883) (lf 15906676941) (lf 10200743943))) (node (node (node (lf 253969) (lf 102265856147496) (lf 253969) (lf 253969)) (lf 797232803100295312) (lf 122610110882003) (lf 17249067257)) (node (node (lf 100615582834835) (lf 131955623329876) (lf 100615582834835) (lf 100615582834835)) (lf 855787295844155546) (lf 69825498701855) (lf 3342661)) (node (lf 1318945) (lf 125907840344261) (lf 132506789388489) (lf 3187075)) (node (lf 128104984289447) (lf 13758980293) (lf 132507192090799) (lf 14630838362)))) (node (node (node (node (lf 1597573) (lf 12080783412) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 14966972615) (lf 141303419347177)) (node (node (lf 1319057) (lf 12080431156) (lf 1319057) (lf 1319057)) (lf 846776247694688404) (lf 119311307448473) (lf 3547567)) (node (node (lf 972865490711134356) (lf 128657893703776) (lf 972865490711134356) (lf 972865490711134356)) (lf 8523341879) (lf 9371954918371161129118) (lf 3359063)) (node (lf 15235080355) (lf 963883583378350214) (lf 131407411962027) (lf 12214902838))) (node (node (node (lf 73735) (lf 15302008932) (lf 73735) (lf 73735)) (lf 12684992677) (lf 8855446076609772716176) (lf 140754200363224)) (node (node (lf 7748434236364146507923) (lf 139650191573046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 450601) (lf 14698569883) (lf 3522835)) (node (node (lf 837756402579759250) (lf 136355548954736) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371806279240076607646) (lf 15772459235) (lf 3391845)) (node (lf 99517413531813) (lf 128107668906181) (lf 132507057873125) (lf 1089638))) (node (node (node (lf 630801) (lf 116558433779736) (lf 630801) (lf 630801)) (lf 12819226791) (lf 119311307530437) (lf 17181802684)) (node (node (lf 117110136348821) (lf 125357748158536) (lf 117110136348821) (lf 117110136348821)) (lf 11584834534455803985946) (lf 1745101) (lf 3195179)) (node (lf 86441664369572614550798358) (lf 1613893) (lf 130307766132901) (lf 3441009)) (node (lf 88858040197222780681601030) (lf 120410416439491) (lf 62129856929895) (lf 12080021511))) (node (node (node (lf 1302673) (lf 119858042454056) (lf 1302673) (lf 1302673)) (lf 12282405043) (lf 122609976533143) (lf 141304358969569)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 4094124085) (lf 140202833862875) (lf 3375433)) (node (lf 6509830169) (lf 8412634141899923931268) (lf 128108474212521) (lf 3309947)) (node (lf 1044931881915957412) (lf 1712333) (lf 140203773485231) (lf 15301927012)))) (node (node (node (node (lf 1335443) (lf 12483436602) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 105015642841239) (lf 136904298930329) (lf 3178765)) (node (node (lf 1269787) (lf 15301656676) (lf 1269787) (lf 1269787)) (lf 105015911309487) (lf 53332689952801) (lf 3490135)) (node (lf 1351717) (lf 1477224663142154308) (lf 1071986469458690218) (lf 13422862408))) (node (node (node (lf 1122439) (lf 15704662122) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 14295916691) (lf 140754200363224)) (node (node (lf 46732801122323) (lf 119859250413626) (lf 46732801122323) (lf 46732801122323)) (lf 8120623145) (lf 15101288661) (lf 3277079)) (node (lf 2214830101) (lf 1597507) (lf 15772442787) (lf 3359079)) (node (lf 6641602578041397330052) (lf 7969930299079227113608) (lf 15906726117) (lf 16107217008))) (node (node (node (lf 1679505) (lf 125354526933016) (lf 1679505) (lf 1679505)) (lf 1450033) (lf 14564368533) (lf 141304358887615)) (node (node (lf 7822230220957885309060) (lf 136352864600136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103916399648939) (lf 53332690034775) (lf 3359035)) (node (lf 14966595743) (lf 55531042086981) (lf 1044961022799544484) (lf 3252619)) (node (lf 783718705347707014) (lf 981897982156300482) (lf 62129856897103) (lf 12482723847))) (node (node (node (lf 1433735) (lf 128654135607336) (lf 1433735) (lf 1433735)) (lf 12550856883) (lf 999917878962077846) (lf 1157564758855909600)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 103916399665309) (lf 140202833862863) (lf 3490121)) (node (lf 1008894837821472912) (lf 47833655337027) (lf 136904835670185) (lf 3441023)) (node (lf 1400875) (lf 1695823) (lf 1144046262788145326) (lf 15704580202)))) (node (node (node (node (lf 73733) (lf 14228267092) (lf 73733) (lf 73733)) (lf 90673421238059478307651620) (lf 62128917192781) (lf 9445818463007429755056)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 104465887019158) (lf 9150593986187843240088) (lf 3293453)) (node (node (lf 102815008792731) (lf 139653278580836) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866527) (lf 1585320401457250336) (lf 3318163)) (node (lf 55528894341157) (lf 119310502125765) (lf 1941613) (lf 14362386518))) (node (node (node (lf 40134926082057) (lf 16644186232) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 14698569923) (lf 876635)) (node (node (lf 83417800140907063963435012) (lf 128655343566906) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8120606761) (lf 14698586269) (lf 3178789)) (node (lf 1286299) (lf 13624713411) (lf 195720318328900) (lf 3506535)) (node (lf 8412526040113757855876) (lf 8560262142083443753096) (lf 15906726061) (lf 17046741118))) (node (node (node (lf 1417373) (lf 136349643374616) (lf 1417373) (lf 1417373)) (lf 97318524526761) (lf 188022797295686) (lf 140754603065534)) (node (node (lf 47830836371475) (lf 123159530176596) (lf 47830836371475) (lf 47830836371475)) (lf 105015911211163) (lf 53332690001999) (lf 3522881)) (node (lf 12819095703) (lf 117111478853827) (lf 196819964190758) (lf 3449251)) (node (lf 1384489) (lf 5167996997) (lf 69826438324327) (lf 14227767303))) (node (node (node (lf 1695919) (lf 100067638165556) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 119311441764505) (lf 3219847)) (node (node (lf 7896026205551422750854) (lf 125358956118106) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685058221) (lf 122610245099679) (lf 3178833)) (node (lf 2886000675) (lf 56630687883331) (lf 1117024664621220008) (lf 1187845)) (node (lf 102815948431523) (lf 7449862223) (lf 62129856716849) (lf 16644104312))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274616849) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 13893198023) (lf 1657386792527724592)) (node (node (lf 401425) (lf 119858847760436) (lf 401425) (lf 401425)) (lf 103366241173668) (lf 136903762043033) (lf 3449251)) (node (node (lf 119307280490633) (lf 139652607492186) (lf 119307280490633) (lf 119307280490633)) (lf 4228341791) (lf 9371954918371161194702) (lf 3424597)) (node (lf 15235063971) (lf 118211393167559) (lf 130307900334251) (lf 11275378728))) (node (node (node (lf 1220741) (lf 15033171985) (lf 1220741) (lf 1220741)) (lf 11879686309) (lf 132506252353737) (lf 2039929)) (node (node (lf 14161207443) (lf 128655075131446) (lf 14161207443) (lf 14161207443)) (lf 3691421737) (lf 14967070923) (lf 3260687)) (node (node (lf 120407194820755) (lf 131957099724906) (lf 120407194820755) (lf 120407194820755)) (lf 1144019321196298398) (lf 17248821409) (lf 3490145)) (node (lf 99517413499043) (lf 128106595147913) (lf 59930565189677) (lf 15301640197))) (node (node (node (lf 7379454313395251101828) (lf 100065759117336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745452199) (lf 22817710100) (lf 17248919741)) (node (node (lf 99516339658901) (lf 117661166649416) (lf 99516339658901) (lf 99516339658901)) (lf 8120508441) (lf 15101239453) (lf 3162407)) (node (lf 1286293) (lf 14161633475) (lf 128108474425541) (lf 3285391)) (node (lf 56628003266595) (lf 129206509478091) (lf 15906676909) (lf 10201653272))) (node (node (node (lf 385041) (lf 109962437656616) (lf 385041) (lf 385041)) (lf 1080961229026328720) (lf 119311441748119) (lf 17249067249)) (node (node (lf 118207768879251) (lf 136353669906516) (lf 118207768879251) (lf 118207768879251)) (lf 846779546229620890) (lf 69825364451415) (lf 3162439)) (node (lf 53328528793629) (lf 125908377215173) (lf 132506789388457) (lf 3195259)) (node (lf 128104447402121) (lf 1679563) (lf 140203907735759) (lf 15033171975)))) (node (node (node (node (lf 1204359) (lf 12214255633) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 16040714439) (lf 141303419314385)) (node (node (lf 1450129) (lf 128654940913716) (lf 1450129) (lf 1450129)) (lf 103366241058964) (lf 136903762026649) (lf 3383707)) (node (node (lf 972861642219094152) (lf 131956428636256) (lf 972861642219094152) (lf 972861642219094152)) (lf 8523341871) (lf 9371954918370892693662) (lf 3408215)) (node (lf 12013887651) (lf 963883583311200390) (lf 131407411765419) (lf 12482723845))) (node (node (node (lf 188423) (lf 835601) (lf 188423) (lf 188423)) (lf 15906218149) (lf 14430150867) (lf 17181909224)) (node (node (lf 1220629) (lf 109963645616186) (lf 1220629) (lf 1220629)) (lf 450585) (lf 14698504347) (lf 3195157)) (node (node (lf 981871590655615122) (lf 139654083887216) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228259873) (lf 15369789635) (lf 3424613)) (node (lf 125905692598437) (lf 128106595131529) (lf 16175177963) (lf 15704342533))) (node (node (node (lf 9887797121271134814212) (lf 117657945423896) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 14295916741) (lf 2089087)) (node (node (lf 6641530511650192507012) (lf 13422608456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105016045559987) (lf 1745053) (lf 3309867)) (node (lf 10805829787) (lf 55531042021443) (lf 128108474179749) (lf 3457393)) (node (lf 100616656707747) (lf 129206509461699) (lf 69826572574827) (lf 12080701492))) (node (node (node (lf 1433745) (lf 123156577386536) (lf 1433745) (lf 1433745)) (lf 12550840499) (lf 999917878962176198) (lf 17249018097)) (node (node (lf 100615985488019) (lf 125358687682646) (lf 100615985488019) (lf 100615985488019)) (lf 4094124061) (lf 123710025162959) (lf 3408201)) (node (lf 123705863954585) (lf 8412670172895966150788) (lf 136905372803273) (lf 3416479)) (node (lf 1044928033423917192) (lf 1679557) (lf 1144046262788374734) (lf 835591)))) (node (node (node (node (lf 1597587) (lf 13422362641) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 62128917192783) (lf 8892402629997261095088)) (node (node (lf 1812127763) (lf 102266795671606) (lf 1812127763) (lf 1812127763)) (lf 100617327796375) (lf 136903761928345) (lf 3195149)) (node (node (lf 17044376608787) (lf 128658162139236) (lf 17044376608787) (lf 17044376608787)) (lf 105015911309471) (lf 193520556818512) (lf 3359067)) (node (lf 55528357404707) (lf 1477220814650114056) (lf 1071986469458493610) (lf 14227767301))) (node (node (node (lf 1237127) (lf 16107044881) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 14698602707) (lf 1040491)) (node (node (lf 46731190542357) (lf 123157785346106) (lf 46731190542357) (lf 46731190542357)) (lf 434217) (lf 1843419) (lf 3162395)) (node (lf 10805813403) (lf 4765294659) (lf 1053967672365564066) (lf 3408231)) (node (lf 8412490009117514285188) (lf 8560226109437932765320) (lf 130307900350669) (lf 16643981317))) (node (node (node (lf 1286277) (lf 10201382936) (lf 1286277) (lf 1286277)) (lf 7583703087) (lf 14295802005) (lf 141304358756543)) (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (lf 103916399583387) (lf 53332690034767) (lf 3391803)) (node (lf 10671579287) (lf 97926090784102505085681668) (lf 1062975421309026468) (lf 3375481)) (node (lf 819747502366670982) (lf 1053955576194228418) (lf 62129856897071) (lf 12483354682))) (node (node (node (lf 1695879) (lf 131952670539816) (lf 1695879) (lf 1695879)) (lf 12282388643) (lf 999917328870719638) (lf 3162371)) (node (node (lf 6715326495144419672198) (lf 136353804124246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12685107381) (lf 140202833862815) (lf 3162443)) (node (lf 1008894837687255184) (lf 47834058006599) (lf 1117024664621449416) (lf 3473791)) (node (lf 10994520702001000833058) (lf 5436465223) (lf 1144045712696787118) (lf 16107044871)))) (node (node (node (node (lf 172037) (lf 14362001425) (lf 172037) (lf 172037)) (lf 11879686315) (lf 62128917192777) (lf 1859795)) (node (node (lf 12013707411) (lf 119858981978166) (lf 12013707411) (lf 12013707411)) (lf 100617260679318) (lf 9150593986187708924056) (lf 3326221)) (node (node (lf 120407194837147) (lf 15704342630) (lf 120407194837147) (lf 120407194837147)) (lf 140200551833775) (lf 193520556703776) (lf 3375457)) (node (lf 88253503491431971867082756) (lf 128106595147973) (lf 62129722712165) (lf 14630469637))) (node (node (node (lf 79790579942186610048679940) (lf 17046683665) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 14698569875) (lf 876603)) (node (node (lf 99516071190675) (lf 131953878499386) (lf 99516071190675) (lf 99516071190675)) (lf 8120606745) (lf 1794253) (lf 3195173)) (node (lf 10805813397) (lf 14161584323) (lf 195720318328868) (lf 3359083)) (node (lf 1368103) (lf 1663051) (lf 16175177957) (lf 1187847))) (node (node (node (lf 1679517) (lf 139648178307096) (lf 1679517) (lf 1679517)) (lf 132503030849709) (lf 188022797295638) (lf 140754602934462)) (node (node (lf 47832446984211) (lf 125358553464916) (lf 47832446984211) (lf 47832446984211)) (lf 102816351084699) (lf 69825498701911) (lf 3547567)) (node (lf 14966579351) (lf 125907571876035) (lf 196819494158374) (lf 3473785)) (node (lf 2751782949) (lf 5436448837) (lf 69826438291503) (lf 14228185172))) (node (node (node (lf 927837191354318982) (lf 102266661453876) (lf 927837191354318982) (lf 927837191354318982)) (lf 6863008549520194945170) (lf 136904298930391) (lf 3227907)) (node (node (lf 1253401) (lf 14630568026) (lf 1253401) (lf 1253401)) (lf 12685058205) (lf 140202699612367) (lf 3211601)) (node (lf 1306066984232058915) (lf 56630687948871) (lf 1925227) (lf 1089553)) (node (lf 129204227498147) (lf 14027448523) (lf 62129722499121) (lf 17046683655))))) (node (node (node (node (node (lf 1204357) (lf 11275477032) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 14966972619) (lf 132507192107241)) (node (node (lf 663569) (lf 123157382692916) (lf 663569) (lf 663569)) (lf 103366241173652) (lf 136904298930389) (lf 3482023)) (node (node (lf 720660063086346376) (lf 125359358771296) (lf 720660063086346376) (lf 720660063086346376)) (lf 8523341883) (lf 8265145767599913156766) (lf 3473749)) (node (lf 11476983971) (lf 118211393151171) (lf 130307900137643) (lf 12080021509))) (node (node (node (lf 1351813) (lf 15033573472) (lf 1351813) (lf 1351813)) (lf 12685025453) (lf 8265082710607389065360) (lf 3080313)) (node (node (lf 12013756563) (lf 131953610063926) (lf 12013756563) (lf 12013756563)) (lf 3691421721) (lf 14967070875) (lf 3293455)) (node (node (lf 120409073901723) (lf 136355146301546) (lf 120409073901723) (lf 120409073901723)) (lf 1144019321196232862) (lf 141302345441441) (lf 3514795)) (node (lf 125905692565667) (lf 119311039013061) (lf 62129722662989) (lf 15301910628))) (node (node (node (lf 237585) (lf 102264782405656) (lf 237585) (lf 237585)) (lf 12819226795) (lf 186922681532436) (lf 2105533)) (node (node (lf 117108525703317) (lf 119860189937736) (lf 117108525703317) (lf 117108525703317)) (lf 1531963) (lf 1843405) (lf 3227943)) (node (lf 1548445) (lf 15235375299) (lf 128108474425509) (lf 3375473)) (node (lf 56628540137507) (lf 129206375243971) (lf 8855504637150434525356) (lf 11274616839))) (node (node (node (lf 647185) (lf 116559507521576) (lf 647185) (lf 647185)) (lf 1080961229026295952) (lf 122610110881943) (lf 17249067233)) (node (node (lf 100615985504407) (lf 139652204838996) (lf 100615985504407) (lf 100615985504407)) (lf 855786745484361882) (lf 69825364418591) (lf 3211591)) (node (lf 6509830175) (lf 125908377247941) (lf 136904835899593) (lf 3219847)) (node (lf 128104447385737) (lf 15906480331) (lf 140203907735727) (lf 15033491552)))) (node (node (node (node (lf 1335431) (lf 12215001142) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 16040845519) (lf 141303419314353)) (node (node (lf 1712273) (lf 131953475846196) (lf 1712273) (lf 1712273)) (lf 1499191) (lf 136904298930377) (lf 3178761)) (node (node (lf 972865490711134344) (lf 136354475212896) (lf 972865490711134344) (lf 972865490711134344)) (lf 8523341855) (lf 9371950412022486253726) (lf 3424599)) (node (lf 15235113123) (lf 1646665) (lf 129207851638955) (lf 12483338298))) (node (node (node (lf 319495) (lf 1187942) (lf 319495) (lf 319495)) (lf 15906349229) (lf 14698586323) (lf 17181909208)) (node (node (lf 46730922074131) (lf 116560715481146) (lf 46730922074131) (lf 46730922074131)) (lf 991287) (lf 122610245066907) (lf 3227925)) (node (node (lf 981886983952629915) (lf 139654620758136) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094042145) (lf 15369789603) (lf 3457381)) (node (lf 125906229469349) (lf 128107668906121) (lf 132507057873101) (lf 15704563818))) (node (node (node (lf 1286289) (lf 119856968712216) (lf 1286289) (lf 1286289)) (lf 16040583343) (lf 14295916693) (lf 1720444884026638398)) (node (node (lf 7822122132367603810436) (lf 128656283091016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105016045559979) (lf 1008926177527169180) (lf 3391789)) (node (lf 10805829783) (lf 55530505183301) (lf 1062977070778040516) (lf 3482023)) (node (lf 100617059377319) (lf 129207314800843) (lf 62129856929871) (lf 12214255623))) (node (node (node (lf 1695889) (lf 125355600674856) (lf 1695889) (lf 1695889)) (lf 12148170915) (lf 999917878962176150) (lf 17249018081)) (node (node (lf 118208171532435) (lf 14362132566) (lf 118208171532435) (lf 118208171532435)) (lf 4094074925) (lf 140202833862871) (lf 3424585)) (node (lf 123705863938201) (lf 8412670172896167501956) (lf 136905372803241) (lf 3359103)) (node (lf 1044931881915957384) (lf 15906480325) (lf 1144046262788374702) (lf 1106022)))) (node (node (node (node (lf 1597603) (lf 13422960712) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 53331750395977) (lf 9445818464107209818288)) (node (node (lf 1234000593027235859) (lf 109963377180726) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 105015642742935) (lf 9150593986187843240136) (lf 3244301)) (node (node (lf 32437539397651) (lf 131956697071716) (lf 32437539397651) (lf 32437539397651)) (lf 140200551866551) (lf 193520556818464) (lf 3391835)) (node (lf 55528894275619) (lf 1477224663142154248) (lf 1062978719843958954) (lf 14228168788))) (node (node (node (lf 1368199) (lf 16107315312) (lf 1368199) (lf 1368199)) (lf 3154468903) (lf 14430134467) (lf 1040475)) (node (node (lf 46732801155093) (lf 125356808634426) (lf 46732801155093) (lf 46732801155093)) (lf 434201) (lf 14698586317) (lf 3490079)) (node (lf 10537361557) (lf 5033730115) (lf 1876069) (lf 3424615)) (node (lf 8412526037914533249156) (lf 8560262138234951729288) (lf 130307900350637) (lf 16644087928))) (node (node (node (lf 1417349) (lf 128653061865496) (lf 1417349) (lf 1417349)) (lf 7583703085) (lf 972894631594852500) (lf 140203773386943)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 105015911276715) (lf 69825498701915) (lf 3350935)) (node (lf 12819095707) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 3408249)) (node (lf 819750800968704134) (lf 1679437) (lf 69826572574799) (lf 13422362631))) (node (node (node (lf 1433759) (lf 136350717116456) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 119311441764553) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 139652339056726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685107373) (lf 122610245099727) (lf 3195211)) (node (lf 1335331) (lf 56630151028807) (lf 1117024664621449384) (lf 3506559)) (node (lf 102816082665643) (lf 5302214727) (lf 1974385) (lf 16107233392)))) (node (node (node (node (lf 303109) (lf 14362484822) (lf 303109) (lf 303109)) (lf 11611234469) (lf 101553310987325458780586000) (lf 1859763)) (node (node (lf 14161191059) (lf 123157516910646) (lf 14161191059) (lf 14161191059)) (lf 104465886920854) (lf 1794139) (lf 3162383)) (node (node (lf 102814874558611) (lf 16107044966) (lf 102814874558611) (lf 102814874558611)) (lf 140200551833759) (lf 15101321433) (lf 3408225)) (node (lf 95119098552483) (lf 128107132035271) (lf 62129722712141) (lf 14630821978))) (node (node (node (lf 110512261243017) (lf 17046839422) (lf 110512261243017) (lf 110512261243017)) (lf 11879702699) (lf 8043744303020015894674) (lf 745531)) (node (node (lf 117108257235091) (lf 136351925076026) (lf 117108257235091) (lf 117108257235091)) (lf 335897) (lf 1794205) (lf 3227941)) (node (lf 12684894365) (lf 15235326147) (lf 195719848296484) (lf 3391851)) (node (lf 56627600613411) (lf 12175256455500821782594) (lf 16175177933) (lf 1105937))) (node (node (node (lf 1679533) (lf 98967321215016) (lf 1679533) (lf 1679533)) (lf 132503030849705) (lf 188022327394326) (lf 1153061708313116862)) (node (node (lf 47832447049751) (lf 14227914836) (lf 47832447049751) (lf 47832447049751)) (lf 855787295844221098) (lf 53332690001951) (lf 3178821)) (node (lf 14966841503) (lf 125907840311491) (lf 1612349146650951718) (lf 3506553)) (node (lf 92919941079177) (lf 7315497029) (lf 140203907735787) (lf 14362001415))) (node (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 123709622509721) (lf 3326211)) (node (node (lf 18143619768341) (lf 128657491050586) (lf 18143619768341) (lf 18143619768341)) (lf 851282596235411612) (lf 140202699612319) (lf 3342673)) (node (lf 11208532131) (lf 98530627489893313900199942) (lf 13355938164705535279146) (lf 1187973)) (node (lf 129205167038635) (lf 14027448519) (lf 1657386792662171728) (lf 17046757502))))) (node (node (node (node (node (lf 1335429) (lf 12080021521) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 16040714443) (lf 141303419363561)) (node (node (lf 1187977) (lf 125356405981236) (lf 1187977) (lf 1187977)) (lf 99517749035156) (lf 136903762026697) (lf 3514795)) (node (node (lf 7969714099905612644488) (lf 15033221216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228309023) (lf 9371954918371161194654) (lf 3490133)) (node (lf 12013854883) (lf 927851487757353094) (lf 131407411962059) (lf 12080685108))) (node (node (node (lf 1613957) (lf 15301640209) (lf 1613957) (lf 1613957)) (lf 15906250925) (lf 8855446076609906966672) (lf 141303956185305)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (lf 8120623157) (lf 14698569931) (lf 3326223)) (node (node (lf 120409073868947) (lf 139653681234026) (lf 120409073868947) (lf 120409073868947)) (lf 1144019320927797406) (lf 9445746397715736690848) (lf 3375461)) (node (lf 125906229436579) (lf 128107132035269) (lf 62129722662957) (lf 835589))) (node (node (node (lf 368657) (lf 109961363914776) (lf 368657) (lf 368657)) (lf 16040452267) (lf 186922681532436) (lf 1941693)) (node (node (lf 117110136316053) (lf 123158724870216) (lf 117110136316053) (lf 117110136316053)) (lf 4228341803) (lf 1843357) (lf 3309863)) (node (lf 1302559) (lf 8338874188302428700867) (lf 130307766132933) (lf 3408241)) (node (lf 56628540203047) (lf 129207314784459) (lf 1957999) (lf 11275395112))) (node (node (node (lf 9961593105864873607174) (lf 117659019165736) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1080961228892078224) (lf 119311441649815) (lf 141304358969585)) (node (node (lf 118208171548823) (lf 119861129461846) (lf 118208171548823) (lf 118208171548823)) (lf 1548349) (lf 123710025195735) (lf 3227975)) (node (lf 6509830173) (lf 7822338331541218279556) (lf 136904835899561) (lf 3277179)) (node (lf 792726454291169416) (lf 14027432133) (lf 140203773485263) (lf 15301640199)))) (node (node (node (node (lf 1597575) (lf 12482723857) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 8781650092566125297862) (lf 9445818464107210014928)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 105015642841255) (lf 123709622395033) (lf 3227913)) (node (node (lf 972865490711117960) (lf 139653010145376) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216672799) (lf 1843297) (lf 3473751)) (node (lf 8338730055520019054755) (lf 44535120453701) (lf 1071986469458690250) (lf 13422362629))) (node (node (node (lf 581639) (lf 15704342545) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 14295916739) (lf 16712007896)) (node (node (lf 46731190509587) (lf 117660227125306) (lf 46731190509587) (lf 46731190509587)) (lf 3691323417) (lf 999919527894007962) (lf 3211543)) (node (lf 1286173) (lf 1441185969645944864) (lf 15772442819) (lf 3506533)) (node (lf 125906229502117) (lf 8560262142083443769540) (lf 132507057873069) (lf 16107044869))) (node (node (node (lf 1417361) (lf 123155503644696) (lf 1417361) (lf 1417361)) (lf 8781505959783715651750) (lf 14564368581) (lf 141304358887647)) (node (node (lf 7822230220957683957892) (lf 131954818023496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105016045559963) (lf 1826911) (lf 3440941)) (node (lf 12819112095) (lf 55531042054213) (lf 1062977070778040484) (lf 3506545)) (node (lf 100617059360931) (lf 129207314768067) (lf 69826572574823) (lf 12214919222))) (node (node (node (lf 1302663) (lf 11275124776) (lf 1302663) (lf 1302663)) (lf 12148170899) (lf 972895731106496662) (lf 17248952545)) (node (node (lf 118209782145171) (lf 128657222615126) (lf 118209782145171) (lf 118209782145171)) (lf 103916399665325) (lf 123710025162911) (lf 3457353)) (node (lf 1008894837821505680) (lf 1630279) (lf 132506789159081) (lf 3383707)) (node (lf 1044931881915941000) (lf 1941709) (lf 1080995317913600174) (lf 15704342535)))) (node (node (node (node (lf 873787397950718084) (lf 14227767313) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234853) (lf 62127843418185) (lf 9445818464106941382832)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (lf 104465887019174) (lf 8265118743802991411352) (lf 3260685)) (node (node (lf 10404224882845128286226) (lf 136354743648356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200551866543) (lf 1585320401457250336) (lf 3440987)) (node (lf 55528894308389) (lf 1477224663142137864) (lf 1071985919098699946) (lf 14362001413))) (node (node (node (lf 1630343) (lf 16643981329) (lf 1630343) (lf 1630343)) (lf 7449468971) (lf 14430134419) (lf 1040443)) (node (node (lf 46732801187861) (lf 12483084346) (lf 46732801187861) (lf 46732801187861)) (lf 991285) (lf 1794261) (lf 3391779)) (node (lf 12684861595) (lf 13356277955) (lf 59930162274341) (lf 3457383)) (node (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 15906726093) (lf 17046683653))) (node (node (node (lf 1679493) (lf 131951596797976) (lf 1679493) (lf 1679493)) (lf 7583703081) (lf 1761367) (lf 140754603065566)) (node (node (lf 47832447000599) (lf 119860995244116) (lf 47832447000599) (lf 47832447000599)) (lf 105015911276699) (lf 53332690034719) (lf 3440961)) (node (lf 14966579355) (lf 112713432342723) (lf 196819964190790) (lf 3424633)) (node (lf 819750800901554310) (lf 5436448843) (lf 69826572574767) (lf 13422878792))) (node (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 136903762043093) (lf 3195139)) (node (node (lf 7896026205551489900678) (lf 123159932829786) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685107357) (lf 140202699612375) (lf 3342667)) (node (lf 2617548835) (lf 56630687899719) (lf 1080992018976014504) (lf 1106053)) (node (lf 129204361732267) (lf 6375989323) (lf 62129856946257) (lf 16643981319)))) (node (node (node (node (lf 565253) (lf 14630469649) (lf 565253) (lf 565253)) (lf 12684992683) (lf 101553901283135817486237712) (lf 1728691)) (node (node (lf 10403111059) (lf 125356540198966) (lf 10403111059) (lf 10403111059)) (lf 855784546461073558) (lf 1558297154224209946) (lf 3211535)) (node (node (lf 120409073885339) (lf 16643981414) (lf 120409073885339) (lf 120409073885339)) (lf 860289795624386718) (lf 17248821471) (lf 3440993)) (node (lf 99517145063587) (lf 128107668906183) (lf 62129722712109) (lf 15033171973))) (node (node (node (lf 6198790635083801870468) (lf 92369177608216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 1744981) (lf 1702429935492874298)) (node (node (lf 99516339626131) (lf 139650460008506) (lf 99516339626131) (lf 99516339626131)) (lf 991273) (lf 15101239501) (lf 3309861)) (node (lf 1319069) (lf 13624729795) (lf 1603340847750348836) (lf 3441003)) (node (lf 56628003282983) (lf 12175328513094859710530) (lf 16175177901) (lf 1187975))) (node (node (node (lf 918828892453732484) (lf 100066832859176) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030833321) (lf 1540282755446259734) (lf 140203706269886)) (node (node (lf 84022336846697872777953286) (lf 128657088397396) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855787295844221082) (lf 69825498701903) (lf 3195205)) (node (lf 8191210140627843104918) (lf 125908377182403) (lf 136905372803301) (lf 3539321)) (node (lf 128104447402149) (lf 14027432139) (lf 132507192090831) (lf 14362402902))) (node (node (node (lf 139273) (lf 116560312827956) (lf 139273) (lf 139273)) (lf 3557072917) (lf 136903762043081) (lf 3350935)) (node (node (lf 119307280507029) (lf 131956025983066) (lf 119307280507029) (lf 119307280507029)) (lf 1564735) (lf 140202699579599) (lf 3375445)) (node (lf 11476967587) (lf 98531217785703672605851654) (lf 131407546245291) (lf 10200743941)) (node (lf 102816082649251) (lf 14966989007) (lf 1657386792662171696) (lf 10200743953))))))
set_option maxRecDepth 524288 in
private def p2115161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45e097890f104a1f944b982030d6601ec18c841d0b16197c26783bb0afe196433088e9121a18943a9868b0e12116c327815b02a2055c46c8117120a16342c2820503fa1e84322844108860b7c1a480ab04e209ac2a9854d113a06c406b81e5020a213a359c3bb11b204bc4878973083a045c4828585040a07f441287e50f420f0c1e5805f002e0bdc08e82790c920b7c3308315126e24322bfc58b0b1a080c10288250fca1e8449e857f00f6100c1e5840508e6005c05086208aff0c64280865e877710744b981fd104a1e841f184cb00bd04be20e897303fa20943d0863511ee0f1c4c44117904a25cc20e81fd0f42045c17b8978822f25cc20e858b040620943f2811706320c5403d889d080a260c32b411792e610740fe88250f420f8c02f8139097a23dc097857f0b160eec10181f1058a1f94411879f0cb20b7c32f86610cc609ac2678405121a242c442807b08861104312814701620d443a987550d161a0438986cd093e045c35986750d22012c2d382ed0332095410c457f92e610742c5820303fa20943f287a107c6017c25e88f70c6a243c32786590cae0c642bf464f8e021a043aa86250cc224322bfc40500f510764b9820503fa20943f287a112fa193c30d861f12ea23dc31a890f083a163c2cc894d0b6224142bf82df062a22744d38017013a10c446c8981118e268e1a785390e5a1a1438289969303166432088d9134626024d4c6850e59268e48287a10c56268c2b8853b10d606cc0cb82891109269e30f842f11b2260c0a189810c56268c29c853b069e064446382890ae222140cb886a93471cb43428705132e231c2b882a910d5265e1a784409327124c316498581ae25c605a86f988b6110c33cc9930e1115fe3d087e512e6081432789750c3610742c78825129a029c08c897e883b1e843f28973040a193c4ba88f70c6a243c49e88e90c3e25f40fe882510461f8c3cf85c70afe25c42ee8649028e0c6448589070cc20b7c48680a70232054c312801700be1d4c3aa8757066210bc1ea868b0d021a0c46c87310e021d2422084430ab2155c0dd837706f60a7c44e81c5038e019c34e869f0cea19e434886dd0df219dc1aa841d000617f405785a70095193e4b981fd104a1e843278997121e18d447b811f1309265e4b9864f05b6265c2c48620932f25cc41287a102720b644a682db12fa1f942c789650c92027c330890d055a265a327c9a30c9e12bc47b8635121e269c3208656934f268c4be864f095e23dc31a890f0c92198432f890d062a2696156889c93471f94412897d0c9e12bc47b8635121e25c418c82df134309c4135899f913a0a8444249998b061882327c97d12e607f44cc88f70c6a243c4d0899f0afe193c32449a18c3a160c324865305bd267e2c786410cb2267616a8620933320943d0898b8976262625e805e92fb25f44878973059a0b4441287a105e62634442898b1312198431085890cb1262e44288250fca186c2c789711316196c0ad8998933702c422149998542265e14c889c929f0ddc1a7894f132b11044c9c68b0dfd26462a9854d0ace06c24c7c68b129d262e3308989856e24324b0c003033225824bec97303fa20943d0863511ee0bdc4c24975887610e400b4973904a1e844b9897d0c3a0b8c4ba890f0c6a23dc17b82f5130b12ec02f497592ea25cc4be861d05c60b9441287e50f420c644b8898d0b2525d64b9897d0c3a0b8c17288250fca1e844ba890f06320c5c03d83c3131125f64b988250fca1e844c2890f131625c42cb898f05c60b8413b827912fa005a4c7c7e5104a2614487898b12e216443d0898c931726144878973104a1f943d0831905c20b9413b8279002e262c2ca898d85ee25324c5c8250f420f144c4c2f705ea017a4c2c973104a1f943d0863511ee26141e7897505c6261e13b8279002d25d617b8974930b165425e894c92f716442cb822d07ca017a4b9c973026e20943d0894d12f525ce41287a112e6049c13c811d11ee0b7431a890f062a253444e8649130719844c0c2ad121925ce41287e50f4225944c0811f1306005c13b82dd12e625342c8498192fe23dc31a890f1302243418c82dd04e209ac44e82a7110926063d087e5130209dc16b8017130623dc4bf863502ae25dc4874983904a1e8408f894d12cd26063d087e512ca209416e815512e616442cb83e512fa005c4bf811f079a017c03d822b0492063a4bfc139025525f641287e5079e0f2c47b807b0c6a0c5c487497382aa20943f287a1049a01ec2f38407121e25cc31a88f7023e25324bdc973104a1e8409b82f512f30f8c02f49778cc2196a4bac8250f4218d447b82f5078e017a4b9c8250fca1e842ca85930a5e14c400b8127024223dc31a890f12e317a42f3807a92df1a7c4b6c04b0cf21a4a4b5c5c9120d25a62e485588ce719cc00149678a5e0f3c2ca49658a5e14c400b496380062586025867312bf1d84348495d8cc2195a4adc6610cb1256638489578d1625563a9862492a7107437987610df125463458377129f1cc42ab494d8b7216dc02f494b850622124a4c1c5038e251e00180670cee1d9434f49458d3e019a4a1c63d1165250619e83390b1d24fe239836f0ab524f621a8437002d24ee074846e9273031c1434937926224cc15681ad126b0afc42f4933850624c615682b710f124be094800500bd) (ReplayFast.packedGroup 6 0x1cb434287050c4e1144418853500da01ac028804f009a1df421f8441099a0d3c40a857114ba17bc4048657150a0a1c25081b303061882527c28f106229842438819149e15ac41a859b1529293e54e866114c2121c40c828f1062293c54a4a61902a0a3c552881914ee20c252ac485104a0a3c530883d09b6299c29d8a550e4d299e418808d011601b403585990db2189c5334a61890a2094147808d0116199c416837715461a2c393853b0b3218542e38a61096e1cdc410868509a21c3c22c4aa386ee199c384873108b2155c26785c70cad1b663358a4e88a30a3c05586d91002114440c8aa309262054552c34f13e92896512897c954720e422880ab1032293652686249543171c502882c953f289429d46d981f61b64418806b009e01343be845101a20334008826f013208241718a68953701440268a9a952b110c54a8704953b297c4184a9b88a2133254cc3d3095d2a5e3318648952b1a14396853a8db303ec54a46898d121b6254ac831009a1df431d881105e611440684a9186d60e2c1d94a898bb2155a147c83103220a3c3408733137620e45488805032e2a244044a9385e60a22548c08b010e079c0f781bb0ada20d44b4882c951f106c2fe4a878836180a4ddc9bb051f20c41478805150e0a3c4028197101206444188a8f08a20a3c402819710121c040c8883110322a14097c12f050d2a1e0cb8a8710112a3e5428288951b07042ad45a18b420d4429c4a8b869e1112527c08d011616642cd8a4e95132a141418a8785e629a2542c26b14d12a0e319863b107a0c54408428f851e20b2540c47f08ee20541a7881894ff166c29c46778eca19da4b7c96f00cd257e025895f0d8529e606b845c851f20c414788350b36172453c4a7b93fe0e4253cc729032214e453d8a79107129ee53d8815069e206423b8485103a20941bb841b14fb17f44c7874494f7022c043857103dd29e604580870c4a1d4c34587310a6f15640dd81e6851f20c414786330cc620f2147c831051e14dc3808a7314ef12dc31c882094e7110440c4a71816a1112147c7290322022c043853914e220541a7881914e620e40f381bb051e15644abc9570e610a3e41885c70bb220f41478a75855a2032147c659051e0adc160880912722002539c08b010e15b40f74a718116021c2b781ee94df06ec2ac4a6d8b3214ea535c633106129662cd8a5894d318ec4084a678be61852532c6910095298e0cb897c94c3155c4164a5f8c6620f252ec4931002296e05a844294b30d3c29c4a57944a14e233ac9bf0a7119ce33a867294ab1a2c384882d14a70ddc22c4a518c4a02d4526ca4d0eb9293e30c8834949b1a1c2214a4b87662052524c539148f26f422049cb8866272a522c6210686129c51d46f38ec21bca521c33907c20daa520c17d050d28fe32484cb13bd28f605080f294770f8c1e84a3987de28de263805e946b0fac1b34a339466231c23d88c2946711fc24688e894630fac1b54a2f8112023440e882508f6149a516c033006e11cc3ef4a2b8b86262a514c8f508ee2392513c433095e11cc04f84bd02512896359862494471a0438e85149443072c14d4a1f888a1c044ddc6810eaa1892377c6ef1376111250ec9d90c49286e3a686ee9433134428a4a17936e1d5250ac22900bd284e3458a118e121162507c4830c5d28362ee873a94171d643864a098ede1c22503c9830e4d28161bb8556940714a431046a7835a158c29485a90a9d19fe033867f0d4d280620d851893ff1cc43b786e893fb27cc3d149e593ca111a4fdc7010ed61c724fcc337070d27de09382e493eb26fc4be49f3803e007429e49df8b7a277a4f8c5cf0aad27be1bb855a93db173c2ac49eb84e20c5416f49e992ae1db2383c6590e0e196a4f3c24900f52796381851b13c71a0c38f49e18ed61ca24efc5bf00bd27764c1871a93b715ac31449d98d061d5a4ebc5710c5d27560ae832693a70bcc16f49d18afe156a4e7c57f0ab127361348298939713d41e684ae9393170c02f49c788ee18ba1fec4770c590e7623d866909da149c2368471086a0ff4314839d070d271600f801b0889270e27c847293830f3c25747078a02179403d46878d0e1c1a4dfc445137b1cb44ddc74d0e0926e637589b78ed61c024dac76f0ed926ce2ab89830ea526c627b8472935f09d413980168d8b1d4436246d18d161b42378c6870de126b62d8864887f30dec22c83f90aad26ae38687590ee1269e35086e78ea21b9a4d0c36f0aad2626134829a93071dbc398498187d6017a4bec34f0a7925e63348973892218b24a9c42b08ee11b24a5c5510a9e0fb41b3484f8816093403d473b8cce195a0ffc1ff05c9193e0fa82e087af0c6418b807a822f268408b89090c7223dc25d88250f4212f402f82f5096e2364319890f0fca208c32782dd05be07c411081f503f212a40928127094a005c03d833107e219243308663121a242c32f86210b8e14ac48286250b361d4c3aa87570d161a04341873b0e521d242be85390bfa0f5c1de834f12a5193e08b89090c7223dc25d88250f4212f402f82f50c66243c18a864f11391e7e29686208e27178c366c6630cad193e31c88f7097620943d084bd00be18cc48789830c9d1ace394876b0ea9193e324822b0542252a2c2c0dd01b625222bfc74d0e6d10762b8862a877702a4097c0ab0885)) (q (ReplayFast.packedGroup 6 0x822574c45913a327443874ae595ca041a573c0d308b50c3e504871a85870c3c161806d00d212dc260850495bf1dbc3a2447584d60b7a234c0c7021d0c3e18782c300da01a425b84c10a110c3e187883509da209416184cf15be20e44f1881515620b0c23a808d0112021c086810f08d22b9622983b095c717242ab4adf8cc20ff2527c6610c0618042cc85c70b92293c4184add81820a224f4c089010e0ab4160880d100203a423c810c8d172afc31044e7832e14ea1ddc341070d0c3e27b88210cc60c1636c863910610b0e028804d05860c1427684f709990c161618819099e0144026883d09ce20942668433094612941878835153a0eec045808d0b5618542e389e90d161db432682ff060a0c24408880d04e218842c482e493d31c6c3a98625107214540b488010d03120c31643bb93d216ac3df877d0c0e19ac2c788390c3a259431282c10eaa200434080e30e020eea4f4c5ab011a022c34185c70c321914335883913d2269e326863705fe0c24408880d04e20b7a341c08d0116185c3208612861f014402684e7099a129425182c30866209441e830f101a1a0c56e8a6a8d0720f416184e7104a014402684cd0866128c252830f101a133c40c89a7102a1a0c41c86250ea61a2c398876d0c6620c42fa883d099e0234043806d00d601443be882d0be2173c2ac8adf0c9a155c0dd836b0c6e0bfc1b78811076209c4232829e8d0720f42fa84cf011a021c036806b00a21df423f882d0be2173c319883115ba2b7c1b583b106de11a42ab87350d061dc4326863705fe2044570c27105312b7e035804f002a14bc2cb862104e2081a4d3cac90e3a1a0438089a714d52b76035804f0b6214a42ca862104e209cc10349a78c6e1104408834f04e2280c414430f907a17d440c84cf00da01ac3198831061e20e44d3881515921c74340870108820d3c41485b10a522b6e2f8858e934f20f431b88110c6620c440c882d0b9e269a56cc5990a71269e416847f011a021c56d83b1076e0d2456c89a708812b6e3df877d06de11a41c089870c42259405480ab0886155c4d3c9830dfd0c3e31289e308ae1eec03e87530eaa1d5c34586810d061cc43b687010e3e11042898413105a173c32685590aae08e4187833306fa269c03349e39592278c3124ad98ae2201456bc1c10ab12b2620d851289cf20f416184e70c6a208253bc7710d0b1d6439a451d8b5617ca286c0e902190b0e03680690a1a01a4036851d0a0a128c1618a77099e1a14564883915ae09a453a4ad790722b5615b880895a707142ac4acb854e2032564c819103a2094044808700d21efc026877d159600441368273019e202440680f9020a2004564849695971984315861d103a1efc3be8ad3105220b45618815073e124c1d4834710022b2c00b4ad3903a15942af882d102a20d4568c37708361164567c7090d161c6c2894acd958620b2565c26f04ea20244068ac9954a2972342ca7700d201b428e8505094a0b0c2678684957f004400985328d0b188455f88390cc2206440e882500da1efc3be882d152214ac296838b002e2b2440a849706ee1164384870f0d161a1437f8737088602ac05480e10c5620342b3855b03822012564c08d010e124c2b28801076605a41a484411447288c3804a91905a206440e8829158620542498a9110022b1e2b88ac5857a2012561c377069e2b0622c867908812a46046808715220d0419e83b295230234043806d0f7e01443be8a90957f206440e86230932189404480870a3f1d4c3aa868b0d021c24380845b0886034c05581048a3b1474161c51f10720b0c04480870582043440049e393c61d5a28fc06d00d218b428f86610a15143628584b30a192af60cb853c9577035c0b4845b0e121a2c38d8514957302d422187010d021c744b8c1690a290b0e40c84cf00da01a44b8850b058620e455bc6610c590b0e40e80d30112021c37c80ab0586202405a810f100125c640c84cf0a3e2adc40480d3103a2ae44b8880095730224043804d0efa2ae407080cf021d2ae6044808700d21efc07c8097021d2ade55b8aa70587034c40e8089010e01a43df845b0e121a2c37f84410586043c07b42c386922ae4137801301c2200455d8815069e20a414381ad0586201255dc08d010e01b43df838b07612ae6044808700d21efc08780f4956f034c40e80ab0df12ad65048752956720e4558c2c1100129de2508051009a133428e806900da14343328a76955f18f44084aad80d20134555c0a702552aa606b845a94ef206440e84cf0112021c5548801155602ac22186ff021a1a2c0698a7695570224043810e95530b04553c62d10712a9637f80d7150b1a2c53bc70908b5293e036806b009e196432b8649149e0b34103818b031a2916522858e949f01b402885930b22128c1a283d08db3023404585dd0b561852228c831051e114436c853b0e4e1a2c3988a9d149e14d4046808b010e01443be86670c2e20b42e3855706de0ddc40a848709260ecc40c880106d60cec05a833d10122a1431046d98b361b6441a4a5584ae17fa228c83114be0a3c41884510a76166c41a856b102a25f452a881888a31c9c34584510ad62054551882c88a31cb4342870508a220942468485102a265c40c4451906a1ca4340871d0a1e114440c8487096e20544108a6788362986268851288a3) (ReplayFast.packedGroup 6 0x136c559476d8a3a2ada396c34f0e070e444dc84408a3b147433080f7105a114441a84b3104a12dc40c876d0e661cd43b587590e021cb44148441069e1c0a3b6c451106a147433082c3105a29d402786610aae0ddc381c81509261c0c400472d8e92198431585650ace2054402841b04ae293a386c5a70a751c0e563862a8a3b0b0c02780f70966209425b881908a2147441a806b0efa01b4028883d0be2136c39686450c82189c40887710eda291c3ac876f069225041b387030e1a1c6c223849308b6145407e8800902320b422888350b9e03dc2598825009e136c3be87bf134e18dc25588110b1e049c4b2472d809e03dc25b8819058612cc41284510a3a20f439688091332265455849998ee21db43ac876f0e061c6c52e898710292656027882d01ee12dc16184b3104a114428e883d00da01ac2f884db106a173c22b864d061220341388995148a14a45484995907a20b422888350b9e03dc2598825009e136c16184b70a3a115c32385b1134e2a4425486208e5b013c41680f7096e206441e84510966209426d88350b9e1cb4326863705fe0c24408880d05e609c416f864905ba12a44cc472d8112021c3b8876d0eb21dbc381870d0e36110c22d8515015603f4069810510011476035806d106217bc4ae8a5e88a3013c550866b1052147436c84510e59147607b84b710322a84414866b009e12cc412882d107a147426d856b15862052396c83101ee12dc40c8aa11052013c416872d0ad620541a7899515452a76046808706de0ddc5754a8184d20a1253ac5c70b9e195c41e4a6b8aca0ee41db835b071529a62538620949709c414f495192a21bfa523c08d010e1dc43b687590ede1c3438d845915920dbc52549e98eb21c0a4c3c835107a136c5644975937a14e2396c6290cc2297a395c7590e550eee4ba8620809f1efc3be8069058603dc40e8a75107210cc3968621077611cc0278483147a27a453488308e5b20741618a75107203dc21983bb08e6013c2418801096e2064034804d0efa01b4028861d148e2c3c4c380cd0a560d14414872d144d291e16180f7103a10cc53a8839077611cc30e804f08fe20542418801096e20643be87bf12ca14a40778097105220345408a4712fa064414382a51011261e21984730c3a120c400881900d201343be87bf00da014458783d301e603345138b1110521cb6540828f0a7a1cb43a68705088e02d440482f305090eee40e8a751072013c23f87bf00da0eec07b881d08660b0c035877d0f7e01b43108a6b095e2bcc16b82db130e2ab454e859712ce16ac2f84a6b903a29d441c804f08fe1efc036833f070d013e53a8839156e1df43df881d058603dc219846d009e03bc23589af0c42259454e49af95ca29ac4d7404f858603dc40e8a75107201ac0348327154e1904335804e94d70cfc257404f907a10cc035804f0efa1efc0368b0d0be22b345354aa794ea2a9a589c58d095d1bb63ac86ec956318dc4084a75956229d2576c36f13652b36310858f0b220f3c0c58acc956303dc40e843305862c4c239846d01ee10cc16187bf00da2ac4240838706822bb2589c81d01d22ac2588c77d0f7e005c4d7879e961f004c04f8a98961b18743be87bf0c6e18cc408883112ca049c257858d05c92ab61618aac95e701a402680a502512bb619f84af15ca1882534c27114d126be3be87bf135d2b96034804d04e209d409449e9886611cc077827104e6289c1e780168d0710cc310452784d21882182c2710c4103de161808d01120134028882101ee0c14266852715d90c1607b8821011a022404384c1104a1a0c41c8305106a27a440e84d113c6189457988150ea620043b7870908b2116c1b780d315c927a634189e910712c162bf870e860b20845828635060a20f2582cb0510412c2e1c38013002a0d04584c27b0c411a0e07b8b090c591476046808b00d601b4341851d0c312c26410866115d92c1e2a28620960b198c5764b038c022c063a6874a95ff0ddc57ec41b07212bee1358620959b261c1034a178c4a285c22045278cca149a562c4d115a12ace1878458955f09bc3104aa18b760234045866b0abe1862517c42b08d514862b1851f857e201207bc2c301ee143c290851f103a28bc23e8ab28a3f03dc29088210586147c41c8485091a206440a8aaf10520d3c22086ff0ede1cc4550883d09c62b32550caa10cad2abe07b85210a3e20e42488aaf100110f6008801508792abe31585671589147e41080f70a420b0c28f84e3107a0ab4406865b062a2aba4ddc9bb10611a863508066936726cc312451f81ee022404384c110320b04400851f0c492a6e069810481ef20840448087009a01442668a9b01ee041441282c3156220e423b881d09a22bb423b881d090e205433086570b8e20b457cc37715ef1164387874d0e6e155a57ac41b02d2146a579c7570eb21c7c268897081ef03dc576c635107903de55782c301ee2ab6556865a81ef01a43df8315101a2bb407b848b055a20e2576c315101a11e415588008e471c943914aeb87622052556c6610cc62ab24ddc9bb1597166c29d4aad8c8a0b0c0358069009e013432f8acb05ba0b7c576812b155a0044575862095db12a40938aed0c412b2e41c826b101209c45654af186b215ca577c61f079e259c16d84ae95db01b403587bf0efa25942f74aeb8b12))) (q (q (ReplayFast.packedGroup 6 0x18c2541c099026a033a53ac17f036d29ae01e8104830f061c0c282dc94bf00f4249810c935726ac5544a5d892618ba527c76d0c49292631988de948f15c423f8630948b081416e4a3784d60b72516c38108d5284646b863911bd281e27b865e93cf29bc14e49bb86ee269e4ab855a92f7159c31549658bfa1cc656f8730929718d446b493d89b6116a3b6ca850ea51d5e1b0854c8dc70b9416e813712f51a2e03382c30d19029e053868a8b8b1d84371405b80b601642e2432382b205744a94321864601d4190472984e2188416e82e306262aaa383c4cb0992017a36cc4c5146d185e02d805d05f918160ae83248a23199c31444ed850e0a0c0a080cc8527252c013855083ab0754019803505261f2c4c487cf0cce0e7415487c683ab26ec36b86670e0e26ec33389870dae07542f282410cae13b430b856d0cce1b5c4c389bb0a2207542f282410636195c27686d90c2a16ac30288a30c72226a302c6670dae261c4dd851103aa1794120865709da1b6430a82a90c091c0631e88fc8c0b16ac380438f871e144a1ebc34f1189075636b89bb0cce261c03d850102b21ca421a838708e2120c0ea839d12ca157c3ab41d58cce07541cec56d0c5507564dd86d700f614040ac8667130e1ca421a838708e2120c4a9814f073a0c741eb81d510920af443241d58dae199c4c38511137601ec2808657141a075430f861b12ca181454b8145099a015c02e893d04161db40c749658cce18aa3b6c19108a20d3c466863b11551ca6333850102b2283418e851108da120c315856d0e511d5e42882bd10d91ca6380869d857a0aa4421451193761b5c333845709ee10cc32d8657141a28b42f2807b02aa0564257847309762592149c9bb0cce261c36b845704fa0a4c27b84330cb6195c51683d70bca01ec18e81590a210a4e333869d05261ca43f487378abe18aa394c9bb0dae199c383869d052626ec36b83d70eda2a5c2dd87288e1300d44f3469d93761b5c33385ab0bba2a5c32c8737059a0f5c2c9800f14750a4e4dd86670dae0a4c23b86290e1215b44ed87570d390a4e4dd86670dae0a4c2cc8a97134e1db2149c9bb0cce1b5c14989a7934e276e2f283170cb1269e4d3869c8527199c4c38292937713fc3894293852626e645689af8c7a235a149ca49069e0a4c46249a78fc218e43f847098cce1db454b85ab0c5215b4302865709ee1c224ccc023004e11524cac8ad132e22aa4c3c47f13b51db639b85e50bc6177436b866708ae1db427b84330976196c516807b02aa0564257847312cb0cfc1e9476d828a1db433386d70e6e178c2f2896500ba1d5c03d85010cb6053c0ac839d12a613324b2c14504fa0bf24acc197069e1142408c55f0aa91db633386d70e6e178c13e856d0c5211fc23d86d90c8e1db23b7c63912251db630c8145044a0bf239bc6670e6e18aa30bc6110c2e16f421247378cce1b5c32c865709fe140427684f70ad615b436c8737063601ec3abc2b30f8d1cde18f82410c2a16ac3844729922618e447c470985661c06434863910e11b661f484248daf115c027469d80f60f5c34e469f863a1a76280865a8d2718ec47746918ff201ea2fcc15908e514465858472877718ec45b42c38ec21a72149c639119901f61bb807c851f0ce41e942159202121c462407d8aae281c29c404d905a013c07b84b71032115c02884b3104a20e441482c30f7601f43bc804d093203ec10a8625142e1d543ad875306961dac3a6876f0e021cdc38484430aae0fe42ad845d08b208ec2c2809109ba08e603380df0d461d0c358421580a220e44ac804f06de03dc25b805108ae12cc1618839104a013424a849910522064046808b010e189450b87550eb60d243b5874d07661ca4380873708861db441e82150cc61b642b78831051e201429d85990c2a171c2ac81c1101a2a0c32d4215809e014407b84b3104a12dc22b8819058620e40268499092a0dbc4148a1706a2021c0468349076618943aa876b0e02110c3b6883d01561d5c3ac86d70eb61d3439b874b0e520de41bd87bb011601f43bc88350aea26ec408845b09ba08542ac81bb0526079c0c8853b0b4e012c34887610d3a019c12986010a2206ec3dd808b010e01f43bc81e7032214ec2d385fb00961a443b0869d00ce08e40e3832f101a0adc1738a8110110a4e0dd80ab0f76022c044808700fa1df43df8779016e02bc4048949101a04140f3826901c2067c4b283ba842b02ac31287570eb21c7c36b875b0e9a1d2c3aa876b0e521eec0458089010e01f43bc85c70ba6019c34f87650d26261c28d85f70bf214ec0c88215009602dc40482ad020a079c4068293050d085610a832f05fe197a4c3c07d0ef214440b3804b0b4e09543014811815602240438a9a8edb02ac044808709b62a6c22d4451888226f429e404d90522064228883d08ae1eec046808700fa01a402687bf0ef201b43128a170eb61d4c1a4834f06961d343b78a9d102a1cdc38483b107f2156c22e838b0376034c2c2801308720cfc40684af135e04a428ec315053d114626d8625142e1d4c1a4876f153a2842028c451106a20b43b6851d009e03dc25b84b3104a01ac3be806d00a22adc41e85f109b6173c57b8a9d0c660dac41889410c8218b23b6c51d08a2013c07b84b3104a20b422b808d010e1efc0368a6b102a0ddc3b6883d130e) (ReplayFast.packedGroup 6 0x181c2b0894106cd0dc61b884589757059c28a4ba98c76249a5d3c4930f7d2e962a785530aca0d9a5d1c0830c012c6e0428b1a974328243744b518f4e2d425cfc10b021a04ec0b74b9d81d2120c0864b9b883618025ccc6410b1d2e5e2a98b958ef616525c9c0b708852e4621d82750c41167620b859d0bf92e3e1398b8d8a62188201cc0390725055e0ab80a897170cfc2018386971316c42a94b8780760e52404c8090016003c0068724970b10ac22a4b83827e043a5c0c00d0de92dfe006876296fb1c8c28a40918122116a5bdc3971025024e049845a96f310cc2418b4c96d72dac5bbc63711212dd644685cf111128ae515864896e70d3c1c94b71869e285a5b7c5290a9d2db60c2820696d718dc5b4c2b310ed2d9e1a48a1696c3124c5b04b6584e609d43b04b638f4a16c42dd87ad0b961ec25b0c5650c512d7e241878096bb14c40fd859096b7003c005803496b314a42da855296af00e41cb4b558b4a10642fe453f832e14fa5a9c4770c512d4641587eb12dd2d3e2158479169b03a42364415882a144a5a5c15b0a112d262a8854d045606c25a3c0e905312d065a08706968b095c3004b439246106c4664b418b8614a43248229043e154c2c8859506be101c51d4b3f93f6110259ec5290b6219242a683eb167705142664b398c3a0a6259bc48b0c592cd604280810a312086410800f0016003436a400386aa000c3704b338c6e2cc631e8902965f0d442204b2d910613444404b2b8d920efa594c2bf056e2172593cb2705620ae443c4b2790ba0a9c42f4b258c6e2c8e31a88b089c72c8c59288f709c623a2592c4d509b6239a591c90f11ea13444814b2183ee164a58fc4ff0a02003a58ec3ff08120eda371c2050dc52c6e20c841312dd2c660ab812a962f0d942a94b15840a16b42c84b118b5a163a587c079080a2c362cb879d040d2c2e01b803308dd2bce20d803907292bae206850914eb01d42f84a3d881a17c44b5c0750a151ff60128023050d141e298826d0c41140e28380770a051fe630386090b1d1fd6217852f0c411fc60ad80f48fdb056c07c47e992d624223f2c26d0c42060c14147e1850a0a2c13681b28087021c021469d8d3a217c155883e8fbf050c22a47db81de0a623e9c01104de1f4a3ebc02500460a2a3bdc17f0ef51f4e06087cf850e0a1411481b28f97225413982750e851f1e1e783468f87121c3dfc5650c5d1e762c782210b2d1dee10e81b08c07145c3a58602802f1ec400b476b8f321daa3b4c7950ed11d9e3c487668ecb1e843b247638f6a1d8a3b0c7b90ec11d463d687508e871e443a147258f0e1c9238cc7810e311c563d487148e231e9438846f58f061bd236dc78d0db51b563ce86d480f71df403d46d38efa1b4a367c77b0d9d00c601080308f7b009453a4777847a28f2021c021008500fe010803e80830084020403b80fe00a401d407b8eee01ea007c00f00f50036006807a8017002c03d40178fea005a3b5c7df002d1da63ed80168ecf1f3c00b47658fca005a3b1c7f9002d1d863fe80168ea31fc400b47438fae005a392c7cb002d1c663e180168e2b1fb400b47118fd2005a37ac7c7002d1b6e3e980168dab1f8400b46d38f7e005a367c7bd002d01c6038801680df01bc00b4037806e005a01ac035002d00c6018801680e701cc00b40338066005a025c6d50095000e36a80028d831b5436040678e32019a34bc7430d2d19f63a1867c8cf71d4433d46bd8ea21af2356c7510d591a3e3a8868e8d471d9435146c98eca1bd2361c7650d911aee3b286ba8d571d9435546b78ec21b0a0bdc76b02f51ad63b587148d531dac36940958db602520a4c72502911a9639287108c7f1d9c31f46a38ec618fa34dc7690c7d0866367821882f71adc0bd41498d6a052204ac6a90129019e35280668d2f1a8c033404b8d36012a34ac695009519f634b804a800719f4001467b8cf6000a2c2c02b0b0925260168948814f02940534acd88762c3a520c2731481274e2e48a04883f09ac4e9419b803a066a06fc02b01bd072601681c886fb00bc1be437f805e0dfa1aac01f06a90d4e00f83528077006401d40b9810a107a00dc01b017129d610e8a74947b022c56649f9806e27e251ac027146928c60138a30885300cc51e438b806e0e2a1c4c03707110e1e01b8386808700c40214427811a10a2212c08d0849099e04684268197008c06540cd80460332067c023019d0986045826084cb022c13241718116099a044c08902e100fe018803e82e702240b9404180620102427c037109d03ce01980f281eb00cc07a40f9806603e21b3c02706cd034601180d084c7022c13141b9804a06e20b7c08902dd074e01a81d283af00d40eb41d1806a07421b5c02706d50da6013836886db009c1b641b7804a06da0d9c025036506d601281b4836300940d84a8380462a0a147c3e1051d290e0138a4295cb159c3174adf88f618b2566c21b04c52b1e1e6859495670f342c746118c22100430c4ab1807a0eda556c43308d52aae01e810e8e7b1dac39e4aa786c215522d7c15705bd16b62d685af00bd2a8e4a68648953b07f416e42c38586019a3acc22104111d361f585528d33012c38c86988e6b0ddc3ac87350aad1d2e3a5874d0e412a6e32d85c7099e2be233bc67700052a4610182dc8dbf1d9436f4a858b36237a318c5710926)) (q (ReplayFast.packedGroup 6 0x2636002898c97f3051409c82e092af255c4e94af98b922be25f4c37714f62b8a4dfc0050c3e26fa5f2c3e107a12f0610f8bc094c7089413149bf88ee2c2a4c2c21d040d258617d87fd82860a123f6c0050da6253417d85b91316050c36a828504d61f5e31e86da8f7318dc36d44e58c661d42186c4e5061a19323dac4db0a251ec61a8834b12c11ea624686288f4b300c14c4783816a1e0a3ccc6630cb11e1e0a980f48f070d3c4df8a628f030ddc13fc4d108b1015e1bb834f00710156078829e80a7092c32c402783a2092c5fc402588220eca011c485004319a431640098cc6196a003c4d108b500160048007000a00943b48021130a1d8a010c009000e00145ff87250fae014c0118021166e122c087810b029a148c0b740258012001c0028bff0e4a1f5c02a87b904fe1ccc3858be90f6a009c003800500122ffc392878700a6008c01082b30f061fb40124027800e00140048bff0e4a1e1c02b8299052e034c07481bb0f320acc3c18715004e27b42b687b080ab09fc3858007000a00245f487b517fe1c9415982b50f061e0438a80550f4a1ff42b8874280ab1e1c029802300420c740128295020a1ea4085402580aa008401281e703d615b460347fd8f0e015c14c829701a603a40dd8c008fdb0a54082810b029e1ea6248816e84ff001c002800917fe1c943d48be90f6a09fc3c887ec8f430f342ef858e804f009c0108009000e001449e845d0f420dbc1bb8743091a0ed23d2c0570f0e0a6406987fd0f321e9433387ec8ffb1e1c02b8299000e00140048bff0e4a03a43ebc2b50e311e965f2845a8f2319ac315427f8fae1e940048005000e26dc4f080570ae21e441a7897d0ffa1c9413f8444981710342c74c098bce13ec32f4c078482098a602c65f0c0e196a5f5c3150cbd1f5e013802517d21ed43eb87b10b7620423ebc009000a001c2fa87d70fda1bd4003800500122ffc5f54c03849207423ebc009000a001c5f487b517fe1f5c3924c018f320ddc4e84be9800e0014004898597fe26124afc95f03912e262948b888f0f2fa43c38bff80ae1ff25fec25717352e1623c8b8497f7080c1724bad975a00ea5fcc2430b212fde101831705c92fd610482e2956b2ad45294bf3829a03e25f8c9b714b52fbe55a845c877b161422d4335866a0ef25f6c0dd08b52fae159872497c7199432b4bdf87b611025ecc48108d92f5e2e3864c97830b441034b6382ca14525afc4e90cb526661018590930b0adc392478989e21c4a02bc007000a00243c4872500ae0adc3b1478d82c204123c4c2690f120024003800500ae0ab43b1405780ae1e1c134826b17ae2f8c3dc405780ae1e3433682b50f02120c0298023004224be087810b01ce05ba3f6c055004200940f581ef047e098a3ebc5670f530acc37a479584ae07045e085588f1b015c15a8b5f0c591df61bb8a8c80af015c0028009000e19b431684910e320024003800517be09a415a872480af1e6430f8053004e008c0108009000e00143d0892f00ae18b422a86450f2a1f5c3928ab90f0201ee087810b029a05ba02bc79900f61ee43d087ed00ae1ea43d08009000e001400b8795125e2b443a184930e321e345f140578f2a24bc30e866b0c56015c2b587a50efa1e423f6c07b0f7200140038009096e18d436a47ad869e2cfc564478d8012001c002826b04e21c944c287888efb2b0c3d440578012015c0128535174a15945b1879080f71e6403d82710f12001400380090efa1fb413587250cc21e84497862d0f1a122c15287188f1b09c43c48007000a0024135872500a6008c01080570f2a13344c284fd17b21e0203dc005000e00243308beb0cb2171c3cc877d0f4224bc30f805300ae1c5403d84fd099a26642438af90f2101ee3be866117d61964206878d00f617a431d87ac97d71df40ae8beb00f60c6c5eb4beb8f1a0024003800509f62fb23becbeb0f1a002400380050efa2fb631e86d497d70024003800504d609c43928be985421e22497c61f0012001c00284cf09b613443dc86d50cc2257432d824d0efa0c6416b8be900f51df64ae86610cb6093430f877d00aa014c02b8bd7063a01ec4978be9880e12ba5f3c155095d2f96267865a92c70d441a5896297c718dc3c64b638012001c0028b6315f21c525ebc0530012001c0028bd717be1c625f0c155063d2f7e155878897bb0e1c2394bd78cc218b40118021000a25e45eb84830fda04145edc15102dd2f660b7810497af257432d824d063e05640a781048b6b066429d45b38b6a16cc02f4bd5818e0a124e8c9d108b927fe4ff8394928f0de41bd894697a70be417d805e9303192417c82fb13012856324854f028a28525e8c639124d2f3e19b838a846b0b7c10f82e482f308d40bc81f28eb311d417182450eb12f360d6854e979729545e4c9e10e8d2f1e18a82dc9287045c4a14bc5822e22ca5e1c825001a002c3b24961832a25825e0c7310bfd2efe0a980f2977b15a401e83b4961b18745864bbb801a003c0194bb988de10244fc4bb7881627e25bdc08500fe2dea5dac39b066e0da2277c197159513ae27784eb16b52e8e0428ba2939317044e44bb3805e00ac22e46fd80961bf229fc3510b4a14fa5d8c5a70bfd06f60de8558975f0ddc1c84bad8d1e1a525d0cba107211d36294874d17590f7620c83dd0bf92eb629485530a9e) (ReplayFast.packedGroup 6 0x196431e8b3311f60b142e385dd0bd2179c63a88210c4a1d543ad87530eba285c4db857f14121c8c22185590aae0ccc32d81470f36207c267850105822eac28988e70826116c048894901be006c35586ae8207013433b82c5166618f41eb82f9028a191c5e983e30db223dc3838b1118ea040c32d8659099e103447d85e91042056c28089cd11ce226c56882a9118a0aac43486311099040e02682c5180e0a042ca858f048e200440a8c770bce1e1c008800d063a226c154886903ce0a1c316810309d90a0602682c50c361874298852f0daa31dc2c9824d0bce002c18e815902aa226c0eb80a905520a0405d88690c56079c2b88040962301342ee8b110b26196463cc53118ef091410343d7809a18f433b8aa30996235c3248143135a23e42dc859918ee240414587e10c5606442b883d708a131de54f8191051531d645d863d11fd19de02684bb097a2f4c551445f809a0bcc3fe8aa287971ce435284db14a5055e582845e822b187430d815b02ad02be00a83cb041102564b68677015e045404a4c7381de0a7a07ac01301e92d6e0a98b5a98e318d44484c6f823e0b8a636c633111531ae31e887a98d318ec4454c67863a0c6c4044417838207140cd434d882e0d341c84c65807a1262631c5e30cad096e12d861498c327a42204c5596d621ea61fc22905b930c631b887a98232c142ac407d869e01f25e3c3e307a52f0645a819710c12efe15082b310bd2eee0ac831e96db12bc09c812896b7027c0944b0f91962bf61a78afc95ab01340058bba954309142cb4a1d911a304444443df87f60f7c13349cf839a0a5a044c16f011204ec01e810a92ab0c6c4aa498589fe25962f3865692ab17a432c494786ee0d3c20d8ba114a520e612685ee906b0ed41db83e706d520c612081ec8fb700f40f747b18496014602680508b47168c2da45ed84ea1f6a2f5c5eb00f217b200ec01d0f611d3601789468b5316a43a6482d881a2c3a414c531186120961388bc6902b090c5b6480183162f023c3c17f13091c2604f8bbe80db0134006800b001e1c52035c09f0f0d01a6026870880a300345ad404f8362154a026c06d00d601a40288809056e0ad441c8801009e20540268ba71051147e312875b0b9e273a045c3490aa9021e26c845880a3014441c851f009e205402688290116021c0d6856903dd206607787a486c702ac142408d8022069c276404f809e02341a4804d10522a8441c8363142e206240ec3770722263c37440f784ee1882027cc3f106a03dc412882d083602341a486250eb6286c1c88377009d112622486208a4317f450e8748811b013c4168521009a20a407b8825011a15342cc8c5518c220d441886d7883617244b289d28a4330fc36b881d009a20a4046882d0a4220d456a89551306274c418855318c301342d8882895ab1484311838d0af2013441481ad15a9317e15b880898bb09c418a829698b715fc5464521809a14844144c5984d2315e074829a98ab01342dd88288da709a427686d300221e92629c9e914b531462498576989f05fc0d9468b8d1600ea626c2050b2126c621989b0989726dc220469b8d321a6a624c1cb052d311e0bb853a988b166c2ff4c438b362a7a620c191153d29de53b864c987f014441c4c3d84d20a5a5ffc2710d0529ce2d38a64809b14d4026423b84762512509c25317fd20f61bb8a130dd120164c483268f7710e431047798be2164207bc4b301ed0236046804c8da70a1c04b84ec8d670d041c345f38c4a1acc29e4363896e03da046c04f0a5601b422b838b0a521b4c2f9883500a220e44168831011a021c31287550eb626dc2bf89d3102a0ecc1a4836314e517ce046808b00d601b42dd86130c32198c2f946d380a220e441685291062023404585410c4a1d6c2bf86d3106a158440a804f06ee155c54485c7107a198c30a46d380a220e44168c3d0c4a1d6c2bf8755136e1d24296852b0da6023c29488310a6a1eec3bc85c90aae013c07b84b313a60de425b8825102a2064220856907ba0d5440286dd037a19ca61ec9d900a2189441c4ab5824e0b8a37ecab50c4904c609886fd017130ee19e836a9873106c1a785fd179214e261bc33d06d130d65048a52979f0edc5e783b898670e2c1a0833f0b1d28de1798a368f4b1e9414d4c31840a1652616c287050605046164c2f84d60a0c178c2ef05e2017a1f6c26d0a5a0a1c141854f0aa205041f68c2d845a017a615c27704f21d9a614c52d0aa5309e21d84390ecd30961f7814500bd308e1358bd49843131c36c89df183f0bd4324480d901a0034005800f0ecd3076295852d0ecd306e0ad80f2983302dc5d58c1793f6110a38cc801001a003c0058718982b10643da4c138c3e0a5c14d815901e930462e4888a981f196c3f8829e981b2174154887898030ea451a4bff84aa25ba4c0c33308b10016002898097a700145e944eb800a13aa5ddc0051775272600289c88b6700142d94aa3800a2a8a50ac005142928ae0028a2a96b700145ad4b41800a2d0258ac00516291b8e00286e280e300140384b11800a2c42037c00500dd00ce002803280e700140394035800a00d2585c005161500de00280368e0f001438346d9800a1b622d6c0050b5913b600284ec947f001451f4a39800a28e24efc00513bd262e002898a932300144c8405f800a017a4a6c0051299)))) (q (q (q (ReplayFast.packedGroup 6 0x9a41434bc1978221ea695c4f5001e002c5854d2981de0e1401b4d27916a18dc48c43a7874e0f9c2124cf3919a33cc48d4d258016005a0e0c1c112d1348e15b8d218542229a68fc439087601ca5d4cba90c6e347631988b897532ea445f4d1b9232249c53f892a9a1702646854d19887210ec0384d17874e0f9c1b64d15862e0c640064d138c66248a688c8970552219266cccd9136e2ca44718a7110b1343e12682450b21343618e831b0019342e09a81289a1314b4139862093df23d449089ef11a52fa620d8be89a0f2224440888b13a621f2682c693115d340e45e8d018c76249267fc10b021a04ec0674cfd856a223a67dc889056a214a67cc88d19ef0ad442b4cf587520e6c2354cf394a623ba544c91311d624444648377151133c6445819710e133be319892499db17cc48c4cdf99be23aa675c92b11e2136c4854ce599ca23d2674c6331235339e48e8377119d3396469892b124e2be44904ce38c66244a670c8f309b6243266fc4db1209337652488e499b723ac4788a7f11dd33663aa8625114e0a9442c4cd7911e0ab443c4cd585ee017a1d2c3a507ce0d9a669c2a705362032668c2bb0e3131be1788c6e999f09241934ccd821e2b940214ccb8c3611bc23684090d6532be0068cae99930be42df8648952709ac5494cc780ea01dc2f74cc5886e03b42394cc3970a031c1f5870717a633060d4828a997f059c0b48bac970b031c5c24cbd94860eca65dc50109fe0142277c4ef0b362f2a65cc27300dd1e662f28798996f0c6c18e800e819711543ef80ca996b073414e4cb3995614046594b1f801e0e1458f4cb3995613fc0054055863a0152658c6e70d2932be005800f0ec132b6206815d049a0032655c0ef086e11ca654c437086a1d8235ec6bd0d29329e1e78bb08ed7003c005800d0ed532960f681eb0446098a651c269139d328627680cd00b206ca58fcb1f086a11ca292c10b020a04cc0b785250cad327e137826d0ec12fbe5f7862493b7276c32c85e315a9183632382850186277a304c60d0c1208ba38ac43908761c52628c62b18a218b2517c477145d2a7617a8a9c993b15c464dc4870c5d326616082ad1085325e1608854992b18ec31c88b0947f304c0e580348b7b28fc2de8c938c9213245e94c91869e2cfc530420b843e082a647c19f050516f62de8bd2991b00fc1d8420184020032645c2210c91322630f81a3162f0be4144444d889a0be417d8b16889b187c2268288990f0b8c0aa812a990b17bc32f4c8385ee0bd402f4c819902239a58bc61b00be272458b4c818c6a23d253ac07714e931fe51f8c7d85ea1c1a612c8f10b9223b2610c66f184101360268c24985b01346164c2f809a30ba610c04d18410fb602683ec800b01340024bd3809a2f4a275c04d09d5272602689c88b6701342d94aa3809a2a8a50ac04d142928ae0268a2a968301345a04b15809a2c52371c04d0dc50036026800c80170134005400f809a003a58fc04d163d1b6602686d88b5b01342d64a3f809a28fa51cc04d1471277e02689de807f013401f4041809a0102427c04d109d017e026805e929b01344a6498d809a263263dc2e305ba25fe0aa897e897316ac2c944b5809a12e425a805e98f301345e98649180f08ac1444b7f809a003c5bf4691809a13ec27e8690974319643d8829e8e0f01343834b81861224aa178c04d05e12a96116822b05152a06026894d0b2129de2358473090203ca4c5c04d1315252602682f513152056026800f1701200620385af886612bc4d884c382722d6a25fc15d0b5d11765d0845c88bf013425f84c300bd04be2e78a7713d90456184864c81230244135845e812301340488677164a22fc08a85b1116a253426581430c8e0fbc2cc812f002a14c41368507051210f40c8817f033e261443083d10b2e14ec2e385e90e4e040c45b898310020c742ac81c1112504be0268091022a25342638677164a22fc09785e900ea01e432b85050b72132c45685b1116a050c323859913462054455412f809a024408a894d0cee2c9445f81430c8e04bc32c865702ba040c2028b0d050904be0268091022a253426588ad098e22cc33b8b25117e16c445a88b1027e050c2dc86470b32171c2f38103134622ac09788af102b22d414587e10322291c54f88bc825f22dc0a3878b101e134440a831d02b204ba40ac8b7028e1e2c407865b02b62a04097c893025e211453587e0825f2bdc1bc837b15521c2c38789b70afe110c2ac80ad1291045602680910cee192417c8bd305e61c1c1f18b25115a22fc097881517621874297865b0cb21b6c267840d0bd2002c08a815b0a0202ac05d8299115e110c4228aa511252ec62ca858f048e081a40ac04d025e024432482f30cee2c9445f8bd307c60be438385310b2a163c12385e70206200632d85070a0210f2097c04d012219241798677164a22fc17c8707115a2f4c1f182810b8e09342f38655116e040c18e815902aa224c40080110a6209b42838595087a1e1c40a812e962309545d848158dfe26dc4c187550aae18941b788bd08e2120c276480198ee165430d861d0a5e1b6c05480bb07af0aac4224103809a0034005800f0db50246026867704fa0b14599863d07ae0be45e986470e0e1b641f188d711ee040c4808091050209342f38821063a0ab444d42818b1e31e42c940919666) (ReplayFast.packedGroup 6 0x22426d0c2690505367e45d863b124536764e988ae95ff220443e888515fe22226cdc8ed1552214a6ccc63b115d363e30f829f00a2363c01a4d979166365631d89088da30b2436886e88427180410985fc94f72344486891f11e624a420d837714f615726c9c895114a2284451895711312ebe44a889d1132106c5d74d91912a294c4504baf912a2ebc4504d8f8c3e073c14f4d8d91ba235452988c08cf319e422d4d8b966a208a35ec6bd0335362604b80329b0f18ec42a4d858b1e091c2ca4d838c6e22d26c0c637117535fe31b88b69afb17a45904d7b833a063a0fbc5e903ee16426bcc12300dd32e613a8cb89aef06a41414d75880e0a3a6b8c6371179359e29882010b21358e29881fb0b29353e0a98123053e06140374d4385522032676c46f0c4203bc298803297e722ac4578a53116d2f061568d2310f11f4e08787d317e6042a16cc8b5178214f216ac00b02510ac61588d4308720ce419e82d91a9e0b542a5830519da262c6b183268b97359c2e785cb1235359e48e85d91245358e17a8d5a85ab12dc1588d4305b210e46a7833d06720b541f5836d0ae210e4676898b060a0bd41938d5b036a18826a1c3eb05aa2bc42a1854b1ae12bc61f584b706d506d613581b485ab0ac41f582d508720ce419b82d91a9e2bc42a5835b131612cc17a8a2b1ab6003c6a184270ce2359c328840e9a870b54158843905b2353c578854b13160bd46ad833d152e350c1934d5b848a09041174ced8872359c6b14bf5862209c45fa4af185620b5416c8ced15e235d216cc33d067210e42ca8d0f12820b64257815d1ab535d667683491ae71cbc6b988db11c229fc46f4d738e5e352c50b892514fe24a26b3c31709f6003a6b1c4af05ae1882676c4b705aa0cf419c82b1131633b46a8c1fd0b2933b6158898b07d60db42b78d1705aa0cf419b833908720d246a782f51aa210e46768305064d33b61228241062208bc0c88ced1abf21d46aec2a9114d33b667685f319c53556207800e9aa30c5c18c800f09f6178c20742d5896e0b526a7c15d1aa106d613b81b49a8f13dc556499d84d6351a16ac2b1146228d42b082d50966267266ccd0f03fa30362c88595079a17c24ceca31131620b617a87b98ce228aa25ac2d9095d113e0ac8ad48653262c17a8a2a85ab28c451a85610ad20eac2a58543089e0ac419484b5062e09944c5894903fa08ba165c2d5059608ba25ac315062e099418c8349096a10ec25480f90f7233fc4c58d5f05ea08bc0fc87628f73187c1f5834905e235a4171805f03f235543b144b5862e09944c582f5133a08ba194c4f719b10ac61f58d4f0a86152c6068d0f056220b42278d630ace15945d28043085a114c25a87b9065205640a78d6d020e2d965b582a5912621ec15288448f7310b42af8d0f1aba18845638b6504ea1ee2416c01519a620b40ae800e9ac7358c2588d669ac70ac41a48d63142e34f2600c4a30b1e10342f8444f889e30026b3c2b1181a353c25b8d669adf00c40f34d67869228d42b485611ace19c433b42b1981a353c2a1854b07d635bc66982b11ae312dc5d24d6f894619542c74d5385060a2c13780cc8563303466984b70561334e21c8d52856330346a785431a1e152c1f58a3518020eac2b482b11ade187c21d84a70b1e179c6b8831d18ce1ec456a8cd316fd35be6878d6f1ae30c7c5dd814f021a1a726b7c31d0c42355c13a8815057e2dfa158c2b10c3e129c6b4858f0b2a017c328821f13590ac629386210a0e09bc3b186f505621d9a6b6c6210a0e09bc0374d5380260f3c6a94cd9946a30041cd8aac9913243c47288911572216a606cba91a9e303400a8013191212842a1865309f6188465b800504f5303625b8c891a9e152c2a183eb146a30045d283ab0ad230345d44cd184da09bc5854c0d82ba12841a484f709d2194c27d8621097a00145ed8cd104ea028404d8c0d020a3362668c0cf19a203e46068cff19b1334618d810f18ce33445bf4c899912004c21c83391aa535ae31b88aa9ad3050c0a282889a0f341c4464c89896e353c2a58543146a30041d585690ac232245d44d679a7a2dac6b2ca171159358e4568d618c6e2392644c3eb174a32241a48d031aab189450b875b11be238446e8865112e15fc0e04c89896612f44c583eb06920c7418d816f1aaa187c21d8c89019e2f4c1414c89821e357c3b18859191233f26afca17058221226aacd551aae18826adc40d001d353e6a78d5b094635140ae84b707d628c461d8015105a003a6aec07700ea35742f88b5c958f07ec0068531158d35760ac815500de09d40544d5b896e290c51880130872354a6accb5b095d353e25b8d4e9aaf09cc13a80729aab3544147800b1aa735242574d5180ee055414784ae9a9f0fac5218a311876004c21c8d49095e2ea421c80150026194c27d8cb70c9235365e98b089a97236c50b89168e5f1cbc4d486870eb6189422088e29a9304e40aa81289a8f0bc41444d2b886634aa6a2c24d16420a02272c4e50ec1350e13887ba95bb09bc56e42bb925a224415d885a80732334438891b11de00e442a4d4188e611ac24187089a7f32bc31b81029a7b22f469dc637125934e61f0833906cd34a62368d29155934de4858907121222740e0886a9a6b18dc457403986ee00e2699cb6b117d34c603c831e9a5f0a3c19c80729a5b)) (q (ReplayFast.packedGroup 6 0x4c1b683ab075230ec1a481b507362d6c094807502960cb42ba8d731282259c10f821b043a171c24a8da10b53075c0f34495819e041c24a8543911e14de15a8858892b18943ad857f0a6e285c46e432d86da0d24331856f000a0cb21cdc2f51aa22a5c6b941b5896e0b6c52183eb06d610e401c84af097a004c61d8349036a04a403b839b1b8a35ca1cdc4b705b6290c1f5836b036a262c61d8ba912ce087c3fc41b5896e0b6c52183eb06d610e401c84af1316345c61d8bb505620bd46a88125036a15d42f5840f001e09646e641b5896e0b6c52183eb06d610e401c84af024a262c17a836d1a2e2ed4158856f036a192215dc2bb10e90cb6397832d1a96285c6ed853c867b18cc1cd432d90ea245c55e888e836b181c24a81b485b700e415882db12ee16a2180c12900ee0cf216dc2db1b660d6c19b833908720cc40098543096e00e41588349097a12cc2578111025201dc03a85a90b5e301432f85c70bde20b44b381f10c9e149c18087b3106e247c46888f3114e243453d837708362b4422e84d90b090c066b286250eaa1d6c3ae86a914361c8c5d7830105922bc450b832d0c11193e327891f11c62344479890d06ee106c381464f9aca18943aa875b0eba1aa450d872315fe0ba41648af1142e0cac304c8d91462146a2d4c2db1b66004c25e8339087200e4257812900ee150c19e84b705b636cc2a5898b175216a44b3821f0c91162e43388ed15ae226219ecdc517510b6e01c82b10c9e25dc32786090a96150c158898b05ea0b6c2b4833d0b16354219ec2b113162fa401c833d09562d7a5f4c61f095208d25afc64f05b60d6c3048039056212bc0938dc904ee197c0398b0380e217ba16dc98b05ea193c25986090a96150c25b803907d60ac41a48d3906ce10e4257862104e20b6a416c929142e238216dc65f04d60b6c2e3822f04a220b408b8af111c62344220841b16061c12578c625142e1d6c5818a3191b2106c460482d978224a2327c6090a96150c25b803907d6193c2b38565174a34e421c8337060a12bc09c805f1aa212cc6a08be91b8119e613582828c9f1824305c98b096620b2304c54b096e00e41f585611a720d9c21c8337095e04e4092805f05ea28ac3058607092a1822250c99d04d608746eb42d19aa207f425583cd1bbe08d416882e0892b07d46aa439b89b623ba19ec4af1bbe08d413c8d2e85b3157c2b5836c82af087c2ca40398072129425184a107d60ac4327815709ee13d427c84b7067a0ea41cd856508de30ec16c8ad4867b12dc0ab84f909ea13dc32784a509460fac158836d06ce150c00782d99b8a12544c541578c9e00e425084cf07d60ac41a48af116be13ec27e898b096e198400286490cb20bd410f85c70f6228c44b38013002a0cf46a6815706da15c433c8c0b08821c144d482d90c7633c44894c0b90ca237c46d84ef10fd19e643988e1122a36dc44641578aca159c33c815701a60a72600c87d1572211a33cc8f111d2230c4338ac90836095c581872082af19e4460815711b919e633c844082af28141bb815695e3193c01c84a507d60ac41a4898b096612dc578896b067a302c1b6857118022ea411a841f04e237566e78ce31a2218cc678ccf108a1302e3278039099e15942598af1067a25ac6008ce517d318cc6ea464f80720fac2af856b096e0db212dc8630552225201ccc0b007213dc15884a51316193c5784039896e00e460583491ae600e425984b718162bc4267834906b6096c48688f3123e24a456888d084b7285c47088df1182236446a8be911b900e6605825b056212944c58af10072193e6ee849597520e9e17a864e8073096c25984bd131612dc6058af1094a0fac158803884b712cc4c58af109f613f433183a7001e179412d403980720db42b78ba905ea08d423a8271165221d444782bb8546229a01cc013099e0d241ad8563092a2f6c5d4804305ea11d4067810f057618cc01c88ee98172bc419e80150946259c6058d85001e13f46f08bb1043e37143fcc7f90c9137860fe898a9bbf09dc0fc82e49bbb13d427c800e9bb721fc0cb88649bb3222c15a8854836b06d43044dd785e20b720dac1b505b937360fa8dcd045d24d6156893487ff0ffc2068614951323ac464891915120f2c4824dd59236249c46688ef1212172c522c3cb14091de613b8a4485a309e416880710ef10f861f08c82907b09dc41e4dd390de17644384dd18612228a6e7c87711220a8c4544dcd83be093a5c0cb811149372e6c88898907b08141724039919a246c41e80389b93150c3104dc7905201cc6e2c58f1b0a17c26c9cd93114d2bc66d98af092d701e44b54dc39b121e926d9c4b71b66159451a4dc190ee36fe15488a89b7b228c1548870946336cc33084b70c920fac518898b0452150c5d24dbb90de0acc4444db984d234b431081830f9d35d646681c110c5162e251865f1aea17a42c58265045d36de0cb845096bf19a45af4db395e212dc51a85691316152c1a48db310ea0aa44538db70566223a6dbc2f91b4136ce4c584b70c4a36cc5944db58c76237a6d9c2f91b420a2c0558755136e111c6884db18c6e22ca6d7c05115aa0a726d6c409070d363e21d8d8e9b57027c0194da98de21d3a6d3cb6b1165270e21989c29b3b22e445588b71b3a22ea670cce11259369631b88ac98170f346054da3856e) (ReplayFast.packedGroup 6 0x55453484ae962721b4154889e94d32e1c1d442338b5608ca28bc3170a2e01c2119c2330ade044c2ee86b709662af44c584bb04be1f1e21286148d73177432b46b78cc6044a2e2c61b024e2c4c548423384662ca22b1c5310b22163c0c58a688a3f13dc32b430788721f1a119c1130cc619da0e1c3191a2a003c0cec00b0ed105de2bf8b010ba6156411985fe82c7070c2ac41138a3e12cc4878563124206744968573071a15d40ec86711bde044c6d141498d6e0a840e441139256249c2e489190b3624b43fd87b7107609f425b88e50c4a1d543ad875d18862784580857f1a3616842ff85fd15c625a41a5825304aa104c0bb819b0d721afc35b85c50ce60b0c34c81c906fa044c0b1830709ba03740a44def8cee368a677cde91bc5147e28f8cef1bd237ba556c53b003a14e2528c43304ea03bc5c384a50151147e556851f1bde12dc4c585b918da37cc5288a489be718cc42a4def8a3e2ab40ce8dee9be321ec52d88449bdf12cc3388de31bdb376c15a8c3088030f7c13384010b1d37ae0fe8a909bc712ec6418648929318cc484451f8a3e25246774d71856e222a4a4caad0a3e0adc636451f8a3e378c4a48d709bd312f44a64de7845208940f34cd189b6045228fc563033a15cc2ba898b19a2378c17a8225007a147c0f34de5856e222228fcd811afe06ec28f4de3833a12cc33884bd154537862dc877704b22a042ca8d53880e17c2668c19d096619c44c584bd04522a8a0c7c433031d2aae0d48d5282db123c061816d15552ab6259819d0ce219dc2b185750976262c0d48c2f175113b63418aad157e0d04299818309d928fe0d4805e831f10e421d8a3e827b08140c7413b827604f41424a2d945a33426edc6371089181e0d9818302fe181a0cec19d0ac612dc49688e51232376c5b888d29bb715bc5784dc984ee0b8a5e1c24505bd2c860fa82dc8b5b003c5e142bb8b5a1784590419d833a0aec6774609957e09e431042bb8ac60aec2b7819d096e18946718755136e1824319899711bd182631988cc833b06743048ddb1ae1182615d8609033b0aec2b1819d1b92360c6edc5ab1baf262c25184a51a9537262b785ab131612dc25184a50c4a1d544db8dd71a970bd40fe8d510c3a0b8a0cec2bb0ac6352c25b856f033918264c58d7104be16ac30482f51b91352e6a58d82833b18943aa89b7033a375e31b8994896b0214040851a833b16ac304898b05ea097c0fe819d096a2a443b44c4984e6312203fc08500fe206c1bb83949bab07340284dc983fa2a440ce87628cf30bbc0d48678994f01cc1e94c6f802a14bc653419d833a07ec11746fb878e20a2303c6070c9f0f1c2ca46098a5e0f3c3d0864f0561181e1358c6f00bd12d61178a9103220674512874287e706a411742bb8c120aec2d58cee8577182415d8cee8173144c4b683f30df602e215dc6091ae2182425d8607111e12d415d827119aa0574188872f079a177c6f084b8896b182425d8607111e0aec1388cd5096a0c44189861b0f421cba303cbd30c92262c30381fd16ba259c6e444b586260c4439783cd0bbe12d42c946e389f2080c00545178a6209dc37140b9928a02e40b285169b932a443b147f98a5e0f3c3fc481580162052098c98b08861454289820f026136ce25582e299ab36cc54e8cd49b670b7c16e811f1aa9345e4b387688c13345c15f86090c6e2182304c5ab131607f417a896715221bd429882770f4218241718125102936a61388d72978b18dc5e24d73953a262a3e3c52f0f8d35960df85db0ab135560fe805e8ab700bc016855a9a9716ac4c581fd05ea259c54887110a6209dc3bc87a10c9e0b8c0aa800c95b30d2456c8038989f08746274d178c660afc4384d0782ce146a1fbc3f7066933c64368ad7113d32ae0778381006d1ee615f82c1107d182e25d8bd28ac7151c30585b10a52154c2b187b88c17182c5d44c6394f60a0a61fc92312122d0c2fe4c3b856e341a305c60b185712f44e445638a8e16ec2b18c2b0a5229ec2a94c2b8b76182c5d445638b76182c2a38ba90b7614a42a98563145608a44c54c0d81c200ca5f4c2690aa60a1c295852d1b852dfe0138b7f039e30325c3c473073e11b2347c68f170d2f762198526975f10cc29485530c421dec0c0827512ce1d8a5bfc185004d151e2a3803896bf15fc4b44abd89f6318a305c0390c1614a42a98a7b0652158c4cc82d1931614a466c82d08ac714a42b186070ef616423dcc4b3131608a43dc460b957a182a5abc3130622003257fc63311dd2af62b18abd125a2bc615f8876957b33bc55e85450c3a2bc4179828295e3158c5944abd95e22af44964af199de2af62b18ab58072154c53d8b28952309e455a4a7b835e262a4ccc439079e0d1c2c7840b1b8920b612585f08ff30e041a3472f80162dfa381c2711855193e2f089988c13343c5484495987e06c21d4cb8b08e50dae0078ad517b90b6e65582da865b0f2400742db85b611ca180c47505c6091410442db8a5614b401942d99b522d5a158c439001e049425741b591a6243c5cd892a807300e415881b512ee06d401c84b707d60b6c1b5843905b2290c25784bd002630ec19683008737338c48c432d896e0fac16d836d06d610e40da85711486262c61d83491aa20c14310826b1ba906d625b82db14860fac1b58439007212bc4c584bd002a))) (q (q (ReplayFast.packedGroup 6 0x1d8c175c98b094e16e46b1410782120bac0a585730aea041c33b8641073d041e08482eb0226247c0a58573111e262c2dc8106873f044c33b80390bce17a4283872f1316382c0d48e1903ae0c1c4b383a30eee079a083c0391a4612dc47184bd111e17a42f3872f0b8e0c746ac862104ea32e406783cf060e12bc1b7839f07462d6c0998557020e1ccc5f8885885d7042445e82eb1a01066e360819a85d7383c4c585b90212044c0a58581045e07dc3978e0305d516064c585b916ba12f40848113029615cc2ba852f0ec60a2c175c2eb065b348c44742eb822615cc2c0857485172f8c6198e031c3a223c397816f056a0f3442c84af01c2342c535410982960bac14585470212186c1968b03131606962e181a50aa50cb6084861b02260a2c2a38657065a0eb64c58641035e154a196c1130212195c1458547087610e430d898b0c82154c0d28d1f1a3201bc62f42919bb208ce31d82908213052c11982eb0516151c0848cc7131612ec2e1832d164e06bc17c85530c3a0eb2196c4bb1316052c1758109198e0a2c196852704d206bc17c83ad8a560a2416d8d0b095d0cb61198b28852321ec15a88448467044c0a582eb051615a42a38109198e262c25d85c30356154c30e852b05220b6c2578d0b162e08ca16dc40707a50a464008c8c84cb22941548872841b24240b4885483c306b469641098516151c4c585c302120be40d78dfd0aa50426089814b05d612cc145854703c20a4410684b7097a12ec2bc85470226197c56682670212352425783d3002a14ac58441098226197c0098e0107a60e2c257849915060554292816f075a0422106c98b0b8612f425d8e031c3a195c6f982650c8a345c1068d57160d0a464c585c30a8e15a40d585530cae19146fe82338c4a1d6c2bf8c3a83c3044c70d8a07097612f40f08579170e2d6c2578291159a08ca148ca071c3a03bc148832d0f3e00ca0f0c6570c8a190425d898b140e151c2b481ab0aa638346ad861d0a5a323416d820d1a520784233829a960710ec21c8d1f1605158e17c8562988b22d462188ba851731140a5857513160be40d48da1096e0bac3128755136e0a2c0558e21088622b2710c63b1c3f0ab44514e0d9316195c5038e1b0c823832698c63b11452b3603b8d3084672e1c1198481159a03ca70ec31b0cbd386e5348a069c070c7432f4d1780ee004c1e48129095d3116175851f8a3e382255ac887143a311444642eb82960bac2ba85290b622ad2175c2eb0a8e2f06701898a85d7044c17585e90bce2f0421d84390c3e186c4c584a70b7216546b18787043e01bc1418c5e97830bac25b898b0b722f0433b8e0b05f218943aa89b7022617a428381d70352052c2b98c9905060a2c01e826f0156079c22187771a2d38666b685871af1385e5c38e1701da2b5270ac2ad11252f0608982eb0bce38545e086ad0cb5385e3fc8033170d38561758bc10c4a1d6c2bf81130ca2262c2dc8039097a171c6ac862104e609d415b88890e4a155c1b783069ab318742c38d590531384e44b887914b6210a175c2eb1c1f186c4c584a70f3930ce705867685d71894089814b0ae60bac5e085818b0219dc089898b0c8219140d4803916ba383c03b8c33060e01bc708c26f0505383e0d4865f1c1b356c18f45818cee33d43fc8b87140e141c5dd803304de027c34184af0b02262c32281a91ab50bae08984b70cae0bac705c98b0c8a158e0d48da085d7382432f82ff0cae262c320856319a6083c17586ad856e319a175c7550d520f3403984af0b26023c08881f105921d544db82e905d6221c403887f0f0a2cbc22186950d5a0b0400d4e09856e21ea703c40b080e0d1c0394e05916e22ec45588af12ae22e26bcc4af1ac635e2559c5e71565200620588009c03027c7008acc991b14ac35983d30b5d126624c8c8c9c0706ac5ac4d478706351a6fec61d0a8a0a0a5f3c5291bf908be1e6879c841b2d642a9820d045d26564ca865a95330de42c24995849a10cc5348b87109e200456a47c79b5e158607289cc85ab053c0ac810c84672e1c6a38b5b07022a620a5c1130466265416a82330ac2044c0a584fb09d21a442f285bb0cc62a5c4c584bb044a1f1a16ac23302260b544cac66306510b5611985610226052c27d84fd09ee13a42dd8663152e262c25d8225084a189430a875b0afe26520a5c2330ac2151c08985bb0966198c35c8a970e26262c25d84bd044a08a421285530c2a186c29585e5180a37cc1e98be68267052c09982d49c030f8c257420d8a5a08326fec5910f0e154a119c1131bde08ca32ac3170f3116fe4c585bf183d08ce1198113117a19546fe87990d2137f635c8d008cab08cc08988bd1bfa1a4432a8d011bff091425184b89bfb044c68186b98cc61ae26fdc31d06362af43974df98c76040a415c2711bf101fe415807f102537e618a89db174137de006800f0e2108ce08982331bdf262c2df82f5152d113e27b844f1bdd1ade6fb88c88a3f18ec6b842338d6e08cc4c58cc90ade2ca2227c4330a3e2e1c55e8c050bca113a6fbc91114a623aa4cac5c70bca01b4006800b001e1dac5028742846712dc3128755136e08cc4ca4df591ba235450288c09be70b540078a98932b265431d891311be265c4664995932a22d26f7c43309ee147c55e8c050bca29a41b54d1b86361962534c4f702b2) (ReplayFast.packedGroup 6 0x266646e8907123a246c30888ca8527187c21d84390526130c0d0803305351a2e47a89210ff620ec493890f1256234c2e4837713a6106c67289990d0a136426e8749036a095c129868a8527186c21c8292804b0dbc0124ddb857a2172553c643154e2f4a6cdc885108221e406b893c9b0f366c4504d7b90a6210c655ca990ab12f8e23f846d195611aa408c8e5102224aa50ac85b056a2242408c91911ea24844878bc911a518665f189188c23166c61c45bb820e1e421d2c66b145616ec50a852b131608a41128811074a1862212c4bb097a262c4ef8649044a186430884249adf2ea46b5c1071ab319843154d4990fe2af615a8848942b12ec2dd8a1486d7195c32d8abd0bca0daa69acdb1121d0fb60d383ec8643173c1904c6785420aac4204c298c6e23d2563c54d0a9e34e40d581a1176128b669c89f59b0a1e1c2ca49958302153a425c36f08220eba1d4c19112f90dae219847f06d605540ac83a9095d191e114805e826b026409a80cc82e3136c55c4107896e029e08380a70abe05c43308a2b0ace151c32d895d1316191c1148b591852154c41c89f51606187420382130f49082e15a884a814f12cc516810702e225742e389950ae215b412780a704162b1c5f8c2a111412b1e5638bf10542227a5f8cc6717e234d415088989a6b2f24693c2a11129319e1508896958f23c446788e1129e2452105c889111a21fc443888110fa2f2444240a7820e198432d831d0ada257412684bb13162b1c41c80a7080e3524257861b0c3e082c5814ac7931612f412685e719a625345518ac700a2002c53182291add304e45b8b658c76246a4cac10716ca15dc4ca8c1309261a72609c107156e05c25c3cd790c3616524cac171020e19845b2895d145a15dc4c98b870b8e33e44ca88b510c221ec27788b8932b041c0b8895d0b8e19845168b650aee264c5c3865b19f220e420384bb014e26546098dba985b23ac440886709de23ba609cc0b1a9212bc60981bb18ce156439989b7185a0b6e443859b1115029e05382da98cf302c6a484af182606ec2ac87330d0a26dc3a48bbb185b110c05a8d869777295442e4b878cb60c7412685e718ce2dfe15a871896cb28b4083817112ba198432d824d0ad6075435c8713008612ec25e8b65063e2eec0a7815505b6033c3168105092d0b6e009843b05b612ba5b2c31d1a1a37cc56a861f0f4928b60b881070cc22c5c33b84bb0e8a2f4c6d089f48e8b12ec4c58bd3045619220b8c4b3020e05c42b385650a8e1634219842d0c4e120c51584bb0bb212f44c5864704522d6461485530c3a14ac516881916c916362af85670aca16345578b7f1a66173c5b588af10c222ac45983770836095c305c98f0e8a18022c6c55f0a8e2ea42d8858c8bb3182c5154171896605c408385d9170e15c42b6842d1316189c2418c2d19f133d65b58b5a97c7224446988770f06216a2ecc107170e15c42b685d917c62aba616cc2d191b221c15a8850985b322c6168cfa9917224446988e5121e216c62fc34f1877106c05a816913c930b66d28db1008230b443e82b5108d30b62e7834f187216643248de7037627b439989b7088e30c405a8dda903b173c5f48bf11ad60d3c20d881d1a692fc6463894f11d12fa646088d511b20f2c6fa4b8782e22a925bfcb6b116d2a9662a8b6b056621820b8c10709662e1c0b88571154a1764544cb7f15112aae31b892095132aac5444b7f96fe19dc3368be39a4e2aae55588f511a623944878bc986ee1cb620d872c9557173c31b88af115629144594aa5820e15c421684bb097a262c2418bd315550f4e25d83d2813708ac552809b050505c60b88ba8978323bc49e8908975f249c2cd8a55179214ea5c3c10716ff2c5c5574171820e2c5c0b8879f0fda2d6e43082a9112521ae43582a911391fb631b8dc08f3f19dc58b82690932186c21d84390f3e1fb42db894d0c8630b4142817d0186304a58bc66b161333244c545418ace1504293409b81360332583cb7710f5093e219824f020d2abe6c0892a94d3238448a89a3119d04a648a85cf12310296257879d014a29d40944a2d80de01cc0388df293ff09b43f286210312379a4fac65b0cae2b3441c45458b96172449345418a8a15045f4499993fe155a046c26d011916362948553133206bc0d38bb1079a163468c8aaf00e116362f88be686431a1450288d4849f10b4313865b073e195c5348985049a0daa111c6371255074e1a788d282e315dc219810708fe11ac1c08383145a2e1c67a84990a0e18841098e1703a636242c3858d0642093c0b88223044a0a223e9c31d0f622b544c4479f84d22dfc4c4829702b2343c19246c1801637da2eccd7f12411676063848b0fa5160643382b3110115ce1a78285050602ac0c889f4898705f401a442d886610b423644998a0e09a46dc86210f4a14bc6c4442d88d62e2c109440191be1764472439f8cae0e7c32d41098e261cba083c109020e340a1cfc8011071084e26184ae8297106c48f85c9106e1ecc4798a0506ee1ce434286f10e461d241ca859d042632fc28d4107820e151c084814b022614a42d88ab30aa629ec5e0857910ea1dec15489670b22165445385e9078e2ebc397838b063a32e432d86210cca10b421d84010ec612640be80e5053d082e0e58d7b0416322a083c1091a06042408384390876)) (q (ReplayFast.packedGroup 6 0x251c443419d833a2c5c5bb419d814a13ec27e8b17101214442f28dff18d104ce18d851080a7038443f8d61014a13ec27e836d162e198447086770bb2237c46d85c90b3604cc0ce831b00a630f20cec8970c561e542b88864826723544608a3106ee35aa070c133033a22f407084e91a7503860ce88bd026634ec27d84fd0d22038431d89250bd214a42d88d6703ee31bc3b18b911a4103860ce88e3121a23cc45e8133123e09f469d8bf112520ad442c84cf0d22245c4a388d10c7624942f482b31a4621d418d803d039a312414e829701c218743b183cf0f3a165c0db823d03cd2fc634885e50c7624946ff8798960b24642d88926833b12cc0ce4aa58ae218a240ec5b105161e1c2c8419d8266067445b8aab09fa13ec45b866100da18ec48d895517e11a4e005800f001a1d0c4a3871086db002c007836c8a23199c2f28658833b04cc13e8511033a1a4c582881d0b1a2e9c3cf8ba8903b22fc45d881d1b062a92582c4cf09f613f433081030542224c4c9895517e62c146ce4be78e1e0ddc62d46a38d462512349c8b3115a133c55c8844833b04cc288819d099e09f43498b6b17ce360c6148be701f618dc487892b11a61a2c4a389190b1a1e7a6c1c493007a15c458e850b02b6054452f4be784fa18dc50a4693826614440ce84cf09f613f45f38d8311e21dac3308df312f6219c154889912aa1a4a6f9c6610ed623a447582a1113225544c988ef118636f62e486109b07360c6de8ba70cc225ec6f9837715ee171c32c831b056620526dec66116c225ec132825b06ee2bdc2e385c90cb236f42d8831f0a52343a6c1cd830cc2264c6a68df306ee2bdc2e3865906362b442d64df38e8625546c747438016003c00687429a9b353448a4d838cc2360c5df86311be6241456188c69be70a8444f89471129363e31d88cc9b07245413286311a9b2b0c4674be7826613f427d866117ce18ec15a871912aa21525f3c2a107130ad4421419d91c2358446a8661157a06745b08a3111820ddc4bd88651a22095c31585470c16171c2e4865911be0c6c2d88be6833b2af433084fb11aa236c6a68a3111820e241bb8d6b033a237a1b6c00d0ed1067627e84fb097612f4251898b06da25346be8d63060e06726b5c5c914fb166c53e4d4d8c623332695c41d1a9d144609984cf0a2222bc456866b074a22d4695884513262b0c4554d2b91662ae445645118a2209f46948b6a8a230e94099827d1a9a14446948581099e34ac6b58d6f856621b26b5cac30566218a6a6c6671a9a353e24b862c9a9b199c2b5862a9a972ae442843a58cd6157c1d286289a573334694c66b073914462b584930a2133361598864955b266c5564133896604ca558c48f08462ac22ddcb2f0b6a2e4c4b645b58b4e16d2099c0a5123e23cc45e827d0266234448688e3014e333449485bb1792345e3cf8916999b029445e8d3b0d7216ea3e3cca30f8d20660088818985732e46154cbf89f234aa00cc0810031327e2dc8d4a8a8b17d42a24c7384ea31ca5a0c4b71681323e3378cc90db1149668585249917320c6a64b8792ce2e1a212c4b30849206613a8818860309ac1804c799a3e34a2615c1551a9d006600c8cbe97cb2e9c6664b6f80ba31e23acc26b0eb10eb61d685d88fa709343e944a180ba128259ec4391b1d16be27b85ae962b2d0459e42bb80b20aea28bc5e90a2d1fe621c87f8958f09b464743f78a622c520d2c52d03490f661ec83f6815f01e4057433587b20cd2116c33917c90136116804c82c725b4532894502c619ca1eec3dd06a9176e6158554851716c45b741338bb60294083888f1a760ad442c85bb111e0acc6918875007a2abc099843b04ea038414c829b063a01a42f384bd051504ce3b1852f08720f3c25e898b095e084c4a680cf1a2e07dc0998a6a955f31240e5831b194926ae26e8b6282c7174c0b148118ba2251236dc929106e1fdc48b859b1559176e05286db10210c2e18585db0c991b6e05286db0d7234ec15b8b768db7029436d88119c1222f23b2c1c70ab11b6e63482b70b77029468041718cc637ec00440a5820e35ac2dd8d6f096605c421989ab0cee37d42838811085a120c563898b0c8a19040528c8b0eca2abc4568845115622d436d8169069e106c1378c9e955f18dc557476590d61d940d48e10993f0d8c4f24c8b8b7636045574ac78cee10cc7058498955f35bc4d581070b7612cc0b88df5102210b42418d6b11ca243c495891911a60d3c20d885b02d219dc322864113ca02940558c9f050926ae08385bb1ade12cc0b88811085a1e7c2418c8d19f226ac45688b3108a21ec62f88aa945b02d41a789e4814b10cc29783cf18de1a0c25e80a4935718dc6b581070b7635bc259817110221e7c2168483191a322c495481188fe18ba0b8c5bb1ade35ac4088171020e1e7c5578d7f103b20746c1479f8a5216c42a68a2d0a9d05c60838a5d02e220442dd8d810f3e18dc45b88b3115e211444985cf09b626ac08a479f820e35bc6fa86771ad61e7a0b8c10714ba204431b88ad116622bc422817110f520466b58d6f0b76041c5638df51022041c6b78ac71bea29746f94df58a5216c453d854e9be735ac42d8d6f158e19dc6f3879f9c161e7a6f3c2ab11512b1e6b58d6f020e34cc50a8a5d1bce14a42d88ac69bcf35ac2dd8107142a29744084ce59222) (ReplayFast.packedGroup 6 0xdc4058803b0d1a19cc0ca897c8c0b241c49084db119616fc55c88528477188c029811707260f6403e862300a61d8c11d874b16d2136c2e78c190c0a1c7c6c582c28e9727144de89f28c0b1a144f681bb141624f406982a105661b5c42f423b87b20e4c3b1807d0c46014c302874b0e3e08ec26d85cf1832251c6c5878f058508ee3b187b71076234c4a3873f09b2137437586e913c226dc4c185bb13de08ec502474b8e561bb4505868513e601fc1fc873f11a624f44f889ed01a60de40dd85850dae225239fc37715f918161ec83930ec601f4302871f0b7e1bbc26d85cf1832362c16182b50efd1bbe15a885a8dbb27844db85ba8c0b188c029872b141627cc2df860509b624f42e780d314161a141fc85570ab206ec36b86dd166a1d2c5d146dd8d0a314c6bd46d784e20a6a302cc5310b50e4e274867509d201f41ec890b19d6306448e88330f5e0764302871f0dae339c4678459069e1054385870f13c226dc50d853912fa29c41c9821717591b5e274807d19d6242c2df897110ad184617f8da9170118165058a53119e314c2b88a5d10ad0f66274807d11ba239447085cf17d20f6466644e79796139a1ecc5710c5e124c55e41db822a193444b817785fe36a203ec4e90c46014c3308de30b3237a403e8913122223ac48289150b921b5c464819d10da29543a486850ab20f64678407d8c46014c3308de31bd216642748177143a2224440887f111a01f442e8bbb0e921cac342853b03b6156203ec889143a01f420e887c82ef188c02986611bc637a42cc84e9093a05da1ecc1bb04e20c544c98c0f02f32afc5c84177822e05e4330817711da23c44778dbd184a230c20e8c2c82ef05e416283d90e3e1cfc3a4860502ee246c30886c3856621ba308c661083a232c30886c3159105de33086dd0dde05dc43188cd0b9213ba0bbc99302ed1bbe33086ee8dbb1b7456846c3899e1b0a3b1c02f005600b44e846ef979226ac0bb86310f1e1f5440986ef119905de4d587630dfe1c144c189a902ee156c4f985b5056a1ffc42a85c9016e17f23b1c9c514b61ffc42a87c10ddf17242ff85fd04aa094c05b46058cc2181236ec4cf00fa1b0e2e3895c8c0b181433ac2b310e51816534863119ed0f6639589e90dda282c5c9866109ce14e45d9853b14b6266c00e807f100618c43ff41798cc2237447088df0b9205e460587490bfa28c43188abc82f31a1446a88df13a61724460841d181502de20985c9128a2c6c36186c9016e30645c9867507b21bfc2be898302f225a228bc51704f2049c5fb45bf8926275a158c3cf0561145e2f482030a2e14bc2c6c3cf0b2d05262ac835302921b720e1c31703850d4e502855716aa0de41a942c395ee0dec38f87490ee23054185830d05862c4453244e98c46014c1f6c66b0b7d029e29787ba80a7014c45e80a71a7509b60d683ed03d508fe2d88a7b1bea03862a38552814f014c070888f117a09b42ec80a70d2218ec3278924814f014c070888f117a09b40538df51a01052e0a588d083d707bc0f5823f03ad09b602980e1111e238c45e8223121a23cc48b863b124a024430284cf014e16346af88a71252247c27480ab05562164136803d11a20ddc1a786ef15f909b64c5864503520a0c0f781eb04da09640eb460580a622f431d89250c0a163602980e1111e30cc2c6460580a6245c47980e1111e22f4111890d0c76249404888a71aba21d430286910c9f128c4c586411af91816471891f014e0aac42c8929128e23443fb88370f6613a401e80ab08861bfc4db898314121c7422d845907f22eac4d5851301b60dbc1bc84110832058c1d985a7069219d22c6c58d0cee09a44c586410c8a0a0c62781a312ce370a2c6c67704d234b43e78285189e14c45e986430c9d13a633b898b0c8a3302111c6631611014e0708053116e2aac45b88890cc219dc5b24053814a038402988af10f622cc1118b17117613a44b588bf0c0a173c61e89cd0376034c608893c89d3029427d84fd02060c6c61e824b12b5088e45788b3101e1e2c05284cf11262c5c45d8223117e173c184864d0ee2282c342893d08b20dec6554223962e22ec44980a5099e088c43084e9116a19842ec44e98cc219dc45c85c904c7166c3ca42239166088c113c66112f5088e45d88af115a22d44a388ab033b198420e405381c2014c274822318520294274896b0c0a067451e822716d630f44e681d1002206240c28a410fe2030c5408ba8844f13a4052896b0c0a2ddc61e89cd0376034c267845b0e1e15fc31b89ef1c161072111c22301c2014c27487ec84470384029819d09d22ddc11180a512d616340d683ed03ae07a453182630506089c30e8bcc844703840528053033a13a45bb82231512360c31b86939bce216a274c19d014a133c27d84fd0cc213a4349866111021dac3e3831b19451a4e26784fb09fa198427487630cee17643e3841d0d26231c6a687e9129e24123e3c5d918a21d1436946938cc210746958d4d0f8e0c6c3494763899e13ec27e866109d220244aa8c6889d313a444088e911e2226433b85d911de23ac2e48dbd0b36230c3ca841d10cd13a627488850cee3652274c4e90cee17643b18c5117e1316e42882ab113d2fc669882ab055220fa3b1c62b0ae235345688d8e8a2316144b444e9911a21e4154885d05562104318897b10fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10cc316862f0ae2070434180a70a622c2c071812708de272c1c341c1886609dc13c8b0b034719046eb8aee80ff120c2198b7901d22ffc27a86b308dd01f603f8d508077188c029803b0382068c47a807d15fd06ce0d6828280fb00ec3118053162e01f417881b30a5e0f62178c07d162e14c41d241a380762c5c31180530076068c0e0c26b05e619843a28282834707043118053007609ac179898b03460a0a0e0c37105e2188c029803b04d60bcc28e8283189e28dc17f8cdd095621ac3e780ab08861bfc4da89830a7e248449589271152070443b453f89b613a2255c2f106e214743118053007609ac25582f3050633740c8861b0f4a36e406980ab0df233ac22186ff0e0a26a429f89191596249a29fca090c662f0228ec62300a60c8401d44ab8c46014c01d82f306e20bc425584e109522bea274c5cb0c991386135830105c601746278c2e8957188c029832185e609ac190828286e300ec58b837081d70c4c07589cc86e300ec1b886610ced0dc6311805300760dc4297853107b309ac179898b1bd62a7401a807100de00cc402437185e2188c029803b06e20e96102826b05e628dc56382e3023e25341418cd90c0d0dc63118053007606ce13582f3050609ac19081b30456336454e43218352262a178c62300a604a401d42d184d60bc46178285035e030c02f412985e609ac631407d8a5208fa01dc62300a600ec094807d11ea00ec3118053074a2bfc105c5290b620ca4322898b03fa354466c807f89560b8203ec03b0c46014c03e88890252188c0298921074a0a84450807f04e217ac29485b11406029c5c884a71b8d01fe450827119d214a42d88a030b22081438a407d8c46014c01d807f00f9076e028800f15aa2034381851c82ef286c34786a080ff171c1d2812902ee24ac2e585290b6201fa0bbc129074a171c29a85c90b9e1514582852900ff01fc2c785911a7207f4102899080ff16c429481290aca15341ad82d080fb13843118053007604a40ed87710076188c029807d1122136c319864d19a2222c17f88790a5216c41388b9119aa029c37d872480fb00ec03f81db0ee21d24311805300fa082c20d8a450c02095c43b407d80fe076c03e803b0c46014c15083d902ee136c184c87705270af442d417795721dc442d88430c661934138885505fe35ca03fc03b0c46014c03f8177025221f4522889082ef00ec3118053025201fc0ed87710076188c029889109b618cc326888b061214a42df817710f1082e1d2892b19d618cc3268611124501fe01d807d03b61dc4311805300fe0a4c094820b12a2296a149c62300a604a45228293061b0a84454429381f60e342b3862300a609c41498a03074a1a2a03fc03b03b2076c3b8871f0c46014c19080fb025201fc37f8983141213a45d984db127a0c3422c8b35061619341bd83090a7d01fe3118053007601f40ed871f0ee20c84094837109d2136c32682ff00fe1c3c2bf85590376175c5d388948baf09c414b45d58b7e233a03fc62300a604a427484db06160c3407d8bb30baa1ce4378807f127a11641bd86970d62266c06f45d5976603ec0ec837109d2136c49e830d08b22cd4185837b0a7f019c34b85590d8e1ac40e4800101bd0dc65d38cd111a50c8609482b50417216c26d86330c9a2154184852902ee210a0edc03b0c46014c1b881db06422244505888509b6294c43e85f50416217415e8ba71081082e505888509b6294c43e856508b20dbc49e80d30d0a14fc1058d9a8a7f00f42498a5f177a0edc044836100ee099a274cba711a50c8619084e18c46045c02943218d0a01f401d8321140a314c1ec84de80ff2e9c03f43d985660f6226fc2b3107d0c863428a050c46014c01d807d03b6137c3428a0b09c22e9c46983211279138603e81db0c46014c26f82a10b7e225226fc9e914b61a14505885b127a034c150820b108511161bb8af287b32e9c431439386f2155a1b8c03b0726076c505803b06e201f44f4803b074a296c42b4393874a22321b8c3a519d6294c5d388ce86570a84452432181a6082a0edc03b0c4604a4029418f89fa0c6432d407d8076188c02988dd00fa063c3b8832b11b2076c190418f807601f40c7862300a62374195c5cf064304a447241db89b618cc0ed88de831f00ec311805311ba01f409488e5064223045d3818e841729bc36b418f91b2136c42481690a2a292438d89b503b505de0c7830482531984194407d874a238201dc62300a613a403e803b100e1f243c2888911022214443888d11222dd426d8af702521c7c5d582c282530de41bd8785100e282c342893d13da034c0dd85850dae21e201dc4e900fa188c02983d900762464488890519be04a46b7820b0ee218cc08a864d122605dc44f420b94161adc2b8862f0926352a0dec4db15ee0de41bd872b13d2282c34285b50a7e16ec5c9893d1aca06f434a894501b219ea01dc3d909d201f401d879710361f7447688e911ea23c42e7820b0477106c61c85a504761c7c3a486010162138426f8d07142502c63b887490e3e02c428c423b869e3182105c03b0476230c2df820a84770acc433403b87b201f41c9823b0d86241c49084db18321fac3d381d90c0a106c01d871f0e921dc460a851902ca02c42eb85d516a209542d38a8681631934195860080770d3c39589e90dda282c5388445072e) (ReplayFast.packedGroup 6 0x2f146d28d7f1b0218dc0a1418d803214620a1c5cf0f161f4440788ab047622d2068cddb1081029e4c48069139900e60288ca4806b01fc5d4803b00fe029427a8433014e11fc4eb820d093234cc01d8433014e11fc4eb807f014a13d4106849909f2082c01a8c8d19f2369c0a18cfb031a166401c87f9097a262c25180d11ac6294458541438076029c23f807f014a13e410589d7006a10cc27a820d093233e4646803f099e33ec2e7818d16d6166442281690286004c41a836f0aae2df439c4143886607ac0a18682831b173c62a8b6b09ce218201ac47f086603a4237818d10320e040e78034841b10cc29485b10d062e440a1cdc504e60f3c58540a780fe00ec2198143014e12642bb8a0f041908d630c88e4841b2dac0e5c86103470af442240a7807601fc05284f909ea029c2328dd5031b0a6c14e861d04e609d41928245049a163403840a7807601fc05284f50866082c0e6818d0346141c1348989014e03bc1b841a39bda28520c6c0e9196a11bc122824d17161acc2cb4143814a13d429485b109463712094c14301a1043e5e384ae80ff068c01d84330252182403f848308fe0b2c2e58ce5021e098c0c68d11073621ac154820d10e636f4431418d807611fc241818d099e0d9c3ba87230395043e0d18129007610cc304807f08fe0b2c24185eb021e08d2106c923119a21544388b43069e0b645fe41cb8c6624241068b430a31063601d847f090610cc30484bb097a262c0e58c83019a0dbc0c642cb866e23920e5c5cb19c626642ab89dd0c66072a131c0cf112d072e484820d1686146a0c6c48308fe01046a0847301e601d40ac82e11bbe12843de87770b51043e219830503ea063408784f509f2119402886d6831b11fc23386b306821b5c0e58072821f07d4219830504e211fc23980f115aa043c1e08345190601cc0c68db2821f103c25d842680ff068c094803b086601fc08782cb099e13e4079846f06de0f641cd82630b960d9c3b887730d0a2c042ab84e512350f661ec88e513ae0cda1ecc5cb06ce1dc434283d90c5d13864298a5b11110f662b8855719c90b2e219846d07b21c2407984af00ee2f1a087c07f0252068c0878235124224644958877124e15142778baf1122064436942358c66215415e8870821f00ec138807f0252068c317857103ea082c66e810f066d082e27a84f9001a32fa0fac2710622273a087c4ed19c618cc484888b119a083442a8b43145901fe0d18cdd034604a401d843300fe082c1cd810f046a07d4131c921125622a443b89270a8a098a0fac20b086607d417982cb094a1382272c91d10de166c52a41f583ea0e6a11ac46b07022c2c16581f504690b2e17987e483eb172c0fa825985420aa442e4235912224844958877124e151427741f590f2228c45284ef10bd043e2bb862e819f0964451407f8642068c094803b141e15c419b807f0c5a17ac21980cf0c3a043c1a0846b1bba262c252864503ea0b8a087c61d0a66060c0c6810f09ea13e4006898b094a19143208d5b0469096644f88a1113a22946de889483830b6c44641ab913e228c2cd88a4821f10cc235846d070e039c3228079064e0b72067c03b141e15c403f862d0866188413b8b0b0356133c27c8ddd019e16640e040cf897a262c25280cf02de0e9c12c82cb03ca043a19bc9211232243c49588d31b7a249a0e0c5cb06ce1dcc5808633187d06ae2198277161611ac236833f070a039c56a84bb1316322c32084af04b20b5c6e6412982520704296852b034600ec23f84e5097612f44c58a35190627245158a910c4e08742aa4141897a262c51a89c903561552094c1c10a5a14ac30e8129034600ec2198b0b024e0cdc27a84f9001614740a084e90d390c36186889089d314ac219852d1616049c19b84f509f2002c0718ccb09d22d820a0c1270866082c077831101520b7c0a080d08a3b00ec0d181c10a5610cc2968b0b024e0cdc27a84f90016159c31484e9931619140fa8a9086cf13a43198dd0866f10cc235846d1c02100c25741c1807610cc310827904ee0c1409481a30a3a14fc23f833703823774267898b094a0e9c17f85c4866f11fc21984bb191628ac3138b491a5e0d9c25783371a8114fe28e803b08660c14310827904ee04a40d18b0b0a7e133c6ee898b094a0e9c17f87bf0b8b373c27487710eea1a143918d370bda17145648d75119517b65df88788b8b19d4446453f88662c2c235846d07b20cfc07384af097a2a0c0b78be48a3b159c255c4bd131627240d5854e87b310cc235846d067e0e9638484ae834700ec21981a304d6141c05383d885e30c4465241b781d228820d1c03b036e068a105c27116f203a45a384f516ae1e920d1c1a319de18740f581270c8a272c17186e30b8907ae298852f0c3a00d437a8073006601c4037829b1a85068e67784330c42068c0e0c27904ee1c0c15486f4836f00ec1788cef00760e941058433036e18742978531038211fc58581270c8a2a442e282df040613e419341c18076082c0db80410a6214bc30e83a50866070409386451522171416f87bd0eee13e466781e683832c2c01a80710c4e32920dbc3a50866188413b81c10c4e11fc02081eb0f7a06dc02c85b91aa2378454083cd105a07b21d2c27117fe029c29883710bda049c0778313139601a414d4371806600d414d42f18906)) (q (ReplayFast.packedGroup 6 0x11645298bab01a60dec1bc801b074d036e098853505b609f425b8231099e064c47088330fe6242c48e86250eb61d4c3ae857f14121c8c1fc845b08b2294c5d580d306f2006c2ba88a4803718943ae87230ea6282455480dd01b6251435586df0036287c1ed835483270b6c267819303ff18943a98a0908b6034c2ba419389ee064c26786250ea628243ae87231b161d544db89c50eb615fc580813105b608c41b982510c76224c18b826b03fe188460e8127083d094631287531412116422d8755136e27143ad857f07ea0e34312875d0e461d4c504875b160209f44838d871756139420985cd168a18044378251035a15a43ed44e58c4a1d4c504845b01b603745548bb308b2251435086ab0dce006c1bf8981143d0dce5d9845908b615546c980dd06e60fd61fc8a9912d10dce5d588cb082a0dcc28c859f16a1064e16d84b7099e23742e489b306f60de431288170f261d6c3a9857f141225a40dd845b01a616141fa8896826313dc25b84cf0c4a1d543ad875d13c22c042bf87231b1604c4476879711aa23a447788f1184a23ac66d8dbd17562b8c2328b550b360d2c20985ff06fa09546584131896e133c312875d0e46362c3a98a090eb615fc3aa89b705b609f4118819b138a116422d8bb301a604c449189091236244c5d583f9165e064c1d3c5751145064e1bc80dd01b6058c3a685a703262a7a098c4b709ee18943a98a09099e0b6c13e819b0eaa26dc4e2823109ca0e343ae87231b161d6c2bf89e1074e242c48e891507f2168409843a7896e18943a98a09099e0b6c13e819b08b6034c22c8755136e27143ae87231b161d6c2bf83a712220fe41bc89690b0a06ec44f83f584d20fd21d3c4b70c4a1d4c50484cf05b609f40cd845b01a61d544db89c50eba1c8c6c5875b0afe278453f834b074e14442bac26906360a62288c63b06a722dc44983f90a21066e312875b0afe2c043aa89e111b2237c47088dd11b6166c6218a7f0b9225a41a98a550bfe311c370825503351396312875d0e46362c3a98a090eb615fc580875513c2063435b84e519e627cc2ba845908b62eac2d083f919ce0de42cd85c912d229542ff8c470b0a09544af451988360dcc543825f84be146216dc4b709ee0b6c28fc3a700a507ce2e48af706f20dec41b87b30e161ccc22d896901a606ec2c28a4b114d000649489170b36247c2e488370f66278439e86db0b461684000804b0d321bdc36581f306690e2615b888c85b70e9c28f40d99b6a22b205cc6250eba1c8c6c5875314121d544db89e10462036447087f30f5e242c491888d122a0e245c98b2f0b4602e206cc6250eba1c8c6c5875314121d6c2bf8b010eaa278415b888b0f921e144428a1d05b622244438881156a15645aa8393131e2eac1bd845b04aa284c6238a6501b219ca256c5b5165e1a6a252ca3111c10cd62be83350a710e9e18b898b094a0e9a0ffc61f095a07fc68c457591aa238446089d311b9155648388c714a623a20c6c18d11b1043e08784ae8a7f0c6432f41cf8636073c139829e84bb00f412e453b807a2f3a296c04d180d14866918cd6821f100c19f810e8a3b0c5c59043f586360a7a19ac3f506690f6e1ed8512882f15d401f83b2842317244b485ff0422105a276c1af16b1048e09184ae811706bc04544e9862e197a272c8cb120e278c48e425f82ca284a0f7c25f03de08ac30944658b361482227c257089e1d2454388d1057221f2227c72b0a762c9c0cb888e87a70f4c10942ef84d62674177821d05c501ae035829e884f13ec27e800e884b002c0078030827f04fc0b7427b8a52046c09185b3132a09ea1f6c013002a09ec3fa4069959a0c7c0348830817b02f422a43e7861e14621ecc73117f90ede2438aa4876b19b431443a599421f3a09dc13b02dd0e6e62782e2868b0d1446f438988b223c20b9c2770976262c64181f905c5057e0b9815e868b2424491834512250dae007800d006d01f625d8c83131612f44a681fd00f90d1657e88cc866f319c1c442d7895e049c16b82b10c410c36336897285b314ac2968070856314ac296807284cf09e44fb41a196920d6c0384187994a075c0d0818714c607ba052c8eb1192244444f877d10d900d62598034807701d403b82b0806b00ec01a84f7014a199c227836b0c51029601d803509ee029427b866112ba33bc32d818f062a20e4427840704cd0aee3d187e7104e25ba01bc037006611ca136c3251b5d097612e81cd03d900d601a8b17007609b401a82bb0cd6261c212856d19e90aee15d826d17510aee01d826d014a13e427a80350cd616ac324898b0946087c15d8595064a014456a861d053d03de29680f685972f0c171426d87da00d2133c4331a8212ba11dc27717190456219846b08da2e2c1d2407f876e0ed41f38266806b045401a8dc1022a00d403f863716b508362bb8a0e822b00ec08a820b88fe275a0f5c571141d050e2b3826c822b01fc5d4807f1a6a01fc0f58143014a076401a84cf022a1a4a0f5c5670f3d050e03f80a5006a133c01d8483141e2b940a18ba8831b241448588c714b224220a1c1d90866050c283818d11ca243c49588d312322b2438f872b0dda2b6457e836f08de0c1c0718760831b36c408acd7f1b4a360431b85cf115622d4449834f083604540588c390eea1bb42d285a70e4606341cb4143861a) (ReplayFast.packedGroup 6 0x387c0c980db055a37bc45240db81b6387a043c37b010d036e25b814b1b32037401580db0776073c31d8892839f18943ad8b010b922e8c3a98a090afe0fe41c9896912ae1d544db89c5016e071c2c2894508b61aec1b9859b18861b74108414b9262052c179826b126d052e49885f505e609ac15689330356310444f4149974627142ff85fd17be284a034c31d1a1a32dc692402b805e00ac5f787dc80cf00641cb403f91c6237c518846511b500ce25b8035029607dc001814900ce23cc21984b700ea01e40198e1d063617a43d8810718e62db40e783df051e0cfc4d8846b01d2216424d83b3007e328c67e403380ce052c47982330bd2281c01985290b62343a019c067029623cc11985e9140e091412080030cae07dc0a48433096e01d40198069144e11ac1ef83c71486120442c84170c820ad4118888e80d300cc00181490296019c47981f7114e041c21984b700d211b410983df14860ee46ae8875007a07b6155885880d300cc0fb80030296019c4798233020e17a45038241049207b46af40338296245c001890d00ce23cc0a4892903ee08cc08384b70bd2281c669865700ea01e42168387093626c408080e301fe00cc0348d6710ea16642dc86430fc2113a119c14b1a0607de0a5800300ce23cc03a8079062e097c32f888f0f6207dc138829f01d214da0fbc14b04be0cb20e7c07907a6073c038414b80060b6c0a4814b0bd238740fb8a070482091432b86411a8a0f1c498893504632f4c1f9898a83ff12dc06e41ed874207b20fbc0030292052c03385e91c3a088a0f9ca4307be066c63283ae834321f457e8886832b22b445988b515fa22aa0a5c07900ea000c16d814b0866065418d8e1d0f6231cc5b6828f07be18943ad81a10afe07cc16c8bdd1ae107ce48d8e1d0b8e0c6c21984b70aae0dbc4d8846b01d2376424d8ca3082d068603c807500060b6c0a58433032a0c6c70e87b118e62db414783df0b8e041c25b875b0afe0eec2ab836f136211ac074849b076600fc6518232832b387c16d81938c7638520a5c2db00ce3412081c2b710fd02de26e8bec80cf000c0a480b700ce052c0818d9e829714a42d881f71315040e25b8457016e014c033814b0006041c60981930c76040c53d8d708207040c5b385da832712dc22b810300a618943a98a0917661d544db89c50eb615fc58085350006041c118880f1b3a22e41c685c912d20fe41c981bb06e6116c069835303fe0c6c0e7829f0c3a09d465a81a08297115c25b80530006041c6cb8df501730adc442406788ae12dc05b80530006019c2f48e1d04a212dc22b8103016e000c083805300ce17a470e89a5032618943ad8a1b00ea0ab444f873f112a197c15f8c9910be00f40344067816e367c25b8457020602dc02986250eb6286c03a80790006304c033890912261cfc05c8e1f1c3a1ec418d8c3c8173115c312875b0afe1d4c50483f917661d544db89c513c208c419980b880cf040c25b8457016e014c312875b0afe1d4c5048c1307f22ecc3aa8b0113c208c42e489691746365c0a5827d032a137403386bf0d8e18ec45a8c450b36311c15f821103910656312875b160217245d1857f15c60de43aa89b7138a1d4c504845b03fe14420a5c4570c4a1d6c58085c9174615fc4e9875314120fe45d98755136e271411880b909ba251431d88b50dba21ea05bc1030462000c24e8517062e0b6c4868929124a097c447800109d2091c18b826705b2097c447851708ae02dc49281d9032a052a05bc2b310e9000648f89290b9220dc3fb87b3058a245c2cd800109ba13644a286dd0e8e2d542fe85ff04aa284c05b8b930d0e1d02000c91f125217241628af7000207ca12fc26b05e6097a000c9b7172600021b9c4dd0cfe1b841ee8a1686ab0a8444542db862e01d403c82db0f62091c51b8c5d12610cce41789091246244c44584dd0b76251216dc3170573000c32f41038006040c0a4c5e50d99040e25b81030006041c4718149057212dc2f48df51c3a21fc1538896857312dc06c4149896e238c0018231029217a470e80dc83370f7c65e4103846212dc46e88e30006145c18b81030336052212fc51d1315066e25b851711be0c5c08188e112ae2304274824704ce0b640ca82bf10c906562b484aa8293237446f88e10b92238c46c88db0c4a066c621859b0eb613bc0ca8a57160215fc0a4413186f20dec1de41038bca198c32e4003896e00d4001869109f613f4098828d03b6040c006842700162b54028863b0ea20adc404867704d2194c14f413189f613f4070c2ad1019023e2d880e10515000e0018131011d094615688a484470ab444c408f896e13dc001851700a6023c4984193855a2282098c64f12a903761568896811f193c33b400389ee12dc04780530006179433182231a3624c206dc63b1165023e32a80028037238c43f82b910c9000e25b8035000612dc27b851e800713dc16d84b7099e04c400d88ed0f2e206c3ee88d511d223bc4788c250c4a1d6c3ae8b010afe1c8c4b48ae30376036c2ec8653187a230c47686250eba1c8c3ad857f11de1f743cb85351132162c56981ad0ad203741a483db06661544001808f05b1037650f80ab1526366206dcbab083610545cd837504bd006e16d81310a6a09f425b8231099e036c46f86250fde20bc484891b0ea61d74504872308b6))) (q (q (ReplayFast.packedGroup 6 0x1c4c25b843304c618943aa875b13c226dc50d857f007e014c4d8846b01fe0a9c66b807d85e609ac1424053896e000c389818d06de0d140b98ae3119e265c48a403f91be237447085c9007d00de0008003086600cc05b803702b20c74029807d19a626c40918386806f000c019800100a601f40838433016e12dc32d864101c214a4145823f0f3e1534341810f06b6060465c803704f612f4076815e81c3000450385c70006014c0198433016e12dc08180f113620dbc31287550eb626dc2bf80e102e20e040878cb902360a7c0dd855d09c105c600180330002014c50385c70d7210cc05b810301e226c41b784b70c4a1d6c2bf80e1143605c44d98173923a2c3c48841719366241a081c003000210cc01980b70206270c0738c988207000c0008033086602dc0818123821e326208dc4331ada141c2c38123006d043e0738bd88207014c31284b70002281c2e380030d720dbc3ad857f01c2286c32d803300fa041c21980b717160e1c00a898b0c82075c5c38787043607a4132825b10d62bf458940e18aae237206dc905132e231a05cc1951175014e0008003006610cc05b8053086605640aa810f136102de005836a80fb10cc4c585b903fa0bd4548896700fa1de401b407d86323454007803680a70004019800303ee281a000c4b700fa00040294087815629aa015c5d30ec90006000802b010e14a42d88ab2810f000c019800100fa00ac03484b702060844001803300d21ae405c83890d72179c1e6865f00d218946f2875b1436041c5668077056e221c39f887d05822ca4420803d155e329468f82950a4a12ba034c5e7079a197c566865719a6355c03b80690c36190425785930c8a342c3c3828880d3179c117898a805700ac0008003006601a447686250eb615fc3b5831d0cbe171c2ac81bb016e10e42978527042101a6111802b8002000c03e802b096e14a411f8107020616c45b3854c8057000403e802b00d2021c32886770d59021e00080030d7200ac31280870eb615fc50d807d00d2171c08380db023603841c581711972171c2ac81bb052d05c61468033000612dc56a800b00a200343608b3d053e109400b873f16da066c3e540e18c4a1d6c2bf89a101c1046e0008033005618943ad857f00fa01a42e3808701b616b42ac855703760dbc07080b681b7000c32d803300da036c08d861b0b0e19046bc898a8237046c0b88173094e149a0b9cc491b7505c65c8806e8237046c25782eb0e29046e08d8c2b129a165206dc4390a5e149c6f24087896e00040018033005618943ad857f00fa01a42e3836d11ba0c742ac81bb010e02de65c8296810f10e41e78213053901a60018033020e1ae425b865f19a601a4686831d0716002c03686250eb6286c04380db0b5a002c1b684250e22066c39f8742810f2db430d85970f3a31da015c001005614a411f89308057000400186b9016e00cc03e81ff0c4a1d4c504875b0afe041c2e382ad113a22844068087140a156444a81bb0aae0dbc01581bf10be090464c402b800600040708147101600ac35086c5057e12dc42f81c903e605d40378c27024503865b38306816f01f4000803300060ae466981ff020e0e2c05b80db8a52207205bc07d0006041c000803317c202dc35c84b70c4a1d6c50d82ad113a2284452889f0e7e22540f98934816f383c257407d800200cc00180b70077022c397803b063201f429f40b7800200cc00180db011602dc3b5831901c1022e2f3808b0cad0386604865f0ed600ec03ec125107a01f4037858904cd036e18a8da8816f000406d85e70b8e00cc162857b0c961274312802b0eb61d4c2bf8a0901c20c6405b806c81c3000c01982c50af6192c24e865b02e2038405bc5ad101a002c007800d010e02dc3678559038e1a8a0b8c06d01c300ec092883d00de262c3228dea81b7000c29f80010066195c070808b879a262c32081fd0b25000604584b70066036c029800317d605c418a8185111e052c20385c704e2238c24e817312520c5448f892511e6243448b80010b36094c2ff87490d0a073a045c0db0066000c045823312460024389831d1a1a32dc00587508467036c045800304661c4c6cf808b01b6000c119871300660c540c283888467000c01982310466002418e8df8846701a4642423197d60c540fbc0090bdd036647080090e260c741b6408b83ee341406d81f71826000c08380d9046235c404580db000607dc0838c130066365c06c82311ae218943ad857f143617d4489873f119a08cc2ac81bb057e325c4388241807a3292119c5c70cae0afc7058870846318943aa875b0afe278400181070bea1724571896906de06ec31d8e05046609042ec8231057e2182120c5f5096e22d4622817914fe11940c88349082236846968989075e0bec07f80cc846718ec70440d9896e07dc06c4231835a2a9c6d0408b8bb2262c320808b142d084615b888083ef12dc06d8033062a17d40018beb030a171c312875b16022e8c2f7840704e20b14325849d03ee237c445821102e7064c58184a902e508463128755136e2e4c3d589e1095a244a0fbc0db00660c540c28de50c4a1d6c2bf81cf92d206ec62e41938c42064c257418585e628dc61e8da1030a063e10e82088213063c08440db896e036c02988a71a460aa4447832110e9064e09382b0829717bc29f872e81b7) (ReplayFast.packedGroup 6 0x17a0e7c81f000220ea0e0c4db09a222a4000889a835718d44544181830211120d0c63511f1066e3e780970749039e4a588e481c709ac33582f30c92277c6b481390735014e23b862f07fa19b4330819b08ee10ac2b385710342330c07180e9169e014c0df84090fbe12dc5ed8509173a0c8c0f1829c81c71c1c330866d08ee10ac0eb846f08d6038c07384cf039e07a42e583670ee62c040e081f10356267a0f8c32b111906ae0d58a8e8383349c43e41ab83820a840d541e99256243c48c88d303d224820e7c4b700b2253458c8509080a327c0e741e98836249c2a2859b0bfa1d243a7872b0d0a1c8c29c838f0aad075e02e86610cda11dc215836f17162ed405e84b70c82075c0f481e71256243c48c88d31242249c20d854514f907a66b18d5106822c2a0f3c6330c6a23f20ebc4b70cc2074e59281c8839f10ac1f68d631615072659888be83430ff42b8866d0cc2066c23b842b0342032c25b87070c8a190433c8d770c3a07244a9846f15d62e2c2c78ba88393068438384770ae2032c1fe86451aee18740d48da1085601044ff86790fbe19840cd842900ea075c0f38de11751071e6bb805e8343159c0d08a2f09922ed20d0c42b0ace15c425b81bf03420ff4336866103362bac264864106d230dc4a08305175106fe23b842b1772254a0d0c1a100ee056c4fc8a2e834303cc00984c906d1066e2b6866b16a5032e21584550196025c00989531b5a11ba05ec48b086202f20cac5a514e5064e472838d007631820c6c5b90db1061e3c08902830b03a467f41818dd228243c04179928623da0b9c63511fd05c630f843509860a0a0afc887157224120acc3a30085052e33681418c920bd436c4123809a324a08dc4d1123a2b0c2ea41178c8a2f5208ac6610c6a24aa089c15b020d043e02f89c90ead042630e861f068d041e28280010a15040e1f784cc8203000408940ff8c4a009626887550ea61d744db8a090e46110413f851306920092076c0c909162e0a034c1a7075a24842b2855f0a92234c495841b01c232a403485130a36133c0b4885b09062d346df40698abe24ac287856511a61c8458082bd17fa216c2e38545090601a42c7846b08de10145a540e18a1e23d42718ad081b706bc38340198e0a26dc50d871d072e006428d40d98cda02e632480b7898a2f4a045c5290b6201a420585f117163612034c5291716163a029c479127500fe29485b30aa606bc0d38bb107c6017a01dc8e503a6246201bc1af0a9d00ce2f48e1c80370c5432d400189660002001c5e51a35000625b8035003600dc45e84b711c624340008033000600ec35c8929007e30242f383cd130a272c03482ff0b5e0444320888f06de0e0c2c982e9049e345c46881f10da22bf201fc03b006e006c4868001086600cc00184b70e5e00fc078831d136211b4083865b0c82014c294879f07321532029c31d01e226c448b8053070232e414c405381e226c41b7890d096e238c35c89290e5a234201fc72f007e26c42d780e702b20f3c42c8053140d00fe083872f096e10cc01f8df50f3e223c0878536807f0dbc48f872f0d7224a425b88e30866245c01f85c70aae1ce43788afd11a2043c1c0885900a7046c67e403f8d72357443a81070e5e10cc503865702b2334c236898b0c820e1c5ae83a103ae329201dc01b1a0600de00d80010066000c01b831517d612dc219803b0462101c20584af1362262c0748859026a128467e40378036229c4868001086600cc001803b124a014c494803701ee022c01f89b1123e172405b83c10792320c6538d891522049c10482ef0542223a05bc43301ee247c01f846b136201dc49488a7095e0b5c0c981270e12281c30e8a770202381c4688547030e21d41ec8ad68117000c019801b00a600ec0a540538cc6042201bc03b124a245c25b88e3086624a401b89b100a6247c6de80b711a1014e18c812501ce107c2a14037925200ec49284b711c6247c0a58dbd0706234200dc0370002000c00d80530116200432b80b9079a14a45cc40b98006000401b801b00a6022c2198d0900ee00cc05c8a2719660f041e48ca68173000c00080370036014c04581070866342463c84b707060e142338d5702821e92045c43317d609c4203819280a700dc000800300a620045668a0680a7006c01b8001000610cc01f846b00a6120464c40538002000c2198037003600fc4d8805301c60ac457d8930807f10cc205840305ae281a00dc0370002000c3898033096e00fc2f383cd130a272c604808b0b5e04444c5864105fe2f84034836f0706083c2c981f10c4a1d543ad875d136e1aa450d87230172006c06d80d90342223206cc2e90591006e46c80d911b61294460801b0a360e541a681d9003100fe25b80370002000c3898077086600fc070839f01da100c1fd8a43136211ac074849b082e382c14840ed82f22db2070c003007e00dc0008713096e0fc421984570066127418a8beb0cb6171c20589b108d632cc4c584bd0c8a03a424d80cd104a2ffc2508625071a07c40fc87550eb614cc4f089b70e7a2c041988dd919f2352427089b306fa1b9436f86c9022e11041ee859b066900fe01b8001000601dc019803f10020c7c503403f806e01dc0008433000600fc0298383016f182453b4053896e126c08a403f806e000401f84811a8d00fe00180370002)) (q (ReplayFast.packedGroup 6 0x94656488f0849f23ac48a8ad11221090647b890711d2231c5618639120a0904484424580d2319a120c567162908fe4f089b71559016e02d86488467220c47b8ab91099083e18c83170015070e01a80cf083a238446e820f038608c646088d711b22354533830f14a5070e01a88d70c6a23944c281c30cb619642f481d6841f00d450840cf806a01a4067887f11b2235c26888d50d022af2067c4cf006a01a410786570036196c126831900161c4c2f3823f02f22cb411982310c6225ec15080ce846703ec20e8232847f291c3408233846626dc38e8337111a21044428af510f908ce6338e128463213431c8854841f00d403484e3041e2244340885b14b626dc38e8a4711a6216c694821d921e2bd4495420f806a01a431a84e3148e220c47b88c5073a1a044bd88ff109a317c0fa420990fa294c44041ff890611dc04682690da61e942a584630a8107e621c89c083ef08146e441f59232241426a88f880e710ec21c806e80e305742fc406f80de01cc038800a83cf18dc31e88f50002239a0f2c2810cbd076e01e8b4d01d214340a8808883af140427f800a8283002c2788964825f131c4e440eb88f60ed206dc8ab0c7a2312066c31d001502fe2638aa2814f0acc4344097959a1964206865a80d30bcc13580cd00d20304142406983ce05040fc8211019a0044330866d00d209ac179807d026a027405f809705c60b2c0fa81f700be0f8c1f486210b12029c06d832700ee12fc662846d08fe1aca06dc2f300d2050433686610cd6033410881f901b6079c17f807d0156027404b8011026a07d405f826b05c607dc02f83e307d218842c480a708ae262424c82830376077c317820b032204bc0758919145200ec22840eb81d6135447f884d11ae23e4462816903ad04be48288d90ae628ca075c18d0ee21dd44f4872301d604bc48540eb8a2614542528169088e21441a78846814f138c2818c8103b603ac4c480a70376103c1b78ae881b708440668011028219b413582f301b607940fa8a03013a0a120f2c2f304d6079406641f585e607d418041f984220504330814a83ef017426641f580ba016426640db819a0bcc06d8adc83cf033413582f3083e079604c828483b7138c0bc81db11522aec42d41db83b618d444d41db855618d4426418d8c9a18d42e788fe82b3079c5e889028297248431a88fa819b01a413582f3042231ec0668707043a0a0a066c7fd019a0a120a0c14b042205020a5c2f30c920fbc13580110ffa2a8c02f875901322dba0a0c2f30c920fbc1358c7b04421ff402f406984d60bcc6118283050a00d406180bb0282087402f806907de1922034c26b05e60a140618c23006a02ec0a0828302fe0874330806902b201d4104894d029614bc02f80770cd60f1456d415984d604ac165832708e9052e039807100de005a0a0c26b05e60502034c66b0cc219b413582f3050a02ec0618c23006a0a0c0a5818d02fe08741b8805f02b223d4472890f120624ac0ed8c4f10ee2724295835d00d215320edc1b30b7e24644698171883632420acc26b05e60a140618283184600d405d818d043a017c0bf83710cda19840a584e302b205c462781f5041214bc4a683c50b1e171c0ed847505fe19320edc97f0ac204aa0c6c26b05e628dc1718313025505c613582f3050a02ec0618c23006a0a0c16881b3034e06bc4e483710a560f8c3d280e5025611d45fa82ff17ae163a0acc77113d20bcc611803504d60a1405586350886235a0a5ca0f090604ec62c80e903ca05640b8846e8283321c51b40b984d60bcc32489ad1392170c09c8d69034e0c02036c2f90c910146464859b1199008654288da801f199405c400d8b6214a45cb400b804232bc0008821001e003400581db002e0ab43974039831a0502010c0170e5e0ab4005800d001e192c69f87670e060dc200bc23100a216b401084910e320ad400b40318ace16c40a5879e802f01442d68021091a1d0c2488719001a003c00584850ed22b5440480a7101a083c01c876b15aa029c40680d7001a002c00781ff002e00c40a1806d0e220ddc1a78a7908ba1c2c38789e10afe14e42fb8a048043014401085ac83b7076c3eb4051846608c40008821001a003c00581f70e86121c3b484930e3200e43b584d115aa014455d81f884672adc11841f9957207e2118ccaf001e003400586350daa084625b803483f31d9c4c4880883ef00e43b5800d0016003c0ff801700da07dc0f88cae83ef0034005800f03fe005c036841b00721dac000882109a22b3c3c0403983ee00e423d85ad001a002c00781ff002e11fc3a1841b03f21da410886f50ace1c441a7822f9346088e22085a70437169400c421183ee08444068483055e1c6201cc211101a07dc241871900720abc40a4039801a003c00581ff006200e2109cc530e3d084656a8051131220240fb848316fd07de55b800f00160034585843303ed083e154881483ff34a440a81ff1a8507e623b81f883ff07fc007800d00160004333882b0fae20820ffc00f001a002c1b8827104d907e62158b0a83ef208431a8cae83e70efc24f41f186ee0f2c4f841e991a621f421f8847006a231426a8ab883c7016c081414f88ee03b4063892e827709a45ce8b47029e04ea0ebc41b069e2cfc28d415787d60a246b484530999013602681450a5e154c1f5833902ae) (ReplayFast.packedGroup 6 0x1741f183e90c2a098411e81330b2610020a5c0570f2215b4335814b10c222b459b81a28297015c10889af04221e442b6814b0c7a0a420d0c789019a09b20c1c18300ae1e442b68d108307097c153414b8cd616f2052c63d1159025e31e889280af0844335805703aa052c05280970342323c13340a580ae1e443358003014a301438980cc814b015c3358003014a075421f87910ad6093c6a7414b814a015c0ea843f0f2215ac3358c211a9d029602b81d50f2215b4131866b03063084071814b014a133c6028713063207d20c1c43f042219ac0c18973036a084433582098c92185c09741a1842202942678a0d04c9060e02b81d5087e08443358979051a19ac664897903aa08443c8856d04d2000c3068261025e0fa430a85e303ea1f4c2b0414b803609c418a829902b6276a02bc7910ad608440a5843f03421e442b682630cd6082402b82b10c5a09a43698819074a060c0be898908c61882158c209054f1e442b6869c846b01a406dc2111649015e10481a101b601a410887910ad615b402b8c8f09c608d202bc43f11ea21dc490885b1b82015c37586d313c20ea2104c1a101b601a410887910ad619ac3408c8f09c6082411ac9970dfe282431b8bf281b7084413180da834310fc10887910ad615b4131866b054e1a0411a81a10cd60a9c34082110f2215b4158886911061e0c42642b184c61e442b5856d087e19ac15386810c6a08d2153c43f04221e442b5856d04c619ac15386351122246443b803b1b6d0a9e47c88e710d223ec441834f0f06065c426853d12e61c9c2718c34854721a4154889a84bf122c335862c841323d45618920836b16ac13240db91f218d448c40a5814a075410881b50f2215b45df40a584221e442b580a504f6036c3c8856d0b02029413d821104120a3c45b4209814a09ec1088209112618f444d42098f2215b410880a504f608241bb8a8d04be21a2148c0a71105082639c86a514a502963c8856b0ada029446a88c110ca237444b8be71b1902963c8856b0ada029443e886305462252052c7910ad615b413182090d6e1c3c2bf80a484131e442b5856d069e110437f8a091b960a4452982090546219a148c791069e15b44448db710dd0a3e31e88fa851b025c133c1f504ce1774132427b8cd631fa13cc279175102a6054806e84f30004132426d8f32093c00442678cb2057432b41f58016041c2f2873a82bf07d40af88da84cb325438088b884c719ac39b425f8c7a2182047c5291712023c0ab41038206192202dc2fb00b5096e4c289550d3e002a129c881165a136c0008890809b094c026412f9676192205bc0b70cca04ba05cc0c30509001605c85b1135a00140a2803e825f04bc32440378b8600da127c4f1049d03de21e80f6809b14a42d889ad028a017c114804d1749094e1f183eb0019094600a83431761093e279800a848b09e40374241845a101c2c842398bbe1784005423784d60b8a119c61b0b22101c2ca42318c3610d421982238b22165c1f283d0843710dc21a806e83330c445fd40e18916031c08540cf806a0382044c5710112326c4724089887e00d410585710332033c271808883d7121c08d419983323274472419980d222fc21f811b806a2cca044c571019e16fc08d407f892600f42b88cff14be004c0448077071601fa08dc43f1911033e33687a8817f2f14487409b816e02fa036c4850922189c36c84c705f2026c036401d806a01a400e8661036a00d40bc811b006a00743308069019e1bbc0cc8233003a033c33086350ddd066626a8193856a2132067c11b019e00d400e86610cd607640f5848315ca064c0fa819909aa23fc46288fb0387173c20d834f044630e20ccc92b11a600ec4cb841b08a2268c0cc821a832700d40e1892b11a6064c38f8ac8838718d447f88c511f623e42e7841b069e3184058411b806a007433080e6819f00d400e866100d2138c08d8c891296138c067411b806a00743308069023606d66388882829708c4462411b823600d400e86610cd616fc27181b5029618cc49541b58c72239a0a5c179029618cc490414b95a218cc469411b806a007433084e30cd606d413885bf0386052c01a85bf003a190433588ff121623c4491811b122a159c294854d14060cec51a414b89c6052c640823711ee2b44462423792862b44118c63511a5070e470823111b906d601a801d0cc20a8406fc1ab11350076694801c819f18d4119401d81be007434081c3148e033c034897b02be06d4600421982be06d40f4415f82be21420dac1b50f5a22320dac34f036a1eb442b41b5816a05a4511844681bf00d40bc401d8386033c00e88e9083a25ec46389051586241a00ec41d0386033c01a801d11f6247447688cb08363244127401d806a09040e180cf00d2091440987d50f1e233c462889510fa230c138897b1192007438f8a0b000e034c31a8299062a234a00ecc19157209c44d58a610832104c509801d0dfe1c144da8a0913522c0400385b501a62c6c14c85d306160c540da401d94c2104c4d584191426266c220834b003a037c2da872b0431037e4b681630d5e1ce406f86a5000d08663a485b50b4e0bb410c87270bfe08dc5048239000d09161228ac3049f25ec127424584a21c7c4bd89e9132e23aa120c1c3019e00d403482450c621a0412082a11112223443e8ad11101)))) (q (q (q (ReplayFast.packedGroup 6 0x12142468669013e00c402641338922316c02b812b00460004147800109221234242812b004631d4334813301ae133c31e8657118a235c2e3894e82671214246870b0e1e278450d857f0266225c44a834f06ee28141c885f70a7104ce09580230922000431e82ab109904ae0b7809e81c72a6c4ad40db89f213d400540bd817a054c00840bd9b56054c009406f8a0e01ba020c17d0361008e01180410aca02f401a8b251ab222fa020c0571176010445580bd006a22c401188b703ea22cc56288af01c6036c07cc48301f1038e456884515ea0af438f886113d2038c09984428083224c0f481f5116622ac05e8035116222dc09588bf00ae22ec0208ac5115e19843404041804601040a1869c825702f401a8b22817b07d405e40cb8282053a05ec0cb017a09a4011812b1406027a065c201017a008c02b815b085611dc0e08661166e3424065835f037d056e45d8201115622cc0ad8861116e22bc0e08001116206040c28844837f03bc0df42018f86008a05ec15b004608043e180bd0d3908060ad8861056621ea0adc0570402008c2b38ae502b622fc104861d01820d7c2a685b11a39082645f80230c6622e42d88529089215320e5c52b00dd056e113802281b30c3c3c04023916e03640e5815b0cc2082445d8c9d1156008c459800111622cdc316884508ee22bc2688af91172048c15a887a8413199c1ce42019126036c1eb415b841a015c43081cb000222c406c88b71176056c45585770cc218a45a9848b115e0604422415b81b2121c31686610395048e091815a839703640e0c1c1096e22c206cc0350402036402b8661083a31440e540d9916a22ac02b88bb04120362106c1f51165036642288ad069e268c22085990b3626dc45c871d01b22bd445940d983aa0364152420980ae22ec45588ad116a22dc4bc88b3179222bc02b80db041905c6245862e81b707d44598211116222ec06d86610b7e1a0459b897b115622bc45681711169036e06d88be84032c9445f41f584f2080445f866503e908062598b2483eb0754449809103d30a8443d41e3869e169c12a8c4b0e8e2a1a0e0c635117d069e10d8c5903820734275412b889a069c09541db8902076a0eac66502822554127865a838311f45a641638ab6058a00dc0010035035e22b80d6836f030467641b584e606da05cc2690171068e10d8be2833309c40cc419784d22d1a095c42f032d0306139812a80df0304037411d823a01ba090c12100dd03be077806e817702ec0374127824e01ba04ec09d00dd065e218806e81330264037412b84ea01ba051c0a300dd004e009812a80230044095418b87061204238403380f201d40838032831318dc45840e181c2215a06bcd871b22116c52980d7108d05064aa831d028105be334814f06320c5c0a0414f8cd2196c32c85e9049d053613b82448297187414d81890f4904ee055878c81c3053c470816f119e0384248890b090623c401a88ff123a134456189150c6a24ac330897b11c2242c47888ff09a22b0c48a8115813e0136048804c81c3053c01a80e081f303a40218819027633fa070c8ff022a18b205ec0c70916010c076846901c2053405e814b01f21674137836517aa191c143414b82961a0205ec0e1091611a40a680bd170a03e20c2c661166d053e0a78b3682e703a40df416f93261984495821102e5057e63e815b89962a8a0a7c661125618d425b88fe818b0a64086810b05aa03140b7414b8906053c291846880f7031c03d40f3913a070444c409f8422027a058c7350161027e079805704ca0564330801b11fa027c44d40f384ca05643308057003618e4451826500d20d52068c7070b86307a04fc0d104c9006e1388315003619642068cc70bde2e84123882505ca0bdc04f812a81a318e403480bf8542220a045c08b0436187c05f81b7008502fe241842b086e0612045c05701e60344215843301162104441888510fe22440ad80e71bb5022e02b80f301a210ac21980bf0116062c0a5815f1296056c1a788ff187621320c5c8e510b6084c10e415b89aa08620a5c03f01a210cc0ac40bf81e6034405f40f38cda2b7a068c66115be10cc21580f30cc2015c0a5831504b608240f180e701a20ad426f414b8856052c00e869c829710ac21980f30cc22b34104859902b626e40a5863d109a060e15a888282b7015c0798661007e18b441c84610cad052e45a89a3115503ce4bb8461156d028610d8201046102362f385e90015022e0f488c0807f039c02b85290b62052c01f80350116013433086270cda0284046843501e634e45c4877b046628ea079c435146a0032050c5b10a522e2c0068bb70b1d0236235846f02b62bac28484050b1d022e01f814b0a52015c00286610c4e022c046821b1406149c235846f04de306a01fc5b100ae11dc2158b411406198405080cb0fbe01a401f40a18a520d7c0df80a1137e09cc0c580f30b2a164403a8d528297039c4e385290b621534145879f1a7201a45ca413381560782075c9fb15e9039e2b380eb00a600d4073879f04c9039e02980e7006a2c92075c0530ace03ac00e40e7948e198404440e39be222b202bc14b01c6075402b821104f6039a071c18300ae08443c8856b0ada098c335814b1842038c13d88d910fe236c46088d710ca237446a84d10f02065c1bb8af70e16171c4f08a6d025e) (ReplayFast.packedGroup 6 0x18ac31681ff0f99019603280628007000c0eb402d80c61d8c3ee802d005e01fc3f386610ff601ec02b87f313da1ce433686f10fc60acc3e280530fb2082c57e87d480f701ec3e4407f80f61f24032c06500c101ee33080690ff618dc3e840658ec6039c3ee40638fee00b401789a680c30acc3e2405d8c3e066c3d2402b86320b740fe82df0232017c1ea8779024214bc198804702a60444000857b129a163c32485c70bba199401587070c42086c31287550ea61d7435a8a090e460174483891d11f623b4533818509a209fc1bf849f16561b9202ec0190ef2188410d86250ea628243ad857f00ba23643c988d711aa134413f82990ab204c444b405d8c4a1d544db844301560a1414c89308093094c442402b86320b7c16e80470ef204842978119129a163c32486650cc217742e381fd02a6044400081471202243448f89290a5e0cc42bd870711c6188410d88f300560a64453402b80322b1446884d10f661fdc02f83d50092245c57b837b00ba00ac2ac89450b0a1b2422d83bf0e161ad424f405d8032134439987390d0a26dc35a87230e92127c5d58149077e1bcc0ca4049821e15a41548874808f08140fe812102320f1402f404591fe015c48040198032207c25b807e803301fc00c881b00c2018c0238065008a01245a8807b106e01744018635107600c43308823076e204c06c810a80ff01ec41b8035103e01fc403806901c101fe03d8837006a207c40b805710660184031804700ca01140248b510032206c02e8803010a09f409580b50ffe020c41180fb14c22b1438f881314162b9c03f412b80f620dc01a881f0032205c40d80850106208c60b8a60810701ec41b80350105006603d883700ba200c029812b104601ec41b805d1006205c09788130032039c413412f80f620dc02e820b100504ae095807b0cda20da095c07b106e0184031804700ca0114024805d1006291c4bd83fd10260aec40b801915be208a00cc34f008e012402e80850032265a08bc11d00bd042e41184d11b1503ee26884db039d01ee31280fb00f6208a07dc0fb055a202a07dc0fb05821ffa07dc0fb056e201a07dc05d100609a407d810b0156293440b410b80ba200c095881b00ca018c0308049008a011c0f082bb022e042c6964117902e204c312834f035d042e0d4819f091e00f40b6810b00be034c606842106ae06941d840fb927206a422f405d80ba0afc41b407b82861d7202ec06100c6011c032804500922d4402b883300ba204c03d8035103e03ec41d80310cc2208c56282bd10361a043ff40e18c7a203a067c069164901ee03d80e11045020e40f8031019d01ee287805d03b2045c03d82bd0ffd01ee021807a81032d3c5ce8151027d017607d883b0cc20004070882300ae20cc0418081010a052c2e3809f12b62574267814f0c061664324812f00ba0f8c2c982cd0501053e07d883b0cc2121c316414b81c2208c02b883317461d3c0a1c723096903ee07d81178566201a07dc0690c6e203a070c031107618d440f84b10069033e31a883a806f0a2c53d80370b6215344fa81170e0e34e2044c66d0c5500ee04480350076027c09981c8811300ec0a184b1007700ec4908057019e076404488d3042223d41bb892b121e106c3fd883b1206138c07d878115ee05940b4870f0ba617440bb403b8076014c067403b80ae24ac070890f019e07644728ae512320224469803b083608ba07dc0fb121d038648780e10916216c0b48921090e234c21f8a2908ee015c10880fb9206138c3c0830f03010386067808901c21c7c4f480fb092e033c073803b029503ee070871f1416234c4878483029e23d2070c8d3121e06c407d848311ea00d44818a6700ae03820d8c8d310b6015c10e41af8eb6286c5bd41a784d231646018b46834b0dbc5f74187829a0b8a0c2c41309a6144a0a5c44111c9040e08188bf02962cca0acc4d716c5052e0a581030ce219dc13c414b9b4624b2081c92d0296249c3388cef02be368c160826b05e60a1442d80c30205052e338892d0af6052c48c832902b1052e2bd8535056e2244179805b0c920fbc02f822b185d005600a8531029505ce294828b0b621dec2a682410b29046e22083490a26212c22c41178a520a2c2d889f50a9a08b41b0835b00f21e1c0a540ed89961c1c17a827103fa1fd4076872905c608cc298809908a9033e43b80cf05662242067c0cf04d23702067c0cf00d2008c0f588770c5a046c08b8292823701a408d8022819f033c184414f924200d40c340cf830a05cc469814f121e015c49580cf1241061602b8043029e01ec0b8890f11a605cc47a88771256027c20d8257124215dc2d88377096e14a448187810c161c3c2e38a1b0b220e443bd8349171105ce021814f0612120c0c288e5085637040b98b9d169a1f7c5ed4185861221dc0a7843f01f236fa0c0c90f140224aa0b7c21f0b25056e1b783c5068d055e5998022829f027c09982110391052e2c88595080e0f420a1c09f00622ccc0fa866d02bd03b616e83130622002a03dc48b01da01ea0a0c27101d22d1c3d2814b040a2d5c0c58cad080a165a099c66d00710346068826b0e0e12dc32081af02ae0a242a981a5039503f6268800701fa1452027c05d0b82013a095c1b5034d032e2e98810806319a4316812b004611ec0f386690062032c04f40318266)) (q (ReplayFast.packedGroup 6 0x2444f0857f0cc623fc386802f05fe0b1c1818299052e034c0dd855902f6018c00c402f8052240405f88f700fa033c47d80f311ae03e40f088f90c4a1d544f08d2d032209a414282f304f2024433188ff0e1a1d7c344875d0e461d6c2bf85f3069228944628351020e2f4c1738a9f035203ec3cd82c1109a00bc19785fb0a3500be0b0816502ce29ac0178c0d0032155c297825102b501f607c807d03a503e605580f8820f0bcc5e985b704f103e6014890101e6293446b40f38052240407980c705822132079c02912021c1c2648bd31982035a076c531189902e61348bd30172071a05ec26b062a02e44f580bd053102b62ee8663015a1962075ca9d0e0d039e3a989b50eb615fc2e7818d0eda0bfc06989e681bf086c102823281af0afc43440bf8052240406b86250eaa26dc05f8883057e21a436c844305f202ac66040d78982235a067c0cf1135035605f8882819f00a41568900815f09340ae840d0015011e10181fd008e002c1e180af022d031616e82e505ee02f202ec271048e092c0cc82dd00ba0a7a05fc029056e2402004c0090e260332059c1f30c7d019613b813c80a7014c05f869c80a7014c018889c80a702fc421806500a6226428780f302d2145438f8a0b01ae03141db4065912e01946ac80b280cb015c4528031113a02fc42185670ae222540758064818b198406740bf818a198405f80cf835612dc01440c5966e02fe44b803100ae227445280bf113e03143168493090622540798899128e228205fc0bf018b198405940bf92f60452059c03501bd02c61ff8712815b0c6418b800b0bc616ac38984050b260b3432440a783b606d410d4081810200ea044c16b01ca0432040c6350051019644a8997113d00c6018821100c901b60be81d080bb04dc05e404d800205e2022cb1d0226041c0a8810c8053027c0148869008a198402681230566220a026c057005221a40228661009a01b44418c510552226c24c825b087a0172036c029014d011602288f700cb00ec04f81331649011601d802910d2013447c86230a1e019446b809f164a0114034888311f60aa42e7889b09ce166403682bd109901b613887f500ae122c0b8857701da0eac0628c0d089608ea032c029054600ec11a8065110601b44628193007600a40c48633028223f2036c43f0a1e00a4434804d11f20e343c180f91099019628784e311ce00ec47d8623008a00a4434804d11f21e6c03685cf1832019403d406d819e220a014c02911ae020459b884d00da060a040c0570052235c47f866d00a6198447b88e7007602040f888fa8103188c462821513ad01b601488d700a6015c036866d11ce23fc47d802911ae327446288f700da07c4040406d8052235c091809e805301b447b8029109a076431180450b7e23140448661007623ec02681c311f10226014884d0b7e2314311804500da23dc02688f90d0223ec5e488e680db00a4186884c80530ad4441802911ee19b4044806d0c5900a615a888300d2008c05882b511060354473820b118a02b426780690c4601140ec866112ba171c20d804d11f20d3c47d879b02d22bd44f28dbd18721c7c05988fd0b4a1cac34280bf005215640e2889a81ab02b447d850f0c46011402688f908ae2f24271819d118902b647d82b5110601a40118623008a013447c80ad11ce2f24462841d0cc202c2056c8fb015a1c7c311804504162b2446240ad8c46011402688f9056a220c39589e9015a239c10588c512fa2a2c0c880ab1a5a0aac44d40ad8d0a282c4f4872b0f3611042218aa908b62cbc1fc834b015602b4059889b01aa34b403f81910e1902c631b803a809b013405880818cc200ea021cba709062b94021808101f1038e3bd84948163033c44180b101ce029a058c8fb1106064c31180450b9e239c325804d0cda138c47b8ba7118a106c058404d8c46013205fca0d02150136480809f02420244441804d02be0074053404d9202048405f889b008a23dc04f80911106015c592803b04b6239c47d804d11ae2cdc42681690216133c05383b7118a106c071410b92aa195c085865a81c70f9c529404d808a240404f8121009a23e405f889b164a00ec47d825b11ce255447b80911106015c15a884d132623144a380e3099e042c32b4121813e00c401c8156817f240404f8091017d01365a0804c821304240a6410b8216179c0664119818203bc3d2411182de0a02085ca75064903ee0cf8d2c81c309a45ea406b862a01ac4f540cd8636033206cc52913ea154a065cb390a4d02d648688f319c213440008900809b2c542b3804c810718d401d4029869e25f429c8217010500660148019019502560148019047d0216014801912c5020e00c86bc80ff00640b1407b805200641614065805200640de40638052006404a4061803219f2025c019009500be00c896c802b20a41f18014805b165c202822280531fac03d80610ab601943f387390de2018c01687630fba291c3ea87630fba018c0168029005e01fa03dc55b00ca1f9c39c86f10ec61f74031802d005200bc03d8a470faa01fe1fe8b730fb101ee03187c90ab601943f3873313c200b43b187dd0f8a01ec3e6862d00fe0ff423f81910fb225f43ea407b805a1d8c3ee80630d020abc3e0406580ca01ec3e4407f8d020ff4369407b805a1d8c3ee80630d021f044bd87c5055e) (ReplayFast.packedGroup 6 0xbcc1428283026a0052032c0ad003a019203ac0c100bd005611b82cb002901be179841f026a0a12005c0bd0112002a036c0f5005101963198028803b0074056402186f20d2c560400984d21d543a989b71412110c22d80ab01a634b414d810503ba01b2001c003000e00242cc801b004203b418d8ca30f71006e18d807500f209a400b85e91ace0284310852f01de0a7c121859307c603ea004c003000e075c2cc801700b201942f78009004201bc3b74009804203a462c8b4f031606ec004801b0c4a2dc43ad891512262d7c488406583ae166402c806480df011c160859b10ad01965f5827880b3075c134801704b6019421587f5171e01bc07780a9019611cc0aa80cd062a194420180f900b20792032c25b04d20194046865101e20a62032c1d503ae09a432f8beb019a019430d82330436163c3c381fb078635a402f40658cbe03345f58269171e188429780ef08e611b41c1840300fa04440f281a701763302010c0ad0116166c029400980422382003c10700ca00340ea80068007198c001800881bf086c06f820f0ef1041e00e888a820724d404f82a9019d03b662c8249032d01de26d8076806303b40184101893a1332008c49d0021004e24e801281ff127421e40fb893a0f4207cc49d02590066093801881ef12f400c40e7823e006206dc1250031035625b8018818312ec00c40bd89f20062057c4b30031022627a8018810b0f3c00c407380e6006203dc433003101de2e7807a80d709c40354001800202f200fc01f010900de294803680e3387c05640499b4600a2023cc97015900ee59480ce803b000400e402d856e001e594800d0582210401d88810092001c038887d007a011c6d18de5005a22343128a4f01ce18dc06980d510f60bc414e4047807600344408007009218943a98a0908b6034c023829a80e300ec03b888080770b044208b29001a029c03881bb058221046f2803b06de269a01dcb29001a073407481b5043611cc65d80db0076368a038c00d16520b0442080e9036a086c62b829d04e2030404480af00e22c1c18d8b1e815f003406082710c3a2ca41608841036a0e145c580cd1b4618cc4458aa1161902260068b290582210407481b5043637942e380af15da11ca03bc45700921bf444440078376379400389bb10f9001e6f281bb058221040168625000e1d6c6d1857f16ea1562003c0010032003459482c1108200f444286250eaa1d4c3ae89b714121c8c00380d3008e0a6418e8b9f091221fc221813b1431011e000801904e231aa022c4af003100b60068b290ade097401e802d008a02242118ab10cde2024205860f03de28e2022c00d165200b40228da3007a15bc44280a704a6220458386250eaa1d4c3ae89b714121c8c319888b0b56046c43f80f7008e0ee403b85df06b22e7c0768c0c81ef10443da40458ade097401e81a1014e0114004402d965200f42b7848f09021224442888110fe00b4448800101fe0062016cc6d09022204244887f091e01240068b290ade097461886250c6a1d543a98019136e282422d80d301ee14c42978127005903de13885ab0f42002c189829881eb18cc05640f38c6e00ba006c00d0a4102d600680b481af003408140d5801a0402068c00d1a79033e0068874818b003448640bf801a1eca058c00d0ce102b60068924813f0034453408b801a24a2041c00d11a1020600688f280fb003424d4069801a238a032c00d111d018e006885880bb00342bc4057801a247a029c00d122d01462d58a970cc601442d580ad0bba00040a282fd044a087c0588a810a5e28ec25c40518b56198c05685dd199219245e9865907c60a02023c56f0a75010e0068c9903da229a01fc52b0676154a01ac1df18b900c62c880470b1d00b60398a1708860d24055802d03f20534054402d80e6133c251845906de0c1c08480a880470bcc068401d8c72006200dc051119d005e0008018801b003401186230c6e00a40008019001a18f4011401582fe063a006c09f02660034029801500d2007412c4015802a19840af4015896e0202006c00d096e0204006866102be006a006c09f006a006400b800d006a010c00c400d806200d403180150c3614c42978069001a015c6288129005a006413880c50b121964041402d84e202a409c894d1546133416782d307c60a7c2c9805d03a100560318035002a00641388621087a00b401f8043862a020a01fc271053e009c0e8894d04062fe2016c035002a10f401f8035002a10f4051800d00ae018c189802d18a203d201fc063006a09c406285d704060742016c0350032005e3308082801b00540348063006a09c407b8a030a5216c4013829b01460d0c19d800c802b00c40348063006a0054021809f02e6159401f4015813e01f423f803100d2015c0318035005a0054182823b0a5e068c07781b70706005c1898ae0802f00c400b85090cc2255200ac21b040a0052016c5b9131a06e4045861b043610d410280650ef22d5c4128295070611c4575802c811726344a68271060a08ec2978583023a0b8a03ec09f00d2022c1828063047614bc08c40638062007201dc6350031006e02b8661003500be01188bc805300ec496401981aa00a448080d700fa03e4014890101e6235c3cd80cf04d234b40f088fb03220a1447c82f30c4a17cc1a888b104f21d543ad875f0696))) (q (q (ReplayFast.packedGroup 5 0x6600c800b002e0ab404b4019803209ac17986250eaa26dc1b184428047003c026800a8033026406e4011802209e4009c269001602641798315000201ba008c00b002e18e4038400f8016199404d800b191e199402d8279001e005c179826b0db208842968a37046e0c6400880128017006405e800b0045009613880310111002e00c80bd005a006400580750092026401488e5121e2bc416086a710b624645b8862511a600f42b780a7004a23d2016c019017a011c014c6350031008e024802c8033002c03a806d0052006403b80f2803301b401480f30182002c03a85ab0032320c0fb8073004601144ea82030152343a022cc8300be0b82011c5ab0032320c011804503fa02140c3406d809200b403d806d15e20b04057885a80f701240168075001601b415f82c10c6e01dc43080af108901de2d58019018209c464182e300bf07f407b805e80db011c024802d00ea002c03686371c2901b62d5801905e608dc07b80c11aa9011e15688a8801701b400589270c72002c0248279005a2bc4160885b04d60bcc14282830186030451f400b8c6a18943198d71013202c413c86331236011c03d875b0afe02b4188800b0121011e3198d71009201dc0588753136a18cc48d8a091782034c3ad857f008e19342ac82ff03760a72023c2bf008e374c057c0c1017101de31a8049005a133c03b807b016218cc05740b18c6601c2057c91b0c4a1d6c2bf8091808e316407481bb127d01de19e8049178901d602480d70c6a01dc0688075009202c40484077809201dc016409181ee03046418aa280ef01d402480b1012101d602480d701ea01dc02480d7016218d403a827880ef189402480d700ee172c3ad857f0c66246c2ac81bb005a01c462c804680ef012406b8d130eaa27844fe875d0e4627644a4863311de244c48d84db175601da03ac07501ee2722027c52919060bdc1b0804f002220f2024c0af0052012457882c1055a216c06488a8815b09ac05640c9898a02e2057c635015d02b60cb806e8133026400b80ad01920282056c099015a03240068271062a03ac00e40c9815a13040164099815a026402440c78a5e0f142c740198032036c11c40598c7a07d200dc01b00b102f631a8028815b132405e80ad04d22f4c07082850506032402f81a90f7102f605680bd018e018c15e80cf0ac61c1a05ec2691a5a0a141148706815b010c08180c70e0e0be4660401981ce02b41fb8018815b0214297858e81531874297801905c5021e22d844301a6021a050c63d005d026631a80d48113320c16f407d84360202009c013013101e631c80ac80eb19240608c82804703dc03a40158046) (ReplayFast.packedGroup 4 0x7c2cc806502ea18f40178271062a0a640728c0d011a14bc0638024802316941a88975165d003e1a789590836078c03340058016005c00280098016000c00e400580b2199401c40038002002c15b80068003000400580170142000c005800505e609ac00885b101be280a001c00500160264000806904fa014c0078003003a096c00d864304d20a140048da0801f002c00b80010142040c008800f002a010a002c00b002e00040028013014100664f48a0b010d0016000800b002e001405082f304d606cc0814005820600040408005018a002c00b809f016a2aec031801101420056005801701320bcc135801500560a141418599011a2584080819f018e02ea00ac00100a6026403482f304d60a1414180098156064454a40058002002c00b80790cca026a000c00b002e026400480b7003209a400a80510b6214a40028a03003603fc0198023004e000401b805d0052152c1b08bd3011d00a61348a030a5203642768343040e028c2c88651053d0006179800100d5008e0f081ad007e027200ac009003209e4134800b016e0bcc00080148013006400580110012096c320801a8013008c014800b002e004400c800f0c4a004c019863d0eaa26dc221875d0e461d4c50488af09a2286407e816100122112014c0990016005c00c80130149)) (q (ReplayFast.packedGroup 3 0x2a7450180110002005c04c803500ba038c027804100aa03fa009c27113d600ac0468030801b00040064011800e2e2429485b1001609c418a8621007e00443bc83e1105100460518298801f014403c40078006002c00380510039001e00180530016005c00280c5013201a400080070c96022c006801105660ad401d806300261bac385871d0e66005405380830836003c28d4015818a06140ac8057002202fc04080b514a6008460c8515010605840328087003215ec3828717135216d4025806100fe1bdc049863d0165004e001800b0002001c15a80630132005c029808b001a01a44f089b70b6a2e4c4cd8441012a) (q (ReplayFast.packedGroup 1 0x240508057000e14a42d8800b0116026400b8271062a280c54e801305ee00042a6810f1a72020c4148ac500f9000600580070b6214a4009831504e2) (ReplayFast.packedGroup 0 0xb002e000c00780030016005c0068005018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115161 : (runProg 6 (evenMask 217) (s2115161,get4 s2115161 0) p2115161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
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
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h61 h64 h110 h115 h122 h123 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115161 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3980,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1043,(R u71 Z1994 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4053,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1312,Z2258,Z3331⟩,⟨⟨Z562,Z4137,Z562,Z562⟩,(R u32 Z1535 32),Z2427,Z3708⟩,⟨(R u65 Z826 65),Z1774,Z2732,Z3904⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3998,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1093 70),Z2048,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z408 65),(R Z4071 u115 115),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 (R u28 Z1376 28) 32),(R u110 Z2303 110),Z3385⟩,⟨⟨Z618,(R Z4157 u115 115),Z618,Z618⟩,(R Z1582 u96 96),(R u110 Z2473 110),Z3761⟩,⟨Z875,Z1834,Z2759,Z3924⟩⟩,⟨⟨⟨Z189,Z4016,Z189,Z189⟩,(R u71 Z1144 71),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨Z457,Z4102,Z457,Z457⟩,(R u32 (R u28 Z1394 28) 32),(R u126 (R u110 Z2367 110) 126),Z3496⟩,⟨(R u70 Z676 70),(R u65 Z1682 65),Z2568,Z3808⟩,⟨Z907,Z1880,(R u126 Z2796 126),Z3943⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4034,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1210 u96 96),Z2197,(R u126 Z3291 126)⟩,⟨⟨Z503,Z4119,Z503,Z503⟩,(R Z1478 u125 125),Z2392,Z3641⟩,⟨Z739,Z1731,Z2685,Z3866⟩,⟨Z984,(R u70 Z1938 70),Z2836,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3984,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1053 u69 69),(R u71 Z2002 71),Z2896⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4057 u115 115),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1320 u122 122),Z2264,Z3339⟩,⟨⟨(R Z576 u92 92),Z4142,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u32 Z1541 32),Z2432,Z3716⟩,⟨(R u65 Z834 65),(R Z1797 u115 115),Z2739,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),Z2063,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z417,Z4076,Z417,Z417⟩,(R u32 (R u28 Z1380 28) 32),(R u110 Z2309 110),Z3410⟩,⟨⟨(R Z627 u69 69),Z4162,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1586,(R u121 Z2519 121),Z3776⟩,⟨Z882,Z1839,Z2780,(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4021,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1153 71),Z2145,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z466,Z4106,Z466,Z466⟩,(R Z1449 u25 25),(R u126 (R u110 Z2372 110) 126),Z3519⟩,⟨Z709,Z1693,Z2580,Z3828⟩,⟨Z919,Z1889,Z2807,Z3947⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4039,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1246 121),Z2214,Z3296⟩,⟨⟨Z510,Z4124,Z510,Z510⟩,(R u32 Z1482 32),Z2411,Z3652⟩,⟨(R u32 Z758 32),Z1742,Z2689,Z3871⟩,⟨(R Z999 u92 92),(R u110 (R u70 Z1946 70) 110),Z2847,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1069 6),Z2011,Z2907⟩,⟨⟨(R u1 Z370 1),Z4062,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1360,Z2268,Z3372⟩,⟨⟨Z580,(R Z4147 u115 115),Z580,Z580⟩,Z1571,Z2444,Z3722⟩,⟨Z845,(R (R Z1820 u44 44) u52 52),(R Z2748 u125 125),Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4006,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1110,(R u121 Z2100 121),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z431,Z4081,Z431,Z431⟩,(R u28 Z1384 28),(R u110 Z2356 110),Z3427⟩,⟨(R u6 Z644 6),Z1640,(R u121 Z2532 121),Z3784⟩,⟨Z892,Z1847,(R u126 Z2784 126),Z3932⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4025,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1163,(R u110 Z2156 110),Z3246⟩,⟨⟨Z473,Z4110,Z473,Z473⟩,Z1459,Z2383,Z3589⟩,⟨(R u71 Z721 71),Z1710,(R Z2591 u122 122),Z3854⟩,⟨(R Z947 u115 115),(R Z1900 u69 69),Z2812,Z3951⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4043,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1255 121),(R Z2221 u123 123),(R Z3315 u96 96)⟩,⟨⟨Z519,Z4128,Z519,Z519⟩,Z1513,Z2416,Z3658⟩,⟨(R Z790 u96 96),Z1748,Z2693,Z3883⟩,⟨Z1004,Z1958,(R Z2857 u115 115),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3994,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1079,Z2025,Z2911⟩,⟨⟨(R u65 Z399 65),Z4067,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1371 u92 92) u123 123),Z2272,Z3378⟩,⟨⟨Z609,Z4152,Z609,Z609⟩,Z1576,(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z863,Z1827,Z2753,Z3920⟩⟩,⟨⟨⟨Z161,Z4010,Z161,Z161⟩,(R u7 Z1127 7),(R u121 Z2107 121),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z442,Z4085,Z442,Z442⟩,(R u28 Z1390 28),(R u110 Z2362 110),Z3488⟩,⟨(R u110 (R u70 Z668 70) 110),(R u65 Z1673 65),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3791⟩,⟨Z897,Z1851,(R u126 Z2788 126),Z3938⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4029,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1190,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z487,Z4115,Z487,Z487⟩,Z1468,Z2387,Z3619⟩,⟨(R u71 Z729 71),Z1721,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3861⟩,⟨Z951,(R u6 Z1912 6),Z2817,Z3957⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4048,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1261 121),Z2253,Z3320⟩,⟨⟨Z526,Z4133,Z526,Z526⟩,(R u126 Z1525 126),Z2421,Z3689⟩,⟨(R u1 Z804 1),Z1760,(R Z2698 u115 115),Z3900⟩,⟨Z1035,(R u7 Z1978 7),Z2869,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3981,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1045,(R u71 Z1997 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4054,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1317 u92 92) u122 122),Z2259,Z3333⟩,⟨⟨Z568,Z4139,Z568,Z568⟩,(R u32 Z1537 32),Z2429,Z3710⟩,⟨(R u65 Z828 65),Z1777,Z2733,Z3906⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3999,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1095 70),Z2054,Z3052⟩,⟨⟨(R u65 Z409 65),Z4072,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u28 Z1377 28),(R u110 Z2304 110),Z3386⟩,⟨⟨Z619,Z4158,Z619,Z619⟩,(R Z1583 u96 96),(R u110 Z2477 110),Z3762⟩,⟨Z876,Z1835,Z2760,Z3925⟩⟩,⟨⟨⟨Z190,Z4017,Z190,Z190⟩,(R u71 Z1148 71),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R u126 Z3199 126)⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,(R u28 Z1395 28),(R u110 Z2368 110),Z3498⟩,⟨(R u110 (R u70 Z677 70) 110),(R u65 Z1684 65),Z2570,Z3823⟩,⟨Z911,Z1881,(R u126 Z2797 126),Z3944⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4036,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1213 u96 96),Z2200,(R u126 Z3292 126)⟩,⟨⟨Z504,Z4120,Z504,Z504⟩,(R Z1479 u125 125),Z2394,Z3642⟩,⟨Z743,Z1733,Z2686,Z3867⟩,⟨Z987,(R u110 (R u70 Z1940 70) 110),Z2840,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1054 u69 69),(R u71 Z2003 71),Z2902⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4058,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1321 u92 92) u122 122),Z2265,Z3341⟩,⟨⟨(R Z577 u92 92),Z4143,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u32 Z1543 32),Z2433,Z3718⟩,⟨(R u65 Z835 65),(R Z1798 u115 115),Z2742,Z3911⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4003 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1102 70),(R u121 Z2093 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z421,Z4078,Z421,Z421⟩,(R u32 (R u28 Z1381 28) 32),(R u110 Z2311 110),Z3413⟩,⟨⟨(R Z628 u69 69),Z4164,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1595 32),(R u121 Z2522 121),Z3778⟩,⟨Z884,Z1841,(R u126 Z2781 126),Z3929⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4022,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),(R u110 Z2148 110),Z3211⟩,⟨⟨Z468,(R Z4107 u115 115),Z468,Z468⟩,Z1455,(R u126 (R u110 Z2374 110) 126),Z3524⟩,⟨(R u71 Z714 71),Z1701,Z2583,Z3829⟩,⟨Z926,Z1890,Z2808,Z3948⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4040,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1249 121),(R Z2217 u123 123),(R u126 Z3301 126)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,(R u32 Z1484 32),Z2413,Z3653⟩,⟨Z772,Z1744,Z2690,Z3875⟩,⟨(R Z1001 u92 92),(R u110 (R u70 Z1949 70) 110),(R Z2853 u115 115),(R Z3967 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),Z2019,Z2908⟩,⟨⟨(R u1 Z379 1),Z4063,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1362,Z2269,Z3373⟩,⟨⟨Z581,Z4148,Z581,Z581⟩,Z1572,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3733⟩,⟨Z852,(R (R Z1823 u44 44) u52 52),(R Z2750 u125 125),Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4007,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),(R u121 Z2102 121),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z434,Z4082,Z434,Z434⟩,(R u32 (R u28 Z1386 28) 32),(R u126 (R u110 Z2358 110) 126),Z3441⟩,⟨(R u70 Z661 70),(R u1 Z1644 1),(R Z2537 u115 115),Z3786⟩,⟨Z894,Z1848,Z2785,Z3933⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4026 u115 115),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1172 32),(R u110 Z2161 110),Z3247⟩,⟨⟨Z474,Z4112,Z474,Z474⟩,Z1462,Z2384,Z3591⟩,⟨(R u71 Z723 71),Z1715,(R Z2592 u122 122),Z3858⟩,⟨(R Z948 u115 115),(R Z1901 u69 69),Z2813,Z3952⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4044,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1257 121),(R Z2222 u123 123),Z3317⟩,⟨⟨Z521,Z4129,Z521,Z521⟩,(R u126 Z1514 126),Z2418,Z3661⟩,⟨(R Z791 u96 96),Z1751,(R Z2694 u115 115),Z3884⟩,⟨(R Z1025 u5 5),(R u7 Z1965 7),(R Z2858 u115 115),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3995,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1086 70),Z2028,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z402 65),Z4068,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1372 u92 92) u123 123),Z2275,Z3380⟩,⟨⟨Z610,(R Z4153 u115 115),Z610,Z610⟩,Z1578,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3758⟩,⟨Z866,Z1828,Z2754,Z3921⟩⟩,⟨⟨⟨Z162,Z4013,Z162,Z162⟩,(R u7 Z1129 7),(R u121 Z2109 121),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z450,Z4086,Z450,Z450⟩,(R u28 Z1391 28),(R u126 (R u110 Z2363 110) 126),Z3489⟩,⟨(R u70 Z670 70),(R u65 Z1675 65),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3801⟩,⟨Z898,Z1852,(R u126 Z2790 126),Z3940⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4031,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1193,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z490,Z4116,Z490,Z490⟩,Z1471,Z2388,Z3620⟩,⟨(R u71 Z730 71),Z1722,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3862⟩,⟨(R u28 Z953 28),(R u6 Z1918 6),Z2824,Z3958⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4049,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1263,Z2255,Z3321⟩,⟨⟨Z527,(R Z4134 u115 115),Z527,Z527⟩,(R u126 Z1526 126),Z2422,Z3690⟩,⟨(R (R Z814 u25 25) u49 49),Z1763,Z2700,Z3901⟩,⟨Z1037,(R u71 Z1988 71),Z2875,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1048,(R u71 Z1999 71),Z2886⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4055,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1318 u92 92) u122 122),Z2261,Z3335⟩,⟨⟨(R Z574 u92 92),Z4140,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 Z1538 32),Z2430,Z3712⟩,⟨(R u65 Z830 65),Z1783,Z2736,Z3907⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4000,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1097 70),Z2059,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z411 65),Z4073,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u28 Z1378 28),(R u110 Z2306 110),Z3388⟩,⟨⟨Z622,Z4159,Z622,Z622⟩,(R Z1584 u96 96),Z2480,Z3763⟩,⟨Z878,Z1836,Z2765,Z3926⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4018,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1150 71),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,Z1428,(R u126 (R u110 Z2369 110) 126),Z3501⟩,⟨(R u110 (R u70 Z679 70) 110),(R u65 Z1685 65),Z2571,Z3826⟩,⟨Z913,Z1884,Z2802,Z3945⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4037,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1214 u96 96),Z2203,(R u126 Z3293 126)⟩,⟨⟨Z506,Z4122,Z506,Z506⟩,(R Z1480 u125 125),Z2401,Z3644⟩,⟨(R u32 Z749 32),Z1736,Z2687,Z3868⟩,⟨Z993,(R u70 Z1941 70),Z2841,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1056 u69 69),(R u71 Z2004 71),Z2903⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4059,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1322,Z2266,Z3351⟩,⟨⟨(R Z578 u92 92),Z4144,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u32 Z1544 32),Z2434,Z3719⟩,⟨(R u65 Z837 65),Z1799,Z2745,Z3912⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4004 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1103 70),(R u121 Z2096 121),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z425,Z4079,Z425,Z425⟩,(R u32 (R u28 Z1382 28) 32),Z2315,Z3415⟩,⟨⟨(R Z630 u69 69),Z4166,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1601 32),(R u121 Z2523 121),Z3780⟩,⟨Z886,Z1845,Z2782,Z3930⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4023,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1156 71),(R u110 Z2150 110),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z469,Z4108,Z469,Z469⟩,Z1456,(R u110 Z2377 110),Z3528⟩,⟨(R u71 Z717 71),Z1705,(R Z2588 u122 122),Z3830⟩,⟨Z929,Z1892,Z2809,Z3949⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4041,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1251 121),(R Z2219 u123 123),(R u126 Z3302 126)⟩,⟨⟨Z513,(R Z4126 u115 115),Z513,Z513⟩,(R u32 Z1492 32),Z2414,Z3654⟩,⟨Z778,Z1745,Z2691,Z3880⟩,⟨(R Z1002 u92 92),(R u70 Z1950 70),(R Z2854 u115 115),(R Z3968 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3992,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),Z2022,Z2909⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4065,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1365,Z2270,Z3375⟩,⟨⟨Z586,Z4149,Z586,Z586⟩,Z1573,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3735⟩,⟨Z854,(R (R Z1824 u44 44) u52 52),(R Z2751 u125 125),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4008,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1122 7),(R u121 Z2104 121),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z437,Z4083,Z437,Z437⟩,(R u32 (R u28 Z1387 28) 32),(R u110 Z2360 110),Z3465⟩,⟨(R u70 Z664 70),(R u1 Z1647 1),Z2541,Z3787⟩,⟨Z895,Z1849,Z2786,Z3934⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4027,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u32 Z1178 32),(R Z2167 u122 122),Z3257⟩,⟨⟨Z481,Z4113,Z481,Z481⟩,Z1465,Z2385,Z3613⟩,⟨(R u71 Z726 71),Z1716,(R Z2593 u122 122),Z3859⟩,⟨(R Z949 u115 115),Z1905,Z2814,Z3955⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4045,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1258 121),Z2251,Z3318⟩,⟨⟨Z522,Z4131,Z522,Z522⟩,(R u126 Z1516 126),Z2419,Z3663⟩,⟨Z792,Z1752,(R Z2695 u115 115),Z3885⟩,⟨Z1032,(R u7 Z1971 7),Z2859,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3996,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1089 70),Z2033,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z403 65),Z4069,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1373 u92 92) u123 123),Z2276,Z3382⟩,⟨⟨Z612,(R Z4154 u115 115),Z612,Z612⟩,Z1579,(R u110 Z2462 110),Z3759⟩,⟨Z872,Z1831,Z2756,Z3922⟩⟩,⟨⟨⟨Z187,Z4014,Z187,Z187⟩,(R u71 Z1139 71),Z2112,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z451,Z4087,Z451,Z451⟩,(R u32 (R u28 Z1392 28) 32),(R u126 (R u110 Z2365 110) 126),Z3491⟩,⟨(R u70 Z673 70),(R u65 Z1676 65),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3803⟩,⟨Z902,(R Z1874 u5 5),(R u126 Z2793 126),Z3941⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4032,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1196,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3261 u125 125)⟩,⟨⟨Z493,(R Z4117 u115 115),Z493,Z493⟩,(R Z1476 u125 125),Z2389,Z3632⟩,⟨(R u71 Z732 71),Z1725,(R (R Z2619 u52 52) u59 59),Z3863⟩,⟨Z980,(R u6 Z1924 6),Z2834,Z3959⟩⟩,⟨⟨⟨Z315,Z4051,Z315,Z315⟩,Z1269,Z2256,Z3327⟩,⟨⟨Z528,Z4135,Z528,Z528⟩,(R Z1528 u96 96),Z2424,Z3696⟩,⟨(R u65 Z821 65),Z1768,(R Z2723 u49 49),Z3902⟩,⟨Z1039,(R u71 Z1991 71),(R (R Z2880 u52 52) u64 64),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3983,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1051 u69 69),(R u71 Z2000 71),Z2890⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4056,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1319 u92 92) u122 122),Z2263,Z3337⟩,⟨⟨Z575,(R Z4141 u115 115),Z575,Z575⟩,(R u32 Z1540 32),Z2431,Z3713⟩,⟨(R u65 Z832 65),(R Z1795 u115 115),Z2738,Z3908⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4001,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1099 70),Z2061,Z3095⟩,⟨⟨(R u65 Z412 65),Z4074,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u28 Z1379 28),(R u110 Z2307 110),Z3390⟩,⟨⟨Z625,Z4161,Z625,Z625⟩,(R Z1585 u96 96),Z2486,Z3775⟩,⟨Z880,Z1837,Z2766,(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4020,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1152 71),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨Z463,Z4105,Z463,Z463⟩,(R u61 Z1443 61),(R u126 (R u110 Z2371 110) 126),Z3505⟩,⟨Z686,Z1687,Z2579,Z3827⟩,⟨Z916,Z1886,Z2806,Z3946⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4038,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1215 u96 96),Z2205,Z3295⟩,⟨⟨Z507,Z4123,Z507,Z507⟩,Z1481,Z2409,Z3645⟩,⟨(R u32 Z755 32),Z1741,Z2688,Z3870⟩,⟨(R Z998 u92 92),(R u70 Z1944 70),Z2846,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,Z2005,Z2906⟩,⟨⟨Z368,Z4060,Z368,Z368⟩,Z1359,Z2267,Z3353⟩,⟨⟨(R Z579 u92 92),Z4146,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1553,Z2435,Z3721⟩,⟨Z840,Z1800,(R Z2747 u125 125),Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4005,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1105,(R u121 Z2098 121),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z428,Z4080,Z428,Z428⟩,(R u28 Z1383 28),(R Z2328 u125 125),Z3424⟩,⟨Z633,(R (R u32 Z1611 32) u64 64),(R u121 Z2531 121),Z3782⟩,⟨Z889,Z1846,Z2783,Z3931⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4024,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1158,(R u110 Z2154 110),Z3245⟩,⟨⟨Z472,Z4109,Z472,Z472⟩,Z1457,Z2382,Z3530⟩,⟨(R u71 Z720 71),Z1707,(R Z2589 u122 122),Z3831⟩,⟨Z935,Z1895,Z2811,Z3950⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4042 u115 115),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1252 121),(R Z2220 u123 123),(R u126 Z3304 126)⟩,⟨⟨Z516,Z4127,Z516,Z516⟩,Z1512,Z2415,Z3656⟩,⟨(R Z789 u96 96),Z1746,Z2692,Z3881⟩,⟨(R Z1003 u92 92),(R u110 (R u70 Z1951 70) 110),(R Z2855 u115 115),Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3993,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1076 6),Z2023,Z2910⟩,⟨⟨(R u65 Z396 65),Z4066,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1370 u92 92) u123 123),Z2271,Z3376⟩,⟨⟨(R Z601 u5 5),Z4150,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1575,(R (R Z2459 u46 46) u64 64),Z3737⟩,⟨Z860,(R (R Z1825 u44 44) u52 52),(R Z2752 u125 125),Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4009,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1126 7),(R u121 Z2106 121),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z440,(R Z4084 u115 115),Z440,Z440⟩,(R u32 (R u28 Z1388 28) 32),(R u126 (R u110 Z2361 110) 126),Z3479⟩,⟨(R u70 Z667 70),(R u65 Z1670 65),Z2560,Z3789⟩,⟨Z896,Z1850,(R u126 Z2787 126),Z3937⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4028,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u32 Z1181 32),Z2170,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z484,Z4114,Z484,Z484⟩,Z1466,Z2386,Z3616⟩,⟨(R u71 Z727 71),Z1720,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3860⟩,⟨(R Z950 u115 115),(R u6 Z1909 6),Z2815,Z3956⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4047,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1260 121),Z2252,Z3319⟩,⟨⟨Z525,Z4132,Z525,Z525⟩,(R u126 Z1517 126),Z2420,Z3670⟩,⟨(R u1 Z795 1),Z1754,(R Z2696 u115 115),Z3898⟩,⟨Z1034,(R u7 Z1973 7),Z2862,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3997,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1091 70),Z2034,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z405 65),Z4070,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1374 u123 123),(R (R Z2298 u41 41) u46 46),Z3384⟩,⟨⟨Z616,(R Z4155 u115 115),Z616,Z616⟩,(R Z1581 u96 96),(R u110 Z2464 110),Z3760⟩,⟨Z873,Z1833,Z2757,Z3923⟩⟩,⟨⟨⟨Z188,Z4015,Z188,Z188⟩,(R u71 Z1142 71),Z2117,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨Z453,Z4089,Z453,Z453⟩,(R u32 (R u28 Z1393 28) 32),(R u110 Z2366 110),Z3495⟩,⟨(R u110 (R u70 Z674 70) 110),(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58),Z3805⟩,⟨Z905,(R Z1875 u5 5),(R u126 Z2794 126),Z3942⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4033,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1202,(R (R Z2195 u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z495,Z4118,Z495,Z495⟩,(R Z1477 u125 125),Z2390,Z3633⟩,⟨Z735,Z1727,Z2684,Z3864⟩,⟨Z981,(R u70 Z1935 70),Z2835,Z3960⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4052,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u28 Z1283 28),Z2257,Z3328⟩,⟨⟨Z557,Z4136,Z557,Z557⟩,Z1534,Z2425,Z3707⟩,⟨(R u65 Z824 65),Z1769,Z2730,Z3903⟩,⟨Z1041,(R u71 Z1993 71),(R (R Z2881 u52 52) u64 64),Z3979⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115161 ok2115161)
