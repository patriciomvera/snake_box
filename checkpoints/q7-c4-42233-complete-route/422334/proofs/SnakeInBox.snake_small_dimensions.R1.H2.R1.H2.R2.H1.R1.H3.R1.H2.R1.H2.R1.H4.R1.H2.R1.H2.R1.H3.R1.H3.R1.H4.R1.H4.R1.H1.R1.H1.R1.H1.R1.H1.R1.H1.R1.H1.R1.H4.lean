import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1825355 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 119856968712216) (lf 286739) (lf 286739)) (lf 3154468903) (lf 62128917192783) (lf 62129856897071)) (node (node (lf 117657945956498) (lf 1917034) (lf 117657945956498) (lf 117657945956498)) (lf 35737953443865) (lf 14698504347) (lf 1720444884026638398)) (node (lf 10805829783) (lf 4362592287) (lf 9371950412022486253726) (lf 3211559)) (node (lf 56627600613411) (lf 127008023044291) (lf 132506789404901) (lf 3391835))) (node (node (node (lf 385055) (lf 125355600674856) (lf 385055) (lf 385055)) (lf 62125695688745) (lf 1794195) (lf 140203773485287)) (node (node (lf 50031738740763) (lf 126458199326806) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559963) (lf 68725718556701) (lf 3162371)) (node (lf 10625756950164884652056) (lf 864796144299262110) (lf 6913040483) (lf 3522869)) (node (lf 128104447385737) (lf 129207314784459) (lf 131407546245323) (lf 3359079))) (node (node (node (lf 1220755) (lf 131953475846196) (lf 1220755) (lf 1220755)) (lf 3959840787) (lf 1540282755513507910) (lf 13577312605488510992432)) (node (node (lf 1946378261) (lf 138553498501216) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 1826911) (lf 3195149)) (node (lf 6644097059) (lf 5033730115) (lf 13134568226422339960868) (lf 3408193)) (node (lf 129205167038635) (lf 14027432139) (lf 62129722662989) (lf 3482023))) (node (node (node (lf 99516339626131) (lf 116561118134336) (lf 99516339626131) (lf 99516339626131)) (lf 3422871575) (lf 15101272277) (lf 208915598770268)) (node (node (lf 14832378013) (lf 139654889193596) (lf 14832378013) (lf 14832378013)) (lf 139100906021045) (lf 140202833862875) (lf 3227927)) (node (lf 95119098552483) (lf 1459221259950268482) (lf 13208364209916567371814) (lf 3178833)) (node (lf 90673421238059478307651620) (lf 6375989323) (lf 132507057823949) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 128653061865496) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 123709085573325) (lf 61030076833871)) (node (node (lf 48930482233365) (lf 117661971955796) (lf 48930482233365) (lf 48930482233365)) (lf 12416622761) (lf 53332555817037) (lf 140203706269886)) (node (lf 12819095707) (lf 4228341807) (lf 53332690018385) (lf 3162411)) (node (lf 6912598055) (lf 126458200121538) (lf 15638257833) (lf 3318163))) (node (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 1531274456747122756) (lf 140203773485231)) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (lf 104466222637210) (lf 123709890977949) (lf 3227907)) (node (lf 123708011454621) (lf 1144019321196232862) (lf 7181492323) (lf 3473719)) (node (lf 8560118009301034123400) (lf 981897982156300482) (lf 130857723322538) (lf 3359083))) (node (node (node (lf 1220629) (lf 1523770) (lf 1220629) (lf 1220629)) (lf 11363464596172608782356) (lf 14564384967) (lf 16175194349)) (node (node (lf 4093911069) (lf 131956697071716) (lf 4093911069) (lf 4093911069)) (lf 68723839311925) (lf 53332690034719) (lf 3326221)) (node (lf 11476983971) (lf 6644392003) (lf 130307497435301) (lf 3547567)) (node (lf 129205167022243) (lf 14027432133) (lf 68726792429645) (lf 3473779))) (node (node (node (lf 117110136316053) (lf 125357211287616) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973103722518) (lf 1794139) (lf 1711436585126035516)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 123710025162911) (lf 3195163)) (node (lf 125905692565667) (lf 116561924366530) (lf 131407277777063) (lf 3391829)) (node (lf 15906218155) (lf 7449862223) (lf 9298240007368016167116) (lf 3408255)))) (node (node (node (node (lf 1245321) (lf 98967321215016) (lf 1245321) (lf 1245321)) (lf 11745452199) (lf 1761493) (lf 69826438291503)) (node (node (lf 6789122479188201341064) (lf 126458065109076) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416524441) (lf 68725718605901) (lf 2089153)) (node (lf 14966841503) (lf 69823216705567) (lf 12986944728738600517664) (lf 3309867)) (node (lf 127005338427555) (lf 58829979623499) (lf 1080992019110461608) (lf 3490145))) (node (node (node (lf 1204243) (lf 1474612) (lf 1204243) (lf 1204243)) (lf 1080969475564880044) (lf 14564368581) (lf 9372026984762366017710)) (node (node (lf 120407194820755) (lf 128657491050586) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 123709890928845) (lf 3449251)) (node (lf 1008911880453062808) (lf 11806208975238779568160) (lf 7181459491) (lf 3391803)) (node (lf 58827831877675) (lf 5167996997) (lf 62129722712165) (lf 3309933))) (node (node (node (lf 46732801122323) (lf 123157785346106) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447573) (lf 1777753) (lf 24831082546)) (node (node (lf 6241624093) (lf 131956831289446) (lf 6241624093) (lf 6241624093)) (lf 68723570810909) (lf 69825498701903) (lf 3260687)) (node (lf 55528088969251) (lf 13624729795) (lf 129757741613220) (lf 3162439)) (node (lf 1417261) (lf 15906611405) (lf 132507057873101) (lf 3449251))) (node (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 3825639465) (lf 1558297154291458074) (lf 139104060407996)) (node (lf 4228128799) (lf 9298023808194401697948) (lf 140202699612367) (lf 3178785)) (node (lf 125906229469349) (lf 125358554316997) (lf 127558852591782) (lf 3539285)) (node (lf 12684992677) (lf 13893198023) (lf 9298240007367613317292) (lf 3539327)))) (node (node (node (node (lf 1417373) (lf 116559507521576) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 1794263) (lf 132507192090831)) (node (node (lf 7969822190145161576584) (lf 139652204838996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834534455804051498) (lf 53332555767837) (lf 1974497)) (node (lf 35736342732825) (lf 106115691405471) (lf 15101321425) (lf 3391797)) (node (lf 1384489) (lf 12175328513094859710530) (lf 61030076801099) (lf 3375461))) (node (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (lf 483379) (lf 119311307415701) (lf 1974385)) (node (node (lf 981871590655615122) (lf 125359358771296) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311931) (lf 9298167940976811344076) (lf 3383707)) (node (lf 3422855203) (lf 12953575609) (lf 59930162520101) (lf 3277117)) (node (lf 10994520702001000833058) (lf 7315529805) (lf 59930565189709) (lf 3375473))) (node (node (node (lf 46732801187861) (lf 131953878499386) (lf 46732801187861) (lf 46732801187861)) (lf 101167217803412) (lf 53332287332377) (lf 15638143161)) (node (node (lf 12684861595) (lf 138554169589866) (lf 12684861595) (lf 12684861595)) (lf 106115557187757) (lf 69825364451359) (lf 3195157)) (node (lf 55528894308389) (lf 46734412128323) (lf 61029808365639) (lf 3195211)) (node (lf 3288703013) (lf 5436465223) (lf 130307900350637) (lf 3391869))) (node (node (node (lf 5838725143) (lf 1785946) (lf 5838725143) (lf 5838725143)) (lf 3825541145) (lf 14832853147) (lf 210015244632126)) (node (lf 6375596059) (lf 4362592315) (lf 9371954918371161194702) (lf 3227941)) (node (lf 1026919682631049378) (lf 56630687948871) (lf 62129454243941) (lf 3473751)) (node (lf 3288719403) (lf 16040714439) (lf 62129856929871) (lf 105563317338136))))) (node (node (node (node (node (lf 548883) (lf 123155503644696) (lf 548883) (lf 548883)) (lf 7449468971) (lf 62128917192781) (lf 69826572574799)) (node (node (lf 117658348609682) (lf 1966192) (lf 117658348609682) (lf 117658348609682)) (lf 106115288703129) (lf 999920078253801626) (lf 17114718431)) (node (lf 12819112095) (lf 8523358271) (lf 1843297) (lf 3309863)) (node (lf 56628003282983) (lf 127008023109831) (lf 15638257893) (lf 3440987))) (node (node (node (lf 647199) (lf 126455112319016) (lf 647199) (lf 647199)) (lf 62126769446959) (lf 981902380739608722) (lf 131407411994831)) (node (node (lf 50031738707987) (lf 128657222615126) (lf 50031738707987) (lf 50031738707987)) (lf 103916399583387) (lf 105180088500219139439820828) (lf 3187075)) (node (lf 123705863954589) (lf 1144019871287689390) (lf 7181475939) (lf 3359031)) (node (lf 8560118009301034123428) (lf 129206509461699) (lf 131407546245291) (lf 3408231))) (node (node (node (lf 10403111059) (lf 138550545711156) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 1540282755513507862) (lf 13577312605488510795824)) (node (node (lf 4093878299) (lf 139653010145376) (lf 4093878299) (lf 4093878299)) (lf 68723570860061) (lf 53332690034775) (lf 3244301)) (node (lf 6644129827) (lf 6644342851) (lf 130307766132933) (lf 3440961)) (node (lf 102816082649251) (lf 13758980293) (lf 62129722662957) (lf 3359091))) (node (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973103820838) (lf 14564368537) (lf 208915598770236)) (node (lf 12684861589) (lf 139100906021037) (lf 123710025195679) (lf 3424537)) (node (lf 99517145063587) (lf 125907840311491) (lf 13208337187768711561254) (lf 3211601)) (node (lf 11879686315) (lf 7449731147) (lf 132507057823917) (lf 3539325)))) (node (node (node (node (lf 1597603) (lf 131951596797976) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 131955422773452) (lf 61030076833839)) (node (node (lf 84628054252200188107210772) (lf 119860995244116) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416622745) (lf 68725987057755) (lf 2089213)) (node (lf 14966579355) (lf 4228341791) (lf 53332690018337) (lf 3195179)) (node (lf 10847144907794660253730) (lf 1663051) (lf 16175145189) (lf 3375457))) (node (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 1531274456747122708) (lf 140203773452495)) (node (node (lf 120407194837147) (lf 123159932829786) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844155546) (lf 139103053766869) (lf 3326211)) (node (lf 123708011454617) (lf 1581121) (lf 6913024067) (lf 3506487)) (node (lf 8560118009301034107016) (lf 1053955576194228418) (lf 129758144315562) (lf 3391851))) (node (node (node (lf 29138736029715) (lf 116560715481146) (lf 29138736029715) (lf 29138736029715)) (lf 11363446580124630417428) (lf 122610110881991) (lf 16175194345)) (node (node (lf 6241394717) (lf 138553766936676) (lf 6241394717) (lf 6241394717)) (lf 68723839311917) (lf 53332690001999) (lf 3162383)) (node (lf 93469629776035) (lf 13356277955) (lf 129757943210180) (lf 3178821)) (node (lf 837765199746654370) (lf 15906513101) (lf 68726792429613) (lf 3506547))) (node (node (node (lf 117110136348821) (lf 126456722931776) (lf 117110136348821) (lf 117110136348821)) (lf 1396149972701069334) (lf 52233044189259) (lf 1711436585126035516)) (node (lf 1302559) (lf 139100905971885) (lf 122610245099727) (lf 3244315)) (node (lf 125906229436579) (lf 125358017388738) (lf 128108608413863) (lf 3424597)) (node (lf 11879686309) (lf 14027448523) (lf 9298240007368016167084) (lf 3441023)))) (node (node (node (node (lf 1376393) (lf 102265856147496) (lf 1376393) (lf 1376393)) (lf 12819226795) (lf 1794261) (lf 110621361578709332567638062)) (node (node (lf 7969714099905612644488) (lf 128657088397396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864792845361676440) (lf 68725718605853) (lf 2072817)) (node (lf 8191210140627843104918) (lf 8523341871) (lf 12986944728738600452128) (lf 3457325)) (node (lf 95668787273890) (lf 58829979639883) (lf 1925227) (lf 3514795))) (node (node (node (lf 1543675923) (lf 116560312827956) (lf 1543675923) (lf 1543675923)) (lf 434227) (lf 14832804037) (lf 8855513644349823500462)) (node (node (lf 120409073901723) (lf 131956025983066) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026805) (lf 123709890928797) (lf 3482023)) (node (lf 1335331) (lf 11806208975238511067168) (lf 106993846205060452603936802) (lf 3440955)) (node (lf 32438747488291) (lf 7315497035) (lf 68727060930667) (lf 3342701))) (node (node (node (lf 29139004497941) (lf 125356808634426) (lf 29139004497941) (lf 29139004497941)) (lf 101716973625493) (lf 53332287348821) (lf 1908953)) (node (node (lf 85837127663781805736280084) (lf 138553901154406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 95507501207548606221221916) (lf 69825498701855) (lf 3293455)) (node (lf 55528894275619) (lf 1630403) (lf 1892455) (lf 3227975)) (node (lf 3288703019) (lf 8707854109071898132676) (lf 132507057873069) (lf 3187075))) (node (node (node (lf 2080579607) (lf 139650862661696) (lf 2080579607) (lf 2080579607)) (lf 3825639449) (lf 1558297154224209946) (lf 2089087)) (node (lf 6375612447) (lf 9298023808194401632412) (lf 140202699612319) (lf 3277089)) (node (lf 125906229502117) (lf 1630279) (lf 1071984270166769830) (lf 3359063)) (node (lf 15906218149) (lf 14966972619) (lf 1957999) (lf 92369177608216)))) (node (node (node (node (lf 1679517) (lf 117659019165736) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 1761475) (lf 132507192090799)) (node (node (lf 7969822190145161560200) (lf 119861129461846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834534455804051482) (lf 68725987057741) (lf 1974465)) (node (lf 53330676293661) (lf 140200686117051) (lf 15101321377) (lf 3424565)) (node (lf 26940786663461) (lf 120410416455883) (lf 61030076801067) (lf 3391845))) (node (node (node (lf 3422773267) (lf 125356405981236) (lf 3422773267) (lf 3422773267)) (lf 417827) (lf 990910679573102740) (lf 62129856946257)) (node (node (lf 981886983952621714) (lf 126458870415456) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504365) (lf 8265136760400524181660) (lf 3211529)) (node (lf 6644080675) (lf 12953559201) (lf 13134568226422340206660) (lf 3309885)) (node (lf 10994736874783114616866) (lf 6241755205) (lf 59930565189677) (lf 3408241))) (node (node (node (lf 10182836931263069331474) (lf 138550948364346) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 103366241058964) (lf 14564384981) (lf 15571026104)) (node (node (lf 14832345243) (lf 139653681234026) (lf 14832345243) (lf 14832345243)) (lf 106115557187741) (lf 69825364418639) (lf 3227925)) (node (lf 55528894341157) (lf 55531042021443) (lf 61029808365607) (lf 3244363)) (node (lf 7315267629) (lf 6376005711) (lf 139104127639757) (lf 3416479))) (node (node (node (lf 10256777031044749778962) (lf 1835104) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 35737953542185) (lf 121510733373595) (lf 210015244501054)) (node (lf 6375596055) (lf 35738356244511) (lf 8265145767599913156766) (lf 3309861)) (node (lf 1026919682631073957) (lf 1468220762757849154) (lf 57731273498665) (lf 3490135)) (node (lf 3288719399) (lf 16040845519) (lf 62129856929839) (lf 1245208))))) (node (node (node (node (node (lf 141841429446674) (lf 125354526933016) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 1513262256791076940) (lf 69826572574767)) (node (node (lf 1253401) (lf 2064508) (lf 1253401) (lf 1253401)) (lf 12953526453) (lf 1810525) (lf 17114718399)) (node (lf 14966595743) (lf 69823350956079) (lf 53332690051153) (lf 3408169)) (node (lf 6912548903) (lf 117661570228418) (lf 128108608659625) (lf 3490139))) (node (node (node (lf 647215) (lf 128654135607336) (lf 647215) (lf 647215)) (lf 35737416605737) (lf 1744981) (lf 131407411994799)) (node (node (lf 10404224882845128286226) (lf 131955757547606) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911211163) (lf 123709890977997) (lf 3195139)) (node (lf 123705863954585) (lf 1144019871287689374) (lf 6778806339) (lf 3408183)) (node (lf 8560081976655523119240) (lf 129207314800843) (lf 130307900137643) (lf 3424615))) (node (node (node (lf 1237139) (lf 139650057355316) (lf 1237139) (lf 1237139)) (lf 33538661834773) (lf 1540279456911376406) (lf 13577312605488242360368)) (node (node (lf 6241361947) (lf 126459138850916) (lf 6241361947) (lf 6241361947)) (lf 35738221977645) (lf 53332690034767) (lf 3260685)) (node (lf 11208532131) (lf 5033746499) (lf 130307766132901) (lf 3473729)) (node (lf 129204361715875) (lf 14832738507) (lf 68727060930637) (lf 3391859))) (node (node (node (lf 99516339658901) (lf 119859653066816) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973103820822) (lf 15101272217) (lf 208915598639164)) (node (lf 14832345237) (lf 139100906021021) (lf 123710025162959) (lf 3522841)) (node (lf 125905424130211) (lf 125908377182403) (lf 13208364209916567142438) (lf 3342673)) (node (lf 11611234469) (lf 6375989319) (lf 139104127590605) (lf 3359103)))) (node (node (node (node (lf 13020446866) (lf 138548666662936) (lf 13020446866) (lf 13020446866)) (lf 11879702695) (lf 131956429430990) (lf 69826438324271)) (node (node (lf 119307280490633) (lf 123159530176596) (lf 119307280490633) (lf 119307280490633)) (lf 12953526441) (lf 53332555816989) (lf 2089201)) (node (lf 12819095703) (lf 8523341883) (lf 53332689952801) (lf 3244331)) (node (lf 127004935774371) (lf 50033081294923) (lf 15638241449) (lf 3408225))) (node (node (node (lf 1695919) (lf 102266661453876) (lf 1695919) (lf 1695919)) (lf 11215908654132681343016) (lf 1531272257522401300) (lf 140203773452463)) (node (node (lf 102814874558611) (lf 125358956118106) (lf 102814874558611) (lf 102814874558611)) (lf 103366643761306) (lf 139103053766861) (lf 3350935)) (node (lf 1008911880453079196) (lf 35738222010401) (lf 6913024035) (lf 3522871)) (node (lf 1400875) (lf 1053962173398212802) (lf 130857655943338) (lf 3441003))) (node (node (node (lf 46730922074131) (lf 117660227125306) (lf 46730922074131) (lf 46730922074131)) (lf 11363464594523139899412) (lf 14967038151) (lf 8892402629997261095088)) (node (node (lf 4093878293) (lf 139653278580836) (lf 4093878293) (lf 4093878293)) (lf 68723839311901) (lf 69825498701911) (lf 3211535)) (node (lf 1351717) (lf 13624713411) (lf 129757943210148) (lf 3227973)) (node (lf 1053937981860438178) (lf 14832738501) (lf 110016382146554406048989228) (lf 3539315))) (node (node (node (lf 954848893111279762) (lf 128655746220096) (lf 954848893111279762) (lf 954848893111279762)) (lf 1515577) (lf 52233044189211) (lf 16980484317)) (node (lf 2214846491) (lf 139100905971869) (lf 140202699612375) (lf 3277083)) (node (lf 99517413531813) (lf 125358554259650) (lf 130857454854342) (lf 3473749)) (node (lf 12685025453) (lf 14027448519) (lf 8855504637150434525356) (lf 3473791)))) (node (node (node (node (lf 368669) (lf 105564391079976) (lf 368669) (lf 368669)) (lf 16040452267) (lf 1745091) (lf 110621361574202983892762670)) (node (node (lf 7969822190145161576596) (lf 131955623329876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 53332555767885) (lf 2072801)) (node (lf 1318945) (lf 8523341855) (lf 12986944728738332016672) (lf 3211569)) (node (lf 126455515512999) (lf 58829979607107) (lf 61030211084363) (lf 3539297))) (node (node (node (lf 1812111379) (lf 117659824472116) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 14832803989) (lf 9372026984762365821102)) (node (node (lf 120409073868947) (lf 138553095848026) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026797) (lf 139103053717709) (lf 3514795)) (node (lf 2617548835) (lf 11806208974138999439392) (lf 1876069) (lf 3506491)) (node (lf 58827831894059) (lf 5436448837) (lf 62129722712109) (lf 3285391))) (node (node (node (lf 46731190542357) (lf 126456320278586) (lf 46731190542357) (lf 46731190542357)) (lf 103366442524836) (lf 48934106603545) (lf 1908921)) (node (node (lf 10805813403) (lf 139653412798566) (lf 10805813403) (lf 10805813403)) (lf 95509714816837451367415836) (lf 69825364451415) (lf 3326223)) (node (lf 29140078370853) (lf 1663171) (lf 61029942616135) (lf 3342663)) (node (lf 3020251173) (lf 1695823) (lf 139104127639781) (lf 3219847))) (node (node (node (lf 5838675991) (lf 1736788) (lf 5838675991) (lf 5838675991)) (lf 4362543145) (lf 122610379350171) (lf 69826438225983)) (node (lf 2080595991) (lf 9298023808193998979228) (lf 140202699579599) (lf 3178789)) (node (lf 810742502202319010) (lf 47834057990211) (lf 130857387475110) (lf 3408215)) (node (lf 15906349229) (lf 16040714443) (lf 62129856929895) (lf 98966247473176)))) (node (node (node (node (lf 1679533) (lf 119858042454056) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 1761427) (lf 132507192058063)) (node (node (lf 1269787) (lf 123159664394326) (lf 1269787) (lf 1269787)) (lf 11584825526706189451290) (lf 68725987057693) (lf 1843393)) (node (lf 53330676293657) (lf 140200551866543) (lf 123709890961569) (lf 3473717)) (node (lf 89464347826477860678582280) (lf 120410282221763) (lf 13355938164705535475786) (lf 3424613))) (node (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 417811) (lf 1761367) (lf 62129856946225)) (node (node (lf 1286173) (lf 128657893703776) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 9298167940976811344028) (lf 3227913)) (node (lf 2886000675) (lf 1597507) (lf 13134568226422340206628) (lf 3350935)) (node (lf 102815948431523) (lf 7315497029) (lf 68726792478797) (lf 3441009))) (node (node (node (lf 10182981046451145187346) (lf 139650460008506) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3825623079) (lf 15101272279) (lf 2072701)) (node (node (lf 10805813397) (lf 138554572243056) (lf 10805813397) (lf 10805813397)) (lf 103916399665325) (lf 69825364418591) (lf 3277077)) (node (lf 10773132750418941878306) (lf 55531042086981) (lf 56631493189671) (lf 3260747)) (node (lf 4094009381) (lf 7449747535) (lf 139104127639725) (lf 3441021))) (node (node (node (lf 118208171548823) (lf 1867876) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542169) (lf 14967070923) (lf 1720444884026638398)) (node (lf 6375858207) (lf 69823350956091) (lf 9371954918371161194654) (lf 3326245)) (node (lf 1368103) (lf 1468229558850871362) (lf 62129454243881) (lf 3539287)) (node (lf 4228259887) (lf 8781650092566125297862) (lf 69826572574823) (lf 116558433779736))))) (node (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 1513271052884099148) (lf 69826438324327)) (node (node (lf 18143619768341) (lf 2080894) (lf 18143619768341) (lf 18143619768341)) (lf 101716973658265) (lf 53332555817045) (lf 17114587327)) (node (lf 10671579287) (lf 69823350956063) (lf 53332690051105) (lf 3424553)) (node (lf 6912532515) (lf 126457663250626) (lf 16175145191) (lf 3277149))) (node (node (node (lf 148439304618014) (lf 131952670539816) (lf 148439304618014) (lf 148439304618014)) (lf 62125695672361) (lf 51132995510293) (lf 140203773485263)) (node (node (lf 10404368998033204142098) (lf 138552827412566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466222637226) (lf 139103322218715) (lf 3219847)) (node (lf 123705863938201) (lf 1144019871287591070) (lf 6778806307) (lf 3424567)) (node (lf 8560118005452542083208) (lf 129207314768067) (lf 130857723322570) (lf 3457383))) (node (node (node (lf 1269907) (lf 105565599039546) (lf 1269907) (lf 1269907)) (lf 11363464596172608782372) (lf 12617996333166656798742) (lf 13577312604388730732592)) (node (node (lf 2214830101) (lf 128658162139236) (lf 2214830101) (lf 2214830101)) (lf 35738221977629) (lf 69825498701915) (lf 3293453)) (node (lf 11476967587) (lf 6644359235) (lf 128108474179749) (lf 3522881)) (node (lf 129205167055019) (lf 15906480331) (lf 68727060930605) (lf 3424627))) (node (node (node (lf 117108525703317) (lf 123158187999296) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674166186006) (lf 1008925627905638552) (lf 1711436585126035516)) (node (lf 14832607389) (lf 106115557138605) (lf 140202833862871) (lf 3162395)) (node (lf 99517413499043) (lf 125908377247941) (lf 131407277777095) (lf 3375445)) (node (lf 12684992683) (lf 7449731143) (lf 139104127590573) (lf 3383707)))) (node (node (node (node (lf 17716936713) (lf 139648178307096) (lf 17716936713) (lf 17716936713)) (lf 16040468655) (lf 131956429430988) (lf 69826438291535)) (node (node (lf 119309428007061) (lf 125358553464916) (lf 119309428007061) (lf 119309428007061)) (lf 12953526425) (lf 68725718605909) (lf 2089185)) (node (lf 14966579351) (lf 69823216705583) (lf 12986944728738600517712) (lf 3260715)) (node (lf 127005338443943) (lf 58829040083011) (lf 16175145129) (lf 3440993))) (node (node (node (lf 13825851550) (lf 105565196386356) (lf 13825851550) (lf 13825851550)) (lf 864788446912544936) (lf 1531274456545656852) (lf 9372026984762366017742)) (node (node (lf 120409073885339) (lf 126458467762266) (lf 120409073885339) (lf 120409073885339)) (lf 104466155389082) (lf 139103053766813) (lf 3416479)) (node (lf 1008911880453079192) (lf 11806208975238779568176) (lf 7181459523) (lf 3359035)) (node (lf 32438747504683) (lf 1679437) (lf 1941613) (lf 3457387))) (node (node (node (lf 46731190509587) (lf 119859250413626) (lf 46731190509587) (lf 46731190509587)) (lf 103916265447589) (lf 999917878962077846) (lf 811059)) (node (node (lf 6241361941) (lf 128658296356966) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 53332690001951) (lf 3244303)) (node (lf 29139809902627) (lf 1614019) (lf 127558718357668) (lf 3342661)) (node (lf 1053944579064430763) (lf 15906480325) (lf 132507057873125) (lf 3252619))) (node (node (node (lf 954862087519248530) (lf 131954281152576) (lf 954862087519248530) (lf 954862087519248530)) (lf 4362543157) (lf 1558297154291458122) (lf 16980484285)) (node (lf 2214846487) (lf 9298023808194401697964) (lf 122610245099679) (lf 3490077)) (node (lf 125905692598437) (lf 1026937276964839618) (lf 130857454854310) (lf 3490133)) (node (lf 15906250925) (lf 16040730831) (lf 9298240007368015970476) (lf 3506559)))) (node (node (node (node (lf 147339658756124) (lf 1376296) (lf 147339658756124) (lf 147339658756124)) (lf 12819226791) (lf 1745043) (lf 132507192090855)) (node (node (lf 7969822186296669536392) (lf 138552693194836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638710399003) (lf 68725987057749) (lf 2072769)) (node (lf 53330676293663) (lf 106115691405487) (lf 12986944727638820388896) (lf 3375413)) (node (lf 126455515504802) (lf 12175256455500821782594) (lf 59930565173291) (lf 3162467))) (node (node (node (lf 3422724115) (lf 119858847760436) (lf 3422724115) (lf 3422724115)) (lf 3557187619) (lf 14295802005) (lf 9372026984762097385646)) (node (node (lf 837756402579759250) (lf 139652607492186) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026781) (lf 139103053717661) (lf 3547567)) (node (lf 2885984291) (lf 12953575613) (lf 59930162520133) (lf 3522875)) (node (lf 58827831861283) (lf 6241787981) (lf 68726792478821) (lf 3342703))) (node (node (node (lf 46732801155093) (lf 128655343566906) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524820) (lf 53332287348761) (lf 1777849)) (node (node (lf 10537361557) (lf 131957099724906) (lf 10537361557) (lf 10537361557)) (lf 106115557187765) (lf 69825364451407) (lf 3178773)) (node (lf 55528357437477) (lf 1613893) (lf 57731273252903) (lf 3162443)) (node (lf 7315234859) (lf 5436465227) (lf 130307900350669) (lf 3375485))) (node (node (node (lf 5838659603) (lf 1753174) (lf 5838659603) (lf 5838659603)) (lf 4362543129) (lf 14832853195) (lf 210015244632158)) (node (lf 4228112411) (lf 1564735) (lf 140202699579551) (lf 3195173)) (node (lf 1026915284316102818) (lf 56630687883331) (lf 1908841) (lf 3424599)) (node (lf 1433647) (lf 14966972615) (lf 69826572574827) (lf 102264782405656)))) (node (node (node (node (lf 13691617436) (lf 123156577386536) (lf 13691617436) (lf 13691617436)) (lf 35737416622121) (lf 1794243) (lf 132507192058031)) (node (node (lf 50031738724379) (lf 125358687682646) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559979) (lf 68725718556749) (lf 1144052859925168320)) (node (lf 10625612834976808796184) (lf 140200551866527) (lf 8302034753247350751392) (lf 3506485)) (node (lf 101716168335525) (lf 129206375243971) (lf 13355938164705535475754) (lf 3457381))) (node (node (node (lf 10403094675) (lf 128654940913716) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 48934106488855) (lf 13577312605488510992464)) (node (node (lf 2214830107) (lf 131956428636256) (lf 2214830107) (lf 2214830107)) (lf 68723570860085) (lf 9298167940976408625308) (lf 3178765)) (node (lf 3422871587) (lf 4765294659) (lf 13134568224772871192612) (lf 3375425)) (node (lf 129204227498147) (lf 7315628109) (lf 68727060930661) (lf 3457393))) (node (node (node (lf 99516071190675) (lf 1572928) (lf 99516071190675) (lf 99516071190675)) (lf 4228276263) (lf 14564384921) (lf 68726792364093)) (node (node (lf 12684894365) (lf 139654083887216) (lf 12684894365) (lf 12684894365)) (lf 103916399665309) (lf 123710025195727) (lf 3211543)) (node (lf 10773348923201055662114) (lf 1459212463857246274) (lf 13208364209916567371846) (lf 3342667)) (node (lf 7315365933) (lf 5302214727) (lf 139104396091621) (lf 3473789))) (node (node (node (lf 86871620378770) (lf 1884262) (lf 86871620378770) (lf 86871620378770)) (lf 31339638497305) (lf 14967070875) (lf 1720444884026638398)) (node (lf 10805829787) (lf 4362592303) (lf 9371954918370892693662) (lf 3162407)) (node (lf 2751782947) (lf 127007486173379) (lf 62129454227497) (lf 3359067)) (node (lf 7449485359) (lf 1712209) (lf 62129856897103) (lf 117657945423896))))))
set_option maxRecDepth 524288 in
private def p1825355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x269450a4a738a42223a352c6a500091d363e7874c94e316c44494a6f807e035c0374179828e05e2536c149054d29ae3f2864094d3122c3304a6780ea1ff2532c9590ee5298e4d2866294c3061c296856094bf181c33b4a5d83920a9a3dcc5b311251e863dc87a094b7043c0174a598c82198c4c9c7d90f7517ae15782a701b2244a2f1c5e3132517a62f4801d0bd51d463e9875094af14842fe856094ab15fc4f145ed84720c3414d4325803600642f64323864a00a41914a538fba1e3c24e866501921442502ca0511ed12de1c283ed07f2193225ac4b7096a007a28ac4cb0a2a0f642204a5188a610a2527c25904aa038c0364a4d90ae0ae44364a4b84ea292611c82f904c51f163e28650948f085c0c94a4589ee13d40174a4389060d541d54a418a42148c46746cb8fa61b2a51fc34d075526662af89990a75279e32889e7088128f611a8246807b026404d803d010528ee119892a947316dc33046478456191a51bc5790a7528d6330898d08511dae3e8876a8f3b1f443ce46e38fa21b8a519c2930cb528c62df898b140e1982517c7dd145b1c9c132472d8e921cb23bcc4410abe1e9c3bc47458f7e1d12515c7a50ced28a62f98678944f160c2b74a2585921992511c7ed0c8a1efe3e087be9417282c220476f82e216142a7471f8ede1c7c1244a2185fa19e250ec5b11439287e03a82770ee60c0c39582648847001c0058422943b148c29e4a1b8c9e098a50cc2651266098a367c6cf004d285e4c185108f231e4c3c84a158b6619823d4c7a90b3d284e2df853a942304743b98a0b0a21283e1588664941b0afc3324a0b93361e2a504c5fd0ced281e4a887d68e431f8c3908246940b18fc3f2c7e50f731f9c3dc4a0380d2026a500c9a50cc927fe4d2867693fb144433289fb8fb21e324fcc5f50a52157a4fbc233048d27d60cd864093e711644f8c11d0a2127be0c2856092d30614328856112d21f124f6c303134227ae13189e98fd61c9e3e887268f4b1fac3bdc7d10f491cae3bd87930e55279e3ba87db0f8926764ce842a93cb0614115819c8ee701d422146b98ece01d435c8773088527864f0824893c708ac32049e193361c5a4b3c5f70ced1d1e17e89668d6f1adc3a349df899a19da4eec4970856263433449db84720992476c8ed0f392766303856093af0be413249d58b6e198a491c5230b720d7429d46a58faa1a92353c6a706b6248a485c90b004d274e1b9844493a308cc13249cf822e0c0419949cd80a609224e5c2b306611afe35f8016920b015c21546a38d4624124e4c057049106de0d881b708e211bc04f80a3138f0e541c889008eaf0bf433e436f8fa61d5a178c34d07860dba177c2f100320bba4e2c66513871f5c35c87e511ed27060c88570937f187c0c8856e937b0f341b449bb8ae2187c0c949b990f6117443b49b79106205c2bf887c936b15ec40b4919895e2462095c12b013126ce0f9801e936316bc2a549af86e615d24d6c30d130d26ae0f8801e93530c0c33c49a78cc226964b087d6934713344d0c3030cf5267e4ac84408eef1f443bb499d924e11024cdc7e70ee526664a88798932f10241e943dd87b60f7236ac2d704a91ab601386ad0da9265615f829a8ed31da43ed878c8c1f183c33b49938bc2007a383c7d10e0d2646332898f91da1c6a4c6c8ed0ed5262e2fe89898a42157a4c3c4cd0cf5261633b898392c21e2a4c0c217005d248649087e492ff1c643a043dd87ba19da38cc7db0e3125f64b086788f371f6c3cd47238e461f9c39f46e78fa61b9a4bdc111064d25e633d83e90cf11b3601380a70d9a1ba63ea86e887cf11041f3867692ef0b84154497586ce007a4b9c2b90cc925c62f3801e8dbf1ba43ea86de8fb31f6c3ec46af8d5e1f64332496f92c21c5a4b6c45b0cb525ae47e871692d31abc3d14967898e19ea390c6b70e411ad635a876e8f3f1e7c3e0876c8e3f1e4c38f49658fb61da24b1c2890cb525863f387e492bf122c332495d85321cbe35c872e92b70de422083e90abd25663bb87d10fd51d4e3e7875292af0de422049558dda1c3e3da870e92a708d415f824692a31f9c3d0494f8a4214f2173c2e7003d1ac611987e50fd61ae435887170e7e1c9c1248331010e09924a6c1f90371252e1a083b1072e0d843ab87d30e9525262a7854d079e178c00f49478a9e15341e78368928b0fe449c49438c5a0fe40174941839216b249fc5230b62167a49ec18d0b1215c249dc5230b6e16723d4c7d70fce1ea249cc21b005d24de2fa88ba926b0c7c18e802e926701e403b89308e531ca43d3c7c10f4d24c60c3818911e323c4002492f809210aa496c31f09ee1a22098c13102251ace359879e925701d41324929830a098a493c9210ee5249627984f1005d248e352800492431ae43b3491f8aa2152c2c6817491ff00140ad88fe923b108448dc41f00192466256801e922f0b9447d491585ca0b8c00f49138b5216b40fa8911878e007a487c0af11f524363148627005d242e36686c1802e1a9c36049098bea1582483c6a300a22416350800492070e9c2d54901800a23fe00b86a10fa61afa47ec7e70e4523ee2ee85db003d23e616b82a891ef0c3433c48f58b7e23ce164866291e3009c35287d50d9923be366802691db1ac43ee48eb869a169a474c41b11cf107400648e582c60962471c0d7003d) (ReplayFast.packedGroup 6 0x24025c6c03908852e2e11a8b4b04921aac01a86ed014d2e2607885108b3708d43ee87d70e361b4c397829b0532050c2cd81bb002a0554053805104992e1e11a82bf170a25e43f587e90e361f643988b3f1696283414d849f17061b9c35f4b85846a0afc36286cb0dda2e145068663093e128435f895d9696075c4ae8716970b08d43ee87d70e361cbc14d8b83846a2cfc1248051014d2e06028842a96ff1e9c36443e789b60f9a5bec4db133e183a5afc4d116bd0d66365835911dd2dee42085fd10792de641f85f710810d6635f83590d492dde3ac88ee96eb149c29286a496e713342214b718c0e22f25b7c8bf0bee22f25b6c3570a9d2dae57b8381128d2da60a481ca96cf01dc3514b4585662d125b2c2f910e52d8e38f842a96c31b443cc853c86b30d6421446e184ca2a14370807a96bf0f742874b5d92c22aaa5adc0170e9e0d825acc52311012d5e2fe886a92ab029c4aa81ba96ab0a545564b5390d22ca42c585fd10dd2d4646485f7118d2d3e43685f710dd2d3617e885e96970aec0aa8a3c96931bac376870f03762d1e354852f0da52d1602b8a9f12fe09225a1c2b31683045c1984b3f846a0af402c8248967b0924060829a96771ba438581bb053a00d40534b398e1623ba59bc5810a992cd62e084030c7d15060ac854096031fc435b87e90e621fac38d823505fa0acc58046cd84061b32595cb2b05352cce0c289ec966314ac29688f0965f185c2b64b2d8bee23da595c7370fe12ca6434858310d52c9e22c8904964b0cbc51e819b158d2c8e29787809643153c2a581f302e92c7e115832e963b1d443a54b1b84561f0a58cc18513b12c5e1cc836f0d7d2bae22987eb0fde1dac3bb8aeb0da52c563c8850e96270c345634b1183262c3e0058145128d2c3643d845310e92c2e4ac86769613261c54f8b078d6e1fc2582c22b04f60cba581c58310fd2c06124829b153e0cc405f803501da029c02e86db0dd52bfe186826495fb14a4303878115f71fa433b4af987f20e1257bc5830ad90786188830f121506c60ab82b5044a06c40f04af58fd62bce11c86d295e3028c4804aef8db61b0a576c05d0d461b5a572c77f08e22b942374aeb8f22110456f850e8f6b08ac3da4ae986c200143a74adf868e0f64215842900a20ed456f4ae7846a1e02572c44108862b8407a8781014a2b8e11b86a90dd507862dd81e095c314842938ad895bf0d843a587510d4614b41be46e18dc21b3a56ecaab15b71e043f44ad78a4e1494290842b00a22b5a379c6ab0de52b661ef8ad786fa2b56002875495a712541ae842895a314843c04acf911a222c2618888959b0bf43e4896f0cf52b2e37488ee8db323bc36c805a8f930acc3e44ac995922b2c45584d511392b2e26384cd11352b2646188a9098622da563c23904c52b1617c82b9065d2b0e40a857f10dd2b060e485ea957f100c200890a957b01ac174825695770d9c2a84ab9842a08640a54ab7832215d255ac1c90ba616a2559c5d30b4d276629489d8955b2aac5564ab191b616dc4664aaf8bea1672556c9a1108d2a8655088d70b6e2322555c30d0cf52aa642a8239061a0a62553c3fb0c6e13f601484fe89f313f401584f8954b043c0414937926e22f2551c27504ee1fca550c5b30b7e231a3f3c7d50fce16fc52bc8b9091622b24c5c07510011f6e44d848b11391e4e3c987db0cc11f9e3ea87db8cc60afc41c848b106d1f2e00387ca8fab283433085bf10751f4e15f85bf0f9e263c33147d18b4e1f142f847c1828e1f023e7c15912a51f362bc88228f97018c12c825703e205da3c9c7930cc11f2611a827b02b2091a3e3c2f904ea0cba3e2c5a703d216b23e1c11d05020cd23e0c1e502e91ed611c82f904ea061413187978e460cba3c9c8510916213a0cec275030a067400784570ee51e260ab894e8f0b114c4ee473d8af2262a105c20b1541005e39e8016800b1cf400246fd8e7a1bf2013c789004d1b163da86c48d571ed4355475d8f6a1d72354c7cf0d511be63e786f88dc31f3c37046db8f9e1b6a35ec7cf0d791d663ea87588e171f5438546f78faa1bda36cc7d50db114ce3e985328e131f4c38446ff8fa61bfa369c7d10da51e063ed87c48eff1f6c3c047318fb61cc2368c7e70da11d263f3877e8e6f1d2439b46e58e921b92069c79301a51c4e3c9878483c31f040f046518f9a1942377c7cb0ca11b4e3e386508da31f0c32846c98f921942299c7970a65078638981e081a71bbc06940278da6009a362c6d1004d005e36480168d871b0c00b46ab8d8a005a002c6ab00091aa63548004946315e451846b184e61ac24ccc521133125362bc8a5682f307940bc46d5850a1b520e9c1d3129928fe1e18a3e93a7163432d457384d205f44e985728d431484295852d000a057c35087d30de92a860f18230953f047413e8330953b039c25f8a9b803a0bd254cc3830ae92a5e3f28678952b0e9431185a68f5f1f043d74a93848e1c6e3e8871a9523135444547ab8fb61eaa547c5d70b4e0f0c2a545d38ba2174c00f4a8d83820a9a365c6cb004d2a2e0f481cc95130f0c2a84a87893a0b443324a858412081c1314a83862a134c33d405380a60b441244a81819e092253fc147054d1b1e00b87890d8d29f626a844094f716cc3314a798916222a223c23300ea09cc133872b088d29de3ec877494eb)) (q (ReplayFast.packedGroup 6 0xb043edc5c70cc5021e3bb876b0886021c2154793929a16fc4fa894e802b00544184735944619e238ec281023a0cca387c185158d1b7e2e18640830314b40c085608db70bf45d84015802a221a35ec6c112b9183635e86c28b7b148446a4121974a04822cdc14317210e3e38d8248802b005443d420392f219e40a780f90406017647785f71779014e3ec8724802b205c02e82bf046a00541868bab00a61a6c1c78497141a1f5c3978961053619ec4bc867901f2166a1c7cbab10c2222c13d85bc80a72eac15f8053071e134c268860d092e28343eb89610cf2166e11a87d70e5e0a6410180270d8a1c44376859a8c1b2eac44582710b7b2cf45cd438f857e08d433d87eb0fd21c6c3ec8731141a2a1c331829b05322ee424d849714f216bc0d686c3112a1b6c2d985bf1126223c48185ab0742089c0a68b9c844f0da42a840539756014c113867a8623263c506405384fe08d402982bf0fd61fa438d87d90e620c444a98b4b141a198c14d8299112a053c24d85b30d8e2e2c3888b9e862309fc4e4407b931e092200ac05d002a01ec15dc41108262b22113c23504fe014c2638b9880f710945a68bab0cf62c04025c41310c9005602e8015099a134c26382bf046a012c18682710c1a2cf43ee87d70e361c9c397824904ca0a6c01a807b0dbe2e8a0f0c001006a0aec0dd40bf844e171c320404b89a6131c34d82bf046a09fc0298883017e18343ee87d70e361cbc124895316960a6c14c804b029e029c376870f12c219e430285f7037502fe13f823500a60afc05f8a0d0fba1f7c3eb871b0f5e1cbc12489531696012c0a784c7071d02fe33a823504fe014c268849b0a0a2edc0f085bd044e171c38e87bf0c85005602e8413002a1fa43ec8bae802b1cd433b86030cf60c3c188896700ba104c05f832b057e08d43c987dd0fae1f8438d872f0e921e445d68879176e1c2c3ac87db002a2e9a3edc51308061b4c237834907311e4e14a8a0d150e1e4c24d85c703c11cd634d8882817f1a6c15f823504fe014c44180bf0e6a1fac3f4871b0eee1f641248a0d0096126c20887db171e115c5e386d28e6b09fc3e9867b0cee259c30185fd16760c3c188823504fe014c5a2871b16962afc39a848b0fcf28344fd850e853b122c50640bf852a195455587eb0fd21c6c3ec89530f261f9c0a685af0a99005600a8235018e02fc126829d029e06ea5a4c5830cb52cee228865b160621f239ac27f12a6053c5a582bf046a0924187831100a62edc55f85bd1676126c58a8734968b0c3c188823504fe014c15f87dd141a198c365849b0b8e1afa591c27d16892b3604b809901ba04b202ec81700ba221411a86970d262c8c566885f05fa0acc13d822b065e1d0c3a0873f0e361cc44b08249147a2d2c14d867b0cf225e4060814f01f2131c30285f7167623ba566c235112a22cc4378bcf098e121c17e82b30fd22b34398877f11920a640db846f035a235c1c585d50b552c8e2348b550fd61fa43f887310d6e2d24591885e96931c6c11a889510de0bf4159827b16860cbc1248a3d05360a645a5821f006a053c5a48b8296ab11a411a8b6b16aa134c42f82fd056609ec1158679065e18142fb87430e821c6c3988b4b049228f414d8299006a03040a7895496d721bc17e8987083222924e6c58316d50176209805d110916f613f89cd16961b0202ec4250d2e1a4c2de8bd50fd61fa43f8871b0d6e01745e98b2385fa2c161598b0480bb1cc411a886f05fa0acc13d8331065e092451e829b05322d2c08d821f006a053c02e86d70e121a8c59181ba97ab2f4c17e867b08222b225e7c8b30e8e21ba5e1c2fd0cf516f634b85bd0fe21adc5e7885e8b7b09fc349869717aa08d433d867912f2131c269886511660acc5e78bc30c0a1d0c362871b0dda2734124804b014d0aee11a82bb0b792f5617e8bd38d2e217a5e8c5cf0a952f2e3e085aa891b12345e546f38a22143c077811f08061bca5e7c2fd179b0acc54f4b0184f62c025e5c09f08e12f263bf8472935f05f44d74bc7868e11025e2c38b0b4d2f0e11a82b3153e0a6c5e0c7310e810af611a82bc8d9b08d4124829b0532014407c86cc9503175433842bd857a2a025dfc3bf0d812ef638581ba939b08d415e89cc968b08d45a24bbb835a16a25dcc2c10cc6075c14c4bb786220c3c4774aff84722bfa5dac2fd17670ae45d8c11d066129e624b8a78975f28345d6c48b10f12eae24584c7141a2ea64d2867a974f047c5d2c6cb0de12e8e07a8039014d2e860c2856492bb03f426588ee8f0f08d415f8a0d0cc60efc4ae84a3018a033c14d82490e361cca251c4a30d561e1a5cfc02103752e76126803500b918363068b3d846a0afc54387dd0fae1c6c3978b3c973711a411a82bf173619ec3f587e90e361c9c3ec873104ca283414d80f509362e2a5cdc4cd08322222029ca87131e014a5ccc4d109a608d415f860d0fba1f5c38d872f12c2092414d82990cf2012c366460d89a2134c11a82bf141a198c24d895d0d821b1c47787b10c1a19e43f587e90e361cc45c5829a8c1b08d415f860d0406181414c85cd0e661c6c3e7495d846a2572577caef00b92e5e3f087910a212e5623187fa972700cc22145bd82aa09321c7c30f062208d415f84d10cea1b3c47786a90d822cec1c785bd0a5e16725c8c59703752e3e51e8b4b029e) (ReplayFast.packedGroup 6 0x17e4367453381b602e21edc3db0a6530ae12b825b051205da26ec4dd060e19fa614c4cd0a1d1e26164866a845b0d741ad822c87cb11141f2844282a3253c3c481511201309e0a982370495254e03a808a86230c444a94c258c4a2eba611c1070171308626184408c1f136c3074c1f843a0cba60ec4d50885306e08e808a98330c1c4854c1789aa19ea60ac4c30885304e24b842881e70fec2d340f181e203cc33d4c1184560b2452c4c0f865e198c605c7d90e8108161028c0a981b04fc09a8246981707ec1974c09847a1e02603c033120115ce39387770ae53016170825a980711543b94c01891e19925ffc48f08552ff61628155048d2fee162824717f307641974bf7892e28325fac7410fb228925f9c21b064d2fc60e3831d055d2fbe1648303046609bc3f587f10e361c9c35b824704c62fb60cd8bea9753123c26a8ba914492fae164832e97d308cc137830100f209924e5c26f05f2272a5f3c5f70cf12f962c4865a97c70d6c3544be18b7e19aa35cc455120a135435c4bdf80f6198a5eec1930ae903ee18a826501f619ea3edc2cf0fb501ce18a807304c91ce6355873897b714844f34bd9893e19824b5c96b04912f5e1a083969713133c5c44bd580f2110a5e7c6ab0e720b4a5e3c0570f9d2ef616b82a6976b17d4294896896870bdc260868885f70bec5a140c98666032419743b7876a0edc2144bb197620cc406580c708552ec606880cd08552a161118a850c812ebe0e385a897570c0c13145378fb219844b287810a6e10a25d2c5250a4e1a8a5cfc1a7035608341184b9d8ca6147a5cdc22b0f8d278622a805713c21dca5c8c1590afe08ac3aa8743065d2e2e04d8097020204b25c3c7690a212e1636887d6924f114c3b98927164d0416082812c96ab172c165866a969717642eb801e968f0a2c595c06904ad23c61bb837911e12c0617582ed003d28c639686508e3f07c4518442d88aa015c38f842c9463036417a4a2f8552079c1574a2d85721ed24ccc2a9055a084c545497d82e21532484c2c904f605643aa48ff860608cc51788f28f2729543cd87ba82330b3408c83348eab1e7438d853d0e2f193c123435f87620d7a38acb550a7514162ec85d704aa0964071801e87bb149c11b86d2845b054c47f41fd8a4e08dc3c040fd8b7e14842bc85fd045a19e433b80fd03fa14142af899914621e8c3bd83bb0f361f643de894f0cc618fc06881dd0d7e0f7436545058bfa08b433c81fd0cee15e429085bf0a0a1ef43dd879d0fb2253c29d86610cc60eec06881dd0e2d14162fe822d0cee0f9433c81fd01fa15e429085bf0c7e1b2c35687610eaa1c5429d86b30fbe19841db850508091c561f2833f076a0dec2668404845b17f42bc85210b7e1fac3f487ed0f3a1dec3ec87bf129e14ec4a687930cc2198c32081dd026a0eec0fd80d10d821b1c38a86fb045a23cc0ae47178d821c5a0fec5fd0af216fc10281fd129a1e8432047cf857e123c5b1478789ea18ac3444735820e01fa38bc3e50a6703f447744d784ca081413342038a5224220f0c4d5113d06ee0118816829f04dc0ea81ba8047080c00a81e111060c3401140f992fa1f5a011c2710045017606284a28047053c15f8235004601740a784d70e2e03e226bca0d091e2e1207cc14f141a128424f82bf091e08d459580f901f60a6c51687328047008c01284d7170d053e15f82350a0614cc39a805d8fba1f5c38d872f12c2254c5a5829905360c3c33c814f01f2017239acb9b0f0d14ce26b8979134a1e1a0f0c2bf046a0784228846508c21174441830d0cf61fac3f4871b0eee1f643988a0d0cc60b0414c829b0b8a16cc06286ab0dda14cc13f87fd0ffe123c5c84533857e0314363871112a6053c0dd80211716123c43a41e1857e08d428187cf16020c3433d87eb0fd21fb438d87d90e621efc506866305820a6414d85af0b8a16fc2d980c50d561b1c36086bf173e1bb43888763168e123c0f08b9d0376008436980a7000614cc2be84050e692e760a186d283c3008c01281e1014d2d1e58080c50d7e1dec11a8503168e128c2be85fd03022e725cfc71b12a6053c0a680c50a061b1c36087110ec606ec012860504422e7c2bb8645880a19125cfc54d0d3a21a25cec0a30d4614ac3694b4784da196c34e8b288f9f0afc11a830d0cf61fac3f487d90e6228343318bb9053609c406283bf0d8e1ec4361871b057e08d43e78953049217340a78035168d2e6e26c84d7057e08d450682c108da1244249829b0d821cdc47787f1061d2cae15f8235170e2e2c595830e970b0afc11a872f12c20a6c187897901f22e125ccc5bf0c7d2e465d18442971f1f5c3a4846e97071cdc3f142038406205a5b5c6b50ddd2c9629186d2939309f44e44a1d80260262101c235002a287434e869511ba21c417e82b304f6080a39ac8ef176e1cd24fac57f13e9287650e8b2510be2c0613d8b00964b21bc17e82b304f619ec3f587f10e361c9c35b8b24943b1a7400a49f582b22872101c20313e92d5635986c8861f0c3c302867892e317944b84b458a521e0259ec0170ec9241e48386be8a830d742e08540967716c429d4b0185fa27d4583867a94470e8420542038e861d0439f871b0e6225845a58a3d0536080c14c49f585662c7a4c7c5870cb525761408bb48e6b181411087349207127416186648583))) (q (q (ReplayFast.packedGroup 6 0xcc44798a2503b630240658bbe94331c9c369852b14312da62d687c516d12a36210800c92ff0cbc4bf824685c70b8c54640cf859209bc11986790fd61fa43f8871b0e4e1f6435b826304ca28944798bfb0492303406783bf180d352e4e78abe9457181c51589d89a93175c2c18af70ade344c0a485ac9a8f08ac38e4d4582c6095257cc56f15f215c255dc41110ed07160e2802e85d7351417582ed1575351612d82db086a25c43384d43855a042405c42db80d6096a16cc2db05b2007a1c8c39112152aee00f8971157535064a085a9122e07d41e385f09a7f148c4ea85b70f512fe626a887883bb07745fc4d3d84ea08ec0bf8baa9a77077c5e74533855a0a9c08485329a730a9c15481c1015e007a69bc0df165531b62918c6c9a6b036405c4d3383e6096a698c8df060621ba697c185117534b607382f29a57302c63d4d29892e28e2693c117099e2e5a692c8fb0b51348e17282e30542007c48c83a1090534864c9863e9a3f0c0c18688710daa216a68ec219032512c625884b3003d346e38b86c2995717f4655894c9a330c0c33f41cb8b56169c10a81ca8dbf08a436f4d178426072a68ac7eb0f1e13344ef84971506183c308850f14a6199433088ef076e077c3604d1387e20d441d44d118b1215ba687c62d0d1134362d9883e9a1716042b74d09891e1982683c0af05591bfe303883e8deb1bfc37a4d05830a061c0ae4d03859608a41974d0186a20e1259ec497099a114c3f587e90fde1dac3bb87d90f2210a421584410cc21994614835d019a0de42e58b3c99ff0c3411c826a99fb27fc3304cfb8cc233e64d289a099ef03f44204cf589e600ba679c1ad0b3d1c2e51089a518f514360c681a685871e043f4868081a727fc51c404f892e28e43ef87af127e24ec3eb87490f7e1f743ce87e10b6e148c63289230a7a18fc320835b026e075420081f9157e23bc38587590d4a074c1cb80a3009e1234161850d01a533c601886a299df31ec676c9a5178533ae3038c6682571194147812a99d308e44164ce788a6130c28749d784de275a672c86b10ce21bc434886119c7148424b85bf19c32e143304c3d905e20b415c8c3c99bf04341904cdd803212fa66dc8590b7e214a66cc82f0fea20b466bc27705f22eca66ac579110528de2908a3698832104620883c94f329e4446848f11552dfe10e81a293f32dfc4fc4b8788b204745c38b269837015c13e8c1a93cf114c4f3865106f20ddc3968a1892d725ac4954cd38b5e169c5504c79843200ba63aca790cc12ed62be8bb48047066401141bb8ce606ea617c41118f128ee13b8c7493c308cc4f0463184e628ea317c579185d12f6317802d0c6112e625c801b09791c5e3278716972309ec5c840238ce6008a668c5bf14b11f3e11a87ce810f115404341bb848606ea5e3c235178d23fe13788fe93c309cc4f04bc18a462f025fec27b17f915062bf854095b30d1456c4ae186922b82667c6070cf1166e310857486bf0d041af41d783ae166a5b4c21116d132461f88c90985b051c616473580861cd23b8c62b005d1b9644b88e116e6229a045c08b0dca1dc2666c2391689332e158804904ad332624b8a50998f001c0b58a4e998b0b244fbc26f13ed330e1a7841106d13306266896697bf0afc5ef4cbf85722e6a65ec06919770a1c12c4cb9857e198a65bc303188932d66058b9a9967051c0bb473985c219c216ac73905a932c60e485a893b70be44ed4caf8466099a62ac527026a14f230acc550c2932b6005838486d710ec20a836a99571e9433f4ca9940219e2653c4970cc13296231898e9947133424b844114ee1982650c1db03be0cd264fc5210ac13276243851096e7114c5b94c9b8b6e148c4ea853d0562053412a45c38b861afa633c3030a4215ec0c28c670ac132662fb8a97952e295264bc21f0d95325624589a71927131c4d04c9186a20e1a647c7770fd6268a646c2cd191712843324c3b844630ea644c5c704521902643c32702920aba642c27700ae0b24119896b18e90f9e4cd896107cd320e0b5825a99030d5c2a54c7f8fd61fa43b587d9085231f633089b186ae26c263dc2b90cc531e620e806d04b531de0a6894e98eb0c0c4954c73839616b2638c22b066931be4b0867a98db16dc29e4c6b8592092259ecb3d080d31962df8c650a7528d62d98a3498d3125c50a4c678f4a19e2632c6b30fbe1982631c23916fd318656d8c1698bf29b40c94c5d85c20a9a5e0c5b10b391f1e17c82390f8e2f0414c4c5b839216aa62cc25518af0b7416f801e81c7096412a854d0a9e038c1e781f5003d315635687b698a716244b14c518cc219942e282c30d7d241622a8904989f1c4c3f74c4d87a2039c00f46ed81aa02e2362c77f08de11c433d83e301ee00d406082090d8a1b3c47786ed0d522dd4052823f0f01063e0c7856e981319e44bc80f103fe23ba38bcc0904761aa229cc5390e2d312e031806b01711da6229805918861da4215475d87321d743764c49882e311e20a800c97b708cc5ed4c45846609bc1314495880612546144c43823612642884c418bea20fa61fc70f04c609940c28075100d30f6408883d108220bc3da882c8e1f2284387884c987708a4485433f867e110261cc0e701b60aaa61bc3cf06d530d626a867698670f0c1d44c3183da08c2617c5bf129d30b60f281ca8bf3) (ReplayFast.packedGroup 6 0x390621f84289c7f25cc4d28a209c7b17f45104a4b830a292a71dc6651baa20b451288469c4b3754712882c9c7319943308a4d0b6621644b9886e9c6f2f0c25186769bfb22ec4288dfd10cd2d365a688489bf719ec6fd86071c0538d62d986409c6721640dd88409c63215c0dd883e8087010c0064d0d9a1a21025b2cb6510b938be42d8851092e212a701c85505fa21aa087c10f1c0538b642e88e110e636fc63d4e03820e120a6f4ce150ced30367018a211bd22142079c3a501e52d5e266884c89472d5c43742bd857a128a05bcdc306d230342d385ab1c2e006c00380b7005618da715c8a10ee6201a704c6891c12120a714c86b18e2208a713c84d1aa22832712c2c9108d1c3e426886305f21c3a711cab91239354644e8497111105766a8815c9c430be44374da79b4e208270fc02f156e003270ec18900ee23c270dc2f910c1386624b88ba816f02dc0e283fb0905382e4478e0b112d385e2d382150b55385650985fd15562162509caab10a916f646685bd1425384e0b0814a9c2321645068840816302c40064e0f8b7e32e20b6c16d04a9383607e886e9c17225407e88909c130fd451f4e078606211a702c1c50b5106fe0df85aa9c0721cc43189df10cd33a61198ce89c03228c45e8dfb130d37fe186885a9bfb181c5104dfb90ae0bf44364df99ba6199451c8a4c9bef336441c4df59bea17f42fb88ce9beb234430388d69be70a1412b4df189be0ff26f7c1c10b55284e46688df142623826f6cd9d038216a42d583a50c6d37ae2fa8c109bd3277c4264de7987a210a6f2c4a9003d0a7e20f829e9bc7212c44c81bb106537865068ddf9082285441f40e781ca039c12d429f88260a7a6eec6910641376e42680750fed0a7e4de829e9bb3052c0064dd7856637426eac2bf057220ba6e9c85312e621a26e8c85b10e2234c46e87b510512cee6d0879b0fb2198459d4dcf98ae096a6e6c82710de2fbc4204c0d9b860da400e81ca8deb303437a4dc99b8e37226e5c665092e224c53d88949b93217446d88df1056211446a82351769371e6e382330376215c42a8813176a21626e3c841105a20fc4088db11079371642d88e10376210a5bccb791089370e1e1834d06d11c3e387881a9b8322fc45d88bd1b66207a6decdbd110d36fe46d85b311bd36f641881bb109136ee01683209b730d3400646ff8dfe20f26dbc34b070936d646c860711a52f762c48bdc9b670614101429f853e24726d8c23917692cee46588d9167623726d7caa10cc536b642d884310e21f244144dab803600741794da990d20b2441d444b88960e126d3c22b10d136865508da111950a7e209829e9b4b085c6d1c1c30295368646c85b111b935d641088c5118e333c3d28b18853f0a7c6ba4d9f8cf619e427585fd0ad5367610d82130b51366e35b8d469aeb002c1b683690a8e0f0c6ba8d99822204242414d75805e2604109814a853f104c14f4995846a265214fc00b1aea151c14f839b044d365e04b809901ba01ba6c9c5290ac134be449852911210ca6697881e853f0a7c016802b1b260ca26cac0151091364e6ba8547053e00ac00580071b2202dc00d82269af335e44474d9189e2120a14fc413053d3636463860711890a7e14f800b0b160db214fc413053d35161448d449af70a2412a4d7791c2229c26688c0954b35ec44f456b9176133445044eb91be229426688be853f35dc005800705ee0d5c2bb8d750a8e160c2c683690ad6004c00d83c3098213ac26f8c5b154a1a5c39c8671020a01bc14f86530caa026c0a5817d11062c0c44385fd0cfe1fac3bd8d909607235443588bb1142208c467880719822c1c6a34aa58982163400980071b1a2a94228888507aa0bdc2bb8d71110e19ec3f587770ef6110c220807900ee2c0c1bb89311b2327644404d8f91be234451588d69b1b22146b982f71ae2221c33d8d8b8fd636263bb8d878886361603a87fa9b072904463852911892a96016802b064e2a9436a828f00de025a6c0c8c31132114c4544d7f9152230c66488989afb316c25e83fc8ad710642a38d7700160da42b583c318b6120c25e82a50ad2052a6bdc4cd117135e624b88b89aef00b400584f11aee151c2c1858d032a104c0a58369054a0f0c2414d77882635d6005836c9ae735cc6ba87fd08ae22326bac45308aa200a6b9c89d111211643ff4d71913a222445288a3092e28d22b5c54700160da41e183c909060ff415283890ad6052a6b7c8f30cc221846b6c49710cd35ae172801e9ad30f442d345d38b5217442e98d0798ae341a6b3c10d020e0aba6b2c217064d358e083804301053586469848f115d0c2e04d89d300250c26184830b11dd060e0c1860b0ac127e629489f89abf1dd43b94d5d803e0b9c174450d82c614326adc6210d1135662c28af182ca251a04fc09f15e11e4e4fa85b10f25355e6058b0497072e0c14d4d55890e2c9a3e7c057108e1f3c4384d5385920cc249cc3fb022224e26a8c6f90d8533ce67982a694b308ac52c4d4f85722ecc3a087d912bd07ae0d481a703d608c26a6c6270d112efe00d80dd177d301e06f80e7177f102c28f41db87da0e120eac16b04b104d609a820103aa076a4c2c9850a250ba6032825685cf0ba417346f585920814197824717f6066c0edc18b0dea057a067c3030ab614ac06740cb85921d0c3ee87eb17d6)) (q (ReplayFast.packedGroup 6 0x1fdc3fc897310193b5644a80fd112d3b4e45280fd114d17462e88ec29da305dc0a38ec09d9f084c1544ecd846a1b42765c877099a21ea764c2d91a71381674f802f0c363812763c85512e621aa762c84912e6217a761c3a118b53b0668383a10b55341e683801e9d7f11dc6f74ebd85021b6a289c7630a253aee62d8a5d07420b6260cc3051831144e4778407022e144a75ccc571a710f661ec855e9ad7144428780f10d961d84203835d077214ea171cd3905c635aa75bcb010ce1322e2e582cb0cc52d061d083d285a30b4464542d58d820b545a088ee996707946594c19991a30625ebc35d0b9214ea1f0c3e117ad1e6e3cd87d919353ad675a817312322a0275ac1f10baa05ac58083a103953ace01584e314853ac63d787ec9d5f128424f86be94b30ae452c45058a8a1412756c2bf046a0a622a1c543016d3aae33d86771a6217f47234ea990be3a9e47988309d4b39f44424a7794ee289273ece7d10e93a8e11988309d431ce40b989189abb316c0e4814b074a16a410c86369873269c33c42838506357225fcc39097d2ebe30d8bae9bcb12946f24e9f874a18642d34cdd803a33722a3c2a9055a084c0e6437183e20bd205bc413016e0f342a383709d3b0c345b2408f9602023a6c9c81b1142228c0c28d929d3711e451745478a8e104c05b83cd083e089a74ccc571c853a5e6fa89a89d2b061440c4e939b262202748c71b19893a3e26688a28e53235441588db10e621746d987291495363e41388d1030a363a746ca2510bd3a2e41388dd11922164420880b02b209fc1884e898cc22212743c66b11093a163f58e838e4e3a06424881710fe292c42f4e7f92121f7205bc41f016d39f624b887a9cf7225445289e1101539e643b8e7788aa1fea73ac6770c0e39c26fdcdfb0ced39ce33d8e7112ce34c2738c9a110d939be45189e1101139b62db88809ccb0a8c2d54e519bea19da6d1c30310d935f605982ae94d7259c2fb8a6a96070fdc1fd857485e3368c14fc191005d02de20980b706d9080e58188d4816f104c21080b71b86397c2098547044e0f2400d84191cd20e246e1858d0b16108405b82f10aee0a7c34b868b0ca6195434a8a8d110220c40378013040602cc08784831b2e130444388831606259c667ce510fd5080e096830b110e37d458185291ca21fac66786771a6213046be8da302fa080c3d382330d912c0e4688e4716050a7e2098547044e0f2400e801b083239a41c48dc30b1a162c05b82f1053e0d5c2bb8a8d1cda3992735c2331769399625e8419082639c47278887110a37d44408e6b1cca02cc15482af056206b47374e659ce60ac420984191c9e221473288871bea39ac73a847f11060abc0d687a89ceb35f46d18e5102fa1f745158a7b09d539ce1548a6d08fe35f46d14e7193b237c46d18a6d0d3a0bd2736c41308320d5c3478e4f0d220bd415382a9035a11fc34485f3110a2204418858b1cd639b4737c8830f5316cc3d48a7a9bb322446ec88d09cdb0b2442f4e6b9a5e14a44688dd911a539a62c1836c9ccf1f6c4854e47860621aa045c0750115382672488949b230b2453d4c7191ae21b463888249aeb072415742f188260bc26b8c869060635d2178c9bd05e1196632c8465149d023e12d808f04a90bc6178836c9677360c6d08b3b0a761acc3cd87df0f7635c441488d311ba236443885f514a935c64ea866b1a3f21ec24b88929677360c6d088c5119623244108869118e35e42fa822b1676391a67ac47f055d2ca6448881910c233ac44949d98166138c24142f1816e0a7c17884210e720d5c29a85470b16160c2c682270daa006c1e48e4305622ca467a8e5f0832393c4428d71110a221c6fa89d90652277c4d28dca99eb347c48e8cf51cce052a67ac2a3038638246c88cf49ccf06540a48ab9055e11fc3444e6591a222444678dd99c3228d268fc4211cbd2ca621087391cbe10641c4868f097a37c415886d51652138c4ec817d1b462472594c6d505621a3c2108483054627640be8dd893b315dc7318df51102276433c8d311a3e0c0c53d8b290fba1dec10149d98fd61fa43bd87d9110a276453d88d09cc7238446a88df105621cc46d8dbf1cc317d452c4da39b4600ba72fcc5b001936e62d38e170c6d0bc61e182f118ae151c15382a91b9e02d447181bd1b7102de20980b69cbb0ac433144fd805a13f272dc5fd18cd39166e488e0867703f444140b786da104c19d858d0b06162c7228577137a1a5c05b86710562396c4248df511ee1fac3f886b71ca223444118b9b10d5394672888829cb7217446a88df10561ed44394e59940e285272bc7d91c710cee209833a9b93217446a88df105628b4439433b8b06162c2a38e45044e26f405b801b137a151c72b8dc91b8616340098547050a395412c8419084201b43298285067600f408780989caf006c6d58e551b93162c2c1858d1b9139562108e429c8b1a2c7224e53918a208c43587c9107939463bd8e4d910236cc40b4e45882639141b64e478f761902668c22b19a1391634883570d1e151c1138419084239147238e4d1c9f2c3443b4e4d9c9a10a443a4e4d8ed61f7471d88849c9738644484d519aa2229a6ebcdd710e1391e72388749c93237424b88be9c3338644694e478d1e21ec24b88849c8b006c72186911b55390e12d8255051601b2676cced12e5) (ReplayFast.packedGroup 6 0x88c5654c81883e251a0e5c5cf0a9615346e1817302d6072a609c4971ee225cc3ee8f6f0ed6173c6408c1293632d143f4416f8b9e152c2a68dc302de05940e5442d80ae09f421689b117bd3a064248f7d10ea339443d8e4f0252217c24b89730fba1dac3938c1306ae153c0b88e809efb3df44244f7f8a522e127bec87519ca04a4727887b092e38ec3ee876b18260d5c2a7814d10be38ec3ee871b106237544fb4f7b8da63de629488809e0f1c9c36985291e0d3dde0b589469eeb370c70bce17185a16aa7b9c4531ee3125c431887318fe26b27b7c239181b1f743eb8961181a236c7b6c5290da536ee6dd86889ed709c440a4f69820604ba7b3c2f90ff12ece70d88610ffa09dc446888910c21ff45d98f638e462552672cce511093d6e11c826f1eb53396672887c9e571c9c11c85ed0da60a645d181d7031233fa672c87f1ec633943478f2a9ecb0ae411a838e92ab08e413b89549ec71a646724f6184de09cc3fc405d9772017414d4f25911e20cc44a87d310313396442887d10f6339443a887f0a42220c2df8f25109133963468ce49ebf223c49d88929db7230445c88bb1db6230a672cce510fd3d2e46a88a10ad6114c786844116be2b5a672cf4b19c93b5676a888e9ebb1b4c0654f5b81961c9c4eb438f84fa015c1c780ca9eb3117c32d4f4f9c963d3a0d7c1af0d9d00fe01f80d700d93d5e22f8f558522196a7a5c4191e9524be49782569e971a6c7a54f51906a210c7a8882e9ea72e1471d4f51899a33b2675c8b91186207c4338ceb11793d3e42a88d311aa15ac676886a9e9b2cf44d14f4b9092221478d88869e93277c4434129882604a272dc84d111222744318b230ffd04a6094868b1cb53d1e44f883510c6206c3c988a29e8b20ec2d8883e9e8720ec4088a55105d396e09486950252396c20c87298b1a365434b858b0b1a150c2bb8f4311061ca45abcdf511023a0c3f58e7311ee2d5a7a1c5d51e5d3cfe47b82b30d613cd643d884910622d343fd8b2310bd2bee2fe88310a4221247658afa9cb704a42bb86951cb6106443f8f2990fa221c4248ef98bfa148472788f70fd61ddc3bd855f0ac23b2c43b8ef908853c9e5a08eb69cb704a4700c6931105352e3f5879d129d32662d88c9898c722e4461881f1cb6219a61ecd4b0c8d281611c818504ea27b2094c87f08263cfc34781288f731ee47934129910a380479a8f3f025216345028c3d18c621223cbc7971889318e3488f2918c6125c5068f419d061f7261ec69118793cfe70081291e6a20c42c688490376221a79ec23510913cd6442887d1e7a3cd4094884919d216fc2908691170a3b8a79ece011105375e6eb885a9e771f743c44e339c66237a79cc8dd0bfa238279bc8c90bfa233279ace0119c93cce1e885f099cb221419d88868253104c0944a2d9bea17d446d4129910a04a434781291c0233942c68a050d22212440b8a2d10bd3ca640f8a2d10cd318e794884a940b21644138e090d2221bc52587250fb225ca094c12919ca16342bb8887110214a46314129883222147008ce51e66221c2a18f2f1696220c2fe85d91bca16bc2bb88490e16281442f83ff02522e72185c28b08ca0194093830a9e6733947008887110617f42a18f2f0b5e3cc67658e7d19f93cbe2a88f2d82d62472672c88510fa33943478e011e57220c07e88869a4334843304f27903229644304ce599ca2212791c8a5112a1e1445f4ce59e4638044248f2710fa1484348888319ca2bce2df8c7b15e61f72793cf2711992f8613a822b0e861ef43ee89cf14aa191c5f08b550c020b3455f4ce584723392794c895103228b44304f278a42237c44c88c30b7e3c9611c8f0c9e47380419dc33b10f93c8646488c7117235e444f8a7594ea3302700c87f0d1a221c44284130d32380278fc4a900dd3c760a2800c9e37217c73e8ecb19d938067008419109218e443d887510ee3b2c59e8aaa9c03162c43e4c0d9c02181c6064f198fba198a78bc30d1095318e40b88811092318c58c4f159152181c4514f139102181c4434d8d9b1a233223bc8930c0e22620dfc91908ee17740df4f1185f22c8a787c42b045b01641164d6988ee35a43e84f0d892e33825c1c239057231ec17c8b8298372144425882d108e306c3fb4f0b91a23c264378a4b104d3c1e467886d14962092782c8a312562022781c8bd023a20226ddc02b1b75255617c892a83f30cbc19881f901da2552780c83b0a4220f277fc02b005218ca480c5c512013bf60b5800c955f14a45574a07940e327a77dc3a50fa13be61bc82f386ee24ca0f3c91303ce0bca77bc103021a026266dcdd30cc2199466d85bf057221ba6b4c3a11ad13bd64488e191d8d3bce2d48c2d0aa124c6267893097770ae43ec873118f60a642d78bba9de3222444e8d29114d3bbe2b182610da1347e68f88d89dd321a445c889f1dd22012776c86918f6214a775cdf91c5e35e468f85b718f6218469488669dd304744a94ee7863a3b96560800c9dc737543314ee1838216a2762c8851d4a3b123d3c5110f4d3b7e4538d5110c625cc4264edd9d8a22123d3c86712e621420fdc7a70f7e180464f81fb0c812b563798442845b0144116437b95aa0dea6fec521129e08b429d4afb95ce2bea5abcb571bf93b6e07e88be9db307240a54e3d91ba21c471e885a81bb037406f82569daf)))) (q (q (q (ReplayFast.packedGroup 6 0x224a6e4c6d10fae3b126e3c65d1aa222a467688629b672c8c43d46f98d7e1b0c35186f900a20924126827b02bd126602c84990855367e1868f2a871f0b241c74be18b7e2f8268ac4531a2905462bd815098a30b046284d598ce6367a139c23304e528b62be8db28d9b18e451643e987d21b3256ac45315a92f862bf8be09a8319cc739479784de1e5a5bec37916f92b2e2298aca83f715e40fd4cf1839235025dfc0e5177d1da624c8768892b114c24a4ce7801635620c1c529030533962438ce697bf08d45ef49d78466275a626c6291dcd28b62a98a2c98670a5474e4bb786563df21f0c3b107c1112e1fb844a8ddb03fc376434d869a30ca5abc1f518992c8e11a8497170a283257dc5d50a992b2e02c849916c52aa62678a67822e144239bc3050c2219fa09ac4cd14bd04a62e78e9e824f2c8c3fd4023824e1a5420c887f19ca049c011813502521914441884910fa335477c46db95f621f2322c5d50a963dd42a6429b8baa3ad42a64135976e221a011c419176e1b6c672812900460a2c4438df5026a215447b82390fd20a6c283c0e312390a6e6c18780826b04d40948127176e339434b86950046221c640817116ad04d60938ce5176e1a546e388828047049c34a869719ca2edc2348ce9053619146728469176e049c34b8695053637d46788e9d11ee14d43f587e90e361c9c398850710d620f41598023188a27dc09a8aa88a0f049c34b8695176e11a4672829b1bea23dc3f58ce91ef50a6e67488a91132235442e88db10e6230c6c088df16ca2114294826f0566279c76686510996133c3b3873f0e6e2ec44e5829b0a0e2b2a36dc419024e1a546728bb70db63c2442e46db976e372409386950d2e339474e8e2d1b3e1fac3f887770d6e396c78a8863113a1ffc53386db1a8e0ac440d8f2982e235ea78acbb719ca049c34a86971d3a38b46cf87eb0e4e3a043bb87270d2a1a5c3fd895500ea2dcc4334e5b9ae6229440584eb0ee538b645488d5101e236c43985291c59372620c81270d2a2edc6c1869719ca396c6e48f099ae6214442688590fee215c2668a65198137266728bb7024e1a5c6c18e5b1bea372236dc863113a1ffc13b86da9d03222443089550ff9396e454885d101e21cc716c23914622552322c85510a219144264dc995ea23da6e3cf290af221f267fc1730a9933c66fa8d8319d22b6c47b4b4d969a19e2672c693024d2ede345812694cf396c41a4a2994ce222250dc8830afa205a110ca4b103d049e20c81270d3a08824e2c3c70a950886442822110ed09ae2be881e844321244e2812919ca088443a826b0f6a22ea135c12919ca049c1108875138a286c1358085065617f447b87eb0fd21fbc3bb87d90f2228a443d40e382d6038a514c2c1092e114c266890315a909ae6b9826b10aa214442c87f7099a17f4532867684d735cc13588bb0ad638ac4ac89ac84d735cc50d85fd11ee08e43f587770e4e1b4c3da8803061a01d4222855d04d5286e3da88be938b049c4b5c691110d183e11a8a0d18fe1f746cf860f0ed61b4c5db8b810a5614b4352427380ae09cc4b549b18c0e2d143f486788f6b114c24b84cd18fe38544ef464590ae133457e42218d36049e093888482df05bc7c1412799ca3a04093868f0d3204a41108855108e217442c85fd060619e43f587270ef60af440985658afa10fe0c28275143627ba110c12919ca3a04093868f0d32140c3da886b10de21844318873094608e447b87eb0fda1c9c3bd86d30f7e14ac29682bd102a15f40c28cff0aca01e403b843f06f223c43528c7f04421d8c24f86448f6b04a46728e81024e1a3c34c87b5057a391418689b111a2208c11c8cbf0e821cfc5dd8961145126c618682390842107c4d8870b0b5e3bf42a649b18be617f45dd87251e111ed67c287b51bea288438587eb0b5e08e44be8f068f6b236c71682391efd0af60b8828901c5049e7c38f891d02339467489b1024e2154423885d105a0c0c6e4412788d23754093886b10de2184417887309460c3447b89c50fd61fa4250849f0fb21cc43ed8cb90d7e1b9c3848f2a824f37540948127057a229441a88a90bfa0be4137870b019616bc38d854d085b05344fb41279baa33a4448883d11aa3d9470181bb04de201c7ad80cb08ca0a44038871b13ee09240a680490a9a02540938b4a857b37546748503025211a415e842d108221142fe87b514421c2c71f88110fd616bc2e285c709421b4c2a6841f0d7e14ac296816519e20032216c4690a060af46ea8ce9025210b46e382fd1b9309bc06587270da6033c6224dc79b923d5440742bd9baa22644198e1b112a17f44e2826f01961c2c1df871b0b8e0af24d8cce91f1226c442a884710ba20b442b830304de3db24d8cce91f0e3e246e3886b10e6128c43689b111ed371e7c38f891b8e3a047c28f6f114a22a478a8f7111453dbe0948f6f1eab11947aa4f8591aa233c4688df51ee316cc3854dc79b8e39127b7cf711f0a3dba7c4c68f1d013e1e34c8e809f0b20f446a8f65100d3e0e2e7854b0a9a3e066e18bca9ee33df47b84f6585fa3d927becf6104ee1fd27b8cce91ee2212c42e882d190a1fda7b8cdd51ede0be47b889550e4a1c645a289c9107d3dc63fa880f10123db67b680ca9edf22644198e1b0ffa01d47ad4acb96c60cbc0288aca9d033a044424acb814e) (ReplayFast.packedGroup 6 0x18ba4a5c8c9118e2a844a58aae96ef16fc2bc8dfc845b08b44fb4a1384662e12289ccdd1e650c16349830487cf33e451243058d1a18e4182883d106a20cc41c882f1076210c7a68844860b0c1444243dd84de1c9c3bb8be9188a099470e8440860b21dc509868d110e21f431c8b77117621ac7258453144a1f743eb876b07ba25841f38b81130e0c142894b778c722b7443d4af58cf619dc17b85f315812bce119830304de3d7256ec497154f2cf44ef8987099a114c5be852104662f6c36986d10aaa0c4c3c787991ad5284e34688871122223c2908889111a21841198adb13451a9e44c8d811186125c5b1876b0e3635fc11682468a2713342298497144a1f743f0876b0f222b4c66486a70a25248e1d381c900191ad6444888d10c2225c44c89a3134a28922e5ced3113d138676a88988047212441885cb0d2a1ad401184e109be130434c8e370fd21f64441888510be0ae463d8a7b0b5e22047978dc31b711ed62c6897c8e5316344b146b58046138444345cb8d6a21ac2e5869511a5172e44888c50046138446a84e3098233b4677849f094216bc2df85b70b961afc46888cf1c0a107c0068031174a1ca235ac6950046138443a84c108d21ad4327852110d2232c46682b919da33bc17e8bc3093e12843f587e90fb21cc45dc86bf0dce1c246cf46b58046138426086990d691b6670688688d6b2e5c36d887311c22bcc466460f892e25943ec8c7d1991069e0b880e3032f06ac0d3820d032d072e2d885f50d661ebc0fd8b770c1d03ce02e802309821b6435a864f0d2e20c407988bb1122228470c88d308a61a4446a81cb12ca1f6429b8cc9194e23141ab85af1e5d072e3f48a1281e71b6434b88850db21ad40e5869100462a9c34b84fd0a52130473987b5115222946a888a30bfa33f42d780f31b723bcc47585a9074230b411347b590ea21ec0118aa709fa221c44185fd11021ed479885430b5e3bca0e5c05d0db21ad441885290a4221f42c581cb11011ad635a887e8e53215457a8a128d6b212434b88850d22008c26086b511521b6e11c8adc8d6b21d4348887b04721bbc36886d30d6a1f5c68a88868db3008c260805d08d21b6c39488bb1122228442a886b107a114c49188d10db223547a78bc30fd61fa43f787f10e4e1ddc39887910d6e2dcc220849518860d1c03b8a05118a30c44118d3d17361aa415a86c2940b149c5d286a90d7e1bac15a8ba30bd91b6626084f109e600bc0fb868b1176114c4358e1911a63b1c3ee87e10ed61ddc3c8842b0886310c554850f0a2200cc200811d0db1248e349868d1e9d1ca642486db0a5214843278023098201745028e271246304c43e87290536236c6fd87eb18623c1a609c023154e130443a8c131b8e21cc78d88709b8f14a43278c331b8e230c45e88c117862eec3f449239066248c780883f0e521912713c68b0046130443b887510be21ec6e3c885076f114c296852b0a420ae424b86650fba1f843b587770f22332421584430a1e00cc1db8ae8940b008c260868d1c4e1a4c43a8a051827371c4534a058a423a742c58a0510ce3dcc4384a058a423a742c585290c9e3a7c4be8c131186281440f4c139866162c2298c1311c220a45e18b7d04ea28643f54e9f8b5e173c46c8cef11b53a7646588cd10d222e424b8cec9c4f20cc34989228db71b6c4244e03945a20526e4c05f001930c6144802309fa1ca40b880e3032e068c6188254972f237c57a8eaa8db72e5c36d8022972f1a2c5cb4a0f8ee61cac4aa492f92ca1f64507892e9b67114c24b89730fba1f843b587770da61e44664842b067e090411f8c430a221a8c08e86d700b535b655488f0972f08e46e449ff823a2e5a36dc4c104721b6a491c8451072210c24b8f508fcf31ec6b686608df315e452a87a113dd183e5e08923072d0176011860f0fce017442441d7859223cc6468a250fb60efc37c405d8d3a1a5402e416f919a175446d405d8c9e138426f84e30a061304234805d02de00bc46a886b11a607dc7018ced19de19ec24f84a10fd21f643988bb91d5a1b1c38881d682df130427084df04861484294816f110e06ec43e858d110a38dc3f487d904863b8c2d7854b1b8636e4440416f90fa162c0b7888093cf146c01e40cf819e2eaa3f3c8490046183c27084c10d3a08d436dc7810fd2217c5e1888680bb08d44308899112e0acc67682fd19de2f0c1df87e90fb21cc402e460f8046279c43f864f0982090c29085291b661b6c34b860f109a212c428885d10a6215c7178aeb0cee17f43f388588c1f36cc36d869b0982183c45488a5114e17f44ff8e268c1f36cc36d85210d36090c00a887510fa1634442887b1c9e183a606c5fd1105183e44384970c1d1b6e36d88488fcf162c0b746db9b6613f429485210982090c6068aa7002a1b6c6e3889f1146229c2c685d515f630b42d446db9b66090c60680150a5214843f386db0b1a191444046db919a1b6c46447e790ea13043f34c0d9b6614a4290864f0d26090c43a80150b1e3a740b78c0d11b22fdc45e4e9d91963c6c4664db38d221a2c6d94e738a4221f26d9c8750982212443b87e7910a148443d824308a6125c71d87e70fba1dac3bb8adf0881279e43f89e7109221d434b8db31109279e424802310ea130443b885f10f608d417c826f13cd2bb613789f70492054c5764e2d8bea)) (q (ReplayFast.packedGroup 6 0x22c28b404f8af2114c442885f11021e6c2fa878d1552013a30cc23d0d51184e0948359123a04a41038d8301e600941708d450ba6186439c86130b5e235443988df10561b3437c4619800e12bc48c81671c85184e094891d004a03cc1708d450c26081c2e980071b061ce42d783251c8605340a38c5d05ee1ab43f5879d0c310c1618288d48d5b13342e8463d98ce205a31dc861111e225444c88931932206230dcdf50cf1186629e88830af221fa309c8bb18c622fa2e9c8c511922334410857d1ae117466fa867e840f03cc0128207123a13860e484e10ba6186401780b3055a174462b451591a621c446588e118ce20a2270c61b038e174a103c2070dbe03ca1acc885110e0cee19d887e86531384448420781e60094094891d0d3e072400382e118ba351415680af11f6390c6f68ed08253081c34680f3004a081c36f8129030e108448e816b079e15dc2a18e4f0aa216bc43a863b04da0a2c3088e430a2a22fc49b832906b1145628a88848c23006c3084515892e0ac462b86130cd60ebc3ee87e10fc61ddc3c886b710be1fec554811d00aa145419a8c3b110518ee0b581d504aa0124158861390f6277444243cf8a9a153c1e78e990c2300642f7435991760d64433447b8f0a234a1acce930ef61ef444189e3102d0af60b58ed8840f03cc012820706b2162c15e43ab892e284215ec559057a002c0b589490036039c16f80af1a0e0aa40e1832700560eac6cc42bd8ab20af423d4559803205cc4a4447b98ae007c0578546857b178415e43e7925e1fa215ec2bd0a950d66079802502521a7a182c87311c2237c46d882b1b7e1b342be8a2d0f42278a103c025040e162c2e78f2d0a990af61b18a8c840f0094079816f123907fe1458180830f163415e418198ae316412b817300ca007a0b7c16b039235742ec85d71a0d04a6170868b01d604a433684af1d423952094c2e10e7225c42f285e7015e341c4bb899903860c9c088802b148503ae2ea8ea1016f154405b854c806311ec155402590ee21fc43d80f3004a06040b78875030e21c441780310d1a1b7c43785f510d900c622985f30a6a21cc26686110c0e128c5a9886d0b9e04a44998baf0b4e16a4307802f06ae1dd407589231992110401887670ab223c411b86d0830f03cc012818102de21d41f38673110a125c0c38779059208cc0ff83050996133c35687b70c2614a45c2866483ff07fc10482070f2d0c1611982c9092e114c18287770882156436943058fba19920c3c0f30be614d42fa8187107e0e9c49283a70d120c7c39b802e830f17fc300849708a617cc164823304de2b2c31d876b0e4e1ddc2298be9199208cc164849704de2d8c0288acb0d9e1d3418284c10d120bdc622818706b2171c6818c0b0f110c16229833f06c20ef4182463b859218043a1878f0fba1e2431e863b0b8e171419786bd0a1d0f9e43a80f3004a060447588870be60f9c37f8b7b0b9e169c2d4842112450f9e266849707cd23ae0798025030205bc2f98f3911c2162c6da8a8f1266173c475836882df17cc349868b02de237c6fa85d5126105be34585f30a6a17d42fe86cd02de24c62d385a91b8607040e4891e8303060442f4737874a1cda0c0c18110f5157e51781cc8aaf0b2458d4181830220c2179c2ff04460cca0c0c1810fba1fac7a4868b110a3a94512418190be20c443d887505e60604229823304de221c3bb8727099a2eac2ab844085e721ec43a818108a61dec1198a61110e133418183dc830320c434588851262009443a887b0ed633241ab81810aee0b244a5418188a61dac24b8b8119920b243bd895305e6157c29a8ae90302205a2afc3770686157a4a9c3570b1a252e38d89f7029a153a499c58b17a124c6418876910ea24c443d40cf846609bc0678af2926338044428497144a1f5c4b08f488ef31a3442047698d1a220a3a2c2330da516f640c827b1d2a08cc5d544dd8c821d1419a43058806126c28789fb0f110bce2e28403093618fc4c98788804b0c1401282f3107a20d44198839105e20ec7808841108a15e42298b7b099a1de42de878f188613722dec37706f21ddc3bd8b7312662532179c87d10be21dc43f887b10ea16f401282f3110e13342fe876909b90bce22985790a421ddc3bd895b110e2dcc39e82f3129916f61828882811704742298aa9157e0154045842a8a7701d4229879d0dc61ddc3bd853b12a6300c1f28c9f06b6013449840258d160c140798025107a20d44198839105e20ec421884101fa211436f883d108215e424b8453107e377c6208d27009d00961828025110a3b6c2de8e0b15ba125c462889f10d23cdc51289a513bd0096442830501e611a443a8b77113e21a445c8d791192114c16486df1542231c3c48a350fba00943c246df972e1b7a012c8c9118e36443ef87e10f5e1e4455480248dbf24d45ed802f074f0e9c05a8bf0804b1ddc4628d8312961b4c01284cb046e1b7a5bbc30510ea21fc44185bf16ee1f746b74b7790f621dc24b876b0f3a114c24c8b8116ed2f6e0598ba3884235d448d43a78c52071c62683a70b592e5e1d286270e6f250448e46df88822e4c47844dd8a42114c2bc877906f21e3c3de87eb092a1cdc26e86cb0dbe1afa56ec87f01fa2b7476945bd9db6235444c8d8110e6233446f8497059216fc2bc866b0fba1e743b585bd1e1e) (ReplayFast.packedGroup 6 0x4743d3460990b621c452588288c0f163c7ab46019d9e0ab22fcc2b10d5d174643e887f1e2618f22e4ca25106116ee33286631a3e16dc6bc45b99cea391c33d456b90ea11643fd45639e1621622aac28b1eb114fe74284a08a2b099457f8e0689b721444468867100620e415989c8894338545558e070cfd127e43082770ff912762c68289034d126e4308363106511ee46c884310e223743c98828884f16bc3378cf287cf09bc13a881087c319c41e98914872f3d14420436384de274219ec5d11c8e174452f8da2862b286c43f43138f4228b2166c54b0ce20d8c48a420783e205ea0fac1f302f5072e5008eaa8307083c0d4415183ea0bd2012c419004904a6181885e806300c46f74025804a21da079c9eb0cf101ee03d866480ab2dac5934025804a1a6c012869102a2009414280f305ae095c02481290d2e01541948edb08a6231446888d31c9616fc215898d194d0156094802502a21a5c1948edb08a60a1407982d704ae012436a814d04860cac14a8055092e10ac3b3876d0ed6258435987dd030618bc33085c909d61f7424b86650cc2114c5298d3a8307233479b89de82a300943488129004a1a5c76d8329110a221c24b845302a220f446288d1046616fc29b8ca70eea1e343f487dd0ed63d2a0a8c49702a22324553884082a3133424b85fd01fa277c41d823315d504a601280f302523cb436a4129804a1a6c0128691025104d61bb8ae8825304a4012869702a204d443a41519176234446a88cf11a6392c53a4135804a1a5c0948135107222fc46188bd118216cc294823313622bf43698ce1062a0c4c26d87dd093e12847334135910e114c29a8df5099a19dc3f587e90ed61f6444284971b96377c215824515d504a607986df10ea21fc01280f301160b6469c812900aa009407982f706320c5c09a88451186360446f882b005e125c1198271030a0f541318a190e4a1f744b287810cc20b443ed8b810a5614b4480413581e6009418b831905ee04a409a8d591072207c01787eb046609c41ea8a188117022c48e413580aa009419580f302a20bdc48e8ebb026a35d20a8c4cd092e114c6ac87eb0fd21fbc3b587770fb21e442158b73194e20c4441805900ae171c3794135815e2d2a094c88700aa21ec2c68453092e31fc60689de8117175c7614055804a1a5c4424025804a21da027c76b0da610a411e823b17c500960948207009e060c012888f0d1a2ca444c4025809e1a340c18129004a013c3498639040e11a419e805510d6231446a81cb119d015619e8d8319d6114c045828b059a125c1cb8f0d0cc21f743eb879d0ed625846648ad308560d6c01b81351056203c02a8150826b133409a8e70872f16dc55884cd167a39c219ec8e11b6a1452166c45310d223344658aa5075620120c1c129004a013c34982071b061a340c18891111a2184447889908ee224c44b84cd13be16dc06987eb0fd2126c24e879d0fb21eac3318c8b1ebe0ac43618d7b0e9a05341af853e830704a40278693040e060c43588c511aa233c46981cb9c9615ac2db8cfa830700940278693040e0a2409484690116219c45c88c3117a230418186070b6e19e44d887e9047a08ec3ec86610cc63234645849f05621b0c2108d450d520cf4006408b9b06114c04581cb059a125c786892f0cc21dd43c687e90fba1f7c3ce876b0f5e2b4c664842b06b6012401b8259029a14f40c1887311b62aa411d86a90eb60e5c49d86090c161b3a1cbc39707c2255a166c45310e223846bb88d9134636d45be8afd0fd61fa43b587770f562b4c220859d06ee0e5c38b875a8397114c04581cb156216dc24b84cd07ce39c20e5c45310e223846bb88d913462bf42dd85b90fd61fa43f787770f22110462183771a35060e651855513bd022e45c88cd1196363424b83e713bd013e09482071b06184c3458da1009e022c4488861111e225444986bd1031022e027820702520094309868b1b42360c2348183123a04cc04588bb10d62314467882311a6392c2298dd91a5215fc1ad8f0d0fbe1f8411e87bf0f221aa44f18aa90bf617e2045c1831b42360c21386cd0306109c6d08d8308a60b34136828b0396022a166cd83084e1ab422986d1059a0ac412a8257029a0124317879f08550b366c184270da215e423d866b00921f7412c879d18ed060e6d08d831192234443788bf11ba382446b882708a628e42bd81850fba1f84786877b0f2208f411d81831ada158a0e5c6d10af21ab416685f5142a28d469087dd0fbe1f841ad84010ef6072c3c88aa91c050b362bc886d1012209416582cd14221be45f084cb099e18043ce88ef17ae1b02368c87111b220a435ec5f50df1109e45c88211196231c51684971cb1022e04588bb10d6233c41188d31c96201c50a822b18161f0a045cda10d7a11ec6c185791676109c1ad86cd0af2022c33587dd0fbe1f843f187770ef61e4435b895b0da2380c55481ca8da321b47818c70811723642fa808a8d7b231443488211196231c2be8e6088f7360c26e847b0d7a1b3643389370df2207a35ec4530d5a10ac3b3876b12a21f7433588d9145a20a2356cd1f092e17d443886f9105111ee23d88ba8a773c8c46e44dd91721e14465404f90ea21ec01282070252184c345887d1d4a220c43f8289009d022e229857910e2203413b811d09ba14ec11182290f1e))) (q (q (ReplayFast.packedGroup 6 0x387c48fc625005d07d63cd81f48fab2dbc46142e3860603ca0fac02305c610843ea80eb081a107c1c2836d001a246431a82f500ba388c24083e118ba07d248cc5751c3e05246be41c1838223c644084af910e12b62fb88828383217c43d88811c9e221c4418f47134623c459287ea806312b448a8919095e23ec0e0803092232184431886710e620bc3fc84cd13c124062758e7b108123c644f88cd154a287c40242e385c6176c1d086711cca120a2eec5dd0ce11f563ea802291d716c444047d58842107c3d347b78ae231e42b647a7870a24f400640eb883203ac34f43cf8b063bf41e747a5870a1e7c4a340eb8046160c07586cd8d9a0b323c2c3f507e215b2366c421083e3c7464042cd8ade0fe42b840eb8046160c366879b059a03ac3c2479b9d362462166c4210f3602bc4b8854d0a960b346db879f9e3a15c23cdc48314860f0c4e247858baa2bec7c0854a8047009434780228ef30c6401740238832008a3a6c0fd18ce209a2cfc5290b3d1bce2be89e28dbf234c47088dd10e220a446c8e970f4a28b236cc8e11196237443888291932236232fc8d511be21cc422882b059208ac0c287968c7b234c4708871108620a479c83e70466172e0c280f28b93138c08186de8a8722644548873108a203c16482728a3b08cc56d451990c6300c3fc44a98c220542253c5fd01e511d662b82a116ae0f1c24140b585520a9c05780b51966390a117ca630cf507b611781e303da0a9a204c0750ff10bd602e82ae821f22a425488448047009434c80228117002c590405d8842070c48d4023804a022c02e869d0045022e012869d004a022c27184df0982043c2428475094e00bc442888703960ac4300410f804a022c26f84e30982043c28c88870a8600bc1948da1110a0e2419e851d08121fac15887770c02300c05780b505ea390c14584650cb6146c2c881a10079150e34a80248a33022c260810f004a1a541948885110e150c1c48eab0fd61ddc60182f505161194271841f06da146428d865b007a16440d08d7b18b20ac45a085af0811150e75587eb0fd21f6441882330da639cc43588c511ea2342254c273101d102675587e90fb2198c442410f804a1a5404584e3098212a4008840910ea221c6fa8e510fd61ddc3bd810f093a0c546c78d931cee3934715410f910e39443f487d9110a21d4087851d1a1a197c73d8a7b1cdd147672884bd8fd21f6475444a9804a1a5404584e30982119425486d100260c544438885067a363c42f84bd0516279a25ec7e90fb220c46c88bef104912a6012808b09c6102620f842108fe11f4006894117e635d21cec39d1222152a045c0250d3a022a1c4c5cb11410bd6403880b01fa20120b4c3190c79043e44283890c3634c46d186f31429022e08780250d2a022c44284091b42221c3798daf056205a417a891d10be35142e84409910a107c210800d039210245f983270b5a33c424086008813108420f8d751582297424085f30562397c2d788870cc61f5c4b0867902d3391c698830302d105be36c886a82d303f4434408b821e00940458de502de0c9c48e81691b490e263f487d910be1724442416f804a022c74d8de48117009434a808b021e05bc17b891d064e36940b58165110e37d444282f50cf237343f585b30e4e233c43680cf107d0bd66fa86790fd21f6442f8ea7110905be20f83890842022c25e810f004a1a54006816f015e120417a82a7037a070c00f802f081237c217ac41f056212a417a837102a2007411344a9830e05ac18a8c810a8615442d78e63110a1bcc331416f890628bc1578dc30386051c0178551073617ba045c025011612a46f28b4b1d7d022e210841f011602bc2408b4b1cbd022e012808b083e0da408786950906147417b8d6517e605bc48e451d9aea3ae451782af0b4a247a1cec54f03e6152a087c0250d2a02cc08788850a3a2a846c188871bea1bcc6d786610562121421089d91d660e7400d800d05520ab40a382f71c861cde33c87eb0dff3a8c36946f38fae258474b885e8dbf02cc36f89d88a3b043c01580290c6e009434a8bdb1ad2107c05984211b322a344918cf10559048e081802b1b32288c28f407b846609bc03d410f804a1a54059810f02461cdc28e82f70206221c42f8df50cf21fa43ec88850dfe366475986f307822e7228ec0b308420204089851d13b23acc6e1839d078e003415781470aa11cde0128695005600a431b80b3083e1b340ca8bdb05ee2a340b7c85f110e07240b785a9055a052c2d782b1029a221433187dd0fae1c6c4b0867913ee2dea366c41f0b1a251c0b28a8c8247009434a810f01661b344438df502460bdc081885f0cf21fa43ec88850dfe1b7c6cc46ff890a12a46f28a250cca10840368831056205cc12d41238166108404081130246107c1578a2f001a379400f814713b20f1c54446f3816627647598dc313891b3601580290c6e022c366812316963b8400f410f8056009423281250d9a1b44009810f1dee04341458093177e1084037410f804a119409280b3022628bc6f2810f0dbf147c1e08eb28da30a444e946cd805600a431b808b0816147c2548de516963b8235ec7d51c211abe41e8845108633dc41d46ad803600642f8467f8ef627ba23bc47711210f461e885ee8c7b0c5c01746139dea234a110c8510442219a305c4971dae) (ReplayFast.packedGroup 6 0x17cc2b48123029611d416e8ed083db008c0188695123a07d40e48419021e0c6405982ad056208942f981ed045a11d47618c56845b008c087800b000e048a037c06f108a09cc41d406f845a09cc46f887300de20aa139c6790fd237343ec85bf0cc508b643488cd07de2082091c103021a0bdc01187a7002608b423281231e3e024a116c8850a8619e43f48dcd0fb2198c2df888f113e20ec139880483db008c20c81ec844b1064005821f870a15b20facbdb123d01be2df8b908063008c0378587006224744df81f500561a6c19341f5845a008c0378587123a002c349803105ee043c18c80b3083207d41c282430266161c14a856d127a15c42f9814502920ab41588c5705be0ebc4a4821f1132230c6c0887311b620ac47088cd1562125c13a86630a4634fc3ee87e3009e1adc38681d3065d087e33c87eb0fd21fbc3f887770fb21e4435b85bb1aee23044538897105221c4372866f1886110413a832f00ee087c11282d50d7e0dd435141f5923a00c403786930046161c0878319083202cc116800b0a1607d4156466f8cde225a285ca9d1486138600d8a9a845b247403786930046161c01882f709c2185c59781c9156a0e942b783730b5202bc087817d031a16bc2e782ad06320ac420c822d1132230c439884511c223341f38233092e1a9c79d422d8e6e1ad41168451131e09b43378661045e1f743f187270d6e1cac266850b0662218a337c8c108a6229a116c66f0cc208bc3ee8aa50ed61c6c393842b08521cac2668835045a218a337c66f114d1cde6a887371182225c229866e8e6f198c11787dd0e4e1334395c867188a20e2337cd77108621c4220872b18890fbe5f7867880df01bc01882f70046247400589010f4a10641d287370b0639a42f484bf0cde1b540b38145028e0ab4683848108f20fba39bc023074a106416681450daa3204337c8870cde22147048d1f1e42148c2fb8736874b0e9448749118a4617dc213466f9b4219ba487c6231281240634b87a5806201bc256c02d00560c9a172c4ad110101be037802305ca160c018891d0016001c17b87a50b3a3684443888508320e1470f85750166052415682b11d9608ba3d2c02305ca160c2c4891d0016001c01881c9083224c405982ad19e215a40a581f102f611d476042e5806201bc17244b790e62c7c41542e58046043c18c869e83db002c00387a4821f1edc4c089450add01be01882f70046108448e800b083207b42ce84b70b12160c00983851c3e15d418c80b3021a040c0be8149055a18ec15882e505c201bc3298093110224444808aa312a6043a2cec21b0c6912de0118031123a106400581ed0a25109e2ce8eb10cf107b669181bf039219c448782ac8063106401886930842008c2c38427005a1874166856d06fe0034560818d029229b415780af0d360ac41b9858703da12dc2d785e3110e393c36685bb0fae25843cd887b0fab328c43b479b911222344d188608f2f393c752842a8d9b35dc46088a710e2323c22044dd89ba227a213c0230b0e247400589bf005e02cc1e8c2af03eb0524098c3850ae10206040813081d70d4400640318832008c0758697084207d421383d1006212fc23c82a8897f1e5c44343d1805a33742c182cd0d9a0f442a6854b028a0f340e684be8d9b188c5608af706fe0032289c38505e9109e213802301d61a5c21081f519ba0f442898da1090a19be44388850d9a1982289c5830a9a152c17a834b079a003416c8a7e884f07d401180eb0d2e109c2898932884f24cc2eb8ec883eb03ac011842103ea252c20f800d084e19bc24180af0d2e17a4443836d0f2e29b415381bd003e0fbe1e983ef07da15d23cbc885056216ec366c7d712c221dc43d888319822202337c02d07ea1e141cd83f10b120b6462f8574884f008c2c186cc83eb03ac34b81f5084e17a420f8421081a0e1402e442780460f8620f84210b061e920fac42100462f6c48f891a81d7106407541db976e0b8a0e0c83f10da235c6d1882504561e5a075c1f501d6008c0e0848500621e6c6d08887126e2212018ca950062144a0e0c1f501d6008c210894b083e00341b681c10bd20f8421381db07e20f4c62b866e884f221c44285e91b42008c49e89b7016a0ac462b85bb07360f4c3ef87d707fe1efc4b08d4109d618fc3ea85f71d1d0f86075802303ea252c44388851e4236841f08b79046635bc3ee8b590da50f866d08f311109070601181f512961084075800d06da109c0ed83f107c2120c0e082e10cdf351405a41c180560c940968a6f0cde162400986530caa026c75181c092af08cc41d466f859a19bc5364427884200340758023127a109c17080b4884f07d401584210046252c006808312ae24f400980eb06da256c2f983f507de120c1f080af14de16bc0968653012622040e0864f084e1eb43d587770f76396c1198f4292b707d401584210046252c006808312ae24f4009857502fa29b415882e5025a01bc3298093110224044888aa3110e254e2fb895292af008c21081f5001a03ac1b682cd0f0a15b453683ef0cde0f824a9c85f06063a8c079494b8842188c20f8ee4926f19843eb89611d96350235ac6b5106524ce5ed8c25005d0bd62b8856d043218d20fac1f50d3d0176011800d06da246431a82f500ba388c0578481054e0f4c4d5491f923e2b02498c3851247)) (q (ReplayFast.packedGroup 6 0x1b2443d88170d6e1e3c3de81b1045609d44e78c43157e191a3e1c9f510d11e96209887489e3104c01184ed0b06107c278418f8b12063a23ac47510a11e5e215888c821f00a4016810f1ab51cde2df88408e4720a42df88268dcb232445c88051042369c3e188688d9b3adc5808d3287770eec1da850e8d6b236429188ca8d6720fc4208a7b10851a9e0098090873b1e1451f854b0c220e7233ac8dd1052278c438466f9b421f643d5866f1b5e293449d8eec8cdf237446c8bc1119519ae38c87d91bf236b4465418f8c5a063a277c85f1736205a23aca4910cd0fee23a887b07f61f5c3f183a50e5e1adc6fb82c9153e13bc3fb44f39182229c414885b101a08ac4aa87230e3913c627884f30459196608d833086a30d442b6462f936e37e43ef87bf0f5e278c440893b104117263158dba88ff237423f886e8b7721c441488cb10b6210c1158159056608d44bf455f84f61fca2a1c2c900f514ee23186d08a331e84379450b8f3a18ba277c2c91aa63ab44ca811b026e00d40fc44dd8afe31920c1c02f18f2060a25fc7d91abd1296008849c88ff202c45f88a510b211ee7b18cd687f7374c70885bf07f50e9667487dd0fc61c6c35b83a51bed11e63ec8edc88eb11d44238bdf105d11d61fd8ce90fba1f8c38d86b718d637da1fdcee30f1220b21f7c2650e46354a1e7ce5310a90e961648246873718940c7422d870a1eda10ac947164205d400e836882cf146443040b38b5e152c6d040af8c4a16b2040c02300ba02bc01584f3063e02cc34886891ab61a3c345868d0be610840b3800b05520abc20c82b10a1606b40a3814905be020414587a7070a09642b880490aee160c1068893112e34fc447420d9b4214ec42f84dd0f2e1db43b586b30f7e1f7444089e3193620a20b3c0b3063e00a410640af80ba1a34057869100b902be02e8023015e13b42788123923a002c01783850c5a2ada057c12300ba008c1508421042a15dc2c4858300262474005802f1cd218ac1d2868b0d12194c32a8da10bd20bdc20c8083015e0c6406e8099149e051c15682b102ce221443488b91192231c41088051b4e29ec605871c81bb0374096416780460e9402e862b149e05340a2814702ce15d41568d0707da0fc415883d3110a121411688ed0cd50c666d080131b2e0c62057c2f71b42004c057812d01320c6644288831d4a0e6a150c31d1a1d08560118215005e0b340a28c8102460854017802300ba18ac2b683830d120bdc1668149028a063434583a50f0a0c641508483055a121415883cf0516096402488751b421e5c3b587dd1d0d0f3e6d083cf11090f466d3832e879f220c1cdc6610fc621ec42f88171b361fea150c0af0542390a18cc215005e008c02e862b0ada0e0c04182cd031a004c0a4868b0f0a048c18c83cf015e29bc1cd812d0cae02421e7c483153a0ab21cdc0af14de04b4049431988ce28ca10ac05d0046003410a810f1a1e00ba10ac62b06fe15b2091c68f00b90446393836280bb017434d8031042a02cc0888ba302450b765008676824700c410a8111016613bc014805d00460834015800b070a048a10ac03100460b7420f84210832085400683a509fd085623f8419083e008c26f821512390b7602e86970062008c16e8583083e108420c847f001a085458184df029212fc15642f183262c0a16ec03100460894017810f016a33d202ec031004601742c38225123a002c4df802f09de02cc08883d085ab19bc36642a3860621c2112c3f707f615b202ec03100460174210891d0016106423f8215005204446ba8635070a246210ac02f03860abc10d8385156d083e33285bf1b5108362af82ae83eb119436841c1841e08342b740b5842208542b7405d8062008c581802d0056247423f8c86806300c434c80310d3a0172037c8a9108a18c4407405d923a002c011803100ba07d4016802b0d2a07042c485831cd217a4112806f0546315c19380b485470e6c4cb427388f6232a0decf47114901be011803100ba00ac016891d044a1a540fa81c10b0617a40058e690b120c9c03781bd040e052c151848307e20fd42ba41bd854e0aa40de80af0902265c00f406f82fa01bc53642259bca0c9c74d41c1923a002c0038023006201740fa802d00561a54166878502fa06340a28149064e0abc536847903820f3c254854c838317a41b6806f132e315a037c2b11b4207b433187dd0e4e070433187d712c208940378129110d07d61d2891c80bb00c434c80310d3a0172091c00b000e00a418c86351231017620c891d0016048c011838500ba07d41788029016618d415681490ae907d60a2814705aa15d202ec419123a002c0118273070a048c01886950b0636842c480070562017417880290c6a24642ba82f702fa07b433187dd0e4e070462b8659094a17220e0c06f16f20704443405d8562106448e800b004609cc1c280310d2a048c2c185e91b4216242bb8007029a05140f885751bca17cc2ce805d07fe07b433187dd0fbe1f5c3ce87bf12c218fc46f8d3103e90b562ce82a684e7008c20c891d0016048c28941c1838217dc622886e83eb19e40fa822d98da22020f6c1ed11c1089644386751a8107d65a888cc83db21c418186d88247008c48e8007001610641c28923004600c448e81ed0832160c2c4869503ea0724005800701660c6415682b119e2) (ReplayFast.packedGroup 6 0x1ddc3f587b891b302146b9811d0a221e2c4b088d9134222a246cc0851ae6284235ac6990062161c34d8693110e21dc727887b0b0213344c387eb0fd21ddc3ec844106e62cbc77586b50db6216a42ec4cd133e261a3f3c5af0cc5187e15682a702122fca2f0c2f7054e16022efc7e9169916065b28c331c0d15665638ddb04d113f645688b50b6e22c216ac98b1135093e5ff88848383123c61c41318cf219dc06e84d510ed0376181886480631a64018816b166e17842ef85af0b0e038c145826d1292002c34d868d0c92342c0be8187128e01ac443825b1b9e0aec1588aad0fd61fa43f887270fb21adc23a866305a900c606e813107020374098834b0ede161c2a586491a16064c014817d0bc616bc2a786930d1a0dcc30f86990d361f9c4c7826d0516093c12984fd025e1564018864d110a06c465381c10fb9156672784b9110e03a404e8559114e22744318c95113504c62c3858111b204c23f3c6990b0e037430f84670cae393c346869300121a6c3b7854b002616bc2f185e10c9201940ff8d0b032600a40418091022a107c3b68ac910f614443c6878b0fb2258455688e111321f9c42e461f882a037230ec7ff113a27c4431455990f2135422087750eee1dfc3f5847113420f26438848f10c10706393884918662b1a098c9bb0b0103764738587030e156406e85e3003e152c1e481c10c3a187c09840dd8b0e003420b801b01ba160432483690a950b56406882910e23af442d40dd8d321a4c2c3800d082e10843b684b911ce1a345648047008a01040c3869b06e6236c06e812f1ae603a416f81b105aa1a9e47088731202230a06ec28b01ba1a9a480c8a906ea203a16ac2d518fe2ab246dc8e700560e12098c19302612366324897c8c9b1a6443d41c18ade19340e081928fcb163c4b147b98fba1e0c555848b08e211bc33086650766030c69d411193420c0c08887ea8f4f20e4433830306c51dc65838bcc8b8701d422b8c148b8317042e141d9828a2be20cdc1590afe16fc3aa415d929e190462a81d9033605723b6ca79116a230424388968ecb15ac43d4237974a14bc2e641fd83fa08dc2e685310f0113fe4f187e511ed13ee27d812309fd0e261c488a88e070a1455e47018a76004c04dc06b0516118c69b809a8997095c62c806b13650dd6281843d116e2b242458a108317121c508402783161c0438186a5004e132c1ba84408dfb2ab44d28e3a8cdf0b241158bf5065d19ae1648303144a032c3f1871b0e4e1adc1238bed175518be39380ca8be31a0c34281128b931bf43b241238d1e048a2cdc8690ff208e446c458594b2205a106c20d11290fee2c2897c863317145ec41cf9baa20b2091c4190245063e425849f062220ca091c4130046073c310812315ee063c20f83190709048e20c812286433c9442541238d16104c0c78023039e188434880811ab6107c17b85930d1a048c234831919be0c841c281030b3615b42c486530caa2f740098099000e05240a28b69036216a452783a10b5e22142f881d110be21ec24b8aa307f5073e20c81ce8ad33a443ee44d7912e212c44a881907c30ae465f8c0b0ccd073e0c783190826008c1f081ce8633104c04080230d2217220e7c4190d161a346d087710d2200ac20980810046048c0c783190be6107c210800d070a1e9c4db81cf090a38bc704820d10be236c04e8483071619bc3dd867513c6125c40f420d8f72225a0e7c5f3010221d442f8849136e008c43d823905f218bc26b809d0716120c66e81cf1a5a08342b8817d1e3a039c33583e70e4a2b1a073c0e71c8508362f9885f136e393c6d086550ad2052c0bd8257009210ac106876d05721efc33a48db90be18be6d08b831109135e42f8da10cde1eec33a862f09ad0c6634687710d2200ac34584130046063c34482f7021a107c21087a7070a004c2ba856d1e3a194c32a8ef7149e0c623b8c4130102048c6ee84130046048c0c787710d112366431886d1256148c51845818b0215b2110c22111750b061608eaf18a11c5e0a4819289af235c6d088c90a463c321f2c6c30d7e1aa41f2807709ad16d65d887d912ca2b4c5aa835b0d561b0c36e871704ca24ac03b805a89e708a42da864087cb1b2c351807707c913c608e87fa824710642098023005200b409144ed8fb225cc666886c899f133c5ea43a78b061eda0c7c92509da104c727818f0826008c1cd868b0d221a341d384ed09e6212427888631dbe229440d8651857232d2278c4f30982063c1d3868d0d221a2c46c884910be104c011839b0c5213c472488271c4225cc11c82750ca21f72278c2b90826008c1cd862909e2125c4b987e30d6e13ba278c81f04720be42788cbe89e7063c209802307361a2c348868d0c520e9c27684c111ba229c438885b105208e417c8275045613cc46d837308821df439686b704c60994582833302fa01c442181150ade0a2c476c6531439236e20980230c522adc48e48d98826008c0c7869110c21a3444a839b10320e9c425868b112e0ae43148e1b04722e6c278cbbb0e810e6e2c4839a831f1a44346818e876f0edc6d941b190962ecc44b418f8826008c278818f03611e965618868831f063c4db41b189e2220c440841309da393c209802301021e9426081f7031e212442f81b110f91946393877704c626bc22041b18b62148c11c86510da6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa40e688fb073e169c2f9867705c20a2c12b80651656020402f816d04aa051c0f286970d161ee401481cd11f61ce424286950f6601243cb87eb0ed60b84145825700ca2cac040805f02da09540a381e50d2e1a2c3dc8029039a23ec006801f0e720f340158693073e169c31b87cb0ca6152c24286950f662b2402486dc8f972f945a48cb28f7302e4300832705511ece145825700be106c006416d85c205b23cdc68b110d1e5e44e87eb0ed62c343cb46dd8dba222c44d845308551d5624388748dbb1fa43bf87eb0ed60b8414582570092095434586970d2a11c404e82ad0c020aa465986dd085621d236ec28b08a2393c2aa81a183423bdc19346c585c2095412b87cb196601ac0b6cd4318b9018e17082891a8a05b412b84cb00c601ac2ed8999017200a408481cd18b91aae65982548cff2be41a985708cfb16fc534464d91d621f2305ca71111d17e60f7823083c7078c0d245b5881a2d022cac1850cf203cc2a0c7eb0c9e19fa29bcc1d09aa2c2a1a8c075191e2dca048c4cd012100c61448030858b140c453880d08ae0d42125c85f1062109428187fb09fa048c3458879110a3a946aa898d144905fe13d822b02b20c0c4d0823313da1fac4bf817f0f3a1c6c36982c5058e15041258525120d13f6443883110be109428187fb1e6a017443c8487098e2e1a1dec42b06b61b1433b43359a562b12122caf7046f34742b841fd88562262001c7d912ca3004330842903be03341de86bf0d56005c36e874f0f66000c02d824503fa08dc3c04003800600dc29b836083fb259421483bd170207f4351411b8236030c19a4459962a1fba16ec7551e31067e57b83810b0627340a2819f0429012e02581b58d1a221a048c4570b69012e2c3869b009600c4144865d0ce602440da84130d32105c22c89bf001619cc20882bb15f2052427e802b070a15b42f9861f05620b7227ec149064e29b415782df017111e6649885e88b300c4144865d0ce6311c04843b98b8620120dac031051219743398091082619cc018869b05121974048804b0d321044339865d15922ab423c87e880631a4c018888481d706d414c40318d36217c07588490b0e00c42aa87fb009625cc3f186b70d32335c43d40318d1a1a640188ecb110d03ae01884590d1a02043268879018f131c443403180621a4c22c8587131e114402586990d36031c075888d10c2225c44485550ffa0474288878d0fb21ee446d40eb818e263c4dc868d110e161c34d86990096263c3498459018e221422885f912ca1dac3c687dd0a22143c33083b901d63b7c2aa860b10bd03ae2c3869b00621a64025898f0d26116406388850ed61f7433281df056211443b3874912c2020412b80eb0aaa1ee427e879b08de0e4c51c859510d2306433e47b98b0e1124597479b9e0621b2075c76b0fba25943c6889f0c3a3bc4032805f01d6228a2fcc0c710ee161c34d86990096263c3498459110a11442aa879b0102217c3fd8879023a2ffc28880490f1a17e412b479b90be1fec4ff8ec4818f1a4c442868d110e1a6c34c804b131e114422c87b910f6021421e88d90fba1f5c3f0876b12c21e445af89df130e08243cd8b890a2210ac0638303174d236634d804b0d263b742c3804b0062116433282b1131e11443dc82570092019402f80eb11b2236a075cb2f0c2e2ad40758ab291b310ac4ce876706e6258448f47b9887a11644c7869908cd0d461a8880c8d4f22a4431861d1306268222cc2430d361a64025898f0d1a1a4c652845b08261144353887b1592114443c87b910c6116430e47b9959223643dc491f8cee24662f9856c8f7321c43fc87b90ee52406433880312aa21421a8c90110e1087e1a88785043d06c644e88a70916226a025c6990b0e012c4b186930362116c20c876c8363012c349858712c61a640d884630eda243e20f84210a1b00340c68af88363161c34c804b0d2606c428680810ed91436144850c920323846bb8a65134106c62c3869b0d32012c34682890d2621ec4b184510362143662480110a1906c66a881b11c5e125c40688711aee283a2daca651345012e34c86930096221443d81231759012e34988850b6a012c326848b120219344c7828b0d36104c45b889b1002219422b88d8920310442da404b8d361a642da8693110a21ec443848b0096116c231845110ee23664d184cd1b1516de0058af88b6b1a3428bc693012111663c58961192502462c380910aaa1a6434d864d11b21db448088870d36217c34c876d0062161c2aa8459100a20042638c93192a1fa42d785b70efe16d440444598b0e155455186990eda047422c888b098e324c3f787910ad6144222cc303023a116428b8c9310f1145e3f487ef0fe21f643c886b7191a1984288851706660ee465084c709a2134c35f8c97103924064068871112e238445a811d08b2131c473ca171925236620c80908d6b00e437045b588de185c5e240918d3221ec43b869b0d6a020434c8ac90d26236442f88870d321db4018824313460c0c3f587e90fe21dac39386b7012235cc3fe8805101a2a8c21485b5085502463f787910fd21f643f587770ed61a643b680310b0e0a2c727801308861104288807106e604545978091009221e4127889711b7223c51c889291b31ad404086930d321db434d8ac90486021432688d910e221cc43281670f73) (ReplayFast.packedGroup 6 0x356c4a1826d04620eb42f481a507a605340bc801f074a02a415743a590be22141d28e38929b23a4342894d031a34424a6c685129a1a3c20c84110d161db4343868d0d2210741498b49110a1f2449a831f124b0e0c03f844e8f9321e471d87dd0ed61c6c43d8831126e15ac4928321178e1f224a6c653089215b24a5cd550ff524c649888928f6723a420887b30d2a104434b887b09fb13f443a4945924e10442ea854b15f619146e180191795249e20888750d2a21ec34b89270b1a3d5c008849d049524ee2c68af0926f2edc7b0882e894b16347ab84a492671a5443d4931901222c46aa883e924f104467388e8924b213c42587f71aaa20b21c8c39307211f2640287f30ff21f243fa43258ff60c9443c41cd839a222a426cf1711311dc62c0884d113a1ffc41a88630ee226822cdc59b108d248e06d82a8923f0c34424490f9142135445741e183c222b23a3c7471055241e46f88591166229426a8bc28e8f209c40988250bee288211bc2370ad91c7617e8747160e1c7247fc4c314211ee613c85ca88b311645e143fb860620ba0f7c28902e20fec0d581ef0f71236e32d845d0d3d236656088e88f7305c45cf47b780163dda3d9c655198d1e5e17c88488f1f1444278885e8ef3385c3c2834c8bcf179c67f437f9642091410a837f1b6d1d76474841b1eed1d6e145846516911cf61748061015a095c15480e9050a3da2174c28b05d1069e2c68011034d1ce62c48f5687ef0fdc52d44b790e60b242d785cf1696237c47987e30d6e12dc17b8a5d0dbb03646ba437588ae0dd2045c2cd0ae22be46db808a8c7f2e3c33043d98af217fc1ec863e8dab202c452807508aa0332366c837105e211441a883309aa123c67d46c5931623fc432466d8fd21f6447945e5891621ea2edc5a907ea16aa2e8c623153114ce299802d038e0a9c10d8547883610641e3c5a90b5a0f1c1d445338a8e14cc12a45478a8e155c0e488e88aaf0a9c156832702121cd401784f50c4e195c22783f10b59151e36a82d7050a14ce6598257055a104401f41b78a3a268209fc463051601a404b403b8a420d6c1ae877b129a17f439e86d30cee04fc3f4877f0f5611c4237803b07be1aa4386875b073216c4535893f036e074a265c78f0f1a1dac3ec824f1996300225dc883110a21f407e887e864f0ab41538109064d12ae2fe8c34886b114c1d883410d7e0dbc1cc840107be282c67243d79552143c05283d70eb90f36431882f124e1fe21cfcb8710bd0d4643d8879098621da02ac86b10da14a402a433d964e1fea02ac23300a90c966aa883085e3131c67e42e18036138461182a884c326345ff425b832a3b62109c1c9055907ae2458b8f14d1078e0f58029030505860b081e31c25082e0c88ab90add08262a6854b02e625d2101c2f1005d07ce11287b683d300b43118c7283cb198447041cd898e2232063c0c710f5062e2c4890e82ef345c109877882c7058c624416d8246226a0aec8a703621ffc41a881b144a302c2ab412f828a064a066cc1712b23072000c1530002309c12380cd15dd02ee33b82090cf501b62c385890375018e1198b4d12de091a02fce2d1129011e05d812f01d1006602f84170032017c020815c8033018c02f80070d2a0b84036804700322a042ea80090082095c32a89bd0a95011e023805e80330b841568547003200740f484bb0e710576031805f000e1a541708c2b003a006425d86cc81cb31bc3c5406d882e017a031c68b0826017202fc6930d161a5402f82e101ca1ce42d78063039a2f4c0ae825504ae01b401f8325055a0aa42d181c9001a0bdc0a6808102ee194c20d83530ada05b20bbc14d0f96106c0b6c16d02ee2274452889b1152227c2bc8d4b192505de0b68ac91ae621ec0bb8899116e062c407417782ee222c44a8a290bfa14da0bbc351100a20044058cab0a4231842fe82610a6d05b6403817711a905760e68bd300c6020407287390b5e1a4c34586970d2a017c170824304da0a2432a816d04b6390c024803f017a0c9415686010552168c0e4819305ee15bc006841b110e26dc0ae880702ef22844488351117505765648eab1ae61fac3f6879d0ed61b8c3bb87bf1dd2396c43d887519562b4c2fe815c82db0b840f98cb302ee3174156861f02da002c084801b064a0c9c2d6802d075107360e680e50e72179c2ea82e100c6017c01f85470016331c0b58655128d073602f82e11e52039439c85d500c60204349868b0d2e1a5412b8c050caa05ac006841b06a62b2412283150406221c667833c80c7039439c82e100c625c42f2806b0996301432b81a98a9210ea031c1e501ca1ce41cf81a9039a2f4c39c868b041610442098063082a1b1432a8af901cd082e47d85db00d60daa0e6c2e1042205245458c2b00d623ea0d4c6930d2e082c02f82e10cae194c12a84cb0022051c65985db039a08440d4439f81ca1ce41708c5d055a04241cf82570826312a1cfc2ad0212195c20a8413189630dc21d41e581ca1ce400c81e9082605b2072c68b00be0b8433684ab0a66039425a81e5086a096a073c5d1110d0396073814703ca00341e680e5073e095c32a834f0a950f36036801f04ae30ac1e686550a9512ae255805c873f00640728c2a80bf0b84145825700be0954595808100ca05b40a3800d03ca007c34a86970d161e6c3d98ac90f72)) (q (ReplayFast.packedGroup 6 0x20bc41b883d1022210c13a8699108208ac3478833091e20bc42280c90cca198471d82b10b7e051c41d40c986061f5c3f189610d6e26844bc86790666032426c86050241077640b869904c2104420c827303ba224443588d31ac207ca0eec85f0ce609c400f80850822107420d88e904560c0c13e8dc504fe077415881470db229740e484ad0c3e151a0a3c583128e3c740a3861f144d09fe0a681591196160c4a3427d860608ac1388233087a0b240cd8bef17d607744bc86790e8605342f9871b0e4e273412480fb0dc2014444742738822106420d82730d1e226445b887311c2123c164819b144a23343ee8583128e1c6c21642738d1e2352130c411083222cc437889511ba082e347848f11be07ce11981e384f619aa0eec233060625fa0e7c4ad0a8d070e0e48326833709ec47a82c903361f7203fc69d10f5007e00f887b003a221c2088875083221e4474801d00fe20c40e1801f039e131c3fd8d550ece2584441801512ce220457a8848839f121c146833d0ece25840e584c710fe303433b41cb91d224f42248be48387007420884fd003e21ea0d5ca7904c2289203fc01f003a104420c86930eda1a6c41884fd10ce200c44688ab1182289402b876504c1007e34e801e80c7070c18b82af1a6a0a9a00fc45d00c61134274801f0d321a540f9865b0526104420d88e915e2073a00fc01f0b12077200fc69900c61394274801d00fe16443d9801e80ff018c27284e9005e113420e841b074e387c3128272803f007401784c108221064474801f00fe060e20c841d11d205e449c8d751a6a297203fc01f0386007c18286df0b7221e43f587e90e4e1f643bf807f05620ab404e84710792123c164883280ff1b7c18281cb18021acc1e485bd1121018e22e801d0822106420e841b11d2018c0d581e30d321a542c8801f00fe113c648838707da00ac01683f9095a06544a0820b0296060c193420b8f82082c15486ed0172248c28f420b89c2082a03fc07f0e6a04346b382a91aea0b843e0820b8952089a0f1c1ab00c607762c6858f0d2a073e00e835883570074031845d0822106c47486990d2a196c1498af106b105be0b78870831f23a430d8679039217cc2a384ad0bd5058671e88d280c7117400e841108321074474827f039e1a6434a865b04da0a4c0c68d11110e17cc0b0859d0c6a02d4105814d031e0a9c031416191d211740e7865b0526063468885f308220074443801102c209b434a8699083a09fc20c839b046206940a68147031e155c031c5e110be018c40688431e7e216a0c7c4e1180e0dc2031cce900c606ac0ee848f031d07761c7883680c720cc1648062831f38ec0c787dd03561c6c0f18830839f107422e827f003a104447484190b0e160c2c4887903ba1a540e7856704e6151c0e4858110be0d8c190848f1d16205c20c841110f20774190848f10fa19bc11585bf066a20b2139c695003a221c0ee85771b42205c43e81ed05ba09cc13e83fa85bb2d3c5bc82c902b20b720e7c589003a10442c188870b0e15dc20e827f083223a4227807f0e6a00a408681cf0aea052415785470b02217c40b827316a238cc64c8e30839f077443c85f30c6a35d42c0885f039e0d8e2dd88dc839f077419081cf091e0b24654427f80562492139c8871b42205c13f827d04e509fe41f882f1082326441d427d8aee217c1648daf18221f7448488c88437123c33741cf9082073c4088cd11075015620c841d083623a40e48c5b0b52176c64883a90c6e086c170844e803f37146f1885f00aa007c71d87dd0fae1c6c4b081e3108a20b45bd8a2083c70b2479e89c883bb07743fc855f0fe907760ee827f04fa20520eec82f050220420d5c8010fea1fdc247831083071c7c15740558fea203c0dd87f6803f123c41b88b71eca213a00ec419082223a4348801f003a1a2c34786850eda060c3ee88851c7601540e485a90b5e19820c1c68f10fe1a2c17b893710621c9c38d876b0eda060c1198363125206ac16489f70492289401986d30fc61a8435b81dc835720344608b27112d060e4308867164e1fe203dc57714363354578887c803b007c34884110832007427a8d4d0d161a3c03d80558eda1f744188885144a218443380550ff101ee43f876b00f614a437f407b926222f200ec01f0d22104420c841d083623a41c3807b0d121a2c346868f0eda0074227807100fe1cd477f8d7519d206ac71d87dd0dc61c6c3938831030615ac26d4183926e306c4eb8182835721c440688431182225c788885a830721843fc882f0f9e219200ec68f0d1a1a2c00886570ca6060c319839f03c63c740a481ab0bf208c42d5801d07510e7e0ca885f0eda2214418839f029a052c4a381c90f910e7e1648a250fba1c6c4fb41838ca6195c347868d002200a4314818310fe20c41d2824b10e901ee27384110d221064260868b0eda0e7c41888750496219c40182c900ae01ea1cfc80d108623041cf8896874b207c45e8e6b117d05e647481c50a8d007e4a68787074a007c347868d0d161a442088419083a106c14981790b062d244a384490f3d0e9620e841b089a13dc3418e1e82f322144db876d0d12356c2f988171b42198442f87df0f7e278c441401f929a1a3c20884190d1612e43b6868d0f0e10343488011083623a42c48ce7127a06340b0836d089211346888be51a1e) (ReplayFast.packedGroup 6 0x115c47f428380ce118c049427d9c4a3d04331427989ae218210fc2f91a9d05de55187f904f220520a3c8dd117e2164405886f1c42353c459408784560cd2030c16b057a2b046d2819480a7021c02985d718ae05dc348868f00c200942ea814714ba1a244748c49098235cc3b681c590f621dc3fd8a1110bd051e2eb85cf00a6021c347840f18ae05dc0c38025169617540a3831f063a1a1c15e802f189212e439e800d06a60d541fe41778c52189c2d1802f063e0a9a043c0870caa1412043c061030e00945a585d50b9e16bc0438285038a05dc0b587b705b61044158847f1d061d0c0f2c4ef109105de624876d02ed0716347805282ef217c442884905723d0433440af912e222c42587fd10c2353c44640ad8eda1d9c3b588fd0fba184c3308608810f0184029865b01c623a43478c4908cd01860298187004a17645a585d70baa173c2d7868f03fe0a0c174870105621db46e88f410cc1014e03080af030e175c0ff8c57004a2d2c2ea85cf0b5e021c47480ad02ee014c44380dd038a13541818862838b014c69881a90bfa3aac3f587e90fda1ddc3ec87bf02ce1bcc0e24053834e079447088d5113221cc45b882b101e22a403a81851546123c13480530cc107960d485fd0cf21fa43f687d90f7e07142be86f30cea21946848860838b20a440c8d09103906a6469886b112235844878cfa834f071446f417780d612cc23081a91b9d02b605785d718ae018404388e903fe00945a585d50b9e16bc05682f7189209f4564876d1ae6087c35388c310e60dd440740ad84fa2b2427c85af05520a9c05680a9038e16942d1800d005e10541a9876d1ae60ff433083ff0fc22c5443d4087839205ac52e8da5064d018605785d703fe315c2ea80250bb22d2c2e785af0e060a142828cc704ae0184471869d001a0ab415485a50b460bdc0bb876d198e196c1a988e908a213e456483fd07fe021c0f2880f097e22a2043cac90eda087c6ac88d3112e2304453880d0fd63ce40438984815f2d2c0578703015e00942ea85cf034e1a7a0fec8d110aa22bc411880710d622ec115871c834f221c0d3841110be21fc2c08e830fd619e42fe8906834f0a240d3846513a502be2ea80250bb2175c2e785af030e02bc282865b08a20e6c17382830d3a095c3b68049074a19843ee876b03fa1db433087d712c21f743b58de9085607321d2c8e110b6234c414880d1bfe08e479c87b8873722140c383150b02391443a839b091e0e946b040af84da0a142c08e4502c20e6c1cf80af091e22cc40e857d074902be74a80ae874b22cc40e884f10ca17f427f439f9ac222421cdc66118721f743f184a30e4e1adc2b185fd10aa32fc41142cd8bfa243a10fcd590eda269a0b0c8d30c1227a40b041c5912a1b544594025815607142098024838b07142c1821f050a141a10fc1230baa173c055869e838b062c055838f02463652057c84b112a226442688910472129a055c421123607141c78b4b0156104c0118583090202bc3118b69059907162ec8de5082610640118583038a120c2d0821e838b138c26f847d015f00bc0e280ae871f104c04043879aea24e44a0437f8ea20df209fc013027e0a2c2318a030202105c208808285e3122c17843718c5e3112176c2ed04ad0d8e119815916c10c861bf8b0f0115091e4c88246862f032c1648a9285c7002c1c08244802f1d2c3a787090d96005c0e984c909190b86209802285bb01a45c542c591762dc4461427f88b61f9213ec2c5118109ce41783031089062e209818a84c3118c1488be4831710840c5420b91e60b245db87208317107c20c80230b12143202ec6950832104c011818b0d2e048c3498413004601740bf820b0b06212400a87b71239082e2c0820b10ae216442988471932204a105c87d0b02082c46b84eb0a461b6a105c85f10fa220464c881683bb0a2447241d7870215b20bfc123110d018e00f86970c720154281845f0822106420e841b11d21a2c031885f10f2221c4188817018e21fc13782331665051e10b819480c7018c5a4826d110e217c44185030b06251c0a68831102e08cc115830312fe005415881471091018e43a885f110e220c43e88171062140c43c80c702fd015600f845f0822106420e841b11d207742a980550d2e0a3c348869d0d363d6476d88391276004c00a83a51b2e214403e8063039200bc0ca814b0a8a176a02ac1dd003e104420d88e900aa075c303893b117e2104437868f11921a5446f852115e623720ebc05503ae1a4c34a88be83af0154208841910f61a6442088b310de225446e820b104d066e03e84e9089d0156499805482df17f4171405583ba015443d407b8aa620bc408884516f605ba02ac8e9083610440eb863900f6154c3478055105e20444228b7b07ce05be181859480ab106434788e90836104400f845f03ae18e42a9823300aa17f40dd8183102a211c0c28271176a03cc43682f71aea297406c84e106e20544113816e830708cc2a9826f060618f407982c91d2a0614654848f1039015631c88e91056238443983051c8a09c40cd81c9119a12dc02a85db09d2060a0ebc6390aa604cc49d868f0d5e0ca444382330c72154c0b785fd060619e43f587e90e361b4c3ec85210a56075c46541dd803e077439c887e83bb21ec34a801f10f601fc04284110832107420d88e903ba))) (q (q (ReplayFast.packedGroup 6 0xeb2078c3c90aaa0a2c34e885f0b12004c0788275102d03c62c488490d2a220c22e868f01e2369c4658ac5066a1d0c0838727024903c6078822b10520eb43ee87d70e4e2584092874681e31604042843d0a0603ec15c82b70db2049439387430fd60ccc4bc830f01e20482092c23917562bfc0be80710ba2026428d8125089e159c0bc40fb865e1d0c3a0873f0e4e1cc44b0823915fe17b407d88f712f21ad21e9c68f110d0f26281805486270c4c71a418f8b66063a043c81b010e22921d6c5bf18f50e9e6ab8d90874b123c4b943759ef21e021b8cb1101150d4624581eb0b323382166c87d102e217c16688308007123c0014045808a003404b434f891629dc220433193d226b2083ce6d10f9010e0218107000d010e02181070011067e0cf8a2684a7098409f417388c2094c0b98549096210ea18ec27d0a990c464a2808a8613160c32242ff8afa24a432789ee85df241449084aa8077131c243857909561fac3b5803b08510bae231865a859b39fc47942a385d609f60b58c48800725940018bfe81d708e435486a50d9e0c240754231967e0fa2110c26f06e1082e121820a843719cc3b8421584660fba106c6731d55076e07e8b3c8383114c42e41bf8a420f620d4c5210df1069613d866e831f15f46f54183801624ea0aec0310a2d02e631085a6808306fc48e400d80820032022c0450019002600480b8800f001c05c4083800e020a02fc8911096017c106414b903a123c40c41338792219205ecb4b0bb501ee2438a6680cf00945a580bd0baa173c2d7859300a6011c033807b021a2214441869d0d9a221c0d485fd026623cc3eb8961135104ce43288630792135467e410d8b5e173c2ea8b4b017a009402980470b26019c347807b90ea0d4403d40ad90f6130c43c407b8eda3a24442807b0eda21ec3ee876b1c9e10ac21487e10f221f5c3a487770a6a143c1dd885f10ee20c443c844117260cfc56f815d08e22c8c1eb407b8d220432033c5d5110a1754012804700f6019c2c68f5700a6173c2d7801d0eda16347ab86610fba1dac43a80ad108a22dc4078d55118502b63b287fb10f22ffc02b8b7b05e220e203dc0670b1a3d5c023819900a600945a585d50b9e16bc29a868f0d3a236c136888711d204cc0b2814b00f6060c0e480ad044219b40c7418380f633a42c08e250442198c10587dd0fae1f8c38d89610d6e2fec198832f02be1bdc604414b9086234c79c8871101a085411981db0cf205f4358814b0566072442d407b84e601ea086c88511062b2443d887914d21f5c4b0887f1412221a023c0670b1a014c01285d9169617542e785af0822105c20a853b001a05942a78431086e10cc4e9826d051a060c34788851062004408682ef1c4a011c33180290fba1f8c11887270eee1adc0d2817d08ea32bc6ed855905aa3d9c66b85c310c5043608681c90c4e17ac0a5894105ee05f41c581c111e61f743938c4483832194433848b06e9060e033858d082e105400681650a9e10c44e9828d0a76104402980250baa173c2d78885110e070441a88a510c60c0c0c141c1838213543628836838312f4755415581be0354109407b906e2dec0e0883280cf173c03d869d00ce00942ea85af110a221c441887b10fe21e42fe82f080f7019c44385d500ce16bc2e7802500a60c540aa81290c7a197c03d84a310d620bc40a823304e2172a03dc8830cbe0f9c0c1807b1079060e47982c90fae08bc4b0867908220b320aac3151106055431e8183108a22dc4158873113209c410d41838c7a08841f3818316f617f41198823073e19aa0c1c22107ce30e41cf818300f508862518865079230e20aac2150252055210ac2a311c1055646a8845116e20ac4398899091e15f411985430602304417f8ce100a217fc59840ad85ee1b742f0406780a600942eb85d50b9e16bc34780670eda0c440aa8ce9042a196c136869104f202b46f38dd71c4a09f412387dd029a1c9c2a7822106ae29443878cc30a9d096e411886b1736215210ac1550baa0094347806700a62d2c05e85cf0b5e1a44674876d1bce0c746eb4155842a151412d8154863b21ec44185770639096e20d825a863b217c1d287dd0fbe1f8c38d87270f7e1adc1f38a851062205c5fe822b18790556033868f00a600945a580bd0baa173c2d785930d22220c43d887710f2217c18e84c30eda21d4442834f0c7e20c440b815508690e963c48a69106d0dd64388863098618fa12dc41d11d2313412d410d800e002c626802f126a043210ac0530d221754012868f00ce1db42d782150016108c4a38055029a0dd41cdc837116a21942b4878886eb217c1a7c88514d21f7438d8cc51061085610a834f16410c76727876d10ea2214214885f0ed61f743c488308623014c188845f00390c46033868f00a600942ea85af084621ec3b6888510f2114453487dd0ed621d421483570ca62c820aec1eb10f104360548d7481d3278c42f40e190620c4442440678822173c2ea8b4b004a014c347869102ba019c00985af01c20a0c6b1810d05de3a0c07487dd1bce12146eb827d9c4a199a086cd63082e10540068083021a35d2070c5cf0baa2d2c01280530d1e1a440ae846300ce16bc07080df01aa10ec1b28417001a084c6f3827d1bad057617488a5113a057443142e9910a0b9e43d88790ff6217c16dc48b050b) (ReplayFast.packedGroup 6 0x31240c38c750b7e22b214dc69110be0a6c347887a85371fec2c486210ade0634474848b050a21da146c457088d0856137821482c7058c65e427b95f6179c2ea854b1c2e0f0c6e184b51d6d093612685d50a962bec00c829b0ef109362ea8afb0f8216a4312812f062107a64748353070a0fc43e281e882cb05942a642358f321f5c29e8663029a0ac46bd416582ca31220fcc88f091e22b20bfc521113d057e6568192818b0004443815f0fb2197434780c482bf048c0008886829f00040bf88790002221c34785e50fb22832090c28d13a500060908000814f1a6c42f400190f61f6415f800112be0086209887880031f6415f8295014e008c00081210042053c5fb88b90d3622fc53d8cb9117a16bc05bc14b1eea02da0a7c12100021f64707869b0cba382450640218242000405387d9111a053c7078020829f1f6415f8cb90b5e008c14a888f0296160c2a6869b1eea372a090c69d0003000442f40a780021f6405388650d3a1974062c76d1419029e43a87d9057e3002010c69b1129000639887d9046a23cc17e85af1d5a06b401080a70a6a041c0a7812100022b44448400188261f6447985af0e620bf475681ad0042029c29a810702420cac00085350e3208d4121829515a20f3a000c02108221a64010858f0fb22894339865d159206c405387d911e608d438c82bf000209b429c878080032f0c3f886b70fd61ddc39387d911e616bc39882fd1d5a06b401080a70a6a041c0a782bf13aa28944ca80c5077e08d45dc832b0e320a5432d82eb08a209bc4808773171a000414e81f8829f1f6415f842517ee30040a781210045053e34c88aa814f1f6447980210c7208d439882fd177228941df8995018a1b1c3d885cd1d5a165c57340218fb2289439882fd132a031447983bf1d5a08d45dc8719057e093401a86c70d7e1bec38886e7110623d4010826f1479008609b815f144a031417e88831b222c140a7873f004218144b080a708da1d5a126c249049a09ec09b88830d8e23d41ec43ed868611bc22083b115c20f7c1b08b1d06f90fa620084c50a1d0b463ec82d080f7132403d43d98df6057a1e9c00b06010e3629280a3013e2dd41c688ee874f336c4d28aac83c30e240f0890f09aa03f445a439f8b7e19843eb89610fba1dac33b867b0176180c07b88ef0eb20e7c1d8835b07310e7e26e842f006a2dd20d3cd31034d0d8e5488888861f19f428587dc861704240034305989207244898212860316a42d583f507510ba6153861f064e085c2b742e3805a00a428040f9860603e46c841ed83da00720bcc77705c5055e016802909f60a8200ec01d10ee23c4345888510f6055c4418179003a23c40918553110221e42d984c306a20ba41198e4f04c204fc41842e9898629a41a881eb0fba08f411d877715b211020abc15711e21a2c09182e885c7110c5a1857285bb16cc53441458a9e0514590424f851e0baa0f6c2e507a5007600e815785ca25aa08dc28f1eb100760bc81570be600742b684490cb500760bc888302ae17cc44085fb03da093c47881230d1e1044474856f031a051400e89cd02350ade3b587dd1d11046e43d89b702350a7e3f186b703c9093e172879a83db0b943cd828b03da0f2434f41ed90be2214440888305160a440f688490f2e205c1d3883083db05e42f98157125a23a42b6856f07060a7a0e7c767133630720abc2e50f36055a0e1cc9d10e9066e4418881102e21f432688310a460d8a0abc15705ca05fa0abc88102ae1a4425741579106055c44085f707a5055e44081790b0636842c485771106055c166888482af05e42c185890aee17ec43d811b902e36844428bad10be08ac08d87fb050221e443e867d0fba1f7c3f1879d0f7e1adc63686471a8e04640ab8301157d046e009828b013631d43ee87df0fae1f8c3ce876b0f7e1d2435b887510f221f4636814d02ae046c127804904b1046e11586470a1211c413a89cf02362afa04dc28b08c6026c16e4179910621fc2fa888082c3160c171414b8b06152a092c45b08ba39f2090c6170b5103c62fb8bc081932c842a7854b028a192451340bd8b0610443ae406188220f242aa857708ba1a54145869d11061a3c06486d10eb60c2c01180611c8a05840788067083623a40b582551b56089a030c75b08ba1b442aa85770d2a220c347802300c203c436f406191d205ac0e48061157202f431b40f1860a37d406e814b02660e7c11580f1091e34bc74a8893060628ac2d9846b084d03c64588e350f422c6206ec0dd1c8e0c0c6d18e591c0503766fa861b18721fac2d987270ef621b44678565104903261e485550d2a1a7434780f101f6162406e81ed0192221a06ec55508ba1a3c09286250c46159c0cd802e819303ec1e485550b12117434a868f01e2020434e8883010a140c09085bf01ba218440c888b04560c0c13a863b0192049433186250562070c47440dd8b7e1a3c0408179029604cc24780dd193222c409285f3152d05e62df808110be19843eb89610d1e140c1818c3917ce17cc0928825116208ac13a80c8824b23a40e481cf15810486040828b010a1a3c28188691b4e208444788ad04ea123c0648661180216bc08382b1184a09543e5832681f71a54347835881e31a3c44380f10d2a12ea078c84907921a542aa869d11061a3c2c480f111c221cc466882b0ca2)) (q (ReplayFast.packedGroup 6 0x1fac3bd876b0fd221ec44384c708d2076c32e8425092e10a4228856b0da221fc4418817062a17f41fd8ba0823702ec3f5876b0fd2076c443887b092e109432e858b042a10a42288e4f0ad61b4408d855506a5085624b88870fb21984263877f08de0ecc33281df08e2030c29a80f786822d6a05dc87b110e131c05d8677051e11e205dc87b03b608544438535084a125c2c180bb0b5e052c1ab84291c9e15ac08d84788177221c26380bb0cee19ec24b8a6903d61f5c1f1874908e203dc36588ef0e961ba455580c1085e0d041d88360818300d406080a4842b221c26384970ece1dac3a487dd0cc219940ef8471018611bc1d9867b0cee02ec07b83e31215076e0ed846d10f2085443d8887098e0cac24b833d0fd61fa43ec877f0cc2199423784710766030c0ef887d10fe1b1c290873b0da61b6c11982d2867b221c43d84c70cee0a3e34d8444842b21ec236887903b61a6c10a8887098e11d433b80bb051e220c24b86650cc2077c301867d063220ec5418a8712150a3e44384c708ea02ec33b867b092e08542a987dd0fae1dac3a4888308e2180c07b887d10621b3c16a85bf04660cf43a9881719c20a3c2c48be51eae1494228837d0fa9085644384c7084a125c0ae84750cf60bdc44182150fae1d24238809d11f2247a23ac7e90fb20854441446d8832109423680811092221c0568aaa88db21f421280811092076c43d84970fd21f6433085bf08da1a6c35e446d8046057444141db90f6221c21281db08da21e40408581130e106443b446d83b611e444341db892e1fa43ec846d03b621e2236c4250cca008c0408e2502ba336a0edc425092e221c3f487d90cca131c43e867d10be220c1648ced106221240ae865d084a125c44387e90fb2131c234866505621fbc3c884bb10be21fc16489f303b620c43fd88770c0e0a2c00440b782920f1a012c025016d09de21281ab10f1031e13b842505f2353c442811d090e1d943458887018e239a1f9c68b07e511ae34a8884877b1dd43bb89650fd60ef4214433186622bfa22dc4ad078d11367ac828f0d3d0dee2bc87a30f76262453081bf06f50e862bc85210f021b2437787150f461eec3d781fb0e2629840df84f3002d0e261088716805300a4344410f8b0618840878af7144e2a3c68985a71a92064a1afc56119123412146c41d0119095e40f8197103507be1d08b68832f13342618887024621e2056c87b015a221c266887682db22ec45f881f0a323702056c877024602b2074c0e9102d035e453889f114a0e2433e816c802f17d4557859f166a190400b835e807f16fc1158c0e8013095c12a8cb3055a0a3401f80d7000e00246e4417185220baa046c18302e21ca40cb8011011a32ea0b2c58d02f2011e0238164832f05c42c6828903de065a014c02d005213ea207c9511336103a0ecc1d90a99112644284478ff621dc43d847b10bd111644185fd10fd10d621a87fa88730724624443785721f1a189c83d107e310418941d58516075221ac4571b0d075603481d5189108b6016802904590ee61dc88ac877f20bc1df88348867200c44e80750f4d0a1e143857f0f990a1e413857b11a102463fd887b10be024443b425980d20a1c0b88258831b0634624442d85ce21da16dc80705b622ba210c9a1102906360c685b6883b05c462982890ede10e412c441b8be616a40f64417820e1982207ceef08891006434809111710ff635585a887f71dfc3ec876d142a1984332847108de171c2e280c3068a0f7c58b43f9803220c2106c887159208343f5877710ee1b4c3f787911106393c43a887b088221e424383e910621fac3b58ad715d50fd622187a708a62184181849a87e7221c1cfc39f10ed0fc6163865887df29cc448417f82fe2282065c26f01961c9c06743d9860601d464280cd106d0bfe21f8816830b220c18a887f10be05be18185fd05fe206c0c2827502de150433c42ff902e17f413a8bf91a321fac393877b05fd0f3e0c28816878b391c4358823115e2fbc60b41e1871213540f088b2877f02443fa439f8ff6024442f403b88a600ea1cdc58b0bc608220f9c8351036218c0f988a686a720c4442881703e6217a0f1c83b12ae21a441081e311950d2e62d83c507a50c462d683f3078d0b5624785bf0c7e19843eb89610e92259c1cf847083cf244c0e481e6857f08ec30c429d9112121c44e428d80520c9a123c7771841073e5c08077039d07e62b68efb1a021f42099c20f026623d40fc420f841e19820c0c13101022d320bcc1790b1218842b7818d03d215b20bcc1790b121884148868d11061a442b7818d11d2098434581230d1e1db42b6828d151e060468980b90b5e0a6c0a68885048e0e6a14dc54f0696251a123c58902461a3c31086910ade0634474817904c21a2c3b682911c9e1a34441828d151e06042b68d13017216bc12383730cc21f743bb8c2110f5091e44e88631136222441a8a6904de08cc16487dd048e1dac0a68b6d08510a3644288771c9e18842b68373024602b4142c4410eea21ec3ec8879042b19f443e41798b12188434586910ade0634474868f02461fec0bc88a7118222d4438828518921db20bcc7fb0d1e162431086910ada0dcc2b7817d031a23a4091829b10ca22ac44d82d504ee115c10a8837053a05e43ee4215823a0a3410a84c105ee356a14ec0311166) (ReplayFast.packedGroup 6 0x16441e8f01107619f42df85790fba1f7c3eb81eb0eee013c0fd840f07be133c367405988a6125c02c87dd0fae1f843b587770e921e442158cc91702305423784710a220cfc04980ef0da62c8c57180c08127114c2208b8115c2046a02cc497144a19f402c88c480fb20d406b817f1425016e02d80a71105016e001802910f6125c02d883110f6114c01480ad0162048c43c8497144a0b2413b834f0fba1f5c3f089fd0ed61ddc3a48791022e3324237847119ca0eec1ef80c3080e2c8c3b086e70181016e41a817f04662e14512400390ee000c01ac02910fd000e4188045015a21ec2298535010a02c40918879092e016c348823310be289400187dd0eea1e343b5803480b714d404280b1024621e443d805b00b3114c24b805912ca1f643bf82d108521f6c18c80f708dd016622984970eea1e3402c842b0ed61f7452987db15a9016622984970f1a14443ba8c1501de11041bb805900a22b5408f82cf0de203b429686a280b7114c24b84250cba0d3c51282c907f61f7407687750f1a1dac08d4045815a02c443d8497084a35cc3fd8045106a0eac34883cc808b1fec21280ad0162048c43c887b092e35543b3876b13361f74512869102cd010e1dc889e807b1a44058403582361b4a014c87b0162109401a80ad005235cc24b8691038900d601480b1024621ec01a8179007a041c02182890395010e24b865d056e0c9201ec035084a060c474403581621a44058887b0d1a00d40f68045007900d605880290d1a154c09188790ce621ec31080350caa160c441859302ee10942b58497136e217c05d87df0fc21f8c3df87910d6e05841f4807b0c2a13c4179403581621884212803503ae15b422580431ab50116014887b017a092a01ac03507020e0c0588123008a18841e3856f029223a2022c0b100521a3432d829310f607b405e803d892e041c4db84170fbe220c3df80e8806b00a432d82930cba02c43468177024610942b68571046e17cc310862b0d0631e40a487b7089e359c08389b710be21242c28146805302c43b4887b0c7200f4058812310f2125c32e86910052160c2c486550ca600d442f80130c42356c05d84c10fae1d24237838b102e02e466983e10d5a212408288d91582055c04c83f717b900a6058803d024601140bc86211ab615b42b782250052075c52280b5062100a6014815e808b02c4348887b0c72154c0918879092e10940228f57015a393c02d828d10ee183c3ba885f1062220451281ab046616cc51a87d717263c343a483ec80b7109472785530246125c0838417030e217c09681eb00b60f7c1a2837f0dad011631c80b10d2200f4212807d012615547ac819f0089024e05884250052076c57b8a27025e0a6a03ec0b10d2221ec31c803d092e1094315862d0d0600bc03e8115020203fc04980ad1c9e27f428882b10f1a0aa472b40938c7221ec01e8497084a117c2aa8f59089e09b4049829b0089024e0a687c1055e038203ec0b10c5a18ac0178013084a038c22f855500fa024c53785f081c702c43168691084a076c1b8828b01c6064c33f41db884a393c056863903da02c40918107136e061c43b885f0b0a00720d9c9b7033504b62128e4f0246125c0c3887706e608cc2b68621020e105c0f58f0d0fba1f841ef876b0eee1e4456b811a807b02c434688830d0a048c43c887b084a00f40968f57015a393c2b68373030e21dc30787751841061e2128e4f050a21da096c03d01621a142b780b10d1a1094342803d00861a440918a47042e04bc21189cd0aaa01164db81070599010e091856d0ade291c21181490706151a01ec0b10d1a220c34386850d22048c43c887b092e19742c185890caa194c42f80131dee00d405d87e30d6e00f442482b903c900f609182a1005e0114356812d007a0264474804303ce084a022c0b90b520e8c0e480448177125c600866101760ac42d783fc82c303a42df887c806b16242c181ed082e264c2bb858302c1007643d80b1024621e424b842518ea07ac3ee87df0fae1f841a2876b0f7e1d243c8842b085203a42388c43006a0ec400e859307ad058608380e881db125c60089fd0fba1f5c3f0876b0e921e44215842908de11c41f483bb006a0d04076836115d21d2c373836f0d9603041cc85fb03661ea208dc45308822b7c67240c382fe114c2208ce5171a2b8456f40bb94d2199451287371b51016e3ee87d70fc21dac3a48791085611c44f98c43006a016a059c53710ed02c6212887b017621e404088490046221c24b80b102ba005434d86fd1c76389418680ad0fba1f5c3f18ca90c0e1c6c39786b7126e08c466c40b1884a076c43d80bb10f2009404088490046160c44384970cba07b405880b3061a30e2058c42503b621ec05d8879004a07b40408849110e125c05889c31bc102c643d8887018602b4260842503b602ec43c802503da008c2c1865d073a020442481870f6e05841228369137a0e0c1d78483016200bc0fb88f709a6134424b87e90fb21984332890303be242a061c42503b621ec05d88790046160c04088490186046c443402580460204012411b892e31fc55540c388a2393c2b586d10aaa005205dc1db10f6197421284970176030c2c18c7f0236393c226856a818721ec24b888701761fa43ec8661098e1dfc23783b30cca077c23880c303b614d407b811b0176)))) (q (q (q (ReplayFast.packedGroup 6 0x122c01040599a8e0a5c58d40578b1e05c2028c7dd0fae1cbc3a4847108de0284051839507261b4c29880ea809f2074091882a808b011442f404d8392297427083d2808f256453e40458d321a3c443833b003a0114026858d008d0136347801d008a14ec34c82c9110e013c4058d310099013e34788870592007434c80450a76013c17280f8809f368c404804d8d62186a022c01d0d1e221c2098045078a104445040458d1e221c18180ca803b000c43a40098f0a3402001c0030d3a002400e841910f1007602780030012018422e804500a21f743ef87e30ed61efc35b887d10be013c00e80030d1e221c19d8c53136e140c3fd8883102e16fc115828114aa191c08c86050c0601341ae84050ec21d8c36586c1060e340a026c2810456123c214842f18ca01340448b7506660f6c16a4051891e00740278003001201840228c01082e336c15885331a8a23a2004c045003a1094001805100ae1194145800900462f9421280030d1e0204424804f110e016443488211b4e09d465f8437066a1cfc0d685af12c2106c0c0405990be0ae414f83ac8013002443b403380660992004c879091e000c232801d0516196c347804f110e13541d380090fd204a460b4009891e10943ec877f180211c4158809d0012095430081a10551015e001868f110e39e402b887910ee04a46c280cc80af000c3478045009e109444380811092160402b810705ca062c38581770b35015e42f84250102212411c80030d1e16040118051008a013c32e80570be62eec3928741197e01640bb87f31256206a02cc5891a2207bc0fc40578472000c3478425110e060438587eb0b7e1c9c4028a3b113d01460278882808b013c441801d00a2160c21287b711d221dc001868f003a01443ad8425009e02340bb8887008a21e404080251092160417288f70fd61fa411c87270fb21b4c28a8f05058214c42978b66808b000c00e80510eb639e42c18425009e02343db824502ee0112028c01d084a013c04680030d1e221c011831500a201840c2405190be000c3478887009e0074212808d004621e4028888300061a3c212802310f2123c00e804f011a221c06e805710920e9415c8e3f0fc617f435b825a80af019c02c4051884a39e40d3885f00a205bc450405189aa361c4ac8eaa808b000c3478425003a1edc027808d110e123c63f81810be607b45138193042e084401685eb1b6e21242c0814b182e16bc0438862803b000c34e801c805339cc43f401d80061a6441880450cba1094001868f110e220c014846500c201440408879026600743eb829112c22f940f08eaa80a3000c022883100520184232865d084a1a3c44388491b7a031414887e917ca2ab401181e08053000c3478425110e24dc0148023010221246748581018a1c943f4826311ee01440dd402980061a3c443850310f2015401440518be605f4688404f8d32000a022c0030a0601540018699008a21e4028804f00ad0146001868f110e1a740fa8028809f016c03d8045084a013c028407b808a21e4247865d00061a3c44384510cb61a74014829106a5016e0228879091e000c34788870cba163434e835280af21e4247865d00061a3c443869d03e50146441801310f2123c32e80030d1e221c418887f0bfa0bbc29b87fb06a601c4095404f8b060c82022c0030d32109404080030d3a389442480250d1e221c0f685df084a19743ec80c50d6500a62348029105e20d43fa845507b100a601487ff0ff20c0c5d44029891e015c2a186b910c50076247820f0fae258432e81f303c6135416a8420800b07b450384168007000c02288828007007421e8003005202c4091887910f60014252804f10f9001600e80b1000a1a4443d843d008a000c014812310f2125c212865d00b6217c2c8855502ee1fec08e821f109214cc158866500a21f8c35b86e480b71a44086805911d2002c0b58227003636ac617828b04a9016647481c9057a16a410c8194800b2204014887f10f602c4091887918d21f743bd801d087a000c0148a2d000a21f4252881680a3125c33287e30d6e0014714404f800a21fa01ec30b055900162908004803b00f443d8029000602b400e88490486217c43f83b710ed00d643f88171b62220200ec045110602c4348885f005221fc0228029006a0c542128e4f000602c43488295015a048c43c887b092e21dc40b81c504560a2c02781ff075e01442e38c75003a091c3ee4051892e24bc38287750f1a0674621860c809f21dc0228029006a0c542128e4f01621a4414a80ad0246061c43e85bf003900d62128e4f008a197400180b10d2200a4056812310f221ec24b8289011a132c42f887f11060fa403d8877030e21f41bb867d0b7e338c15f87df03f61b3a007c7f3043e2052001c83101621a44058868d006a013c001802910f60164042845f11061b4418a800f04de3daa007c4971d1a08cc3ee87070da614ac296885f092e150c02886a50d76205c00789e480b302c4091887910f601643ee876b1295016624b8e8c809f011441880b1024621e443d803510fa14843a287dd0cfa220a022c68d0161001624b867d0b7e15e418787dd0fbe1f646708c6502721dec3df81fb047a0d6c1ae80050d4a06fc1bd875f11de17d4264839903d5000e01480b1024621e443d84970cba02b402280850006016c31c807d08a6) (ReplayFast.packedGroup 6 0x1efc67e84910926006c18187eb0f3a26dc2348485000e1fc435b87ab027e05dc03989e31b4e0234412401b90da21a404389d4800f002c031869d0d321a3c4438d410fd21f64003801f00c61a64347800b082a160c11284110a25001e00c88851cba018c347801f0d3a1044171897b08c2010c154810b0406312c003801b06d5021e40a886f0f4a02fc5e740738c860ccc1ff8115018501be031868f110e1354033c05b10ed018e00c8885003e002c03187030d22221c34d81ed071e21e403382f110f5019e2d781070b060822031c019110a018c025869e80c7010c00f813f003222140918411085900be0058885015a07b433b87e90fb221e401788a3114a06c450a402f88a200ba02dc411003d00e63bb8038809b1f743938937110e01bc05c823304e5010e00f858908220632016c9370d16221c005869303da017409887eb0e4e10cc1df823301721fc435b87e90f561ddc38d8879008600b401cc5c30da6148c404402d8466228c45288630ffe24fc078830317f60fc403982010721007e43a8003110a1a2c44388750006221434b846b10f602040018885003221e424384c70071003600e846a8017002c2358003001a21d2005c00b001a0262005c00b11d200b434b80190d2600340408879009a007c242867105621a2c44380550606268444187f10d6e00ec1f3832f0456207c24388188077221c43c805513421fc435b87eb0e4e1c6c181803b107210cc395823313ee09bc106829102fa0534197858916fd00ee0cc8879053a221c02a89a10fd61ddc39383f500ee01e43f886b70e36121c419823313ee09bc0db8cb7007604ec1028e4f004d0156430848710cd00e60408879052a217c01b8830803f1a2c1fc804d001a020443c8295110e00dc006808110f2221c1fc823300aa0134016869700160a54430886310ce21ac22981cf184a00e43ba87e914fa06041b985f3003d00e622989650f02294424c83570686052c43483bd15c900de119826f134204440db89ed0fd61fa40a0871b0efe11c4237803901ea0d2435486eb018200dc0524055801a020434b801910621a4c119868b0075013600680810d162b2201dc553041900b634b868b122e00b42d1861e805b002c47486970d16175400c8693001a0204026802d007501362ea800b001a01340e386970d160064349808111d200ee443887900aa08341198957106620d441c883d0076210202ac01f06e6393c43b8129008d01360068081078e0d542d6401f97ba15b2005c00d0102002c0e4801f122e23ec52e821301521a5c34580bb08b5007e00680810846006443c868b110e007c2638054803f0034040887903921a2c4438c5b0716176c658842300321a4c57a87e90efe220c239809d1aea367431b801f0e72018a006c00d00ce17cc208841310f2312452e8d7501b20274044804d0d2e1a2c47d88870576316c098838b17921fa2026c089001a31246ba841314ba027415888790822019c44280ad00b601343488887017a021c62d40bd8b5e298c57a4087910e02b42f9838b018a11ca02dc00d189229740448411110a02b420988791aea027415880870b5e198c3eb874910f6016c2384087801a31240e48bbd0112104444280ad082621e46ba809d18b60e2c23987830efe1ddc3c6808708a2118c6c381b10c39021e0068c491aea02742098879011210440568c5b071611cc38987e10f061ddc52e80d9000e00ac1a680bd010e019c21d825100d2196c325887b110619f40214089801a31246ba841314ba036400380ff017a022423086950a3e1a740268c5707960f0462d404d9aea297406c804c818b313c33b40b99756099c2048862805f00bc29b4067801a2b04624402f80ea2e52006cc49001a105415284130616006c180802f0d2e05a405c86490c46019c35640b9882200bc18d8413110e0034185816901b6055443c8415054a02744a0831107160fac0618ac908e61dfc3f48af4805f00341528413082a0c2c00d8301021202ec1e38311095a1a3434580d6801b0bdc209800d189207241098411017a03141e98c5b196236742ed83c3078217cc49c802f02d224d408184e1110e030c3498ac90c6e1a040a587eb0e4e032c05c817d106208cc65b8f6b04c5032e208800b070a24f2062cc4904260cdc6248213122e16bc15884110392002c006841305ee054406280cb126a189c188868d01af1ab40868165021d032e44280ad045e221a062cc490426245c006815102aa138420980bd0392002c34784ad07520f1c1c386490816030a05ec1c916ae0d2a006c415017a0b5c6f98213001902f620988790032221417b8c49082210e410982b118ae0b7c18285f3127202ec081831f110e19e43f487d90efe02f41a58c5b07160f0406180ad0bca11ba061c4610a3d02f63f38884817724345f9404d82a2013205cced9040e17740bd40b58fb229a2059ca690cc620e41648866816330d43f487ed0fb21efc4798f42814f00ec43f4047808e305a050c5fd0165026600e8884812722fc43388b9107222043c9881e807b00f4153408d8a46244449f853d072a04dc16181d3057e1c3201bc2c7049100ce01b8032811329746ba810b01b2001a043cc5706ce09f42a840858a4a281203ec2c9044208cc37a407b8a422e641af83b50b921012037c7dd0fae1c9c4b0867b00dd01860dd881080b7)) (q (ReplayFast.packedGroup 6 0x1eec1c9823b04be09740c487af0e92340c00b404d801600444428043000e224c040805b0d1a221c23b836301a61a643b6404380ce013402181b5009a015c02d804f06560242021c04d009e002c00885350086001c19580e700b61a4c44280ad001614d4083812310f226d443d82cd016a04fc3ba8434809f1a64026c0110a6a001c07d805b10ee0044021800b009a062c4418579009e21e40f68425000e290402d8087110a02b403d8235133621ec0b1843480f715e419580b30fba1f7c3eb879d0ef61b4c3df87af03f61d244a78a3714c208cc64481bf00f6005c41f40878022002c02188830af2013c0f6800714820a5400c8087117a20e411986d30f021b244fc87ad0f7a1c943d181fb06f2167c2798be914c22ce40dc408780320044005804d031621e4441804f03da010c2128881010620c2027c8830022002c475404d801607b402180070022290429a8287010e013c6d08019072e08cc4b4804d104d021e347846b0e9a221a027c00700220a1c00581ed02da220c02184250016001c0088a4100b606a412b8825010e221407e804f0cfa02d40f5848b07421f7c3eb87bb0726319411d87af03f61d246448016810f002c008804303522094212805d003221e4408808384660e82008c00710fe020c00881b48107016c43b8011110e048c34780830d16221443e80870a760cac17340878022221c091832b0d1e1a2c442805b1106205c216822b0afa004444380830d16221443e800700160754189818f1101020e008888700fb21d4039c003007901ae349809880230044021c00710fd00460058011110a001c02d846b06061a4c6ac87e907f208cc1ba401186060cac03587eb0fe21c6c39386b700860074008807304de033c03e40738016041c181832b00b6001c41e8d0d0d3220e41df853b10220f9c751892880230cac181806b0fd6010c00e800b020e0754003805b0022127403981ed062a020c04840738016010c083832b003a075402d8699012101be16d88a080870cac181806b0fd21f643f5877b0006001c02d800b008601bc03980811116224c44888891a5e19843318c6114c2109c24982cb047a271a039c87d06560c0c03587e90fb223cc03780430fd601cc418808388c21dec3938303000e1ca417f887e80e70cac181806b0fd21f64479806f00861fac02d807303aa0242039c77b0e4e0c0c195805b000e20f441c843f077e14ec408406f800619cc003800b03da11dc34c82c5016a0082035c00700b6002c30d85b90d3202b2031c8c703aa2022021c7e90fb2000c1818673000e016c00586610cc603441658043010211dc4458893111234bc2138491072a318415f86c280871fa43ec8663056223cc3f5832b00b620c45a3804308a21184056805b1b1221da021c5770cb6001c1448b4700860c546248c8300d60e6a021c67300b6001c005889f0ba6201434c8400807b1a2c44240398d2e026201bc68b0006221434b800b0d26006400388871b06217c18188310a3a186a00fc89505ba223200dc8850006104443a40078086001c01c85af0036007c2c1814b06ca1044016c1d9011608b40c9401b805a00e42d780070086002c14a8107110a11ac349805d0d2e19c40f6839710f212143458093110e131c33b87eb0f3a220c01b801a805b010c016800b007200f408388850aee1a4c003819a805b002c01c803d020e221400f868b110e1a4c0f6805d10f211ac02180070d2e024c26386770fe21adc3f5879d072e0ac4208802d11060bac00d826d06060cbc6d3822b009b16c4412403d807216bc0038043003e160c0a5854d06ca07c40ba841103b100e601c8583003e001c0218c49082219fc0c8814506ce10c432d803d05b20ce462f403d8072160c00f80070086104433f814506ce0e2420a8c4903b20e3c0268063001601bc3458611095200f2037c2e9122a1a7a026c01f0822007c01c85830086001c34d80c906ca21e434988850d1a004c031808b045a05f41c48193025e07644a4864915ee0e1401584ad0106013414180d501be0aaa026c0ad009a02ca01cc01f0042021c0378693110a01cc33087dd0d1a221c2c3806300720cac044887a80731c9c0038043003e002c149883103c625b41198433007207ca044c06f0d36001c0378693110a0bc4263800b106221b41198350810f001c037869300e6161c021801f049e1a341a9888680e711a40378693110a161c03180070086007c52b848b1072207c119815904e201cc127868d10ce221c181831680e711a4031806f0d26221452b8007091620e4021881f02b208cc105869b10cd01be0058007008606ca031c68f0016007c34c8695000e010c03185830d3a0f240458389028a0d94624822d03b212a41934063803e10441c788790d1e221c005869903da11ac00380430d3a04c40de88830fd602c43ce882f003720543e1886c800f007c0058019110a006c0038020803716bc08385830639001e23480630d1e221c021801f027e1a740bb80190d32002c0f68461110a090c14a806f1a821fac3f487ed0fe21c9c3ec87bf0d6e33f424284910926001c02d80670036160c5a48415063a2be40b9817d0a9e0d9c2f7866303a22f3c3478887060609a403a88830fe608ac039401b80c61a6444180630d1e221c14a800b0086090c00c8885003e1a6434e81ed00de35043f487d90fda) (ReplayFast.packedGroup 6 0x104443402f805e1a2c443801100830e7c0054037800200142238848806322140058887000a21243f886b7102e1fec4ae885e805f22140088025800200144248411088d00663c8878e802300040088013813601a400c8012802301f40058001000a2124443802b03aa009443c84c700220014005800f110e00ac0ea80530f6a00943498879098e14fa015c0051092221c007800b05c221e426380290db500660ee8c48802f005c43c4011910a1db40018010802f002c443888310ee21d4053887c802333b4430400f8016001400786930022005c2f981ed00321624015858305161a2c20c8581110e21e42638aad0fd21cc40178d2500ca0bb2017c005109208e40d68cb305320ac412a402b801e1a2c0088411083221e4005856b000a212444384c710ea121c3c78b5d0f1500662f9869303da001448c81d70ade0e0c20c80b703d1005e008800f002e160c151875c802f003c34988830022003c00580051092006400b85550e7215dc345888711ee1fa43f6877f0f7e03a420c887910ea121c26384710db6123443e80a3174a170200bc011001e0064005856b000a212420c88790d16221c2638875090e1e3c00b878a80331044008401792c21d5c42f4011802e21da007c01710ee0044000869f00321624009858300222214001800b0002001409188790916003c04d8883111e16fc13c400f824600642c488790022003a00cc011110a000c0058001000a21242aa8019051225b434f88610ffa386c24f81231a9e21e200cc555002200640918879001f217c442800b091605dc00080051092051c007865112e500864428003000200144248e1b015d0066000869e802f005c04c8693110610f400b8001004235cc0028849003221e4005819708ce314c43a84870f1e1e343ca877f0d6e11c43fd881700b2217a010c017000210f4727869311060a2c00c88790016065c00288490d16221c2c08aab0db6011c06687eb0fd21fbc1a3837300e201dc03c87270e621e440e18115005615c40be8b1300420bd41ea885f065a00bc2018489185100be11c85ed0532050c35481af013d0086145801910f21a2c4438017000210f472780050b020334038800b032e212455587ef0f22070c08a802b0fd21dfc39887eb0e4e011c1b9832309f20082015c58911d9008608a80051092000433f856d02fa188c63c8b130226027423885ed065a015200cc01702460574000869f0016065c0918887000a21240008aab0fda1efc3f58777002e10f40108e4f02ba006402e8309123a010420f844108860db41b98071127a004c4db802f0ca62b3404b802b00ca103447d8f26805f247449e805d0082220c000865b0cfe270448c856d025e03a4311808f0b5e16d2010c0170246057444380010016065c21e800510922aac01087eb0eee396a010c7ef0f221fa439887eb0eee1c9c21e8017000235cc091888708d2002c0cb800510923a040b380030886300c24a8c43110a1b6c03b808500ba20142c1827a8033221c000800b032e10f4002884904da0a241458d730b022aac11c83310fd61fbc3f88a2900ea01e43b587270eee1e4435b84410ff2220c3f98bb10db6125469e8b9b068e0ad41f24017802e048c443800104a610f40484017800a094c21e80011092006400b8021083a160c12684488043094c005843d07e60064002884910f2094c21e800b0002221423f848b004205e40bb8cdb001e1f743f187770d6e170c65f87f8804321e40058885091600140cb83a7110d0066129800b0032007e22b87fa8033361400c401b84720ae42d9848b00a2199a00cc00510f2002c21e8001182a1dd43bb87d90fd6006401881ed110230d4443868b08fe0b74442401990f2002c60a877d0e5a0014424817713b6217a00bc6930023012c442400d829e1fa2005c00110f5001e349801a8003003434c8abb08d61974347888708c2002c000872918a612ea000c00b08c21a3c443846b000a2124008800717ca09842c08ce904da062c000401180161a3c443846b000a212429d858119d224dc209800190f2305c3f587e90e4e000449587f480171a3c4438005109206ec4188abb10be002c40b888303aa10f4002884908d60ae4347888705fa14d40bb823917361d0c39f872712c230fc4aa8b2d182e160c031887901560c72005c85f1106002c2088005109211ac347888705fa0ae420988790022206c01f889e80230ae417e84d5182e33bc3f885bf0d6e0f42005c85f0d1e221c002884904ea018409f8176800f11ac32e868f008a1aba002c0170d36016c00c80ad002e0014003800b0d22221c72887eb0ef6220c00888bb04d63702008c019006e2214005805b000e005c3488887015a39443f487d90022008400c8037110a002c02d8007002e1a4444380ad1ca21fa43ec82dd11010016002885f00720064002805b003e00dc42f869b0d22221c209802e806f00145e9401f800a007c5e98884803f0014003865d10be048434d869106b1006634e8017800a217a008c00300160204449801f111500160028003110a004429a8036800b010c0408879002214d4003800b11262244002865d0d26006423581ed112a20cc446860b0105001602d8043000e22440058893010221e40088a410a6a2214083804d03da225419485790d1e2234567876d003e02d40f583a118ca00143ef87d70e82))) (q (q (ReplayFast.packedGroup 5 0x3c00f8777002d00664d687f10d6e09bc15982050fd61ddc198807700f20be46b98016801f163400288490522068c0a68a3c8007000c007401787ba009a001c003002a0034003800b000a048c43c8883002e00642c1808b0d16051444283651c4a00b42d780b50e82079200cc005109200340038883003220bc40a886904e21f4c01e4019801a001c44183e7003a20ec4088019007900760068007002a001442480010246220c00583e705f221e467482b3003a0bec5cd832f04ae208411482230d162214391848b1ea62e0c31f85270719007600288490e82053c01e401790fe003400380051092220c2a9868b110a379c712814f0e8213ba001c00f0d16003c091800310f100560038001000a212400b80250029005e00e8411002e154c011858d124e3d5c010401d804a001420880170aa6008c43c800719d2002c44384c7155a1fac01486d2802f21fc00e8025001f001c000800e80072214001801710c10096208807c803b217c0038831000a21240058411003a160439c812710e9007620881230d161ce40104019800a212417c80071c4a00fa00bc00510920be400680070016000c24588951066069440c401385fa2c22008c00710610036349888500d61a34443801100ae1044003800b0002001442480ad077e0034555401180021a34003800f800a3652003c0070d262214009801c800f003c0058013004621e43aa800f0026008c43c801103da001c441800b0002001442480190aaa21d47278003110a1a2c4438017159219dc42f887f05fa116405085350fd61fa4440840310ee1dac5a281c11c8208fc12081348033003c00c80111106001401a88488033163400980990d1600aa009c0070002004a003c025082221d4003800f004a01cc2088018800f0094003800f0002001442486930d1a1f9413f8885110e0494011800310c20734676402f800202b2012c037110a1a2c0204007801e002c0178885004a001c0188123008601bc43540438002002c008802f110a00940038005109200c409188790916010c0568abb086a13b43ba4031801e00440178025000e221c0008005015a00c46fd4025805e221400780050006004418a805f004a2212017c68b000a212411c817700220174007869303da0004443858101e60f3c0fe401190be003c008802f004621e43fd8045000a21240058001018d01160178874804322140108003093d00660118879001600040028849110e0064263856b090e01543fe82fd023a03940e140198016008c43c8887098e15ac00284a100321fba021c00100060014424886112e61f843c8800b0ffa04746b980ad0a2100be208802e8083) (ReplayFast.packedGroup 4 0x157443f40038016065c3bd87770006001c0028ce90882114422986d10da60fbc0b8857710fe21f42ad89888003001442482f9002209bc0098727158e05f400581970eee000c0008589001209842b88373161a1102004c009110e000c0bc800510920be400880130e4e048c43c86310016065c00688831012006c01e4013801600144248009110e048c43c801105661f744af803c801f005443b40098022001442482b305f200540038ce9001a000400787330fd60a646ac8a21035a01b42f981ed123200242d6400f802a21dc008800f04de001442482b30e3628f40a982f90e4e001c674824900662eac0058003033200540008197002626b43f487f10d6e0fc400b8019084a2bb42928ae6802f0044137800510920be4005800d056626b43f886b7065e08744e581150e36003c51e815b0e4e2fa40038ce91756081444183f1157e065c0be8aff00e2053412480490ce6000c00a8001052202540d1845108c6162422c80230075003e43e80051092005c555800f0fd5005e00a802e801f00441378007000a33a43938bab02fa1c6c00b884905660be4001801500022aac10d87f1001e1adc60f401780160044137800510920acc17c80030332001c6748197135a0cc43f587e90fe201e403b89ed0e361cc435b817d040a0a64197813d043a)) (q (ReplayFast.packedGroup 2 0x212400186910d2e221c442869b061a19ec3f4814f1062094c09f82590975000e0028849032e007c3fd8075000621e40918887061a19ec3f587770885000e0028849182a1ddc3f58003135a221a001c6910003217c00780130eee002c0cb84350002001442482f9002209bc0098727158e001c67480030da6) (ReplayFast.packedGroup 0 0x401c8abb000201fc0cb8001000a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h58 h59 h60 h61 h64 h91 h100 h105 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have good : Claims4 f s1825355 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4023,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1122 7),Z2019,Z2813⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R Z4108 u36 36) u100 100),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,Z1392,(R u105 Z2320 105),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z717 71),(R u27 Z1540 27),Z2434,Z3500⟩,⟨Z902,Z1786,Z2674,Z3735⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4041,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1170,(R u121 (R u105 Z2109 105) 121),Z2843⟩,⟨⟨Z596,Z4126,Z596,Z596⟩,Z1457,Z2348,Z3317⟩,⟨(R Z761 u8 8),(R Z1581 u91 91),(R u57 Z2490 57),Z3570⟩,⟨Z993,Z1886,Z2729,Z3784⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z4059,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u57 Z1235 57),(R (R Z2191 u41 41) u59 59),(R Z2881 u64 64)⟩,⟨⟨(R u6 Z638 6),Z4145,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,Z2382,Z3373⟩,⟨(R u1 Z808 1),(R u1 Z1647 1),(R Z2567 u58 58),Z3615⟩,⟨Z1039,(R u70 Z1935 70),Z2765,Z3830⟩⟩,⟨⟨⟨Z453,Z4091,Z453,Z453⟩,(R u27 Z1336 27),(R u124 Z2261 124),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4167,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1514,Z2411,Z3425⟩,⟨Z872,(R (R Z1716 u2 2) u36 36),(R Z2616 u59 59),Z3689⟩,⟨Z1079,(R u7 Z1973 7),Z2791,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),Z2039,Z2818⟩,⟨⟨Z540,Z4113,Z540,Z540⟩,(R u124 Z1416 124),Z2331,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z726 71),(R u27 Z1545 27),Z2440,Z3517⟩,⟨(R u27 Z916 27),(R (R Z1796 u67 67) u100 100),(R u124 Z2682 124),Z3756⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4046,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1178,(R (R Z2138 u41 41) u58 58),Z2847⟩,⟨⟨Z609,Z4131,Z609,Z609⟩,(R (R Z1477 u89 89) u125 125),Z2359,Z3321⟩,⟨Z781,(R Z1586 u91 91),(R u57 Z2499 57),Z3577⟩,⟨Z1002,(R Z1900 u69 69),(R (R Z2748 u113 113) u125 125),Z3801⟩⟩,⟨⟨⟨Z421,(R (R Z4078 u36 36) u100 100),Z421,Z421⟩,(R Z1292 u58 58),(R u105 Z2198 105),(R u128 Z2887 128)⟩,⟨⟨(R u6 Z647 6),Z4149,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1494,Z2386,Z3380⟩,⟨(R u65 Z830 65),(R u1 Z1659 1),Z2586,Z3620⟩,⟨Z1048,(R u70 Z1944 70),Z2770,Z3839⟩⟩,⟨⟨⟨Z463,Z4095,Z463,Z463⟩,(R (R u27 Z1347 27) u59 59),Z2276,(R (R Z3183 u58 58) u61 61)⟩,⟨Z682,Z1519,Z2415,Z3443⟩,⟨Z878,(R (R Z1741 u66 66) u100 100),Z2627,Z3708⟩,⟨(R u70 Z1093 70),(R u7 Z1978 7),Z2800,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4032,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1148 71),(R u121 (R u105 Z2093 105) 121),Z2824⟩,⟨⟨Z574,Z4117,Z574,Z574⟩,(R u124 Z1421 124),Z2337,(R u128 (R u124 Z3297 124) 128)⟩,⟨(R u71 Z732 71),Z1550,(R Z2458 u64 64),Z3524⟩,⟨Z937,Z1860,(R Z2696 u100 100),Z3762⟩⟩,⟨⟨⟨Z368,(R (R Z4051 u36 36) u100 100),Z368,Z368⟩,(R Z1213 u72 72),(R u105 Z2145 105),Z2854⟩,⟨⟨Z619,Z4135,Z619,Z619⟩,Z1481,Z2366,Z3333⟩,⟨(R Z791 u72 72),(R Z1610 u64 64),(R u57 Z2506 57),Z3591⟩,⟨Z1013,(R u6 Z1912 6),Z2754,Z3816⟩⟩,⟨⟨⟨Z431,Z4082,Z431,Z431⟩,Z1307,Z2223,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z653 6),Z4154,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1500,Z2390,Z3386⟩,⟨Z849,(R u65 Z1679 65),(R (R Z2592 u113 113) u122 122),Z3642⟩,⟨Z1057,(R u70 Z1951 70),Z2782,Z3861⟩⟩,⟨⟨⟨Z474,Z4100,Z474,Z474⟩,(R u27 Z1377 27),(R (R Z2299 u41 41) u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z694 7),Z1530,Z2422,Z3469⟩,⟨Z886,(R (R Z1745 u66 66) u100 100),(R (R Z2644 u113 113) u123 123),Z3715⟩,⟨(R u70 Z1100 70),(R u71 Z1997 71),Z2805,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4037,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u121 (R u105 Z2102 105) 121),Z2835⟩,⟨⟨Z578,Z4122,Z578,Z578⟩,(R Z1450 u61 61),Z2342,(R u128 (R u124 Z3307 124) 128)⟩,⟨Z751,Z1563,(R u128 Z2469 128),Z3564⟩,⟨Z951,(R Z1875 u5 5),Z2712,Z3775⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4055,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 (R u27 Z1229 27) 57),Z2158,Z2859⟩,⟨⟨(R Z628 u69 69),Z4140,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1485,Z2376,Z3341⟩,⟨(R u1 Z800 1),(R u128 Z1620 128),Z2548,Z3602⟩,⟨(R Z1025 u5 5),(R u6 Z1921 6),Z2759,Z3826⟩⟩,⟨⟨⟨Z440,Z4086,Z440,Z440⟩,(R (R Z1319 u89 89) u122 122),Z2236,(R u124 Z3098 124)⟩,⟨⟨(R u70 Z667 70),Z4160,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1509,Z2398,Z3413⟩,⟨Z860,Z1698,Z2606,Z3663⟩,⟨(R u6 Z1069 6),(R u7 Z1965 7),Z2786,Z3874⟩⟩,⟨⟨⟨(R u27 Z493 27),(R (R Z4104 u36 36) u100 100),(R u27 Z493 27),(R u27 Z493 27)⟩,(R u27 Z1383 27),(R u105 Z2309 105),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z701 7),(R u27 Z1535 27),Z2429,Z3491⟩,⟨(R Z896 u66 66),Z1763,Z2648,Z3721⟩,⟨(R u7 Z1113 7),(R u71 Z2003 71),Z2809,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4024,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1126 7),Z2025,Z2814⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R Z4109 u36 36) u100 100),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1413,(R Z2326 u125 125),(R u128 Z3245 128)⟩,⟨(R u71 Z720 71),(R u27 Z1541 27),Z2435,Z3505⟩,⟨Z905,Z1789,(R u124 Z2675 124),Z3737⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4042,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1172,(R u105 Z2112 105),Z2844⟩,⟨⟨Z599,Z4127,Z599,Z599⟩,Z1462,Z2351,Z3318⟩,⟨Z769,(R Z1582 u91 91),(R u57 Z2493 57),Z3572⟩,⟨Z999,Z1890,Z2730,Z3786⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4061,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1269,(R (R Z2193 u41 41) u59 59),(R Z2883 u64 64)⟩,⟨⟨(R u6 Z641 6),Z4146,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1491,Z2383,Z3375⟩,⟨(R u1 Z811 1),(R u1 Z1650 1),Z2579,Z3616⟩,⟨Z1041,(R u70 Z1938 70),Z2766,Z3833⟩⟩,⟨⟨⟨Z457,Z4092,Z457,Z457⟩,(R (R u27 Z1344 27) u59 59),(R u124 Z2265 124),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z676 70),Z1516,Z2412,Z3434⟩,⟨Z873,Z1725,(R Z2618 u59 59),Z3690⟩,⟨(R u70 Z1086 70),(R u7 Z1974 7),Z2792,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4028,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),(R (R Z2060 u72 72) u100 100),Z2819⟩,⟨⟨Z550,Z4114,Z550,Z550⟩,(R u124 Z1417 124),Z2332,(R u128 (R u124 Z3291 124) 128)⟩,⟨(R u71 Z727 71),(R u27 Z1546 27),Z2442,Z3519⟩,⟨(R Z921 u3 3),Z1852,(R u124 Z2684 124),Z3758⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4047,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1181,(R (R Z2140 u41 41) u58 58),Z2849⟩,⟨⟨Z610,Z4132,Z610,Z610⟩,(R Z1478 u125 125),Z2361,Z3327⟩,⟨Z784,Z1587,(R u57 Z2502 57),Z3578⟩,⟨Z1003,(R Z1901 u69 69),(R (R Z2751 u113 113) u125 125),Z3803⟩⟩,⟨⟨⟨Z424,Z4079,Z424,Z424⟩,(R Z1293 u58 58),Z2201,(R u128 Z2890 128)⟩,⟨⟨(R u6 Z648 6),Z4151,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1496,Z2387,Z3382⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1670 65),(R (R Z2588 u113 113) u122 122),Z3632⟩,⟨(R Z1051 u69 69),(R u70 Z1947 70),Z2771,Z3840⟩⟩,⟨⟨⟨Z466,Z4096,Z466,Z466⟩,(R (R u27 Z1348 27) u59 59),Z2278,(R (R Z3184 u58 58) u64 64)⟩,⟨Z686,Z1525,Z2419,Z3445⟩,⟨Z880,(R (R Z1742 u66 66) u100 100),Z2630,Z3710⟩,⟨(R u70 Z1095 70),(R u71 Z1988 71),Z2801,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4034,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u71 Z1150 71),(R u121 (R u105 Z2096 105) 121),Z2830⟩,⟨⟨Z575,Z4118,Z575,Z575⟩,(R Z1422 u91 91),Z2339,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z735,(R u27 Z1552 27),(R Z2459 u64 64),Z3531⟩,⟨(R (R Z945 u67 67) u91 91),Z1866,Z2700,Z3763⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4052,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u27 Z1220 27) 57),(R u105 Z2148 105),Z2855⟩,⟨⟨Z622,Z4136,Z622,Z622⟩,Z1482,Z2368,Z3335⟩,⟨Z792,(R Z1612 u64 64),Z2511,Z3593⟩,⟨Z1015,(R u6 Z1915 6),Z2755,Z3817⟩⟩,⟨⟨⟨Z433,Z4083,Z433,Z433⟩,Z1309,Z2224,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,Z1502,Z2392,Z3388⟩,⟨Z854,(R u105 (R u65 Z1681 65) 105),Z2594,Z3645⟩,⟨(R u6 Z1060 6),Z1952,Z2783,Z3866⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4101,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1378 27),(R (R Z2302 u41 41) u61 61),Z3211⟩,⟨(R u7 Z695 7),Z1531,Z2424,Z3472⟩,⟨Z889,Z1746,(R Z2645 u123 123),Z3716⟩,⟨(R u70 Z1102 70),(R u71 Z1999 71),Z2806,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4038,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),(R u121 (R u105 Z2104 105) 121),Z2836⟩,⟨⟨Z579,Z4123,Z579,Z579⟩,(R Z1451 u61 61),Z2343,(R u128 (R u124 Z3308 124) 128)⟩,⟨Z755,Z1564,(R u128 Z2471 128),Z3566⟩,⟨Z952,Z1880,Z2713,Z3776⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4056,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u27 Z1231 27) 57),(R Z2169 u122 122),Z2862⟩,⟨⟨(R Z632 u69 69),Z4141,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1486,Z2377,Z3352⟩,⟨(R u1 Z802 1),(R u128 Z1629 128),(R Z2562 u58 58),Z3603⟩,⟨(R Z1027 u5 5),(R u6 Z1923 6),Z2760,Z3827⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4088,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1320 u89 89) u122 122),(R u124 Z2252 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R u70 Z668 70),Z4161,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1510,Z2399,Z3415⟩,⟨Z863,Z1701,Z2607,Z3665⟩,⟨(R u6 Z1073 6),(R u7 Z1967 7),Z2787,Z3875⟩⟩,⟨⟨⟨(R Z496 u3 3),(R (R Z4105 u36 36) u100 100),(R Z496 u3 3),(R Z496 u3 3)⟩,Z1386,Z2311,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z704 7),Z1537,Z2430,Z3495⟩,⟨(R Z897 u66 66),(R (R Z1768 u3 3) u36 36),Z2651,Z3722⟩,⟨(R u7 Z1116 7),(R u71 Z2004 71),Z2810,(R (R Z4020 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4025,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),(R (R Z2033 u8 8) u36 36),Z2815⟩,⟨⟨Z527,(R (R Z4111 u36 36) u100 100),Z527,Z527⟩,(R u124 Z1414 124),Z2329,(R u128 Z3246 128)⟩,⟨(R u71 Z721 71),Z1543,Z2437,Z3509⟩,⟨(R u27 Z907 27),(R (R Z1794 u67 67) u100 100),Z2677,Z3739⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4043,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1174,Z2117,Z2845⟩,⟨⟨(R Z601 u5 5),Z4128,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1468,Z2357,Z3319⟩,⟨Z772,(R Z1583 u91 91),(R u57 Z2496 57),Z3574⟩,⟨Z1000,Z1892,Z2736,Z3787⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z4062,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1275,(R (R Z2194 u41 41) u59 59),(R Z2884 u64 64)⟩,⟨⟨(R u6 Z642 6),Z4147,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1492,Z2384,Z3376⟩,⟨(R u65 Z821 65),(R u1 Z1653 1),Z2580,Z3617⟩,⟨Z1043,(R u70 Z1940 70),Z2767,Z3835⟩⟩,⟨⟨⟨Z459,Z4093,Z459,Z459⟩,(R (R u27 Z1345 27) u59 59),(R u124 Z2268 124),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z677 70),Z1517,Z2413,Z3439⟩,⟨Z875,Z1727,(R Z2619 u59 59),Z3696⟩,⟨(R u70 Z1089 70),(R u7 Z1976 7),Z2796,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4030,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1142 71),(R (R Z2062 u72 72) u100 100),Z2821⟩,⟨⟨Z568,Z4115,Z568,Z568⟩,(R u124 Z1419 124),Z2333,(R u128 (R u124 Z3295 124) 128)⟩,⟨(R u71 Z729 71),(R u27 Z1547 27),Z2444,Z3521⟩,⟨Z928,Z1854,(R u124 Z2688 124),Z3759⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4049,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1184 u8 8),(R (R Z2141 u41 41) u58 58),Z2850⟩,⟨⟨Z612,Z4133,Z612,Z612⟩,(R (R Z1479 u89 89) u125 125),Z2363,Z3328⟩,⟨(R Z789 u72 72),Z1599,(R u57 Z2503 57),Z3579⟩,⟨Z1004,(R Z1904 u69 69),(R (R Z2752 u113 113) u125 125),Z3805⟩⟩,⟨⟨⟨Z425,Z4080,Z425,Z425⟩,(R Z1294 u58 58),(R u105 Z2207 105),Z2908⟩,⟨⟨(R u6 Z650 6),Z4152,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1497,Z2388,Z3384⟩,⟨Z845,(R u65 Z1673 65),(R (R Z2589 u113 113) u122 122),Z3635⟩,⟨(R Z1053 u69 69),(R u70 Z1949 70),Z2776,Z3841⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4097,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1375,Z2280,(R u128 Z3198 128)⟩,⟨(R u7 Z688 7),Z1526,Z2420,Z3446⟩,⟨Z882,(R (R Z1743 u66 66) u100 100),(R (R Z2641 u113 113) u123 123),Z3712⟩,⟨(R u70 Z1097 70),(R u71 Z1991 71),Z2802,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4035,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1152 71),(R u121 (R u105 Z2098 105) 121),Z2832⟩,⟨⟨Z576,Z4119,Z576,Z576⟩,Z1428,Z2340,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z739,(R u27 Z1553 27),(R Z2460 u64 64),Z3546⟩,⟨(R (R Z949 u67 67) u91 91),Z1869,Z2703,Z3764⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4053,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1223 57),(R u105 Z2150 105),Z2856⟩,⟨⟨Z625,Z4138,Z625,Z625⟩,Z1483,Z2372,Z3337⟩,⟨(R u1 Z795 1),(R Z1613 u64 64),Z2541,Z3595⟩,⟨Z1019,(R u6 Z1918 6),Z2757,Z3823⟩⟩,⟨⟨⟨Z434,Z4084,Z434,Z434⟩,(R (R Z1317 u89 89) u122 122),Z2227,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u70 Z661 70),Z4157,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1506,Z2394,Z3390⟩,⟨Z856,(R u105 (R u65 Z1684 65) 105),Z2600,Z3651⟩,⟨(R u6 Z1063 6),Z1958,Z2784,Z3868⟩⟩,⟨⟨⟨(R u27 Z484 27),(R (R Z4102 u36 36) u100 100),(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1380 27),Z2306,Z3231⟩,⟨(R u7 Z697 7),Z1533,Z2425,Z3488⟩,⟨(R Z892 u66 66),Z1757,(R (R Z2646 u113 113) u123 123),Z3718⟩,⟨(R u70 Z1103 70),(R u71 Z2000 71),Z2807,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4039,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R u121 (R u105 Z2106 105) 121),Z2838⟩,⟨⟨Z580,Z4124,Z580,Z580⟩,(R Z1453 u61 61),Z2345,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z758,Z1575,Z2474,Z3568⟩,⟨Z976,Z1883,(R Z2721 u61 61),Z3778⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4057,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u27 Z1232 27) 57),Z2170,Z2863⟩,⟨⟨Z633,Z4142,Z633,Z633⟩,Z1487,Z2378,Z3353⟩,⟨(R u1 Z804 1),Z1640,(R Z2563 u58 58),Z3613⟩,⟨Z1035,(R u6 Z1924 6),Z2761,Z3828⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4089,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u27 Z1324 27),(R u124 Z2255 124),Z3158⟩,⟨⟨(R u70 Z670 70),Z4163,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1512,Z2401,Z3417⟩,⟨(R Z866 u2 2),Z1710,Z2610,Z3666⟩,⟨(R u6 Z1074 6),(R u7 Z1968 7),Z2788,Z3876⟩⟩,⟨⟨⟨Z507,(R (R Z4106 u36 36) u100 100),Z507,Z507⟩,Z1387,(R u105 Z2313 105),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u7 Z706 7),Z1538,Z2431,Z3496⟩,⟨Z898,(R (R Z1769 u3 3) u36 36),Z2654,Z3724⟩,⟨(R u7 Z1118 7),Z2005,Z2811,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R (R Z2034 u8 8) u36 36),Z2817⟩,⟨⟨Z528,(R (R Z4112 u36 36) u100 100),Z528,Z528⟩,Z1415,Z2330,(R u128 Z3247 128)⟩,⟨(R u71 Z723 71),Z1544,Z2439,Z3510⟩,⟨(R u27 Z913 27),(R (R Z1795 u67 67) u100 100),(R u124 Z2678 124),Z3746⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4044,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1176,Z2135,Z2846⟩,⟨⟨(R Z602 u5 5),Z4130,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1476 u89 89) u125 125),Z2358,Z3320⟩,⟨Z778,(R Z1585 u91 91),(R u57 Z2497 57),Z3575⟩,⟨Z1001,Z1895,(R (R Z2747 u113 113) u125 125),Z3789⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4077,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1291 u58 58),(R Z2195 u59 59),(R Z2885 u64 64)⟩,⟨⟨(R u6 Z644 6),Z4148,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1493,Z2385,Z3378⟩,⟨(R u65 Z824 65),(R u1 Z1656 1),Z2583,Z3619⟩,⟨Z1045,(R u70 Z1941 70),Z2768,Z3837⟩⟩,⟨⟨⟨Z460,Z4094,Z460,Z460⟩,(R (R u27 Z1346 27) u59 59),(R Z2271 u100 100),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u70 Z679 70),Z1518,Z2414,Z3441⟩,⟨Z876,Z1736,Z2626,Z3707⟩,⟨(R u70 Z1091 70),(R u7 Z1977 7),Z2797,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4031,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u71 Z1146 71),(R (R Z2063 u72 72) u100 100),Z2823⟩,⟨⟨Z569,Z4116,Z569,Z569⟩,(R u124 Z1420 124),Z2335,(R u128 (R u124 Z3296 124) 128)⟩,⟨(R u71 Z730 71),Z1549,(R Z2456 u64 64),Z3522⟩,⟨Z931,Z1858,(R u124 Z2691 124),Z3760⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4050,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1210 u72 72),(R (R Z2142 u41 41) u58 58),Z2853⟩,⟨⟨Z616,Z4134,Z616,Z616⟩,(R (R Z1480 u89 89) u125 125),Z2365,Z3331⟩,⟨(R Z790 u72 72),(R Z1609 u64 64),(R u57 Z2505 57),Z3589⟩,⟨Z1006,Z1905,Z2753,Z3806⟩⟩,⟨⟨⟨Z428,Z4081,Z428,Z428⟩,Z1306,(R Z2221 u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z651 6),Z4153,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,Z2389,Z3385⟩,⟨Z847,(R u105 (R u65 Z1675 65) 105),(R (R Z2591 u113 113) u122 122),Z3641⟩,⟨(R Z1054 u69 69),(R u70 Z1950 70),Z2780,Z3854⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4098,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u27 Z1376 27),(R (R Z2297 u41 41) u61 61),(R u128 Z3199 128)⟩,⟨(R u7 Z691 7),Z1529,Z2421,Z3456⟩,⟨Z884,(R Z1744 u66 66),(R (R Z2642 u113 113) u123 123),Z3713⟩,⟨(R u70 Z1099 70),(R u71 Z1994 71),Z2803,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4036 u36 36) u100 100),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1153 71),(R u121 (R u105 Z2100 105) 121),Z2833⟩,⟨⟨Z577,Z4121,Z577,Z577⟩,Z1431,Z2341,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z749,Z1562,(R Z2461 u64 64),Z3563⟩,⟨(R (R Z950 u67 67) u91 91),(R Z1874 u5 5),Z2707,Z3765⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4054,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1225 57),(R u105 Z2152 105),Z2857⟩,⟨⟨(R Z627 u69 69),Z4139,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1484,Z2374,Z3339⟩,⟨(R u1 Z798 1),(R u128 Z1617 128),Z2547,Z3596⟩,⟨Z1022,(R u6 Z1920 6),Z2758,Z3825⟩⟩,⟨⟨⟨Z437,Z4085,Z437,Z437⟩,(R (R Z1318 u89 89) u122 122),Z2230,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u70 Z664 70),Z4158,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1508,Z2396,Z3412⟩,⟨Z858,Z1693,Z2604,Z3661⟩,⟨(R u6 Z1067 6),(R u7 Z1962 7),Z2785,Z3873⟩⟩,⟨⟨⟨(R u27 Z490 27),(R (R Z4103 u36 36) u100 100),(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1381 27),(R u105 Z2307 105),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z700 7),Z1534,Z2427,Z3489⟩,⟨(R Z894 u66 66),Z1760,Z2647,Z3719⟩,⟨Z1110,(R u71 Z2002 71),Z2808,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4040,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1168,(R u121 (R u105 Z2107 105) 121),Z2839⟩,⟨⟨Z590,Z4125,Z590,Z590⟩,Z1456,Z2346,(R u128 Z3314 128)⟩,⟨(R Z760 u8 8),Z1576,Z2483,Z3569⟩,⟨Z979,Z1884,(R Z2722 u61 61),Z3780⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4058,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1234 57),Z2179,(R Z2880 u64 64)⟩,⟨⟨(R u6 Z635 6),Z4143,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1488,Z2381,Z3372⟩,⟨(R u1 Z806 1),(R u1 Z1644 1),(R Z2566 u58 58),Z3614⟩,⟨Z1037,(R u6 Z1925 6),Z2764,Z3829⟩⟩,⟨⟨⟨Z450,(R (R Z4090 u36 36) u100 100),Z450,Z450⟩,(R u27 Z1333 27),(R u124 Z2259 124),Z3178⟩,⟨⟨(R u70 Z673 70),Z4164,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1513,Z2410,Z3424⟩,⟨(R Z868 u2 2),(R (R Z1715 u2 2) u36 36),(R Z2615 u59 59),Z3670⟩,⟨(R u6 Z1077 6),(R u7 Z1971 7),Z2790,Z3877⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),(R (R Z4107 u36 36) u100 100),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1389,(R u105 Z2315 105),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z714 71),(R u27 Z1539 27),Z2433,Z3498⟩,⟨(R u27 Z900 27),Z1784,Z2660,Z3733⟩,⟨(R u7 Z1120 7),Z2011,Z2812,Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825355 ok1825355)
