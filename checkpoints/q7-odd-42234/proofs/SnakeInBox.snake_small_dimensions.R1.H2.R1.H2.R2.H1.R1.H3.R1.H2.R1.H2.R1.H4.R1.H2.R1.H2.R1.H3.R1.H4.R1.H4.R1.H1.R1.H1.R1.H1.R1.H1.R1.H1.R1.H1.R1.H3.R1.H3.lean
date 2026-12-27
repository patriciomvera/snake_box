import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (node (lf 792726454291169416) (lf 125357748158536) (lf 792726454291169416) (lf 792726454291169416)) (lf 141300197744801) (lf 123709890977997)) (node (node (lf 30238650343447) (lf 3375413) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 127008023109831) (lf 6778806339)) (node (node (lf 2214830101) (lf 3490145) (lf 2214830101) (lf 2214830101)) (lf 66524816023607) (lf 6376005711) (lf 130857723322570)) (node (node (lf 2885984291) (lf 109962437656616) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 1761367) (lf 141303419363505))) (node (node (node (lf 1417373) (lf 3195149) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 123159664394326) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 8265136760400524181660)) (node (node (lf 118209782145171) (lf 3277119) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 114912455598217) (lf 15369535652)) (node (node (lf 8117414157133615939732) (lf 3441009) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107974313) (lf 16040714439) (lf 110016382146554406048989228)) (node (node (lf 95119098552483) (lf 123157382692916) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 136903762043081) (lf 2039929))) (node (node (node (lf 3422740499) (lf 3227927) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 136354475212896) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 101715094462601) (lf 3244363) (lf 101715094462601) (lf 101715094462601)) (lf 11363446580124630417428) (lf 120410282221763) (lf 6913040425)) (node (node (lf 10671579287) (lf 3539321) (lf 10671579287) (lf 10671579287)) (lf 136902151184553) (lf 123709085556937) (lf 139104127590573)) (node (node (lf 56628540153895) (lf 128655075131446) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244511) (lf 9150562459341049888920) (lf 1711436586065690684))) (node (node (node (lf 10182981046451145187346) (lf 3277089) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449600047) (lf 138554169589866) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 123710025179297)) (node (node (lf 10404368998033204142098) (lf 3473751) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835849238) (lf 7315628109) (lf 8120770601)) (node (node (lf 106113677910173) (lf 109961363914776) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559979) (lf 1794243) (lf 132507192090831)) (node (node (lf 819750800968704162) (lf 138550948364346) (lf 819750800968704162) (lf 819750800968704162)) (lf 864796144299262110) (lf 53332555817037) (lf 141304224751809)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 139103053766869)) (node (node (lf 47832446984211) (lf 3522869) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 1646665) (lf 6913024035)) (node (node (lf 6241361941) (lf 3424613) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 6375989319) (lf 1941613)) (node (node (lf 11208532131) (lf 126455112319016) (lf 11208532131) (lf 11208532131)) (lf 68723839311925) (lf 188022797295638) (lf 132507057660081))) (node (node (node (lf 385055) (lf 3326221) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 1753174) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 9298167940976408625308)) (node (node (lf 963870386017198226) (lf 3408193) (lf 963870386017198226) (lf 963870386017198226)) (lf 3691405347) (lf 972888033719779464) (lf 6913024071)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (lf 106115288719513) (lf 53331750412361) (lf 132507057873069)) (node (node (lf 125905692565667) (lf 131953475846196) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138589) (lf 136904298930389) (lf 17181909176))) (node (node (node (lf 10403111059) (lf 3408153) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 128658162139236) (lf 15906250925) (lf 15906250925)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 101715631349897) (lf 3457359) (lf 101715631349897) (lf 101715631349897)) (lf 103916265447573) (lf 129207314768067) (lf 8121016393)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433594008) (lf 1008921229322191048) (lf 9298240007368015970476)) (node (node (lf 10846928735012546469922) (lf 1490998) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 34638576148511) (lf 12765696389844770185242) (lf 1711436585126035516))) (node (node (node (lf 99516339626131) (lf 3227941) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 1966192) (lf 12819243183) (lf 12819243183)) (lf 47834057990211) (lf 141302345474257)) (node (node (lf 102814874558611) (lf 3391835) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 14832738507) (lf 59930565173291)) (node (node (lf 123708011454623) (lf 123155503644696) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637210) (lf 51132995510293) (lf 131407411994831)) (node (node (lf 1035927981531652258) (lf 117660629778496) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 11806208975238779568176) (lf 68725718605909) (lf 141303956250849)))) (node (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 10994520702001000833058) (lf 123159530176596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7121298999747529801888) (lf 123709890928845)) (node (node (lf 10256777044239291965458) (lf 3506487) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 106114751766697) (lf 4899528713) (lf 6778806309)) (node (node (lf 12684861595) (lf 3342697) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 14027448523) (lf 68726792478821)) (node (node (lf 1351717) (lf 1376296) (lf 1351717) (lf 1351717)) (lf 68723570810909) (lf 14564384919) (lf 1085498367919390896))) (node (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 131956025983066) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 10330428900450345598996) (lf 3547567) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1482805) (lf 50032947060803) (lf 15973802182)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (lf 136901614297241) (lf 62128917192777) (lf 139104127639757)) (node (node (lf 125906229469349) (lf 102266795671606) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 136903762026649) (lf 8389615723))) (node (node (node (lf 29138736029715) (lf 3162395) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 1867876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747322053) (lf 1008928926440472734)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 1679437) (lf 7584129097)) (node (node (lf 35736342749209) (lf 3506557) (lf 35736342749209) (lf 35736342749209)) (lf 1531963) (lf 1080987069898653896) (lf 62129856929895)) (node (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405487) (lf 14832853147) (lf 139104127525053))) (node (node (node (lf 117110136316053) (lf 3227943) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 113812943986883) (lf 9445746397716005191888)) (node (node (lf 120409073868947) (lf 3211615) (lf 120409073868947) (lf 120409073868947)) (lf 104465886920854) (lf 15906513101) (lf 109412288176133265261609002)) (node (node (lf 123708011454617) (lf 131951596797976) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 1531274456545656852) (lf 1076488969238724782)) (node (node (lf 97318121824421) (lf 126456722931776) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421881) (lf 68725987057749) (lf 1157563659344281824)))) (node (node (node (node (lf 11275534473) (lf 3211529) (lf 11275534473) (lf 11275534473)) (node (lf 129205167038635) (lf 131955623329876) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933327044768) (lf 139103322218653)) (node (node (lf 100615985504407) (lf 3391803) (lf 100615985504407) (lf 100615985504407)) (lf 864788446912544936) (lf 119311039013063) (lf 13134568224772871192612)) (node (node (lf 14832378013) (lf 3309933) (lf 14832378013) (lf 14832378013)) (lf 66524816023577) (lf 13893198023) (lf 68727060930637)) (node (node (lf 55528894308389) (lf 109963242962996) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 123709622509781) (lf 1007715))) (node (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 7315234853) (lf 125359358771296) (lf 7315234853) (lf 7315234853)) (lf 46734143692867) (lf 52232909938719)) (node (node (lf 88520954929301) (lf 3162439) (lf 88520954929301) (lf 88520954929301)) (lf 33538930286613) (lf 12175256455500821782594) (lf 130857387475110)) (node (node (lf 10805829787) (lf 3424633) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 132505178595533) (lf 132507057823917)) (node (node (lf 1026919682631049378) (lf 119858981978166) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9298023808193998979228) (lf 136903761928345) (lf 8255266875))) (node (node (node (lf 46731190542357) (lf 3522847) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 138553901154406) (lf 3154468903) (lf 3154468903)) (lf 954875284611965122) (lf 1585320401457348688)) (node (node (lf 50031738724379) (lf 3539285) (lf 50031738724379) (lf 50031738724379)) (lf 1499191) (lf 6241787981) (lf 6778593321)) (node (node (lf 53330676293657) (lf 98966247473176) (lf 53330676293657) (lf 53330676293657)) (lf 34638576115739) (lf 1745043) (lf 62129856897071)) (node (node (lf 100617059360931) (lf 126456320278586) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 14698504347) (lf 139104060407996))) (node (node (node (lf 954862087250813074) (lf 3309867) (lf 954862087250813074) (lf 954862087250813074)) (lf 8781505959783715651750) (lf 127007486189767) (lf 9445746397715736690848)) (node (node (lf 1286173) (lf 3375457) (lf 1286173) (lf 1286173)) (lf 31339772813337) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 1008911880453079192) (lf 98967321215016) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 68723839311931) (lf 14832804037) (lf 141303419363565)) (node (node (lf 101716168319113) (lf 138551351017536) (lf 101716168319113) (lf 101716168319113)) (lf 106115691389105) (lf 68725718556749) (lf 1157561459784024256))))) (node (node (node (node (node (lf 548883) (lf 3227907) (lf 548883) (lf 548883)) (node (lf 828755251310133384) (lf 126457259802696) (lf 828755251310133384) (lf 828755251310133384)) (lf 106115557171377) (lf 139103322218715)) (node (node (lf 47830836387863) (lf 3391797) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446957) (lf 963883583378350274) (lf 6778806307)) (node (node (lf 4093911069) (lf 3514795) (lf 4093911069) (lf 4093911069)) (lf 31339772715033) (lf 5302214727) (lf 130857723322538)) (node (node (lf 6644080675) (lf 116559507521576) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 52232641372183) (lf 132507191877809))) (node (node (node (lf 1679517) (lf 3244301) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 125358687682646) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644342851) (lf 9298167940976811344028)) (node (node (lf 118209782210711) (lf 3309887) (lf 118209782210711) (lf 118209782210711)) (lf 3557187619) (lf 119311039013001) (lf 129757741613220)) (node (node (lf 1302559) (lf 3457393) (lf 1302559) (lf 1302559)) (lf 101717107974297) (lf 16040845519) (lf 132507057873125)) (node (node (lf 99517145063587) (lf 125356405981236) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 119311441666201) (lf 25233924152))) (node (node (node (lf 10134659219) (lf 3277079) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 138553498501216) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 123710025162959)) (node (node (lf 88520954912905) (lf 3260747) (lf 88520954912905) (lf 88520954912905)) (lf 11363464594523139899412) (lf 129206375243971) (lf 8121098343)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 136902151184537) (lf 132505178579145) (lf 9298240007368016167116)) (node (node (lf 30239724199971) (lf 131953610063926) (lf 30239724199971) (lf 30239724199971)) (lf 35738356211759) (lf 1794139) (lf 1711436586065559612))) (node (node (node (lf 86321931657363) (lf 3293473) (lf 86321931657363) (lf 86321931657363)) (node (lf 91277957943850287122169894) (lf 1917034) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 47833655337027) (lf 123709890961617)) (node (node (lf 87421711769747) (lf 3490135) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091751) (lf 100344827939109294114947140) (lf 13282160192310947151912)) (node (node (lf 123705863954589) (lf 116558433779736) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559963) (lf 1794195) (lf 132507192090799)) (node (node (lf 1035923583082487970) (lf 1523770) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 864796144030826654) (lf 68725987057755) (lf 141304224686305)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1638472) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728417) (lf 121510733455517)) (node (node (lf 47832447049751) (lf 3359031) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 44535120453701) (lf 7181459523)) (node (node (lf 6241624093) (lf 3457381) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 7449731143) (lf 62129722712165)) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 188022327394326) (lf 141303419117745))) (node (node (node (lf 647215) (lf 3162383) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 123159932829786) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 1826911)) (node (node (lf 963870386419851410) (lf 3440961) (lf 963870386419851410) (lf 963870386419851410)) (lf 3691405331) (lf 972891882211819656) (lf 6912794663)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (lf 136902151184567) (lf 62128917192783) (lf 139104127639781)) (node (node (lf 125906229436579) (lf 136351522422836) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472885) (lf 123709622493337) (lf 140754200232120))) (node (node (node (lf 1237139) (lf 3424537) (lf 1237139) (lf 1237139)) (node (lf 12684992677) (lf 131956697071716) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 1008928926708973774)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 981897982156300482) (lf 8121016361)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 9150418326558640242840) (lf 1080978823360118984) (lf 9298226494919463764140)) (node (node (lf 10847144907794660253730) (lf 105565599039546) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 11732417495893667069982) (lf 12765696388745191309338) (lf 141304224653533))) (node (node (node (lf 117110136283283) (lf 3309861) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 138555109113976) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 123709890896033)) (node (node (lf 120409073885339) (lf 3440987) (lf 120409073885339) (lf 120409073885339)) (lf 104465954168982) (lf 15906480331) (lf 61030076801099)) (node (node (lf 106113677893785) (lf 125354526933016) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 186923151433796) (lf 131407411994799)) (node (node (lf 1384489) (lf 119859653066816) (lf 1384489) (lf 1384489)) (lf 11806208975238779568160) (lf 68725718605901) (lf 141303956250817)))) (node (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 125358553464916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545776) (lf 139103322218709)) (node (node (lf 87421443301523) (lf 3522871) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 114912455614661) (lf 59930162520133)) (node (node (lf 14832345243) (lf 3359083) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 14027448519) (lf 68726792478797)) (node (node (lf 29139809902627) (lf 100067638165556) (lf 29139809902627) (lf 29139809902627)) (lf 95507501207548606221221916) (lf 122610110881991) (lf 9445818464107209818288))) (node (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 136354072559706) (lf 3288703013) (lf 3288703013)) (lf 1630403) (lf 53332690001999)) (node (node (lf 10330428896601853558792) (lf 3178821) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33538930286643) (lf 58829979623499) (lf 15973802150)) (node (node (lf 6375596055) (lf 3252619) (lf 6375596055) (lf 6375596055)) (lf 106115288703145) (lf 12396716465226540220488) (lf 139104127639725)) (node (node (lf 125906229502117) (lf 105565330604086) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971869) (lf 136904298930377) (lf 8389615707))) (node (node (node (lf 46730922074131) (lf 3195163) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (lf 125907840344261) (lf 1004422578034032798)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 5436448843) (lf 7584129065)) (node (node (lf 53328528793625) (lf 3539325) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399019) (lf 1761493) (lf 62129856929871)) (node (node (lf 100617059377319) (lf 119859250413626) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405471) (lf 121510733373595) (lf 140754468831452))) (node (node (node (lf 117110136348821) (lf 3309863) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 118210990497987) (lf 8302034753247350751392)) (node (node (lf 837756402579759250) (lf 3277151) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 14832738501) (lf 109411845445267746617638954)) (node (node (lf 864779649745649816) (lf 136349643374616) (lf 864779649745649816) (lf 864779649745649816)) (lf 35738222026805) (lf 1531274456545656852) (lf 1974385)) (node (node (lf 101716168335525) (lf 128655746220096) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421873) (lf 53332555767837) (lf 1157563659344281792)))) (node (node (node (node (lf 13423018121) (lf 3227913) (lf 13423018121) (lf 13423018121)) (node (lf 102816082649251) (lf 136353669906516) (lf 102816082649251) (lf 102816082649251)) (lf 9445602263833815416992) (lf 139103053717709)) (node (node (lf 118208171548823) (lf 3440955) (lf 118208171548823) (lf 118208171548823)) (lf 1080961229026328744) (lf 114912455614601) (lf 130307497435301)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 14966972619) (lf 68727060930605)) (node (node (lf 55528894341157) (lf 116560312827956) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 136903762043093) (lf 1007667))) (node (node (node (lf 1812111379) (lf 3326229) (lf 1812111379) (lf 1812111379)) (node (lf 7315365933) (lf 126458870415456) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 12913153249393756454942)) (node (node (lf 101715094462613) (lf 3227975) (lf 101715094462613) (lf 101715094462613)) (lf 33538661720085) (lf 12175328513094859710530) (lf 7584145509)) (node (node (lf 10805829783) (lf 3449251) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 123709085573321) (lf 139104396091597)) (node (node (lf 1026919682631073957) (lf 123157516910646) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1564735) (lf 9150593986187843240136) (lf 8255135803))) (node (node (node (lf 46732801155093) (lf 3178785) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 1884262) (lf 4228243499) (lf 4228243499)) (lf 1026932878649893058) (lf 1585320401457348640)) (node (node (lf 50031738740763) (lf 3359063) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835947558) (lf 7315529805) (lf 8121098313)) (node (node (lf 10625612834976808796184) (lf 100065759117336) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 94905178124558541550665770) (lf 1794263) (lf 61030076833871)) (node (node (lf 127005338427555) (lf 128655343566906) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 999920078253801626) (lf 1153060608667254972))) (node (node (node (lf 954862087519248530) (lf 3440943) (lf 954862087519248530) (lf 954862087519248530)) (lf 1450033) (lf 127008023060679) (lf 9445746396616225063072)) (node (node (lf 2214830107) (lf 3408225) (lf 2214830107) (lf 2214830107)) (lf 66524279136309) (lf 1695823) (lf 131407546245291)) (node (node (lf 1008911880453062808) (lf 100066832859176) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 33539064504365) (lf 14832803989) (lf 132507192107217)) (node (node (lf 101716705222793) (lf 1572928) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744825) (lf 68725718556701) (lf 3162371))))) (node (node (node (node (node (lf 548899) (lf 3260675) (lf 548899) (lf 548899)) (node (lf 828759099802173576) (lf 131954818023496) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115557171361) (lf 123709890977949)) (node (node (lf 47832447000599) (lf 3424565) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446953) (lf 1035945575462789314) (lf 7181492323)) (node (node (lf 6241394717) (lf 3539297) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 6375989323) (lf 129758144315562)) (node (node (lf 2886000675) (lf 123156577386536) (lf 2886000675) (lf 2886000675)) (lf 35738221977645) (lf 188022797295686) (lf 141303419347153))) (node (node (node (lf 1679533) (lf 3260685) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 128657222615126) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 9298167940976811278492)) (node (node (lf 819742003801809042) (lf 3350935) (lf 819742003801809042) (lf 819742003801809042)) (lf 3557187603) (lf 972891882211819716) (lf 129757741613220)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (lf 136901614297269) (lf 8781650092566125297862) (lf 139104396091627)) (node (node (lf 125905424130211) (lf 126455917625396) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 136903762043033) (lf 141303956054201))) (node (node (node (lf 10403094675) (lf 3293463) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 1835104) (lf 11879686309) (lf 11879686309)) (lf 11953940561512800755778) (lf 123710025162911)) (node (node (lf 119307817394325) (lf 3342667) (lf 119307817394325) (lf 119307817394325)) (lf 11363464596172608667668) (lf 129207314784459) (lf 7584145481)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 132506252353741) (lf 9298240007368016167084)) (node (node (lf 56628540137507) (lf 136351656640566) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211743) (lf 52233044189211) (lf 14020088513050138345532))) (node (node (node (lf 99516071190675) (lf 3326241) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 136355548954736) (lf 11879702699) (lf 11879702699)) (lf 47834058006599) (lf 141302345474265)) (node (node (lf 102815008792731) (lf 3539287) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 14027432139) (lf 1925227)) (node (node (lf 106113677910169) (lf 117657945423896) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 981902380739608722) (lf 132507192058063)) (node (node (lf 1035927981128999074) (lf 109964048269376) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 860289795624386718) (lf 53332555816989) (lf 141304224686273)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 117661971955796) (lf 58827831894059) (lf 58827831894059)) (lf 106115288670369) (lf 139103053766861)) (node (node (lf 10256632915856673923090) (lf 3408183) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132503030849705) (lf 4899528773) (lf 7181459491)) (node (node (lf 10805813403) (lf 3424615) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 7449862223) (lf 68727060930667)) (node (node (lf 11476983971) (lf 136350717116456) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 1540282755446259734) (lf 1153054011731837136))) (node (node (node (lf 148439304618014) (lf 3211535) (lf 148439304618014) (lf 148439304618014)) (node (lf 3020251173) (lf 126458467762266) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 53332690034775)) (node (node (lf 1253401) (lf 3473729) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 972891882211803272) (lf 13208364209366475784230)) (node (node (lf 2080595991) (lf 3473779) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 53331750395977) (lf 130307900350669)) (node (node (lf 99517413531813) (lf 138550545711156) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 136903762026697) (lf 16711876792))) (node (node (node (lf 1269907) (lf 3490073) (lf 1269907) (lf 1269907)) (node (lf 15906218149) (lf 136354743648356) (lf 15906218149) (lf 15906218149)) (lf 125907840311491) (lf 1008928926708973726)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 1053955576194228418) (lf 6912811049)) (node (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150449853405433495704) (lf 1080987069898670284) (lf 9298240007367613317292)) (node (node (lf 96218610196643) (lf 109963645616186) (lf 96218610196643) (lf 96218610196643)) (lf 11732412989545260630046) (lf 12765696389844702937114) (lf 141304224653501))) (node (node (node (lf 99516339658901) (lf 3162407) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 2031736) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 123709622460577)) (node (node (lf 102815008776339) (lf 3277149) (lf 102815008776339) (lf 102815008776339)) (lf 101167352037526) (lf 14027432133) (lf 61030076801067)) (node (node (lf 123705863938201) (lf 126454038577176) (lf 123705863938201) (lf 123705863938201)) (lf 103366643761306) (lf 186923151433748) (lf 1080995317913600174)) (node (node (lf 2751782921) (lf 123158187999296) (lf 2751782921) (lf 2751782921)) (lf 11806208975238511067168) (lf 68725718605853) (lf 141303956119745)))) (node (node (node (node (lf 145140367032329) (lf 3383707) (lf 145140367032329) (lf 145140367032329)) (node (lf 102815948431523) (lf 126458065109076) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545760) (lf 123709890928797)) (node (node (lf 100615582834835) (lf 3227961) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 119310502125765) (lf 59930162520101)) (node (node (lf 10805813397) (lf 3391851) (lf 10805813397) (lf 10805813397)) (lf 35737953443865) (lf 14966989007) (lf 68726792478765)) (node (node (lf 55528894275619) (lf 102266661453876) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 14967038103) (lf 1153054011731607728))) (node (node (node (lf 13825851550) (lf 3326223) (lf 13825851550) (lf 13825851550)) (node (lf 7315267629) (lf 138553095848026) (lf 7315267629) (lf 7315267629)) (lf 1663171) (lf 53332690001951)) (node (node (lf 10330428900450345598984) (lf 3227973) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 31339638579221) (lf 58829979639883) (lf 130857387475110)) (node (node (lf 6375858207) (lf 3375481) (lf 6375858207) (lf 6375858207)) (lf 106115288703129) (lf 114912858317001) (lf 139104396091621)) (node (node (lf 810742502202319010) (lf 109963377180726) (lf 810742502202319010) (lf 810742502202319010)) (lf 7084401006900703232156) (lf 123709622395033) (lf 8389615675))) (node (node (node (lf 46732801122323) (lf 3244315) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 131956831289446) (lf 3288719399) (lf 3288719399)) (lf 125908377215173) (lf 1843297)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 5167996997) (lf 8121000009)) (node (node (lf 53330676293663) (lf 3383707) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399003) (lf 1794261) (lf 62129856929839)) (node (node (lf 127005338443943) (lf 123157785346106) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372719) (lf 14967070923) (lf 140754468831420))) (node (node (node (lf 810733705035423890) (lf 3162411) (lf 810733705035423890) (lf 810733705035423890)) (lf 16040452263) (lf 127007083520195) (lf 9445746397716005191840)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953558581) (lf 15906480325) (lf 109412288176133265261412394)) (node (node (lf 1008894837821505688) (lf 138548666662936) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738222026797) (lf 14564368581) (lf 7584211025)) (node (node (lf 101716705222823) (lf 131954281152576) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421857) (lf 68725987057741) (lf 1157563659344150720)))) (node (node (node (node (lf 13423149193) (lf 3326217) (lf 13423149193) (lf 13423149193)) (node (lf 129204361715875) (lf 138552693194836) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 139103053717661)) (node (node (lf 118209782161559) (lf 3522875) (lf 118209782161559) (lf 118209782161559)) (lf 1080969475564880044) (lf 119310502125705) (lf 15839568068)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (lf 94300641436780481776779288) (lf 16040714443) (lf 68726792429645)) (node (node (lf 10773132750418941878306) (lf 117659824472116) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 103916399665325) (lf 123709622509769) (lf 811059))) (node (node (node (lf 3422724115) (lf 3162391) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 128657893703776) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 12913148743045081579550)) (node (node (lf 119307280507029) (lf 3342663) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608782372) (lf 120410416455883) (lf 8121016421)) (node (node (lf 12819112095) (lf 3473785) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 132505178595529) (lf 139104396091565)) (node (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 8265118743802991411352) (lf 2072701))) (node (node (node (lf 46732801187861) (lf 3211553) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 131957099724906) (lf 4228243495) (lf 4228243495)) (lf 1026937276696404162) (lf 1585320401457250336)) (node (node (lf 50031738707987) (lf 3408215) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947542) (lf 6241755205) (lf 8121098281)) (node (node (lf 10625756950164884652056) (lf 102264782405656) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 94905178124558541550665754) (lf 1761475) (lf 61030076833839)) (node (node (lf 127005875298467) (lf 131953878499386) (lf 127005875298467) (lf 127005875298467)) (lf 864796144299327662) (lf 1810525) (lf 141304224751857))) (node (node (node (lf 1237015) (lf 3506479) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 127007486173379) (lf 6913040483)) (node (node (lf 1946378261) (lf 3440993) (lf 1946378261) (lf 1946378261)) (lf 35737953558569) (lf 5436465227) (lf 130307900137643)) (node (node (lf 1335331) (lf 102265856147496) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 121510599237829) (lf 132507192107185)) (node (node (lf 6789194545579406164104) (lf 116561655005256) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 105180088500219139439820828) (lf 3187075))))) (node (node (node (node (node (lf 141841429446674) (lf 3326211) (lf 141841429446674) (lf 141841429446674)) (node (lf 828759099802157192) (lf 136352864600136) (lf 828759099802157192) (lf 828759099802157192)) (lf 141300197728441) (lf 121510733455565)) (node (node (lf 47830836371475) (lf 3506485) (lf 47830836371475) (lf 47830836371475)) (lf 11216124826914795126824) (lf 1035945575865442498) (lf 6913024067)) (node (node (lf 4093878293) (lf 3391845) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 7449731147) (lf 130857655943338)) (node (node (lf 6644129827) (lf 125355600674856) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 1540282755446259734) (lf 141303419347121))) (node (node (node (lf 13691617436) (lf 3293453) (lf 13691617436) (lf 13691617436)) (node (lf 1053944579064430763) (lf 138552827412566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644359235) (lf 9298154428528259072156)) (node (node (lf 963857191877664914) (lf 3375425) (lf 963857191877664914) (lf 963857191877664914)) (lf 3959873587) (lf 936859236700815496) (lf 1892455)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (lf 106115288719529) (lf 1712209) (lf 132507057873101)) (node (node (lf 99517413499043) (lf 128654940913716) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 123709622493385) (lf 17181909208))) (node (node (node (lf 1220755) (lf 3375385) (lf 1220755) (lf 1220755)) (node (lf 12685025453) (lf 126459138850916) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 101715094446217) (lf 3490125) (lf 101715094446217) (lf 101715094446217)) (lf 103916265447589) (lf 129207314800843) (lf 7584145449)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (lf 7084382990303170461848) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 56628540203047) (lf 138550679928886) (lf 56628540203047) (lf 56628540203047)) (lf 34638576148527) (lf 12765696389844770185290) (lf 14020088513050138345532))) (node (node (node (lf 117108257235091) (lf 3195173) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 138554572243056) (lf 11879702695) (lf 11879702695)) (lf 56630687899719) (lf 123709890961569)) (node (node (lf 120407194837147) (lf 3359067) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 13758980293) (lf 59930565173323)) (node (node (lf 123705863954585) (lf 119856968712216) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637226) (lf 1744981) (lf 132507192058031)) (node (node (lf 1035927981531660455) (lf 116561118134336) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1581121) (lf 51133398294605) (lf 141304224555201)))) (node (node (node (node (lf 13020446866) (lf 3482023) (lf 13020446866) (lf 13020446866)) (node (lf 58827831861283) (lf 119860995244116) (lf 58827831861283) (lf 58827831861283)) (lf 141300197630113) (lf 139103053766813)) (node (node (lf 10256777031044749778962) (lf 3424567) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132504104607919) (lf 40136939708425) (lf 1876069)) (node (node (lf 10537361557) (lf 3457383) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 100949364644900102929465414) (lf 62129722712141)) (node (node (lf 93469629776035) (lf 138549740404776) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810925) (lf 14564384967) (lf 1153054011731837104))) (node (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 128657491050586) (lf 4094009387) (lf 4094009387)) (lf 1614019) (lf 53332690034767)) (node (node (lf 18143619768341) (lf 3522881) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 1663051) (lf 131407143297191)) (node (node (lf 4228112411) (lf 3506547) (lf 4228112411) (lf 4228112411)) (lf 136901614297257) (lf 62128917192781) (lf 130307900350637)) (node (node (lf 125905692598437) (lf 1474612) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 119311307448473) (lf 140754200232120))) (node (node (node (lf 1220629) (lf 3522841) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 138553766936676) (lf 15906349229) (lf 15906349229)) (lf 125908377182403) (lf 1008928926708908190)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 1053962173398212802) (lf 8121098341)) (node (node (lf 1318945) (lf 3473789) (lf 1318945) (lf 1318945)) (lf 9150449853405299277976) (lf 1080987069898670280) (lf 1957999)) (node (node (lf 100616656707747) (lf 116560715481146) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405495) (lf 14832853195) (lf 141304224522429))) (node (node (node (lf 117108525703317) (lf 3211559) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 2064508) (lf 12819226795) (lf 12819226795)) (lf 12027736546106405347394) (lf 141302345375905)) (node (node (lf 120409073901723) (lf 3162463) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552431766) (lf 14832771277) (lf 109412288176133265261609034)) (node (node (lf 123708011454621) (lf 128653061865496) (lf 123708011454621) (lf 123708011454621)) (lf 104466155389082) (lf 186922681532436) (lf 1080995317645164718)) (node (node (lf 26940786647049) (lf 125357211287616) (lf 26940786647049) (lf 26940786647049)) (lf 11806208974138999439392) (lf 53332555767885) (lf 141303419248833)))) (node (node (node (node (lf 110512261243017) (lf 3178761) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204227498147) (lf 128657088397396) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595480224) (lf 139103322218701)) (node (node (lf 118207768879251) (lf 3359035) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 110514274869385) (lf 6778560549)) (node (node (lf 12684894365) (lf 3457387) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 16040730831) (lf 68727060930661)) (node (node (lf 29140078370853) (lf 105565196386356) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 999917878962077846) (lf 1153054011597390000))) (node (node (node (lf 1204243) (lf 3178773) (lf 1204243) (lf 1204243)) (node (lf 4094009381) (lf 1785946) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 52232909938767)) (node (node (lf 10330428900450345582600) (lf 3342661) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33538661834773) (lf 58829979607107) (lf 15503769766)) (node (node (lf 86441664369572614550798358) (lf 3408249) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184565) (lf 123709085573325) (lf 132507057823949)) (node (node (lf 1026915284316102818) (lf 116560447045686) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808194401632412) (lf 136904298930329) (lf 8255266907))) (node (node (node (lf 29139004497941) (lf 3277083) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 136354877866086) (lf 4228259887) (lf 4228259887)) (lf 125908377247941) (lf 53332690051105)) (node (node (lf 1269787) (lf 3490133) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 5436448837) (lf 8120999977)) (node (node (lf 53330676293661) (lf 92369177608216) (lf 53330676293661) (lf 53330676293661)) (lf 33539064487963) (lf 1745091) (lf 62129856897103)) (node (node (lf 127005875314855) (lf 125356808634426) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372703) (lf 14967070875) (lf 140754468700348))) (node (node (node (lf 954848893111279762) (lf 3244331) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040583343) (lf 118211393167559) (lf 9445746397716005126304)) (node (node (lf 981886983818403986) (lf 3342687) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339772813353) (lf 15906611405) (lf 109412288167125515646877738)) (node (node (lf 1008911880453079196) (lf 1245208) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738222026781) (lf 14564368533) (lf 13577312605488510795824)) (node (node (lf 97318121824393) (lf 136352327729216) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744829) (lf 68725987057693) (lf 1157563658807279808)))) (node (node (node (node (lf 147339658756124) (lf 3178765) (lf 147339658756124) (lf 147339658756124)) (node (lf 129205167055019) (lf 1736788) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 9298167940976811344076)) (node (node (lf 100615985488019) (lf 3277117) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 119311039013061) (lf 15839568036)) (node (node (lf 14832607389) (lf 3408241) (lf 14832607389) (lf 14832607389)) (lf 106115288719541) (lf 14966972615) (lf 68726792429613)) (node (node (lf 10773348923201055662114) (lf 119858847760436) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 103916399665309) (lf 136904298930391) (lf 203417839222834))) (node (node (node (lf 1812127763) (lf 3211543) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 131956428636256) (lf 11611234469) (lf 11611234469)) (lf 46734412161093) (lf 123710025195727)) (node (node (lf 119307817394327) (lf 3162443) (lf 119307817394327) (lf 119307817394327)) (lf 11363464596172608782356) (lf 129206509478091) (lf 6913040457)) (node (node (lf 14966595743) (lf 3506553) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 132506252353743) (lf 139104127590605)) (node (node (lf 30239321546787) (lf 126456051843126) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 9150593986187843240088) (lf 1711436586065690716))) (node (node (node (lf 10182836931263069331474) (lf 3244321) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7449468967) (lf 136355146301546) (lf 7449468967) (lf 7449468967)) (lf 1026937276964839618) (lf 1585320401323032608)) (node (node (lf 10404224882845128286226) (lf 3424599) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437233557518980268054) (lf 7315497029) (lf 7583899689)) (node (node (lf 88521357631641) (lf 105563317338136) (lf 88521357631641) (lf 88521357631641)) (lf 94905178115550791936065562) (lf 1761427) (lf 132507192090855)) (node (node (lf 127005875364007) (lf 136351925076026) (lf 127005875364007) (lf 127005875364007)) (lf 864796144299327646) (lf 53332555817045) (lf 141304224751841))) (node (node (node (lf 47830433718291) (lf 3211569) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446959) (lf 127008023044291) (lf 7181475939)) (node (node (lf 6241361947) (lf 3473761) (lf 6241361947) (lf 6241361947)) (lf 35737953558553) (lf 5436465223) (lf 131407411765419)) (node (node (lf 2617548835) (lf 105564391079976) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 990910679573102740) (lf 141303419363537)) (node (node (lf 828759099802173604) (lf 123158724870216) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197744817) (lf 123709890978005) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc40694c3f853e0af261ec47b0b4212aa61dc5a10f5930e60ac865a986f016c1604c358a621962447c93b111d243649d890c9867016c618c80b0ad930be18c87a2985b11845c04c2b91c6240c4484c2991ba252c4944c2788ce11045a3c585157615aa49cc31902b21e8c32d8b47127130961b887c296ff2dfc2b64c2396fa24d246dc0850b112056042881511b6162260fcc1f057d30861978bd8983f2df44404c1d8ac603ca60dc32f05d9306619d87a8982f077435c4c1583ba1ada457c6030fad204e40988ae8f8f17c42b68b550f8d304e15382dc98230c941674c0f863e106a606c085077a0b72605c7090fb130263ee87a89117222c4aa8846980f1ec438887c0980b1ee4153879e891f162c24780b29807001c43787ff928a1ffa416c82d00593006042858a846f08dc11983ee97ff021416f4bfd853e0b725fdc057057d2fe602d856e97ef0dcc1f54bf5861a0a841b982bc97e7075c178481f903e007a5f8c62b0ced2fbe1c4830d101a1f0a5f6c8dd0b152a46548893897d7016c2b647fd86261e8a3fdc7fd0ff52fa6233858497cf2a4446a4be592a22c1c2b6480d929a203449c87a297c70e243e1420f80b60afa105c20b041e17242e380d901ba12de25b84b3154522fe4a188be97c310b4273845e97bf062417282d2964f1f945ee8b0b0e762c9a5eec7d70faa18745ab4b598a8a2d625edc32717b3075c1024b0b875e2c2a5ebc4f109da1a725eac76717a7076c3594bd1864e0ba25e7cbcf0c2e1cfc3e94bcf96561f4c3ea861916152e3e2408b8e979b13dc01386190e952f2e27984589793028c01a4bc78d621adc3b381e0978b13cc22f4bb197622f144c086d314012f1636f86d1130d2f0e3b387949783282c36c8a5097632ec45254bbd97721cfc3a08bbc977f2ee439e873b177b2ae40138bbb875e1f5a5dcc7d30faa0eb455c4bb7861e004c05b4bb59452166c50f4bb3853e27225d8ca050db2262a5d7cbaf14061b644c44baf8d7e1b044c04ab98c1e2ae25d6c51d0a221e525d5c33f02e2034a5d4c5b50cf12e9e1d582d0974b11e43584ad18ece2b4259fc11909ee2cfa5d1c30d0f452e863cb8b9f84d61e325cec24d004d2e6e47d865a9733068c5cbc1cd04052e560e782ec9727190c5c8c4770b2d2e3e3b286b0971b1c2434e4b8b83ba0bb25c4c24b004d2e1e19e87aa970b0cf43d44b8395fa15ca5c0c81511b6161246fc93b11bd2dfe55d858496fb255446d4b7b829e034a450c831123a22825bcc1b10d3d2dde29b84f896eb06c45b9c7230d3d2dc641e894310b52c5e1998b1691df250c4774b6f872a0b3a41ac333052e1042404c02d101220d25b6c37f06b92dae298865c96932d242b948d391a6252c47d4b69853e0b025b3c3250f592d96078836e96c71cdc0134b6187561f5a5afca8f0f852d7622a869c96b71cec3cb4b598e6e1e5a5abc73b167d2a3e547888496ab2a3c46a4b53879e0baa5a8c1d70d652d3e23d86b0969b220c4244b4b84e600d25a4c8d50cbe2d1e40688fc9023235c3e1881112a12d1619287aa9687220c4544b41866e1eaa441c94b1105241e4a58906967f1cf4013484d9206213259ec88b12aa229a59dc80d127121464a18850967324e449d88aa966f052c1f14853928a214a59ac29708312cce22b802696630c941754b2f86f21f0a596c79f110225544934b2b8e82009a594c3410f512c9e30d87d2964b24dc591c94b12912c862cf8b1f8fda1e9a58ec59b0f592c6e19b87a896330c7c1754b17852e106a58acb0f05792226409888896270d04588c2970409202e40588d2961f220c405c80b161b24dc3d14b0b875a009a584c9371296220c1604b079022235a582c7e10f552c0e1608b0191ae2bfe481888695fb252c4694afb86761eb257cc44b001d2bde2f187c290e324cc4384af58fc22bce19587a8912f205444b4af18e561f52577c5ad0f4d2bb619b8aeb8fd61ea245dc93311752ba6342879e95cf11b42c24ac99592220a572c32505d92b8e3f487a695c311ec35b4adf85420dfc15e4add89e6009a1d3c3a9074e009a565c4e915952b6e129821095b31a8434f84f50e72009a56bc6a10d3e13d422c4acd8a422b3256ac2210e0d2b4e33f870b0de12b463b28034959f19fc38886ee9227251c4aa8912959b09dc01a4acb89d61f4a564c94b126d2b1e04580890389243e492890e838b07140e38a95952a001a562c04f0ad9242e1e98368901f203c4854ac3810a0b72560c4410ad52aee55d88da957f119c4ff4abd9016220c15f4801900201543ff8006957720544684aa1800e066c5504ab98c1a009a55bc3a515392ad61d283a3004d2ace3818707049e2ac62758026955f09cc0c74aad837a06440c7482d905a2aae00f8821900220823fdc7fb000d2aa62648704954f0154552c05d1547001c550c01f0ff6250c40f4a9f92aa222a465c82b1286232a54ec7330e62009a54dc39506d12a6638b8a9787121f0254ac02d0ffe25144164a93905a00b2548c7bf151f20344a64a8d885a1c02545c32d01a52a262ae8a878abe003a542c1d10d6d2a0e0eb86b69503068c1694a7f86021e8a53ec1b10d4129ee18689b294f326cc53bc31712f529d650a86c3143129ce53889b3061a264a538c2fb0602265a52bca71149a295c35d8a6494e329c452386c3149529c635e86cf14a9) (ReplayFast.packedGroup 6 0x35426acc1990542216443d879f11d62c1c44485c90b8e15b44978c7101b2134c02d837b1aaf056c6aac80710c1354e2ef82a115fa220c46388c90ad615b449785c90b8e19f434086830cfe1104221805d00b6015406d85030b0a2df447c86590cb613f4461c15b0976230c43045038a06354623780071179353e1508afd110623241608c710d021a0c02e805506f61fec40f8d4d8bde352e221856a9a930dec5514d4790a62a4a6a2cd45062e0c344bc4d4592fe0c444cb497b92f60c14188899292f725e417d897a925f0dcc4974d43948a28a43168a369a830a9c16d4d3f9482178c5194d3d8a2a147c2554d3b877a0de41f44d398442328a69bc52f0a5620b269ac07307520b42699cd3312f60c6c4ad4d33860e0c144ab4d31948a178c51b4d2f94a234b636b89909a57115c3514d2984e209d40c74d2783b61ae2692c22119ce1c0a691cce70e013486019851b0e0e249c1114d1f8f6a1ec44ed4d1d8a3e121a68dc7b30f6228ba68cca630e22294268bca6314a227ec1bc8c06979f2f3c52e871114953456291876f0c9b00bc328464b8c9a00c43254d138f6a278a682c149014d31fe63f897b05fe255a63fc31505fa256a5e7c70d0e2e2922474c95511d21efc3e0837f1342178c4cf49558f661ed44e9494b853609244a2c23d0e05250e03880ce92770dfc3da871712662a3c3e0491d83162472499c19915bd24c616982d1049606da474c8e913a61ecc3df492f85420c240cc82bc925b0ef417e83e8925716b43d649278e02090c383492582b20c541f7491d847e06d2481c2a7077a0bf40e082db11eb2cf41f448e993aa178c4e948e78fca3412471c7e7179d22961328d12803f229400f4007914a001a432c8a510c92076452881c9077229441d402d91ea00b2431c8f510c5211647a8844904b24744124807923a201a402c91d1009230e48e88c2900724cc401489592662252434c93310d121064998840903724cc40d4867928a219a43ac94310e921b64a1886c907b250c41e485992762162464c94b18fd231e4a588e89133252c44c483392aa20ca458c95511cd04de4588136913b22c444e484f9162213a271c90309c521f648188e28a1f2494287479f92621e7a43dc92f0f3d2166495879e9067249c3cf4831925a1e7a287c8c90a1d138e46384e284c721f4131482990f6098a09bc859026d00b6419802c904b20c4016401f9052007a411c823003d201e412801e800f201c0034805900a001a401c803000d082e3dc820a977f1f945df4ccb868a332a661c3451985322e1948c8a959f1ec45674ccd8fc23332659c33716dd2b6e1998cb2845708ac56d4c7789ce31da689c23d05393446396869e9a1f056418583ea9a1b047c3148d0b804a0ee2684c01701a5341e26387049a0b0e6c59fcb3f08352ba633b867102e21702494c94b12522ba2681c7250fa934060b5841a99ff148c28a879499fb1e3c28b879699f7131c3b4870099f3005c2554cf785f22b0a67ac42b0d6d245e492891699d333a43d14cf3802e0352678c4610d6d33be0d78206910b24ec4424cad8d3a32b434f491592962452676c4530d4933ae396870109ce1a72674c949126d05160a28368967f1f5459f87d699cf1c9c394802699cb08641b3482b905600b225fc4bf0e010986121822484bf098412f82da99c7015c1c882be99c3042415f4cdf83160d9a66ec0ed06d1209e00f88f5104d03b6076800e99b71ec466cc70d0f81283e2f18a0e99af19b43cb4cd5827e1062669cb2311b922860b7841690ff228401647ff8ffe001a410c01f104221fa45ac9331169334612b825505b5333e10f8366999b0e6c3ea4ccb8b721eba664c045021e01ea663c017019533160c683669987005c2dc80d299831ecc65fc5e30f7d32f604289629293252c4a487c0997708fc1b34cb98a8219ca465c533119600b265bc22106cd32d6225869c996706c45b74cb1827204340ba4caf82d203bc0a64cad834a2be2655c149006932a63f78ca78a8e1e52652c4530d39328e1b7836702222aca5b1c72b0e051d1639c8b628e871d0c01287449173250c45c4ca183ae0ba264fc1dd05e1327601180210e8d0f7e23c86b687bb0f7c01783dc9937120c28985210f2132661ed8acc962b1e6c58a4c978c3a186c0134c958c2e18640134c938c66197427f85849923008c01283b4991f052c1f04c8d85a60b3c08d807699170f5c04c82ea9913276c1bc89f2990f13c42a44c8585fa320e1538c81877a0b6a63fc9290f3d31f60d2869e98f716843d34c7985420a7c4d84c298bb610d42664a538cfa19fc5294c05980a30a446d482b928620aa63bc42d099931d63cf8c290b0931ce016808d106224744214c7185420af2637c0af0ad931b63d887110f7d31ae16586a098d31c5c2208c678f7e31965aa856a91ab24ec46a490992762422425c93b1095224e458889298c70cfc2084aff92962bfa456c923115931860e886b298bf0eec1744aff92921efa491c9251245235e46b8aff057d317621b856a98b700240068564958f0b7456382da905f20bc01649019206240262cc7b10e1a1efa489c9130de1315e59287c898ab056446d8c53989a196a628c7090d3d313e3da837f0f852cbe3da8b2e989b2df447c4c4b8f860664624c95311120af2623c07101a9311659188fa98871eb419587f69883)) (q (ReplayFast.packedGroup 6 0x2edc4c8826314da159c2e18dbf13f60dcc6c88a291aa2272407d8c7103220a044978a508503369c0dfc56115ad03ee1b982a11102221c4418a9f112e2c1c45482dd05b60d746ce83eb07d202240df80fb050236dc0704dbf815a36a26ddc9fb077a27225dbc99104c629b41508bb7145236ec4bb805b1b7a27ec1b983bf0782056415f8881110e220c5be8b07120222a42b68c93124a17cc2f7882b0502207a6decbbd1b562ee45288a9d0332298c160867f165936ee4c8826314da02b46d489fb077a35444e44db191ae15b26d4c991177a36a45284bb7854236c44fd8373077a27246dc897700b6056415f8887109a2edc63d8a0a9b7316946b94db1977a2efc52888bf8da629a2131c2a10b860c443d1893712822bf44418899117e204c6cd837b14a22ef44fd837317ea0afc0c980551b6e098c6ce80e106b9098e18887a3126e220c15088bf14a22ef44fd8373057e016c02a8bf503260dec6cd893516fa0ef41df83c10ab636c451486330b121614046846904c536de42a88571006201c2f7843a9b6b120401a4db18f4624dc57e8db09b67108c4644db1905620bc549881f1b1e10ec4018daf80aa30c221dc43b0ad536b62b584370d4536ae3078bba89770d0c25d4da98d1e1b4c5df8bb112e2369e2dc87a69b4b16842564da38d1621626d0c05b1a1e2d0c15f4d9f842e1c0a6cec37302aa0faa6cdc2a106fa366602e82be9b2f04fc20b4d95800e364e2aa8a1e9b132a743ea4007800e26ba6a7c4411331001e0038a44985b1d7c35844bb8b4a1eaa003c2a1185a001c6a4899114de287c51b85df1b1229b418887a3126e24fc57e8883118e23244808beb0ada15ac6c6805d00aa108c25d8631117e29444708bf518e20dc45788a630d1a20143fd8861103e056c26b865e917f06646a744bb8846171c32c84d509fa207c45f87fb0d1a12ea6c4ca1f0bbe26441508d8914a236444bb830f160606443d385a10aba2b5a6c4c2a1033236244bb8d918b4a1e9a6c7c5f30bde2aaa6c6c31106f70a841bd4d8b83122a1a6c4c30f1607016c5818bea9b0f10dc3504d858b361e9a6c1c6e114013606492892d12ee0cc44e4448b891619626bfc68b119117862f0852d0cb135ee350869d049a06d26b4cbd70a91359e14283e89ac70274175437b86f635760cb82bc985b154c00344d3850a2492057cc970fa5001e269800714de1a3c6a18d49015e29b452289911452287c51b8d5d135d2e06469856a8a1f143c3d148eb970224d2287cc2d126902be6a18d49148a28a450f8a37135e177c150850f14c623ac3428c75119220cc230846711ba23ec4688a0b0b12196432d856d0ad6149c0578437094a16e44bb48eb854228a450f8a450bbe1e9c3d488eb12ee16f402d84890ada23445be88b1106616142c485c70d161a3403f850291d70bcc1508331068627244fd83bd06e623ac46a88850ad6238463848eb913623ac105835a980b15bc16088e1886e210e0c886a08a1f1cac3e987d50d3a13cc271c11f0c41098e402884282a7078402bc00d03122b5a003c4d3000e29bc6a18d49148a26445148a37135e0a8402b8a5b02a6298c3428c7508ce358a0a9c72b0d3e1f4c3ea824b192d015e150815313f60c241b987a70b6216b44bb8a0b02b2004c2878a6311c2212c44288df10b202d45db8c710b0a1a2c346808300fe015c0c8819708c211943ff87fb0d421a7c40f86b10d6e2a4c21b87090bc212cc296874f037a0efc13e820d09c6098a470c15906e622ac47e8d0f124a196c32e83bf07820a042f285e10a5220b2287c72b0d3a15f43e9415387ce2bcc6b389c902a6296c3428c051ad625da0a9caf313920bdc15087a71ad616b44bb8a0b0026236c602808511c22394345868d109e224c05a80b305ba0b7c0a98051078e06f440186b30d6e20bc3a78461096a14a428748bd8a42120a003c4d314de26bc6a18d4914da26445148a3706221e8c49b8883000e2fd40c8869f0e6a00de36e8a68800f0a844c88311148a1e8c49b88c9126a2df42c284270b1224fc480888313f6359c6b086850d1a2c9c5348a5b08c2159c35886b704ea1db427d8557000e00dc044800f03ba2722003c0070ff622f441b846f186a17942f08d69032e207a6b2c7350d39134e528835109a6359453789af1a9235ec1508833126a29b44c88d7d86221e8a6bdc67f14da26446b3892f15922e8a6bcc0af0cb535de0308805107135d62d88d7386621eaa6b8c07d05d535be06e8aa29acb35944c84d6d850a29a26b5c5b11ab135a615085e50bc2207c1bd82c318e200e418780609acf298c6b089fa9acb1b646b1caef141535865b8861d0c362a746afcb0b0fa9357618882a10bbe1e8c49b8935127e2bf44648b7d12021614459865892070a144814d5b888a001c45b48b3884e13fc2b6856b00aa122c26b88b29ab30d0c3d544d389a6278a6a9c80310a9354619887a889a7352426989ae9a931eec51b44d389a6287a5b8c7d30fae0ebc54e44d389a62942459c445116622e43fd868908dd134e51b89911a8628a452282a10bbe354c46e88fb0b0a162432c865b09fe049c26982f706120c3c5b885c911d623546a8885896e3049c06c80dd02b62dc404644d389fe06646ac86810d06354446888d9116222242e485c718e2036406e84d31a91354634186810cfa15ac2b6844100aa) (ReplayFast.packedGroup 6 0xafc6388df912ee064c0c88055009e0dec14287b917f622d447c88a7186a2dec2dc8a0a916b22d447e8d5591aa370a5fdc7b913220c241b98c7103260a8415f8055009e37e44bb8d9b06f617bc213881f10c6229c3458b7b119216e42d288dd14162fec5144b7b932224941f78d8112ee053c06a8df1003902464c887e113f61f74534828506e6024444188a9124a3604456c9770a5f16c43d6409193221f844fd830906e631c40c880910d3d0496409890481231f844fd83730542264418482bf009e159c3ee8a69050a1c2439f872b0e82154c5318027145203e404888a7124a0fbc6c08977029e37c42d88dea81230dcc1508309057e2df46e487b918e2064c14288330b0a1a2c342846110c6201452d852f10721ac4030874f124a22b43bb408794da34bc5378a45132229b40488d7d1282204c49b888315fa287c0928311000e021c70287e513f60dcc5fa8b7b143e064439a8dac96f7177c32b8d8f146e0fac1df8dcf0963156c514442796f61a344194087932229b46be89371106001c04387e513f62fd40c88dde810f29144c88a6d143e35f449a893715fa220c49f8901084e2a7c258812506220a843fc8a69010e35542ef8dd98ab628da6aac3e712ee30d46aa865b0cb2282c0a7852f0b46201c430815b02520b744e48329013a2b1406748b596f6196429788b49aef1a2c4194b7b8bde22d641188330b771a2c40140878ff20f9c5348a45132229b450f8d7d126a24dc57e8883127e240421389770d1e2df4258812506220a84514858900fa35545bd85dd0bde2174411808714c61cac67083711616101c15e85bb032233b45054087916a2df42c482a10f7220cc345868d10060154043856f1bb61112213c2a11bf20dcc4fd87e5006d02466fa8a45132229b453780071c0a1f944fd8567012215542a98d49146e28a41b9831105422e8c49b89351066220c4638b7d17ea0afc6ec8585032637242138d769c0f055c084865a97f71fec0f7c4630b090246188837305421ff449c8159126e24d449f894111062df4426890110262fd415f865d07d6249402884d9077a0efc1e081ef17f602d441f8a9319260242702ca6d1c0700dc4c84e018aa628a26ffc555146d228e0c388a29bfb2c8c4464dfb951e313a6fcc30f041d37de54782be9beb154c2aa8d429be7313c622865891870c2c4614df18b721eb2620c09d0b4a31026f7c42708dd376e298865d1bb6056a5fdc30f17f60dec5554ded8a2615326f5c01d01a937a622a8de78e461a726f2c5f11bc71e8c5928c4e9bc324743824b7b9b1e35522ddc4890a6200742dd8b7b0cb9377e39a869e9bb317946ec4d558cb61964093815b0a5e35526eec3731a1d376e2988c35020a19726ecc0d90b91374e0ad882510c137160ec82e89b73043c02280749aeb2a743ec437d85420df2670c72b0fb10df61be8ce09ad71cac3514bfb85420df45fd48c385420a0227ec2090e0512c618887a31592366a092c3110249001e00389ae88530e043e0823106b503762728548805b0de40ac83ea800f001c01689910852287c6e9899106fe34c46278947112e0d4468982a1118628dc1ae80d901ba10a450f8951120222c44a68b3b111e22145228c7106f60afc0c987a314da13f42588d6b139235e416e44b180c220dc41c87fb100e12c42e348c3932210a450f8dd3132210a450f8d31189e2544480894d1676237c52287a314da13f446189771ad627246c288db145135ae5798c3913f5230e6ba89c9077a35ac4fd44fd8aa6350a214cd31189e254448089471162253446a8a37148a0a841a88d131b8a0bdc1888309061e21644e48a6d12ee36e42e385c901b2037406d84290cb619640ad84fd10b6230c34687fa9baf2c8c62748c38ad6196c32c84d7118536e66dc8d42941f17c45074dd588aa1a826e9c2f706220c3c4e48a6d1aea25da016c02d1b253746096803f01c1373e09a8633152537362fe880711d9372e4a889010cb5372601c85889b8f0a543cb4b0f8a521972451c6e90425218e638837b03262a8a1e5c03f0b1104965878d8c805b170c150800706fe0d446898a45132217c4627894d128e254446a88df112e24046e282f706220c241878a6d13f625dc25d8a290ad615b46e0885908460174016835d06b6061c401885501c218d4092865a805b00b409a81290cb500b62b6805d0ad6108c6e082a1005a096c1af80e110aa2144420880310b60234341815b0b1622cc32f402d8796228c431802d02b6324a6e2c5f1189e253444288d506fe31c4499819114a2370e6c3856a9b8301542b6450b8a1616126dbc82b1b6e2a4a003c007135d36fe33f89a69b7b1f5c3ea8741157136de40f843b0ffd36a634186810ffd001e522800714dd36566c78bea9adb1ac423f8ad684c7063411140fb87aa00d2003cd950542001c07d87b91322298c1318977061e016c6d4888711062c1c4548beb0bba36443eb87d313f60dc43928d6d124936a615f82c106e206645788a5084c71ee4531899104c629b41a88da71b22159c50586d914a22bc43958c910fa62ae4120824b155211643514d919b562a745dc42638f72298c4c883110f4624dc441826313f624bc5fa8a5103222ede395869e84c72ef469740fb9322098c53680fb06120c3c6d489fa81f726441508bb701f625dc02d8dbd13f60a061b98da081f7))) (q (q (ReplayFast.packedGroup 6 0x1d7c61686b31e0311d40ee800e9dff08e455084df1dfb007c48d87209df701ac03980f49df3234c2b64ef78096341277ac29f05ea0b6a0abc1570be6196a779c2e905da051c0534e43895a390c2544079808e01e2763c2d3008e3232760c2831059066e0cd8ec69b2b107c2c2481980b6056476080b71b2a206400a4ef1823e044c1b5445b89ea116a777c7e11ac13bb627384ca9dd7091c14e4ee98632056459c4ee78c261f8c3e94ee5847e088a771c3ab02321f5a770c115082d3b7e08c81749dbb044c07a4edb85a20b5419d81b69db30e243e44aa1888610f45504ed782e619da76ac75f0d6914262c585090b112fc62c48bf101610eb63f383ac9da738fc3eb4ed1864e0f3c6504ecf832a0a8c1604ecd810a02c2765c5b30f4d37ee6fd8ade9d931dac7314ec79c3a0e3c58a4ec58282029a761c77b0ced3b061c2819b05893afe233887f8c5a16121e6c87f079904de0418ebe81b7036c1e081369d7f18e42c44ebd8a8e12b275dc3d7014d3ae629f878c9d6f05640584eb58be22faa759c62d0b113ac62f8856a9d5f1f843d44ead8d0e1a244014eab84d20a72754c27303c53a9e59188a89d4b1ed43e0425d8f621f0a12ac25d04aa0fa2751cc2b0b153a8615588c89d3f197c280853297e3053c5f84e9d87420b5274dc5dd0ce124a63d889289d3317a43d987c29d2f1f743d34e958bd215b26aec3851ab9300e60181ca84670e1415e823307d13a4e2f88c4e9d2321a40cf4e8f91522c8c5f14d9984ee0f8a045c29f05ea0f1404582dc870f0e1c6cc4b398f462ce41f54bf785ea0ef45fb4e8d887a200a745c38900b617c46d84b0f8c662c3a744c27106dd123e02d8e35057e22044438b7d109a123a46bc05b11ae2faa743c7eb0f5d3a166fb87c09d0707843594e818076037a294c38f0a5139fe3d18c230b151a5e43d879f160e22242b78697058139f64a087a29cf717e43df4de585f6379273cc4210971227e04585888727201c44f83929c2f016c70b4e77906624d273ac39506cd39ce135829a9b3b0f046ce4de38626378a738c3ed02060fa226cc4d709b215aa082ce6f07d60414080856c9cdf042c083856c9cdb18b461a4e6b8fce1f5a734c37f19d1399e0e983d505dd39960cd83850579398e10f87028d272c8c34987be9cc31d7c5a7469395fa2324349856a96831fb45a04e5f8d021a0c3fd4e5d8406081c133829c9cb7169472cc3450f5524b6142892c9caf21ec43e8c00983f016c60f88da9cab2fa46268c349ca712a46f684ac9ca305645f588d30cb5393e02e8e4d888610f45514e4b9066251a55dc8db15762faa092c12507d51c7e38f838b0f913926397872d004d391e03882d09c8b008c010874a9c8710cc28984869c8311ac2368a949c7f0ec41d9802695bb1f543e983b107662b7271ec7d50fa61a7c08f8b889c77224c3cf4e398bbe2faa71bc063001d38d602d88d70add38ce21584869c63151c33d4e2f810a25da55ecabd111938b61b4824106dd240e1bc8902842309640c282109c570da41b6826f04c138a616e8e13078a20aa713c79d0579389609f81729c470c9457282e900860f6c0534e2183621cbc39682cf05a6387e08d8026954306545504e1d871e1c7c3e04e1b8d060a8c4644e19864a0ba270bc37f0bd236c270ac33516dd384e16e825d05bd118e231858a9c23075c19782029c1f014415282be9c1b1fac5794e0b802e12a2704c75f0d65381e4a68c4e9beb115c34e4deb8fc61f5a6f1c05b0ffa2b2415f4dcb830208b410941838306067a6e1c5891b47308c3d14c51832231426c0c05b016535e642788e49003368c34688009aab251c45885c699c722744a94c6f960e21ea107c30b041d2fee3ef87a696f7093c1da4b718d1a200a471c8e30c322eea1d6cb710c320eb2321c6450c8600d2595c73f16550eb65b88d89075a325248cc01f119d23e62f3856a90c713142a54007800e26ba2fbc5f707061f0a296c3810a531c6c3e0442791be2354637858884fb235446f89010ada35e42c440fb862a05641f6408787ae03ea003c007010e26442138a6d04fa0c244fd87eb14d20c3c4bb82f317f509f64c88a4504fa2944294893284fb291413e85299112254c6278d310be2364a13eca4504fa287c2f88c4f129a2b7c1bdc1911aa909f66fa89910f7a23e44fd87f70ee626442138a6d15be06441bf82a1057e3754505856706f61a3c1a88d13148a09f42d88bb512ee338c02881590a5217d441388631232118c2c28c7511ba1a2c59187210f8114a66e58c4e84fb013c1bf8991148a02446278df312a2254c29685291202204c703865b16f62aac0aa827d152523e62138a6d0fd629a456f81911baa282c5228531012237ca213c3111bc629141888de5143e02462aa8d30810f26440038a6f010e1f745348ddb148a26443f089fb0fba29a414283731b0226443f089fb06120dcc638819105420afc0278a4501221f745348df5143e37e44bb8deb1156229c47c88d505420afc02a8d9b18e206441bd87b9084e370a6f5c991050a2dec2dc88b4812326443ee8a690122376e3698a509b93206c411409193221f844fd87dd14d20a141b980911b03220c45489251b0225dc5fdcdf1116b1b7c505409193221f844fd830906e631c40c88091143e1f7453488b511f32edc53148b593220c246cd83730542) (ReplayFast.packedGroup 6 0x1d9c01a50718f2a1e341248298a0df21a4411506d86423282824c321209141ae36e8988a0d3205c00a502d86f200b481688a8a0cf047403b5065803212aa831c2050406091414e5061991a01dc82fc021036d417635981df1d89416e122829aa0b3144c24150578532326a82acb25165d414e4c889af14fa2942828c28d0f21413e27b87e1209e105c08c802704860d9a827c4f70492009c0898368a09b01b4168504b87423ddc168806d16ad41260eb82ec8b9717a42e55047911e21643438ac6924f1c1c493826296870fa45a182bca08b1fac63d504386620cbc00c4ce587463392820c5ad207f0cbc3d6503da07a257c180895aa07b0c6418389b29c4b19ec7128670a0771ee43db89d2a0733bcc0e7800ea06f1f543e9861b1c7d40d62ef844117023f0a819c241044d40c62ab855908aa003c817c1a50d4140b65918af681f70a1407d502b83460b3a814c7d70fa61cec71f48bd8d6622f435b502783561a8a812c21d0069408e0d383b105a934ae81183b1076634aa811c2d5203e15ec59587d8a0430db40a180f4a03f01cc16a501d87320e5c013501b8fae1f4c1d28b2a905b12cc4164d2b804e2cac695501995aa1c0c55b824f09d61d32556caad05b53c563f18f14922719fc6038711122508d611d8234a02f03d40138143074608541b350158ec21d8c01a4af78b86255457b5013a026261c3658a46a0271af436b8988a023293c36b898ea01f08ec1c94edd86da0d9c0a18edc9cef39dc3d1500d86ce0da410c80eb004d402e3b284790d69181e3058607004d402608b8e46a00f092c0dc50059c7e1f5412682d4a0071ffc55582a31ab940060d88b790d4213d47934fff8abe02927fec24b023e0eda7fdcea71ea13fe6036833505a13fde2f88c6c9feb129c25285b900313fce54e87029fe30e941d18363004e2ae426285da9d871de47614fab85da1adc7d586b2828b052c0a24fef84ea07827f6c6110c2a009a7f5cf1b1fd329bc3d98a3684471c14380827104453f9e054814c9e1f3c3c3e94d918fc236427f2c3411d0d3f8e28c843109953f8605082f09fbf06946944fdd81d60db27edc277029600d27ecc1710cf13a062e585c702623a027ebcf3d03f707ec00c4fd5868a33ca06ec51101b93f4e049800e9fa308f414c4fcf83a2080a7e6c1df0d653f2e1258366955f132426280eb01e2009c557800e9f9318fc01a4fc78a8e16cc743867106860d0400c84ad095610ac5e24fc5932a0a9c4c94fc38c5a19627e0ce4b0f7d3efe4eb819912f93ef601086289f77277438b89d69f730bfc1de802c9f6f1afc35d8a04941f283c50885e91455126e24b849b09f13ed628884e50a993ece0e982e89d6f016c1858eb69f630cbc1b7818d03c511b663a879f08da11ac4498ac681630bd414f808500b60564561888b01612fc614f808500b60be4561888d11222bf4426887d0ada17745f84abd957a2b0a7d7c4871f5b12a425584ed08bd3eae0a38acc9f53005c1034fa7802e081277fc27500693a2e50787be85770aec77f4c1f853e307a311c10f004d187e30f80230c45319e3d88c669cd31ed473444298f6a10a270bc2a11c2d307e17c8c1e9adb2d3c6b64df586163a2a6aec3091ab917de3da85f68a5b1cdc6fa45038f6a14b2212c4250a053e963db8d7e9a43148c6904f7f8f6a3dfa7d1c7671e15399e1938e66914708c4451426384da098a772c18b1dc93e86254851309593b165d28034809301247624f9f909e23627cec3311be13e6e1cd87d69f3317c45814f97854e0b7a405c80b0ad53e561b8804f05a13e4e00481ab19193e461c48c3f85ea30fa7c7c1e10d6d33d667a84589f1b0c341c48b1517c53e2e0c486b680eb002403a4f89991a3d2c0048ea884fb253413e89509f0f1ed41bf8e849f0b016c17c82be925b0de44964f8380e20ce41694f81871231227bfc37f0f813df60d88333059d3dee3f58d589ef3062c0db4f7787421f627bac2210e053dce57e856a9ee3073c1744c13877a304a7b7c3390b5e01c46794f6d853e0b7a67bc29f19ed136e27084db0cbd3dae0c481b690431c943e9428790420a1a7b4c389053e0afa57fcaff11b90e361c68f678bf61f0a7b2c5f9087e15aa7b1c3310f593b0613f8ec09ec301f45984f5f87c606341b74f5d80b60b127adc3271941142e286850a9eb306ac16a4f57886e1a727aac7bf171b10dc5c64f5396aa3a527a8c7b506f21f027a7c30f1c693d363cd8ac29e970b4c0218c8c846b08d41f44f4981e20db248cc9190a65319e3868c669e8f17c462c4f4596fa2fa27a1c8c9111a2b0a7a0c0d501a6010c0554f3f8e121e4279ec4ab1c6612b279dc3cf1e72043c54d4f39863e0b4279bc2970f1d3cd619787a89e670e841b34eff8f622c8c57e85f10ad6370402e8eff0f913aa61768ea905d53cc600580769e5f08843824f2785a60b3c08d8f269e5b0b3c795c39d073e009a794c2d3059e1a7c350811b09ea3c9e1278026955f1be41268aaf19453c963df87c30e320e0c40f4f2386760cf400c4f21873203ac0904f1f8b7a3c7600c84a69e37158c78cc561001d3c5e27b811f004d3c567888619192a2d5c789c3a30fa93c463eb87d3074a2d5a787ca9d07661f5a786c5470b4e19c2785c1d50d653c263f282970f2d3c1e2a387ef0cf53c063598f010d613c1623a800e9e07)) (q (ReplayFast.packedGroup 6 0x3a90ac08705d5484e18b831912ad483e0d882cea41b4834907521183661a8a907c1b315723382906c24b0e5606ac71f84c50445482e55c87d8a41300c43208c28a40f17ec2fc881ea40b0254007520380da0b5a900c37f05420d6a8ffc929126d47f680e907aa3f73cac8fb51f987a200d28fbc5630ac244cc1b651f58bb61bf41b651f38f8229ba8f8c7f1083547be50f91ed8be229124ffca0913fa17c44ff51c9849644e48e48ce0a3d7247438151e99eee06cc55c476f9e5e08840c784c70e0609d43b751e7872e33148d751e58ce2102c33951e383563c6a8f0c33520993bc677886289cc71d8c7314ccfa1ae333a896c60122593f2e7e581b4a3bf131c3b08700a37b0f448de4fbd804a3ef28eec36906da09bc11251db8ac247660d5800e94b329644c786cb14d5475e12583b8a3ab24dc57e91d38ada287a8e8c5d11c59473e7959186a39b19ac20b51418a7e45028e5d1cb13f547268e4913ca3970de44f151c98ba638b28e3c9a11c6a25a28e2c2410e09470e80e836a97731f845dc51c1939a260450189b5190a27928dfc5230ed946f61478416a23344644eb51bb851e00d240ac9c9102a25da4cdc99b0332260a53cca7906020c144bf436586ca1c128dcc035236f03bc1b751b58a3e148c35c51b3a1be46c60ed8034a35f08540c751ad94b646ae4c886cd141546a653491a78d8e26428d2c5bb105d2ba63f78ae8a3472fe44bb4cd9871233628d0c215004d467e110836e99773cac65d910ea33b068c0e890dea33729142f88a16a3333b2401a519781de19042ed5195a1be073401a50dfa1be00d28c9c5d706dd46468b980a68c9b00cc326518f83be0ba2360c6c113214636537890393c6296c534899113f6240c4e4518b990a37f4597518993e20ef44df5161a2c2289a8c3c2d5059e0cf403b51859a261f0a8c1cc4f135d4606689917e990b0704642517f8f8644744ca8be3139545f688e9167132945ee04c803481770ba405d82f083b3158c0ec51799b76278a8bbc9e113aa17c44e75173829245ca8bac9e314de27ec87e8f50a2e705042ed51718ed600d28b7c6410bb604e433b516d935e0c344fd516b86420b3a8b4c35b025e03820ecc03503b2003a109c35f06ba096c109514b8f6a452a8b3c3891395400e8018a9283b307641785165854e31d28b1cd291e353b8608d8ee0a2c328842f88a0ca2bf41bc0ce5159a2b226da693c0351a4e003a8aeca2922b7272446d8976a1971f4c86587f8a2b30ef44f340f38c8203ca8abc70104e21c128aac9af22a70bec189895a834306840c75151805e1dba7ddc7c90f861ed47dd40f38bb619cc09c80f2a29f06b41674fc98c823f228a6c1691e0d452e1bf835ea29340943814217842e1c127e2c75f0e0131e663c8fc4a28f17fc5e25145801206da88cc3bd13dd322688c87c318da32228a1c33705a1450631f8524a27f0f6401a513d84321c1289dca7b06d944e686b82190e061c14263876ea26f3cbc0075135828e00d2899c221001d44c659789e6977b1f845de4df9932226bc6fc8976a25f291450f89af13f639444bb512d8c0a009a895c7c314dd448608e9120a22700c4889512986420b4a893c9d1010a2572892c3a72139448e032818f001d448608f82d4a23f0c8c1694d07842e341c01a511d86fe0de44cb511b9a8a31fc4fb511993ae2cbc4f75117874e0b423c9c2770f2544560d3800ea22700cc1f25111854e39da887cf2b05a94436505910b8d92296a884ca69220f2644882c6c714b5422e150908aa207278c53789af21fa3dfa880c4e7085a116287fcc6f0ad543f6531870d14d143ee150837306b93efe7df8994a1f3272417d89aea1ef010c00750f580d6003a4eec9dd1f0e26a2879c42b090543c619c82d094f703c40074a7194e2271417a89f694e329c453d50ef94a243b650586d114d143ae4f187b914c543a653486cf14d9439e5288a0b21cb1afc52d50e3804600941db4bcf871233a2385cbcf0e16293a870c27321bf086c0c7470b94c21c2c53350dd94a2436e3678a68a1b342e453750d784ee09bc38150d59a2629ba869cf5113f543460a581430bb5433e00389e296db0a845b650cd81a2034c08a807a9bbb28ec4ec89f1134a37744b650bd94d242f451450cb96161f62864c3a7218f0c7c16750b3a166284a862c3351c8d40ae19d902aa1870cec16750c194d242fe52886bb14b542f65228a0b143e296c2f88e54a177282c5348a538d8a296a524ca5314921a1452350b98f62298a85bca451d62287a85ac1cf031d42ce2f88a38a1630b3c16a833900ed42be2f88c66a15b2a5c3df89e7215717c44f650a9874a009a853c49f09da11625ffc1c117fd348e01384c51a454296381872719ce428e7958fdca143051c0a0836ea13f09cc1f14fd98fde3f6284ec1b106660b5a84dc4ed09e619ea84cc28b07ab0f5420c509787621cf43ea509591ba236a826c027074e4132849c1a31f9d2ea62a38ba8855f0abc4195091834a2b5a847c43714f942360d682d69adf154c4db40d981b235ba5f0cbe1094d422e1bf8f7f19c60d72844c85101bd421e0c88dfa83fb0a2c0fe508587120faa841c3d907b600d2840c159148941fe56886b8a0fb1c5c3df507b879e0da283cc1d7064e3eac7ad479384d21e4a7edc5231fb541de2ae800ea0eb1dac3b48034a0e7) (q (ReplayFast.packedGroup 6 0xc943d44ba9975225f494a4ba99752296a606c2a705fe30325d4caeb0b662ea43d6832f254d2ea675e867d12fa2ea419d918c9d7b2bac5d7c5b30f592ea63da8c7910b2253475289d98e2e29a24becaeb0fd24b741798a1f12fa0cac7e3833706820d0c5908c79175e275c4de8a23134625ac500808506fe123a4becaeb0fd225f44e6c59f0f4d25f657592dd139a0cbc19889d913ae25f436c8fd693b34b744e6904306620cbc1928aeb143e44744ec8a47134a26244b682a10db23d3c50184370b663af24ecca5125ba27341928331143e0bcc96589ae939b2bac96e8a1f200e275c4d889d90b6e0d145d4897d0db227324ecc9d113b225748a38fd7939a16cc7eb51478882119c3668c0112fa237419d8afd17f22652803ca5b14a22bac96e90070cfa1ed496f833d068a31e4464888d17521afc8e04ba98fd2151c5d48671019212b4255842b228d4b7e33e87b51cae3f5e3f485470cf219c408c912d02e600c40178fd70f2e1e543948770a00f19f43da8aeb0b6616dc72b4cd7852e08141038189200e06e420d824d19ad19b614b8205040e06240f4827504e61e5433684189caf282c51489771392119c72b52cba23a19f415092caa5bb2bac3f487a8a5b70bd417c895ea5971ed44bb805b165a0afa6e4c01506ea3722963c95310263ee2933c6c514012bae5758a5aa31716943d64aeba522296c5228a6f24ce2bac689918b143e17c48bf894d11aa26bc8678eb5068a25da8c5c3250676287c4f185f113f627248c58990a4cf499c52252c193f64b2c4d7526794b629bc9338aeb1a26278c50f89fb14a226bc15085f117c619f4725526794b6156c53792d715d61eb493392c71de7158c2b08ef325163232933ca1f0b72499c4f14aeb95da2bac179834106560d0c52292c114de17c47df52d994de4b5e2f88a1ea5ab01140878076a5a70d143d652d1958a0b42967ca6f13f625dc4d792cd854237d2965cdf512ed4b2650f89fb22f225dc46189aea58f278c5378d1313f629444e48b2f0cfa0a9c725526794a227ec505837924cd4b0e27b92c2a58b2ebc52852c389de1e5a7dfcc792582001c4ca8fbf16062572960c007139d332666480caa57f27445068a2113d2230c4b252bd8c1a2ae471f824d0fa94aee08881171852176c28886768143028475452b99b7a4a1c71f4dab915e180c6d58b0b159613c48b78c1ca56f282c36c8990969314c402d815916914ad63ef8603115e1f4c71f84eb09e245bc9354f2797721f8419b8b6109ee3c9c1268ab8a5671f7484b8ab920514ac60d18c8c9ec30eec7b052af85ee0c3c4ad48f591ea3bd2956c085091d4aae4a68ed8a553278c5288991139226bc17b893aa54f1b04528515180624542934c67d14a125d69348974a54b13dc3a652a394a231a450552a1943e235c4bb529f854226ba94ec75114c54a6e19e92998b6e1eb294bc44114154a5653492938d8a282a5a0c5b3168128fe50c87c7147d4a469488a50a4cb262c4e1926513ea223464252918d7629a2946c8d5216d48fe59e8c84860730040428303247e23926b9c5b71ae5395e1538e569f1321f443d4b45968a0c942db85630ac24a347c4528f8c0a01ea946cef3251706240075289848a092c20b52878e7e18343e95285810a0c0c16f42179572173c39982169543017455052838be23f02940c74103521a8a908cab90f96484293fc9e7132e30dc4af527d8a3a133293dc9f5138632144c54a25944a2b0c4b75279836244a242ec1ad22d5057642e815ca4ef392437c860524ed2a8e38c8aa2a4ef039c2ed52758d0a4902720c6ff031d373e34386890ffe39046e78584a4e72acc12083b6a4e304f40a380d2a22f0ccc88b5265a4ca270a937c107072549b61488410a1171ed4845526b804613dc60e5269943a2fac4d652018f6a4802933c7b50be21f0c4a688d5158113f61bc87b5164622647a8835b0e1213f2920c7b92481499615388c8a4c70c44499519b9402291c5f48a229fef0a9c1ae4711a1aa32248bb90b323361c447a889e71fee27b2930c16f0ced48ae19f84189d4b447475249ff941227fc9155161944e45844f48b2f13a1496e04b800e9553086492d8aa9001d2a8602a8aa0a4bf049c0ae525d953a183c55b87d6903b207445b525b84323d2292cc60d156a1f5281cc55b2071495e3f388aea4ab16d419c806d02da33ca8fcc3d323f1399e733803483fb07340fe50398ac2158c81c4bfd85f62ff2929c221031d494608a811705a1493e4ae895f165e25d2926c7e50fb6106c0b58b56855f0abc3fd524b862625da924c7272451491e0788f18a48b0a944015149a2923c6a6cbc14b1b2d490e1378368a4830a844194c1d983a176a91fc89305c148f680e83d1082d48ee004807697072e0c49b523993aa0a844d05237879e48d680e900ca4671efc7bf9176a463387440f5149a3be00d43b19148a45f1fbc58b522d867e05c420d5131a262273a915c9cd165e27928fac0eb225a47d408b8676a45313147975227804e3cac08e82d6a147428c01352259e5e32dc262901ca4473cac806406780ce003a910c00713ad42a62a184f899cb403467290a8a43f38fc3ec4f3b874e0f3c79d83670432009a90ec4c509f13d9e1c88f669ef308fc7bc521b8bf639bc3e145058a0a39e290cc7ef02e22ea209cc139021b04340b9521788e6) (ReplayFast.packedGroup 6 0x38fa95dca2914b625dc53189fb13921a1495d530ba1d64af2983ca0d13ce258c60689b6a57b28a44f1897713f6272495dc2a71c763032932c1b30d3d471e4f18a1f1b1f28a44bb89af13f629146c78a689e3f06bc34f4821926636ac4108ebd261136ae30192b5115e1f4c1278dab19224aec1da4821926620843eb83710f523c7c5de92b91e364c1c63c82f3068e278c0d29179143e1a8421b91c712ee26bc46189fa9e3f24cc3d387a90fa61f5c12785610ab607ec64e8747159613d42788c1d0062121c9328c91067a0cec78f526586860d0478f4821926618343078821165638f2410c821170a4b748674821926618340fd8821257a38fc8618f2714b6278c52490eb24ca1aee35d8a509043177441052b7a56e2942410ca4921d631e450f883311a215b44bb805b135d07ee49987dd256607ec410860309464c2679a90ce89471f7441086032622369c3ee88210e4a1f5455c92b318f2180c988824704960dc42ee89e3000e1e5c98587af0946081a0fdc933177e4acc3ee81fb0c0622bc3e98c9116ae045c08886770a7e30a20fdc93308be156c0fd445f8fba4c220fdc9330fba117c6a881fb0c1e2ae45ab87d5048e1e3c67e87710ac600bc13b8275014e0bc222fc93325661f7422f931326224c3c4f15313977e1f743e987d716ae1cec2b081110f52176c614834524fa00cc2889070a62318343078ab916ae1f54123930ca61f332c003445f8ab6117a986c79719fa152222fc933256631e43ee89e326124acc3ee81fb261a001a0fdc7dd0fa61f5c5ab873b0ac204443d487a708be176c61485bd175a146428881fb094d4c362ee860f15722d5c14987d50f1e33f41b8824b0ee209d40ff930b85e64a8695089aea57f4afc4ce5309a50e1cd471e4281936e264c4dd828112b532f665e8a0ca47f278c4fd8a4512ee45e44e48991247e00b2983c345219d4c160d8916b0812081a981cf290362081c101828b03d124ce2ad8932a59b287c4fd89af14de278c52292cd12ed38ce3f68b1a93eb13ac34e4933926627d47199301866e4bfe7948f1aa5fb06c48b54f2983563ca297dc4f30d3938ce53789af13c627d44998e3315e6344c3f68e0d0542395c50f52f7989e4bc65aa8bea9caf296c97e92f89c6727d449992f114de28a471989e3135e287c63c837f15d61fb44e492f712ee10dc02d82f9010a1a746d8848f1c921774505816f0b6619d2719c9e31a2638cc57587ed2212395c74dc3410b661eba719ce9b15d61c8c80391df0d3a16cc2a38e33093e419274dcaeb0fda3a6a55ec05b05f22af274dcd1318f2278c50f89af1392395c4bb837f0b66151c17c8e9b11ad4bc653789e314b624cc97892fb13ea4bf60038a45143e26bc53485f1189e253446a90b717d615b421b8977009e1a74724816b25263f562dc8fd4a5f7344c63c8a5b143e4be652290fd14c61a14941449f8fd63f9414b849f0f2d4bde50f89af139225f44bb52f193c64bc44fa52f586861ea2978c00724f71fac59449f593ea29ba803d27b25d139662db8e5893eb27d480392f1064a3d8c77952f1926627d480392f125e74bbc8c652f1a28e46b4977c1b106763ca272bca5b14c61a1472b4b878b6e2e1a803d00713c5447602d88d5110a2fe447082c4a00f27ec88e893313ea401c4d78f6323030a8450f91c112ed3d8e2db8f62a00f401c4fa893313c646044fd52ed8d3e4bae0c88c3ea30326bc63c8a1f223a4704481c90312ee16dc969410d8cee04342ed500793ea24cc3f491472302354479a92e914b627ec4f19007143d4ba6391869d0d3e4ab68808de0a00f44746898977135e0a841078881200e20ca8c0d1471452460452d52a9a5b60bfc4ac518198f21fa43d487a705e616dc1a3927b2302272c4f3895f13ca26cc4cb911d2559460663c89e3223a287c4e48977181a22344418929041e269a8a3c7e91d9527d64fa8a6e9a8f36c41f480551a8d363e1b982a102b2016c18588c3041e36c41e083bf1102221c4418b7d120222a464983ef15260a0c6c74ac791aa223c2b58439158d351e070827f1a8d27d652d89e3148a24cc954914723021fdc75e89f5143d46064f189332552451c8c08325200246aa967c6cd1321460650f9181148949d6391869d0d3e44040d981ab044546062f88d1313f62cbc4a692cf11aa1c8c7ab8eb0a28f46043fb89e3000e287c96e9146a303278c4998a1f148a17c48c08947129a235475884370d3a1c8c5319275135d49ee391869d0d3e44040d781a50445470602d830b171b38d45c68f8693eb47044fa86c513c947062f88b2f129a23544478eb1086e1a840d891c10d8a49ea973c1ab15ad4b9688092e3a2ae3b9438252dd868a1ea2954c9e325523f5c96e52e1886e42da96ed2a925ba4b7e1928ef2a5bb287c4bb8a450be227ec597895310263ee44e452cfa52a4b2e15389c8a553278c0038f4f22b14a564a68a630d0a21628acca1f228f4b3c52250078d0a298a7ebc33d1be13f1e69b865e9e9f0d146f84d59a2b226dc4f3896305fe3562058c0b1132935665088a0d13ce26dc4b1802d17532cf4606493394de29444f1893314b52bae3f685b71ab125f6153837f05f238d2499caeb17521fb4579897d1f6e19f43da8aeb17521fb44be85b30f5e0bcc19b834118f226bc3cf92a9111224cc4c54ba994a2278c5d48a5a9d7b))))) (q (q (q (ReplayFast.packedGroup 6 0x152c0b7867b0b6e25dc6fc8c1f1dc6272269bc7ed1d96455c669d1010d392e866698ba0826304c430187df0fa6296c33e8685120729443958a628263296c2e1862b0caa0ac433e868512062e8450f8799145229a44fd8a6f14162fa409888dd16460e325d0ca51200e298a481c67d143e1e7431f8641174227ec5378a5106e646048e08f9d12052e86342867d0f5700d45288a630e462e82330ca5b13c64b7c251863f0c560a8433086030fbe1f4c3eb8d371b222c2c87584f11c6216cc33d84050f5534de3ef86030fa61f5c127837105420ac464883b5022e363c50f8e930a9619ec2db8a29141634dc66a4e938fbe3b2a6c7c7df0c061f5c15887d3049e0ed408b82a10e4a43ac6c78e319cae28a26c7c5b31c61198696f84a30cc229ba669caeb1b1d1986320863f0c56334c50f87ed15d63a4c1a087af0cc216cc00d8035051610645a582049d271ed41bf82a105622cb46fc49d993b23dfa72bcc7508ce282a6c7c5b30a8e3f9400c8f3c99af0d0466b8fe499a7287c6698a2899ab27ec107897699a70a841588a6f06fe1ed443d883310fa251c4408be91d4a00d43848a0b174229a44fd8717041e29444bb8f9d25da27225d0c7e90a8e2e82643c9ef041e25aa44bc28d0f1d128e96f889714b6128c6f989e30f32128c33e8cd50562001c50f879d0c56321c9828cd31cae29ba643cc8714de0ac472b4cd5856233540034cd3949e42cc8cd837f19a6461266ac7eb06820a5c67f865102963352643ca4f21664bdc4b544a393c628a415884a3000e287c342867d190e363c9828a511b92298a643ca1f0c56291433e8c8714dd128e342867d0f3a1e641588e9308be1f7452492211e6a128a749c2b1143e001c7db930514a2401c94a8a611d2628f27dbc2b122b137ce5de8d911491321e3cc82b10be245fc6f9894d11aa237c459858491e31e54643878e912f296c96f88f11452278c50f864d0c560ac41508fb72612225c6c890eb119223745f48007260a282a984c2a105624c446c887e121d6232446e858900fa4c5c98483e49f6f287c32693150c56052c0a4813f262e0d0c44b8bbd17721f8420c824905364c147db48978c560ac40039305112d4c5e15093111b2243ac46488dd22b60cac1755315a62a278a44bc89714dd3a1e1a185b91d0d4c565df8a1f26234c44522531397d625da988d26714dd4c2e46d89c891e3278c96f88f1143e0ac40038d8f21764c162dc80171a7a19440a4813f1985363e1588d8e9e8b0c2c4ad48f193c623c415880071e8a43ee55f8a6e9e8b0ac453780070fba3cd4251930a9a6f3d14440492f86e60a84107892f12ad2afe3ee92dc954b13c42a648f79a6e1972478c9e3143e499c52248978f6a0a849338abf18e914362ee912d0ada37041148aa487970a440d78fa88783114c01341318d121a1c342867d0f6a04c438d82830a0625344a7894711be248c44b86a90b1616141e0850d0a021dda1e0c1330c7623c447b8853101237441df90fa826304c42fc83c082631ed41b982a117c625344a388d511be225c6e0880310aa21dc1098dd101c204c42c443c18f6a0dcc15092e5100e207c440888510ae21d43fd889716fa25341098dd1079614241e04cf98b6a151c67c52e5903e208c3fd886900aa0afc1618309033d0f061b987b50f822cbc27082a125ca04c41e090faa5cb18ec47888f7155620241df842896b7150c5ad52df83f629b2792c5031e4940b61a8902c81ef002407b4abd853e2af2666c55b1de5028600480a08fa31f446664ff987523fe28fac7e3212e325481448e38fce238a40cc30b10313c963da8f2499af1fbc66b40f3a32e03ca6d0c30b1b41405e18f930491eb0bd447a4d1f804247d2644cd1f191103de80b80f6a09f16a45fd4cd98f62336280cc22120311f463e8904e955f1bf45575005804a401293bc64124ed484690892b897a30f5c5e852bb8c1e3c4265dc025197507662b081d8a297003484849138f62244a2e5c7b30b953f0e2ef8fc29f0f0a847c350998542452a5b6c7b516d93b8e19390988803100477152a987ce4aa2282c4d50a0929c61588a709def0c7c5d34e7989aa39e22cac5951ded3bb62168eec9e2f093c78b5267854217c43da8e4b189d3ea619f8fa8a3bf2fac32c865f0c6a056a59cc3c102aa2ce28e3c05d0be615b2883c05d0be636c285fc63502aa196a7c6c7350fa524ce5918be305763e32410c72323bd11b601d821283f724cc0fd846d217e156c41050bf9b221f7c30192b5115e1f4c6488a9d0222045c3d385db0cee16cc263854a9f6f29a47db92669b931cac6a3c69d25ca1a7a5fbc373187d208623681fb1266296c53488210d76294e395920d0d3d04164fd815913c645e44e48c0d05fe02144468891111e2bf442688ab1a9a02d408283eb01f63722410c1fb14d224cc2368d91219e471c7a78a53141511b649988210fbe4aec236918b068a0cf4867446da57607ec23683310f5a16e485d48a78ac615840df81a5001d11b695d81fb08da29a485f9107067a400244ed001132111b649988210fbe1f840fd85c318f243ac5148a1f14b6278c53189fb148a29a48bc89c9135e1a1417a837308da49043cf86330c6a2344453889d020a2fdc1ae86571a8d4aee2ad92bb126620843ef87e103f64b7c8e352bb93c624cc41087e121d64aea987c7cd19da) (ReplayFast.packedGroup 6 0x1d8c10f90a4921b05644bb48c58bde4302423c73719491d660118758903b1a7c35084f5239e1d6601087488eaf06ac92945ef8f4200e40e285ef0eae1d6440e48438be2315240ec8091e3600340d58ad9004644841cf80eb21460da410d83e3006213348684809804206cc56c4759864a4bfa3abc1c525de44222f7c1c50bde1c8c3a8d1e30d3d17be0e287a1007217bc78d471b867a1bbe7958f2d05a206cc03680268d5717c453745ef835608843b7872f0e5a428a22fc72b23d21a7a0e2c1c51451071e2e9836a838b071452d41878c6618d44178809118a39e437a86ef030e16ea0e2ca4513f6287c3d08039038e071422f871b0ea226bc53483890d5617bc4a688d5110a3ac44708c3e8d5717c4355894d12a2235446f89011d623ad46e0850b217e10dc4bb8de71296298c233875d18e6162a3a8c7a10072071c0e2845f14dd1c6e3b987590eae1fdc53789af07121c6c46a88851d6210dc3a88843187d1d4675a89770be2370475891c7129639547b2843925ba18d480189908e3717c41c488fd129a42fc3558ed915260a7c17a871b0e32441c555445f88be29a422f874f0d1e1d4494e8903103a334c38041c5838a27ea40ec72b176e1a7422991c9156a482a0e2c1c51489108e7168224838b26bc21192cf03891aae53789c9071217c476c825d0f861c245318feb1e5e131c2ec9083233d071650f81c5129a071c355881d14de17be2f88ed90e1217ba40ec94d12961b1e5378977071217c46fa879b0f851aae21181c7234e36f22c1c3c304fe0fb2211c9af038e108c2c145ef87121a7c34e843703223ac45808c3e8b07287c6f989771ab60564185805b010a3b346478847153e2df42c586ab0b063db2211c489114d07164fd89af148a07143638991038a1b146f98a1f038a1b14363890d109623540e3868f183625dc02d830b02b22fac75b8bf9016e17bc03e881d08d6108c56386ac9837306c4bb4df39e9e282a6c8cccb1415356e6ad89c8903b005440e84449837056446f888f10964aa404288db0b16142405a86350d5600541708817078620aa5efd06901692ece0448f6c838b26bc50f81c7038a2ecc6f981c69767291446a8eb11b2210dc6fc87bd21b2264453186cd0d0a282c42c8f9d1765071650f81c71be6291446a8eb11b2210dc7a78df911aa3ac42f8890d11be282c531846708721a142c581c50d5a01f4563c9c9037a306a0e2c8df0b0a18cc2c5813311aa3704486829f05ea07145638bdf0d5937e66f38a689be736f45374dcf81d60dba6dec45f14d1364675a89769b1f0a7c42c4d7996463b626adc32f207134866de8d15a50e2ad2682c2b70ad9323e75b8d790b1130964bb88d51096221440c4be9a4b21f4a0e3c1c721812f7e1e18dce968b3ef495241c78f4200e40e38a538fba3c44306860f156a2d5c3ea46c185d63ec417841c7935e29bc3b98a5b143e29144fd8a510cfa294c3cd8df512ee071c4e483311be20aee35f8a0a838f287c522879b1bea25dc1c485f114520bd46d89107154223f44a690bf0f921c7c360871d103e18cc41581c707863bd4446888305760af2360c04f184e282c32d814f1faa1b02550ca1f148a17c46d888d5110a42dc55082bc94a7287c52285f117c6253446a8859216e3ad414f844112ee252e4e48f9d14151eae86c8a1f148a29bc4e48d190be20a7c7e041fb899244ca082c9e3135e252c0fd810514b507ee3ef92b8820b07ec31f8641020a1a143d592f3064a2d123d5ca630d1e1eac93a410583f628a4529862b020a29a49798325175e4a4a5a2cf63199904163f48b871d7a04124a5ca5b135e252c95992909297294c934894a94a71ed4537494ba5221fa44a58f351689252e3f48b87257900e601c8a6c8a2b17c457e8b231eaa3ac2251c1b11e5204fe103820304ce07a201cca5b094600e428a89af14a61a1494881fb1a2a193419b8f2914c640044a58d2119d619441d3814b027e1042529c4a30072205657689ae8cc320544684515935e278c7938aed0a2a29bc19b81fb0c5642f47eb8ef28a2b3c9c5378a2903f62bb431590bd0f6a3f5c082c9c90cc225da01cca5b13c60414342867d094626bc01c8a5114a6298a01cc1fb0c56287c51489fb148a29bc34486870cfa1e641bc85f10f8625344a888d511be2404758856d17d2162432c803909b2356a082ca5b13c604140fd864d191e145400383251c322cc40f1800917be341405e87ac8a2b07ec3268c8f065e3dc478d4105945204142518a1f0a2a44225d0c065001d04162518a1f0a2a26bc5d0810514892e8619d81fb0c9a06c479481e903fe3bac1674105894607ec50f851514d24a4c244930512ee041452849ff91b630ac606479d95fa2c8c61292d08a2b07ec28a92b3135d14563268c8f0c5626bc3ce8b31029200d428a852314de2cc403e8e19064a28a45d0858911ba2c8c4ff86bf0f5a29442de8f29017a078c0d8911e974301f43d685b90b123d2c46e81891646078c28681f11e7d1e76315879d1fae2e8269bcf5714a12e8653787b514524b2c72b479d94de1ed44bb8a29139219861538f8911b514363da8f5121561efa251ca6d02634b7c251866113c618fc320862b0262296c1588df3143e1a2434386850cfa1fb43ce8a2914de00d45288a6306fe2e847658a0b17d2237457e88831eca143469b872d1c92)) (q (ReplayFast.packedGroup 6 0x12f401c87e9006a14fc31f8485081a33f439c8745225a05bc76144858a7e18fc3ca829507fa44b433b4079a17600e4086848500f212f666b92c480f30a3c01c87e900f22d6413884bc890b42ec086848521ce00e43f48e0d15d6006c33692e90ee214fc31f840d16b233f480e88a10e8910363f48295225a19dc20687a8890b42ec242810c897b40741b34485807201e478a87e915d62bcc7e485631dc202a465780350a7e1e543c682950e96158425e84849dc33f247db80350a7e41a43c64cd78fd2335c72c801a80f300e43f48e0d15d6006c33680790a8a407477091398d3e44ce48e83669dc3151480e87390e8a1e24896816f01d63b8409040798f2a1e3414a87370e8a44b480e816f01d601e4090466d8fd20d043368fe486c73cac1b18f1709d6176a883cd391e31428e1928ccc890b12148a050699a3e339a36cca4f14121b644c74fb3853208f4123836699770dc460f4b9f849a06e2086c10d21cd225e89b836e87b300bc01982711dfe0dbc1b3820101d6475a137c5450cc64822086c03921761fa41ec810d0c7e190444b8fb3006a441c5cf8d9904d209bc5ac878f0e72428a5cfd06901d64b543a28cbb004e15145cf8b58a0d30da41b78f2b04ca2d627d9c0391ae642ea76bc00d1af5225e01c810d0c8218fc85d87e91cb2006c01a828d16b2225c0758ed706e23ac276bd0bb00720f6408687e91cb2006c6de862b183f287c51489c9135e307c4bb45958e46398a086c3d9217600e43f48595021a00cc29f83e30ac644cc6b98ed70c02181489690691f6544ce29f87e91cb23b5c302912d0e8a0a4c67e4ed78cee3ade09c8173022e0da2086c039217616541ec810d1ae644cc01a8eb70c021814896856320d13ade3f485631dae476c75b51378ac6086c78c4ed79e560e7c2a28ed6a26735cc883c7e91f670d1c3d44d738fd242ca086c039021a1fa472c801b006a0a345ac88970c0a03ac6144897851a1d140138897035e3bfc100410d8fd2379c8808561179611642a286710b6e04322cac0390fd200c401787a70b2a3ecc3b886050cc61d143c645959bce15847db9101179643421ecd0bb00721fa46b991070c7e190401a83d90b2a0762883c03921761fa479a8d731e2a2b2c88380330a7e41c428e810d0c0a44b43a28797223f091456c5107807242ec78a8acb0fd235cc89f90bf8ac6029c0ec4289851248f285ec2191c921c12859c5b70f4d34563ef8d150fad42ae00d82069563400c558869c9f0b0a7c7c248c58ac2158c89b88c50bb541a60d991cea08f1afc5285039898e420a806cf170d3d401e3ad869ea0071a84126869c90c704f401890d110c619ca7eec29f05ea127a7dbc56101de158c8cf800e9f6703bc8cb9209220227d25f4c16701de0534716912d22e619cc2729208959703bc01783db0d820dbc716856306d2026489685612322003c0fd818d2412386401183b8915f1f7c30188af17d23e6c1d28ab509e22b2c33b8671232e16dc0b94fb194d23e2638b8a509ee3016c1614f5589ee1d227a4c2f9186d3cfe0f482049e4f13dc34e47d18fc21f447cd4ef3851a3b8e0e982049d6f461c0758eb1a4860db2752c7970f1a09ac14c4e8d929a2f8a73cc7dd1e6931be63789ae9caf007c45b84449c6312ac25484ed0a9937e619e918a9bef275450889ed12d226841b9820e9be70d148c54dbd8676128a6adca452592278a669cae516962cc2637c29f25812ffe1ec8fb2972b0bd417e8978969b1b445054b01969a3ada567c69d0fb2113455a4aa38c1e2ae45958f1e8073156c01c48c1849606ea3b7c26b04091d6e12783b88d1302745ca44fba4ba2fa201cc0391451127e6fb87c2857731bc5f541c58576294201cca5b093e00e40e2927b254d127e8608039838a1e8401c849f23c632ca24fc1c509f62ef43d08039093e1d6c50f8a4514b629bc86c868923563a1c4d7829f0a2a22344c8897705ee2ffa3aec3430b791d6e93d81c48d1338344e4449f9042379c3918e630d3e127c974891d108e112c80e8f49006a003c1e99224893f1fac14b849f1ad21e5a27dca5b143e07145de84fb148a43644d78a6914de43f436292f90be20a7c3df894b129a25dc46a8bea89f7287c52d81c50f4200e4567901d201a1dbc460875d038a1e8401c875b07760f4c1e889af148a29a44e48991006a17c414f82f7038213ec16d9047111a253457e88c90f7e3d9c2948dc10d0e1a245514acf959e3c6a462c0eb1c911dbe3d08039038a3c6c11081a5159e23143b748c18f4200e446081c495cf0d0c6f848c191820884567901d201a0db40758e492272009a567c72d24512316724901d1fb923065de8fea8ebb07145de8a6e8eb70f3c19585610ac60ba40078cc5244a0e6472441c5838a28a22f7c1b12185141646a8859097315ac15582a91d1907160e285ef087b4a9c52d41c5943e296c0e288c525662c04669833b0bde170c52290d91492294452e8a6f0be24a0c3ce87bf11ba23ec4a6894f11aa245c6a68eb10ada10f401e89fb14c6272485f82a91006230425c8acf0eb61d7441744b9897214145734cd3838a17bc19d90e71be2333252ecd1914dd28fe5338a5d0f6228fa639ca5114d2306e36989908d57287c3558a4496031e8401c81c5118a3c6c3b1c2210ec642943b0803501de0db49248f2a958f0f6c04f8b308ec7) (q (ReplayFast.packedGroup 6 0xee640a8b4b159a1aca0d0c17b00f23c6c0d084050d662d2c1e980ef0771101613b876c877301e40bd8f1b21060eec0de81d1031a0db41b883a1042f29a44fd89af139223d44c841a19fe2085c11087d906da03ac54e417b8ab606842b1807902f600c4019876509f63b14358847d0a26003c0e8818d198a0dbc07583b90fd61e5420187a887733ecc64d8745256d05ee2b1807902f61fac78d8bd5006a03bc1b48af30f520d0c2028fe682f7294c2b180791e3600345ea85f3006a1d7c0778e2d06d20dbc0c5818d0d6e120c0bd8023023e30a20bdc3b91c32076419e80a902f605320eccdf1191906862ad807903421f442b181d909361f1c78d84fb001a2f1466281d1203a13bc877881d88f23fd23e3c0331f7a13ec3e38f550d3e1a740c484f3044a3bc23e3c7691a721ac423e800e8937076424d87c7183e01e23e3c49b00f206843e8856303b23ef47aa87c7001e2be423a90ee8f8f1a7c34e8af9085613cc007901d19bd126e0ec807903421f4424d8b451711126e5c4872d246907660d080790ac6071c0ec8acb0ac2003c24d8743114e153c3adc437195d153e27d8cc5203a13e428b85130d61126e2b0856300f213ec9458cc50eb61a84229901c83b306840e3856300f2158440e800f0f8e1d0c0ec8af90be61abc3b6826b22c609c444b83670bb20e5480e8397093606ec1a0820483b306840e3881d0f8e1d0c2b085630a9e120c0ec47c780f215842b1881d001e06840e390d9118a2fa445085f315ce03ac3b6916304e206a41b3802706e2114c34e8709143e29144d78a6f12ee016c3e3499d97d626720e3c7e11f3506862ad81a100f22ffc23c81c70ac615840078a8518e532be50f8a4514d2298c8578a6e91eb0a1447a4cad93460a7c4de4c259bb62642565c5630ed2441a0d0c1a10ac6071c03c8acb168a2ffc5c48af908ea003c60fc5f30ba23a243b64bff838e43ba5c4cfb723312b2e0d085630fee01e440e8acb0f522be423a800f0be61db48b18897226e03ac1b382c723ad2be635b86b104ea1db2565cacb0ac2120a565c54f0342071c40e87430ac615840ecc079001e11740ec876d112e44dc8b180eb0bb20d9c27c8b88903b158c03c8fb70ac2003c1b2d1711a71068656581a1038e01e42b183650ac2003c2f9876d226e458c1b383a31e6606ea2f9c6b303b606348dc41d98d72349c0c691b683432b2c03c8af9103a12240f581c70ac60d942b0800f150a0744359876d005e225c89b826b233a03ac1b381a103b2009c1b884d116820bcc53489fb0be62724950829f135d17ce5288a1f148a28a42f98c1f135e18d43198657184a3b0445583ee96831eb424e820486cb339439884c50fb20d942ed4af9865e328240ec0790ac6158424248158d6e3bfc358448589062a1400741c78ab601e40e387f70ac61ea42428031006613ec3ad84791b4e3c6c7628a8503ba06243b4881d068d121603c81c70fee1ea42b18af91b4e121440a83470ac22fa49118b4108a63c9a5f4d1d910392d0691184530e5a2f5c90e48158ac642fc780802f1f6e1db2242c1c70fee158c57c8c19090a3ef468688151eaa32b240ac563196e3c62242c4850ac63edc2b08035102a003a57cc0790ac2231624188c515ad071e03c81c7006200cc27d875b08f23b1428b8acf1fea114c78d8ab519892b3e0e88f1a914f147428c86b08eb7158c2b0928b037d13ee35985210d6d071e3ad8af909f6117c0e344fb959622840758b2b0d3a229c3ec41c789f61cac5db8acf0f9e24740e3870495f32a8c5678485914203bc2424acf8e5633844fac69d114f114c55a475b80f2229c56589f508be1d6a565d1d1157127d62b188a101d62cac34f869d159e43cc462d28b0d6d22862ed8c2909ce27d23adc72b176e4ab434e46c1a5523d120ecc3451f4d0416082803482631fa472c4105865e2ffa078c94d153101e62ad80390f4201e40788131020a2d044d740f1807203c43f68ecb00f104362d98b1e81e300e403c85b315c64424078803900f216cc57d40f1a182076407883bb007222840868a6f14b629a44fd89c9135e26441c48285038223d2086c039114201e40ec80f107760434337ca6f0cdb287c51489fb139226bc4bb83891579121678d81a5232904362d98017068a49c41f180330219076601c80790b6640fc884410d8b66005c72c83451e7a19bc7a040f1a18200e403c88a10eb603c43ad810d0072228403c848503b2079c2b1866c83b3158c4508acb0b66029c36081d9027217442eb853b0ce5121624280388eb71d6c2b1802f0066158400781cd034a437a40acfdf1a711d6e03c80391142121478d875b034a1d6425e86a1198a114c8d780268eb731f478d44bd8eb21d6a242cfb7006a18fc40a410d8072228403c810d090a03c625e80f1112d12f6462821b06ce0dbc25e80eb200d231657c8d7a890b12146d348a18c063452242cf9d03ce16cc3ef8485006a18fc2b1866d102b131c4628605217a44b2336c8152272228422584530d3619b400748a1a2661a8240ac8150d421a743ac91d6902b112c229800f097a1a7c336d1af0e9112f648e8dcf23ad12163208fb717d104367ce80390b66005c1a2810d005e158c05590cc821b418c0f481a5198a3bac103407980721e8485d8079026220540824079a1760434576810d217600e403c83d307a2) (ReplayFast.packedGroup 6 0x35143d14be98e8a2d72539c32d002e3bca1b2c36513450d261a481fe94e329c453989aa8deb0cfc68446f382b20bfc76644dd8de61bd226bc4dd09ae19625e2ca610cfe293a1b2c9bd22320d92205c40708163d025d8c6c30d9228125d4c29119dd2e5614981ad040d2e2600e80ca835306a434f4a018d7a1b245004b7b9656009c3ec824b0d3d2dde1498207049a1e425b2c33920012d1664e8b7a8de71e643794b41a07a1e8a565c6db14012a863688a4c84a30a4420881f304a1294e0b28c6294471b5436b898092d711d4252495788621ac24a4c4830d61244e0eb9062915f0c244ab489787123f72431c5b125a51eae2be90028edf00d477f876e8f3b2c8c84a475d929222323adc5ad15f519be5d48fb88cdb2b0c59e802c8c93119c60045f38ed63c2a2ebc4831029174656b8d7b036a009422c45cf83ae0cbc2a7cfab194114163ef8daa897b229c218881489374184498445d8ed61c1a10ac2151345108e19d8b4082ef49440bb43d996ca003a133c0c90c5603cc13387eb15da0f643248af30f5205141a18cba83f300bc0fc440d8eba1ea21fecbd50069099e06483d901de052c133919f1e350fce5338a09148615b44698c3484cf03241ec814b01de00bc03c81f9005e00c413343f19ef20db21ecc0c900f2086c01a83b90272464a079c0c90c5601e40798a5304363c6c0068bd5006a190432480ef029605240a2836f233e17cc64f8371041206343a786b708c2120c1ec8f2b108e2944531891314dd0f6686c8a1f1452291453781c70a2a23742c2421b8a3e148c35840f3819201e40798f1b0bae086c017814b233e099e3b685f2843700d410d83b906dd07e6211836e837f09ac13386b282f72d34528413984da09c435940f3819201e48da803300623c6c2eb81dd1ebd03260bd807901e603243f487650a7e229c3ca878d049244b433b86710bb616dc2068138819301e40bd80f303f222bc78d81bf01910d9651189bd19ee25aa1b1ca29135e272467b8976837f1fb4006807909f61ea43d38189031a16cc0df845d0e860d941f883f904a20db4896836286cb13ec0c488a723ce44b42a7436381d617645bb802681933c6c006800900f205ec07981f9006600c445784fb03a207740c4818d07c60dbc66285d101922fa41b0c4bd0d3d03265d885b308f214ec3d68fad0ce6032400c426f929a2354115d313143d08565098cad190d07e644b8f1a81e705ec03c80f30fd207e478d8009001a2f5401a80ef0ab61ea43d385b30b6e09bc24284830d6e30540c6836d06de0fc409e83470cee180479541f98fd230b42b0855b03f1068610c87290e0503ce0bd807903423c6c006855b01e61fb457c81f98f4e16cc24140f39e36068403c80f303f246cc01780ef0eda0db40c686b283f306240c586b3080a0d9a079c07902f6156c78d800d03422be424185b30f5a0024457821503f23cac1cf82c71e4618042a091b301e631dc25641f998e60744359876d04d634a420281f907b108560bd85b3001a00244578be9097a1a7c34e81a923ae124c89681170ce5068603c817b115e3c6c0d082210ab60ee41ed83d301de0db410a822b06c20d8c9148f2a86c301e41dc813d028e0eec006800906c231cc661866e86c304f40a383bb00f2121400e83610b6e218c94780cc86c319b436c422b80f206841dc813d0ab6003400488c524ee16cc797869f0d3a173c0c4867309261ada10ac22103420ee4077836d027a156c0068ad50d621acc80c85cf0906062435085b303b3124c33941a19f6e0d920bdc079034205ec78d8009001a2f540ec80310eca2e3c27d8ec50d6207440ee8189031a416400e83e3015632cc3f5879507fa0fe41f987af06da33242de41d98eb601e40d08f1b17aa0034529817b07760ee484183d301de156c10a822b08c2120c0ec849b06c23cac1ce83630a860a6428287638d5e1e42282d0d9031e0b1c6f88a1f145229144e48a6f12ee17c4042879d17d9126e004836d0316461c011912118510766004833b03460762115d0d902fa0d443588a850d6e1d3c0c4818d06da0dc41cf8ad9143e29144fd89c914c626445378a511a3217c417e87c10cfe244c4a689530a0a204c43b822b07d1085678d817b21060684529807907720f4c2ad80ef0eb62f54006876306da08540c5818d0d6e1acc24187ab0532071c34f877909351eae0e386b30d6e1a8434f84970efa08023b1cd0d1852008c685475b9e360684529807902f61d8c3af82211a4a225c359870301d60ee484181d10e121c8c1b683d306e2287c52289fb135e27245378a51172a0a7c2f88aa12555071e4d78a6314a219fc3d541a183423c6c0e38079112e00cc01884fb03a2062456590ef08f23b1428b875b1fe92b2e3ad86a0912f131c3b48ad4838f3c6c56581c70ba2225a565c17b1e3601e40d0803300620f8c0ee84fa91eb147428c8c16912f183455c8ab5042f08541b641a182f63c6c00681a1077601e41dc83d301de1fdc2ad87a70f520bcc10b90d9080a2be43598483092a07440c4818d0d420db43858a6f06e21f04534895310261f1e4fd8d671321085e03c83b901de0f4c84183bb04420db410b90d11e2e1c1210bc3710fee01e43d3855b001a13147958217090616e433742178d6e2a140de821689371ea43d3800d001223146d38347150a07440d2849d0401)))) (q (q (ReplayFast.packedGroup 6 0x7f401a4651802e0cfc0498ba101a10b9e2ae8650828310cc007413f89ee188205fc33f00da02f60b58cf2812f441c2b6409583460eac8584093812602f419f8017012a00c404d809902ca4c0c7b78097001a3eba04bc0bd067e02540b28cf300da013c7b7809b0126026400b930300623cf40a0814721ee02fc09f84a9035a0b342308431004e150427784f122e60da497187d9149243546a189c9143e28a45bf916522ed025604980bd067e005c173908d17322bec04b803508ee11c485f8009012a07a45cbc20503a70a5c52b4097817a4234049833f002e0a2c7d482050346074c8578097242d0b9e04980bd067e005c038806500da02e417390f7017e12a42388473006a02ac1458ee285cf00340d18f29172e00d485f84771f5902fe87b8447074e009c14882e6812702f419f801703aa024c01a8479211a12ac032851716a22d3c0554093867e005c84980bd0126051c0b2800f19e611d403684ab095213b41d3926d004d02f605e908f017d07560ea828b040944de23c91338a6a129a892d12508a629f27ddca0f1f7502fe00b833f017a2e642dc80bf14ad2e6693c9302817f02fc19f8017052e3e9c7d4818905ce2e641d35119867e2e9a5ccc1b1017a16e400b8a570a862e640d184a7088e445e025800ea20f283c2ef8a3485cf437c102841105ce07a286fc033005e0a2c1028b4b0821423619f801719e612ac254816b09da3f561d3908d004d2e6619f80171faa025c23b84730136003c5cc80349fab0cfc00b8fd5040a3ea40c490af191602540e9803508e242fa857c1e9006600bc8574fd5a20e103c7ea90dea20f306486fc29721a32d9452b50bf801e02ac0d181cf040542be2439095801602aa847c33f002e424c847800f08ea3f5c8008a51222e111c253854321d1423e7eb833f2002294400b9069174e0b4488b8a6f06e20e54689908f03aa00d429a84790956129c2da85af086e291450f90b70be22042847ca6d1622436a834c09320c30594663501994d226447f389911fae402650590078dbe29a27f8c9911fcf1b745364fc98a2e148c33c402d805a3d862e28dd4805b01cc01687c585aa17160d580d58aae3f22016c0d512ee3f744fd802d16ce272417f802306e238fc7958a6f13c645e468985530aae15642aa82a71452003c51b8ac3035622344ff869f16462264384835d0b8a1f12016cfdd13f603544bb8a0b00e6008c2d4859b148a05647f389c924f20c944c882d10aaa0c540098e3f1e5628dc6a18a6f13c6178c32d88fd120a212c40980b51ec200b27f3c5550b5229142b38bb50b363f744fd80d512ee01cc0118d431f6a315453785dd1c7e1f5c3d282d09fbb0cdc69a40d590c6007406a4fc98ab2003a06ac073067a16c480480d49cab19545148d431ca93f1e2aa80389beb1d4451b4da19416364e36f8990957b15ac50f47998f5a12c619783410f32099c8bc89fb067626bc4e48a1f068a25dc4f18373157a12c23ccc33b135e287c19789c9053e0d144bb834113f60bcc51b8d93148a2fec5378fe90712083c44087991065364e6ad87a68f332bec19789c9068a0d0417987a70f3226bc14f8a1f12ee016c4fd8d5b148a1f7c53783890bd2127a6adc9af053e27ec4bb8a1f0caa05646fa85df1c7229bc8978b0311b22bf43ee86311112204c47d8a69070e160c11b8fc6960340fc82085b30b4201e450f8a4514523f0c51b42ef960201f44d789e31d5e27ec1b982a112ee195403c8a1f19aa220c4548c091ab627ec185815914d236841f783bb050a0bbc0eb8990960326bc4f18eaf13f60dcc1508d9313f625dc5808cd49f7b2ca495b481b939227ec4bb82ff02b202149598a691f7a3d7c4f18c0d13fe224444786330c6a213443e88ab016a162c2c180fb105e206c2488014973b0b44796807317393ef67af91789f6b19542c08a371a86178c62a4fb393f619542c08267143e28dc6a18f9b8bbe31527afc55504cd2f765ee87790fb13a3e1c482851d1e0fa246bc30b071217a446b4f558fc63c32323c6470b262be27a6c33320013d162c284610d61318e6318a28825304a409382dc9e4f1b3c5284f258d86296a785ca1f252e29424a2c2ff12e51ca639489450f1d3bc64ae8f8513293bae302912d1dc306bc56c4ecd8e261c544114e7b92fe0c6c4af47198e3239ea751c16524553a2660b856b11a2235454f894d22c23d443df924f1e9a26c271dc43718cd3776153867f1f81373e89091869473286450986d113f91ee651089bb147a27b44b48a39054e1ee4606867f1c7532f650689cf136e32f475193069b574b1c5974d678e721e422b9c4370ae535668c48ddc9a4f140c9038f249a2b06340f04d0d83222fda685cfa91a1306240f447c9871e1f225b8c8230d162dc2656c2fb19592b2e411881f10062b2c0448e1299df06c43524ce58be224ca664d08f18cd330e0d8930f22d532ee11f8224995f06c419c82ce995b0a7c73b4acb90561fec044850895431b6c36e89809497074427d4a07940e299452586d51409281e5658aa1140d2b2e3678aca991b005c2514c758f6a0a9c3494c638c6a227a53bc30114ed2f867da8be098531ee433f8c74983f3d444e74a4790560e2c40f4a019402280c36a8a46982f273c6ac8a1c968b1f5c5a287d297632ec450186db14a92ffe3c382650e052fb600b820097d7) (ReplayFast.packedGroup 6 0x1a7400e87090e8a1cdc3bc806d0e361acc0f0802f0156032c0a7856108e2350c522865b11f62c8c537850d943e14344f14aff8cb62912563c44b08ea29f45e34a87901214b4016802693f3012c60c8ebd0ecf10cc5e344ed93f217a44f3445994de28dc4e48a1f145225dc2f48aff18010c0e82989c9145225dc8bc830282f336ec6a0404ba5de2a1c0258ebd0f4e2f1c0bc85b3092a359422c4179a0b2120c0bc81e109f51166007804b1d7a2e145438aed0ac63c120bcc1bf1785012e543800f25de202457687dd0fd21564023804b02f21d14013869d08a613b422c8bdb0eca1d9c2418f8e88b32d9c19285bd05a22e2456383b682f31fa43ee800f0ab2158c02592ef15da008c0bc86b10d6e29146c387670ef2078434e8ac7166211641dd8fd714de27ec51b8ee3132105e63f487dd001e15642b18a87009a012c02392ef15da3a8c73386af171205e416983251e092e2619e8fd702ee2e220bcc61f02f2048416387ad0b7a3b140ef8f0594de27ec52289c914523ed44bb4ea38fd21f7400785590ac62a1c026804b008e4bbc3478aed056200c401784831fae3a8c0f08b67158e2cc424a83bb14de27ec5228a3720a63b8e4bb89e3062a40b2751c7e91fae1f74238861f1a86202457686b315ca1d7c3bc869f0d3a10dc24a8be10f5a0b1c09091dd029e305c5c0cb810cb5399e35984fb20e5361e35887651029342e3f489cc99ef3e7c05b4c298d3a1d9c3b28b79101210ac225844d006a1adc00e802703c22d9c192925119ee15746144cf7813233da0afc09902be33de03680ca9853155c22585bc981f30643bc8b7897c31e9c3f48a4497b71acc3c881bf03c12eae7c391671d092e664fd89af13923da45374b97a29e009a5c8c7dd1b092dfe0428eb296ef3fa442c4b11996e0352529ca5114a61b545364a5391aa287c2448f0b1622294c5228bc113222c662b7856b00b617c487d897694a7294c588c48921dd1cce3eb87331929294e2448f0b143e294c09892b694a723548d14a3f813a4332507c1b3004d24864ff89c8923f062445e488b9e9e25da3bfc4ad0aa615643bf8f011c850b1622a85ad0afe013c350819105891e1644288d50616287c7c2820f00b6272415082c513c606441338a371c7229142d98785132206645288bfb14de17a42b8cd870ae11e162d9903e846f0e141858237058a016c50f9041187e27223b1c5670b6238bc5da46518fd61e9a238ca0f146a290c2ef8a1c888f1f543e983a31929103e72f868b0e410f0670d82a30e420b9e34688c884a333dc44586f283d33c5c81b41d5914e13320e9c3cb078105062b78a1e818b30a453140bf96a22a0c1eb8acc812f11d422584a6812b009c5958ca480c7005c19f81d501260a5c5888bdb1f5200d40b28063049a08fc12581af04a2106c93887e50fde16bc04a86af09322dda04acc2d038d018e00b8093052e0cfc5888fa903a202540b280270372018c94584750896129c04b8ea30836051c08d80ca812f1e1434e4063867e018c8344095804600942a181b908a61d143b184a681270cfc00b809316fe02540ea9093081e009c04b829716223ea405f803502ca032c03282e708ea4a2a05fc543226e1d9427a8790812f025404b8065211d025e5bf840f004e025419f8017212605047828b7f081e009c04a833f002e424c0ea8093001e11c483080bf018a013c5bf840f004e005c04a84a709e2149c2d785b514fa2f840e9833f0b72158435886b70e9e025c16681f123e1025e05f85af03a616d4522840f012a0cfc00b90931f522dbc167827b04460dc43858a3f0eee248448f88d51646025c7dd8a1c83a72dfc2078027012a0cfc00b90930ca24464032800f08ea111c253409583a62dfc05f85af002e07a414880272232019404a800f0ca2111c21984a683d3074c19f8ba716fe3ea40d6802703460cfc00b820503a60eac05f8065018a4a2c86f81e908e119461d584ef09e21f62238c447006a11c489941d3817e16e419f801703a62e64536840b94a207f635e8a5a83a702fc0fe84950b720cfc00b8065018a102c53e81d303460b340078471006a2e5c0f4c1f10ca207a20e9c5b903a63ea20fecb65017e2c64062806516fe294c0fe80330b6a16e419f801703a608141458fa903120b3417387f1181d2c665bf8a5303fa00cc05f85b901260cfc00b8b99198e074c1458b1907ea0b425bfc093067e01b40b58cc694a70cfc8008093002e0cfc0b280cb005e02fc2dc81d31f520a2c166865187ae294a145c33f002e342c10241fd817e16e419f801703fa019401a8b991faa0a2c1028eff14ae150c3c884f5094d102e0498017067e032c14590df059a3ea20fec017067e07f405f85b901260b9c52b8e6726050b9e19f8017172a009c00b8543094e0506223800e817f024c19f801701a22eac05f86f500ca0594173840b03fa19440a08b7f0816024c37a8165002e0cfc0ea803496ff3cf42548e3109da2e5401341418126005c19f80d100ca1bd40b2840b03fa0502328d2170b2d102e17380931722102c05f801708f212ac29a8027081f06b41488fa8881700cc04986f502ca0cfc00b8651207e332c205840f20563cfa328c093002e0cfc068806521a20cfc00b82970a7a08147d484ab031211c400742e7802e34f400b833f01261bd40b281fd17560b9c32841fd8346)) (q (ReplayFast.packedGroup 6 0x81a0d0cfe921b2181c3af81a0943b167423d8596941b184465c49d188f610bc7d649c19c62145c255491b86e23a621f8c0f3064a0fc2446d05b082105de19e8c411ac604f40bb484388f630f45a7851715f11d9e7fd8d3a8e431ac47f786b68d47006425645cb950611fc0eb84fb16a23f840078c9f1fbe2f2221ccc3b1e463692216c04f00e2474a207c7ed1d350f0678b811f0d4613cc21691c5004d041e5918afd0f663a643df856b0476041c26f881f100e007c41c88b7123610e42e5805f056e0f0420788c88b97000c01e8693088910e657e856b09be1ecc463844108721c841e0805f007a00ec46486e70b950f0657e856b09be37041e087fa8db3177c6b7466d8d6211fc5a78d6d031207cc2e8458f9392278c153866c81e72704079804b15da1eb46048bc70db2163c52287671a8629bc6fc85a1003627ec4bb89e302b2274459747678ab6163c60480f314de2bb402589c1178e210c7eb8766908730245378aed1382163c51489fb13c62cbc591888d15da2f1c2c789fb12ee278c6068ccd1391163e36c8bc718121eb44e080f30096099c6a185810b42163c7f48a5d14de1efc4a688d5176a3c2c2b546d9809630245e387ad138203cc5768843170228444f38a1d141a37e44b181590cb623ec591858f0db12e060798a4515da012c4e087ad178e210c4fd8a291bf216844bb8f0b02b22e02607c9e317b7099c51b458f8b1e30b2486cc2d0ebe3f8c3804843981229bc4218fd7009630245e389c101e62bb450f8f0b0ece15ac13388d111aa3fa451b88b1129a171c3df84af0e123f1452e484381e6291457689fb15da03cc6048bc7108627244e08c0914de2f6c486865a97c3402c01a4bdb81e616043d68bc70b7a012c4e088fd11f623545918b2f14a2287c4f18c6d0ada298c027875f1e06068416985cf2289210e5378a4513f625dc4218a1e978f14bc495801b150e012c49592b693af27b44dd8969181a2752336d179148a27ec4e48a6f145225dc4f18c7f0cd925264ab88a7129127064eb855513820c9460480f3171334c453749d793820c946048b6701e611c44eb85a51fae2e1e2b08f1b03ba22f24ebc0f313820c946048ccd08e1126e49880430935270607989c106762bec60489d70b36156c23849d793820cec60489d714dd2d562b08563001e074445e49d781e629144e08afb13ae16c496b49d7939203cc4e0833b1812275c5aa826708e12d5619d875b00362a1e84980d493af03cc4e08a450676302457689fb14de28a44bb866f13c527062ee8a8714de27044eb85e31bfd2cc600688bc958f06fc14c4a878fba40a24e0c9d713824acc4ffca1f13f3177c51b47b98f7227521f8c3f113823a5c2d0804b256d27061f88df9003203cc0258aed13ae27042388fe914de27ec4bb815913a22cbc3df89e30e1229743af870304422a224e8ca1f129a254446a89010ad6197c7858527187927064eb8aed07e237e413389c114de278c4fd89c91b5625da4e0d2d913ad0fc61f8804b132225dc7eb8bc08db3284c6368a1687e31b64133804b07e203cc2388aed1a86275c4fd8a2918aa27221f8c7dd1e220e843ea8b572242044c1f846d981e62bb436c8fd713824acc6a1897713a228844f689bb13fe27524e8c9771a8627e44e889cf1362272c7cd89d293f327ec6a1892114512706576804b01e61b647eb89d7138225da4ebc0f31489270660b8a5114de27ec4e489e31a2617c47dc82a70d2622a236cc0f300962bb436c833d1812291453789c1143d1b66079804b15da16f474b8be1182e1b644e0c5f10ecf3c2c4fd89e3216e2d5459740f38fd23af460c80f3001a1d9a0efc67f138103ce3f487a70b6630646858aed03be03cc7c587e91d7a30645768d0b0f4e16cc0ef8bc68ccf0db41b381431b310c0e1dd836722f1077e241905900660c0a079c7e918323af45e38c2d0fd21ea417987a70b52306475e8d0b170e012c576800901521ac435b87651dfe06f407981df13f2190406483dd150e0b541b890e303aa199c06b917913924364563888d164622647fb89d713c2301c4ed46678c82176c333814c958f350489382e0950f4b5403b8115029927e63f487a70b5200246858564876f3a542b78a090882293a0efc1df05aa0ec471f85451d49077e1648077023a1f6a079c7e90f4e16a475e8d0b170e012c576877b01e63c545ab861902c619dc315815f93f62724514897713fe278a079c0091c8a461c12783b701e61592025c04b001a06ac34f81df0d621de43d3815f0b6616a456b415f83be1ac40258f29064a00340d5869f0ef2116439a8ad90e120cf417986a115da00b40af44599b0a31ec56b41df88b21fa40ef4459809606ac35092ef17aa003457687a7092a2b5c6c2905909060c0e3b2907083bf012c0d5869f0e6a1c24794833d064a0bcc56c8aed0ef2077c2a98d6c83bf00b4350815f886e29bc4fd8a451392287c51489771f6645e42f88e888097012c00589f90fd22a1c1818b67064a173c22c86b10d663c0423f842b08fa077c2de801d0d3a00d40af874488b327e43f4804b0ef230a2181c04b166211fc0258b31085629f44fc869d0ef21acc0f081bd0e121f746f390d908c22a1c3f4868f15da0ac456387ad067a193422c80c906052cc63588c0f178d2b1e4fc87e900962b1c54385bd0f4a1f740058aed14fa) (q (ReplayFast.packedGroup 6 0x1d7c0fb878f05261e34381870109ca009c70486b104c64aec7f141f7828a2e744e4875f14da1e2c3f2872513f61c041808e090d62229c0e8843118d6302401284bf03ee2a24287848298131e2c392875f0e02382435881d118d606f45ce89c914da1f944fd8301004e30244f182a71902224c73e4c6b804631aa287ca290e4a1c0453680271a46139c2728d430a1e129a486c30721f2024c4bb478b828a1fd4486872314a229b43c58c869a833c6c51b4a919e1642da3c5c75f0d6211845ce89c914da2e943c5490d852e12fc0a28b9d13921d7c53687910d62118428985490f17018c5a7897714520c1c0428e7e897f1d7c393879103eb139438041458ebe29b40a281f5097e1c9c2a28790897f29b40a287e3173a27243f789fb060238240e884bf0e1229bc78d8feb01aa28dc50f85e909872a443d144bf9e3624320fac7ef0fc61e2c3c3828d05261d7c0fa8027098612fc01a44c38ebe1acc149875f03ea009c5ce89c913f60c040e881f70e02139c26186b100622a242308a29090612b42da8e2f1cfd07d65ce89c913f60c04537875f004607d438187010442358a59ec5e9143d07d613d89fb173a27244f18b3d037a38220a2cb9d13921d7c5368d4104f60a5c149828d13f60c046b68027028a00d41f1853f0f1a1c243928a6f0ece278c6b787a3126e2c8c6c386770c7e147c7f48ed5152e07d40f88f2d135d361e0b68eb69adf29bc4068d6e828b1d7c0a286b29adf17748968fe90f7d35b639385450f1905165ce8d41052e0a34149875f03a207d40f881f7028a1c9464a87030e021e343ed826309ca2ad20a2ca6d04f627244fd8301037a29bc59e89e314fe24dc49a8b2311062a7c6b687090e4e339c3c48163028a26bc6b78ed9145217743218676828b058c1cf9227028a19da6b7c9c9135e2e647b6804f00fa021406589769adb1d7c380878d09ca358a59ecd3b167a05e26a0cd4114d9358e6358c2c9a831d7c3c787950a8e1c8c67aca51190f1b545054c6b9e363f8a5f6d01d07a6105a5cec1d71c112e062d88f3500362e041024b358aa6287a596c5670f7a291496c90b711aa381a330ca290cc208aa580ca1f15c317a451b4acd8cee19d42a385c086932fb41a44a9d93e21b2c4bf4a13831207824cdc7ff083e15ba497c2f312be400418989968b972d442e581d715062b340a382ec8c331b9c2e34447867e2cd21d2c447165618641d287d68cd324ac22a8aef1e4612b43348c6b0afd07ce34f869d03e615f42798cf4914b1cac2b2c7d30d3a13cc71e45518b3e2fea292c833110214942a8897e8a4b0ac41b982bd0a4a24bc4cd4551856227bc0cc8b2d24fd14966438a1288b7325c2bd902280d700cc1f1404580d6157c0228a2884c30c941684105864a2722022c0450fbe3d7c6a1806b1ada0e846b18a45146e25dc0ac8559143e177c62a865b139223f419288d525a101ae02287dd0fbe35b41d08d6f1eee01ac13382611ac6116c16782d1009e01dc96a8023193a0db41b486fb04421bf47bc800f0aca0f6c082855d0866388c325852503ae149c2a88a1f148a28dc58085df1df11596133855d1452350c52289c9143e28dc7cd897688b70114130806b04ce35bc7bb87dd0fc235b41d0833b064a3c8c3d2845b05aa461c96a8c9d06da3ac437d822103c21acc007855d085e390c8d6445b874209347bc81b71e660db43338d41001a050c0118c9d07c61c1c01984ca84c301141d0845b05a21e94130445b9ade3ddc3a0872b074217bc0358267008a1f746b692d506da477400681ab031a2b5c2b28ae1221109866b683a10bde00646b78f77008a1f741688e9d064a06ac34d800f08661c8425490ba80d735bc7bb8045074201ac595873f00e62e7474e87a504871a6c2bf406b848635bc7bb80450fba0e8422d88a504c22a7403580270e8e01cc1108eda80d735b427a84f10aaa01ac3514a9d808a1f742a98557117a42ea130c3a104da06341308edb00e62a72452c0450fba1f844528d6d07421e942d682cf173a006c0c58f790e620894136820488b701146b78f770fba1f843ef83a11e660db40a1845b05a2155477d445b86da050c1928f230f4a199c1f1909f00662a942ab85530aaa1acc79e8efb08b615fa121cd6f1eee008412185551a8135be0228d6d07421f2c6d28edd1ade325c11f857b05a935be6e7818b047e003c6b78d87085e1a726b7c077004e4bec76d404587421f5c0228d6f1b4b1824133404587421f543eb84f71a0600246c38d89004e38ac02290049b0f008408e8eda9adf0e843ea87d709ee340c76e8243192e009c6e7811d03163b6a6b6c3a1067a391c16782d104ce01b40328d41047e009c6b687d509ee1f5a6b6c3a1067a0b3c723826705a201b40328d4103162a246b64d41874235026b6c7df148a0cf41d08e4704ce28dc50f87dd14d228a46b687dd203135b62f78f4f14a2282c6b2c5312069358e3f089fa9a834084799406b87420cec815914f05a22e7403580730e6238ac07a802f028608947994d099a7a38c2681c3a10faa1f5c5788b2b0e82044c89081ab23b932e645e84330d6d31b638b8cc09883056432f47338e66111a581c5df160530ae14b8ca88e672adc3994c2991fa235471c464983820bdc042864918563db260bc5ad0ca1302601082191fe52f263f28d02978f0cec0794b819a12) (ReplayFast.packedGroup 6 0x56432a8a371a86352432d88fb120a231c40985c9124a0d5407d44239452011432a8422853b26bc3b98655053a282c11b8fd70b4211ec00c89c10d610a764d78df90912159c4fd801b12ee255447d829d1e163dca14ec9af0ee61b7c4c88b79067606c43a08207037e0a72211c15f1036350a177c07913f23952128d0bb046f094450f85ad0f5a108c4d78251143e41044e485ad0f4e1f844fd87dd14d2154c749834512ee155452281591452021417a829f146e350c5bf8c5511ba239446f85e51106224c40988fd1c26022c11b88f684a3108c4d78e93148a159c177832f068a0d0425889c912ee27ec2d0805b145209440429179191e099c6a142ef8ace108c7498a450d76099c6f882ee8d7730ec2118e931a862eb475789fa88470cec3d484230eb6287a211c7df148a1f8419d8c3b145201142b386bb1a8600e46f8842310351aee19d8c3b0ace1f843ee8a69008a22a452d8f4f02be330c35d4bad8ace0f9c5d680791d263d3c51b8a450bbe159c8974bad8ace1ea46f887df148a22a489785df146e099c17748a99be230ec022815f084703cc7eb904920da075c7a58147035a0f84755827708461ad23d2c7a509610ede47e88fb11aa2c8c1db8f951d31187e133861f008a26bc4548a44952330ec00d48a9943e2e5c133861f15221f7445480450bba2eb4604c9fb146e29a44bb830b1c72356c57e89c911f60cbc4aa8c3b14152eb66f98b9784ce187c45480450bba350c89783451be2287c133861f1522350c3e587dd0bba29145348a0b186a23f446a86d11a6e15aa599c36d06ce050c1f14a9184ce187c3d48345152222a402285dd225d2a465488a1e85771a1414f87b705752a4645482670c3e01146a18a37148a26bc72d897714cf38e4486cafd11f623644448c7b141617744bb801b147239e44e4878b1f0a06441b8890d0fa928e652289fb14d225562988c40921b31ec505873514a21afc52d890d03a22a22486c2010efa1aca454c2670c3e229e3f08b28902b182c03c478b853e3d222c8ca5b13f627244c88c8513c5078e1928f290362078c7548b670b22029a0f1c3251d5200bc0a381e31c3105d692881748edf08841b6476b8bc63554660474d8fde498237ed063005e1dba13cc475089212920edc03503b640943b5827889cb076c69486b2886304ec33943f78d3e1a740d98b3287e709340db406584362052021c06520563c6c58d87ed008607ec1fb872d004a40ac3848edb009e287c7f4847107e615b21fbc06500860ccc1678e21049a1d321f9c8d5129a07d2032c065008607ec1998709075239241f9856325623c6a1f9cb1b07ee41b41ca837106661eb43f68471086216042d08a5114162ed4220856b11aa25341f986d114cd10c66a18a6f07e6253446f915c80cb010c0fd870901261394724806506e20e542188df315d62d5451c8a290dfa299c5048a4f146a359452146fd87e6253446a8a908863024c02184e51c92281a1f9c9550f81019621881fb00861394724870906660b3c032804f0126068c00785611fd615742878aeb1a8611c451c83f317ce15b2288c3d306cd143e5348a6d09fb1b6c50544e5804600841d4806d213a1d32021c04309ca0eac19982970fca2d5c58b81192499139619983ab05a2010c049828d00da2cac50344bf8d6613ec3b64043897e010c1d581fb06662d8483382d0897f010c1d58333174e0b3c034824d004e13dc5b043d992ee0c1c4e440438086157c1d58333097d010e1ec904920da3bdc0218eba87b30a343f383d907560ccc16781a31e3512fe16781a320ed10c619982d087b3350c5368977139228a418380851b850a1e33f8a5083f70ccc2ac81fb07560a1c167428d8fc22c6a0fdc1f709ea156453e833303f607440d1818f051a1d0c37d86b2851b0a5c0ff4287834607ee2ab800e83ef0ccc69a83a7172d07d63df8a6e828b068c06a40dd94da2e740a28a4503ee07d438487250e4e339c53780dd13c6344c0fd828d126e2c8c7a88f7f0f7e27ec4d792d9066634d20fdc9c9060e43e4180897713f605ac1d38b1681bb07d43918a5103ee05145ce89c914da07ec06e86d5051a243450540dd8ebe0a5c3ca8727203a1c945378ce70e1229145ce8937126a2c8c54f8cc1146e03ac1438bad0dfa037403190a506d62d3c1dd8362850f29bc6608a3715aa0a1c149c55525b10a1e5378feb0f7d07ee0fa872514de1c240a28a45173a27243af8a6d03d627ec180828d126e2c8c6608a3703f60a4c3928a6f0e122914391875f14a229b4180828d126e2c8c6608a37126a2a7c67380f90ee61bf485289af053e3b640cd8cd10bea0a1a0fdc1f50e4a29bc3848145148a1d7c5ce89c914da27ec180828d126e2c8c6608a3703f60a4e56a8f1a83f71d7c392828d1282204c53787270dfa07ec26490a5135e0e241f483bb1a720f62146c7a314d907ee7f18c2c83eb07dc5ce89c90ebe29b479b878d0f1e27ec13d8301086229bc14681f503f50a364fd89c913c645e41538d3b09fa22a20fdc75f03ee1e3c1498027086229bc5ce89c914da3cdc4fd8301051a09ec3c68145148a1dcc38187010a22037401a80e514fe24dc4a08883102612fc1b48371073e046c08f83ef135e2e640ac8ce512ee287c2d785590afe07ec77644bf8776051c09e83e907da0e240ac89af12ee0ce40368cc68863)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a670c92b6807f00e45ab87dd018a1f5c1d78f111e6a45e439290eb0f4e1ea41798abf205231e41b88e19007e167c2d4814d11022a7c41980a903be0d920a6d0eb22f231e40ce8246807f08dc01f40a998f22a7c419861706c900fe01c8b570fba03143eb83af1e223cd48bc83dd0e4a43ac3d387a905e62afc8148c7903d6045c088837101f21c2470c80a90b7a16040c2803f14922e3c7d18035033a220454f82dd05b601f40de814d0b261ada0cec4e3042a19fc4f9896f041e285a01fcc790f3e222410a84410d4e00fa0c2cc7913660a044d8403fa2f231e442c879f10f620c444d888911262c1c40789c91bee06ec16e82db06ba0d6c01f812d030a09640e5886f10e6214c43388451ba2023c50f82e31c7208b40ce444198f201e43cf887b109e22245838df7143e11044cc896110322792220c87b160e11042b585df0d7e28b2171c69918e2353a054c03916ae1f7406287d7075e3c4479a917907ba1c948758abf205231e408b81111c3215545c8864b0aae156400780a9029a0b8c524824685c7292c2eb42478f3e224c1b141bb93623bc44e740c5818a00e439e8c97157238643928bcd0fba091c0dd861f052e3cd455f82e2837706ec70c80390e4a1cf45e68c97018a17743ee87a907e22b1c179832b07f20d0c3e88fbe89c736fc4d142479c321f7463d824705cb49ec95b42478fba1e9c2d2824700721cf464b8ab91c321c945e687dd18f638644d78a45143e28dc4bb8a67256d031601c873d192e2ae470c8725179a1f743d487a7048e031455f861f065e49ec17185a1135e291450f8f0b121a2c62171cd4302bd089e1508524818b03140ddce190879031606280391e2e2d5c08987dd0f52138c4ed8247031f4a7c4f140c580721c9439e8f1716ae044c3ee87a909c6276c6a882470f4e046464b8ab91c322f3451285bd0376350c3259221018a0b8c23a84990f2a2f0c56886af044e05340c7809f813e003a171c6b115a2053417286b6818b0b8c67889e3018a28a2512ce191449276e1b483db05c6399a271c2470fba1e9c01c873d192e2ae470c8725179a177427189db144b168495b49db9a8631aa30bc67f1449138e6d392b6848f1f743d480390e7a325c70c872515da0c940228c19048d100e81d89db0f7628ba123c3f1048e4b2c4f14247949243ac3cf88930b2100e63ee87d30faa047c3d487a70806009c71f8b0b048e1e5c331930d0b7216b424c84e300723c6c5428c15068d100e3ee87a9023e009496186170c3613bc2018ea50c3e30641da4e198e6a1f742b2440982e21fbc20d429b8f2210243c6423d88220a6c11e836685370a6c132836687ab0a3c1ea42ff82e216d433d412582b20bfc0924e078ff24ae26ddc0191a1104fe3eb813f0fa9361e60c801b0b7a1fb419d81b116f2081c1248d869b571eb43d4859f0fed36966b78a889b0f06c472e4d099a1238c42cb80311ffd30f62d08c3d08f62d3c28b8e309adf00349734d6583622de459587cd2405138e3e984e30fa9358e034800e9ab71d049324d559af61ea41a38da70e42174423e90f29a7706f46474d37882a106c134829a9a5334a41338ab50996338428e861f23d534a638292e3123a2ad430f8ce0824b04944aa4cab8a3e32aa051c1d70a9e0bcc1978d2905e201f453686b70d66118456880a31cfe28a2694cce50a9e0c9c1978a6d065a29444d78b9d14c619fc0eb83bb0d6e1acc64c89e321d627ec1b982a110b220cc44d888106b62fd466a82090322287c0c780d48a9f075c2a74ce583ae0c847d5906c980f16a45714787999a02b473c8f3520820cbc53787eb0fd2282c00d89fb148a0e240ac878714a243945ce8bd914c609ec6038ea707dd1e1e79a832f015a410400d8787034a0352048c09114dd1e1e10387870d3d333618982f9061629b44e489fb0fd63cd2663ca6f148a28dc5c48cc1188a39b2481c7e9200d22b64f185550aa603546a48a29115a218c0d28977176e1a7c3508a6f0e1215d41bf91f30f5a40fc4a683411392223c60689fa915b278c2aa8d4905420ac44c8890314de0dfc5b18709198e1a840c891f3129a221415e82f3061e22b2663c72314d2264422a88b496c71a7434f92e3123a3bb428e870292071cac5db869d25c62474776851d16c51d763728a510eba155406a8cc311ee240c53748f78aaa0354661872314d21cb41108a3713220bcc3d987c70656407447b8cb70a2215d41e880350d42284c27d91049987088434e89f91dda3cba3e3c9fb07121c243918e4914d22a5c4a988130f8e0eec65b8111233d1d761798a5110c60cbc1a0897713f627242aa855301aa28a411081a5010a2edc34f818f14de3fa438481bd07121d747b64c8f89f61adc45e90f31dad3216006800925161a7a640cc8111c62912640c6550b02159c3f08c8108191b363668a5a881b10343d34c81977a28dc31685df0b02159c3f08ae716362bcc635c661135d14860048c151e0214843b64c558fbe1f4a620c13d02760bc25d6c32f0f521eb4582c5b30fed19f633e8683039501ae018806a93f31c0c28e870493830e247ae48f78f4e1eb41fd8407196d22a62d8833d00e2034235dc5b106861eb22f2c3431609108e2ef8a370ace26bc2ad83e1a146108a14ec991135e01144f189770ace0a742118325199a03ea1aac03100660f8207dc9fb050a) (ReplayFast.packedGroup 6 0x43e3858a63148a278c52889c914de4b646ee40b181622ae41de820f0762043c0d690c2821f0ef40588555007201e410785dd0c0606fc08782b114d2287c1f0c29d14890ef605883b595721d040d48f1a841f06fc08780b10c0617742aa820f007229a450f89fb148a25dc11b8a0b135e3c2c5a4420f8162180c1da41bf80722ef43f08b2918e5061620d8413027a3b7a087c0b11572043c1d885550ac2158c88a8dce82bf156c5c3410f8162180c08780390aaa099c8678aa321dd02c605882270ab602c42aa807902be043c5aa415f8162043c088c03904b1043e2aa82671fae3d3c86740b18ac6155403c83bd04ce02c45de8bb90ac2003c3f087d7161613c45948b6111821394087803522de433a087c031043649aa058c55504ce0f840588b2b16f61f6434f91e3192102c62aa807907c20ef413381bf1e360034058821b09f614142ed928b021e044416a90ce8163156c01c8555077a0f8403c8f1b001a110457c8461037e099c8c8815f1142039c01a83b909ca327c0d59179197a083c00392bf030a25744ea80b11395057e01c855500f20f8478d800d08822314133862b0c9a14840af444180f2156c3ef8ecb118906fe01c855500f23c6c0069091034a292c0e88a85205e1acc24b876d037e08021f0c0390aaa01e41de826707c22d143ef8441193a1f6408885db0ab61584326800f237e318486744418aaa099c01c83e1168a1f7c1de90cf0072155403c82670ab6110478d8a4b03a21db4359445988063c621f0c555077a099c2ad919107c24ad4315863f0c82334c0af43e18aaa099c1f04441805e193460e43bd8072155403c83770046139c55883bc88070cec54043bd8072155403c8377077a31543ec8267177232441f0c55b21460f843dc43bd8072155403c84eb06ed0ed62aa8267219d0dde1bb895703a90dde28e876d24fa00bc25e43758236092c16683b486cb0b6c7af90ea85cb197462688da83bf346c0ef8a6085c7406c64b87411e250b7604083a5172e406a16dca630f6e28da15dc7df07490a0613981e684b33684534421594d24a8c53740f1824a08540788a451a1629a2123c12515120cc41238689003903c60788125148a089e3ef90b281e3089c2ad8a890aba154c8d390911fd226bc5378a0b13f6294c0788a50844f04946f98a450aa2291411389af1322049400e82470aa6156c2af855d151235cc5348259136e26cc4dc89c7137e17a418487b30da63a3c4de83bb22f20a0456b91d7031604441b74259824a35cc12c8a6885032b5c945818b0cce1aca12cc5530ab615747f48a1f146e27ec53785e907121b4c5f18a51129a2b5c44292ea848f16942a9855f066228fa113c125042b12ec3f68a44824b08545228553143e15742ad8227135e28dc4bb8e3911aa25345058a6913fe091c10a812514c631643688a6f14a21f84453899115e62b5c1878191037504962a98a1f1512156c11389af146e25dc71c89ff141629a446a894d024a3fa453781f518d2313c3848a511986278a092c2470fc204947de4247935e089c10a85530ab6091c5058a1f146e25dc4ff8c291471091e10a8a44844f08542a9855b00723fa42388227135e091c4f68969142228ac5218be300b63d4a123ca1f007226bc238822d92ee27ec97886c6844f26bc2ad8553042a0b9470687eb0aba11640c887a905e606ee5228a1f146e25dc0dd89c8842b2c844e687df12ee29bc2a98a1f13f6156c7f489af15c2016c5f28be2841f083c4af88af12b1083e107830f061625fa107c997062a25e20efc7b7146906ee14f8b02833b3e4c54441258102154c395869d176e372488080451bc102062ae85530072049403c88a71be61544113819d045a02040ef89f112da28b452a8a15134a06ec2ef8afd041e23ec63d8955140502060408d8b176d077e092819d045a089c2a980791be6272450f8a3712ee298c4d785df0575067604081cf151102062a9812500f2229c6f98551042a0674116808118f228ec4ea8df7145622043dd8833046e1a146e48a3c833b37cc01c832f1876006c102906304d237147f0800e8103154c01c812500f2229c6f9822d166a08dc04089c3136626e44ad8993136a1b6471c88d312a902066f988a7024a08b40ce8215166a154c01c80790aa208dc6e48a630102064456b419da5524b6c4cb408198f202044af8997160627aa040cc79010228c44b88b03135102062018c79048e22ac0408881110e2c1c0ce8d590d0a20ca040cc7903be30dc040424791aa22140ce81df077a230c040c081133108b66f98dbd06762a4210ac553024a229c6f985510c3e406c1138215143d089e2a88a44842b154c03c8045135e28dc2a98079041f177c2a98039181106ee4b68a2d147638e44d241258376036e5428a88810331e461b899513260ef42988159133e177c092865f0c62020406d890483bf256c4ac8bf712b90496298840318f2056461b89951326267c4d385df0cbe049447e88fb120a0dd41bb88d5118e204c2b583ed0b0610fc0a68ec10c5e171a0ddc47b0aa6452c544419d93a6273c4ae8e391329053625a882c818b155403c40a993c625dc49089fa807f00c40178770807300fc3ee80c520521ea401c8b570fae0ebc3d380a90b7205341798f110e4a386487589af14a2298c4f1867f044d02a601f80a8829b00fc3ee87a70b5a)) (q (ReplayFast.packedGroup 6 0x296c51b8a290bd226bc4e48a0b12ee08ac23388d116fa3002121c24308e23fa46a187f71e6a29a453787bf129a254446f89010526291461a8d90848711c434783e71fd229bc3df8a29143e350c52289511202253446f88d508e215ac2c28589084e090c6ca84d70916049c222815b10ca22da213cfe908e229bc3df8a1f1a86253412188d5084e26722acc72b14de1cac0d6842f0ab20874034870908e237cc7f487bf129a235450f89af146e25dc71c8a448ab30874217872b0e462c842cf84b11b5510be10e85590aae003c0d286a10aea1eb4034868f135e0c0e3ae855e85c306b451b872b14de3fa43848269125623dc456426994de287c2f48f9d17ce08aa121c95112022bfa10ec7232211078e2e8842f1af50706072919e80d33924396821d1e561c6c0e0832518220b4403481e2838309a410e92ef0e5a1c6c00c8f2b035a1cbc724872b0e120c74544861f048607041dd830306d2087c31180e5006a443c34d91ad0b6614ec25641c19fd229bc52d89c9143e27ec51b899112ee28a404281c118fe17a41708dfd0f7d090e03986150b52090c887461f843a1cb47958269063a2a2438d81ad0e563c1218ec221035632dc8708b328527350c8ae4269843a4bbc396871b1e561cac0d68e490e461c247ee833719663cec92881030fda11c47c98fe91512350c4e481f512ee1e74514421d9c9200b439581ad1fd21cb4391870925de08743d48269074e1fb41688471009e29bc3df894d11aa474a134d2ef043a1ea43fb8baf1322240c505421d866e0c948c641038836040c20a41ad83b206b47e381ad043a4c04064821d035a156c395872303b21fdc60c84c11d7a163a0d6c1ad14da08743958723019243543848a6904d21efc4a68b3b0f461b74179889c84d30764522872b052508762aa872b03b20324134831d043a29ac4ef8a411356286c4b985f125ed12764f18a1f12ee26444d7830f00b63e1a10ec72b03b208740648709063a12742e58a6e87631eb41d887a68b97278c96c8a1f12ee4bdc4d7449d93aa2684521923912d228447bf837f00b625347c3888505e60c3c17c8f710f5a26144dd81910b962a0c708849d0b79185e6d383c795ce1fda18ec31d03b20324867431d84d21cac4d78a6f0e5607ac056872303b2032486a85c31c9203e43849233129a254446a8885120229a453689e3148a4b6450f855b25ba3d3c51490b70fee282c6e0843707ce14c461a86a123be197c31a86330322216c42f8dd315be214444a831d01c20f1c8454269935e1cac53780c913c61c2439580c921aa0764919894d1676087400386170c3e39a43fe9153061a1b6c0eb892f12c217cc5e882688c3f08740ec80070c2e1c243918e6905e60bec18686db0c96187c4e4464b93662794323cb5103ae005c27d86fc8c3f02fc65046178e4629a210ec723043a17567928a68843b155403c8a6c83b31c8c53481d9043a296a0ecc1d9092512567948d6305a1124e3618a6c88bb35148be8ce8843b3c6c10e84c70df211745e9803488bb087437c85551e360034397912d1c92058c32086b303122b5c35086b109261254339421d9e361cbc064821d08ba1c1c13186b288bb1da493b8034843b087422e459392f629b22b1c8eb0f4507662b18f1903b2032472480e70aaa01e42ec85930ed2249c27d41d98e5e44b472485550ab601e42ea85db098e1be44a486b30d622f4c2d98189006a1a840b181d88bab190431f85d50b2700d4812845c8abf22b44d740c98192392407585d50a49152e36e89908a4b3c6c8cf8fdb15a906b63958a6e8193149472480eb0e561c242aa80c91e36467c3b78371023e176c26390830abe39240758f1b233e1dbc08f85db098e420c37c872b0e461554064872d203a1fcc08b83710ac214943848d1f0cea152c24c90a70b6a40bc35886a1223629640c881ad14da2c544d741ad99d226ac4fb89c5053e06b22afca6f14da43e452287a325b2315a292ce4901d61cb48fd4505889625aa275c1710b6a19ca134c0350ed23b120bbc59d1725040e134905a8143040c085865a813b0274198801d014205dc86644bd803a22a419e85b1188e04ec2ac855301550e8e17e84bc815f13941d18ab7015d13963eb861d1b11138e5ae84550f962cac037857e8983354402bc7a725ba369c2d88b851aaa015c64744bd87120a7c62544bb96be0af223fc00d08fe1c82242cf8117c51166198809d17162a22220c14b07710ef61a08fe50fd60a5c2d68b81006623c21d8c3410fed0dde0588a6e83732e7c0dc80252619071e4fd89af14ba2a5a03bc55500ed043e5d589ae80ef01dc08785b90f31043e03b8079016243bc0988bc70b9e071a03bc10f24f6099c03b8377021e02c468592cc86ef01dc03c826701620ddc00d83b1065e075c7088bd9166209140dc43b1943e26bc4f1897714de3c2c4be89c886ef02c403b82670f3216cc966410f8ac6043a107c7ed165106b654b83890d823122087c56100f202c41338365001e292c0e88a850d661db4202802f035a43bc23d80a7193e043a0d6c55b00f2003c52584850b661e6203bc079178e2bec19d8563041e01dc10d864715f216f424e84752126003a03bc56300ee0ef42ed906708b101de03c8bc706ee06b4011807707610ef62b192d508b10ec6201800e841f01e457d85b30b3e2d520d6c4c106ed) (q (ReplayFast.packedGroup 6 0x29a448184c1009a07841b2805314c61ef43a787550ea60a744fd86ab03ea287c4a6895118ce235446f8901086e15b437582670dda18d441288610c9a149c32f810102b602b424e8b6709321ac2326c32b1fea207423a8087231e0ba4175864d00691bb619586590a4e3fd440e8461010e35c42c346eb946e1dd47e1429d8f7a16b4418405394d201343de84c102560d9414e8a6313921554355826703ea287c4f190cf129a253c1538fd711aa237c48b885912ee15b4631868d0dd61bb4029855e853b0134260890306ca28dc4e48a6309121a9c06841e183c20a72154c2a90d650546455894d02a2291c3e0429d809a0f9c3de84c1091204ac48186a706ca298c52289c921fa1fdc57787a70b7203445ed858e83c30f9c02687bd098207843fb8aef0f4e3af413385b92599078602683e70f7a13040958d431a621fdc57787a71d7a16e4897404d86ee0134260812b120629a45228a6f1a8608dc57a8f9d13f625dc0f08a1f13fe394414e41e1898208dc4c88f9d14d2006438d8dda809b29bc02684c114d208dc612404d898204ac4818a690e9e1ac435984750552291450f89ff046e32043b582b1219e18f462d8453009a078455a8eb08ed708dc1f082ab9fae26ba154c45501aa062435040d18c5a3304068876b129a0aac15488df084a1612478c70d197d13065348a0b0982364a198c3310a5d13062608a0b148a04ac534853111e627ec481874f10c625dc0ac8b511392248405888f0924328a46a182e48983282c522812b145229a4481874f098202c451b8d4313fe39b447e88df1e89130612c88f30256240c87783b10fee13042de48f394d23684877892112060d04757812b11e60f9c534874f06ca2d443d689c914c6282c52286ab143e29bc4d785bd0eaa1d4c2988c590a2a02b44a688dd11f62354631865f238e374a490c3411d5e23cc5348a6321de1aac50f8cc914dd23ce12c834114163abc478ca6f21fa29a40958a290cdb1554663463d8d4206246bd458194524a144e4412b92061d3c5a790ef11e204ac1a1c343231504ae3a7890311e22d3c534812b163a0d046d0412b8e9e240c478866d16422d3c347858114d2298c5058a4514de1aac4bb8a1f0eaa1d4c2988c59129a254446a8901186a197c095882511e618f471c8c67086e1b7c829466d8d661f84757828d1b0a19b2478c90314d21d3c4908b4f11e202046d048f191e236aa490c8f10f5a168487748f18aa6240c3a78b4f11e124360c48a8891e329a45318921121a25dc478859f09623682478ca6f0fee31ec6c286ab18b2311447849218e9e240c5a78a6921de02045a78da0921b240c3a78a69169e0d146d0448195121ac43598481236124166008976920729a494e8a5a8e671f7c39948d7809e235a47bd007132123c651c8a0a91d7166c2cf91ee91af0dc413048d38ebe1c0a462c68f0f4234bc35e80dd14b5230e1d58103059d230619a894288db0184000846c916f18dc31c882e8e3711542d684ad0952144c38d48af82723f443c848ad84ce278a100c1af040103c632a80f086af09dc89a404792623b1c023905f1e61054e0a98c8e824f30646b7872081a3178c3b586eb1f8102862f4810680cf019c06840418c5a178c49b8935127e2c8c5be89010f8608ec46385890142196c46485c9024e010440f8357211122a63f782970a8e1e5a3c1c1690fde1e0c2a28bec81eb0f6c07a48a195a22d2c35a47718f1e33f43b840f3864a03ca44fc8571d0122763f78ad11d722b4401a828f0f1d0b9e15482e68a9313bc2a4489b95a21e4244ac5b51e0d22263f783a7082a104c0b78873852a009a433c53d0f19219639c8b5c90b73eac174444782e21fbc223485387123a62422c56d0ad63704727483198861e9a416c1910975203e2d08c7b08f61fb4684801906821eb2206c7eb08191fce8018fec8fbb16b422a84a9095a11e438d47d18b522c7a3ddc4bb03223752271caef0b62138a0a8c3c502a20fb23dcc32503ba0ba457287b3828e029a3cfc18903691e762b78f9f016502762d2809c8e372a945ae47118b623dea272c5e30c5a314c75f41e989ca07a4787427d8c5a17a413e8c6c8bcb16e42f2470b82e20ca420c46fd8c12432a36cc5a115f6006423d84a90aa62742363c32708251b060d78c948ceb171469546458c8a026c50e464d83ba027a083cafd020e3a52325c07d1d65187e72483f68c2b3dfc67192008abf137437b87550ea646922acc1b308a6478226bc1dd01a9122e67b856c84a300e4128409d88b20272242c7bd0e21078e06a81e282f30b640bc4043978e010a233c30b138106860d090d487e3156c5aa41f984d62ffa07ac0ed03f103a63098f5481c72f1c1f8400f81d2003a03dc0e3001d0136026800e808f011c007400b801601ea004c00901e9029600480a4814f002405340ab801202aa222cf531d3110be23b85a30b2d091e61d8246884f01bc30a84550afd09be00b8a8a848718e444f4069835a392407c872b0e461c24034821d085e15641218a6f1fd209bc5758f63135e109c0c886a1086e28dc50f89fb0bd2319454b44279fd20a4e51b89c9143e27ec2f4829f05ea1212137c26f0b66103c81f89af143e28dc4e4897713f60a7c46b426f9fd20a4c79a87ed143e25dc21385e90f7e09bc4d74427933e27ac1c48a97061644744a64293943e) (ReplayFast.packedGroup 6 0x2a244f18d990d6e0d8466241878b3e29a436992d31321056e5348a6f0e1a235450f8a6f0bd226bc7658baf04d207843f6834681e31224078404d94c629a4537870d01fa26bc02989511202253c48b8923129a23540268365148a056c50585310dbe1ddc4c883b1044e287c3558dc1186a061c2d28124830f287c5228a29216e350c7e18267030e278c12982570c29089e0ad804d00a6253c4918a6314d229bc3868a0b0dbe264452286c514b60ec4298877704f603f44d7894d111e154c4318977003630844e4829f0ec60be416f81bd0aae22f20adc0fd135e014c4a38a6306ca056c4c88227208204144e48a51053e19fc419422782b6264407e89af00a6253446a86ab03c1082e6c789c883c33d3c115415b81fa26bc5348053129a23543698a51020a1aac50f8a4514de056c3fb8eb51b4e25da0adcae70455041657783c702a103f6534815b1322376c0ad899114d222d47eb81050ace16b433480fd02a104160ad899114d2441450f815b1fae00644bb805312a224044a688df11aa04144218a2903c20a347198a6f171229146a190b722b610dc37641e180a6253446f8a6303c22d9c75e85b301821fda0f0c9c9146e29a451488db010a350c2c585b317f6118453784a90bd238ea082cfd712ee014c4a6888f04ce156c51481e105e60cdc192810522f22b0c4e441e19fae25dc2ad8a2906ee02c40ad801900a6253446f88d5175e1ea485b87f7086e1a74801874909e2193425389c908c230020add2ef067629a4528815b18762d320adc077146e0d940268a6300a6253c48b8a6914a22b4c19d89471162253446f815b0f52078453787df0183030407e41e194d21ef45a68afb06761ea45148a370eb63d3c2d986ab1a861fdc105915b1da2278a0adca2914b61b145058afb0eb608dc7a785b3143e29bc4bb827d1489014e0ad81e100a6287c113875b21dd089e0f08c7282b709ac5378a6314d2014c50f815b0b52089a135c053143e413c0ad41e180a6287c0ad85a917f6014c50f815b0b52298c5348a6f03c2089e4d78cd9163e27ea0f0ca6900a6287c0ad85a90cd2282c57d8d9282b7014c50f80fd14c629a4537870d06ca02443df415195de24ac3fb834100321c6a07ec0fd14b629a48d48237252504b60f591a8824f380450f40fd81fa287a03fc08300fe2a5207ec0b101fa27ec5228a69024e08dc2a988631416006c5148d4312ee14c40ac82e513920cbc095cb5117b209ac489412794d2264409383310032154c2ab80d503ba22f436987dd14a1049e5348553132228a46a181270da629446d0892b09c60d1a093c04501523f5c25e40fd81621f8457986bb16522c6c5778d85139225dc4c889af1452350c14f915b18e623944498c8f037a1602029ca6300a6049c09580c181fa08dc060910881fb42ec060ca6314d201341b2815b14a2030450580fd0102364a07eca450a62159c4ff8a371452350c6408e6d13f623f447d88ff11aa237c46389230ad615b42e385c9086e10fc25a80fd0d3a1c243bb848d1d8204b42c340c194d2159c52289ff02b6294411b815103c2089c2dc8f9d1be20a745a78c3d08f6030457c85230b2d0a762b38a4513fe28a46a18c5b1af61c8421b8461168d089e52289ff003244bc61e8d4283c332042f28af5101e28a20adc6d1141608dc60d4151846e0ac41468fd707c104ae5228a691e8e29ba093c053148a298c5348f4706ed014e0298a6f01a33a4c87782bb13c6159c0688e930aa228a450589fb0fbe298c53483650f52089c1798977020a04ac4e49179181a02147a188910d0a21f452d858b08c21ac457c81270a2e2fc44d7412b9e6a364a082c9e3054e04140c740d18fbe159c5348b211452320452880d1081e306a029ca6314d21c343de856706ca1efc2f48a3704ce45d47199102809b0d945348a6300a61ef438681e102a2287c026829d03e901364a688df009a04ac1b2874f14d2240c53187550ea6014c0ad81e113f612644d78a290d62118494d890482a3240c02683650e9e29a40958a630eaa1d4c029815b03c227ec24c89af1bfe28a42d487ad067a25dc57d8991050a0bcc358846102a2253446f8c0082a302143868c590f8217b42f5838b02a22aac46f8a930c72163224cca290e1a1ef466c8389053e0bd44a68e85111e022c54982dd0aaa2ddc345868d0d661ffc0de8bb285bb287c400885883c304ac026815b05b2240c3a787d10fda38cc76590ef0d622ca4359863d02a600cc879415b809a27240ad832b0fda1ea20adc04d1392014c531890314d21d3c0f089af16ce16cc0ad429da2ea17a45ed41e193f627243de8cd9071225340ad8489175a31cc4a582a90f0a25da0adca0b16a2364a029c12b009a28a4481874f14de1f7c8278e9301a2014c4e48ebd16a24adc3588c8f0c7a077421585d081a3287c6408fbc80a701345378e9314161f7c3d48a6900a60cec6c94053809a27ec0958a2914de089c4bb808505b21f7c3d482f31d26282c8278a1f135e0d1c14f848f21de0dcc16e89e2809b04ac51484c112061d3c02687bd00a629140ad89c901a21fdc5778ccb183231bc50f40d18e9e240c260804d0f7a014c0ad89c921fa298c52284890d4e0d941a0892b0d5607d450f894d01a2235451b856d04ce01dc027912515ce172a0adcbad03ae3d6c35a8479010d014e02690fd148a)))) (q (q (ReplayFast.packedGroup 6 0x2462068292810726445e0809100a600e41b28991011625dc18782b11416004c0968a45013a28a407987090e8a020c3f58e0d0f4e27240e28649010a224452d884d10fa323c05a80b316fe18f40a7804f146e15f479090ce810729bc4c8830f0562004c52289fb02b20e2454b894d12a2254c425890110262c3c842892504ae001c04141c59322022c4bb830f056202745148a0b13921924042829f14b634ec16f40f3856202748d68c8f0d3e06240f140919416264480392b705621c8c5b98de7123a113c22b8555030d020e1c482691a1e020c04283cc811704b44c880f31392071425e89af04b200e4537808b0e2227ec04883a3041715547f4408b825a03cc4e481c5097a26bc4c882f7013a096401c8a6f053e282c528871113f60e2410a836514c60a744e4829f05ee291451487090e8a2a5c07c8555129a254451b8d43110a223c46f820b120207bc6ae808b0d1a1784565429d94de1a7c0c88091097508560e280f3097a16c413941c5815a282c4c8829d13f607148034057948a282c534815f143e29bc35587f70202015c10a41c5813a282c0968a450072065c0718a6f0d5626bc0e281011d190a7604e812d05560a4e50f8a291416291453480530a620a7453786ab0202085428a88fb186a350c13381ad1a8d057e1498a1e81e70274505812d148a0cc450f80f3055629a40af829285571fac97a415f943e28a45058a4514d214c414e8a6f0d56040410a851511f630d40af8d4282030404689429d990206fc5289035146d0a4e1778a5a81e702b419889fb04b2287c04e8a0b025a291401c8a6f0d56065c07989af071207144a691851d322f6a0e2c9af013a282c09688d514a642dc21b863d191d065e01c8a6f0ee6287c5148a5b00f228dc75f80a111b902de38b866c813b2cd405b8a0b025a26442b3811114de1aac95b868f038a27ec04e89c90526099c7f4829d14b6065c6fc89ae832f0bf444b8be307120a7c25d805d129a064c0cb88d5110a21647b2868725c90a7608885670526099c7f481c513f6264405b812d013a272417e92b70d5629bc23f8df915ae26bc0c88389053e12ea149c1c513f6264405b812d0ace02744e482fd02224adc3558a6f13c62cbc4a6888f0b2211fc6fc8ad7210e26ba0e2c343016f282c4c880b70072401a0cec9e321aa071205bc125016e26bc5768553135e156c7f480b7066e04b43558a1f033a0852092c2b1024907161bf849e816f154c4bb899113f640240e28bc1025a00e43558991062a29140ac8a1f1416004c146884904d202dc03e805b135e03cc1928d6f1d5107162a9812d1322402401c8a6f148a287c4e48c6f01c6296c6d281c4851b00e45378a1f15fa2c8c75a8b2f135e278c1338a371d32235c74a4287948a2dac534426982b20c5405a412d84d229a4603812c844f1514113412d84d229a4571812d141626443668991025a282c2db89770026167c5148a1f04d229a407189af256e016c1878c8f0c7a10dc3ce8085139207740f14273935e294418187ac84d7287c133805b088a28da134c12d1b41011e19287b9008d089e3088e24825b3b2c1138a5b13221fa409642278b6609a411387a684d3451c63942279322451c53487ed13f60a1402985b317f629bc3d682f3044e26bc5b38669139209a4384872d0ece278c795831d02ba1bec09c8e8284d3287c4e48fd712ee1a7434f843703561c84230847b145202142c588dd11ca2bf4449856b181a17a460742278fda27ec8a380530b662fec53782271f3a0b844bb869d16ba1a7c21b8a1f0322119c4438b0717f1089e2d98bfb14de1fb44fd83890f5a0bcc4c8914714d20a144e48227053e278c8bc876718a22d0a113d14700a616cc5fd8a6f1322272417b82b11d961fb44fd8c730d1e1eb43ae8347143e099c7f48a37052617a40c888970d3e1a8402787c71c92112c390816d092e445c06641e180721ccc02941878e061c1428e84ca815f35247f489e30fbe02ba0bfc6b7031a1c820aec3670cce2ccc13986b282b7420c1b3410d806600bc32940fd8b722b8c74389fb0556291401c82f5071203f46f38b7308aa064496c8dfb0976278c080c2671fd103f61c482f5148a00e41b28a6301a24b6412e84bb129a0644078c8d525c21a82068c09107120bd43dd40c18b0a10942e3405380a602c4060805301a2413c50f405381fa26bc029894d110a29bc026815b143e03c452988f7041e27ec1c481010f4a1eb42db897706164472080cf351cb2272414f8cd481e30134505810d1416056c0788a29009a195407e89af14de014c4a98813129a223c4428a6314d20d944fd83890f0a25dc0bf8991050a0c244a58f9d07de2e6414f808b02020b740ae417f82b6014c4a680fd135e27ec53783890f0a222a0adc04d01fa26bc5378a6300a6253444285a902b6282c58f89fb071205fc81f89c9053e30fc0c885551baa0a1c5bb417f94de16a458f89fb07122644639830908aa1fcc162415b809a16a458f80f114d2014c4a686c5009a16a407e8a6f11be223c44289fb200e264481f89af0712272461f829f132228a43d682f325a625dc1b18e0f010a0b7c1e1846302fe300a078c553009a167c5318a6914de1c3407e89af00a6254c409894d06ca156c51b80f11416056c0c38a5125a609a4573894b1322442414989fb125a2d3c23d86450322) (ReplayFast.packedGroup 6 0x42e40d681c6841b29445378a6d041a291210ac9fb14a229145378a6d086e083610689371646330451b817903c508363d1830d062e414a0f1ccc10f7e28dc85c81ad0d390716088809514d229bc38b8a510e12282c53681c5143e1aac0e3c9fb0dba26445bc89af22da0e245f787a3162a24dc0c88afd1b590716537871714a206663848b5c8223044453641798aaa1aaa04aca6d012a053e50581118db629a204ac09505621fe45368a69022243a45288675029e38fc7698621023a06640bc8b790a95066636e905282f31a6c16a4155809e30c20a7ca510e7e32920a6c2ad1065044604a8a6d14d2381c7934095812a278c4fd8a6d135e2e8c49b888317ea064404a8a450ff226bc8678a6d22da063c0888a1f14d23c9c350812d88aa13f2088c9e313f60dcc5368a690f46378c49b897711062fd48748a511e4a278c4fd8373126e220c15f8055032225044098d9d126a24f449188a50d3e43ac5318709029a0444346924082232a7c0968110829b25044098b3b04fe09541df8755041a20a2096cd770ffd044635381eb10de2a4c0e5852b0ea605e43bb89c904f60cb40eb81fe812b29b45348f27012a298c3fc88a4812b1fe4088835113f629b453486e521b6294469082e31a0628dc16d8a1f135e45b43d18daf186224dc49a805d15fa231c2b58095056e0e147d288330d1a041440284d5113d02561718a1f148a34844fd8d0322da1e8c49b8afd0ad610dc4a08813122a26bc618805d1b5e1b9416d8a3720361b6c50590030d3a02543848f1702261b941b48eb106da0eec112820907d20fac0be827f050605540a6855e822329b453485dd20363c9a082c8071046215c40184211d0103f67f48b89225503ee8c7917b05d503ce8c189e281a3092c70f40c19fd2099c86a40b38a8202a622984ac808f3af45828b66808b2edc39592e30d3a3bb4229844b00663b940c34013932204b45228013008e0304534805301a203cc34e869f08a6112c07e88a50fc202a47eb8045036606ac9068e3f003225dc4f192e3012a358c4ff80fb1fc609842d08d08815326440608a690026011c02980fd114a1f844fd828501e61a7c0c8869d0896114c09680d1135e34a405489e3031e2d8c1b98b4322f23e742ad80b281fb011c00980c100a603cc34f81910d3a112c229812d01a2264453786ab01fa26bc48e861712ee0c3c6fd89e304ce061a07ec013008e03cc34f81ab1e363f5c0968013008e030402980d1143e03cc34e844b08a61a7c0d980270356358c53781010d5610dc2b588d5129a1f0c1b8914304c21fdc63d808a81e704b400980470182014c0688a1f148a1c2410e872b035a185c53786ab1fd200644bb8e8b187a25344a88a291a86235446f89011d6a42dc8ad89af086e3af437687f681a304143958b5c8183004c02380c1135e03442d68455125600b47918745095a1a942a18a0e81a304b40098047018226bc57689fb009600e452286ab00f203447ce832512ee30ec0ac8d43051a2e6a068c0c1135e004c7eb812d0026011c06089af15da27ec4c889c905fa012c03c8a37007229bc08086ab143e296c3b98489148a00644bb808b247e1684068856d0ad6013c21b8de7087212a42a184731e56443c0d981ab004e003c8ee40d1943e05645378afd11aa23ec4a6865b0cbe0e343e181f50c5e0e2c26d8918818300e45378013025a264406089fb0ca2383474390450b5a272495789771452287c355829f00b62aec6d88d4306fe22b2060c03914de011c0098489025a0e2406086ab02022f8c4a6878512ee252c14f80fc818300e453784551bce0d9406089c9053e0342060c92b08aa2bbc2d68110808f011c21e40a986120c3c4fd85e512ed011e4c88a51008e26bc0cc8013091204b452286a7015227ec1848c73007229bc1c480f3143e1aac08083a309762f8c86789c9054a0a8c4a6894704ce08b446f88b1146e11645148d43018103ce02389af015227ec639803914de26440098a51033216b44958aef01e60d945318a5d038e19fc4a68909110a1a647c8843713920446821877e81e704b40548c73007229bc4fd8047135e29444c88e090aaa03545c48fe903ba0e8c4e440b394d227ec4d78a4512ee02cc13389e306e61e1445584d2816729146a189ff225d02a6009812d015231ec23d85a10fd61f8430b88311b7502a6009899114a202a474388be815328a44c88a51008e26bc0cc8013025a29144bb830f015200e460b8a6f143e3e6475a818f053e234413389c916fa28dc195864b16a502a64c88047135e25dc1878a51033204b402980a91dde06fc57a81ba8153014c5348991008e26bc1878a51002604b45228a6f1276278c054892b15de0fec2038b108153287c133809d84fa28da023ca510026264421e809d008e2bb445f409d9fae1b62023c013087a3f5c04e83251256011a04ec12d00263f5c0458a4514523d7c40d858e811725dc51489c913f629146a18fb5015201145374013825a264404e808b002626bc0798bc1066e282c366804b0f5a014c05985bc81e7004c4d7808b12ee04b45228a0b013a28a44c889fb02b2044453792b701e6296c27280c5146d03ce0259006816700b430f40b189ca37fa041c0391b92014a009c9911416022c4bb8013025a291404e830f0106287c95b805b012227ec0ac848b13fe1aac1338dc90161)) (q (ReplayFast.packedGroup 6 0x208402541d994de278c8678b2f13f60c7c168804f03fd06fe5368991028e06863708b5d1415051e1da8a6d14de02fc2ee880d044904764c88a6d0c0a04743a28036823b264453683b514de177408e90d5028e06fc1da8a6f034200da0dfc9af037e29b208ec11d028e26ba08eca6d023a047e3658a5a823b44b453683b514de002c2ee811d21b2047c1e781bf97de27ea08fca6d1c5a03bc08f80351f9a2b4401b411f89f60774923411d99f63b24025c03507b63eda005c00b076a29ba005c04b0016296c08e811f00f2014c30381ad1e3d047e2498a68823b29a40098ff080971ef40058a5b017e177408e8a6d009626bc3d18937164608945bc81508097002c08e804b14d90476009826900f1012e02582b10342047450f8269023e433a08ec2b10096068452289c9017e17746f289e304aa1ef42b387a10239068605f85dd225a18043f782950e721e3c3cb8cfd0cd61e8c49b8b2301e61e0c91e803480970ac43b987bd001602fc2ee804b143e01e453681d9148a002c52d8eeb02a31b2c4c8404b8016296c303886504d246aa005c9c9017e177400589fb009629b40df8a45012a1dcc1da8a6f02a226bc0ec829f0712287c30581a1105a2b620ecc9af14de27ec3d18937110624cc5cc41af94da02fc2ee912d0bfe06bc50f41bf8bfe287c00589c9009629b489680bf0bba06be80184371015012e009804b225a3bac0d7805303b21a7a025c9fb00262a8c537804b135e0e2414f80bf0bba29140df81f304d2287c060879918de12ec2dc828303222b5c3bc86a108561ac2134c6070c163b820f9c04b00262a8c53787a725ba31bc50f87ab0c0d06fe522804b00262a8c53787f700a60ec43d492dd035a07cc63785ad143d012e0098aa3028e306402587f68017002c0df815125de004a0dfc269242105465368147017e177453781791012181c3d1893715fa2c8c1128214828f02fc2ee912d0c0618140d98a6f0d3e1c240d6874521b2014c2618a6c801705441068a6d00163bac0a389908017054410689af001625dc05f85dd037e287c02d81fe841b49ec00941ff986229b20dfc1511392181c3058ad9035e07fa0a8c00b12ee26bc14281bf0c12181c0bc815100260d0400d8ba8837f26bc4e4829f001625dc14280bf0bba287c02d819d037e08320ceca6f02f2099c0ce4285817e17742ff828514da083c00942859866287a0a3d12d0fde0a5439c87970a8e04463708a0a80172724088801314da264401b811103fe44b42ff86050fde05c480182950e722b649448797113a051c2a38663003a2f2c00580cc83ff2efc05f85dd219e047c0ff42258e1206b486c87be83ff004c86789af04aa047208fc6070c16400c39c839715b2113c0d4823f2275044608886090c0e182c2ff886303fd047686c8a6314de29b450f8a451bca1e8c4f18937044a2c8c1b8825c822304745368a1f017e2a8c5378111079644b452281790f46037449b90d90a29044608e8a0b154629bc5368a1f017e044406e90d91dd629143d18515126d04765758ae71be649ec14940bf823a26bc13e82f3050a06b405f8a6d00a61d1440a87a924f61de44fd8b5105ea272205fc285023a26bc13e90f922da06b453184f71e2e0bcc551811f225a181c05f411f823a26bc13e8aa3023e400a05fca1f14de1e8452281790c520a5c08c8411079e02fc4f18a5b0d0a499a142c11d135e09f42ee869f035e2ae4896860714de0a0c536811f0d390a0e34e8267086e03cc946894c84fb004c4c8831114d90476179811d050a06cc55c827d05063c5c97d4285a01a0b5a08ec11d050a06cc01384f725f50a16179900d059d0a0e13e8f2b1e2e0e9c7fe869e84fb0bcc168427b93920c144c8411f8f420bcc1588313062245b487c89771322047c50f86070c1617fc0ffc1af15b205e208fc7a1023e44b40d783cb052207fc50581d72215047e2b384f3086e29bc0bc8629052e047c08c8411079e2cb44f1426995722a8c6ad8013132226bc53683110f4624dc57e8609143e177462e42618fb217742b54257a1b2099c32a8179044a26bc53792d916461efc384875114b90896537826714da287c96c8bef13f6089449b81c504ad089615887a31afa1ff487c899112ee0f3c768829706ce296c35e86c914a2282c5398fa907960694112425794de4b6450f8a6315fa2c8c6e087bf0f861c54682825684b303bc485425795fa15ac46484df16e109564108595006a0f4c7db421d8a5618bc32c420d812a08340278a1f00b626bc0bc83ab1eb23c6a106ca6d13920c1c8ea87a2833316bc460417994da29a4367812d94a205e4287819914a229bc0bc8a690e12025453686ab025a2534106893715fa0856970869c81b711ec06d420d8f461b0c36e82f314b6264480080f31da243e2096cb3b025a08320f1c3d122ae131491a41c595fa471a0bcca51012a29a452281c502f229bc536820d126e2c8c0f1420d8f461b0c36e8a5b132229f483c90f8838f1a748018748838b07140bcc1791711071621b8a6f012a29b45348a45025a253466087bf146e344c85c81ad038a287c2b586db15fa282c36e893708a626443d1923716f243e20e2ca6f14d229b4096894d148a33046ff412d886e04b4946409594da29a452289fb012a044450581c521d2294410a820d08aa287c3558c65143e29bc66081f5146e) (q (ReplayFast.packedGroup 6 0xdc413385ef076e28da040ca1f0026020478584231579015e04180d711fa235400989af0676282c50f8a45015a169408080ff01c2015c4ff856b25ba3594785408393f603642d2808311fa25340848a6f01821aac5f141099452282c50f8a45002600e41288a690a623f0c1f88a368107282c50f8a4500262354529802914de00e4041805304ce1cac4ff811c81b304942de40d7941629144d780d90202035c4bb4101802602b42d280ff14d2173c0af40d9935e282c52280d9015a169451480e1146e27fc7368a6901ff038c0cb40e180260fc403c40d9941625dc00d85bd0ab6004c4d7833b148a27fc51c80e314b6128c82340d7935e287c52280130b9e296c03c89ff147200e406b837101fa253446a8ac1158a49e452840d7802626bc35f85ef14a101862aa8920809b15547da402980521ef450f81010d5601344e4829f00c202444fd838917c60bd44a6837b097501864e4829f0f7a1aac0808a1f148a0ac46f9897718de016c17c927b033a28dc0dd8e950322235434f894d0e1207d2026c7bd00520ac419782471e6a282c52285bd015a01343fb85cf032d01367068292805329143de85ad0b4216e450f81010d5628a44bb92f7045a08ac4f188d111aa099c5be88b1129a28dc6a185c901fa456c06b837120f50006441804d000229b453480e1132209f49318a51005203e46cd87450342287a014c04d056229b407080070caa220c1bf82a104fa0afc014899103263634931800116461ed47bf87c309c2201c77e88ed01b217f402a806081c303fc0f580e0820f169c78340ff800229a40268a6d1132220c59187b506fe0a8415887c30bee03fc1be8a4506ba0c4c8b690f9077607644bb40e18f6a0a840148b2306fe1f0c7bf84e1041101862fc81831045007606580cf0b6a007201dc53f19fa1e5467f8f171d8500a644182a106fe0b0c638800111322c8c3da8f7f0f86138408480290d1e01844038efd10ae20e40a3831311921ba41ad835f025e00ec0d780e080c30134536888305420dfc59187b50f86226421480611ee217c41dd818118e20c445fa8991020e25dc1dd91ed03b227ea083c31113220bec0ff406191060a841bf82c30f6a22645918f7f04620d7c01d8429025e0eec01487c30212060463882f30f7a0d440a3831117ea0bec189899100c220dc42880e10b862bdc08381ff937626cc2239152820f041c4b189e708e2076614b87ef0e1500a644182a106fe0b0c59187b50f8604247bf84e118e201344648029062601445268e5f246100a61508b231efe3464372888306fe0b0c0148a50835f3a64030402996461ed41bf87c302123dfc27088990542387470d8807104e215c41c887908da084c2f4802883030004534410781aa06940d790b48003013444c888316461ed41bf82a11efe1f0c66d852909c200042b381810bda041c63882c3100e209c41c887908da0c4c536410783022c8c1bf804d0f6a14a43e18f7f09c217b4413886b054223247f38106830300042b38b230f6a0dfc3e18f7f09c214a444182b1028e06040f58311000e0df432a8dcc8303051c0ff8b231efe1c5c3da837f0f8614a466d88990301051e0268a6c8003013453681470002287a0c0c20f01fe42640ec81811d2221da107cb231efe1ed41bf87c309c20a84104c077119100060ff8b231efe1c5c3da837f0f8613842948cdb1132220c1508f671a4e209c428887510d6076401482bf0622067c000818122d100a659187b51ece3dfc44c82a100aa2324070812f005107fe59187b506fe1f0c7bf84e10a52336c44c888305420ac463882c305e60c4418981091322201c413882310ae20e443c846d00aa232401483bb21f232847568a5a805348045b680291145051e591837f028d07663da837f05420d7484c825b1b95036659187b506fe3dfc06c87c2830716ec46440d989c21ed41bf82a111921ed4346871511323e9437480d906bd01de11c906f020d01360c18077009a2c8c1bf87bd14a23dfc07e8717180e29a20c1c07716460dfc51b81479d32287a062c4b10f5d01de0268b230026031403b8147159e38220a3c9d914a1013644187bd030607640098dd711d628a40ff80790b5216c45228977041201343c38ccd13922b7c3378191028e27ea104c07900d301a42ba869c83ff07640c18dd711d628a4009888316460dfc3de82a105620d440ff85a90b6229144bb8209139219bc17c89fb15be49ec0c89103035a1a7a104c5cf002507fe0098a1f0d5616dc1078cd483b3060c1bf81d883e7086c22041d996462bf43de8a3701fa16a42db8a1f0bd208aa0d7c209031a317c1ad418391062c8c3d682f31efe314456f4029805203820a3cfe506820a5c2d885ad2155041e34a818281e71f9c6b040f1851e1fbc0b8840908323c5c3c940bf943e29bc2f481790ee6041a025c0250042189a005c5dd017e002c1da8a6f0096004c79a903f0cca03c402981ad16f21a742be828281e33d7c4f18013065e29bc70681af135e03cc6fd8147129a064429780f0835f0cbc800414792ee004c1588787259901261968048809706bc02583b514da02fc2ee8179028e09a43d1893715fa06fe50f811d9eae15aa025c3b514de002c08e8179037e344c02590b8837f02fc1da8a6f14da047452287a3126e2c8c0bc800b0bba1f0c1b881bf143e076412b804b8b2a) (ReplayFast.packedGroup 6 0x2c8c7f48a3714de287c53489e30bd23a6438c880b0a061b3c15383831b66395a021c5b502e205ec0a383a724ae48642aa89c9025e060c09180350a76010c3394123874e048c12c87a3126a24dc86a89e316fa2a7c1538b2314de287c0168a2914d243f453187191cee140c3df87c11afe1a340858aca830716d40b8817b028e0e9c92b8335005e3d040b885b5028e48640498991005a010c27586d70942071c528418193061b7450c417b8f420cd431f8641006a03c40498e0481e316d40b8854701e23c1a0b0ce6f201d04961d58093066a05c4092415f8bbe30c20a3c5410c0219ca098c335059e06ac54440ab82e2154c0cc8149212a02ac88b4125a3ea0492097c0ff060a2722092c7d50836092469b411f8b6a05c43f78f071fb2105408491130296194a084c5471fb203c432141018bba3dda07fc0931321038e0b8889481c3365c33c40d99916035e568905c818b0cb434440c18666483c0d883a915b102de559822124e502c60d88add0d4902be23d86b7121a1a8204ec69d14ad0246017803102b62cca045c6a108562b5a041c5f91a9502066428a8880f30a5c19f8fa680930ba402482f080d30c848004061828a3e0a02bd2890369014e57782a90ef22d72022c72311a500de5db80371ab61cac34e92e3008a139c8808c97243d00de22f920c805b00dc016801314da3c6c63e8a5100a3231486d4037802629b44c88037001700b40098a6d00a21d7c381800b123a1a7c697400b80a200b43af800b1b3e3c6a005c051005a1d7c381800b0ac2004c5368d2300a6358c697818b0d3d014e3af8701098a452401383a701ce05840904051802629b4026c11f1321002e0058a51002629b44628042808f3a7c32d4043801600e6528801321d100b60d68a51002629b4462801314da06b486e40298f7a344c85c8fe9005a00a43de8d13217200b47f4801314da06b467390dc805b3fa407583990ede3faa014c043098a407401381e304b2341c5544013805200b42d98047002600a4016840f13f608dc537803907120ac42d981eb00ae410453489c920620a7c17a8a510e2e4b4c4bb804d152e3a144a68051111e15542a98a2906c602145bb83c305be36a4437867c809b004c0168237041500e6009802d005216cc026402d8052004c01680690072014c3d287e90fda36ac03089af15f64a6c6c340618052014c01680130f4a018494c897680c300a402987ed13f601a401c8a6f07120ac40168a1f00b60c2c13589e3031e2e32029c7a900d2004c79a89c9005239644bb802d00c2167c5148085007229bc50f8a0b05e60cec1a089af13f60a7c1c4848e807300a43ef8039114a014a034c02d143e00a40098f0b00d20bcc19d834506820cbc4d7897713f6272414f8e3507120dcc53781e113c501a600990e7005a3c2c50f802900d229bc0bd8a690fd204c460c80a312ee26bc66b89c9053e0be44fd83891c6901a63ef87a880c30314009402d805201843f689fb0fbe29bc2aa805700a602bc53485a900262bec3d689af005a2a641818a50805b004c01485a90f5a0cbc4e48afb135e01843f689fb0fbe29bc02b802d129a22147c881910d3e015c8774061805216a43d3402da1da00a42d48a5100ae014c724802d04e5015e603802880873cbc78d402980262914014804314d2015c431903f0f5a1e9c4bb855313920d044fd87f702b208dc505853100c1015e01480478f32004a021c029148a004c01c8fe5008e287c3558043045a013657d89ae808f004c01492d3002600a457d89af0aaa004c4bb8787139200e453780291fca27ec5228fb51c01010e00992d30053291400980290ace16c45da8977008e27ec02b89af008600e43c38a6f009a2722021ca45005216c44bb804713f605642d68a0b0b36004c534853100860cbc03440438086004c02985f3005216b45058a4514d214c42d88977008e27ec0ac801b0b36244c034c0611391015e0098043005216b42d8801b06762a1a023c029041a16b48778047008600a41068053002629a41a08eaf0b5a282c2b38bb50b36015c34e869f089e07c445e40578e1206b466340478052004c1a085ad0b62006c103820503120352021c0290b5a16c400d801300860d0402387eb052e2c4c1de82751701011e0148053008e01a45284047808600a40298eef14de16b45058a690ace02dc5da4043948a00a42d8897713f6056452d85ad1416159c5da859b008600e40238a371a863afc6268286808f15540144043948a00a42d8897713f6056452d85ad1416159c5da80b114dd00a65228013143e010c2d085b9046e25dc355802913f608b44d7805700f2022c6a1804718720a3447d405781c61fdc60c40298026010c11b86ab018229bc2dc89770b42287c522802914a2015c4d78eb511aa2534106907d14d1015e1068013046e1aac0608a6f12ee28a450f8a4514d21c5c3df894d11aa237c2b6804f0806015c2e7915b1e36350a02bca29143e01e404e40298026010c11b8a6f00524bbc4d7404380ae010c2d280908087015c00988a70036004c02b8341143e29bc06086ab010200a43d4927b135e014c80b84a300862de2040ca6f1416004c528808118d229a2040c3410fd60a5c5898c19040e06240dc4057943e291400989fb010626bc06b833b11fa23ec46a8b2300ae16f40408a6f01821aac59787c313c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d62bb903108aa1a847b0891d03222d7403a82010e7e058400c8db91ca6164c0a1836f11c631e44d7804f14da0b045648bea80eb15dc027903108aa1a847b0891d0aaa06445ae870900ea066400c80c71be201bc0a18e49046101d60098455200640c43508f610f3e1acc739804f07be155406a8b5d0e12164c0a18fe900ea1cb472481db01a201bc08a81c1069631e45378411021d01d62bb903108aa400c3508f610f3e1acc1ef85530aaa03545ae876d0eb2071c08680750166030c506423183be164c1188237138a29945198a4114be26ac478829f151e0b0211bc7a319d224dc1b88b2306ce23a2118c593138e29ac4d6898f053e2c246be41438aee15ec818845520061a847b0879f0d660f7c5ae83b904ee050c256801900de2fa4724876c8287050c0278593123a1c245eb877b0a9a03441b68c7907ba39ac5378a6d0a962772116c4d710b50896382870322a2147477f4223834a3f3a0a4c1490861086e14b8413162e3cdc09e8ad08427142c3aa8a92808324dc4638b230f6e178c660861900810586495816115dd083e1799001041b484c73d420b808a1d7c457420982e20c8c1ca83cf082a1fbc11e420788f630545444205852a2fb2101c29f1c250806595806f029507fe22a85a70a8e40c435141f180ce29cc01a41e7956a33843608bb683cb12cc2f385c683c70cfc68040c5818a2a220f0c2972459076624d921481a7059c04c80d2837707940f3828104ea34e20dcc58511663f0a0dac05b014106be9078a7d08a60e9a06fcd5301bd06b646888811809069e1368d14830f392c7a840f39dde2c9c0798a06817b01bc05e40f381e63bbc3958bb70d3a115c2278b0b0dfa061c670823f192d03de30d8c970c122ad407b8216817b0cfc05e41a188f214f4255419d813209ba033c017065a06740138fa1089206840e7920500cd0686101824504090676228853509590666801869d095a06645eb874883331a7425684a90e5a37b20cbc91d1f9503360b38fd30199064e48f869e8313259c31689688307116c06a4181834644a20bdc033005e175a0b0c7e1068d052e2bf8c97250203520a3ce2917bd04fe30d873b08a242a2098c0d50aa6077465c412f80e20ce40d882d28247048c06a40bf88ae02fa092c2490401048e0e88b30823f008488f8d668213496c0664103941e432207fd02701a903f65c78ad11f9a00d2078c5af0afd02fe39b86a481732f3c4fd40ab8e2a1c4c40f409d8356385204dc9d71441019622884f880970e5428840439446360c4c3403f9a321efa014c5b51e39002e17687b305d1002600580290b46012c3228335013600241d38541007e479427980af21b900fe23d80648013002c014804b08f619142ad8335013605c4049813115120b3c7fc81a700123de47b5836d0d7200fc73990750085012e19a800b0052012c04dc1710b460424783404b8016012c1d3813121b9012e014800b02e2024c19a85412026114c2d190131e521294239809c805300a41d380931a5e211c005809300520e9c6978453015e03fc36e80478d962952014c04b0052002c049833515120b3c0d580ab013602e4023409b83121e8404d901308f641fc3f881028137168c04d8597017311ec80940ab951206243d080b90156052c20a84110fe21e045a7901281730594055c64f236a404a04ecba124b6033a025c55b0015011e2d1859701720b42014c00b0ab60eac005855301e200a400585a3066a2e9c06180b9008e34f4217404780520cd45d380b907560b3c0b280930016168c327859708f611cc0238ba0805300a402540478356404a01fc03322262232014c093066a230c3e5802900160eac5d382cf00da093459591e11ed613d4278803f202611ec02386b88097002c2a983ab066a1f645d382cf00da188401284ef09e613a401f804b0f420272025c3ab01260cd4057847b1ed63de435c8705008f39cc021c405082100fe2d184770949002e0218555008600fc4e4812f001500a61d58ff91ae9002e04980ad0912002c3d1893715fa2efc1d587a10052177487487d914a2356c39f91e080530cd42168ba68017287c52287a107ce05e43558a6f0f46202c3b9800b005224dc49a893f14c62bf45918b7d120209740fa921b18c608ec26f8aab1aae23340234043807e04bc05687a10086012c0558a3701e202fc58640f18fca3fe409f40ab86e20eac3d18937164603f2025c093218a0e9c4238d2e808700fc0978043066a1e8c49b8afd00962e9c52289ff0859012e3d0817880870cd43d08071174e05e201fc9c9025e024c2448043024a012c2688541007e1fbc08f84eb01560ac41f387a302460d445378b010f4624dc5918afd1fd203c208fc03f0fde049402584d100863fa44e4812f01260ac41f384890bba18443d1893702462bf4591835114de03c63e187bf02c2060201fc12500961504012804302e227240978093066a122417f8611007e34dc3d18395024500fe19a8043024a012c2a08147023e03c417f84e909ee16d40b8909b0cf2009414d84a51f9232ac32980cf007e1d7c68e800d044500fe1669033007e11d43579122828f0cd40788125009615040b885b50cf20bfc27b8395082a0f4c01a85230f1904963f38124809716d41d390c5008605c44e4812f0912051c783804b23c1051e19a87a302461bbc86e4123926e) (ReplayFast.packedGroup 6 0x2b445a886b11f9a3b14879847d20ad0abe19186ee829b053415742fd85060a1c01342fb82d22b42087c7ef021d0be6141828710e61fbc67e879723f2473217bc7ef051a05a46ec823885eb14fc144867684e31a2c13842ef850a3dda175d1bd006909de3f7829702d22d645f640e781ce08f2138c68d154d064e42388092099062616882d5036208b20b5c03507fa04e4175406f82d601ba07ec1d7097d03b63b8878f04ee09c41b34095812a03b407e417b8d3e06a40c583fd004e03941b540958e420254076c02f01da06241b5409595a202546da411f80a614b4171811f203a1a7c0bd83d307a22b44509907f20b2326c1ff878c82f71a7c66f82e3032e0da400783f6823f407434f83cf02f6064c0c4836b01da003c56885d7004e1ac4289811e85c7113c34e429d853a0b8a176c2d1059e4b5417042eb85520dba174d23b1eb102a62a180a885cb10743fd42e38522009a170c36d1d62062216fc02f0312024216ec7d50fa60a4458542db8bba1f3c96842679542262c3708a0483ff002c88b82ec82cb07fc1338be8808324dc020871302c908067258e9883b729dc0ed82fd04010b5e5a58e6685a7077442d42cd82da0a1c33941b98c5a06e20f2c7b703c90b1601090bc8587170c32942bf8b86316a15dc5c309950aae2e184ce855329ec51b429d8c1e28da149c5d3146d039e0738a3681d703ac51b40ef81de28da148c60d146d0a363208a36851318fc51b42878c0a28da142c603146d0a0e3008a368503131c51b427d899228da139c4c5146d09be3de802d0f8506e62ef81b884171c8c105422785f2368a10dc3330435064e0068192826b1ec409a40238046089a0fac02d03e902462888090805300a4252426d9a5a0582089c0870225048e2a9812284d70c7c90a42698eca219a133c5af084d09763b28ba484b7169c50642598bbe2b02012c0250511095e397926480a301440b04255a1f20582128d16d02c106be80881ae849b34bc0b040c994ea0322095c44b1c15034e00b85b501a604aa123cad116a104ae0eb8017025508f62ed8a36825704ac7798be0812b1e443c6828f038d004e009809482f3004c0bc423980262b3206ec01301b908de00983488463004c574422d80260d32100c013131907c600989f683db004c3fc41df802616fa0edc0131389071e00987f4835f004c53541ad80261702064c013143502de009903d138a25144fb402da1b23fa486a802d01de158453d8221016e1c1c6518f75155e131c8fc908307c502de86a802d0ac229ec05b80c90bb23cba05bc16114a2435401680ef202a436a016d0d523ee06b486a802d016e43540d6802d06e23c6c8cf81c7077606ba05bc39f016e3c6a0e3cad52072467a0d7d0d5044206ba0d6d0d5035a131426386ff0df20dbc1b690d7077647e41b88f2b006a0f6c0d7cf1b002629c43cd89c902c227ec4d78a7f126a2c5454f8aac835b43540d685db1e3608843828f170edd06b629290d4833b0c644bb41998f4605820c2c1850fb506260c58cba82eb148c28b867282cb2c8c6604161802629b20adc0db1415052e0c88d6a8287333c3828703166614740ad413b861a399209bc07121e104d638a838119d104b61d58bc881ef187407b411584323252089c32901f5043e14b8b58821b151c3c640d187ae2222065c2970666104a063d2d520f5030e19981ae817b0c7c043841102ea04ec90a40678b5e02f406180c7002e019c2ab85531c6241e424340c78b5e07c2061c165033902ee14b840881670f1454940a78672323203ac5f9061a202c3d184df1af224da001c0530912287c001855b139225dc5148085135e016c0098a6d053e455435381ad153e2df41b182df0406456c284858b026a20bc43888bb08de001420f81cb03da1e72001c9af00a6287c4bb805b002629b44e4829f22aa1a9c2448a3700ea029c0d68b7d016628a4042915b026e080c284858b1a8622dc54988bb08de000c00288e3133627ec57e8937185d02ce0298a1f002629b414f805b00ea2d3c23d86b7037a09d416f807d1866177c52286431439029e0298a1f135e004c536897722aa016c50f801314da29bc5808c3080eb2a7c0d6406f867e38dc065405388aa400c3508b5d20623d842aa891d00de014c0a5857f1fda13dc03a862480a716b453685ad0b4e115435090311ec2400c3cf86b700a6164c2d784611392155470087a3126a2df42c2858b010a062203acfed1e2e044c003836d13c5014e037903108aa400c3508f610f3e1acc1ef891d0aaa03540c88b5d0e1208b403a87350ebe14b402983fd0ef21dec3be81df1882029c2bf84ad1fda3c5c00c800702b60ca44ef845d13c1029e17985a70b5e001c1a7808717da02ec4f04075845a0bcc037903108aa400c3508f610f3e1adc23083df123a154c2aa80d503222d743848075003202cc2d685a7069e021c17880a7214200bc061872b0a41030e86a80bb14d6289c51a8a430f46308c43f40bb846e34fc4d58dfb13bd02ce22a9003029615fc7f6819880eb01bc22a90030d1e0cc42d7814b0afe3fb4096406fa062115480186a11ec21e7c35983df16ba15dc0598075018601bc05d8e490809030e5ae903108aa400c3508f610f3e1acc2bb80b300ea08b435b846107be154c00982f3069e29b40438a2905e201f473f40b388aa1d143bd806f0d45)) (q (ReplayFast.packedGroup 6 0xe400685d50b3a2d3c23d86b715f22a24040803102ee02943a08b2b192a05b40ba40b1801a0c7405880f1840e1752058c0b10ba9037e3ec86c10d3d02c618e800d007202bc2298ab508f6036c0bf815c801b0c7401c800d01be0584128831724f206c497e811b261e2cac05840df82c229a479280df000e287c534800d00720c7407880690a9503c64f187a3126e220c53489fb031e26bc1b98cd5026e152a06fc007001a00e418e80df01e229a479282bf01ea152c5418c9901ed03d67e686b11d8a11d407a40f194d203c479240f795062fcc15f8475222d03c60788130801b00e40068255016e2d940ed400d82c200e400680f713f627243d189371106278c01b8bb71a1a26ba07bc0df001903a63618a6881bf00e43958115063a1a745db8453156a079c48e8142801b27ec32a800d21d645e45318a69145227244f187a3054e24dc49a89410d8635fc1738a9f1026304c6418c0d0112200c3ff885f10de07bc36e81ca801b29a47928007143e28a43d1893516fa24dc463888315fa27245348a6306a20c7424486a7001a1edc12182e701d226bc14f8cad070e3e9410980f703ca12d431b85090b9a022406f41e58786089405940f78f4624dc441829f070e1edc173893516fa090c4a08813153e24f44918915118e2bf45fe80f70466022438784b303ca179c26c84dd0c6e36dc129877684271d542858213044b20bc3ff88bb011237bc2c540e9800e1e8c49b8afd14d200e434782b107421b744c8905316ca10dc0c4804f0281003601c831d1392001c50f83a5050a04c40068b2b0f9a26bc00180eb02da04840278b6911c215ba006c285074203a417783691d620034715413193ea04c2006c73f166e01ac00684cd047907fe27f85010ac507be13f85831ce2497a08ac3a11eee04540a141ed907a20ac1e1808c83d30a3401a4197888623e20c1c22119b904c614287d881ef1edc3d18941102624d45be8a9f126e220c14f824305ce3e941198aca81e3350414283a516561f34075836921060a2447a823c81d303c4177407fa4764b547154007800e0582011d0a105e1001e0c180e90e6a2d746ff8007004645b403f85530f4624d45be8a5b14163afc51440918546491203fc07f1489001e011807f0306014c074809113c6048c003409183061cd41718ddf0a5a014c0118131156a1f6464b80f71e3e091411f8a89032e024464d806b1141063628c82ba8307008c03f8dff135e05844fd8a5100262e8c49b818300a2298a0c1c16114a219fc3db88c902fb0a7c4e481fd02e7028c126413f862a03bc80a40e9802601fe2a9813f00fe05cc6ff85ab0fc6184c07485470cf605b40b38b570586148c086407f827e01fc0b9c3370e6a3b9a03fc7e30c26169c03f413f863a00e402985d502c104de196864681e303ac595407f8a8e389433d81171bd5008e09b8e3f0c36008c078833a804727ec6ff8023026e38fc03f8553091219d426883a106e2058419587a3126e24d449f8173118e2df44808977027e07a40f689e3145229143b983bf16720d140ac8c931196197209fc55321d629444f18a630026291433f813f068a20cc25783590b9901fe2a98023026e0e841b88161065603546ff87a313f624d45be817d02e625dc4f18a0b145229141df862d10fe3acc0f7846500fd05ce4a0881312ee42041f54023804604dc71f861b0682154c22885a702e603542bf855723ea1cc416481ff03ba06341124023804619d40c0c05114a1026e0c089fa804704dc1d0917906e2058419580230aa61e8c49a8a9f013627ec7748976804704dc1d08e3f02c205cc19e87e3004627ec2cc8342830327244bb89e3181a28a20b9ce3f0c360ecc22885a70a8203546ff8e25001a1f3427c82ab0a3600c40b9825a826f060c0c08137064219d43ec872518e506060c183211aea01cc3ec872519c20354198818118e50c861908675026e0932190c18306760cbc1a3834d0cea05843ec834b17ba1cf419882d505a20c847b586b320250cc606a8331203d0d361a381ed0fad0d1e30985a70cea03542bf902308a247d43a387d8865f154c0b0832f0cea0d1c64b885d1a5d0d1e03983470697004c5ab87d8865f05845a08347030624fc4268935153e01cc027832f013627ec4bb8a290de627221a4c3450cb10cbe1978f76868f19d48fa8038868b18b45144343939225dc51489e3181a224c4a08b40868347d419ec67521dd0cee33a833799ea0582078c07101e10cc616881a304590cbe3eb8b5703d906760ce89fa86570cac179800b02c20c5e4fd8317132103c622880f08017154c06a8061039e002a195c16103e327ec18089c883b7076c53c81f0864b297454b8a6e863b29a427e816081670f0c059412580e62de453e8457089e009c87a81d102490c66139870485170e541458ec923f200d40778368862b03ac18a8d2505510c5613e870085271f941fa911307ca1f6c2a487928433086489e91f90526470a0d2c1a503a2494a188c281061f3cbc6a0428b8ed20a2a095c1710b6a04aa183c06300620c1a13ac2751e6d078e14b8b570fca078a186c0eb06171dbc6a0412b802e33cc37a822321ee11d40954309a29635020f1c3af03c50a2e140870084eb01e414b827505161d940314307852e00cc29e889b0515074e00b844b00de074a182c31113210c0e63e8a8885ff) (q (ReplayFast.packedGroup 6 0x26bc5288a4514b6177c1a28661184e09d450540cb94c619fc4e4829f02c2004400290eb0d2e016c35e86d512ee296c50581e3060d02ce059801080ab015400840b5800a0a5c3f283ab06662c5c065840111ce04f45ab8293000a0a5c3f28b5b04ea2c2c0c240b3800a0c9c14b80050fca02cc585873b25861f4a059c0050fca2cfa057c0050fca1cd498684ef1f19017e008805f0e6a0c0a02fc05f08160582052c3ad0009023e0b483d70831017e06d833680ab00143f282dd0e7a2d5c14e8bba807b47e420b40118022058200ac5a709590046534854b21ba001400883ab1ef90046701801114d2001483c8f24802329a42a58a691e4a001402f833f0022437400a80170446350200ac011002a0c2486e40159bfe004602f80ad002a298c4d789c904aa4374347803d14d20044047854a80231edc14f8a45143e057c2ef87a300aa24dc49a893f15fa3e9417388c9153e2df448087ff03720874008408f94d2437481884fc80bf29a42a5805f21ba29a40478f2500060c22047cdff00bf00f452289af12ee1ff449a8b7d126e2bf405a89c8802b29a42a580a521ba1cac4d789c9053e095401e8a45000a023c50f87a3126e220c00a805f079602bc059405f80be023c6e44015802a1e8a052d0dd139226bc4bb87fd126e2bf444180a5011e287a05acb7f1c72049a057c00506e22c2c15e84530295017e395800500be0a7414880ae81670a7467040b186263602052c05b1f0a1e2c1b880a4815f086414082c4814b33840c885dd0ae635aa047c72b000a2d740794081810e03ea02fc00507360c346ba403d800a238c86e4039867e04aa01bc8e30009008e57e856d0ad6370446387b7004610ec08240238f6e2bf44638dc10ada200c25b88551d01004e36489fc8023004431881290cb5004641f8a93011e080a006caa70d220b02003c22d05d900160b08011001a45b40118013000a1c9400387a3126e2bf450f8a450bbe15ac21b869d030100460b08037000a004c008831716ea2e74205403782c200e412a8011800a00440118037002500e60b08013000a00445ba81db004600de0068007143e29143d185df126e2bf42b584371bcd008e0028013001a00440118037219e1c9401e40238e4a04fc0118273061d008e55a830a80230604002c1610046004400980050e6a00340038a1f148a00543d1916d00d20c5a00ac5df0029008e0088013000a1cd4006800713f6287c52289c90bbe29fc00ac93715fa0472008c023002a001400987351bbe1a740088191086e45b43d1893715fa220c2b585dd0fb20dc471389ae8047376401c802314b6004c02f80048047004c00287351bbe008c00890eb031e45b473b40238d3a35040ee81a90316305435982ff1932008a01cc0390029017e0a88735007b31f46a0403993f6272453f893711062bf41808013000a1cd46ef869d032210dc01c89af187e0dc413040398ad6040401c4015800e287a008c1ab1a8100160b0801313f62944002826d14fe0202002c007143e00345228a5114c619fc0098937127e2bf44638901000a1edc2ef8259032e23242b6801102fa26ba008c03d148a27ec2ef87b70ee60ac400881571872171c02f865880232944522834503fa056c126400594a207f46ec86a7002a26bc006916d000e287c4fd8a45127e24040088157109a24d45be893711062bf44838a5114c619fc0098a291a9a49046e1856313c602943cd813b103e22e412686d50dae028c50588191392318c0578005032a3b3c2378b1503fe0dc432c85dd0ad2302c34c40af811224dc441813b103e21d45558461126a19fc92086a722da25044098b7d153e245457e80131596211421284690bba2a4c0f68cd104be3bd41f481bd04220dc483f86b509ba0b7c38482370f021f6a052ca510cfe32b40b989c8802b005452889fb00260c5c18080819392028c0fe40158816004c0408011000e2944531867f049a028c6ec89c9126a2df449b8afd143e28a48ad80af0071004652881fd002605cc6ec89fb13920c040038a1f001a2914528893715fa00446a690eb0f362504409893516fa2a7c4418a2918c618cc00a89af238e04ec40f8aab105602cc6688ef507da070c32b8844802b27ec4e48301001a291452880130daa093450581eb002a25dc00b8339172a424c0524015927e213449a8a9f02b202140a34011802605cc6ec800714a2298c33f893713923a844fd8301001a004c1738cad007226bc04086d5049a282c514893f109a24d45be893715fa291450f81eb015e25dc0ef8159010a02d42c58011002a11847d682e5102d02be19c82db2095017e25a853300be20ec46740a5a0960e848ee82910c460b42040d029212e0a72009c013001b058400680a514a207f40408173001902060b0800d0fc6020439291f5015e3c5457887d3192232541428241049627e438283c1057502be0c08081801a0204052c7350fc61592040c00d13f629444e48a630cfe0c0478a8039a1d644444f1400d82c2003401c80f1063900e6058800d00720c7404080a5009a02bc0588c79063a00e40068081014a1cac2ce800718fa037c5db88a50d3a0dc464887cf06ea112c5bd811701ea03dc3618a15134a378c4b640f7943226a46f1897081eb005c08440af807202c401b8080814b1cac5a780af0ed22edc2ae8dd908a60aec9714081863a) (ReplayFast.packedGroup 6 0x26bc04a827702a1025652d817f015e1fbc0b280d3143e298c2f48685012a08ac46886cb022e264414f810f052e272480e83cf0d8d0256071815081232bf40da8e94807b278c4bb8e17143d00960b0814d007a00140488dd9012a05ec0a980ef029a009402987a3126e2bf4591817d0bba0bf409e826f06e2085c6a0417d81de0a3411e8d41086a211c0ea8723034a037a0bdcdd902f2054e6a08dff17aa054a0bcc25d02f502566ec8dff012a00bc0bc81538612054a0bcc167051a151c2da82cd0ce61d1417e81a91a8102566ff8095061205e40bdc3fd1a8105e66ec803302a7350465c81dd02a502562a385b50a0a097404a40259bfe00940b5c16b00ab0f4c02a416b8fde2b440bc816f02d500963f78dd902e200940bc817b0506081417e417b81de0a34118823d0f0625220bcc7ef15a2047c0b5c7450f1a1e3c2a28872823f1fbc143839905ea0baa071c7ef021e40740f0409585ae05aa048c11f015d00f601e8160811b114c225901d23fa025407591a1055100f60a58dff000a05343478a5b143e02bc4d7803d13f60e246ec8a2900ea1e8c0a1812b126e25042fd88831026038c53186850e2a3b344948147108221a415182a5012211ac2b18e7f0266023423386cb033d038e384868f0ee61b94188830f1cc63bf41398035045208d401383bb0382350201eca5b02f200f40a840258fde48640b880e305120a3417e8025006905e639180b5062247e48cf8d40807b043c01e901d050e1d1417c414b815e058408fc179135d03b636586c9130100f614b810f0fde4074076874502de0bd401e40d38e46034a002c161148a047c00280af135e27ec2f18142823f00146ff8185015d001652280af029a05f40a58187000a1e8c49b8b23143e055c4d78a63186209bc07b8713056e08ec1388114800b052c0a6817d0a5a014c3d189371646061c0c5901d1bfe3304384811f05c61a7c5c791f91ad205ec002418b8296433a0c3c045123a2dca0a5c17d0ee6061c3d18937126a2bf45918a9f16fa287c0ab89af01ba313c13780f7038a0e3c6828a6313c61c4c76889c90296376471c80a0829728a4631817302962b2a0c3c14d02fa048e0298122830b055c4d7814313f505f60b0817d029a1a3c52d8a1f015e29140ab89af0f4624dc57e8b23038a056c137823b1a0a06144948a62830b1dcc3728efd09be15aa0bec161009a05f4886417f8d92282a0bed031029905e64f18001161905360708160812b0f3c1b3402d805a0532002c005012905de016820082eb00b47a14173805a0b9a0afc02d030d00fe016803e82bb0014355415b800a07d20acc00509d9055e00292d8829700b46bf4147805a32b20a1c02d17dd04fe01690fe827b00144ba413b805a1452098c02d071904b60168ea0825700b46744129805a1a4a093c0051c89046e0168858822f00b44194115805a2322084c02d0ded041e01685c6820b00140e34101800a1d2a07dc0050e8503de01687be81eb00b437840f3805a1f02070ca510d7a028c52d40d38fde40543c6878f0a7e46ea05cc5a70a8e02e40698fed049e09243ca8ad102d20382051cf27014637fc00640f18e1234643af87030e521e3c132829881bf1d7c065c7030a8e04343c881f91fa1028e5288005005a09344d78a6f14d203740518d1914c6272433f829f01be032c4fd8e4b0649037e0028a6f148a1e8c5928cc0819726bc05189c9053e0374531867f000a00b453780dd1a32003419b80cb0bba3f02069c7ef0172151c6e38fec802b151c00a40cb820e0bec61540bb82de00f205cc5a701c6453400c8ad1034246ec654400d801a0582028c00502f1003652890db02c22944006916d04aa26bc182907903f9004601685f1056a0acc408856c801b287c528802d002200343d18937164626bc05790ad00a23462006c1fd135e1e8c49b8afd1646220c05c80af0336020c341800c810700b473b400d8d02020c00640b9805a00443d1893716462bf44d782a1053e0a8c152824d0172066c7b38e4d216d02e600289e11da2271a008c01102c101761c885fb00ba36c2008c01114a102d60758ce7027d02ce12a80c5060900460fe816103020042031ce0903ba3502008c9af00c60042050c7a3014224da057c00514dd018e059916c8023294405789af0022018c021802d1a3233a41b8838913f60cfc05d4063805a346400880b519f211e403180b8816b00b468c87a319d224dc1c48b23007e177407186d712fd02be00289af00222f1405740b384aa016c18240af800a293c05780b30daa2822059c02d000a32b44e3808f865a023a057c005035d02963228ad10901023e83c80d2802300440b0403d873200f2008ca5102e6004406e8d2c80bf1fbc3af8547195235b4394828f004e0bf40b7874d05ea07a2008c9af143e00b412a8a5114c625dc4e4867f053e004202dc7ef052e0c9c047824680ab03bc17b8e2d05f900b6002802c806f0c144d7401180b61a5a002c011006e1cd400287e50ac900de1268055006e001400880550e6a3c243f28297015e2d6c6af4055802201548fa80b304aa0044002805514a2029478a89af164e032c50f40558022017c05980b51452017c0b080b30022015406f80050fca294452289c914c626bc1a2829f0f6e19fc43d887d22b6078c13a8c8681bf00143f2805f164e04b406e8725143e)))) (q (q (ReplayFast.packedGroup 6 0x151c3d1893715fa2c8c02f80c30032025c03a870901ee177459e80011012211c013816f01b61fbc037807705ea2b4401a828f194d01d60008809108e009c1d3849502de1fbc037889d0d3a1a7c21b81ab059601ec09085dd1579017e0008011004a017400487ef00de1e8c49b8b2300be036c68c803f025617741b88075003201e459e807680f32b4444e8ca9024e0a3c14a8027006a13d489b40778fde05a4146823880eb000461582fb245d017e3f7806f0ebe017c086870900e32cf407b406f800202e40fd88a880bb0094008805d00021fbc83c80b901b20c7c1038113108e034202ec7ef20f202e402e8d1902560dc4000831f05a6036424d82cf04d60fcc1344025804a01c43d1893715fa2c8c2868709042a1e8c49b8b23002201bc2424071804a004402987a3126e2c8c4f18d17004a0044029806f81ba1e8c4f189371646041400889fb01e23d42034cd1900b7434c4f1405780e20c8c1698930804b004402b80250f4624dc4f1805b148a04ec50f405b8f4624dc5228a511392287c0ab8c74804b016c0349079004901a600080d900b6077c18f82d300ce00640d081d880cf3394000405d80020c7c1698c2d04ba035c23a809f04d5016e000831f05a62a2202bc0010022014c02b80090aa61e8c49b89351646245454f89e312ee28a402d8085054e2b0c7098a4514a20f242fb805d007e346453185f501e619fc09a8353155603d40848507152501763d18935153e3e5c0de875f0d6a118473f405b8022272402bc00100a6015c1b883a70256150c3848d190ebe0a6a02bc00101b20c7c169805319ca431c12e81b7048a02f2024c00108aa01c42d7857f01aa03fc78b8f58807300e40124047a002000200ec96f003a2592020cf5102b1004605785d500020044020840b14b6278c4fd8379008e27248bc82a70d9626445ba8a630d0a05dc50f812f12ee05d47004047800201a40a8402d80d20002008c0110ba900ae00086cb0d8601a44c54011800201042058dff008e296c4f189fb00222724365899116ea298c01586c9185e282c053897680570a9c8ff401193f60de450f8a5b0caa0b640248a630d0a376451487a3010624dc49e893502560ab4591890f16fa0044055886d11de00b423585631cfe04cc31d802b0a161ab436581c8809300043918df4808f37fc02089e313f6057482a87a28083296c074803d8002296c20580c102a100ee67780008073000418f8d3517d1009601c81df003202a4000803900320c7c1d38103092a112c2568fa1004a1a7201cc001063e064a01bc047131500c60768a030dc22622012c789017900462fd838304dd00360018e9924de3a52002c1450001000e158800182c226bc057800122da00140068011000629a436e8389143e27243d18075028e0a7c095893700ba220c03b8f908023003400880d300070094000916d01c2000c02984fc8023001470180111bb2000c006800516a2075c5418c9905e201240a1836f0bba04e407e8cab0dfe08f2008c00122da052a006c00113f5000e0188160800305840578031002200040028e02800326bc00680310146001453487a3126e00044f18ed1000613f2006c0310146003401c84fd004900c652d86c3004b0014534400d80a20016002825102c20014006801184aa41e401b400d82c226bc006800506260c148b689770fde0a5c0028255088e07840b8803b010d00360b089af000a0c4c4bb910d000a0954012916d060a0034018803d015e296c5228a1f02ba298c00886850236045c4a688d104de0ae42b6403d860a01e40e782971f52005c1e580310ee61c8c0578a5b148a287c0ae8a29007a0104048834511ba23ec2c48585069201f4230852703a6129a01eca29015e073c13189e3007a0004933834511ba1aa42c24041811a379a01ec31925c6009c13e920500dd00c6818910c801b0014182831322da09540068a0100ce25da012c161135e001492589af01660012011c74519da009a00ec62d008100160128123003a00140578161135e27ec50f89c910a62c9453f4005803a00940878123012a05340578161135e28a450f89c90bd2001400189770456282c042822711b2162c4278491016100164d78025021e048c00e89c9143e0584514814b06a2053404a86a7000a038c0c3899114c6008c31592190221008e4c880af053e058402e85e9004623742c485850dc202242308a0b0a8e00a421b856b027e234434688b1084a041a011c5e9053e231c08a80310bd22c8c0b987c9004500c63738106803b00740918025015e058407789ae803b048c087814d012a001408c803d0fde007408983d702d200c402d8c8f03ba015c34f8ad9011602ec3be86b0823305340028095021e048c3f7801d022605a401e83d7108e2fb480e8295004e03960728368807b00140a68095003a048c01280af007a26ba089cad120ba3f3435881ad006a11f428f90590ce219e43c681190e89007602d87ef02e20ca41ea801d0062044a00ecad1006a1acc358853f03ba11f43c692050e8a38dc00e4123829a0254029812302c204f650586e11321048e0a681230129043e0b080250aa626bc3b987a3126e02bc0488a1e81b7151c2ce847b01b6419204ac09502c103be06989fa812b025452d817f015e26bc4fd8025000a05340b280d3943e17a40a1409582960094002814d14b6) (ReplayFast.packedGroup 6 0x12e0038976808f01b40d091f88017001402d8007011a0a5c048806f013e47e43f7800b06d100de02d804b07a6060a017c007005d00861e8821f0139002e6588072800f002c2a580068017002c0238f27000d00260108036800f00245344001800e0002054c28b0001029e97e8000814b049400040a383120002050c20f0001027e10d8000813b39d4000409b9e72000204ccf590001025e24a80008097012c000409584ae0002049c61f000102460fd8000811f2de4000408d83ee0002001c00322bd022e93c800081131d5c000408780060e4a041d10f00010206001900e80fb3cac000407995b6000203bca7d000101d65b7800080e720d4000407180e60002036ca9b000101a616a800080c70e740004061873e000202dc395000101261658000808706cc000403f8356000201ec1b1000100a60d1800080170ce40004009815e002c0148009027900a65b28000802f260c3658a14801300040058b65001200140148a7900921dcc05680170142287a019c9850d9628ea00bc0170002211c4048f2b004e03ac0368f5923b900a60008847055d002e12680af001633d200bc0291a81002e0058017081500ae3d18b25007d00a600080b50051002e000800900c2002c528815d1392287c4fd81f1033224dc57e8b2302b604c438f871d104612e4094402984421dbc79587270631002e033840a801300040028395001632bc014802b04120024133402b80a200a6000800b066a0014377839505a202745d0844d0e6e1a72005c00b005231ca005c02900860004005802980b60002005c00901b2404a002c00500160c5c0058005033a002c00281f10002002c01e8029018a04dc0eb906d20920d541ab86b90866120a014c00116ca01a2008c93715fa0502005c0050016004401940218d8641aa008c00b000a09ec0088021001600f400282f30056020403182670a6e11e422980288057004401e802b14b50086000810300424782008c00b007a31ca005c00500160f640008093002a0042005c0670015004601e90ee801700f4002800b00222ec2005c001001601a40d8800505e601c40498ec680e300f45d84069807a4302031c051007b001401e806303e1005e000925500d2339c00b4063807a0014031827a80df1d9429c879080c7001401e83d90002005402dc09319e900f601e800500b60bcc2a7831680b700f400290790066036409e403d800a00f418b800505e6011c2054041851207a2005c001000a0bcc005403392ee0c6c4c840258a7a1d843c84011800200241ec4005815e010401980050f4624dc591801100f203da008c01100820014019870900e900160008011000a0094020c041000a053a020c001002201ec296802700e60104406800101e60dc43e240418002004438485c50d3d00ce0088005002a04f2012cd6f1a8100567a68000802333d4002c011002a014c00280250f4624dc5918b3d01ee1c2434e84370065009600287a3126e2c8c012870900b500960008df5002b001403e80151f6100160008005002a010401280fa80bb0ba40004041800200540c080258186380a002c00500821e8c49b8afd1646009450f85e9023a00fa020c0150022014c86e4005802a00940028e03000200543d189371646030c5348f8900e1001600a801100a631cc0088041000207dc30884510a82035400284f903a239046304025800237d400a802518e5010600a8050804b00946ff802f80020ccc0008d4103463b1a012c001002a024c63980010d3a156434f401580ba00942a38011002a018c037802f0e12020c00c822d0f4604ac49b8371010e02240208076811300043a280970929021e02e801101061e8c49a8a9f002a398404d4083805e1c2403180830f4624dc5918070810700942a3805d00de004401785b5010e020c3a282cd051a05e2043c723049900be008806f00c6017401280df0f4624dc017804100eb1a7421b8b3d006501065918d1913c60104644402f80ba01d4008802500ba01bc06f802f010601ee4048000805f000401285b50022029402e806f01be018c2a38083108e1a7434f8505004e10dc0d58d41005e1774019c7a3126e2bf4591856b226100be000816d174219cc01782990f222b447e9807b019e0b1c090402f806600bc16140839a3201f68e5812a80df018c02e802501061c2403780170f4624dc591807d01ed005e00085470b6a2d9419c8017172a12b427a810081070004031805d004a00445bc806f1a3201a43d189371646322403ec07700f305642f48c1e80ef017403ac7a3126a2a7c00a8dd9013501a600085470b6a0ce400b8cf92126068423a806917420332037c0dd0021018e008806300a60932031c01100a6017400a80631a32272452889e313f6298c153867f02bd01a656890510069018e3af805798c2035200ac00100ba00942a3801100ce005402b80190f4624dc57e8b2300c6082c4048847012e035c12e8027099a01a459e80f70e1206fa034c2fd051a039a031c05d002200943d18937164601a400a80670ebe018c59e80f70e12032a02bc0010022019c01285470b6a0c8c06b82d302ce02640678ba10a0a093200ac0670b4e015c00c8015034215e42d3854701aa07741fe8c41029219cc0f98c9e80bf169c2a38f0d1c4a19ec0b182c280af0004029808f00ad01760008011004a017400487ef00de)) (q (ReplayFast.packedGroup 5 0xe004800b0022000c0068067000e02dc59e802a800733d40068d190022001c004800b0ee607ac353848900ce02dc5a0802b025624dc08589071bb2287c2fc80130716007c48886e314c6272433f8173025a000c72686988027001c05b802b0bf22d0449b89151a3204ac08580090d4e00141a889ef12be26cc4f489f3010e021433f822f02e639fc09684250211004600280091da2002c50f8007002217a400683d900550046017800b8022002c004800700ce02dc006802a802337fc67a85e30bba002c0048007000a154c0068a450b4e151c06a805704f200a40e88765055646bc02f877900ca0234013400d81ba0022005c00b001302bc205801d001a004400480c9007a004c2f480170042253487e80f68043001c46a8b3b1d2a2d04027808a802f001c0028d11014205540414013803a00442058009007a03245d8800d000e0014009801700421774141828700fa020c03f80a7009e00ec5a0843717050086002803d000e008403e8083014e4b547588369008201ac11e8c770d4100862298076802f102c002802d0135004e028801180220132007c007000a02543918847196a398c34f829900fa009c01f8025001e025c01a836907b608b2008c00d003a102c00380170022004c2f48021016e2d046188937009e2c8c48d80a28043005c00e8011002617a42058007001a022c027819d1861004e0098a14802f102c00e83090023102c016803d002e01a4350804f086e003400e800700222d0200bc00500c60184011400d803a102c00280790012003401080170bd201141f383510f4630c449b804b00b22bf4591856b04de00c603980f68043001402d800700aa008402e8d40804305bc08f400d881600740408021000a01e400b8031008a0f9c1a880330f4617c449b8afd164609bc07b823b0e1232d401b856b09be003201bc00500b600dc04c80690552010c8ee4037800a016c00392d5006e0b8403a4037809e01242b840218816001403c80310012016c010809503761c8c4238089196a009c04b8037001e00d403683f900490076205801d176240c4004401d807201bc2058007000a02441068031153a154c0b280330f4637fc2f1834512720072037c40b000e0014049806100e2028c01680091bd200c201cc40b000e001403c8009006205942a98033007237fc69987a300de012a04ec00702d60012022c007000a01e40408d32802b005402287230ebe069c6f380a90e021ad46758a8d0319026e6a08089044206ec0e6809b00f201f4599409b8e5a0c62048c03d011e02fc3a2808d80e2020a040c00500b6001c063809a80e7137c040406f926a2df41a2930b1451) (q (ReplayFast.packedGroup 3 0x6004800f0016211c002807d00220034001800700010026005807b108e009c07c801107ce00240068007000634cc00283510f4624dc57e8b23143e17a42b580311d310026005800900f6211c013800d000e000c00c80051bb2027407581df008d003e008800b000600240028015001d0046001813d00160024002807b108e035c03e802707b60392006c0090016000c029813c80170934001c007000a000c03c802d007a023c03b8b41086e13d449b808315fa013c0a08005007a0024047807709ea020c003805300360292001d0dd000a000c03c808f000e00b45a0893715fa00f439b8083009e01dc21b80910281) (ReplayFast.packedGroup 0 0x2c202bc00080031c05000600080030279)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h44 h52 h58 h59 h63 h64 h105 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3320,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1000 u116 116),Z4106,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1623,Z2357⟩,⟨⟨Z480,Z3563,Z480,Z480⟩,Z1174,Z1789,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z644 6),Z3762,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1382,(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4036,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2170,Z2894⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3373,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z4124,Z1048,Z1048⟩,(R u1 Z1647 1),Z2377⟩,⟨⟨Z516,Z3610,Z516,Z516⟩,(R u57 Z1223 57),Z1838,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z682,Z3828,Z682,Z682⟩,Z1403,(R u71 Z2003 71),Z2776⟩,⟨⟨Z872,Z4055,Z872,Z872⟩,Z1514,Z2257,Z3052⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3425,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),Z4144,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,Z2412⟩,⟨⟨Z561,Z3665,Z561,Z561⟩,(R Z1293 u58 58),Z1883,(R u52 Z2651 52)⟩,⟨⟨(R u71 Z723 71),Z3864,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1419,Z2048,Z2797⟩,⟨⟨Z907,Z4072,Z907,Z907⟩,Z1537,Z2273,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3472,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1130 7),Z4160,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,Z2468⟩,⟨⟨(R Z602 u5 5),Z3721,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1347 u59 59),(R u6 Z1925 6),(R u52 Z2667 52)⟩,⟨⟨Z768,Z4020,Z768,Z768⟩,Z1456,(R u121 (R u105 Z2107 105) 121),Z2835⟩,⟨⟨(R Z945 u67 67),Z4088,(R Z945 u67 67),(R Z945 u67 67)⟩,(R Z1584 u127 127),Z2331,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,Z4111,Z1004,Z1004⟩,Z1628,Z2361⟩,⟨⟨Z490,Z3570,Z490,Z490⟩,Z1191,Z1799,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3778,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u7 Z1976 7),Z2753⟩,⟨⟨(R u65 Z821 65),Z4042,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1494,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2901⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3380,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,(R (R Z4131 u63 63) u127 127),Z1057,Z1057⟩,(R u1 Z1659 1),Z2381⟩,⟨⟨(R Z524 u67 67),Z3615,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u57 Z1231 57),(R Z1849 u116 116),(R u52 Z2597 52)⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1407,Z2016,Z2783⟩,⟨⟨Z878,Z4059,Z878,Z878⟩,Z1519,Z2261,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3433,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4148,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1721,Z2421⟩,⟨⟨Z570,Z3684,Z570,Z570⟩,Z1307,Z1895,(R u52 Z2655 52)⟩,⟨⟨(R u71 Z730 71),Z3874,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1424,(R Z2059 u72 72),Z2803⟩,⟨⟨(R Z919 u3 3),(R (R Z4076 u63 63) u127 127),(R Z919 u3 3),(R Z919 u3 3)⟩,Z1546,(R Z2299 u41 41),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z453,Z3491,Z453,Z453⟩,⟨(R u71 Z1144 71),(R (R Z4164 u63 63) u127 127),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1757,Z2475⟩,⟨⟨Z612,Z3735,Z612,Z612⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1940 70),Z2707⟩,⟨⟨Z775,Z4024,Z775,Z775⟩,(R (R Z1477 u89 89) u125 125),Z2135,Z2844⟩,⟨⟨(R Z950 u67 67),Z4092,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1609 u64 64),Z2335,Z3307⟩⟩⟩,⟨⟨⟨⟨Z141,Z3337,Z141,Z141⟩,⟨(R Z1025 u5 5),Z4115,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1634,Z2366⟩,⟨⟨(R Z500 u3 3),Z3578,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1200,(R u52 Z1809 52),(R u52 Z2545 52)⟩,⟨⟨(R u70 Z667 70),Z3800,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R u71 Z1988 71),Z2758⟩,⟨⟨Z845,(R (R Z4047 u63 63) u127 127),Z845,Z845⟩,Z1500,(R u105 Z2200 105),(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4136,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨(R Z550 u44 44),Z3620,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1269,Z1857,(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1411,Z2028,Z2787⟩,⟨⟨Z886,Z4063,Z886,Z886⟩,Z1525,Z2265,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z424,Z3441,Z424,Z424⟩,⟨Z1105,(R (R Z4152 u63 63) u127 127),Z1105,Z1105⟩,Z1730,(R Z2433 u127 127)⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,(R (R Z1318 u89 89) u122 122),Z1905,(R u52 Z2659 52)⟩,⟨⟨Z745,Z3878,Z745,Z745⟩,Z1428,(R Z2063 u72 72),Z2807⟩,⟨⟨Z928,Z4080,Z928,Z928⟩,Z1562,(R u105 Z2309 105),Z3204⟩⟩,⟨⟨⟨Z463,Z3501,Z463,Z463⟩,(R u71 Z1152 71),Z1773,Z2482⟩,⟨⟨Z625,Z3752,Z625,Z625⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1947 70),Z2722⟩,⟨⟨Z784,Z4028,Z784,Z784⟩,Z1481,(R (R Z2142 u41 41) u58 58),(R Z2858 u127 127)⟩,⟨⟨Z978,Z4096,Z978,Z978⟩,Z1614,Z2341,(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3352,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1039,Z4119,Z1039,Z1039⟩,Z1638,Z2371⟩,⟨⟨Z506,Z3591,Z506,Z506⟩,(R Z1210 u72 72),Z1830,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3816,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1394,(R u71 Z1997 71),Z2767⟩,⟨⟨Z860,Z4051,Z860,Z860⟩,Z1510,Z2250,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1076 6),Z4140,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1695,Z2395⟩,⟨⟨Z554,Z3642,Z554,Z554⟩,Z1281,(R Z1874 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3860,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,Z2040,Z2792⟩,⟨⟨(R Z896 u66 66),Z4068,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1533,Z2269,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z434,Z3467,Z434,Z434⟩,⟨(R u7 Z1122 7),Z4156,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1741 u66 66),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z590,Z3715,Z590,Z590⟩,Z1322,(R u6 Z1920 6),(R u52 Z2663 52)⟩,⟨⟨Z758,Z4016,Z758,Z758⟩,Z1440,(R u121 (R u105 Z2100 105) 121),Z2813⟩,⟨⟨Z935,Z4084,Z935,Z935⟩,Z1571,(R u105 Z2320 105),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3524,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1158,Z1778,Z2486⟩,⟨⟨Z633,Z3758,Z633,Z633⟩,Z1378,Z1952,Z2729⟩,⟨⟨(R Z790 u72 72),Z4032,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1485,(R u105 Z2148 105),Z2887⟩,⟨⟨Z991,Z4100,Z991,Z991⟩,Z1618,Z2346,(R Z3315 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3321,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1001 u116 116),Z4107,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1624,Z2358⟩,⟨⟨Z481,Z3564,Z481,Z481⟩,Z1178,(R Z1794 u67 67),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),Z3763,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1383,(R u7 Z1971 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z4037,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,Z2188,Z2895⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3375,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4125,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1650 1),Z2378⟩,⟨⟨Z519,Z3611,Z519,Z519⟩,(R u57 Z1225 57),Z1843,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z686,Z3829,Z686,Z686⟩,Z1404,(R u71 Z2004 71),Z2780⟩,⟨⟨Z873,Z4056,Z873,Z873⟩,Z1516,Z2258,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3427,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z4145,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2413⟩,⟨⟨Z564,Z3666,Z564,Z564⟩,(R Z1294 u58 58),Z1884,(R u52 Z2652 52)⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1420,Z2049,Z2800⟩,⟨⟨Z909,Z4073,Z909,Z909⟩,Z1539,Z2276,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z448,Z3473,Z448,Z448⟩,⟨Z1132,(R (R Z4161 u63 63) u127 127),Z1132,Z1132⟩,Z1748,Z2472⟩,⟨⟨Z607,Z3722,Z607,Z607⟩,Z1353,Z1926,(R u52 Z2670 52)⟩,⟨⟨Z769,Z4021,Z769,Z769⟩,Z1457,(R u121 (R u105 Z2109 105) 121),Z2836⟩,⟨⟨(R Z947 u67 67),(R (R Z4089 u63 63) u127 127),(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1585 u127 127),Z2332,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1013,(R (R Z4112 u63 63) u127 127),Z1013,Z1013⟩,Z1629,Z2362⟩,⟨⟨Z493,Z3572,Z493,Z493⟩,Z1194,Z1800,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),Z3780,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,(R u7 Z1977 7),Z2754⟩,⟨⟨(R u65 Z824 65),Z4044,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2905⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3382,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4132,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨(R Z526 u67 67),Z3616,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1232 57),(R Z1850 u116 116),(R u52 Z2604 52)⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1408,Z2019,Z2784⟩,⟨⟨Z880,Z4060,Z880,Z880⟩,Z1520,Z2262,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3434,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1100 70),Z4149,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,(R Z2429 u127 127)⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,Z1309,(R Z1900 u69 69),(R u52 Z2656 52)⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1425,(R Z2060 u72 72),Z2804⟩,⟨⟨(R Z921 u3 3),Z4077,(R Z921 u3 3),(R Z921 u3 3)⟩,(R Z1559 u63 63),(R Z2301 u41 41),Z3198⟩⟩,⟨⟨⟨Z457,Z3495,Z457,Z457⟩,⟨(R u71 Z1146 71),Z4165,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2476⟩,⟨⟨Z616,Z3737,Z616,Z616⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1941 70),Z2712⟩,⟨⟨Z777,Z4025,Z777,Z777⟩,(R Z1478 u125 125),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2845⟩,⟨⟨Z951,Z4093,Z951,Z951⟩,(R Z1610 u64 64),Z2337,Z3308⟩⟩⟩,⟨⟨⟨⟨Z161,Z3339,Z161,Z161⟩,⟨(R Z1027 u5 5),Z4116,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1635,Z2367⟩,⟨⟨Z501,Z3579,Z501,Z501⟩,Z1202,Z1826,Z2547⟩,⟨⟨(R u70 Z668 70),Z3801,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,(R u71 Z1991 71),Z2761⟩,⟨⟨Z847,Z4048,Z847,Z847⟩,Z1502,Z2201,Z2909⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z4137,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u105 (R u65 Z1681 65) 105),Z2387⟩,⟨⟨(R Z551 u44 44),Z3632,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1270,Z1860,(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3854,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1412,(R Z2034 u8 8),Z2788⟩,⟨⟨Z889,Z4064,Z889,Z889⟩,Z1526,Z2266,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z425,Z3443,Z425,Z425⟩,⟨(R u7 Z1113 7),Z4153,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1731,(R Z2434 u127 127)⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1909 6),(R u52 Z2660 52)⟩,⟨⟨Z746,Z3879,Z746,Z746⟩,Z1430,(R u121 (R u105 Z2093 105) 121),Z2809⟩,⟨⟨Z929,Z4081,Z929,Z929⟩,Z1563,Z2311,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z466,Z3505,Z466,Z466⟩,(R u71 Z1153 71),Z1774,Z2483⟩,⟨⟨(R Z627 u69 69),Z3754,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,(R u70 Z1949 70),Z2723⟩,⟨⟨(R Z786 u72 72),Z4029,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1482,(R (R Z2143 u44 44) u58 58),Z2859⟩,⟨⟨Z979,Z4097,Z979,Z979⟩,Z1615,Z2342,(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3353,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1041,Z4120,Z1041,Z1041⟩,Z1639,Z2372⟩,⟨⟨Z507,Z3593,Z507,Z507⟩,(R Z1212 u72 72),Z1832,Z2586⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u71 Z1999 71),Z2768⟩,⟨⟨Z863,Z4052,Z863,Z863⟩,Z1511,Z2252,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3420,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1077 6),Z4141,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,(R Z2406 u63 63)⟩,⟨⟨Z556,Z3645,Z556,Z556⟩,Z1286,(R Z1875 u5 5),(R u52 Z2648 52)⟩,⟨⟨(R u71 Z717 71),Z3861,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,Z2042,Z2793⟩,⟨⟨(R Z897 u66 66),Z4069,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1534,Z2270,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z437,Z3469,Z437,Z437⟩,⟨(R u7 Z1124 7),(R (R Z4157 u63 63) u127 127),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1742 u66 66),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z596,Z3716,Z596,Z596⟩,(R Z1344 u59 59),(R u6 Z1921 6),(R u52 Z2664 52)⟩,⟨⟨(R Z760 u8 8),Z4017,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1450,(R u121 (R u105 Z2102 105) 121),Z2818⟩,⟨⟨Z937,Z4085,Z937,Z937⟩,Z1572,(R Z2326 u125 125),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3539,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1163,Z1780,Z2487⟩,⟨⟨(R u6 Z635 6),Z3759,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1379,Z1958,Z2730⟩,⟨⟨(R Z791 u72 72),Z4033,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1486,(R u105 Z2150 105),Z2888⟩,⟨⟨Z994,(R (R Z4101 u63 63) u127 127),Z994,Z994⟩,Z1620,Z2348,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3323,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1002 u116 116),Z4109,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1625,Z2359⟩,⟨⟨Z484,Z3566,Z484,Z484⟩,Z1181,(R Z1796 u67 67),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z648 6),Z3764,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4040,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1492,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2899⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3376,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4127,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2379⟩,⟨⟨(R Z521 u67 67),Z3613,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u57 Z1226 57),(R Z1846 u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1405,Z2005,Z2781⟩,⟨⟨Z875,Z4057,Z875,Z875⟩,Z1517,Z2259,Z3097⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3428,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),(R (R Z4146 u63 63) u127 127),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1716 u2 2),Z2415⟩,⟨⟨Z566,Z3670,Z566,Z566⟩,(R Z1295 u58 58),Z1886,(R u52 Z2653 52)⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,Z2051,Z2801⟩,⟨⟨Z913,Z4074,Z913,Z913⟩,Z1540,Z2280,(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z450,Z3475,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4162,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1751,Z2473⟩,⟨⟨Z609,Z3724,Z609,Z609⟩,Z1356,(R u70 Z1935 70),Z2700⟩,⟨⟨Z771,Z4022,Z771,Z771⟩,Z1462,(R u105 Z2112 105),Z2838⟩,⟨⟨(R Z948 u67 67),Z4090,(R Z948 u67 67),(R Z948 u67 67)⟩,(R Z1586 u127 127),Z2333,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1019,Z4113,Z1019,Z1019⟩,Z1630,Z2363⟩,⟨⟨(R Z495 u3 3),Z3574,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1196,(R u52 Z1802 52),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z661 70),Z3787,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,(R u7 Z1978 7),Z2755⟩,⟨⟨(R u65 Z830 65),Z4045,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,(R (R Z2196 u41 41) u59 59),(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3384,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1063 6),Z4134,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2383⟩,⟨⟨Z527,Z3617,Z527,Z527⟩,(R u57 Z1234 57),(R Z1851 u116 116),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3839,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,Z2022,Z2785⟩,⟨⟨Z882,Z4061,Z882,Z882⟩,Z1522,Z2263,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3437,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1102 70),Z4150,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1725,(R Z2431 u127 127)⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,Z1312,(R Z1901 u69 69),(R u52 Z2657 52)⟩,⟨⟨Z735,Z3876,Z735,Z735⟩,Z1426,(R Z2061 u72 72),Z2805⟩,⟨⟨Z925,Z4078,Z925,Z925⟩,(R Z1560 u63 63),(R Z2302 u41 41),Z3199⟩⟩,⟨⟨⟨Z459,Z3498,Z459,Z459⟩,⟨(R u71 Z1148 71),(R (R Z4166 u63 63) u127 127),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2479⟩,⟨⟨Z618,Z3746,Z618,Z618⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1944 70),Z2713⟩,⟨⟨Z778,Z4026,Z778,Z778⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2856 u127 127)⟩,⟨⟨(R u52 Z961 52),Z4094,(R u52 Z961 52),(R u52 Z961 52)⟩,(R Z1612 u64 64),Z2339,Z3309⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3341,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1035,Z4117,Z1035,Z1035⟩,Z1636,Z2368⟩,⟨⟨Z503,Z3583,Z503,Z503⟩,Z1204,Z1827,Z2548⟩,⟨⟨(R u70 Z670 70),Z3803,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1392,(R u71 Z1993 71),Z2762⟩,⟨⟨Z854,Z4049,Z854,Z854⟩,Z1508,(R u105 Z2209 105),(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3390,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1073 6),Z4138,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u105 (R u65 Z1684 65) 105),Z2389⟩,⟨⟨(R Z552 u44 44),Z3635,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1272,Z1866,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u7 Z706 7),Z3858,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1413,Z2038,Z2790⟩,⟨⟨(R Z892 u66 66),Z4065,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1528,Z2267,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z431,Z3445,Z431,Z431⟩,⟨(R u7 Z1116 7),Z4154,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1733,Z2435⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1912 6),(R u52 Z2661 52)⟩,⟨⟨Z749,Z3881,Z749,Z749⟩,Z1431,(R u121 (R u105 Z2096 105) 121),Z2810⟩,⟨⟨Z931,Z4082,Z931,Z931⟩,Z1565,(R u105 Z2313 105),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3517,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1155 71),Z1775,Z2484⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1376,(R u70 Z1950 70),Z2724⟩,⟨⟨(R Z787 u72 72),Z4030,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1483,(R u105 Z2145 105),(R u52 Z2865 52)⟩,⟨⟨Z982,Z4098,Z982,Z982⟩,Z1616,Z2343,(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3359,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1043,Z4121,Z1043,Z1043⟩,Z1640,Z2374⟩,⟨⟨Z510,Z3596,Z510,Z510⟩,(R Z1213 u72 72),Z1834,(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z677 70),Z3823,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1400,(R u71 Z2000 71),Z2770⟩,⟨⟨(R Z866 u2 2),Z4053,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1512,Z2254,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3422,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4142,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R Z2408 u63 63)⟩,⟨⟨Z557,Z3651,Z557,Z557⟩,(R Z1291 u58 58),Z1880,(R u52 Z2649 52)⟩,⟨⟨(R u71 Z720 71),Z3862,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,Z2043,Z2794⟩,⟨⟨Z898,Z4070,Z898,Z898⟩,Z1535,Z2271,Z3158⟩⟩,⟨⟨⟨Z440,Z3470,Z440,Z440⟩,⟨(R u7 Z1127 7),Z4158,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1743 u66 66),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z599,Z3718,Z599,Z599⟩,(R Z1345 u59 59),(R u6 Z1923 6),(R u52 Z2665 52)⟩,⟨⟨(R Z761 u8 8),Z4018,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1451,(R u121 (R u105 Z2104 105) 121),Z2819⟩,⟨⟨Z939,Z4086,Z939,Z939⟩,(R Z1582 u127 127),Z2329,Z3301⟩⟩,⟨⟨⟨Z474,Z3542,Z474,Z474⟩,Z1168,Z1784,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3760,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1380,(R u7 Z1962 7),Z2736⟩,⟨⟨Z792,Z4034,Z792,Z792⟩,Z1487,Z2154,Z2889⟩,⟨⟨Z998,Z4102,Z998,Z998⟩,Z1621,Z2351,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3327,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z1003 u116 116),Z4110,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1626,Z2360⟩,⟨⟨Z487,Z3569,Z487,Z487⟩,(R Z1186 u8 8),(R Z1798 u67 67),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3776,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R u7 Z1974 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4041,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R (R Z2192 u41 41) u44 44),Z2900⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3378,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1054 u69 69),Z4130,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1656 1),Z2380⟩,⟨⟨(R Z522 u67 67),Z3614,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u57 Z1229 57),(R Z1848 u116 116),Z2594⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1406,Z2011,Z2782⟩,⟨⟨Z876,Z4058,Z876,Z876⟩,Z1518,Z2260,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3432,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1097 70),Z4147,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,Z2419⟩,⟨⟨Z567,Z3677,Z567,Z567⟩,Z1306,Z1892,(R u52 Z2654 52)⟩,⟨⟨(R u71 Z729 71),Z3873,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1422,Z2054,Z2802⟩,⟨⟨Z916,Z4075,Z916,Z916⟩,Z1545,(R Z2297 u41 41),(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z451,Z3489,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4163,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1754,Z2474⟩,⟨⟨Z610,Z3733,Z610,Z610⟩,Z1365,(R u70 Z1938 70),Z2706⟩,⟨⟨Z772,Z4023,Z772,Z772⟩,(R (R Z1476 u89 89) u125 125),Z2117,Z2839⟩,⟨⟨(R Z949 u67 67),Z4091,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1587,Z2334,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3335,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1022,Z4114,Z1022,Z1022⟩,Z1633,Z2365⟩,⟨⟨(R Z496 u3 3),Z3575,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1198,Z1803,Z2541⟩,⟨⟨(R u70 Z664 70),Z3789,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,Z1979,Z2756⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4046,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1499,(R u105 Z2198 105),(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z4135,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u105 (R u65 Z1675 65) 105),Z2384⟩,⟨⟨Z528,Z3619,Z528,Z528⟩,(R u57 Z1235 57),Z1852,Z2639⟩,⟨⟨(R u7 Z700 7),Z3840,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1410,Z2025,Z2786⟩,⟨⟨Z884,(R (R Z4062 u63 63) u127 127),Z884,Z884⟩,Z1523,Z2264,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨Z421,Z3439,Z421,Z421⟩,⟨(R u70 Z1103 70),Z4151,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1727,(R Z2432 u127 127)⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,(R (R Z1317 u89 89) u122 122),(R Z1904 u69 69),(R u52 Z2658 52)⟩,⟨⟨Z739,Z3877,Z739,Z739⟩,Z1427,(R Z2062 u72 72),Z2806⟩,⟨⟨Z926,Z4079,Z926,Z926⟩,Z1561,(R u105 Z2307 105),Z3200⟩⟩,⟨⟨⟨Z460,Z3500,Z460,Z460⟩,⟨(R u71 Z1150 71),(R (R Z4167 u63 63) u127 127),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1769 u3 3),Z2481⟩,⟨⟨Z622,Z3750,Z622,Z622⟩,(R Z1373 u123 123),(R u70 Z1946 70),Z2721⟩,⟨⟨Z781,Z4027,Z781,Z781⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2857 u127 127)⟩,⟨⟨Z963,Z4095,Z963,Z963⟩,(R Z1613 u64 64),Z2340,Z3310⟩⟩⟩,⟨⟨⟨⟨Z187,Z3351,Z187,Z187⟩,⟨Z1037,Z4118,Z1037,Z1037⟩,Z1637,Z2369⟩,⟨⟨Z504,Z3589,Z504,Z504⟩,Z1207,Z1829,(R u52 Z2557 52)⟩,⟨⟨(R u70 Z673 70),Z3806,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,(R u71 Z1994 71),Z2764⟩,⟨⟨Z856,Z4050,Z856,Z856⟩,Z1509,(R Z2221 u123 123),(R Z2911 u116 116)⟩⟩,⟨⟨⟨Z368,Z3412,Z368,Z368⟩,⟨(R u6 Z1074 6),(R (R Z4139 u63 63) u127 127),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,Z2393⟩,⟨⟨(R Z553 u44 44),Z3641,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1275,Z1869,(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨Z709,Z3859,Z709,Z709⟩,Z1414,Z2039,Z2791⟩,⟨⟨(R Z894 u66 66),Z4066,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1531,Z2268,(R u57 Z3122 57)⟩⟩,⟨⟨⟨Z433,Z3446,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4155,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1736,Z2439⟩,⟨⟨Z580,Z3713,Z580,Z580⟩,(R Z1321 u122 122),(R u6 Z1918 6),(R u52 Z2662 52)⟩,⟨⟨Z755,Z4015,Z755,Z755⟩,Z1434,(R u121 (R u105 Z2098 105) 121),Z2812⟩,⟨⟨Z933,Z4083,Z933,Z933⟩,Z1566,(R u105 Z2315 105),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3521,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1156 71),Z1777,Z2485⟩,⟨⟨(R Z631 u69 69),Z3757,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1377,(R u70 Z1951 70),Z2725⟩,⟨⟨(R Z789 u72 72),(R (R Z4031 u63 63) u127 127),(R Z789 u72 72),(R Z789 u72 72)⟩,Z1484,(R u105 Z2147 105),(R Z2883 u64 64)⟩,⟨⟨Z983,Z4099,Z983,Z983⟩,Z1617,Z2345,(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3372,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1045,(R (R Z4122 u63 63) u127 127),Z1045,Z1045⟩,(R u1 Z1644 1),Z2376⟩,⟨⟨Z512,Z3602,Z512,Z512⟩,(R u57 Z1220 57),Z1836,(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3827,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1402,(R u71 Z2002 71),Z2771⟩,⟨⟨(R Z868 u2 2),Z4054,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1513,Z2255,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3424,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z4143,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1704,Z2410⟩,⟨⟨Z560,Z3661,Z560,Z560⟩,(R Z1292 u58 58),Z1881,(R u52 Z2650 52)⟩,⟨⟨(R u71 Z721 71),Z3863,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,Z2045,Z2796⟩,⟨⟨Z900,Z4071,Z900,Z900⟩,Z1536,Z2272,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3471,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1129 7),Z4159,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1744 u66 66),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R Z601 u5 5),Z3719,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1346 u59 59),(R u6 Z1924 6),(R u52 Z2666 52)⟩,⟨⟨Z766,Z4019,Z766,Z766⟩,Z1453,(R u121 (R u105 Z2106 105) 121),Z2833⟩,⟨⟨Z942,Z4087,Z942,Z942⟩,(R Z1583 u127 127),Z2330,Z3302⟩⟩,⟨⟨⟨Z478,Z3546,Z478,Z478⟩,Z1172,Z1786,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z642 6),Z3761,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1381,(R u7 Z1965 7),Z2742⟩,⟨⟨(R u1 Z795 1),Z4035,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R Z2169 u122 122),Z2893⟩,⟨⟨(R Z999 u116 116),Z4105,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1622,Z2356,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
