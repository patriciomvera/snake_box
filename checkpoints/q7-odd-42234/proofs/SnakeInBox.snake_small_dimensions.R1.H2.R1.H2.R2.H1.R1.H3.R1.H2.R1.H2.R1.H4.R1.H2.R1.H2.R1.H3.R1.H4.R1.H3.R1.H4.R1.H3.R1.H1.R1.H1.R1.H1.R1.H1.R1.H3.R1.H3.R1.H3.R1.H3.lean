import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2462268 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3539315) (lf 548869) (lf 548869)) (lf 1053944579064430763) (lf 15906480331) (lf 132507192090831)) (node (node (lf 1695879) (lf 10201653272) (lf 1695879) (lf 1695879)) (lf 3959840803) (lf 6510157849) (lf 1153060608667254972)) (node (node (lf 1286173) (lf 10201284632) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 141302345490593) (lf 3260687)) (node (node (lf 55528088969251) (lf 15033172058) (lf 55528088969251) (lf 55528088969251)) (lf 1153025970560958624) (lf 130857723322538) (lf 3227973))) (node (node (node (lf 1613957) (lf 3506557) (lf 1613957) (lf 1613957)) (lf 11879686309) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 3422724115) (lf 15301927012) (lf 3422724115) (lf 3422724115)) (lf 4228325415) (lf 53332555816989) (lf 140203706269886)) (node (node (lf 12684894365) (lf 11275124776) (lf 12684894365) (lf 12684894365)) (lf 139100906021021) (lf 7181459491) (lf 3457315)) (node (node (lf 6641602578041397330052) (lf 128658162139236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125357748953220) (lf 62129722662957) (lf 3375445))) (node (node (node (lf 237585) (lf 11274616837) (lf 237585) (lf 237585)) (lf 7449468967) (lf 62127843418185) (lf 141303419314385)) (node (node (lf 1677910035) (lf 11275477032) (lf 1677910035) (lf 1677910035)) (lf 8120639513) (lf 138553499295900) (lf 17249050849)) (node (node (lf 10671579287) (lf 138550545711156) (lf 10671579287) (lf 10671579287)) (lf 8523341855) (lf 1062977070777794724) (lf 3522861)) (node (node (lf 95668787273862) (lf 139654083887216) (lf 95668787273862) (lf 95668787273862)) (lf 44535120437257) (lf 139104396091621) (lf 3408225))) (node (node (node (lf 918828892453732484) (lf 835589) (lf 918828892453732484) (lf 918828892453732484)) (lf 11215841098488869093392) (lf 8855378520966094717072) (lf 17181909176)) (node (node (lf 720660063086346376) (lf 1187942) (lf 720660063086346376) (lf 720660063086346376)) (lf 1531963) (lf 17114587343) (lf 3449251)) (node (node (lf 8264866511433774596240) (lf 125357748158536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12819243169) (lf 136904835670185) (lf 3359035)) (node (lf 8560118009301034107016) (lf 13826097355) (lf 62129856929871) (lf 3441003)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234859) (lf 14832738501) (lf 140203773485263)) (node (node (lf 927837191354318982) (lf 12080701492) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538930286613) (lf 1549304248956157976) (lf 210015244632126)) (node (node (lf 2214830101) (lf 128653061865496) (lf 2214830101) (lf 2214830101)) (lf 68723570810925) (lf 1153045214564941984) (lf 3522835)) (node (node (lf 55528894308389) (lf 16107044954) (lf 55528894308389) (lf 55528894308389)) (lf 5033746499) (lf 1941613) (lf 3211591))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (lf 15906218149) (lf 14966989007) (lf 141303419363565)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (lf 4228177943) (lf 68725718605901) (lf 17249067261)) (node (node (lf 14832607389) (lf 138549740404776) (lf 14832607389) (lf 14832607389)) (lf 16980091053) (lf 1603340847750594628) (lf 3227941)) (node (node (lf 1368103) (lf 139653278580836) (lf 1368103) (lf 1368103)) (lf 56629748359235) (lf 68726792429613) (lf 3277145))) (node (node (node (lf 630813) (lf 12482723845) (lf 630813) (lf 630813)) (lf 16040468655) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 86871620378758) (lf 12483436602) (lf 86871620378758) (lf 86871620378758)) (lf 66524279021593) (lf 69825498701915) (lf 17248952545)) (node (node (lf 14966841503) (lf 12482986042) (lf 14966841503) (lf 14966841503)) (lf 17114325179) (lf 1612345298024710182) (lf 3309873)) (node (lf 31339370061863) (lf 1044949476249747652) (lf 139104396091565) (lf 3375461))) (node (node (node (lf 253959) (lf 16107044869) (lf 253959) (lf 253959)) (lf 16174686383) (lf 5704818709) (lf 2072701)) (node (node (lf 828750302635262088) (lf 16107315312) (lf 828750302635262088) (lf 828750302635262088)) (lf 34638576115755) (lf 53332690051153) (lf 3178761)) (node (node (lf 3422855203) (lf 136352864600136) (lf 3422855203) (lf 3422855203)) (lf 12685090977) (lf 1925227) (lf 3178813)) (node (lf 58827831861283) (lf 6241755211) (lf 62129856897071) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (lf 4094009381) (lf 5436465227) (lf 1080995317913600174)) (node (node (lf 401425) (lf 13422878792) (lf 401425) (lf 401425)) (lf 11363464594523139899412) (lf 1558297154291458122) (lf 141304358887647)) (node (node (lf 6241361941) (lf 139648178307096) (lf 6241361941) (lf 6241361941)) (lf 12685107381) (lf 6913040483) (lf 3227927)) (node (node (lf 88255274414894044026257412) (lf 125359358771296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55531042021443) (lf 62129722712109) (lf 3195211))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 16040714443) (lf 141303419363537)) (node (node (lf 29139004497941) (lf 16644104312) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973103722518) (lf 68725987057693) (lf 141304358904033)) (node (node (lf 4228112411) (lf 12080283700) (lf 4228112411) (lf 4228112411)) (lf 9298010295745849426076) (lf 130307766132901) (lf 3408169)) (node (node (lf 56628003282983) (lf 16912449638) (lf 56628003282983) (lf 56628003282983)) (lf 113263121064070) (lf 139104396091627) (lf 3440987))) (node (node (node (lf 1417361) (lf 688133) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 123709085573321) (lf 9445818463007429755056)) (node (node (lf 3825410071) (lf 1187924) (lf 3825410071) (lf 3825410071)) (lf 101716973658265) (lf 69825364451407) (lf 3195139)) (node (node (lf 10625473221738958618640) (lf 128655343566906) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 140200551866527) (lf 132506789388489) (lf 3424565)) (node (lf 10920724719606218145800) (lf 1044949476249747592) (lf 9298240007368016167084) (lf 3539301))) (node (node (node (lf 647199) (lf 16912449541) (lf 647199) (lf 647199)) (lf 8855234388183685070992) (lf 14899789974) (lf 1711436585126035516)) (node (node (lf 50031738724379) (lf 16912621692) (lf 50031738724379) (lf 50031738724379)) (lf 11584834533905444192282) (lf 6510321745) (lf 3195149)) (node (node (lf 6644129827) (lf 15033172052) (lf 6644129827) (lf 6644129827)) (lf 17248526497) (lf 59930565173291) (lf 3162431)) (node (lf 102815948431523) (lf 7315529805) (lf 61030076833871) (lf 3441009)))) (node (node (node (node (lf 565253) (lf 3391869) (lf 565253) (lf 565253)) (lf 11879686315) (lf 5302214727) (lf 62129856946225)) (node (node (lf 1450129) (lf 1106010) (lf 1450129) (lf 1450129)) (lf 103366442524820) (lf 1558297154224209946) (lf 140754603065566)) (node (node (lf 10537361557) (lf 11274977320) (lf 10537361557) (lf 10537361557)) (lf 103916399665325) (lf 7181492323) (lf 3277083)) (node (node (lf 125906229436579) (lf 136354475212896) (lf 125906229436579) (lf 125906229436579)) (lf 97926090784102505085681668) (lf 68726792478797) (lf 3457357))) (node (node (node (lf 110512261243017) (lf 1089553) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 8781650092566125297862) (lf 132507057856689)) (node (node (lf 99516339658901) (lf 17046757502) (lf 99516339658901) (lf 99516339658901)) (lf 3825639449) (lf 139103322218701) (lf 141304224751841)) (node (node (lf 6375858207) (lf 12080431156) (lf 6375858207) (lf 6375858207)) (lf 8523341883) (lf 129757943210148) (lf 3162411)) (node (node (lf 6912598055) (lf 138554169589866) (lf 6912598055) (lf 6912598055)) (lf 5436416071) (lf 130307900350669) (lf 3211615))) (node (node (node (lf 1679493) (lf 15033171973) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 132505178579145) (lf 25233924152)) (node (node (lf 84122774184073) (lf 15033573472) (lf 84122774184073) (lf 84122774184073)) (lf 16711622825) (lf 17114603743) (lf 3293443)) (node (node (lf 15100813471) (lf 139650460008506) (lf 15100813471) (lf 15100813471)) (lf 12819341473) (lf 128108474212521) (lf 3408183)) (node (lf 8560118009301034123428) (lf 58829979639883) (lf 9298240007367613317292) (lf 3457383))) (node (node (node (lf 1433745) (lf 139271) (lf 1433745) (lf 1433745)) (lf 3557187603) (lf 8120868937) (lf 140754468831420)) (node (node (lf 10404368998033204142098) (lf 98966247473176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366643761306) (lf 141302345490653) (lf 3326221)) (node (node (lf 11476983971) (lf 16107044948) (lf 11476983971) (lf 11476983971)) (lf 855787295642878112) (lf 13355938164705535475754) (lf 3350935)) (node (lf 129205167055019) (lf 100344827939109294114947140) (lf 69826438291535) (lf 3391859))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (lf 3288703019) (lf 14027432133) (lf 132507192090799)) (node (node (lf 1433759) (lf 11274616839) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 8120967193) (lf 2089087)) (node (node (lf 1946378261) (lf 123155503644696) (lf 1946378261) (lf 1946378261)) (lf 68723570860085) (lf 123709890896033) (lf 3293455)) (node (node (lf 55528894275619) (lf 15301640282) (lf 55528894275619) (lf 55528894275619)) (lf 1153024871049330848) (lf 1071986469458493610) (lf 3293509))) (node (node (node (lf 73735) (lf 3539325) (lf 73735) (lf 73735)) (lf 12685025453) (lf 7449862223) (lf 1657386792661942320)) (node (node (lf 1812127763) (lf 835591) (lf 1812127763) (lf 1812127763)) (lf 4228325399) (lf 51133398294605) (lf 141304359002361)) (node (node (lf 14832378013) (lf 128654135607336) (lf 14832378013) (lf 14832378013)) (lf 12685058221) (lf 106993846205060452603936802) (lf 3522851)) (node (node (lf 8412490009117514285188) (lf 131956697071716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125358017388676) (lf 68727060930637) (lf 3391829))) (node (node (node (lf 368657) (lf 11275378728) (lf 368657) (lf 368657)) (lf 7449600047) (lf 62128917192781) (lf 141303419314353)) (node (node (lf 2080579607) (lf 12080021521) (lf 2080579607) (lf 2080579607)) (lf 31339638497305) (lf 138553297830044) (lf 141303956250849)) (node (node (lf 12819095707) (lf 139650057355316) (lf 12819095707) (lf 12819095707)) (lf 11732696719070832476190) (lf 56631493189671) (lf 3178801)) (node (node (lf 95668720124038) (lf 138555109113976) (lf 95668720124038) (lf 95668720124038)) (lf 4899512329) (lf 132507057823949) (lf 3490145))) (node (node (node (lf 253969) (lf 1089638) (lf 253969) (lf 253969)) (lf 11216124826914795126800) (lf 8855446076609906966672) (lf 16712007864)) (node (node (lf 828750302635278484) (lf 15704342545) (lf 828750302635278484) (lf 828750302635278484)) (lf 34638710399003) (lf 17114587295) (lf 3482023)) (node (node (lf 1335331) (lf 13422608456) (lf 1335331) (lf 1335331)) (lf 17248542897) (lf 1117024664621449384) (lf 3391803)) (node (lf 1400875) (lf 1679437) (lf 62129856929839) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 15906480325) (lf 140203773485231)) (node (node (lf 1187857) (lf 12482723847) (lf 1187857) (lf 1187857)) (lf 11363464596172608782372) (lf 52233044189259) (lf 210015244501054)) (node (node (lf 4093911069) (lf 131951596797976) (lf 4093911069) (lf 4093911069)) (lf 68723570810909) (lf 9445746397716005126304) (lf 3195157)) (node (node (lf 55528894341157) (lf 16643981402) (lf 55528894341157) (lf 55528894341157)) (lf 6644392003) (lf 62129722712165) (lf 3227975))) (node (node (node (lf 1122439) (lf 3441023) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 16040730831) (lf 132507192107217)) (node (node (lf 29138736029715) (lf 16107044871) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973103820838) (lf 68725718605853) (lf 141304358969585)) (node (node (lf 1302559) (lf 139649252048936) (lf 1302559) (lf 1302559)) (lf 16980091037) (lf 1603340847750594596) (lf 3309861)) (node (node (lf 2751782947) (lf 15704342630) (lf 2751782947) (lf 2751782947)) (lf 56630151028807) (lf 110016382146554406048989228) (lf 3342681))) (node (node (node (lf 630829) (lf 12483338298) (lf 630829) (lf 630829)) (lf 11745452199) (lf 114912858317001) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 13422362641) (lf 1253401) (lf 1253401)) (lf 12416622761) (lf 53332690034719) (lf 9482770506747171700960)) (node (node (lf 8191210140627843104918) (lf 123157785346106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325167) (lf 1612349146650951718) (lf 3326257)) (node (lf 10920724719606218145828) (lf 936859236700815496) (lf 139104127590605) (lf 3391845))) (node (node (node (lf 385031) (lf 16107217008) (lf 385031) (lf 385031)) (lf 11879686313) (lf 1531274456545656852) (lf 208915598770268)) (node (node (lf 1269787) (lf 16643981329) (lf 1269787) (lf 1269787)) (lf 11584834534455804051498) (lf 53332690051105) (lf 3211529)) (node (node (lf 6644080675) (lf 138551887888456) (lf 6644080675) (lf 6644080675)) (lf 17248526521) (lf 61030211084363) (lf 3195197)) (node (lf 10994520702001000833058) (lf 7315497035) (lf 69826572574799) (lf 3342703)))) (node (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (lf 7315234853) (lf 5436465223) (lf 1144046262788145326)) (node (node (lf 663569) (lf 688135) (lf 663569) (lf 663569)) (lf 11363464596172608667668) (lf 1558297154291458074) (lf 141304358887615)) (node (node (lf 6241624093) (lf 98967321215016) (lf 6241624093) (lf 6241624093)) (lf 12685107373) (lf 7181475939) (lf 3424537)) (node (node (lf 99517145063587) (lf 15033221216) (lf 99517145063587) (lf 99517145063587)) (lf 55530505183301) (lf 68726792478821) (lf 3244363))) (node (node (node (lf 40134926082057) (lf 1089543) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 14966972615) (lf 141303419363505)) (node (node (lf 46732801155093) (lf 16912449543) (lf 46732801155093) (lf 46732801155093)) (lf 1396149972701069334) (lf 68725718556749) (lf 17249067249)) (node (node (lf 6375596059) (lf 12080332852) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 128108474179749) (lf 3424553)) (node (node (lf 6912548903) (lf 17046683750) (lf 6912548903) (lf 6912548903)) (lf 1646665) (lf 132507057873101) (lf 3490139))) (node (node (node (lf 1679505) (lf 1089620) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 132505178595529) (lf 811059)) (node (node (lf 3825410069) (lf 737297) (lf 3825410069) (lf 3825410069)) (lf 136901614280873) (lf 69825364451359) (lf 3219847)) (node (node (lf 10625756950164884652048) (lf 131953878499386) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1144019321196232862) (lf 132506789388457) (lf 3473717)) (node (lf 10920724719606218129416) (lf 1044949476249731208) (lf 8855504637150434525356) (lf 3359079))) (node (node (node (lf 647215) (lf 16912523388) (lf 647215) (lf 647215)) (lf 434227) (lf 6510256201) (lf 141304224653533)) (node (node (lf 50031738740763) (lf 17046683665) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637226) (lf 6510321697) (lf 3244301)) (node (node (lf 87650737709102135901454371) (lf 15301640276) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12416589985) (lf 61030076801067) (lf 3211583)) (node (lf 129205167038635) (lf 6241755205) (lf 61030076833839) (lf 3457393)))) (node (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 6375989323) (lf 1657386792662171728)) (node (node (lf 1712273) (lf 15033171975) (lf 1712273) (lf 1712273)) (lf 101167217803412) (lf 1810525) (lf 140754603065534)) (node (node (lf 12684861595) (lf 11275026472) (lf 12684861595) (lf 12684861595)) (lf 103916399665309) (lf 6913024067) (lf 3375389)) (node (node (lf 125905692598437) (lf 138553498501216) (lf 125905692598437) (lf 125905692598437)) (lf 97926681079912863791333380) (lf 68726792478765) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 1187973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243499) (lf 1712209) (lf 141303419347153)) (node (node (lf 85772108734596) (lf 10200743953) (lf 85772108734596) (lf 85772108734596)) (lf 8120639541) (lf 139103322218653) (lf 17249050873)) (node (node (lf 10805829787) (lf 128654940913716) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 1062977070777794724) (lf 3195179)) (node (node (lf 88859811084653856798556166) (lf 139653681234026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 44535120453641) (lf 130307900350637) (lf 3318163))) (node (node (node (lf 1417373) (lf 15033475168) (lf 1417373) (lf 1417373)) (lf 26941189365801) (lf 132506252353741) (lf 141303956185273)) (node (node (lf 88520954929289) (lf 15301640209) (lf 88520954929289) (lf 88520954929289)) (lf 16711622809) (lf 15101321375) (lf 3326211)) (node (node (lf 10805813401) (lf 13422461000) (lf 10805813401) (lf 10805813401)) (lf 17248542909) (lf 136905372803273) (lf 3424567)) (node (lf 8560081976655523119240) (lf 58829979607107) (lf 1957999) (lf 3539303))) (node (node (node (lf 1695889) (lf 1187847) (lf 1695889) (lf 1695889)) (lf 483379) (lf 5704851481) (lf 140754468700348)) (node (node (lf 102815008792731) (lf 102264782405656) (lf 102815008792731) (lf 102815008792731)) (lf 104466155389082) (lf 123710025212065) (lf 3162383)) (node (node (lf 93469629776035) (lf 16643981396) (lf 93469629776035) (lf 93469629776035)) (lf 1153025970829459632) (lf 13355938164705535279146) (lf 3547567)) (node (lf 129205167022243) (lf 14027432139) (lf 69826438291503) (lf 3424627))))) (node (node (node (node (node (lf 286739) (lf 3375481) (lf 286739) (lf 286739)) (lf 3020251173) (lf 14832771277) (lf 140203907735759)) (node (node (lf 1695903) (lf 11275395112) (lf 1695903) (lf 1695903)) (lf 33538661834789) (lf 8120770585) (lf 69826438225983)) (node (node (lf 4093878299) (lf 125354526933016) (lf 4093878299) (lf 4093878299)) (lf 68723570860077) (lf 1153045214564942032) (lf 3326223)) (node (node (lf 29140078370853) (lf 835674) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 129758144315562) (lf 3342661))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (lf 15906250925) (lf 14027448523) (lf 1657386792527724592)) (node (node (lf 3422773267) (lf 1106022) (lf 3422773267) (lf 3422773267)) (lf 3825524759) (lf 68725718605909) (lf 141304359002353)) (node (node (lf 12684861589) (lf 131952670539816) (lf 12684861589) (lf 12684861589)) (lf 12685058205) (lf 1876069) (lf 3178789)) (node (node (lf 8412526040113556504708) (lf 136354743648356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1026932878649892996) (lf 68727060930605) (lf 3424597))) (node (node (node (lf 630801) (lf 12080021509) (lf 630801) (lf 630801)) (lf 11879702699) (lf 62128917192777) (lf 132506789224625)) (node (node (lf 10256524826167014998022) (lf 12080783412) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 66524279119913) (lf 1826911) (lf 17249018097)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 1612349146651181126) (lf 3211569)) (node (node (lf 1384489) (lf 139654620758136) (lf 1384489) (lf 1384489)) (lf 128106595147973) (lf 132507057823917) (lf 3514795))) (node (node (node (lf 385041) (lf 15704342533) (lf 385041) (lf 385041)) (lf 11216124826914660876304) (lf 6241820741) (lf 140754200363192)) (node (node (lf 828746454143238280) (lf 15704662122) (lf 828746454143238280) (lf 828746454143238280)) (lf 33539064487979) (lf 1144037465621381278) (lf 3547567)) (node (node (lf 2617548835) (lf 128656283091016) (lf 2617548835) (lf 2617548835)) (lf 17248542881) (lf 1080992018976014504) (lf 3440955)) (node (lf 58827831877675) (lf 5436448843) (lf 69826572574823) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 15906611405) (lf 1144046262788374734)) (node (node (lf 139273) (lf 12483354682) (lf 139273) (lf 139273)) (lf 11363464596172608782356) (lf 52233044189211) (lf 1720444884026638398)) (node (node (lf 6241394717) (lf 136349643374616) (lf 6241394717) (lf 6241394717)) (lf 11658617006051033448476) (lf 1153045214564843680) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 16912449626) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1613893) (lf 68727060930667) (lf 3342663))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 13893198023) (lf 132507192107185)) (node (node (lf 46730922074131) (lf 16107233392) (lf 46730922074131) (lf 46730922074131)) (lf 1396149973103820822) (lf 68725987057749) (lf 141304358969569)) (node (node (lf 2214846491) (lf 102266661453876) (lf 2214846491) (lf 2214846491)) (lf 139100905971885) (lf 1603336999258325028) (lf 3227943)) (node (node (lf 56627600613411) (lf 16107044966) (lf 56627600613411) (lf 56627600613411)) (lf 12027628456416746422278) (lf 110016824881924623630434348) (lf 3359067))) (node (node (node (lf 9887797121271134814212) (lf 13422362629) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 123709085573325) (lf 9445818464107209818288)) (node (node (lf 13745439023113) (lf 13422960712) (lf 13745439023113) (lf 13745439023113)) (lf 12416622745) (lf 69825498701903) (lf 3162371)) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (lf 17114325151) (lf 13208364209366475784230) (lf 3375413)) (node (lf 10920688686960707141640) (lf 8560226109437932765320) (lf 139104127590573) (lf 3424613))) (node (node (node (lf 647175) (lf 16643981317) (lf 647175) (lf 647175)) (lf 16174686381) (lf 1827015) (lf 208915598770236)) (node (node (lf 50029859676187) (lf 16644186232) (lf 50029859676187) (lf 50029859676187)) (lf 11584834534455804051482) (lf 6510338129) (lf 3227913)) (node (node (lf 2886000675) (lf 139651399532616) (lf 2886000675) (lf 2886000675)) (lf 12685025441) (lf 61030211084331) (lf 3277117)) (node (lf 10994736874783114616866) (lf 5436448837) (lf 69826572574767) (lf 3375473)))) (node (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (lf 7315365933) (lf 6376005711) (lf 1144045712696787118)) (node (node (lf 1187977) (lf 1106004) (lf 1187977) (lf 1187977)) (lf 103916265447573) (lf 12765570287955624935450) (lf 141304358756543)) (node (node (lf 85837127663781805736280084) (lf 102265856147496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107357) (lf 6778806339) (lf 3162395)) (node (node (lf 125905424130211) (lf 128657893703776) (lf 125905424130211) (lf 125905424130211)) (lf 55531042054213) (lf 59930565189709) (lf 3293515))) (node (node (node (lf 79791760533807327459983364) (lf 1106053) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 16040714439) (lf 132507191877809)) (node (node (lf 46732801187861) (lf 16912539772) (lf 46732801187861) (lf 46732801187861)) (lf 1515577) (lf 68725718556701) (lf 17249067233)) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (lf 4228341807) (lf 130307497435301) (lf 3457321)) (node (node (lf 56628003266595) (lf 131957099724906) (lf 56628003266595) (lf 56628003266595)) (lf 44535120453701) (lf 132507057873069) (lf 3195229))) (node (node (node (lf 1286277) (lf 737285) (lf 1286277) (lf 1286277)) (lf 16040583343) (lf 132506252353743) (lf 24831082546)) (node (node (lf 84626873552489231146975240) (lf 1187930) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136901614280857) (lf 12913153249393756454942) (lf 3227907)) (node (node (lf 10805829785) (lf 136351925076026) (lf 10805829785) (lf 10805829785)) (lf 12819341497) (lf 136904835899593) (lf 3522869)) (node (lf 128105521160359) (lf 1663051) (lf 9298240007368015970476) (lf 3408231))) (node (node (node (lf 9961593105864873607174) (lf 17046683653) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 8120967253) (lf 139104127525053)) (node (node (lf 50031738707987) (lf 17046839422) (lf 50031738707987) (lf 50031738707987)) (lf 104466222637210) (lf 12986944728738600452128) (lf 3260685)) (node (node (lf 11208532131) (lf 835668) (lf 11208532131) (lf 11208532131)) (lf 17248493745) (lf 58830516477995) (lf 3277119)) (node (lf 102816082649251) (lf 7315497029) (lf 69826438324303) (lf 3482023)))) (node (node (node (node (lf 1220741) (lf 3441021) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 7449731147) (lf 1657386792662171696)) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (lf 103366241058964) (lf 53332555817045) (lf 140754602934462)) (node (node (lf 14832345243) (lf 123156577386536) (lf 14832345243) (lf 14832345243)) (lf 139100906021045) (lf 6913024035) (lf 3211553)) (node (node (lf 125906229469349) (lf 139653010145376) (lf 125906229469349) (lf 125906229469349)) (lf 125907840344261) (lf 68727060930661) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 10200743941) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468971) (lf 62127843434569) (lf 141303419347121)) (node (node (lf 98966516703364) (lf 10201735192) (lf 98966516703364) (lf 98966516703364)) (lf 3825541145) (lf 138553499295948) (lf 141304224686305)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 69823216705567) (lf 127558718357668) (lf 3244331)) (node (node (lf 96218610196643) (lf 136355548954736) (lf 96218610196643) (lf 96218610196643)) (lf 4899528713) (lf 139104127639757) (lf 3342687))) (node (node (node (lf 1679517) (lf 15301640197) (lf 1679517) (lf 1679517)) (lf 62125695688745) (lf 132506252353737) (lf 17181909224)) (node (node (lf 88520954912905) (lf 15302008932) (lf 88520954912905) (lf 88520954912905)) (lf 136901614182553) (lf 140202833862863) (lf 3350935)) (node (node (lf 15100813469) (lf 13422510152) (lf 15100813469) (lf 15100813469)) (lf 12819308705) (lf 136905372803241) (lf 3473719)) (node (lf 8560118005452542083208) (lf 12175256455500821782594) (lf 62129856929895) (lf 3359083))) (node (node (node (lf 1302663) (lf 1187975) (lf 1302663) (lf 1302663)) (lf 417827) (lf 8120868889) (lf 1153060608667254972)) (node (node (lf 10604478619) (lf 109961363914776) (lf 10604478619) (lf 10604478619)) (lf 1548349) (lf 141302345490641) (lf 3211535)) (node (node (lf 1351717) (lf 16912449620) (lf 1351717) (lf 1351717)) (lf 1153025970829459616) (lf 13355938164155175485482) (lf 3178821)) (node (lf 837765199746654370) (lf 13758980293) (lf 110620845065368920025317422) (lf 3473779))))) (node (node (node (node (node (lf 548883) (lf 3408249) (lf 548883) (lf 548883)) (lf 4094009387) (lf 15906513101) (lf 140203907735727)) (node (node (lf 1695919) (lf 12080021511) (lf 1695919) (lf 1695919)) (lf 33538930286629) (lf 1549291054011318296) (lf 210015244632158)) (node (node (lf 6241361947) (lf 10201382936) (lf 6241361947) (lf 6241361947)) (lf 68723570860061) (lf 1013431976714698912) (lf 3391763)) (node (node (lf 55528357437477) (lf 15704342618) (lf 55528357437477) (lf 55528357437477)) (lf 5033730115) (lf 130857655943338) (lf 3162439))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 12684992677) (lf 14027448519) (lf 132507192107241)) (node (node (lf 10109040946669330530323) (lf 15704342535) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 4228276263) (lf 51133398294557) (lf 141304359002337)) (node (node (lf 14832345237) (lf 136350717116456) (lf 14832345237) (lf 14832345237)) (lf 16980091061) (lf 59930162520101) (lf 3195173)) (node (node (lf 8412526040113757855876) (lf 138553766936676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1630279) (lf 68726792429645) (lf 3473749))) (node (node (node (lf 368669) (lf 12080685108) (lf 368669) (lf 368669)) (lf 12819243183) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (node (lf 10671562903) (lf 12482723857) (lf 10671562903) (lf 10671562903)) (lf 66524279119897) (lf 53332690034767) (lf 17249018081)) (node (node (lf 12819095703) (lf 12482936890) (lf 12819095703) (lf 12819095703)) (lf 12819325087) (lf 1612349146651181094) (lf 3244337)) (node (node (lf 26940786663461) (lf 139654889193596) (lf 26940786663461) (lf 26940786663461)) (lf 128107132035269) (lf 139104396091597) (lf 3195235))) (node (node (node (lf 647185) (lf 15704563818) (lf 647185) (lf 647185)) (lf 11879702697) (lf 6241820693) (lf 140754200363192)) (node (node (lf 828750302635278472) (lf 16107044881) (lf 828750302635278472) (lf 828750302635278472)) (lf 33539064487963) (lf 1843297) (lf 3383707)) (node (node (lf 2885984291) (lf 131954818023496) (lf 2885984291) (lf 2885984291)) (lf 12685090993) (lf 1117024664621220008) (lf 3522875)) (node (lf 58827831894059) (lf 5167996997) (lf 62129856897103) (lf 3342701)))) (node (node (node (node (lf 10872733828) (lf 3506553) (lf 10872733828) (lf 10872733828)) (lf 7315267629) (lf 1695823) (lf 1144046262788374702)) (node (node (lf 270353) (lf 13422362631) (lf 270353) (lf 270353)) (lf 11363446580124630417428) (lf 52232909840411) (lf 1720444884026638398)) (node (node (lf 4093878293) (lf 138548666662936) (lf 4093878293) (lf 4093878293)) (lf 11658900734477227884572) (lf 1153045214430625952) (lf 3211543)) (node (node (lf 88255274378863047984037892) (lf 17046683738) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 42336097181763) (lf 62129722712141) (lf 3162443))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 14966972619) (lf 132507192074449)) (node (node (lf 46732801122323) (lf 16643981319) (lf 46732801122323) (lf 46732801122323)) (lf 1396146674166186006) (lf 68725987057741) (lf 17249067257)) (node (node (lf 2080595991) (lf 109963242962996) (lf 2080595991) (lf 2080595991)) (lf 139100905971869) (lf 1603340847750348836) (lf 3375401)) (node (node (lf 3154452519) (lf 16643981414) (lf 3154452519) (lf 3154452519)) (lf 13893181639) (lf 132507057873125) (lf 3391835))) (node (node (node (lf 1286289) (lf 13422862408) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 132505178595533) (lf 9445818464106941382832)) (node (node (lf 1677910037) (lf 688145) (lf 1677910037) (lf 1677910037)) (lf 16711622837) (lf 69825498701855) (lf 3187075)) (node (node (lf 53328528793629) (lf 12483084346) (lf 53328528793629) (lf 53328528793629)) (lf 140200551866543) (lf 136905372803301) (lf 3391797)) (node (lf 10920724715757726105608) (lf 1044945627757707400) (lf 9298240007368016167116) (lf 3457381))) (node (node (node (lf 385055) (lf 16644087928) (lf 385055) (lf 385055)) (lf 16174686377) (lf 14966907031) (lf 208915598639164)) (node (node (lf 50029725442067) (lf 16912449553) (lf 50029725442067) (lf 50029725442067)) (lf 11584825526706189451290) (lf 6510338081) (lf 3178765)) (node (node (lf 3422871587) (lf 737364) (lf 3422871587) (lf 3422871587)) (lf 17248526513) (lf 59930565173323) (lf 3309885)) (node (lf 129204361732267) (lf 6241787981) (lf 69826438324327) (lf 3408241)))) (node (node (node (node (lf 303109) (lf 3375485) (lf 303109) (lf 303109)) (lf 90673421238059478307651620) (lf 7449747535) (lf 1974385)) (node (node (lf 1319057) (lf 737287) (lf 1319057) (lf 1319057)) (lf 103366442524836) (lf 1558296054712582170) (lf 140203773386943)) (node (node (lf 10805813403) (lf 109962437656616) (lf 10805813403) (lf 10805813403)) (lf 16980091067) (lf 6778806307) (lf 3195163)) (node (node (lf 99517413499043) (lf 131956428636256) (lf 99517413499043) (lf 99517413499043)) (lf 55531042086981) (lf 59930565189677) (lf 3342667))) (node (node (node (lf 79791760605864921497911300) (lf 1187845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 16040845519) (lf 141303419347177)) (node (node (lf 83418980732527781374738436) (lf 17046683655) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3825639465) (lf 105180088500219139439820828) (lf 141304224751857)) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (lf 4228341791) (lf 129757943210180) (lf 3522857)) (node (node (lf 6912532515) (lf 136355146301546) (lf 6912532515) (lf 6912532515)) (lf 4899528773) (lf 139104127639781) (lf 3277149))) (node (node (node (lf 1417349) (lf 1089626) (lf 1417349) (lf 1417349)) (lf 8781505959783715651750) (lf 123709085556937) (lf 2039929)) (node (node (lf 88520954929301) (lf 15033171985) (lf 88520954929301) (lf 88520954929301)) (lf 12416524441) (lf 15101321423) (lf 3260675)) (node (node (lf 123705863954585) (lf 138550948364346) (lf 123705863954585) (lf 123705863954585)) (lf 12819341489) (lf 136904835899561) (lf 3359031)) (node (lf 6789194545579406164104) (lf 58829979623499) (lf 9298226494919463764140) (lf 3424615))) (node (node (node (lf 1302673) (lf 17046741118) (lf 1302673) (lf 1302673)) (lf 3557187619) (lf 6510256153) (lf 140754468831452)) (node (node (lf 10404224882845128286226) (lf 92369177608216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844155546) (lf 123710025212113) (lf 3293453)) (node (node (lf 11476967587) (lf 15704342612) (lf 11476967587) (lf 11476967587)) (lf 17248428193) (lf 13355938164705535475786) (lf 3309887)) (node (lf 129204361715875) (lf 7315628109) (lf 69826438324271) (lf 3359091)))) (node (node (node (node (lf 1351813) (lf 3473789) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 6375989319) (lf 13577312605488510795824)) (node (node (lf 1812111379) (lf 15301640199) (lf 1812111379) (lf 1812111379)) (lf 846777897163456660) (lf 68725987057755) (lf 1153061708313116862)) (node (node (lf 10805813397) (lf 125355600674856) (lf 10805813397) (lf 10805813397)) (lf 139100906021037) (lf 7181459523) (lf 3277089)) (node (node (lf 125906229502117) (lf 15301656676) (lf 125906229502117) (lf 125906229502117)) (lf 112163609419908) (lf 62129722662989) (lf 3342673))) (node (node (node (lf 7379454313395251101828) (lf 10201636888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228243495) (lf 62128917192783) (lf 132507057660081)) (node (node (lf 1237015) (lf 11274616849) (lf 1237015) (lf 1237015)) (lf 8120639529) (lf 123160135041180) (lf 17249050865)) (node (node (lf 14966595743) (lf 136351522422836) (lf 14966595743) (lf 14966595743)) (lf 8523341871) (lf 129757741613220) (lf 3309867)) (node (node (lf 92370185240710) (lf 138554572243056) (lf 92370185240710) (lf 92370185240710)) (lf 5436416069) (lf 139104127639725) (lf 3375457))) (node (node (node (lf 1679533) (lf 15301910628) (lf 1679533) (lf 1679533)) (lf 62125695672361) (lf 8265082710607389065360) (lf 140754200363192)) (node (node (lf 6789122479188201341064) (lf 835601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424494424216) (lf 140202833862815) (lf 3416479)) (node (node (lf 15100813465) (lf 123158724870216) (lf 15100813465) (lf 15100813465)) (lf 17248542905) (lf 132506789159081) (lf 3522871)) (node (lf 8560118009301034123400) (lf 12175328513094859710530) (lf 69826572574827) (lf 3391851))) (node (node (node (lf 1433735) (lf 10200743943) (lf 1433735) (lf 1433735)) (lf 417811) (lf 8120967241) (lf 139104060407996)) (node (node (lf 12483526811) (lf 10201235480) (lf 12483526811) (lf 12483526811)) (lf 33539064504365) (lf 123710025113761) (lf 3244303)) (node (node (lf 29139809902627) (lf 17046683732) (lf 29139809902627) (lf 29139809902627)) (lf 1153025970829394080) (lf 130857723322570) (lf 3195205)) (node (lf 1053937981860438178) (lf 14832738507) (lf 140203907735787) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p2462268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f25abc053009e130a595cb2b05561fe440d875896ab09cc57a4b53831229425a8c3550cc12d3e2ed854494f329e41564b4d8bbe1a1a5a5c2d30cbd2d26507852a96472c8c3434b478a2614aa352c6a50cf12d163528676968720943738b418f9214aa59fc5ef0a892cf64e68b2c838f071c30e49cd939a1f3259dc4450c352ce62228624966f17bc2a34b35872614a2599c4ad0cd52cc60d98548965f144c2ca83970a512cb62c9866c965709ec32a4b298a2627ee2c585288da3205436846d38da60e444fd49f393e601d2593c0b105192c960d485468ddf1bbc02649cf939e2022591c5ef11c12c861ca8528963f1a244f3c33305e51b3e36789e6963b164c3354b1b81660a3258cc395162f14a458ac9cf0f992c4e0f281e90926124407880f507b60f5c4f2478f90261e3a588c3fd07452c3e28889ae961b19bc40b86e7104a275a56bc45b15ad29b61958a6c960f2c1c585c4b90b9619da583ca85160d2c260ae84bb0a112c1e33b8679097629b2582c6990d3a0d3450b4b03881a018425d85d6960310241cf4aff88120e8a028c05100a6026c2eb865095fb13244c54afb827a051c1bf4af98ce22bde40b8af58dce1fdc32a4af38c0a114c3274af185ae2bbe0af80e695db0c9c14c4aeb901a1962573c15f14e12ad6091840d15692b9612981de959319441248646957f06f40ee46df8dbe1d3a550c22700c11b7e36f8a4f900e1962371c2d50cc10a8e43686e3054628c615a8660907b19ac3e7ca5b102d0a8e43686e3056a198c36288690d5e21d4363885905461f3c55f884c8f9f1f3c56488608f9f155454846e390da293c550884501a220f400b801514622184139828f0e9e1d4c36f86e30e621f3c3338ad910ba155c57288409463005c00a82dd108209cc147874f0dbe1cc400b80131461293e4368ae7149d2ba641387c895cf034416d883c95cb005c00981b3039d28c651881ce9543034441e82d50cc2293e36388590cc62144239884d1542293a571ca2b0f912afe2398850949f15545278abe959317943e786890dc620b2527c861149e21723bac7010fd21dd2559c43b0a151dae40a876a956316bc29c4417882a105a555c2cb14e11c1618882968dbb01d436e8704953b0c0c1764a9190c22b6442e4a4f95922b62068c0d1153a21b239bc5c300c11b96193867a85531b9439b40d181a22ac455e884504e62aac1548a910e621b7c3a78a4e955703445588aab15652ac6558885095c317e4343473390161cca56fca5b0f912b76569866e95b71d5c373872f039d2b6600c801714a12b5e2e1865095ab171c55a4ad3939a1d42568c5e5159f14442a24acd8a221522565c5110bca151a564cab70e612b1e3438a5b0f7d2b1612880889587153c32e4417882e1a1a560c769061d2a4600b80130cc20b645484abf802e004c2b08a90957b0b3c3304a6b94d6196255dc81b0e9d2ae65528686949f005c00a8a4f0cc12aae54e8aab10d92ade40d87ca956b17240304ab3802e004c33082cf05b221144208273039e0aac4f0872e956311f423b8ab094bf19642f28a5e95632164363886c955f156c32e4aad8bde1532555c65d1542213423d885095531b84404471590261c52553c689154b20943738aa3900a1962550c8610ac206cc4204a9f8dc2202432c4a678ac2299a54ec47d10a12a6e34584230d112a6627080888e2f205438b4a978b3a289254ac26f07012a4e18e82f49523073c4204a8f904a1b9c3f6861c951b281c2a44a8b833a156429c4a89901a281c2a347358dc61cd2543c6550e9a209c3fb4a858b9a0182541c2d90cbd2a0640d881894ff1b1c32e4a7d8e9e1b7c39881ce94f70b3c32f4a7993c21d3253bc34913b129d636f87d494e713243454a7184de0e0a3aac6e50ea929be2e0865094db0ca40304a6b900e206c3a7828e94d31aec33047a390361e8a533c2d30cc52996288828f0a5a298e4ff875294c30b2c0ce81d894bf1a2452ec80514b7209c4124a599456201252bc80910161fc252ac49f0cdd294e1d5854494a31444296472d90061cb2527c2cf051e2112526c2eb0ec31b9c3b04a4b8d5219da524c275148f005c00a828e948b16dc33c4a43901620aa520c2cf0d8a197a51fc4db0a191e2e401878a947b146432a4a3b8d6a13642864a0d941a1d3a51cc327070528de361865c946b1aa4519c3270cf128c60d98860945f09d4181828a945b1d34515c8270fa528a62048060944f0e542964a258a2214aa511c5a30b4a0132509c3ff1425288611881ea943f14f429c840b0b8a018250ec53d0a72102c1cf4a17886a285a50dc1fb0b0d2866289858b0af11f7641387dc942f09540444a15904e1cba509c4010ced28461a8834f0111283e3e58a0d9036201a505c2ab0a8e28263ae8a078fea1f62502c35109c61a82501c0a9051d280629489ff8dc61f3a4fec1b3055527ee368800893f30c844ed49f78b02161c115840100c127d63058609011127ce37e89f1809a27be36986f093db17744c949eb8bba151a4f4c6cf015e279e366800893cb002402686cd10261bba4f1c2ab100a2786413875693bf01d422389dd8df6204c3cd49db8b7e16f403049d986220bd24ebc3390d1127560db81b913a7002403a86d1102a1bf24e8c6fd00e9273e33589cd8dc220724e5c6550cb21fdc413880493930f441e7840308c5) (ReplayFast.packedGroup 6 0x202c415880d0fea1f64403881b0ff214442f28acb0f0f1a241538654890f22544298039090e25e4137855f03c2077c0ba800e8c6f17943c38c090d121a1c32c82a109da2dfa243c97317be2fc4243897d062e00e4063889510a60bcc17a800f03f605e40bb80fd03ba18dc0ad80e8890f25fc2f2861701960ecc4678851112619a42ce86cb0f0e139c3448687090e25bc1a0833f0f56134436e4bdf97e225ec44a88d117be1a6c34e84d909c225c4508896f0492181c1bd897906220c5c498897d0576127c4e74bdf97e225ec28883b30d661aa44bc897d0b3a301447f82c10cb2201c406881b0fea1f2c3f987d90a5605f460385db0c3a151c12c823303522f7c0ec4c07912a28140644c058d6625e40638039180a301a604c511100e203440d87f50f961fcc3ec852b0c3a151c0be8c08980f1acc4bc86a912fa167435a89710a22301c295817d0e0a24c415d8659101a1fd43f987d90c3a151c604c2590352075a603c59d0f961f3440d880b0fde207430d84f10cd5301644a88d110a6176c2ee86a112ee138404481f90e6d300e15d89308f0f1794288882b105a300c40587f50efa1f343eb87f3102614a4568861b0f0e0e1420983ac98071794288882b105a202c3fa87cd0fae1fcc2948ad10c360fb41c28398980304ec08b816097ff0e740304bfd80722bba5fdc03915e12fe6382893097ef10ec1e5465f8aba197a5fac5570cbd2fce17e866c96ff2b2c30d87d396fe1f4a332c5610cc92fc62b0866297df156429b4bed8d9211743274beb91a2214c1c083790d7e0bf418a831312fa19b4030858908b2192a5f4c61d17cf19b45f2ca810fdd2f8e1ce85368e6f0bec179811b13ed174615a82bb12620c441bc45c58b8a1cda2e7c5cf00be174231bc1270cfe19ec31b8bd697bf1aa44be86b312f2176c4ad88cf11262f7c48c855912ea25cc288859d0a5614a42a2861b0c3a0e14209820b04c20eb43a18be190261e1a5efc1b312e92f76295852f0a2a0e625edc5e512e92f6613d833905d92f5e02e805b0ba52e0e5c189d6941b28341454bd5897212ec0304bd3888a17742c6861a94b3196452c854897a30a6c14b81250175287650e80210a792f3e23989469793206c3fc8654968b065429c4ac5805e2b12313c607069e1a6a1abc6ab155e0d5c3528b450cba189c34c869b09b21384271834b17912e6e4a2847312950d5e1ab86070c0a2d145cd84d909c62f260448891113a11cc44a4b9b8d562e6a1abc6ab168a1a6c34c84e109c60d5a5a8c3951403280432a435786960ca41958357011220d456a80610cee10143264b458d562e945a28bc916a21a6a5e6c2b714c52d465d28b510cf52f263558bc897970c5c33d4bc98c4e1972508c08914222f1e271869c94c706245318b22978b144428989aa8df7204c37d4a0194021ff2531ca6305152b8e2a28ae30a512f0e13a828a978328241554bbf8d461a625dec6ab0cb92eee2c4866a8dcf1b9c2a247a590161e925dcc80b0f991c4e4058712972b2e544164bb78d5e19825dac6c515792ece2ce86e715a12ec628c85ef16b51d7e3bd875e975f20ac3444bad8a2216745904bab890623625d4c2d706f12e9e23a88d0974b13e404d8097009e014c25f84c30d8214325d1c09b0132176c2f7864d0b6223925d0c5110bca290e32a868714861fea5cfc82d0c462e763fa87f2973719841aa869c9733162c5a34a398132025c1678a38972f154432846ff8dfe01d25cac7f50fb215125c9c5c10d492e462ed864c8f871f143e14b8f8b1a19aa5c6c3030cdd2e2e2ae865c8dcf1f4c37388170cd5285647285ff0c991fde32a81cf142a1fda4e7c6590b3a273a5c4cb750cdd2cc62888b30970f28ac40b4b858bca1a1c5c1c61b170320945bfc8270fd92df63e7866e96f719ac5bcc7cf0d0d2dde4e7865896eb2a7c40e4b6d95021f025b2c5dd0a3215125abc5890cf12c8e0c48a2495d32ba43ab4a6f871a0f2a27cc053009e13e426c84be89f32d5c46884c509f223645b288e914de2c8c23a88ed0ab611cc4664b238b62026c04c86510d6e2dca537c8e511ea2c8c04d8099104a1b9c3e4847511da1adc5b688dd0a9e29ba5b6c5690136026403d80790a2619742ad88cd0c2a0e545b6864c96cb2d5c27c8b6511b12dce23a88ec8dc31f5c370882b0d0d2d76373882516ba1a1a5b2c8f511a213145b24b6d8b1214a25b2c8e10bca1a1c41586e10fae11cc4668b6d08ea23b45b2866296db11cc5b688cc96e30b545b7c47711792db615a85e50d0e20ac37087d7104a1b9c402865911da2d9435d865c96d702cc1474b658aaa158446e88c10a222d6e0d9854689f323d446884f916b623b4330865d157a23145b58b6d11820b742b08b6511792db647088dd0a2206245b688e90ab623345138b550f912db647088dd0a2217941398a75836619542a38a750ff12dae2aa88cd05b611ec45e4b6985562d9e415875b90161d6a5b2c47b11992d8e4158b6190161f5a5adc8f511aa13e45ab84c509362d6c462827316c2201437387ad0fee2094248865507aa2384288851911ba23942db86790afe0c5c2ed88c906721a3a5b0cb5b118a0aec32c4b5f8caa1fdc373874d0f920a3c234852c96bb17944704b5b89f22d5c47a8b5b098a026404b8aa30dce20943458333064e0dfa5adc099012e0ad451c4b5988fa)) (q (ReplayFast.packedGroup 6 0x7cc32581f908b2114c030808901f60bd260fc6b5180d307630e861b0cda110c185830913df098402689ef0e89306e40d87f918111e06401878093bb0fbc4ee4c19846a08cc1554c1792ea036c15a82d912f60b2c4988c158cb2201c609c81b0ff209cc6044c0d83f20bca604c5110ca92ffe2ed861c97d70dec5f581e08eff20543bf4b578b1216744be8ae5862e19e233ec31717aa19f23e5c58b12ed037e01c80de8f0f00e40734637893e19aa1b7cacb12e9036e4ba81c5112a233c428889311a2214c06d86370a4a15645ef8663126225ec13982bb06de1e1c4bf8659100e203440d87f510321d3c3f987ab06f60df412c826f04d625e42f2861d0c46162421d87cb11fe284433c897c94230aec32c880d0fea1f642f28a051012202c41587f3100e206c3a782730d120d0419f8c12940b06dc28e85468f97156401c815b17fe0f4a3d5c8d110a60bf418b831506260a2c5ab897c8f0f1a6c34e87cb09c200e4508826715c90dbe2ac866312f62f7c49882bb04e60ecc32c8807101a202440d87f510161d3c3f9882b0f0e23fc3d5825904de25e41b7897f0bca187431183f1180227764bf88cf11261b2c27386870d12105c2238139067e27721b7c26f12f20dbc44a88d110a61aa4502897d0b1a2a665f989768f5715645ef893104e6198c4bd82bb0cb2201c40d874f0f0e23fc404880b105620643d58c0b0cc6234454c897f0bca185c468885312fa1b2c34384c517fa0bf418a8371062619bc030849b08ae141a5fec37902b2057407e82f48f571564331897b17be24c415d8659100e206c3a7881904e6234442986a90d6a25f43d582fd062a0c4c1458b5780c205f41ce866d0a77162429d47758bce17a403a877506851e1e01c80e501ce02a41bb828f02fa078231bc89511a2214c4b9863711fe1e1c332897b05821f2c4bf8a030cb225e4403826f0abe206c1bd881905fa0c5c18a831312fa018422c866d0b121942501c8ff0582179432c8807101a206c3fa88190fe630444be831706f609645ab861c8f971a6c34e843709c61364508826706f60e0418a81608f0f18dc5f8897b0f0e280c4bf87cb17f930162f7868697fb302c47f49dd93ba01d23e5c8ff0582196440687f50fb21fcc403881b0f9625cc28885e5159606a45fe82590c3a16744be8c018d82301a5fec97311a207640be852b0b3a25f454cc3170d821eaa501c97b11fe0b0432c880d0fea1fcc403881b103225cc44a88d10d661aa44bc897d0b3a280c502c25904ce18742ed89c9940a2a64350478792f623fc1608659101a1fd43ec89730a22157c4bc89c912fe17943c38aca97e7003c5bfc1fb05e51e1e4bf897b11fe0b0432c8809101620ac403881b0ff21e1a4e4c55f12f225ec47f82c112e61aa435a897d139225c2501c6a912fa1ad44688bf30f570bd460083788e8f1314343463792e6036c1d9885300722ff4073897102aa1d1c3d5897d0cca25ec606889511a218dc4bf869d09c2272450882bb04ce24c4188837a8e8f00e4073889506ee0dc43a3855f03be07840ba81c304960bca3a3c03901ca039c08f8bf112f60ddc0aa8bfd12e2233c428897916fe25fc3a38a030cb11d1e2f2851107660714403880d1812206c3fa859f0b421f2c3f987d915962b440d481b9074e075c0be852d071a0e141cc83cb0f0210ec40186230e8e09825bfc0e702aa039408f86a912fa2724501c2bb126203f44ec49c9939e121e24f896e81b7071444a88cf10a2224c42980bf090e14942ac8bdf126209cc06d897f0cc625ec4e482bb0cb2201c4068809100a206c3fa880b104e1d3c3f9882b0eae0ab41578341067e06a40db8a0311fe2dfc4be8c0504b2304c13789789827179430e86230b4a105c03a86fd102a303e37887271446063c058828e980b0dec0ec8beb85fa05f41454a038ab200e40ee8195001d27262ac866312f62f7c4988273017e272447f82b90cb2201c402881b104e1d3c3ab82af03522fac44a8c0493932f7c49885590072198c4bd82bb0cb209cc40388051036209c3a78757055e06a40ef81dd06ee05f450180e881b7156444a88d113921a6c34e84e309b21384508826704a60dec1c081df062a036c0b049c997be24c41398559017e225435786b50d661aa44bd897d05761964403880d100a206c3fa88270e9e1fcc3ab82af035227245f58c058192050417a4beb85fa0dbc60249c992f2225446880c7007227240ef86a104b2176c4fa861d0b1a25da5efc19d0e092726270846f1391121e44a88d112e614445f8897b17be25fc2438c0f11fe0b0432c8807101a206c3fa88190fe62dfc4be8c1312f209bc2af8beb06f604f417e83150cda05842c4845d0ca1304e2f28c1096ff0c5c5bf837c9823167430e866d04b20bf41bd4c0f890e25cc5ef897f17e225ec1d98853018e00e43d5897d0c6e30364bc826f0abe0dec0f081df06220c4c0ba81a48f5700e444a88d110a60c5c1bd837d04ce09ac0ad808900c20ebc22583cb15fe102c33e46378bca2144449859d181218dc32c89710576057c498831106f9121e4b98bf112f62f7c24388ff0f56302e4bc86c9180f120c4b84beb8abe09bc32c8809101620ac40687f50fb2201c40d874f10322fac1bc85db05fa0c442a38689126206a41538c05851605f40ec4b7f827a03223d5c97b12fe23fc16086591012) (ReplayFast.packedGroup 6 0x841cf41a7803e069a0dfc02f037d070e01781c2874700841d143a580420e920d2c01f0349068e00f81a28343007c0d047cd80422c42366c5110a361474004818f0d9a204c392465f8d8a197a3c1c15f0a1d114e5c0868887db206c3fc8a3c81b71e0c4ba83ed01b622544688345068e0224229897108aa2e2c4bd87cd06ba135c28647cd9422225446880db068a0d1c044845504de0d244bf83330f9a280c5534a1185760b0449888ff0622057c5554a0391a2214c2ed85ef0c9a0dbc4bb47cd862a05741c1445388a60b6416b87cd12f520662d8867890130c5c2da838288a71e0c06d889511a20d141a380891012114a405c15b0705114e4bd84e708a520263c183ed0cbd1fce21b84290c9d1f5e324842b0ca11e0e4ba80db069225fc4bc85e507da0ccc3eb897b0f060ad4553478392ea036c1a4897f12f217943c147cd890623fa3c1c3330f0625cc2888b57175e202c3e688090a5619640be82bb17f11e0e06d834912fe0ccc3c188188faf0fb416c87d70cca256a3ebc3ed05b22fd44b98b570a22036c1a4897f0bca0ccc344882b105a202c3fa87cd0fae1fcc2948ad1104b0ed430d481992ea297c4bc43ed81b60fb44bd889511a20d141a3808910321b244b88453980225c44bd855f08a6120c1d788ff00720f4240cc97912ea036c1a4897f0bca0fb44bd8333103224c415d8aa69033036c1af889510a61c140c9800e87db25d406d835f069225fc19981c5119e214436286bb0d8e25e44be89710bca1a244158829105a202c40d87f50f9a1f5c40c87f31422179456585110b3a289456881b90c3614a43368211088a0fb23f1c7f50fc51f7e26285068fb300e40744783856a0aec5f3475190161d423a7c81b0fbd1bf64bb85ef12e905160a282f48def116c28545b58cf22ad433d436f8b6616d403040db8f0625ec06d895b17e60dba378c9db0cf119f60f982f286df0dbc3c1897b01b622544688853185225c433e897904de0dec1c082fd06220c5c18a831302be24c44be8061007a09cc15d865908b6201c406881b0fea20643a787d90cda0a2c5f5858902fa154c32681d712e625d42ed81a90a4e151a33ecc2912e21e0c4bd8c2d06de036c4ad88cf10a2224c4688853140624c415d8659100e2034404881b0fea202c40c874f0fe620ac5ed86f704b209ac311861d087a1624378867d12f91bc615d82730d120cfc1a080750dfa2054378882514451bde5ed878312f6280c49882bb0cb220343fa87d90fe6201c40d874f103209cc1b781c5119e21441bd82fd062e25f4608866d0dee28144ba4a03985225c43c1897b185a0dbc1888bdf06fa25cc0af8a0312e91bee37d807497b72f6c6164c2f843e07fa616c97f06de30a44b88c2b89b21a72614c78312f6036c600c47f12b50dbe3c1897b06de25e406d895b0d923002613c4b1184b0c2c3374c1f848609041554c0f86822ff6267868a86df1e0c4bd80db12b60dbc5f9c2d7183d2096185866f0ba30444146436f8f0625ec06d895b184a1e0c4bd81c5112a214c1b7858d0b3a25dc4b98bdf126209cc15d8659100e206c40c874f17e6167444a88cf10a2214c17e86f702c6003a1b7cc0f12fe185c3c186690d962f6c4bd85d104b218743f887ed1016209c3eb8809104a196434482bb054224c45ef836f12e517462e88bfc984b25f43608c008def1694337828b051a063c088872b0dee288a610c04d0def1eec37b45d185fa0dc433685d116e9307e24288fe982f049c2834c0f8f0625ec06d895b0d6a3002605c5890a7d30262c6866c980f256c600c47f12e12f9e5ef89308f071e0c4e4c2d90cc11eae5f3861a8f071e0c16c80db12b61b1435d86c712f225f44b884450f5624c413989c912e92a665a687cf171d27264e48a1192e627762ab866293931674288861b0fe21fee40587fb0ca91eae35d897d0d8e25c4362897905b22f7c4b9859d0c361fbc40d8819090e19aa3c1c2d911a2214c2ed87830f5625e42ae826f0c920dec32783150626101c03047ab8bb61a6c5ed897e8f071abc362897f0eaf2f6c4bc40db81b625d23a3c15d06fd0dd6288897281b7036c15a82d912f60b2c498827305ae23fc1ba89c912fe1e0c32c8747101a1fd43ec880710361fe43a78819112a214c60489730ab21eac3ab8a990a891d5e2a1865487db0e141f647479012202c41587470ead1e0e06d82d912f60b5c47f8375139225fc4ba85db0bca25e4137855f17da301a368c6d100110fb630e861b04c20fb43a483990f761e0a4e4c69d09b2301a1bac0db05b225ec16b88ff059624c41ba836b056a305c4b98559183e07144ba89c9181625ec1d98c0112fe25ec32c880d0fea1f645028809101620ac3f9880710361d3c40c8273119e2144449897d14221a2411a89dd0b4a303c13088150e8927764be86170c3627743354757900a209c3ab880d0fea1f641578c1d8a9627d605f83a708e1272635986a90d6a25e44be89710cb220343fa87d90fe6201c40d874f103209cc44a88cf10a2224c4688a05184206a40dc89c9183a16942c6897713ea04ac60788150dfa1d1403a8261087e188a607c5a5181d307646788511839272644a88d11392095c0fc896f12ee308e24f8b8e9843196440687f50fb2225442985471533146454c4c1f983e25fc5ed897912ea176c44a88d110a617bc4bb85af0b02))) (q (q (ReplayFast.packedGroup 6 0xa3c636c0b31802240a635c47b0cba15544af4c578a9e1bf64c985e5132d087610e897f0dfa11d44e246fd8dfa25fa61ec47712211c7612c86228dfb11dc12dcc0112210876635821d04b613242b7c47512dd104616283e584ea315a12dc47518d60b144b7897d0cb2201c4028abb0e82296c345868707ca096c4b943e58bb6314437e425b9126233c428885311a20b140c48bc3187a0b8c4bb8bf90936124a10ec21d12fa26344e184c918e1087610e8891099225bc12d898a871717944eb425b899231ca10ec82f0f8620a43a0882b04ea0b84636897b10da22bc475898b093a13243fd84770926124407880f501e60f541f289a504b626dc62885b70cf219dc2c28129043a093c25f81fd081205dc29f425b871620a43a08831162614841eb83d90ade1b4436786ef13a20bfc0c2825b042d0f961c585130a2e1b44004871d0f2e054427a83e508220f7a636cc6d099231cc4b74c7588e62572639c47718022402636cc6d18e311dc637c66105b6313c4834c6d989e25d2635c91918d611d44934c6b9232198416d847711ed31a619c8b11036624e2633c41d13e5319629689d107ea27c22d6c5ad009a1f9a631cc4f136130f60c48513058a19644038805156e2aec52d852b187a2f0a630c8df114627ca62fcc4f133d31764ca8659100e31644c94c5b8a3e2f2262cc27507d9315e17f8185051531565f0877c98a316dc2bf86770cf2284c6284c538b6e19dc33c85370812314609484be989f224419c82b703662d9e5b38b10989b153c29c4c4b867227f2624c3390559311e4908a438a3217bc5214c4590521a1a621cc37133131064d08519133d30fe4d085ef133d30f634586870bea16542cb830118770cf419d89f2987317bc4d74c37858a196261ac6870bde2612619c5ef127130c607a89e491ab23540068790985b0e6c00487849853144449c4c1184ea2f22600c2db0cc12fe633b867b0656276a5fac7110dfd2fce5e4851112412fae4488be7979220a25efc51113252f6e0a886db0e3d2ebe2888a749717201c60d8992970314444c24b5790562aa459bc65916630afc15d8912962309ec15541ef83de160a584c42908660f42583c1fb0e6d2c16221843f13e527b62ee857891730b0415f88f6916b267424f898e9163093c129817a915b07ec1b7858091530dbc2bf48a58a322cda450c9bb0b2626a244ec5dd0aed22665e285930a512256289852890fb21f44da85931345224619c868a911b26a44958b311365222600f801d05352216442888908fe1214481488992be120c47e4885933224342408968910327b44ca403f812a00fa43ec58d0b3a2682409c8130cd619b41818935093e24ca439c791093e1fd241dc3030b3a209c41acad30cd920560bb8814904f0624517481b85360a6411381a29027204c335481584360682409c94b093e2522404c1871449200e35f880890031b04583400f90d6003a3ffc8530ffd1ff643987fc8feb216c3fa47e990de1fa23e3c8770f8d1f1643387c48f77213c3dd47b5908e1ed23d9c83f0f651ebe43187ae8f5b217c3d6479990861e623cac84b0f291e4642b8790811320ec044477990761de2015c01b005500fe00d803e8077006c01d403d803600f201ac08d006900de0468036806b008c01a4037804600da044c835011100360068088801f22b400747ff912a003a3fec8b5001d1fd644e800e8fd322c400747c79172003a3e2c8a9001d1eee448800e8f6b222400747b39102003a3d7c8a5001d1eb6450800e8f3322140074795911a003a3c8c899001d1de643e800e80ff01fc007407d80fa003a018c031001d00be017800e805700ac00740818102003a016c02d001d01363bc804c80131de4004474b8ef21d2a03ac7bb00e91b663dd86d88ef71eec3ca46f58fd21bd236dc7e90db51b5e3f486d68dab200c36a472990061ca2388c8030e211bb640186ec8a4720542914771902a1ed23b3c8150f211cee40a873a8e4f2054393470b902a1c2a3b1c8130ee11ce64098738814f206c053474190361eba391c81b0ec51c8641387ac842f1dec10b47018ef61c0237cc77b0df11c6e3bd87668e131f143d943f98fea0fe20b9c7f502e5195640086548e0f1ffc32a47038ffa1952291c7c70a450fe63cc83f8842f1d0410b41738e4205ca380c72302e5045638d8114814f1c1c05346f98e12029a03ac70300e91bd63808074809b1be402646f38de6013236dc6f50099002636d80088db31b6400446d78dae002236ac6d500112c062898b508eeb17943ba4ae38a222b8a4eac02713a916d604b85b495ff00c458246cd802e1b3252cc51114b1014604c8050955b14645564a838aae2a0a55ac6c11611031601280c484c702441314265812209920a8c08f02a1054e0478152816f005405b4261812209820c8c0170321063600b818c831f005c0c741bb804e06ea1d6c02907590e6e00c839a873300641cc44478126111a01ac013006911260498448806f004c01b4aa78aaa198a51ec6bb15c928e6167870494470b2c5ef4a218d7628e250bc021160128460108afe876300c41d843a180420e8201fc02b007d117e04d845e88c7026c23144618136118205dc01d017502f600e80bc84e30264138403b805600ea01ec02b0079280e1018a2082c3025c0b047f98062285a064c02d0191070601781c0873f) (ReplayFast.packedGroup 6 0x9043628813043a090435d899b132e0ce46898ce70d11344e4b8882915022e34688c4a5130133960b88cbe9993308439f830304ea3322621c9d10bbe3392409c241043a204c6218919095a2e3440b8a5b06721a2463686c51249343e6368688996f2a043ac4c4390260ce4669830304ea343c26784cd188612b45c6881d102e1d6c52d86891a22234c65b4d11804a009c1594cb784ea205c3b082eb047a01d437a873f0e3232da687c68b10522a042438b8c873f14e429f8555073d2b4e5698b8c96370b0c58d4d0d95a60a32680c3ab0a9533265178cc91a012e562fc83ab172a2b82685c25f0b4a1872684c015002e0a42683c5a30c35341604886229a0717b40f6873f11be3082582c09316093406177817f03d933fe4308c609027090410e88130d7624a267ec4450bca186a67dc789075933b62228622953f2a7c3434ce38a221fea63fc0bf05592bf621384629027090413a821d0672204c57e882b0eb60adc63f4afd8d122a7c36289be9027090435d821c8dbf29444d3424184821b7c4cc833915fa25ea36fc24119c6247416286df1025338e12084750672310e669896e848309044158aa919c6310c48e4ce38482338c49382b719d933c629f88150b0933b6120882b19c6249c3ad8275067233b2671c82b155230dc67144a1894233c267cc9b70a26269267bcc37138533d6220858f0c3533ce0d9899299e303c42494cef89260fa424c415182a21bd438f4ced855606cc4d74ceb8bca26122e8c2750ba131f619c8c7d16210906120899b043a275c35f86fc99cf17944c945d186021742672c73b03d9148e21683b0848308744488ce519ce13342678275048225f4467889312f60b1419c89d70cb2201c4028abb13c22fd41568b11183e1afc0028007013a06cc4e88979051e2f242ef81890a45090623a89c30482275a674c5b70a7d339e23b848312f52c9e13a8301164d33964938ce388ea2462670c92518db17944904c69901a281c2a542418d7e09025abc5e5135d087610e894312262d5c6348c6c96af24fc5ab8c6c98d320ac3ad8c6899bf0c14336820905d5337619e833b13a131a633082b518d120262d48808989309ec6244cdb890623e266cc943127e244c598827b067224e44f1c1b313c61962636c933126a132444848c587f6117a12dc8c5001a1ed210ec21d18da096a66bc4350c25096e495825b12fd33562aa865c84b7096c4ce4c6d843a335415b8c6c890f12b42434c6d843a31b466ac91d1236331e19c8cd298db087466a8339102625c44c08275060612945c68c6d1039204e4c0899916ea0c0c13a8b8d0cb2201c402872314b60bb4246868a8dbf266436f899916ea0c0c5e1817f04ea0a341f2899918ba260419d833d11ae216444d82e110262e341fb84ab13e230844e8873f0fca13445278cc7197a316c2d585eb1571331e3918cc699ab087413a83030672334c42a889711a625bc2568b8d102e1d8452d82eb0d121a2c54d823d099e32d2669c49f09922e343e7868a95fb12b45c6881714b611d457e868a90f30f7c3cb804d10f20022668cb751719333e09780a301f133360d9854a999708d40e84cc9826232e2663c09f05de2f2411d8cbe998b09d41818b8d0cda0fdc52687b7020e0444176828d0ea21d923dbc4b70db61eda661c1110dbe0a32660c00d0f3129e600687e885470a8c53c8a46949b09d452648998ad2226261ccc39136d32fe2b881ec997b2f0c1f28cbb82fe279265cc27507ca0a3436d809f0e3203e212dccb9058a0b0c12d89c4997312b45c6881d0ea209d41818475051a2714059825a98db1d44636828c996f09d440e88170ea21fec3b082ed05d605c42b981ed008e061407c80af052132be13a8303196a2a6c41588290ea22a043918c8107ca2e3417684b3195e1c543774cb584ea0c0c37a86fb0e3232d45c6866d096612d43778a4d87ca0824526874c996b09d440e88170ea21d8465782ec996715cc0f64cb1816a0a42657c27519020a3405780f8995b281c3814cab83da0bba654c5131275329e49d85df1279329649e8ca38bca24e2650c47512691b4e64f8af50a5a0a043694c9f8a2e14543684c9d8bde26523dec6dd0f7a135264dcbf5026e0ab264cc9970bbe26525b3c5e503662d9c3444b4195ea2d0264bc023004e073a64ac08d0122074a120c9af0bca26f211bc2370482072a5fac2ad183e2fd40624c93990607b2648cc011211323e1ca852e991b217c2db85c110ce177c4354c8b81663226600883e990f30044824c85989e218a641c51f0ff5320613a8301016a0a3209fc13f06fd31fe1558c7d836626c263cc483121d31ce04f80f898d7167c221861a98cb06242888b230bf6319262ec1890dbe2f0a628c1890a5d2f7e1c589b0953f17944d8421d843a24c449a8a9f08ea24fa54fc935126211dc33082db11f1087610e899b123a2f7c4cc82c50dbe24746358991058a267413a8c79153e0a3417e8a4518b92a7e4c084d309a225c448e8c6b13220b1446b8859113609d40578a9f105619644038bc918e6265462885db0d12264c19d8c7b8a3614744e94c7389a6134462d85210da231cc4e84c79923a267463bc891058a2a92639c33b0bee1a22635c2c504ea2e2c32c4bdf843a25c45ef8991180231ac4814c718bbe275a5efc91d04ea31c43a68bdf15e931c60c48a3104ea)) (q (ReplayFast.packedGroup 6 0x1b4a5f9c6c709f231640c48bf3051e2b7c645885290af261c42b8ade98b3217c56f89a096af1b1c51886c7098a2ad427c8b5710561d6c19c8b110366218c4004b5798ba31c45ab89d697331b1c43588e915be26d415b8b991346062428986c704ea198416d890b150e09d414780b312f12e662628c9693d312ec33d46eb8a12143c2148460842f0bfc10e86eb18c6085c448882b177227a45cc4bf38d8e26846488189056e0a3c05989769733316462f8a2783122e624f4cc7d0d8e224441589e909f22b7a4f4c84f10be062441c883300221d445dc88531a6a289c15b89e8842f31745f9882b0eb61d44418882d1052317463e86c7173a316410b8c4f0bbe09d44b188df10c2228c67a8c5b06720adc1568b1118de03040d58b2713c931763638c5d0b6e2e9433b4c7d8d8e13e44ef8c5f0312321456f8bf3178a20ac5dc852b0b16316662789aa97e71a1c5a68b578bca26aa4efc6c719a91bae62789ac85ff0bfc49386eb122e11e448c46eb85fe24a410e86c1124a220c42188c1117e09d427383b30dd6131455a891b09a2134c5ab891f123234ec49185df0a26162c5e48af50fde20a43e4861b1a5e2cbc4ef4b57956a210c46088008dd7249413a821d0dd6247c636868717e620a256fcbf9097634ea375c6c1108623046988c47124512665948adf16990bfe3758cd918b20bfc4e18cf7058a20144f08c7c85ff087417f849912d20adc4bd8d3d134a25a41ca827511d622bc43684c51316134c5ab84d11a921d4c3a689ff0ec2296c57a8d3518a234bc34485170b42274461d873b060203c465f82ee9a93062447588af10da09d41478d490166274466e890d173e057c21d850c9a93062413a83e519020a3c4f880af1a6a327c6a3c9ff0e0534f615b88eb115e23b4437886d04ea34c44db898b0bbe13442698c71105620a441688310ea2320c3fd8723173a085c640852119ea30ec4f886f30daa274407a81e705e134e65ce861a89330b1432c880d0e6a34e424c880514b6201c69e89d70bca35026a2c023004e227c6a1c189039d350623c89749a7b09d455d8a47156e223c4b0895b031234d44f48bc89a73131469c82c50cb2201452d8c711a7934160498d049a7f11e44b74d3d98ba34ce4b2847912ed34be19d8c778bda1a22542c5cb150915d61ca8b28893332540c488da85ff087463b82b712d20bfc4d2818911d622bc436897b1a6620ac5dc87511a6a27a451342ff91da21bc69889b7169a20c410b88ed10de34c44db85df169a20b45ce8cf5131609d44148c5b0e821c8c41588eb115e21b4697897b0ff6148424c82ff0dde30ec2ba86cf01ea0bc2697c8ed10de262c69889b711d622bc43683d912f60bfc29087fa893309d418080f105de15d424c4c5d9a6216dc00f80210a7d13e669c8097013613e42874c59937a2f7e4b38a9f88f225e24f4c5150a2e27a2375ccd904ea087454f84c51a5e1bac43788ed13862ad45ef89a5031234ec4db85130b162d025efcab511da21bc40046eb858a19644028a5b17be0b1432c88071576104413a8a47101a1cd455b83b3043a31646408c5d1a7a062469a8c95051e27c405986eb179200d428a8517039e009c4f44d3d858a19644038275098a217c46e8ab51792310469dcbf90de20ca45ea4c5d858a1964403821d04ea13145e48d3918ba007c010853f0b6e218c28c886698bb08742628c5c9a73025c04d850c98bb2ad44004c59858a19644038ab7098a31640c48c5d05fa23444298ab50de22e644bb4c5992e623444298d3112ee31644ba4d378bbe1a22697c4c5137a26fc1628a4f058a21a445583b304ea2adc55d841112f2325c4d18189051e196405980af101a201436987350dd61d1401a81d3039e08cc1314c97956a21ac4748800953f33646968c9719ee201452d8a9e992f09d410e8c9710de23b4699882b17721d444bd87fb1a6e34c469742ff8932124407a80f10946279210bc2ff030a097c0f28591042d34de47588af10da26940c485150a2e34d415b89e8996309d41808cb093d309d41f28c81051e27a43774d35872e167c6284d3396ae1a1a64bc275058a1964403880d100a2adc55d873514b6291c3458687169a17942f589751a66267c0c48c95051e02bc64b86d319b934ce43188e1135634c6522832b100134be4db8a43135d34b663b89bc9a2b0b145274cd9843a1b044df8cf7100a296c5ef4ca38c460bf412c8378843b087466c86c51a2a250c49a8ca3099224ca5cfc5ed04ba2e7a695c4b11a3f0c1c3374ca39a3e345449e8cd9128624d44898ca308e624c2694c3051a4f16943364ca3925e0ce4345882b105a2ee43ad8b61173a328c49c81b3038e349c5538936838f2b2c2ce81c71449349e15a8b1099b3345466c4d2583a2073c10582629a3f345410e89410d76347a5cfcb9f0d11347e68a8d1f1281348e23a8930835b14740d685469a3f345449f8b371a2a087435f893d1286201452d838b12712f763bf89f1030e2f7268ac2411a2a24ac15b8d1e9a4311cc4ce4b6d96da13d268fc92b1a3e26a469088269a3f347c690c755104622d45c64d1f925634644e28303133a09d44bf8b1b122211cc4b68d1d85b62a9a68dc7c309e93466673899c9a2b090410e89c70d76345268bc47312d934561208d13933a2714673c47512fd147e28f86d490270cdc4e84241843a) (q (ReplayFast.packedGroup 6 0x6245324cf585ba198266cc5e517d1332627184e10696022265eccbd001d20d641a828c998b1b1c55e4cbf90be32f60e387ae95fb008400d8059079e2bf41e94cb583661e62657c00f038e218a655c3970722279264dc18b168d325e2dd85b900c132562ad83d299270cb41978060945319e433b832d065e28a2550c6790cee14e40948aa0992320743364c8b823a0be2642c2730a222c8c0d987c9145627842a382af18fb0aac09a877498df186c631ca570cb131860ce853898bf2adc3f74bdd8a26351c513479d888e2f743ce4bb397721d44295865305152b8e1f3839895b3236400687f48fdb0c24274c5a90cd9119628b82771791071e2ce85110bca071c34384650a8a2b8c5d987d516c200641f98ab715021fc4512866d1a0a186c0898211009a105c274879f077e111a232c5e5038e1a1c288859d0fda107c56c87f10fde2ee454085290cd60e1467d83f30efe11941cc4c598052317a56cc5e5038e1a1c20f87ed00521a2462c81390a221674682861b0df61b743cd878d15b214a44ff881f0cd62eb61f784e9088d2b6620f8825870a0eb20e3c5e50a2216744158829105a2ee45b08a81173a28942948ad91596071c335866d1a0a187410883f30466044c4f747ed8bca14442ce87ed0d0e20ac4168bb9173a209429447ed8bca2eb42f2859d0fda0ee430d47ed80521794288859d0fe21fbc3f68bb91502296c512852915b219ac336868904220e4c0898c5918bf27c45cf4bad9a0a1fc45dc8bad119d31662f2859d047e08d456587d30c39313e4f08af5055a0aac28d80c101862752623c2cd0e09310e3578c0097e71ad46154b9f883e2d9e09c89d096af0ab411f82ae93d714644f54831801a00b23f2c15f01d112362688ae088a711ec4b442a3890a256a11cc85f0a22218a10bc4d10d0d05fe22d850e81a7057c1be406d843a085c0018925067201b4687882915022e34252891a80db220c42088bf09ce034c03688291a1d05c60b3820503d9034e42088bf060609d4345882b10521d445408723171a19b469482eb05da041c2d1859d0f6e1b6c610870d0e561fec0b8818f145e0a4406986d282d734e440f407182d6063a001c217043a20c411c87e506720adc001406d860609d45408723171a19b4694848d05da168c08387b68007114c5ab82a3060609d4036817f16ae0a8c001874d00e1000e5c684b51a5212cc610873f060619b42c684a504ea1d8452d8c4705d634bc00181ec80e32d5c5b38b8c80db01c4036807309a232ba5abc2a308a62d5a151c65704ea0a8a229c8df0bca114c6824b57860609d42738b57173e05fe40e88170ea21d6c3b08a5b145e0f9417582ed1a5e1a240bf81330bbe07b439f8075004a0ab25cfccc5112612325abc4d115361f3c6624a4d8d8e30023f2c2390672239c43488ab12f20adc18182750fca207440b87510ec2296c517828d07ca0bac1768689153605fc0578133047a1bfc03a86d50e7e324a3f2c30304ea2e3433684b3096a293461089f10fca2d5c2d588270e9a1d8452d82eb05da1a2454d8133047a27425abc27516ae1d44641828d015e32f25abc76510562e7a11cc30304ea2d5c19c868b105620a4416875115021c8c5ce8d09171a19b469482eb05da168c2c6810717e60adc11c4bf380c601940338c4f18c108e63a8827506060a34517817f020e342439984e70db630844f8870d0e7e1e740f6806f00e617b412e823919721294369862303a200cc2234b998a361fea5abc30304ea22ac43488e706721a2c415882915021c8c5c6866d19be0bb415b810707ee30843f286f30ea20c0c13a8827145e0a342d5817f013e320c36a4831842e08745ab82b706722e645f988eb115e21b4181827518b21344269848d103a205c3a8876114b628bc1f282eb1a5e1a240bf8c42891b134c268830304ea2e34694848d095212ac17689f10e3627444188d2e98b32e645f9898a988f0c0c13a876114b60bb46978a9b026632d261dc59d0c352fce1818275058a1964403880d100a2a0455d8723173a296c5c6866d1a5234241458d2f0ba2168c2c6817f17e60bac34485e51a052fce2e88275060634243428d050dde332439c848d19552e7e175856d0d112e664de82c511ce21a4455830304ea139c19c8b990e9a1d543b08a5b10460bac1768689171a08f4099848d195e33125ccc9bd0672239c4558979058a2a9418182c504ea0a340578b1b0d122a6c5cc8b8d103a1d6c64d4b99858a2d9e13a830308ce0a325abc217060609d410e84e71a5a0ce4345882b10521ccc3a88aa915021c8c5c6866d1a520bac17685a30b1a0adc083827506063424517828d0cb205fc47589f10dde1b6c3ce87390e1a07b4037807304ba2e7c11c8cb9088e074425280330da52ad625484ab1875215e40b872109211d4e38d88228da703d407880b6842f087417f82171252249436986b91086230413a8adf1246177c19c868910561ae442188c115be248c2628ab51002247c28987fa8da71ae442188c115be248c13a8c46842f0bfc10e82170da626fc4d88339056e2d9a369cb99056e09d45ab83390da620ac5dc87510eb62fcc58881b3144e267a369c2750d8e195c5ab8339054613e469789d71536177c2f28c590312215c2698bf30ea61d344ff873513c232546a282ad13a21b4c56f89aa8da71b1c4298c890182) (ReplayFast.packedGroup 6 0x1e64070885f106600443fe48398bea1bea008c8630576196440289e114b620345038807150209cc41c80210016004400f81b30556229419f87c50a7e16242d7866b0cda003c18583090bca31bc343854b07de3162419c27300161e640708832909f217c522867910ce32342bc868903c6279a419c85f0042002c00f853f0b8216dc00788671aa2218a070c2e1001603843fe831710661da40c482bb04e619644038ab715760a3c145810f061e085459188629067002c0c482bb04e620cc0088659100e2aec147828b109e343c28b85150d9e02bc3ff484f821e002c3fe88390022162410a830f0ede30842cf886b10971afc33c40e183120aec13982e11072004432c8807100a204455b8a811576296c4f087ed051e0a2c185853b0dde1c5409b80e1015603dc425413786820ab409b868a8a77169c628836387e619aa070c36301c1119e04f80f681c30aec4e7886b00160384505885a81c320fc0af86c901c222221b1c2bb031209cc32c88071576119c1474141801605041b1853b10e5212e139883300222f2423285150d9e030405586f88a77015c43b81410a76213c005884b090a1eca551c3091a4d187e1a080c3055914ee005861f001e14ec2ac8cbe8a770aec010801b0016007c1e9843b0f5e071c2f2885f0a7631ba425c2d71991187e005855f1a120b5c30f87b28edb008400d8d2c86c7050402b88770eda09bc1b1476d85760084005801f001e273c42f8659100e2a04605866a8c3f008400d84831a610d8e00d800b003e187c42f855306c6076c2c485af0f5e06a43358867170e229230fc2bb04e6002c32c880718361eba1b1c021003e154c2a0414180161ff40a083630f650d56264868b09260ccc07582f485ff0c3c36d876c82830aec32c82d7003a006c072880513c2027418b82bb04e6015405f82ad06660bd40a080fc813b015c425809d06aa0bfa070c021003a006c00584791546038217fc61f107e21dc00587e90ffa35943da888908ea216c0af86c1003a006c07480e105ae0bfc010801b0016358c551c7bb08ba34d41e5488980161ffa30fc853001611f43f44355801602743fe805710ee0d5442d861f08ee1ffa30fc00b013a1ff435d8c8886ab212c19c827b001635943da87910d7608e45e487590556198416c8d448473002c65c87c518ba08e2067c2db19910276425805706aa027442380cf0c3e21ba067c057013a211c43b8889019d04be259866a819f2a8c19c827b003a002c00f89e105560a6c3d782cb1969027643b833904f620e4419801106061e4404e828d0e9a1d4452d89e10ec22074344889115360ab460f82ed19be2e3433681370df60fdc08386ee813b0c0c19c827b107220cc2338b8d161a207440b875b14b61d841568a9b05da0274067812f17e9119e00584670ffd332600e801b0fc91e4600e801b056a0ae469e435580ae21dc42583390016216c1aa87b519a61e421aac01d0016007c30f829b0fd20b3424187b280af0d546648056997314644314a89870e0f7202bc00b00ae32e43f48d2b0d6a2a22695c0570d3532e6357869a86ab015c1aa869886c711f4429435580160d543da86af0fd2222432c8807100a2a0455d872313c20d8c3504a8990b6002c505c4750ffd0d8e00586a90ffa1ad442d82731072006c008801f06660d241af836305560ab442581a906062e3469581d705da12bc24f8799025e32e21aac01d003e0a6c14e8a8906aa1a7a02bc0571416211c1a684e315121a72575c6db0eda0c32544c01d003e0a6c1b5829c9417002c02b8a0b0fd20d34010801f05762fcc271869d0d521acc3fe800f0cb2201c5408873139e353c3354a0b869a1abc5e3461f803a007c6af43b588ea1fa202bc0570c0e093c305861f0769210e5038aea8c3f002c3d78d5710ce356c00780210016007c29e861f1aa621ba30fcd51108615646b1884e876b015c303824f04a6182c4338d5b0bb6217c00587af001e35541da886e811306cc15f8a890cb1015e02b800b0112181421b84350c1207fc30f800b0f5e219c6ab8d5b00161ebc28c869d0bb6002c1998a0b10862a0c3f488890caa1d7c1568d61817e11c2505c1b31ac2282a6b3c349062e0bca6b2c01d003e0c9c14e4d6388f2214a444c2b5057622226b0c2b5056e222644488469aa72a0c6a94d5f859e0a6a6aec61b077215126adc00b04f6356c1a487949aaf219c28c800b001e015c0108059003e1ad4354869310b61ff42ea8d5b0a8235443fd88430fe215645e9884e8c3f022430488670016070c3d78605001e10dc2ed885f1aae21bc357869d0692212c13d83b58b16146400d801f1aa21fec5e48a0110861fc43ea82d90a8a07742b081d7109e09641da861e9aaf0224304886700161814007885f0f5e015c0ff81c30bb6355c6aa8d5b801609ec1398795108e356618882f29aaf022430486050016217c43381c30f5e003c2ed8349109609ec6aac58b0a32006c00f87fb15ea35443f888051086187432c8259056a075a6a9c7991aa3177428c8a749a9f302c42f4d4d849209c25fec33d17f92bfe3548afe9a9717ac26686869a931b0433d4d45996a1eba69ec7e5107d34ee19f8c1f0d1134e60fc85809a6b11bc2864d098036007c6844d3190b634b622e83d29a1f06245a4cb490cb1342613781e09a07181c1a5869a99ef145428b86ce94cb))))) (q (q (q (ReplayFast.packedGroup 6 0x28b204bc68300f201dc58c88f10d76026404b838107060c5c1a94b1990f6014c46c807900ee01ec0e384ad11d21b1458c82b5059e0b6416d825b118222f41398189196a28b65b58a2d11a92c6604c809707020e0c19982fd14df2df4344487b8a22014c46c809b0132176c2f2887b11d223c4362864d0c9e16242ad8b1911992356288854691931684377487b8bca23a435b8ba2834b07840ef8175034920de592817a89f316c433b446f8bda188a045c4ab095227c2029c8d1119234b44788d4511ea014c04d809700f201dc03d84f90d8e1b2447688e9174a11e428388cd098a2354252808b08de2d743d0408b90f6022c03c8077106e01ec15a82cd0cb2096c403880504e62a043a08a5b13c204dc3378aa309221a1c657830b18cd11be04d8097012a03a407380a908de29bc23548c99a5a23c46a288f500a6026c04b807900ee01ec2598cd30cd6207440b8aa914b61c8427c86c711da2e9428384c511aa1a2c677865911220ccc07582b5119227640274cd39a5a23c42d18cd311d1354e25a866e809f025c04a804f1a9f02f40744d458136025c5d284d90a0d34f62f68d35867e1a225acc5a50cda083430e48e583320a72029cd2d11e2026c04b807900ee01ec0298ba516b223b427c85070d5a1b0c26288f511d2235425288e10c26179434383e110522a045c7866b11ca16242bf4cc99992201a698c0bb0539105620a84230c3534b636084f89a5711d446c4d278b2614aa684c5a70cd5334e36484f8962f167458b4cc9950232fe252866a997b12b45c74cbb96c22d6a65ccbd3095a1fbc5408b8e98bf11141ca861b18be14a258cc4ad1631285604d80990b12164c50a4cb5813202540d481b311820b642ae81de995f0cfc2f6868c992f14b4329828e992709bc3244c8d863a0bca644c58b0aed32164ac8c779762254262ec1fb0b09302e14d8297024a302a18dc29706330c6418d8060985f0a6c14b85390a7a04942058c0b845601825fcc1f905e609542c04bf7846a31da5eac66b0cde168c18386ee97a31c244174b67881a04a40304b35822e03f2190c3210976276c433831f0cf10c8633d86770642219a58fc847065e19ea2bec1e70af92c1e22e85049607169c59a4afd869a1a7256fc6bf04de194256ac45d0d92143a569c019002e14ba550c04d0fce16aa507c659141e2ca23d9c8bd001a1eca514c5dd1275002e0058a28950b002c6494831801620c2536c00b1509287e0058c968de3002c3784a0d80162a82017c00b005d27e60058bf8915b002c45649f780162c1a03fc00b00fd22a600588a880fb002c03e402d801600b2040c00b010100c600580308b6b002c2da48038016200a2e2c00b0b89276e0058bd48e6f002c39b436f80160dba444c00b17a121de0058b0290cf002c56a480180162002431c00b14d9214e0058a1e80c3002c030484f801627da423c00b13b51fa600589f88f2b04a408e82f689f70adc64241bb843607f20b0c1610d761fa4360884682c3002c429832700fe05840dd82cb04e2089433c41bb80160584429832700fe1de43728679109e0894206827100c2174c093819d053d0586193867b00160c9c0b0877903761bc44298679150a10342e982e984520a5a0b0c00b064e1de40dd86f10f8a058415a82cf0fd219e454282e90f5a1f1c1a4879504f6144c4e541bb80160c9c3bc805b03760e0c16782cd0fd21ecc43386e483770c9c091867a82c30c9c1bd837f059e0b343f487b302c2057443141618016214c193807d00fe02043bc86f102c219e454287ad03761f1c37284fb0c221a7a429c3270d7e214c439c5c90cf1214e35f83270cf6002c42982cf0fd20b343d9877910cd21be091816090d7047407e486797aa218e24187f490a71de435f83270cf2002c4298ad490bf0aec1398a0d0cb1150620a8b668377003c3e285df0b12149428985cf0a821f142ef868906721e5418b81ba8a83002c018802b105620b45dc8b9d0a52186c1c683bf0a810ba60058675081a213c3e2877910be2a1456a80610f5a003c11485130bbe0a5c15a8659100e20143a78a5b14321a240dd879505d22f2242fc4bb108d216e14c829d05a6068a427c00b0ef2276c197884f0fd20b3c35d88538cf6049c14c484f8ef21ff4423ca0b0fe91ff600587fc8377002c03f8c2f163d05b60b681ba907f1a9c33b4833836208dc2a347fd8d822b7a3e9c187030227923dacad3145d1e66315850a8f231ae432e429389a61a2a058c30b01620a4a3b6c15907011be62f786888c770ebc1e6454197ee1eea11cc51b0a3a1b520a0c5e50f5d03863e98622819f0564283409d84fe2f2202cc4a50cdd015e05786f880ab1ca40c74021883e151200fc1f9069e0bea00dc185197500463458a9b0f79002e005801f00ae21dc04e801110de28e43da827300361ff418b86bb147a1624010879110a6033c3d980b30cc208e416c87fb15ea1e643f0882b0e9a0a3c0c4884e80430274005801b0ffa0c5c008886f0d7619ec02a8059097d006e00587ff002221bc02b8877001618ec3dd801b10be03843d9847710b600843b68cbc8043002c2ad8cbc8037008400d801f0aaa150453f81408c7711cc23d885b019e20fa0a0c3d30cba18ec57e40e185b6002c657801d8d8a156c3334011813a007400f8011108e0c4414e401180ae21dc04e800b0282) (ReplayFast.packedGroup 6 0x5fe364817e90e714645b7432d865a21ca6d2c0610646361a308c083010a18426d1c3ff18b9368622e850c943b065450e4c3181e230c26cfc303117a1d4c1764a4b949619ec1958a6c83af099c0eb4d9d88fa11e447e4d9b88c2143a6ccc2470c99365e39486f29b2b18243504d9380ba047c23085069b23222405d805b0345088611082709b1f0ebc2384d8d85ae057c0714ac7958e13d26c4c40d0d7636241bf812300c2362e10f82f29b1310341128061023a0bd241cc5f71071361e05c82989b0b129424b4323864a0c8c0304d838d4e30aa29ec1950a791b862f786e111492ad60c98296842f19ec33b85c71509022e40388051502296c697808b156a17ac10b4ab5867a34a455a86fb17a9022e4028a5b1a5e201c5408d290d162a6c26986fb13a2022c5ea4d8183ee003234bc3590d2e142a6bfc6990d36052426e834b001935f628c89ca8c83141c32085089af70c54189806096cf0f5c4f943218d7a0c82027c04f16cd302e0278c0a8637013c18d4321809e0c82617c04f185d2bfe0278afe8ffb013c3fe400b809e002a542c04f150929b60278a6c943f013c50f46f1809e1bc2506c04f141927e602789f8915b013c45649f7809e27da454c04f11510036027800c9007013c40145c5809e17124edc04f13b51cde027873686df013c1b74877809e21da433c04f10cd2006027880090c7013c4314853809e214a01dc04f007500f6027803c8ff3013c3fc4061809e0182427c04f109d211e02788468fd3013c3f44d79842a2baa435c2f905e6050c4354d778d522b9214dc29b032600b2693c5131a4d35d608d80fc94f3013c53c4d73809e0674630853d0816302a6b8c653055d35be284850d080a11826b6cb6514120ab2660c6c3155d0c6602783188f3302e416682988c5318a43cc4ac1809e33020a2c149028920ce15b81b30a22062429687c90fa228ac4f082a90eaa23542a482ab055e20cc0e5828b051e108409a820d021e1bec560468d8d1a35ae5b188d483fb16142bf824f03f92c7e0278b1f0ced35a602785c117c6283232fc2d90cbd10b621683e09acb163449d4a418abe29026b1c43f0c35357e0af850c9ab71ce43774467892e124409984669aaf157c3284d55869a0d2c12d4d4584da0e0a696c1490a1534ae02786490c8e09b422d89db10c61a02462c4251189344641489d6969f14445a74d0f867209ec1594cef88c21412672c21d1259334e0e3893c996b013c27f815d06de1932657c0a501ed21e608188789937078c2bc4c898672319e5e488290d1d10ce21988d09867250c5decc3312752eae027845d003a141416d82d90076284464a4ba784f624b25d2caf70cd52e8e4a9894d122a253c463888b00f12e7e4a6818912292dce4a380b311f520c6027883096e314442944a29927a28a449c4487890e34444b84b6f995a2d9259fc4e10c121a62571c60b0d352b6e12a8610958b0f3c1e88403074529f601c81e0948300e40ef402f84a6013c0174a15890e19aa001c1c5000501b6341806c84830a0c120460f8b2e326a306c04f02320182260c60d010e183a25ec4bd00ba13023cec0930f39000e34180028fa7005c3e9406d850601b2120c683048127261628d0e82a3023c0a848f58a263222478c519167d1506049854091db00a45cf48dd870e2b8a46cc20919c906ee0bb81ba8f5f013c00687ae91a3013c562402f801a00ba466c33916211de63578abc88df02ac147429597ee11ba029c03314fa2daa028c54f1481013e468805311b22dcc02888dd009e0a540cc877889d3153c5de429591a2014c46c84e9052a2dc414d429591a2014446e805311b20a542398aa7119913a6468805311b22dc414b404f89d2013c4764835860620d2474c0b305720a32027c05311b223440278b6e91c30ae45b548c1899a2b8245ec3030cd922160ce82cb052d13ee16e866283ab084410681ca812f1abc32e4051812e23d456d86af00a1013e16d804e80a32b6c02888bd05b6198456d409582ee068a03dc6e9006a074203bc1fb0b0101465d5807711e201ec02889ff103e0254335407b812e23d42ce8a1511d101e62ce84fa80ef014c46c848311da025c47a8bab174a19dc33d8ba305fa1624470807900ee01ec193825b04e6298c4e488c0812b014c46c84ad11a101464708511012e23d402988d9012a23a40ea8051110a1aac5d3488591e2025c47a8a150a5501460ea809511d2032c04b88f500a601e403b807b0d660144633825b031223042ae855f1109319e04b88f5012a23a4359805311b22af45d3409b8bfe1acc04cc3490d35014604b88f50a4a026c04c864f0bfe014204ac0951757014c46c809711ea1abc5d3409580a6236404a8ba7890623b204ac8e10a220754478859d0a522a5c0be807900ee01ec55e825b164602544604b2585a619820eac09711ea2e9459288ed0d4619dc372858911c2144403c807700f6096c5918a250a5223040be80958cc2075404c809503b61584466839511a107560ea865c97471a8c51846e58d521b925aec273055d2c960298baa963317ec344823f11a92b6e47684e980a62e9c46c4097812e2342182c30509d1025e04b88ed00a634aa516cadb055d288660080c8812f025c468487b8d8a2aba04bc8e100f201dc03d887b163223c4510825b012e0ad416c82db118222f40d982730312)) (q (ReplayFast.packedGroup 6 0x2bf2783c51b07353a36746894f12a617744a8489d8a32227277bcef704c13c161658193053d3c0e13583789e03181c1a5869e9dff251c7338b10979b09ec1818bcc904f0b144134efd82ba142a77dc2d707013be65038b9d0bd22354119861c9def1dec3a44ef59d0a24c266dcef519b623fa77ac47d08ea240a66dc48308fa25c2125ccdb126905e61258179038531166088c449de7211c33f4ef1932e3bbe23a89789ddb252c23a89469dc33b844bc4eb19d62264a775c9970906242a774c1c7132d3b9e24d882d0a0e2e7421d861a83af06f40eb4ee5857624f2771c2c112153b8623e890a9dbf07ec0bd4edd88ea25ca76dc979038e25f276cc6bf0d020e0c0ad88669daf11e44b6413f829204fa76ac2730a2232b45d84ed3849a0bd2768c27515e932d6134860319693b3e3ee87c89d9b1724194868083df0dbc30181ee9d9735ec1a2837e9d9311e44b04ec788f2036a762c26f05961b24191837a9d87183c4e687ec9d831fb43774ebf8d922aaa75ec92f1d7711e44984eb985ae057c1c14eb784e61fea65dccbb10553ad613d87fa9d6720242d489cd16653ac624189068827104c2a244498f36112268fc4b51a3d08fe3018269068a32d41bf4237846e1a2411a823f039506c60d885fb11a914a61fb85289d5f11f44874ead836607421b1ca81156e169c1b18b709d5700a401385489a6b17ec69a4d538616354a684c4af1a11025610d80949d5311d44bb4ea7872e169c2944ea5857e1962751c41b151136860af8da09d4309cc5e44c658bf2319274fc4c51d3b11744f44e9b8312349a74ccd9d054623fa74bc94f0bde254273cce7912d93a563f1882c9d27248c5ad89aa9d2312d425986ee981714c42dc8c0a9d1f105420f87f116c223c2746c94f122a36e44a84e8b928a11e44a34e89994a275a743c2bb125d3a1623e88f89d070c0c13a82ea999706c46654e81857e245273fc303161939f670586889b170c4c6c54e7b8c0a193273cc47912fd39de41e86889b4b0b346d24e758c0634e272fc3451cbd39ce184866e9ce31bec3a182629cdf345c4ce4e6d85ea0be412681fe80a70adc13981b300a52e1e5c38dc09cd718bc2864e6992e211144ad45038a060dfa733c1b312310b7e1bf837b02be0b7a6dbc91912ea06cc6db4c41924a26b40d98c4097372e6c6fd465b86fe196c1bc4d419a82258a732c473132d398e73188951275398e44a8c5112453986179824506f5397e134837e9cb725844b9847b1209301e72d8c069cbb24c40c489189cb711d423c895e9cb310a421b864c9caf1aac3134e55924217bc4914e539c161a1a707c6070d66383a59ec9b713862cf44d24e5192ee11f44844e4f92fe393623e89109c972d342ef8a8e96f3382c5bc4e49938231ec4954e119c2224a2723c74f0af12cf659e889896332c644f94e45940e2ec2721c57f049e184a720c47912d538fe0e3894c9c7b17942a54ba3974624b2714ce29136138ee14e829705aa02ea71cc58d0c39386e0af8e1a9c6f382c55c4e3592a601b449e4e3392a201b449d4d659aca24f2718c21d1295389671286868447088c1984e2f85d604c407c420f8c46083c30d4e2d85de0bb411d81ec9c5717fc34f418d9b2e0632714c4ad1325093e2bf824f0b09389e4eb894c9c4b38942f2889112a53896448894e9c4706f40bd486f86fe0dec166886e9c430c0c1774e1f857e2ae270ec1b310852e9e1398ba69c370b340734e1982be2b5270bc8b90cb138564cc890d08ee25ea709c33912ad38460c489409c1f09a43264e0d92ee11d44ca4e0b9c1617942ef89aa9c1726b42f789b49c130b3c14c4e07857624da702c1471061380e4aa8b8d127d278e15f89e2963724ac4a18b1b1221380624088fe973708745cd4c3d933a30f44bf4dff88e626626f3cdff1bce19aa6ffcb8d127a2e3c49d4dfd824e04a414e4df5810a37d21aec35d06be14326fdc94712fe01b44984d5f8d6a357a6fcc27b1aa137de6e583529b3309546cc4df5810e0d4a6f9c6bb180137c61368dd89b6336c44e04def805a00c423843c7934a27144e183c7135d37b6160890496c72d8c37c4d9f84ea367a642c94f190a2452653cca7128537ae4cb8993132a376c48e4de992ae271c03689409bcf25442c689529bcb26ec2c689c09bc714645f386f8949308744ac4849949221226f0c5ef0d1d2e7e5cf892c9bbf0aec4a14ddd890224226edc1b313d5376635f864c9baf1c6c32a49fb934e26e44fd89be9bab252c6e9c47711f50f1e0e389bc878b25f423a899a874b0f1c20183a487430f141d04dd18902243a6e6c87d1b9a269a6e7c25103ea05ea6e6c9b90b1626fa6e5c255049a16026e4c6c90c99371e23a89909b8b1b143304a9d84ea2a726e1c0e501ce047c05e4dc18a32151a6dfc9770a3225d26dec9c3137e26e449489b11b7717746dcc519011133ce679891c9b6f25dc370897498f331e44cd4db5978a14b444c893b0312248a6d9c47512e920ce13988329b6323cc45b892b135226cc03c8942988327044d686e113692f165e28c409b5f26440e3899285a30a5c14e82d1017536b623a89969b57289c48c4c7b84e63542627cc4f15ea0cfc63d4da9936212944c24da780ba017c1984b6f81d2277401f49e98d92357a421c84311a9204e19a881290031b044f488008f8f136c26b800d0f8d) (ReplayFast.packedGroup 6 0xb457887ff0fea08042b083b484033cec56241619b2a3f640b0402d9b2a08047ec802c8537103425f42018536080406382d700720b4406382d7005a064c0eb8c4706a50b461a58831167e0d6c55a802c84030a6c6ca8abf0ac21564063855f05ae00e45e2802d0896064c1c683a507421f341d181d700be20c4260834909c208046af843905a2176c17e89fb0faa20dc714897489833d6c1e384c10872135c7ed4d9585ae02e40ad87d88537031c16b80390536112a59ec9bd135e27ac4db49fb956e2a047ea89fa889700b40c981d710620ebc1e5844b06460a5a14dc2d7167a035c14d4b3d957e15641d083a5071a1584063855f05ae00e43ec80b91fae00b40c981d710622cf47ad83c71b2a3f6e23a8ee89b2b135c7ed4b3d947613846ca8c47052e2f146e682fd167a3bb41e2848704f62e927edc457079628442834fd983260c9c1684abf818e0b5c01c802d032630bc55f800d075e2b127ebc3231e060182555c6b315553f56243866e91a3021c041826703be23441bc446f858e09e42374285956e349c5408513165a0a145e44fd38cee101c2874fd1885610dc28649e58142043c4f24fcf89722a127e6c949117a24ca349c6910d26052a0feca1f0a7e067c0cc81fd07fe01827e5c6bd13653eee7dd897a9f930894115837e9f8f067c29c4fc583c63e527e1c5990b361bca3e2c00d0f8904be2d1812e9f8330ac12a86989f7f111c130874b0f3d3bee0aa8efa907720ec4a34e3b9bfa38ea748cd291d222f527dec5e91f7938ae3598e2a9e5b29f40ba81c29c532f144a78f2d1c51086e07c82ee83ff086c0ff4fbd837223527ddc969072a2692714ce291361066e0cd80609f4f09ec79f433186f60e046bd8323045604841984e299c523e9a7dcc995132224d4513891c9cd339a44bc4fb79252167449246e78b3a14443734fb5934e2b3c4d8453d8ab214f27d9c2bb058223e23c3c2d70f0d3ec60cc853e9f5f08641bc4fad8456174a7d5c9b90a26269a7d4c34b0c161a7a393c72713a13e9e4d58b1d133d088e1be822307012ea60aa8ba89f4b26dc4d28593138536465dc8a969037364440d4b7d96fa1a1a7d1c1f105f13e862ef858b0a263a562bb8e950d113e7e35d8bca9f3b09cc49b4f9b92fe25b47ccc47b1221326664c899c9e233c444b14f378d863cda7cbcf81121d3e5628c85789f2709cc7c8c1b316d13e3e0d985e516d13e363a385c49f1705742874f8992fa3c5c4b54f87929a253c4ac8953038e255a7c2c58d1c95047e08f83829f0733d42b24e49937639244a148e984e623a27c0c9071216071c48242dd85ba27727bfc3490d39334e49c89431282334c49b4f0f859e198a5bccb790cd527ce787897490cb219445388e313e53df642e889f11b627ca7bdc40d0ba93de616c89dc8ceb1aec33a8bca9eef25dc4ca847712113b4e76982f89c033804231847b12053806231895e91fb164c49d446388c6256c23b88fc88c711cc70043cf87a20f3c20184629eeb155c1698f3a9ee711cc4b34f7188e625827b7c473125d317e62f897e96c72d8c4784c5f978a26cc4d4899d138225b462f89ba96d32da43444d0d9a1a19ba7abc6c51ead3db613f86d49eb73d6c4ba4f6b88b219425f1c5c317c53da602e805b0ba90c6e0cc8ede86330c6418d8299033e02e40304f678dd21bbc01a818503a53d961a8869c9ec7158427d4f61874e0f227afc27317493d761c1824706f93d6e76d897e98c3155c6304beb84f62faa7acc297033e36927abc54f0ccd3d5636482690b5e180c324466585b2199279bc55d1e6d2b26361855b08ba2b22571c34b15c53d4e16d801c9ea31f3c4484f4f86961aac7a6c6070d35317e2ee8c5e8f7700343dd4f4b8bba25da7a3c40708c53c6e21586989e1309ac0cd8a7c9ce31f8c381415782ae14226b4c39d00c116862d0818b14492f566948bd49617139c12046758cea28f2569c5511ad11e66192879880af09e402b46bd8c2e3c6a196c6bd065a276c10b48018d82200458588628f3b2b4c3ce4db58a4a36d2730c0911ce1364e1a28e608d2f1a4c34b4d89824e364a5b7caa716dd19d633a8d8897571b145d540038506000a65ac51d1e8d14062808cb49a571b24695483584ea20d20f7c05b03dd3c0626f8f089be317246f84e2184ea38826bfc6b51afd3b3635f8ecc9d471acc7804b3587ce3a8a3e3c4d90f8d2a261f38a88827704ec59a404f8456013a7a4c275095a2bdc5c64a7d85ae29f27a3c5e9036a151a7a2c5e713a13d0e2f981b91b813d0604f8e2c9e7f2f145e44c5f8b16317a79ec6510fae117a79dcc2f033a07840ee8267038530be0cc8c2e9e7311dc4a54f3785ba199a79ac5890c35093e12781bb0b093cce16a8aa69e631ab432e483b92e624c44bc883b12313ba64cd899113263ba44ce4edb9db625ca797c11901753cb613d8af69e57103420286509e5308744a74f2788e6258a792c8170ce138d671a89c09e4709440e14f21937e17944e34f1f934617944d445d9881a176278ec59d1799389e71389a89e37382c2ee89ba9e3300340074f1788f6243a0b5c16b0cd538fe71f89589e2b04040304e3f9c7e254a789c339128d3c464b285ef12d930fe61f89a89e1f25dc2f7897e9e1b0adc49f422d833608b2785c34b069a29e2294c11b00c10fce1f98528985330a449b4f098d6a))) (q (q (ReplayFast.packedGroup 6 0x20dc35b811ea02340344b1500f8972218a806c47b120d402e23d88f6823f0b3c193811f0cf13f967f2896ea01312044834f139e2625fa803c95d120211ec4b75005810a020c30a4ca9995224da801c98515d2246a6f0c95904ea250a59ac3391bc120c62e0854f0d6e20c23bdc6af0131106e20d81eb0e7e1dec03a84d3166933be6b7805d024633ba800c15f0d920e0a5f1c55117c5175e206822906de17142eb4fff84d20d2c1c04ffd95021d04337849305fa03ac17b4d459246164c48f4727881a013c3934ce993b60ca46a241298b6e04a46744b838bbe2e0a7eac2bd1f2127e619389d98d821a0214dc67b053619e22dec32f13b10e7e35d832713f20e7c37842278b7a089a5a5cbd1092118e62ab8b4a823f0c9c4338639023e0a620fec9db107d04a67ea867e801717342db8b1f148a002c09481fc89bf137426f4ffb8ff211c27fcc6bb150531362d78c4c9fef0df41c1824704e10e7e0938e08844f16dc522867702520184113839e8b7b16f433b8ff59426096e204825a9fe7078c2c144df89be0032243c99d116a25b422284868c071804301800c90af215c33544138bce104c30d4ae9856e09cc5918ae913f92cae13d8b2a9fe316042188584880316042c3840107c13fbe51c8311059e025414c8f2f05f13f3e0a4800c9c032abc7004ad185b6198a0b7c2d917e102962888391072e00645b08acb0bca2b443fd8eab0d0e05bc414882d0e821d3c5ce84930922341405284190daa1cf43c983df0b16392c50c8b1314051ffe58f8fcf0ffd362e4b3896b12c2071c4b14abf97e200f24eccbd70cf10d461a8834f001912f606d84bd0d760b645f88c011c0123862648b7a8e4f0bd46c5811d00c10ef613988e084bb2afc4d840e58ef2267462b8993133a2d840d682830a4a0ecc0e2803f0eb61ccc46b889b03660eac5ad854b0ca60ef412e825f01ca240c01982bd039e187c393819081cb0b3c534899d0eb61e941d2897101ca02a41db846a81cb2af41678b6f01ca056c0aa8365017e03f468789d912950ef64c9899d16c206cc2a58b5b0ca60b3c534899b0e663fbc15e8903074a3fc40be83bd03993fc6623894b161a0bf414b4fef83661d6c39981d113fa072c019833902fa240c623894a9fdb07ec17c4feb8bf60cec3444fe9893e215c31b4efd8d923bf274cc51b179138561a6834b0019033e26d80ce99b7336c70a44539d322434229897a9fcf19ac4e34fe5899225c27f1c95f099225b27f0c9a9132213244c14fdd868e0bca7e0c34700193d2e03084bf04d63ae278cc2c1122134b636081591a5a0df2736c5df137938ee6bd834706fd387e4bf8e1d894a263a6f7c97b094a262a52cc1b314b133c6360886306f92fb64e18b7d1389086610c8270978f26b470e8924806300e40184aef976228242604ad98e42205a216c24d1b96161c2dc842c9583138c270800c952b00940138b5c84871a1c121868a94f30b5c54a4a0d8e761b4407a8e2c9417111424f816a90d70d2433a485b8b6e20c633b8537081228323ffc67b09761bc210fcf4b12f102061678a6880ff1aec18e86790cf610342e6886b043e018471d812702ee216a03ec08100fe01f4006435594b61c841aa45cd863a19e433d8a4514da173408e8dfd033239b23e5c6af0f8f2b8c59f87bb801a0d345e347b38b3a18da3d7c4d91f811eb63e5897285ff0a3c145810f042a0bfa260c2bf036623321d1cae10bf2107c2a5425b8b6e33c2007c00f063d05065c4849b02fd00c622e855f07a100ae137855f17d9003e3f484c0801b00343ff800f00563c6401886c319821eec23d8c010f6500c6006800f1bde2b6427284730d562abc3dd402b801e00ac0188ad908ee0b6c3d94031805600340078def098a1f1c0a082db14fe33143d9825b08f609cc3dd86870aaa20ac3d78ce30f5900ae00786610d8e00340078def176e1392007c00d005620c453c8031001e37bc26287ff08ea11f456c87b30f8e050455c82b515dd00c653c800d006200ac50587ff08ea11e456c87bb1bde15442af8fdf098a1f1c3d783a30f9a2b0402e8fdd1c3d3f7e22e83ca9fbb176c2f788a90f89282e53c800d14161eec23c87fe941729e4006803100560f4422e8a0b15b1206635f88189fb704a42614fd9880610242854fd785fa01627eac4091bfa12fa79dc3d90be215da796c6c70cc9324620d83de97672ecc6484e29938e13244c648b5916a271a6cace0112e1228645089c69ad3260c4c68593130d31f62528e7695e313642824abf938e3c8434343ab83660eac2f3854a956b19ac33783eb020a35e24fdc953129a2b444a748c9930a13244c948378d6e19723fac6c5180116fe2cf88c88b571ae460044c18cf616fc4ed4487936606cc15b827311e622dc335816b103a1d6c63e844b936606cc5ae443997a626ca1dac3a90756274a066c2730f921f444f082a90eaa2d740e780cd051d0e96243898d133612744be43a189ae363a18fc6790cee0c7c4ed427788ca09dc2d582018a422f220ebcf091ad1058616b80391e5a077a016c02d05ae00e43c3815502c208040eb8dee840305840168d8e82c30584016803915e2080458485590abe158427083c71fb63d6a1adc98513060b460e38988840300b43c3815500720b5c0eb803100720b5c016878702aa08040ebc19303ae0032100c03905ae) (ReplayFast.packedGroup 6 0x252c47d8f310d5a3e0a3fcc947128a1fe45b9c47b11f51fe63558c008f5f0b6c53489571b8a38fa353c94705b611cc55389448a87194c2a182ae8b931a9c3d786a709be17246c18699010a1fe42158b199abe032423845c98d4e137c70a869c827f09bc22e855f005619442d885c10b92219c43b8efd02ba10dc09f837f04aa00321b1c363163109e613c80af051d1d4e45e87531d052dbe2ee8f9495f70e6c2354a498b1a177c5054a2f913a122c33546a38d461a6a066c2bd0199104e288841293cb00544f2442d8c1610b2464c5191e7520f648d84a5123120d650f8ff08f2b11441d783c88cb735ec16142f785ee263a12ece2904b9121e2ab8a7e86d73de409d4121926601b44a441178242045c7f642fb8a46242a17bc989130a0bdc4c0413b8b1216bc57d85b70f9604ec4ef8555043a2a9c68e865d06be20d41b582c396fe01f20bdc91b1f1e261209dc13b0f9616dc57d85bb143e16e42d7858902f60b0c17d89b31286263c495897f094a09cc15b866b196e27f217dc2c302ba1b1c243806d05f625d44b1894f1af63fdc16d900c890f24cc6528c7d12610bee16182fb0bca148c02942fb8d8e39dc24d86ea82f704ec3e585b715f616bc0bd82c3938e25044d889291e422dca0bdc7cb0b6e16bc09d8afb0b1208740bd82c285ef33f44ae417b874a05ec73b866b194a207440b875b14b61a2c13982b713fa232209dcc0b05ee04ec35b42c3890e271a09dca7f05ee302c19987cb15f616ec50f85b90b6e16bc2c4813b1af61adc0ae865b04e2091436387950dd504ee1998b6f02762e6c0ae865b04e2021c2308cef0a1e131424d8a2f107a0b0a09dcb6f05fa3f6c0908a4907020ad417d83a5027628ba17dc2fb0a1e10a42844a4984b209c404384610a1e29247948e3519b228ba17bc5af181600fc19987cb15f616ec50f85b90b6e1624291815b05b60bdc5b7833106fa096417e81250fca29247948cd91bd12dbe3638b9a85ef0b6c6bd837904e2091417b860d16dd302e2aa83330f962bec2db85af0b12347453f8aa700fa087432e836b16fe20d641a894a8dd7057437544879382250c243892a96e709cc15b8f9096d72b047b2800c96cf066418d89f71b9e070257dc2cf1816198a41ec83d1c4905ee48e817b12312b7648184c9120128be4e38957136224a44878e1304f63c847ea4a219b5225d2110c38304420df250ecf21136120d66f48a1d058725644bf89111256250c16180b3106928766fd84771c0223e250bc2cd063123860af85068fef10341be837b0246089403042478dca103433c4221848e0882291c9790a46259c5268e648ecb127c47045239312300416d8523154e268a291c6bb137e1b1c4cb849f0a460b6c4d68bb7138209cc45585111ec6249415b818906d20c245e4868f83661cc43ac87d51052072c09b81b107463982320c1b3056e350a291c2db176e270449e802d135a2a9c5348cc5134626fc4cb851109922fac71f87990a46025418882f90acb3f7407e453182ea06fa291cc4717d6254a213c27303122d021b4cadd05150bd63be87850e721bec0268a0309961282128c993193a2672127c9bb128627044d48bdd125507d64898d511275069e12881c082f711cc48b413d80a601f40d38c011be60b6c62186c70d8a198c7748935027a00fc10e8d811b86252c06381f503f600340e0817b0a623fc20f7c4d90d31069e0298c010d8e264a09ec5571439014e02986b682772e9c672821d16e63432029cb6700fa29fc3638661056a0b64029811f0a9e3e6c7c4813b076204f426284db001a07d45d3824f02fa069c02f83e103de2f1479f86550eb21f543aa8c85145e24e46258912849f2e9c006807d1162100479f8bc50faa20a43fd8c850eca0ce4595868f035230cc0bd81e31d0504f608f86c714fe11c4510813d0c82143422d86451fb62bea09dc08509ae115406484710a1a141421a837302ba130c206864c80a71b1c33082d914fe014c400856480a71b1c09d866105b229fc5b38052827702140ac84db1add014e2b282b50192014c23885230762109c1ae850d0a0a0da40ae813b0936285c26182f5081a2e9c29f824f02fa1fdc6f48de71eea207440b875116c2296c5b58c851d12250a029c56500fa131426b800d03ea2e9c6ba84010bb622c40be80531bd237ec7ba84a51b3614c424883d5049d366e3d887410ea220a45b58687128535d66ba8939136601b44a74d75974e39245218e3285f7369c1b48fdb1b3507d60fa834505f635d41794f979f2e24427bac8f91222380603688fa9ba7138430286989b2b16345054d81923a265463d8996880301f46c084009aff1824305800c988326444ca858b132d014e480898512de2574499805312352d9e35b8abf8d5e01f47808bf309b235fc5108ffa906f265c4c98995126a31ec48e48319312132462047f792f224644bb8d5112e91ade2318d9489f7155c27d8f7505a62afa2aecdd3128d0d5e1ec8b66823f37cc1ab811f12e90d5e35b807f023e20dc2ae883112e6246447f89471cce144415e8b2b06ae3c4a35bc11f106e156c2ae86b712b624644ba88ff126239747338511058600cc13987f68d6f047c4188972823f20dc2ad855d10620d5c08f86b706421ff45d38f3f0eb21f546428df31f36404453482b5067227f480589168d6f1adc6008e00823f)) (q (ReplayFast.packedGroup 6 0xfe449a443992f225dc4b7843912e10b4e7058a7b0d0e2b7423b82d2952f2624264899694f720a45408f77171e20d44cb4a29925226fc4a08c7b1371285e2ba89658aaa0b3c3e7cc2f00f918663e78cbe8aeb1554210c36b084114de4c384a512ed10c622b839d07a5108629c8537102a0e74218424f8d7633520cfc42112ca155430c824f142e14e429b839d033e2054218419f92ca10842aa8a170a6e0e7429c819f1b4a15d461e4a178842186409d824e8c3321ec4b24421925610844a182b7125626a421089430aea259450b89c7023e27044d9851103122d5413981b31792109c39781cb0faa18645ad4a17933a263c4d9818913be27047a98c3c93bf285c3d94421884215d44b289a9010221ec4e089b3138e167428888b5174910862ba899d12ca26a4040887b1382271c2ce89b3076628a421087d51502277a514c9b3036624aa50bcd91103910864d485111256152446a8421138e14444ce8875116e263c45a87b3162e20741c28bb9075a2a5c3c4818104fe1b424efc637131d25964bf896d0aea3482309cc010d8a285c02e86128ef70c0c68645758aea19764b2896c8b0b056471d45758d8e15d466289428287050c07e45758cba156c12787fd1382277c4d489b31256271c78e89c70506277c6d844318b02161421883e0887316343b243f9928235943b242d39b02264a127c9c11376093c40e8bb905a6250c21c857512da05bc4958a27135215543c883f88aeb26ec127881d138215d44958b610ef515d6514824f103a2ee44dd89c10aea26a2514cff9087310e44dd82d3049e20744b2896d1382250c5dc89df1352289c796892a92cb25fc5268f98887326ec4e089c7049e207c5ce899d12ca10e44b6496592ca05bc49542d385a624ac4b2c24f103a2d844dd89c10ef7376c4d942d389f60b4c127881d177226ec4e089a917e225b42bac57512fd0fe64b2897e849f25fc4dd824f07f21dec4b2ce6f02de26cc35d8a7b1c911dee4ce89c1197a271a1fcc9bb049e0fe44d489c10b16267450a89c70ef624ac4d98e491bf201fc2ae477b87f2158462f43f9933a155468b424f87f2271c53f86b90ef63314330894305b209cc127477b8aae26cc6628e4887f326ec4e0858d1c3a19aa1c7c38f07f10bee705877b1f960bec04b477b85f6382c04b89c08d7b14645d246a39312177c4c342fb9c160bec2ed8b730d462efc1a58ac085f71dec17d89651c161af44d98abf1102310c80446bd8d7a2afc44085dd12ca310c6ee496592c617744b242fb9c161dec17d89c112ce2afc24089968ef7176c2aa85611c162e6c6e68a291346270449289ad0ef615745e68779127928a62aa8dcd1736382c51489bb157e22044d58561124615544d089870f6620745dc8b230ef224ea514c5551736382c2b085dd1366267c4908abf130a22043d9881d17723a6c3bc8a28973726c44df85dd13712dce7e589c093f720344028a0714b622344eb89fa801f1ae400748e9860623a25b3c5df11e92b861938221052d2b2605b80051e8129e61ef849094a717ac2688ab89413127c73948b1941227f241ac47705f5184e03e819903f62d9c45888350c2517a62f48f4483fb0ca40fe48fd84aa38121a7c69b0d320d3c26f422782b20032005c00b044d21f621a86148f771aac72b8dd316d5199e334841d1f4a199c450887d0f4f1b143dd4667973619a420e8fa510fa1a0c3d38b9f174619a420e8fa5173621f436284770cce0b6c52947a78cd210747d2887d0f4e197c53c47a78cd210747d288fd173635a4252887d0d8a3d4c3d38b7294f319a420e8fa5173621f4362858914a600ec23d8b730ab611745648bab0c8e2c2430a42a7854e2f2220ec41d173e11d45cd48f18d9209bc53c441d883a294c23e8b9a8df3166c60286f918b223c253cc45d1aad29c62558c24883b2e6c64e84c502be21f436485890cd235a4605845d128a228420e8817100a016432c82fd056a29c453c441d894a30cc43e866914b61c84343868b0486124c24885db026210740158ae114f231f264ec87d0d923684605c47916e52a3622a8c0a8fcb2a343ae47a7872a3d4c16d8f37007e1f94054846b0f4e27fc3718db48f773d3c6e987ba992b09cc54388e88c6b0564364863508b638ea63ec4ab171204142494c338b4e16644d04c0b8d6639ea5e7c6490fae18525d1c55b08e62dca47ec87d0cd22f145d18a53173635a42528cc511fa02cc7ce8af50f4211ac72d838d0cbe117401d8c949747195c3348fa505b619a47d28dc510f9080613e820088bf101422f4b9f973e2642570cae1134216a44324ae18b36164c7be4a7995c2351453c82bf1f492e7e2c9899494f329e43fa8dcc973725dc2c9897296e725942c9896095c324a457082b712812b864948a791b9a0afc7d286c50dc523f647e893694f329e449482bd121d29e66a282bd14a724242c98904946f137c34f494593d2383c26f402195c217e401047f985761ebe13981368d5b17e452945c982be1b2453c455d8aba1ab42aa8a7f128e17246ea46ad928a251c5e7894b0d8e30045b946a78a9e28da2e4c55d0d4e29344a5455d8aba23ec4a78947129a144479c847b128a33144968ba715ea1d341de8f2d173d15762ae87af129d1576356855d12ae1abc55e866510f62e8a2aec5c9129637cc2ae46ad928e1fe44a2847308f6) (q (ReplayFast.packedGroup 6 0x5c56e87411502082410d8bc9044619c4252897e84471484550421b8d920a0c254867107d625fc58d8491098a11e46d0896c841309dc083898e826308240e28130841309dc0838487138a2aec5408303050619bc6ef85d08223136c00641078006044410480b7002e2b743918a81060622f4337821307ee041c19c8e830262062455085711821041e2438003137a1c8c55d83030cd209d414182e1020212c408385d113320bb415a86c902be0ccc1114209890e044448682b9060609d424381111576243414680b312f5044655d8a81060619bc08882bb0ba204c613a8add016e005c54083030cde22f41fb851e822302dc54088bd04260c0c33783f7002e000c56e8abb104e0b142e88239154103e60af900108aa1f5c32787f3009e18a205bcabb04ea0c0c14880151786000c56e8723150222f433783f702220824292821b0db62a8438c870d06760b1c5e4857105d60bbc098809f016e03e219dc275090e2b740018a81060619bc45e83f715760a4400a82090a4a044410d8b75154108e654088bd0e4609d45e483390ae23a0a10dcabb06062f0c15d8a81090e09d43918cdf04ee0ce44e24209957609d41818291150219bc08888bd07ee00545e1848715ba2f2410482c7015622bc4d28cf71d81082613a8bc9150222f4333856915760c0c148866f02220fdc00a800304ee2b743918239113e26a4550820919be0bbc4cf809f0a3a146c36b86d90e321c3439f821b016f016405b423995020c0c3378111117a0fdc00a8add0e4609d43f684650db6308438c870d0e7e2b2471684a50675000e5408add090e08e443682770c2e25ec74887390e2a354c4e287e7060622f43918abb04ea000c3b68291015e0cec5e4821b05d908e63f38a8104ee185c45e859d15460c0c604866f0e4608e440a897f00061db40838e210a4e059c02a873c8edb005c54088bd06061db433748158472005c54088bd0b3a0c0c33783f71546302456e8723157609d46a98e9118421c5439c872b0a4e0cec14682c5031e00140b38e2e86772a046a988bd0e4609d40578bc901f204c440a423995020c0c13b866f117a0fdc5518c0915ba1c8c55d827517860a44163801502221b6c61086f30e321c3439f8ac9015e2f2440a821b116e08e44d9421b86760cf446c821a902b3a0c54e8b1511b11f9e5408303090e09dc30b866f117a0fdc5518c0915ba1c8c55d827500b212ac6f7897f10a21b6c610870d0e7e000c3f38bc305220b1c56447e795020c0c33784ab117a1db61fb8add04ea147a29bc98900b225e2293c30304ea0bb4710823b02e1147e28a8bc886c3136435a8fa90a3d09de293836104ee147e35a8b3f1e02003213bc303150209dc28f436186062a0413b83610a3f14dc33743618a4e1ad4571427784ee0c0c5408c09131222ac4348a81060622f44e9866e84ef149c56e8abb15020c0c13a8617117a19bc2c483f706c215a42cd8667102a1db4523828d0ba23f0c02687e704ee147c44b80591125147e13a89d312de02bc28f8bc884ef166c1fb82768edb1ac414182b5166209bc2a98a8d0c92181c006834d0ed9274e1fb8add060609d42908bc8902b2a04181866f090e37ba290c5210b362d523e2c37b1b4e0cc229cc8af10da274a1b0c27506c23cfc29386b10bfe07ba1b0c5270d62121c55d830305060d840be8bc3102a0aec4db43618a4e1ac429c834d0696003426f8a8d08aa0d8428645398a4e1ac45c68ea31c561a7c30287c50a721ac40ac8e6a971b136429348158bfe160440a8b798aa6324a5bac3ed135d149e540852696ab1c8c62d857118620bba28ac2131b2e01c2243c48715020c0c28a898f00b225fa28aca810cd22afc28a4b1580de03e2243cabb1502121c4b78527149a23a448045278cd214561d28b8c890f1454540830305060b842938973090e153c6638a7f12e1121e34186690cde37ec24383a48a4f2a0418180588a2b2a041818669162a21844ba88a3130a288433885930b4e16a456e872315760c0c13a8c1108ca14542938c311c5a32c46ad4b1584ea306a4eec1c713ba236a56ec8cf15022e3425288d280e3149c0384a9789562e2253dc2690d92057c8008381009e366252bc05f00b6130a233c9f107d60fd4233846a94532dd45c74a17833e24ac16289c492cb0afc49548b5916a3f9a43cca570c490e6662a8398883f0eb420c841f09211be62cc86f890e311dc7cb46df8b4e2c547534439838e2632050ccc501410f9e0e3859d1b5219aa050c24f033e0e7c7ad8ee9074a0fe421c8569014220d414183e711b6260c4cf891f113e21742f28b7d0d0e0bf44158829105a38243d28b6115021d045ce80a9035a04bc24984911a1611ac55a838718610f9e0e3859d130a218446f88a30cd6215c40b8721030f124c2ce866b102e296c40e87a50d0e1a2c12185eb026227443b3818707ce0e441ef4187962e11ac04f8c9e814321c449489a7137e26344d88a1d04ba14444158829105a2ee43d28b610ff602943a08b9d0dbe3ed40d6846b0926124463581870712106405088788873067c127839f07f20e947748f5b1b9a2de44d389bf137226344d8825d0932029441543f99dd23f8454b84c91c52071c4c2439f864e1aec1cf82d38b7a0a6a127c965049e285c1698a2913610b4e1278cd50d8e0e9450b8d1d033e382c21c82d31266) (ReplayFast.packedGroup 6 0x10444574527847222bc20e84670d821ad445981c7116d119e11c88af11561b2420ec89b082311d44494325859618a42a9819d064a214a10dc027004a19644068805140e086a146c239115e0aec14642ef804e00a471e428d851a20144f08a9485db08e445782d9804e00a42f28c690cb10a3611c8659115d096e687888a847308e401380290d8a1b1c455889b0bca152c503882d0d0e132444b42398d5e22da10dc9e11ae23aaa0fac01d093e18dc3378491092608541f581051541038613e8f6c81270e1c3bf87670736164c1ef4049803a13442698659100e2a0465f8059042a12943a087a30dfe27443c0876701260124087810508d6125c23c838707be2c741cd4093803a1c5c3a087a308cd024649e81f5127102361a586b31e99019e2f78b6307123a52032c94712ae01644a440458b62047c35f8a33127e019c03280450cf1019e2d886bf1466047c4d28677148a216c431855307fe096a032c11f0b621afc4b48679023e1afc4bd8395135e14442d88a33127e0c5c4aa827500ce01941378af5124e1f245a94067823e218c4bd845b1bfd019600e811f062e255430b886300861afc4bd85b1146624fc13a83e305fa26bc1ca85110ad221b445780651bb227142ed8c1115ea19543ea87c90e361ab42a285470a5a0ea40b2818b1862283466e82ec808b218c35f85b1023e116456989a5008a249c2af8ade80cb218c35f85b10bfe0bba022c189008a047c18b895504ea0bf457a874d056e0a2a031c55f1925011608f8b0e8087262408f898a80831e5c1ef401d811a23ac00e88bf05b201045db88f280830244477801d117e023447582d90082197c4734041811a23ac03180650086019c020804519fe00744ee88be8123007445f808d11d6023e16c8a68811b02340d4841100860114031806500ce010432c880d140e0244432808f114a237a047c4110cb2201c04788e70122024c4798043008a018c0328067008203847be808d03521044359834919fe210c2ed869a8127010c022806300ca019c02080e11efa219428988c704f62f22048c08f11ce1044021804500c60194033804101c23df432c880513c202340d48cff1086176c04888c7119a2c4447983330d661a6a048c043008a018c0328067008203847be8411011a06a467f88430bb605e404788e70cb220144f0801d117e02441998f23055622b4139831511860be408c8f048123010c022806300ca019c02080e11efa104404681a919fe210c2ed817901220c544274091811a05e4179408f8822010c022806300ca019c02080e11efa19644068b9d0122024c31285890b16238c04785db051a0232070c08d0822086c473823901c2238c32c880d173a34142ed828d82f21602070c21b11ce018c032804300ce01040228cff011a06a404880930bba03844f542398b12086c47384110122024c11c42238bba31ba10dc8cf051a007445f8553011a11e423e88cb117609bc01581d984a60582046c21b011a237a047c411044502362088091011e024c0ec88c7011a239c32c880d101e2e743e186230bb6179447988d306921a6c35086a90d6a131447788d7093e13d2046c01d117e0cec04688ba867709bc2e841d9803a22fc19d88ef0b6a239c2af852703b21b2414641d9803a22fc137806700ca018c02280410086201c4028ab7016e296c46182cb14c207647be817d144a162420e8c930bb617fc4eb88f28b6b104400e88bf0122024c32c8807101a02dc5ce88c30c4a16242ce8a8b11b50cee19d85b510c60cac32e433b8d7e1aa4473833b11e5197600e88bf14261974473855f04de219c7b5465d882202440498659101a2e743128d050b12176c2ee857f11c516d600e88bf0122024c32e88f30d5219e42c48527101a2e742da862511cd16d6354855f04de16d45798e1506fd1976208801d117e0ce452f88e704de1afc2da88cf070611f416b88ba8c53067414b413f91e204fc2e388628ba30b5c520433b88220cea2b8c7270cf1034e16b80d28a4f104432c45218d660c9c2da8aaa8a3f126c2068b9114dd121e2a98ad68823104410dc21b1195104600e88bf05760b04461802d11750fde6748ad486771794111cc631a09023623e88ce803b007447582bf003a23ac03180650086019c020804519fe02440468659101a1cd4756401d803a23bc35d822300c6019402180670082011467f801d11de047c47381c504e60cec6a8873111c62f2400585111ef90bbe509857e84470204461401d85de230c66283f70e66104400e88e700c6019402180670082011467f848711e6071c46d8aa70445121e17787791185104603180650086019c020804519fe024404682b51d59088e11188ca87ef0074473806300ca010c0338041008a33fc048809307ed0bbe00e88e700c6019402180670082011467f809101260bbc1fbc7f10c460bec2f287cb11e50bbe399833a803b0074177433b80c6019402180670082011467f8091011a0adc75642ef90f61b146008052803b00744658cc504450076167801c851b235c23a88ce847321e432c422391ae11cc467421b88f2233a104cbf704c1067e05b8d14826309ac0304107833e041c796865d020f26740cf897f02de345a05bcabb04ee041c0988a17016e32044bf40b795760c0c13a8277020e04c424389c51256209c05b84110506087400189c1116e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6640bb808d01b2055406b80fd074e0ebc17c800d06ca0d2c350865905da182c7d3880681b305dc02f805d01ba03641a680c71fba03fc0a540d98cae00942b180d91c2a10741bc40d9875e363c06c8ac4804b1acc6e9802481bb05dc0b1805d01ba03f417c865701960f3c1b283a708e20364562856307fe16cc6fb40dd8196031c7ee841108e1023603e817702c6032c32b80dd011a08840a48fdd06fa0de4365863d0c6616041e7422182c603f417c8422811b0e9432b84e11582138c04682210d221004214cdbd1b9a2dda06ec46d00fa058c065865702aa037407e8ac505f2108c560808d0ac5108e272842f086e161c1e74197859a01f414b81971b4910766a686a088230e9c1b243ff86fa190c1bc43f79b0e01821e7c659100a278452d880d140e201c5408c8504ae228445a4365803a008c32c8807101a20145038a5b13c22234176827b13ae224419c8257026e108c0028bf485db253c4a68a591229095e00e80230e4609ec4eb88910672312469d813708462fd403a80a30e7e2f245ec82f1040e32ca06bc47101ae0a62122c32705da0f3c193802d059a195c576829701ba035c12283af1b1e2c2421483cb0a66158a122c3cf059a2bb406b8327052e05540ad802d048a009c272800d08e20a6c1d3836506ee14c403e819902ee323412b86590bb627ea1e7c3f7005a0b34570867305de16241228327004e2bb414b80b9045229b46d2840b080e05f432b8bc5079e19641d38807101a201455b8a0714b614ac4468fe11ca50fde0168245064e0b3432b867f15da0a5c05c84bf080a10241ff83f71c86104448e8993132a32646dc4411864e009c01682cd0cae390c32c880d100a2e745038a5b079e0e9c03e8199111a20c47298e7d09da098a1fbc3af079f0f2411c8562848b0c9c16686a905da0a6c33c815b039d0866122821885df0c9c3cc8ef285db1afc3cc829a8563263c4e3897f138226a425289ce851b0bac1788105199d098e19986850e3a0de2013c2bf004d09361668262830f007401184a50b3a215c335881714b61c845a68186839f0e0c1128ff68223057c0888ad48053295c7fb4027805a246423a891d02be009c10d892b15aa01a416681cf0a0e115c19180291eb2247a014c925005224a20e7c02d1236246423a891d02be009c10d892b00d224a426281cf005a246423a891d00d224a40af802715aa249410d892b123620f426284db09ae003412682cd06f209641248245051a3e14491428d801a0934146858918da2dea146c2f30b0624541ea8b4b112109361998255049a1a2c4148a810e822e3c3358491124616241ea858284b7057c166850904b61e0c26b8457001a0c8c7ae421b8d6a13642844027805a246423a891d00d2057c1668111004e24ac51d86b514ae115c1918ff6804f00b448c8475123a01a449482cd0222249424d891b0436009c40b866b1f6e247c131c2970473066403e4027805a246423a891d00d224a41668111124a246c10d8a5702be126c52d80271d0208e414686890fde0ccc5408379171e09c4124824504c50a36016806912520b34088892502be08e4344833306f209641388249048a38e4131c737124508e601682cd02223382013ca5b004d086e24d82fd06460c44027805907fe245440b827b06722c3452d87611a6e0bac2ed8ff31245073e17e831100b23d4448a411188ba27a453d806b89ae0442034c15f005a0b3436083f715c100a60e38920804f31b44eb40259d460032011c8a300d208e401380290046146428888a7113e0dac10d854b0bb6009445b85e5158622aa012c69b0d32372c5604023804601ac755402380d208e44438b25110e3aac3ed8883047201a4371887f0ebe0aa40138023004a0af40e7421b8fb61d7c15480690472009c011802500d6221c31c88830436073e0e7817d055e09ec51c855c843708e4518806880d71f6c3af80690472198415a8a9480d322bc11c802700520a3445b821b0c2e0bbc43f82ed114e14641e7806911060b5c3f28239004e009454a82af110e09ec16c888a80d301ac013802300d2009475587db05521d7c0e881cf0416098c3a1876305620abc13d8342879f0f3c15f8882879f0ad411c82ed114e146415d888705b200b429083251116223c459889f0cce09ec5a8889285df0bbc45742ed8bfe104210dc28d116e0bb410d887f0582196210dc28d116e0bb410d8ea511050bb611c8027004a00a44068805140e27842a4854b0ca6176c34d83330565086e14688b71156086c4478239004e00a401c82ed101a281c5b28acd0a96229c44f85db167e156434c869b03de0f3c2168ac085db196415d802d110d086e10d82b511560a3445b8239004e00a415d888705b2222c13d82ed16ca152c45385db08232cfc70a869a85db0a3445b8239004e00943ed875f05660ccc23f8c2b11350b661888f7f1b262b02146c2ed11560b6415d82bf0582221c441887f005a0a32176c2ed10fe0bbe160821a85db10741768239004e0094177875d101a343c4458659056a0aec15f888711060c4457342ef8472009c01180290e6a281c5568acd0a96229c44f85db0b5e193432382590aa6220c15f81d085db1174146c88f08f2224a12dc4db02ad08e60138025047222bc146888708ce149c44f84110d6a22dc17782ed0fb61d7c15f88831446096a208c89b0472) (ReplayFast.packedGroup 6 0x1206240895c86af300480342f792ba11cc4b7417b957e26046f984628017262c08f804300fe21ac51e8933020e162433a83330016261c69b882d173a0bdc139898b008637cc48082b90cca05ea005cf9f147a19d4199858900fe24cc0058983097a400a1a5cae91309092637189b70d5219ec33c8589137a26bc124834912aa02341a5899906ae18465eb829a86af177428c898b093616244368a6d02021c0c3fd87e30f6222747ca819703ce0794265835686970d2404689af1c2a0d341a589b7137a146440084df134a25ec5a8896910e611441d38b188493360c35486ef127e1a6c34e86111582092443746ef93321aa43fb89b7137a25ec4d782731aa21bba371c6a90cf619e42c487fd148a1bc44d281230dc624fc4bd89990de62cfc70a46f386fa26bc28884270ddf11dc49382d712191b8e354867b0de204740938a45134a1ff433c858914ee26bc28886ad0f9228940be829f059a336a197c127065e0a62370c86313b11a660f381e506ad13c63c58318810b02141d84433829210ca245c8b11bb50fa6126825b0f120fdc1d680c11ad9019e1938d4880030fa428c85e500ce122c5a680010fc21d3c5b087ef1ab9122e415882d16c22e746ae43e98a3217947478687105620a45b0874f0a8a106444e40678bca019c2788b4d00021f8c3a7881f0fde19ac5d6861a80031a64371813905a61e5c1b285e5113a3e54000881d16c22aa445282a10cb10006336866b0226081c1f4848b049a00041ee44f1905220b4540874f173a19ac44e861b07d213c422340678d3217943cd879f00ce1d2c3438ab90dc2392c41481c915021d3c130866d040e3e52371c6990a3217943448e7716c6297c74a882b105220b41f4841916c22a043a78b9d114a19b47ca861d0c3613c410381c907723efa033c51917c20bb409c8b6300ce0eb234cc5190bca1b8c4168d3717ee08ec34c8e388dc717945ce8a070c3a08cc45246dd97ee1872367c2fb0d9d1b6e0c2830910bd1b6610886d78226108a36ac9b7057624ea368c6670cd51b3e73689b68d9b1e343c485a10306013407783fe8d5b023457a45998b36166412246999c8e1fba348cb311e1a249a1c4c199188d01063a08a81074a2e3c335866f092612442d285a3020a0e2420c804d0081002e629855700150dd61ba8974839f1b1c16d815f1d72073a0c3c187133d17663d8881d1056124c24888910bb11a3e1e782448cbb0bb412240ab84b602ac1fb45399242071c48f40e184b235ec1bd40238046038200ec01d0a71145600e85148c8700745ed4639803a1be2008c023003a00422f4c023003a17a217ac023003a0bd21abc01d00460d5a319c0230d1d0d8e00e802306c5106e011801d083516fe00e85be80370074011801a876b008c00e83b48c53008c00e89e48bff008c00e8caa8bb3007455a42ff803a0bfa0c6c01d0319174600e8e908b6b008c61645b3803a27ba2d6c01d0b5916c600e8f668b2700745754563804639822a4c01d00461ef22a0c01d0046204a29bc023003a30c2299c02319ed14c6011801d1071149e011801d189d022e00e80230115148600e8023106513f600e8d7889cb00745ea44e1804600743e9446d80461502233c01d11d901e6011801d00f110b600e8c58885300740118c64884700743db41518046054220ec02316091046011801d17e9100601186d88013008c00443ff80461b421fbc0230da90f3e01186ce86cb008c00e89d08633008c00e86fe85db007401186fa85a7008c00e86dc8563008c00e86f480eb008c00e807484e3007436d4263803a3082026c01d0099096e00e86f2849b00744f84245803a1bba110c0230d9906c6011801d0ee9065e011801d162503fe00e89d4819f248448f81c71249023613d895480d3157c1e44065938a25544d789a50a222faa024c3270d520b4a014c9471fca2242013c2cd011a0444034815f004e00b432b8065062200a435a80490936295c12685630562176432c880514b6033c5fc827106f20ccc1a38689001a176c3ca87cd0afd033e32b84288093023403482cd0222019418880290d6a057c013802d0092115c06785070cb2131426b8807100a003452d834501fe0de44c789c71c3e08647fe4049811a01a4166811100ca0c4401486b505c2057c013802d06320ac47ad8659100e20344028a81173a281c52d80ff11c210ec0cb82210d1228740248a5f07ce267a024c02310d224944c489ad134606c4024422184c61a145e389a2832f0c44166868b06660fdc7d782f281ff131426d84d71ca61a2c00681f913cd01960468069004e00b406581970646019432c880513c203fc12680290d6a0ac47c3836513ea3122014c06902be00b4166802904b503fe27b84fd04b50196013808d00d2057c51d80ff032e0c8c01682cd0cb2019411084c511c2295c1fb40658cb2201c54080ff171214dc0328e1f01ba28820cbc08d00d2057c013802d08ae28ec07f81970a0e131432c88050442296c5c48e251c3d088640388050e82296c712892b131e25644d98e1f092609ec17189e2832f009c046806902be115c51d80ff0cae00b4065849b08122e2417e824d0ac63d841b240ff937e255c4d889c701bb0ce452f408d804e091404682fd074a2e241e240d98d663ffa06bc155018e038a046c19700ba0914013802d059a032c03e82970532)) (q (ReplayFast.packedGroup 6 0x19ac264874109220fac3378215092604140c38525059e0e1c1f4882b16c21e9441480e5020e13240c3816f0cd212b4235847308c6005416e896312ce245c2f2804119990e1e0c3816f01ca153c5688462859f00641c3804d0f0a0b3a1f4c0e5020e13240b7868708e6118c4b18c010bca1b144b342cf88e60e6a07bc09f020603da0c3c16f0086039408384c9095a061c415882915021d04335866f0922124c1f58105042a3dc4239884d12c6098c288876f0ff62fac139830c830f041c07284c90d0e061c79385e51ee5061e07286c51802118a0b7c0e502de21ec0838043099219a4256824f0142334c13982cf0196148c29c82b7030e071c2f281b316f621745be868716d216942d1830b105e0cfc1a08643083a346a0c3c861030d0b3e334887081cb0fe47bc83e901ca0fe41678575106d0fa61fc80e51e660fa21fcc3f9059e19a43bc8ee887f303941fc8991132614441678561123a265c2ce842712690fe6167899713221674072866913263ba42888f0f0d5e24d4213866512390b3e43d80e58d6e1fd435b82db01ca2edc4ce40e58086265c35b813d059e20744af8daf15a2155c072891c859f1294335859d13220fa4252866b0b3a26445c789950b12318448e82cf0d06257c3318c5701ca20ac34483390c2615721f4c3e9133a195c35b43e98d061a6c35b435d85fa221212ec0a504ba33142d5805284bb029435c866105b60294005cabf020e002c199867506721572005c11f157e1e442aa85610d72198415a80810ffa0974083800b136a249449e8bb1036609cc5e0400b823e2afc3c885550ac21ae433082b501021ff412e82fb020e002c4918f931275002e08f8abf0f2215542b080810ffa0bec5e2810706ba244c47b827318ce1e442aa8561123e162c48982731082047c55f86b90cc20ad412e82fb178a002c1d9810709a22bd43e4874d0c1e398c51281831cba2cbc1c88eb717920fa43f087d519022d9c50c8f4308350d7608f87910aaa158435c8661056a02043fe825d06ba3e74245435d823e2afc3c885550ac21ae433082b501021ff412e82fb020e122c0d98ba70d1a19d42628345068e0d74228800c84bb267c49089ad127226ac1398bdc814b1b8c0528cc1133625f405286e308ee3d4c48740a58dc625f42c289a70c22271c4df86ef133626c412e83f90de6002c1d2882b014238445dc80a514a11bce3718a67128209cc30886ef133616144d389b104ba14445f346ef8dc63cb430886e30b0a269c49480a1128209cc4d88a1d175d1b8e4b5897d08e6266c5268f88835f17b40d78b688893105c22445338a6614b2224c2ed08911a76223804d0f3d161634e896b0dc616144cd46e392fa1a744b58a4d1e2d1a76308869b90f63de412746578d5e3352319c7d50fde2b3c502841307fe33ea308c0970c2215542ad87cb1362269c2b08929137e26e46ed87d5156e289c3bc89408c2325ac55f899b188637422c2c47312f910e65f2866e86b71cec1b2434b8b1a1f8440e8a2e85ef02bc05a868e85b30bb42cc41cf858a073a16ac55f08b20f4a0e7c18914d505ee2ee889d1f2a31ac30e82f511b901260d989848087002c3e582f7123605ec4c1800b0086073c4c68049126626244c38a270f9228ac6ed89848537184433c4049957e0a6c02441cf839e1f2c00541cf839e24cc3bc800a844b0b3c35782d8839f010c4c3898902f6260c2ce800b157e260417b891b144e27fc40f8a1480871e9c005c00b130210e44c281cf0aba195c1128043131a0c0c17b891b02f6260c1458106844b185c0058981198a073c08382f70241073e11282fd05ee246c0bd898305aa24cc0c481cf131a0d2c4c4859d056e2eca1a5c22505fa0b5449981cf131a041c17b891b02f6260c30b89850517062413982b70516298c55d85a90c65089616a893305ee246c0bd89830d3616241128333069508961ad800b13021b0c112869b06de05742c2469b844a1a7434d834518191a76005898106b61b0c1128603068e05642c2c98506fe09642c2469b86b6002c4c086c3090209644c2858585aa24cc17b891b056e09cc0bd8983031214440d981cb17921cc2240cdc908aa116c2c2800c86b7073c1ad42d582f60bdc24082d51fdd12060bd800b1302073c4c68107130626140e389890d861982112c00b1302089421cccc5126508964c3817b1306073c4c682f712363a6c3e48a2b020e2ec44c241cf8016260417b891b02f6260c32b8043023e1ae403f831f001e24cc4b789870312289c3e887551f3e0c5c4ed8225039e0ef4480400b801626243628c01120221ec240400b820e05ec4c1800b08710e7e2f583648017139c35d800b0aba2af427382f704390b46168839f0d350a6e08f86bb059e0c9c5708b1f02460a6a1cfc11f09ce05ec1cf469b820e0b4417b811f09ce0484005c6570d76002a168c107131a05ec4c182d110f631d233dcbc90c650d6e4c6810702f60d6a17bc96f05ee24047b1895d0cf611cc4c0467b85ee240433d86b919e919ee17b89011e6e262455f810702f6260c21cc439130913a66b5868885ef11ec23b895d1e5a2602168c2d1130905ee7bc817b0d8e260436286af049e0bda1abc24d08d905ee1ab87cb130e05ec4c2898d19aa25741ab8abf130225bc65c84e9131105ee66a817b06af0d5c561898886af2a0c30b824f06ad) (ReplayFast.packedGroup 6 0xdfa281c3f90316262436483870df21a021fcc18b13121b2443184b908b6171c326836d0a1d09de364827710c612e422d85c70a160db432642778d9209dc16f88670c7e1d1a16fc45b0d9234ac37086450a0509de36483870d023bf4433418b8086262c31989330c2e0b7c4c686c107f2261c31382e1100207bc4c1898f0a26162c35182771692283c32c8ab90306062c403874f0d8a23d450c823b0835189e313827785be263436082770c6624cc021898b058a0b1c48d890106521e0a313c2df131a00443138d83131d189e1fc8949130e010c36c898a87f30b7c3fe898c85bf0b7c1fc898e85bf0d8416f43f985be0044319885509ee0fe44a483fb93ee01f21a7c043131617bc42a86870d120fec36e834e87f717bc259862713090d3e126846d18dd0b7e4c3858d002218cc27b880715021d3c6048fcd05fa0bcc4c281e316dd09de16f898d04ee010c4c5898f0bde10ec4c285e518de16242c689870afe10941fd83e084ef0b7c4c6863312661ad427b880704ee0d3c4a444f78bde184216fc61700221b0416f88010d3e1ff427b84ff107e35247e98fac85bf010c4c5898f05be107620e890085bf185c21d804313160b7c319893305761b04008815f05ae04c41be840707f60c5c4a4857f130e1b6632c8a5d18e10b7e31989330086262c15d86c10022048418b86d905bd04c6360886319e20dec0ae81308023010c4c5863312660aec00843298d8212ec4ed84b906523d2a008c04313161bbc4c783330c6624cc2738659100a296c4f0868904e604dc60f80108df33e2c43346f58972101c34046c580861b144c546f3868a3f02377c6b503dd000e0018a4e8dc7168c32e46d984b2010c4c589890cb220345ce8ceb0c451b1652f89848d57010c4c585ef0cb2201c55b898316062a0442a89870cce1b4459686ab1a4d1ae613782cb06f5169e2d3824c8d572c8436c469b82ba0dba346c4150a9119d636087fd1466019c1148876890b12144ae45ef8bde25ba331c5b30c3917be2f786628ccb144401083628cc7198c49942878a560a1c336466380860aec4c5466184de400231ec6b10a7118ce2f7896e8c4f010c4c58659100e2a0442a85e50cd631bc1f786d68c2702dc52743e78a3a0fda02ac0431316263c4028a5b13c209cc69d87f9130a201c5408d53101a281c39a885508f211f402a891b0db606cc1d182ed0dd21d0c1228035025e349202ac80514b6010c4c5898f0cd227843fc82731a7611d4008833308fa24044c0815f08f225744c288071502354c55d8855038a0b5c5fd85c90fb202fc4c480a916ba04bc1f38aa3051e06dc02a4611808619644c545ef8086262c23c847d12ba009c48045ab929216161a48bf28aeb01b40524557859635ca29ccdd30c4e2daa251cab30c35015602a825a8917010c4c5841d88fa25ba009c013002e074a10dc15f04350fe64038003011624ca1f5c6b104d218b451b43e984e62d5a1dec0750e910c6e1eb84a309210b7616b880a8483382c120831b05ba212a18dc2dd1c16176c341832710c60c5c5de840509723a5c6ec825104de2c2a120c31b0bde1a0c12083bd13e50c6e7058ecd023e30e435f8683063639541f4886300c21a042c485c1187e2f144e4879912710fa670586bf0d06171c3408327062e2ef474b8b0b04a2057c0bf431b9c16047c61c86bf0bb61a0c13782d71db2218c2e380630c9a3c4422d847f04a10906705811f18721a0c12886bf0bb6090472a826f05ae3b6443185c700c60c6a120ce0b023e30e434186bf038a0fa42e38681064e0c5c5de82411d2d0fa676686bf10c6018434085890b8230fc5e289c90f3224ea1dece0b023e30e42ed868302be0e5423c8f10872b117456a83879be2276a1b5c26f1d710d2e1bc863d06f90c6e23f8f1085bb1a0c70588670976094408f8c391d5217bc6d942d18d92154c1378f8d192507065038b61105a0d2c72940e587ee1e4a036c06d198a03920dfc00d08aa135c4f440a1872a2252036c06d01ca139c09e406d81ca2afc34d80e5198206fc2ae80e50cd22afc08380a11e5a01b455f8cd28143299c05041bf81ca33040728f2d05a1069e0df81c1034e094c4fb42d18cd203941688043094a2afc16e866719a62f147af42dd8cd203941688abf19a6041c16e85390636267c1f381890d8e20746008751077a3e5a18dc2b701ca2afc0838273008612940e385e503662da43638333190e02cc68682fd05850b7613989ad0a46242c4d189250312144454383bc85a32afc5338cc101410b3e1b5821580fa07ec18d858104a607020c3cb61069505a600c801508d50026288800881cb03943bc816e81cb05a40b780e50d5e310c66a846282d305bc357818702d205bc02180e5042a0b3c16e8961134632e416842dd8a223adc40e87b31ee50b3e332821502d2061c0b782cf1f3a247c4d18d5105a31f2c4d042cf81ca12b441a85110b3a3d7a10ac169030e05bc07284ad133e26b4139859d042a2e920c3c16902de08541398186842b1f2c5e2418782de039425687fb103a1eec2ae83030ce21f2c333416982de010c0728939108a30a449b8009127a1aac5578f6e801312b43d984730b3a277c40e881f15022e9458b816916c22e7477c827f07220e5c00483ff082618cc3cb83650bba132c1ef8fe882df039416880e5095a041c1f488291502))) (q (q (ReplayFast.packedGroup 6 0x2ae17d800f0aba21844d6899f120e24e449089ab0312289c3e487d10fba1d5447a8a1907ca0a3c59383db07ae07a40554119893e1d04540800f0aba34a452a849305ce3a6429b40cd920a2ebc47b409b8a22258203fc5790d3215da03cc4cd1729014e0bb81fe80830d6c0f5400f801e010403c811f014a199c03687bb020e014c5e289f312de25dc4ba891912e61d945ad89710faa3314142893080f3010400780790cd20c5c35d825d053501e6029804105c2029403689791eb625d448c8973044a01e4498405381b601b4052825d097a3e7a020c04101b63fe42ba4041801e0464066809b008201b4052807f0d763354029404182320044007897712ea24644bc8ddb0faa2a0409d80a50d7621ac66a8040827725e46118970823300440078abf04ba041c03686a712ee25d46df891912f227cc0e08b5a819b047c3dd80a5020e05bc7f28db6813729346f980a51a3a01b45688c430a9e0106083895b1cd225c44bc800f05f625dc0088fe514921a1c052882d147a2e7479a40338d761b1c0528a0b12e1003e0078033059e00cc020800f157e139c353824f027900ce020825d00da036a007c04104ba01b406d804104ba01b44ba804104ba01b40078abf020e3b6c3618973038e24647338851198a33044988c011cba256c13982b7051623fc1858309006603343208a2d0e5e030c515842911a9010617083f9014a01b406d8919028601044b981190a2224c472e8273056e01e44bc809b020e0a2c184867a8083050c1fc80a500da036c09d87cb020e01042ed85e50b0201dc4bc81f300a20684626404187f2029403680db0286399c42880111fca1a1c415882916c208542a7854b008225e210ac3f9014a01b406d813b042a2b44210805282870fe4052806d12e904661fc80a500da036c1888a391c12025417c82f30232050a1fcc07d147a1fa44238fed023a3e7a1f5c27707bb0d3c1b7c4c900210db62ae8954869f041c4e2432987b60f5c347431f8e721e3c0f58a890af50b7e2f38d6284af2a6c13d8257000a1042072c0e507b9010e0b6828c8023010c4c580110ade2602168c5470a96146c1d642c38d521f1a13bc6a9149508de2218d0683470c4414e82990596068a11ac53113ad009635980251a062b02012c6b315fa00920c5c3271031048603e81fb1fe1015621e85e70c350046021898b0022176c02a84c50242263c2f78ab88243136402ac6331266010c4c582bb03162624021898b130a01544c780110bb618cc499812113062e0411a8361130d08d632c8807156e16844068a07173a1d3c513858b141e15dc30e84131df23bdc544412180aa263c31989330086262c32c88071002263405b85aa80ab25bc09084f7131a17bc341863300aa24ca090c043131604840af841c82431b0411a818b0c6608dc18f8120846f010c4c582370652107211bc6c10a1108d6021898b0c6624cc2c48237131a1b0411a8611058a0b1c48d890102be0ca428442358b1208dc4c6818b131200442ed86331266201c406880504ee2adc5ce8a5b02ba211c53689871306289c5a68d370c1e187420a8139046a0ef410442778b1208dc4c686c10316262400885db101a20145ce8a5b09461b040c589890976276c4238fc9130e0ccc69b42378316262400885db0c6624cc27385ef0086262c5bb8659100e20344028a81173a296c551866d06160d3a0c5c0110d92062c3158277131a08dc24d850500221314161898f0c0e137a161c0110bde176c0218ab9131509de315862d0d92171c4338863097605741bf850b04aa052421b800c846f17bc0c5858900862ddc4c5418b846e010c4c586331266062c4ae88f112360b1422e80110bb63a744a284c51572263a11bc48b1201072e36486f70dc1062e0218d3f131503fe13784868093312430f80c101fd00463198933002209dc4c682df0092261c27b8807016e0b0c4a44049809213da058c45d0aa2191a024c0b1130a00440c5898905be0124168891b04ee263436486331266201c40680b7140e25245d8898f0d3e28dc70784ff1cbd02c6021898b04ee2634008818b13121b2416f80490b8a05741bf83eb131e18fc2c485ef0cb22ddc402849b14b6142c2628c34809309dc4c684e7130602c44ae8049130e144c35540498c6624cc13b898d0022062c4c4898309ee201c05b8949101a1cd416f85ef0d92072c17981f909020964137891b031201220e5c633126600440c5898904ee2634058895d09ee201c54082df0fda2adc36484e710aa16241b7866d0cd605741bf826f1236062429d8c8f0dad02c616f818b131209dc4c685ef0d920044319893308ba00ac48d818906da201c4068805156e2a0455d80b70e6a296c4f08e9b1292261c1fc898f046e14ec3f6848501620dfc12c80498092072a058c043131609dc4c685ef0c6624cc42a815f02b2240400680b1081e09343fc8364890b1b241348e5f0d3637221fcc6c90d3e08fc51b436d8c6624cc0218c3713150b7e13b898d03162624319893305be116c6bd8949016e201c27b42df85fa062c4c486c905be1624027836d13063e2c2e2436d83162624008804313160db448d85c900561214480436d84ee26342f78633126606245d942df85fa062c4c48277131a17bc3648043131619341b68b890936143a13bc0110316262413b86c907f2140c16f84ff0c7e) (ReplayFast.packedGroup 6 0x11ec04d405188b61b240ac815f007607fc2a8839d016219440288269086a0032081c1010d92017c13684c30206057c0ff816388ba2e5a081c6c91d9638ec5e78481001a18bc72c850a807b0d44333855301da02a404f85890d9209bc4788ad7179e35ec72f803d02ba066a076c351015218f404f40a98156027c099813b0b120db404680a901da068408381030022024428c8af50e0e1d343848163036a09bc1928a8d014a064c47485c9013506d653a814282c717c42f9856b05b23612081c36d069e0ce4099808d1bc6024207bc32308b627a2077c2b9013503b604f80a9011a0db409980ef011e0894008858901da0ce41a781fd0d4903b63fd882b0caa1c6c2cb85950276162407682f105d6041407982fd048a1a9411a834e81db16d43fd882b01d903be400809e81db15b44eb40a98a2a027c1a88801020d00f6364836b0aa609bc5bc803d179e094c0ed409f827a02ac2aa83dd0ace004409980910a3215ec08f85910b1e04f4055849d06a2041c047813b0b120fb457a87070ff61f543f787a10e121f84076846b0152027c26584c700fa03bc2b780b5014a3ec4472839d150903be1d985dd0a321c545f082ed01de125c1ed85e681df123c2be80f6813f004424e813b0922124c04f81030652058c03e40ed8266024408f83b30a321c1c3848af50e9a12742ee808f02760e3423481c90922124c1ed83d907361df43c28be1009a0eb407680ef0a9a0bb40da8428839304cc048811f0bba13b403e8fb10a7a14fc0528143038e188c0be81c9051d179e1d68b648baf02ac2e3c55502790b6607880f305b115ee2bd85b5804a0d3a2d8c0cd0b5711cc055457b8ace0044099851f012115d605b8d108ae3078c6ac4041847601022b7c5910b1e09122b3c08d00660f740478273014a15861c4807c8a9f09cc05243dd8b1214940d0851507ba153c1b6405385f23b4c029455d976202422a7c6bf15c9147e09e84c914850f7628f854f07ba04f22a7c1330a3e153c1a7800b0a2632222adc51303d2060c0db87008aab11cc066454f85c20232298c08d1911148e3a084a08a3f1494012851485031d0414083db09210a063a08bc909260a0429b45158266047c2c5808e8a071eb44bc43518266163408f42018f121e341ff8cb505a501de3a0820107da09fc1948076824301f4090835116fd13de27b84ff926a348c05244fb9f66172414244f797e613641a68d5509ee24bc1d084511abe032227bcebb014912f65d383170ae1128e5d38bc887e32bdc02c40e385ae0e0c09280e285eb18741f8862284cb08c417a420984120992000c58d0001091e3548246892b17746ca80108917101428f42f584060bd2009c0130b6106be19f81ae81f31b2407c448780ba1baa174c22b05d10bde00a82f681270fd404944859d62024200dc0170035118e3608ce883af15640eb4453803217fa0c6c017031910a600c85b4878b0f140834421802e1452123c327048d107602787f6827f1b0409f44138ab23c22109cc79020d01c61098070882316ec7e343f99dc2047a1f2c8670bad0f56776836c8497092c05243cd9d0e03321e3ce07011d0e9660180aa86b73a2c1b642fb9bbe0d3a179cd3302650b6e5988142859f157c2ac8cd2856f047c09e8ced01990a6e134864a8017002c61c428b80161b52142c00b0d210926005824884bb002c356424f8016344a046c00b01190076005801c80cb002c0324225801633e210ac00b17d907fe0058452838f002c59e41c180163eea0d0c00b1f49064e0058f0a82ef002c1e3416f8016380a0a1c00b124d04f600589988277002c4364133801626da08fc00b1379046600586ca820f002c4e140cd801625a2055c00b12f50296005893e8137002c48640978016159a048c00b135d023e00589a48103064c71140778922125c0998cae803f0044560807703f2007c17e858301d619bc1ea8ad9092901de5608695181901b603b807c80a3115c1e640338016336a014c2d30fd5003e005886d12aa26dc07a80f10651002e0288bb500a20204048800b188604ea005c0910a46023c028800b001e025c052806d10a225c404d86af020e13ec48c897500223f942f28029006620ac41485a316c206b408c409b9802024204bc08100a1024600583b30d6e023e6628051811e002c1d9846305b601447bc8f5718860242028c08f09ce002c1d9846305b629a41d280a500a224c44ba800f0aba025c3e58f5b0cbe087204bc973001e157405b87ef0606002c4bb866717a619c44bc881d0cbe2ee45918918812301440078dfa811f01444b8805112ea0144047825d0cd22afc363800f0c2e04ec5418dfa811f0144007855d04ba24c41818abf020e25e4353865f12e60a2c48c4051801601b412e80a50d760ecc60086b68017003c2ae800b12b601b4052825d023e259c0088051020e3f8c047892f12c6179410e8c451ff2026a047c00b12b601b404080a480a3002c4ad806d04ba310c35b400b8016310c0058bb70016014404b855b0f960bec5e286af157a1584007855d04f62afc00882b50156023c14d82fd027a024464a80cc827b25cc48c893112f22f744bb408f801e0294036883a80a3195c005c00f0aba002c2aa8a7f1ef2093c028821c8017003c2ae800b0cbe2ed4660821c8017003c2ae813b1be6023c040800b043904ee052806d1eb5)) (q (ReplayFast.packedGroup 6 0x341428267025620a408f82fb01ae04c41b640d7805e037c17d8589020e013c15a80a50572026c0af805b010600341428267025620a408f83151af6287c20380d7051504ae54080b70cda0db417e834506f1046e15b86888107029415c809b02be037c083802f023e0bec139805b0b120a140e2812b028e020c17e866d103a205c3ad8a5b045616e450f8d7b02360db419c87530d1634bc1c58a9b098a0c640a5872d017e05b4159422b805e037c17d8589020e020c17e866d102e296c115804f014a0ae404d815f023e0a2c2ea8b4d080e1f7a041c28500b6029415c809b005e0bec08f80df020e051c0af8589056a3c0c0418a1f00c20a2c7bd840701ae20a45408011197e02aa06bc7df1699020e15a80a50572026c0af828500b6020c03581571b12035a15bc5e50121051e379836d016e20a4098c38b0121037e05282b90136016c14282b514da172c19580df02621b0425d8eb904ce0034696814717f61182098c5b7005e016c06f833305f6029415c809b14da056c367832b023e162409e8689105a2e740988b3b019904c605282b901360a1415a80390ab223440ab800c81bf00bc17d85b7014a0ae404d8a6d02b61b3c19585cb023e162414282b502620df41bc813d0ce6096454780de82af031c3c340df87d61a1a017c02f0b820e6a017c05b03260a1415a802f04de170c3598330805f016c0c980a50572026c14282b502ae04f47a3802f1582099c2d580cd0ab229f429a82ea805f00bc2c4811f056a0a1402d80a50572026c0c98157027a041c0088637103e2e747a3838f04b209ac1338377001a031c0a580df08160bac59c80cc81bf183406f86a10bb60ada1c7c11f056a0a1402d80a50572026c0c98157027a041c1c783d9001a02441ee828b0baa125420980cc87bb182c35043d982aa2ea4063822b0a52052a1c7c11f056a0a1402d80a50572026c0c98157027a3d1c08385b908160a2c17583d901990bae01c855907a500be2c4811f056a0a1402d80a50572026c0c98157027a041c01782eb1efe09643e2402f820e1624008863710421f0c24f8193098a2b04271826706f60e04198814d1b4e13d404c8445005e033401c855903bd0bae0088637103e2e7408f8bff0d3d055e0af86b507021074133800d09be055a02dc589050a0e3c02d801109ee0aec13982b901360e6c08383dd09ba057c35a8405074a129421b869f06660d241b683030ce2205c3b082eb03c6357c22684250b0e175221bc4dd0c1210ac7bd850a880b09ac1158eb887bb13dc15d8107023e04f42d884f705760ae404d8011050a156401c8637103e2e74043816104b2189421d83af07a10e6e536832b0491016e1c78589050a0ad417d805b0736047c05282730572026c1ee80cd0ab20e9420285b705161b3c21ac039010e0ebc048816107a2096421d862107da1fba214c1270fb110162ac80390826139c2c4810702322ccc40b8a5b080a1754203840b0c75101650f815b06de1a2c448833306da0c541be43dd87360e3c08f805b05f616241b78445170a02421ecc49501210e6e11a805b856a0a1402d82bb126a3ecc0af83a507360a2c50f83bd079300e42ac84510fb22c2460b439b874a016c15d8935100225047d9815f05f60e3c77285691ed20e6c1e48fb3050a104c1dec4790799016e17d838f050a0ad408f80a5027a09cc15c809b02be016c5368a1f020e0a2c04883a507360ef41e4c0611ef6113428343bd80be09ac1dc8de28737131400884a51531016e09e838f023e162402e805b0736096440085d5027a200408380a50572026c0af82fb09ae02442f283bd06660ce432d836c877b1a2473b882d09362e74283843b0c410e6e05282b901360a141cd86c105bb0cac16e439b871e047c2c48107056a017405282b90136057c17d83b909ae057c04885e50d123b9c73b438f8b120a1415a826f0aa617042e285c30b5e0404145838f07360ef4052813d057203e404d43bd850a09bc15a8fb3057603e449a439b85f60a142a9826f010e0e6c7d9816104a50e6e083839b00210ee6199833906f235ec1b6439b80161d921c7c40f0b120ad400884f70d66181415d833115e6193c09d810706660d24066843b08aa0db409e849f0c6e1d4c6cf881f03d207940f3800f01ea03cc1b2801d071e0932194c1950a7d0bc6369829085b70ee42a542d9899e13343428623041e2fdc1de8208858b11e41d241cb8d92218c195831710ce403c22d8df51b323f3c0e5428188e60e92129c47f0799076619d855f04de07620ebc15b0072104c2ac827703ae018420283d2846b11d41d2422f8d82276c28741db9f660a1427d8e9d006210cc19d41c985060b1416d41b5936a000c4a841a182fa0bf41b4410382761d04140849306da03ac17c40ff90c612e433b40ed88c605fc37040a98d9203fa04fc6f306f901de05286c9050a0ae42a9826f01361f5c37985c8807b00f40084051845e07aa01ec0a9007a041c04f8589062e1b0433c403d826602a4055859b01da00f4028813b0b321c5409982e1094a0d3c0a1813b0aba024403b87d480a303b41a7800b06a2027c364803d028602ac09986670cd202a42c4810101221464081806108b601440d0855114ea033413980a508f60c4404d8e5f00d627a20d0c45b0d9219443238269200a003421b84351fb20f2406689e90337) (q (ReplayFast.packedGroup 6 0x60c7108a9d1c5a08ec15083370e7634041b2418386da0c0c008871b104601640554171940a05c428d83f682e328142a3854503720ed20a8c0f301e203d4126825b0bd228141fb851b0752151202ac057023e03340488107014a0db405b87ef06060044139813b00b6032c45e8055103a05443a98d9f02e208f41188be882e303d4079875106060d9418c870b02ca14740b383f105e1054602b80a506da041c45e88170ec2207408f80b70fde033404880550faa0c0c0088273027600bc14281c505420cd419b81c705da0c643a181511c4203d40b2851d07e202aa0b2cb9907ed05460f185810bb62fa41018260800b015c08f82fb056e001402b81070022129405541099a7a1a1c2368688800b015c066800500ae047c17d8011088210f408380a504e604ec084868715320854414830906161d04048804d1d321e5c53c410980ae047c17d8011088210f405281070276134c048810905b61f545038a81105a2a8c5388d3d06ae1a22084c2a1037239dc53783650b4a0c2c126400580ae029408382fb00b6001408f8285056a057c09d81c5002205440848829105a2a045ce8ca30cdd042669e868709a61344084415182d639fc1b6858d0b4a168c139813b06661bcc3448a6f081e20ac414882d06161d6c5b08741173a096c02686230f2e16cc11982b3012232d474c83f707be028c24b414f84d60c4c0f9822c821305ac2d285a300ea0d943a4824d04c20c2c21c862280df1d143dc826100de01cc26a400585f6015c08f80a504e6016c14282b5027a001408484c5099e13340a7815106ca0cfc69e882b0eb62d8404881b9183a0aca0a8c057014a041c17d813d029e047c06684450276054425884af049a0c242d287aa82a3015c052810705f604f4142805b056a0014084814f023e0334222813b038a05ac2d185a5049a0c2c6138a6f103e205c5ce8a5b05b1053e15b811e8213047c066813d088a041c09d8109029b12b4055410d8bda0e7a084c04709ea2b1c3e087bf0bda17ac5408a5b154619ac60786e2808f309c2588b6c800b046409e8107019a047c13980cb038a05340a880470616309c0a7810d0212207440f88170ea21d6c5ce829102e2047c52d8d3d019a111426680750e92082459c8a5b1a7a133418c87290e2216740c7800502ca031416c82b282a304f4083811f0276032c0c184eb099e13340a885ed067e39dc2d185a50c85060e08c813d019a047c0a684f302e302442f282150d0e0bf44168383173a0964676416d8d823ae4340826b13b504c66e082a10d11018e0ec806280af0a1415d802f00b60ad41d28057128211e41e68475126a057c3ec80bd024e0174370405780b60aec11a893502be0a1427b866900ae0e9415a8479079a1f6405e8cd3059e04ae1e4808280af0e9415d8ca1074a076c1de402f80b60a1415a802f00ae09bc077812b058a0f32095c12b014a09cc01783c70b1202442888a0082570ad4142805b005e015c13780ef0381040613788670d7e0b72077c0390abe069411481e080b73ecc07780a480af0404017805700b603340528273078e16241d2812b16020b0c099412b8b9e0d84239813c80af016c052802f078e162414283b302020044095813d02620a2c11280570155051e431824880af047c04885dd04e604ec24e83ed15ea1c1c32a8a0110e61f543e48709072e0e4420f81c7140a14ac3c482a50d9a015c1ff413182020b0c02d8285005e040409583c70b1202941398107002204f424f80910a222e92095c36101d10406142805b005e040407487fd02ed03a60af80e90b9d046e1398bc915ea1c0c50087ef10521f243f1861d169a275c295860f0af22d9c5fb81830835040601783c700b60bec06fc11f014a004409e827309922e8404840d7956e2a04143405b805e0aec27b8cd300b600bc15d828509ee3b9406b828b194e32a406f893502be03a636084050ba6101c11740df87660aec27b8943108a00bc1e3858901be0b84074836f169903a64158829105a2ee43a0874f173a2ca4295847516ce286430e861b18d6082c46e823102ce10fc3be8265063d037e5d3892d17ce31c206bc2bb074a1ff4650405b8576016c129893480b7016c142815f0d8210144ed86c1045e121c203806080b70aec01784f719a500be1d28285005e0f342ac805a805f11e4017409f8b8a056c18a834a80b700bc15d82851f66016c15a808302be08d449a40838072055c074800d017a0494468402f80b60a1415a80a504e60ae404d802f05f6020c13785c10b8a170c2d7810702b60ee4145809b0b12027c379836d016e22f43a98829103a1a242b987fa813f056c137858906f20bf4336881714b6002c3444083805e0bec05282b90136162406f8107010604f404f815b0235027e06f802f0106046408380a500b6162415a80d710522a0405b866d06da0bf404f40d781be00bc0418119027a041c08f82fb014a09cc02d8589056a303c080837d01ae0ce41b683150237287c36787650021035e06b813c8203162419986f31a6e1a2c3448a9b06da04cc26485ed05620d9418188bd1b3e1d4c50f87190e7620740b881010ea231cc14840d786de1a2a041c0df020e00bc08f82fb014a0ae404d805b0b120a1415a815f01060034133812b1052035c1bc83330235035e15a8589014a037c01781070572026c0af805b0106) (ReplayFast.packedGroup 6 0x23ec638890883fb177c5a68d37098a0ccc286837f08761c720f8c1f112e507ee166815f15c107a655281e883070b8418b80db08fa05b448288f90cb2060c484416d81d205b2056c9b5135a2bbc49240a784f603d406080ad014d07ce49e8c13135907c64bb893101b636aa0f4c9771e2634da04cc6c101322f2a0c1c58b0305026625d809883c335f44c941df9ce215e2062c3ff0e1e0d9406283e883b7024413983ec83973a641f38bc8838f25d448c8dbf043e02220ddc217063a06ec4338dfd023a014a0dec97113e6021200cc21d07a9005e722880c802b006400a8017192e21120ddc31d0cf106962688419092105e617a81788307201c4068805156e1d3c2328b9d14b6183c08b4099863a276c04c807c82f31a74311415788f2258a014c0290bf9045e5a68d370bbe105409c8116829f253c4a88dbb122905361d38b4e822f010450c40f9932a264c4f6899681af132471b409983e215947d1408589922ae203cc0ab0ad200f409d87030ff6319c3f187b1067a15e403f84a7032d01de298836c80bf1f245158bb080bb024402f805d02be08bc36084b9080e1bd44fc8317014a0db413a815f0a1213141f688291669017609e836f027a02442b48241015600f409d868710521d043a78f9503c6004424e819709260db4075831705f1016e017865880af11544568a1b03f6045c18a842f1916142a023c4a5174900be023802501320a14023826f00ae00bc02d82b500ee0114083809100ba19842e48079078e02146e4845b08aa35ec28880a5066609cc6eb80a506da3a0c0f183e10b0502162e486030c0223f426d808508e101e62e486c904de154c5bc8f5501f223f403583b108e1017602b82b5050a016c0178047013201dc048804505f6033413780a5027a035c02e8553078e01e40084131867e17ec0dc84e880f314440838273027601e457b8a7080f31324288813100f2053440e882b1412303c121865c829b09cc67141319a122734581405d84de017432540d7808a04f408385db0c0618042ba815506da1bcc1bc82fd0022127c264821480bb0114083826f014a231406b805d089e04c41b685750bb622a2098c26f0de622a430186311df5035e4628f3d0c6215fa03bc2fb00ae0264052800b00ee0db42ba804700ae00bc02d8285020e035c0af816d0396172206bc04700ae041c35f836d050a09bc017805b056a04c41c1837b02aa035a098c057027a0a2c04882fb001600f409d82fd002214642648b3510521c8c3a7852317b203cc03f40d78d7e0d646fa83530d02117c6cc407780ae011c142826f056a01dc401810680ef0bec02b800b0122011c01e828b014a00bc06b808f026201dc09e41318a3209cc5f38689054205345c3866a81af146406b87d5105204c204cc285008e09bc02d855f01070cec0b081bd00f901962af841300c2056c041404780ae0294139813b005e016c14282b5023e011c01c8065020e02641a78011074a12940a7813d01220024047855902a2055c7a48ba506da00f46bf806c82af024428c81331afe1604036817903ba077c13381ba82a305540ab414f82be1f6410d8127824e03ea0a3c4350105026602b80650d0605dc04c804700ae016c14282b5025a0dbc09e412d8ab2104c01c815f086204ac03041158f0203fa04cc05700ca041c08f8683008e0ecc05282730276016c0bb80910a4a17941d28687105620a45408aa31aa604bc138825b0f521e0404c813d095a085414480ff8f4a1fec783846a81bf3a6457d40998196139c244406580ca015c0a382fb01320f1c02b828500b600bc023805501bd02660328863050a016c0178047056a104c030815b085219fa032c09900ca016c1428047005e0ad402e80fb06e219fa07dc0391a9d026603286a905f6015c142805b005e011c02a813d023e02941398011081213240488ba117de023a032c0990022102402e8057050a016c017804700aa047c07d80ff0586015c142805b005e011c02a813d05f613245f7806481ff0c5c37840fb80ae02441d2801109360f8c09e80a504e600bc145803d0bba14643fd8af50f621f8444e800f1aee147c17d400f87b600f42bc813b06da07a40f28197001e0bdc265807f09de0c0408a4099805e19da02ac6c102da403c3c1845710c5011e0028057019a011c36082810279011e02b8091008e0bec00280cd005e015417e8863062e0db407f83e3023e179409d813d088a0e2c4158829105a2d843918b9d17b2083c0a8801080ab00bc33c8004808f015c00283a50b8e00bc02d828503fa05b2002c00500ae041c08f802f00aa0d2407d83c70b3a011c1b0801f8022041c066811f027a127c50585db01321a84262801e808f015c083811f01f60f1c2ce800500aa0d2400880cd014a04ec14281c50516089476180d70fde161409e8445093e1ecc5058b39162e205c2ed85e30bc209841c987210d421d0c2d984c505da011c096849281f7001402a834900ae041c066811f005e016c142809101f60a2c24a8bf3027903ee0d2814f06922b047bf86a11afe0554063869301f601840c1832900f9060e1fe8182834b07e430585808307317403e405580ae041c052836d016e1f5418180050022033408f813b005e024402a803d0b4616942c681510306176c2c081e31c421c6c4118a5506c204f20c1c36d016e1f541818273140a))))) (q (q (q (ReplayFast.packedGroup 6 0x24202ec93b122624b457789388033006435f80630b822b94051800f09fe38341ea80251a32017448e8aef1325018e00880630032009430b802f001e19a4064856908ea2144498897312320dd44ba8273043a19644e48e5d036614840e7880d10be0fd439a81d5021e16b2064cce708ea06f2031c063132502b60c4851316bd018e4b8893504e62644007891d031200640128859005e19a42888af5084e018c3e4874d05c214b41cb82fe80f304cc048800b0a3201e2051c6bf001e291427c8ff510c5017602e8d1880c73464718805d96160f5202ac013064e0922007c00f0d7e0174080806300aa301c02e800f0d7e040403180550bad01760198055801e01540af810105ae03b202ac00f027e07fa020c6f306fd003e009800f008204f40558055005a00ca02ac0130aa90106400800f00261b043ff8225011e02441938249069e00443678133007a047c04c836d00820ecc04680771402077c43984d109a620940f384f0808302ac066808d1601003e0078801001e1ff400980ab0122003c02e834f02660894367803d011e029408f813b005e09cc1f687590faa3ef45658a051602033402a809b0c3e00440ef87fb140232543f08391040e232444e804908360104633405d814a20043fe8bf3011e00f4099802f0666064c05581db04e62c043ac80cd055a02fc1d0400f8026029408f813d00ba004435487c7012200f409982730a32177405182770156092424d8863062e1fec57a83e30f621f84007889c8147004c08f805d01221aa43e381330bba004428c80a504e600f409e808f015612740ef87fb15ea28040f187b10fc20e5c44e8d67001d01760518013069e019c3678133007a04f4052811f04e602ac23980cd0ab200cc16b805d082601840ad81468147004c08f808f069e019c3678133044a00f408d80a480cf004c0338143069e04f4052811f027600bc13980ab00221324239849d012217940d9868714ea2da441588290a360d043ad8b610e822d742a58493083e06940518200810b02440d98511195a2b2a033c013015604f405280670b6e11cc02180cc80cf004c08f834f012209cc09e808f002213245d0401380ce006419380130dca200433a84bb0d521ffc5f984d903de2b6c2158d5f1a61019e03380130032091c37286a9097e048c0c1803280cf004c00c8247146a0b2c03382e900c1019e00980190dca0b2c197401980ce200477880130d521f1c042806704ee20040568019123a264c6a88994815b1aa45d3834909790216009806704ee20040198c0705ae075c09387d880cf004c03387fd0d520212033cef100261aa403387fd010b2fcc26c81ef069a2bfc2388adb1fa2057c0644067805e004c27b8011010a1964403880d10222adc3a0874f173a281c54882c308ea11fc706827312e607c44a389750a06283c3078f4300cd0216017801309ee00444c8885912e2264c139851108f22f2457a87fb05861f543e4874d0fc231044ca88811f7a2dc42d088c901f22cbc5b28a05104a1e2439d824d190207aa033c55b0109004e03380131a31021616f817a802702b400980670405006623a81c6802700440338ef1005e004c23a87570109004e0178067002624d448e8273035e1964529880d100a281c52d89e1026e0c643c580190766264c67986fd05a1004e009802f01ae00bc0098067132a24d413981e08027004c2db8019008715645a2807c8033019c603401591fe0b1c4984013802a02b4033820300ce004c00c8067002600bc32c80ad01962e9c403880514b627840b381e9038a1964403880513c2296c3918d4b1a7a04dc1b283190e2e1cb402183d483d3201452d8a7308ea3c4a0b3c94b026e045e19c825713ad004e009801580ce3bc2009c0ad00ce080c00980151342045c48f81e9166d045e03381fd1321005600980ad00ce00541018b37100e2adc7dc847503e1005605680670406004c017806705c219644038ab70e9e20345ce880514b607f44ca8c99188224d43078a19168e059c08b40138026019c76e8990802702b4033821703f602b40098799188e211c04a8d591fe21bca009c067015a07ec10682e1019619644028a5b1a9611d432c880715762adc00a8919002624c2106c659100a296c4038abb05c2032c3348859123a080c49a82730312004c2f5841718de167c17f40138cb2201452d8d3d13c2203439a8b9d100e2adc33482730ff206240e782ed10be043c3b4830f041a16fc02581d30c4a31441e0801283f702b403381fb042f00bc101c027180d07ee0fd81fd88ea036a0fdc0ad00ce07ec0138ec712bd07ee0338659126a09cc5c541e9901a281c6ed899e82db12741aa40e99a6e177c19985711431010e1c588cd189209ec19c8042815b00cc033c8010ffa019c4bf847d122211e44b680551256009c4a18273135227045ee89ba80ab01543fe80e880cf20043fe86c1178a382c03380ad005e05b432c880d100a2e745038a5b03d2057c7498ab903fa1314807850883d300bc32c8807156e2f140f481f108fa241c04488f682db268c4da89ad124a3b5449e40ad80ce1b0404c8e8d015a07ec0b64183859a2b820b6c8b903d1019e5e28067005e1964403818302da0c5c251418380ce00bc101818303d1080e4bc83f908f203a402a896680cf1b04165806713b60ba451941e98cb207a4402847d14b6) (ReplayFast.packedGroup 6 0x3c08380ab00220244288859d014a003c031810680330d940868417187500160078015000a00644b8897312fa25e4008849f005e273a00cc0051b8e0054002805b005e0064008405b801e00141e24019894a273c6d64005801e0054002893112e625f44bc859d06ea272448c80db128e02dc403805a800b001400c802f001e269c00884a516ee0d843334019805e005400284f70032004425289cf0cb207cc403401986c2003c7d5809c800b01bc764800f00de01a400a8005003101be007801500d2139c1d9802f0cb20064403880d100a21744d389a31352267c5408b9d140e296c6a98aa3025e3c7c52f824d0d0e04e4041846708da3df42a58623091a06cc037408380e62fdc0bc40198cb2201c55b8a910106035c1398659100e2a046a987ed100a278452d880d140e2e7400c87f91a7619944d6859d025e09342d9810d0c39020e0078659100e201452d8a1d138e26c442186890a220a9a034c00f19a60056017801480c709cc023401580c602ac00a813d0aaa00940078063014a0054055803304e6041c09e808f0c2e0d3c04880690286157c137808280d3144475981890cf5018e017801500d224c44b98063001e25f44b8885112ea1964403880d100a2a045038a5b13c21fb461388c1017501a600a8dc7002a328423a8993004a003c288847510b2266c68c8659100e20344028a81140e296c4f087ed1aa600843d78362802b00bc00a808f00d2070404881ff0a220294364827301d2050c2e4836b06662f243ac80b5024a02f205acc7f1b1901a6064845d002a023c04885110156029405a838d08d22f2457a87d50e9a0a3c0c481430056053403440b5819200540478091014a03940748143016a23c2074c5110312351c52840e58192005404780910156029404d80b314ca050c28888f10b122802064c0150a9d02d613782d701dd011625986de80630c2c25a80b51a1900560078045126225cc4be8375002a00c44bf86b1005e14e4056c61306b500c64ba8931005e003c4be88510cb2201c40688051502281c52d89e10fda008405d8a71002100560228375126202744988031002902661858cc31711011601280991d920264022800f134e11f448280310cb2201c54080b7129a1b2474e815f002201ac02c82fd1cbd026602280990146055c02d8807101a20145038a5b13c211e44b68a811aa61fb455b8a910191028e0078e408133011404c80a3006202b406bcc15136502b60188659100e20344028ab71502281c52d89e115221fb46a98019015a0326288802101771fe41b140ad88ba24842af803907a6284470c40a3801e26c42888031013b196475088068063072474e8031067610cc2e44099808a00bc0428e4d0cb2201c4068805156e2a045038a5b13c22a443f68d530ff211f43328906810b003c757407988ba2c1c287850100d50116022805588f224ba022c00f12862504017865915523a1400884a5001e21144a08e9f0bb101067688f248033062461b8807156e2a0455d84650fda354c29d8279048a114c2994013862a0102007c0191002004c02a80190d8201143ff800f023e04cc0a1809906da37e4048405580320cb4022401380320114196801280a73944029847d12222bbc483405380a625fa022c0190ffa0114009808f014a0894009803d00a9011600c87fd008a023c112803d014a0156007842702850116007804500f20154012892a80f3011401289a880ab011402a8079004a26ea03cc273001e07240568063804a25fa02ac4f71285011600c86c1001e1a0c022891908f2245c22e847d11ee057c70c900f0976276c1c3886704da3f4430a8d9906fd011600c805513420114190894c80bb1bcc006815906f9015600c83210032018c0af8ba700aa254419c82f31d3a0e5426285db178a319a02acba7005e003c02a805c80c700647288321174e00bc77a8055815a251c029caef12e90116577899e803300640228053064e08e409440538032011402a8053002101561938b9300a9014e064834f0192014c046836d00f204f2029c0c902660114055813d0032173405180d7023e0d3c02980eb00221274264849317a22d32029c3271526014c1af8704808b0324007814300320c9c0478063008a047c124834f013a0234042409d8032018c01982ef0f32211c25f8da300f9018e00c8063004a0152031c0c9044a04cc01e808f027a003c0a1813b00320d3c031811f0d9e03b405d808d06da0ce45c18c711f4210fc221882b10522d0c641809d0302039205dc32701d205f46238297053a3cbc549835f0b7a02ea074cb430a563b3c07440ed8192018c08f80ab027a003c0a18019064e12742648b4d1c961264414825f072e1d3c64d810280c70324055813d001e050c09d80190022018c24e84c9011a0db403b87fb0e0617dc2fa87b1063612840cb849109260f6c07a80f3003a13840d5817281930064033c2030065018e0c586bf0375006600c80a504e6003c0a180630d5200943e3811f0122354409940638032019c00c834f014a09cc00781430266018c064811e80c7018c00c80a504e604f4051801100f20db2031c019014a09cc0078143011e018c35480250f8e047c5ee813280c700640318067808a019a06bc317004a092203cc4c900f103266a8809081471afc2e08ae480c700641a7808f014a003c0a181331daa)) (q (ReplayFast.packedGroup 6 0x27844068735100e2aec065808b09ee004424f80e317120c0c1858b770b4a016c034c68308ea11fc1398a4704c6096c3bb86ed006a24640d989e3199601a4157408b850a0154127808b126a216437e8993132e24746798ab90cb2297c13986db02722034402833f0132281c52d854b074610b402d854881170154045893901d224f2045c285011603a449082730cb206bc04c88050db6296c6078d4b19fe168c04e40e9850a19642f28a5f101a201455c8b9d140e296c26684cf0bca11fc276829505b20c640d980e18f160b42045c28500aa26b4492865904e606cc4f1880d100a1b6c1a0833f0e6a281c52d83a30632158c376808b03a1037e4a9819f1249000e05480e109ee00bc0028055000603a44c9899704e60264008805b10b219644038a81154601343c2825b0f46149406d8479094a037c05781ca81d307f400140e380aa3bba001c0e109ee00bc02a80e31296000c4cb40e3805e021e23a8087149d038601781c500aa093c070814701d203ac0768a5f023a1962070c0e301c207f449a40e181c60154083824f005e0b5c0e2814110b21bf44c9899714be1964139833f0666201c406880501322a045ce8a5b154604241f180e105e9042612685b30212188a0a0c1fd01c50476406880515722e7452d84ed05b1038e02a824f005e0374071811901d6297c07640dd805e015449c893d01ba24b2071c055049e038c37e85751295038e02a824f08ea0f543ab857480ab00bc02a40ad893e25c2054c0ef08ea03a202ac02500a9021e0b0893080cb1864343405580ca021c048834f014a0154002801303fe09cc05483ed026616bc73a81bf068e02b2054c7d50eb209cc0b3814313fa2ec41998133015a16bc73a81be810b02140774087810e015403280a9068e07fc056c4db02b21b2406389e90a12052c22d811d02ad02a6043807b010e015403281ff0d92057c0df82691cbe3b2c17e8140810f019400280550027027c2a886c902e6021c009803b0222028c6bd83671e55004e0b9855108ba1b241e88431075e055c00682690025028e3648e9d02be397c035408782e61b24054826f0056055c0ae8fd10025015602a836d014a021c032809f02b21b2408180b70eb209d4048834f09b607fc4f480c7015a142422d826f01c6055a02ac08700ca028c498809f00a9028e043806502ea184c07780a3013f0564364809e82eb0564364835b013f117451f4087810e0db400280650022029408180b70eb20c0c13a8091069e02ac25280ad0aa6027a056cc4b0285027e00a8133007a146457c4087813e021c08080d90cb2201c23c8160810f02b424d8065000a05d44228943127224b45bb865902ee1624402893b13c21b243018b79010d05d604f80ad093633441ad409f800a02b424d8011013e26cc072894312b237844bf83030f6a0fc40be851902ea26ea04fc065000a027c08080bd04ea03ac2a880151afa043204fc065015a126c04f8939000a24b442285510936005449d81778cb22ddc5c4880d100a0c1c5038a5b1fd618e20bac5511561027e0028551002a1964403809f15022eec47840ad82ea3af40ba807b015a05d6032800502e711743648ad50a0a057403585c504d2058a0b3c6c9015235ec1b540179232005c4bb409f900e203405b8a07129e31dc48a40878982244a03dc0a301dd00562d7801480cb0014032807b014a0d3c055813d0276040c23b847304e6027c4148a81010e00f4599409f820612b40a180910276027c099803d0d79027e60788c10366185c04387310eb227f419f82ed0dd21d0c01a8d24810f15a4292861715021d0400884c903e901ee68c80650c2e021c04f89350cb220344028735140e296c4f08993123a03a423e847919e634d43fc86db074601ea04fc06508ea021e30b893112ea196440688050e6a296c4f0897111822464077848308fe399c69a87f90db601ee176856300f5019604f800504de02ac09e855308e600cc06682d7067629f401c81750386021c032839d05a9027e04f8d1882c303bc05b8946813f2a940b380db08ea05cc12880050d120ccc1378553180e00cc16b816103b2027c043829b08b201920b9c0050aa616bc1378c07006605840ec8d3882cf059c49a80e90c26252a0b3cd2307aa184c23a80ee802f005c32c400f801e295a00fc00f003d055e00784c2829b003c1094147801e287209fc00f1f2d04a60078214824f003c6c54125801e3d6a091c00f02ed046e0078dcc8233003c7094113801e37a2086c00f1371041e00781188207003c0834101801e250207cc00f121d03be007897c81db003c4df40eb801e26c2074c00f1335039600789c681b3003c4b540d7801e269a064c00f125102f60078956817716a42d340b58ff233fa04ec4af16ed022e23f80348107057c16b85c901b2385426f84551abd008632c880514b62034503880700420c1c54b402195020c14288802106c601be19c8292802b1b2430186470c92115400a4069826a0d0a02dc5a309522dda025c6c9047e01aa009c15d00250066089859d00b6194c2898517026e006438b873b0ed61dc425b804b03da0c3419c828d1891018e4e7859d0cb2201c540866d0226294c04587b30952164c32c880d0e6a2e744038ab70422097c297862503a60f043ce405b822614ac1f9821108450056134800c800b0054002808f023e) (ReplayFast.packedGroup 6 0x3d2440e881700621fbc057851b0a3214743b0816507fe1cf401b8143030a006c716823701e617a201bc0030276024428e851b08021cac1ff8103014a02dc3f7813d00aa047c0e280710442082c10286251d0610fc2a0403586a204cc13986bc803b2dfc0d08ede800f000c0558055023e02440528007028600d40668011020612941a785e5027609cc0d981af006229d45b4851b0a3a0d0401b84d106ca007404580af103a1e945b0846b076e152a01bc103094a0d3c2f2813b0d0e04a4032882b0612168c5b0824507560bb201ac0550006047c0488007028602ac0918525014a0ecc008834f0bca04ec0818273036606bc0188a7516d2146c28e8341006a134416983650f1a02640454035820612941a785e502761a1c094806510560c242d182f7022a096a003c0030156015408f8091000e029401a809b002207fc05981c5069e1794273813b02060ecc139803100721344269804d05620c641b2871f0dda022c0a98037103a205c389852701820352026c1b9067e2da201ac1c5000602ac02a811f0122048c00380a50196013413980cd0022040c018834f0bca04ec252803909a2134c01a882b10521d443ad8b610ff62a0474c8a05025e32fc062842104f100d62f28d3d00ea0c641b287490116207440f87a516c22e740b88035015e0efc235403982061294018834f0bca04ec343812900ca20ac41483090b461d443fd825b084209e40e5400780aa000c003811f0122050c1a785e5000a149409e80a50276040c13981b3035e2da41a080ab006211cc0d985e5007220ac4148b61150206b45ad8aa3025e146c17b80868073179446080390632022c3c58099903a2d841684007800e00ca043c4ad0bca021c2d1844302d5021e126825b00721e0407f882a80e709d43bd4007800604f405585550006040c09d80a500aa047c1a7813d000a02440558273000d00e66078038800f00c425681c50bca001c3f78829046e34f408485a5061233641058368800f0ecc01884ad0bca14945408aa3011604bc12d8781000e00e44158b61140a2f2407f851b05ed00e669e88c106c9001e01c855905ae0d045b481a903ba065403e4003800e021400180870b0a0154003810100e6072432c880513c2203450380c901d6051c0728ab9098a06cc60e8b5c810f015400380ed020201cc0e48659101a281c06480eb0006044c6ed8361021901ce00380050006013403d406989ca124c07a83ce800f00bc0034035841e08243114007806a000c273805500d2211427b893912861964652800114be201c406880515722a043a08b9d140e296c09c801100b6294c69a83650ece2d64003824d16b612ac28d8b8907be041424b40078cb2201452d8d3505da1e6c3a183650ece0c644068a0700b62e7440387410002021c10484ab0c462e24223810502e2125c00383de80d301a401a80030022161403989b304e6196402d8a530132201c4028a8114b627845518d3d016901ce00180690b0a004417080350cb2016c403880d100a2a045ce8735140e27845518a71013a030c495844b10ea06cc126827305561dcc3c48135068606c40398c191996152c07182d0818719644038a8114e22a8c4028a5b1576016c2f28a530d0e134c1398d35148e197204ec659100e2a045388aa3100a27844068a071576016c2c280050a4a071404e887504e63a640618911009a39e2061c27301d102760e28659100e2a04538805b0cb2201c5408aa3100a296c4068b9d157609cc523808681172a8c0978d53049901a603484f701ba250a034c035000601a432c8807100a2a0455d80b714b627845518849129e24540088a7100b609345d3814f0366278c1b08b5d12b204d424681af06c901a601a8003038a00440348ba700aa196402d8099100e20344028a81157602dc5ce8a0714b62a8c424808712b20d840da8f430b1a177433140878bca34f408440698c26253a026c2d7025900d602a83f900aa24f402680df000600d42c289c0806b032c02a89ad127a01340e48659100a278452d880d140e1cd449281b30db634d43fc83a30632158c37681d1153e00d2026c003000a01541fc82d702be2f7c2ac812b01f5000e001814d000601547d98087009a24d442c8993132e247467989030cb209cc0cf86db13c6201c406880501322a0450389e1055e030c06081b116b6281428d83f704b6168c33583ef18dd0136001824b0006121400180870116004424f804d1f66016c5bb8b890b4a0c2c1818659100a27844068735100e2aec24180688117120c045408780063ecc002852500aa071404e801109ee021c42c8993132e240c32c805b04e6201c40688051d3202645408abb140e278455180e984c6096c126872b01d2063c23783f681d306dc50282af018617a2043c0031f6607f4043409d8006092c02a824f038a000c7d9814110b21bf44c989971572196452f82730272201c4068805067e02645408b9d14b62a8c08485a300b61a32026c0551dd5000e054800301960154142808b0d06004427b809d10b2264c4cb891d19e6196402d86db04e6278c0cf8807101a201404c8e99173a1cd450389e104c6013415787770f1a04d40d883430a9601cc60c8ccb075a038e1dd8622813b032c001808b09ee0044142849f01c60274490819f16ee2e244a785890b1a0bf409089aa813b000c1428659100a))) (q (q (ReplayFast.packedGroup 6 0x44003849b094a00d447f86c900f20a8a026c04d0002001c020802d012a3cbc027404d8002036c0168041000e02cc00884a50cd62ddc40b80871e320d54026806703fd02d61a281f9014d02ce00080db000e162423e80b31f022442059c03311e207fa058c4d306821a2a001cfb1000502be35c8002815b068c00140a98712000a053cd59000502961928002813b1044001409594ee000a049c81b00050016002818c810700142c940819d7e000a03dc323000501d66d2800280e7001427e40699112000a031ca230005016e14b800280a700140c8404f8532000a020c311000500e60cc8002805b0b2c0014027859a000a00cc09306c9001e00180010ac20004003802d004e006401c80ee804f000c166831114ee0d246ac809504320a7c1bc80b902aa03f200cc003000e00b4013801917be0104252847900e6273c4b04041800a214448c897f12e601a40314019805a01042738007003200e60018007004e027200cc85112fe25cc03489790cb2273c2ce8807101a201455b8a810e462e7452d89e10cda001469e8018805b000c000802d062200e41a48c070d6a034a01cc0030002036c016809d000f001c01c803f000600041888c0702be1b240148e5f018e06fa003c00300020b34188802d0cc2301a000c007000222e40008007007201a423c8072800300040408053006607fc00188850646115c1ce8bef0dde013c34b8bf280a700040088007010201d402d84a500a637b4041807b1dc61674335881d06c22f1475a408380660206001802d010200040248c068103000c01680010106301a03dc0250001006e48c82c911fd0006003801b000222e2039c2bf122d01a615f89188037000c0008069004e001c00d82b5012e01be3e78002803700040348007003601cc037401b800600040348007024a009c00d896480e701cc7c082c9019d000600380a5014e01ec00081fe80a7014c0034001800e00c405280a7005e39e4034803717be0004179402f800606740af802f0b7214fc20184090a0e01f403581f70101029e001819d056a009c44440a5800601a40038087024a00b404ec479024e25b204cc47d0249022e00185590aad021e160813e80e7032416480f880d301a4003807300eb0b0407c407380d200e403d407180060c8c7628ebf1bea09541134069800600c43648007056a01a445c8965004e057c01f80e7018e06fc134838307020bf41918333091605fa037c92b05922442034c0030062001c15a83250022015478c805b1b3a019e252826f0d921174015809f11e2007c2ed80651cee1314199841d160d016e16088fe80ab000c0af85c90cc201540a483530646116c53d817e80ab000c07b866080a70b0447d404d8582240a024c04d03fd00862558020806b12940564007800e014c04240078062001c1b08055006a0124029801100ce196402d88070f462a046948069094a05a468f8b8f04b624244d5827b014e072a034c00312ee071c1ae8c0880cf00444a38951094a28a202ac03507f2014e0038031006a00e4026c15f0d6a13646af8f1b1add012602481ff0062001c32c880715020d8410d849b0da1012601a8031000e00e40248659100e2a0435a801106c2046c368849b094a2bc44ba89770876088a024c03507f101066038039804e000a01ac025000d00861838670800f008407580e5006a000c01080e5017a03ac0038325019203bc0548aef021a11e400a80d8806b03b408c8a5e804300844d9887512b2004401a89c10cb2201c02d8a810e8234a401c856912fe12942e88d1f0f1e096c13d8e991396072c28e80f500d232446c2403993661964403874f150237944dd8b730cda3e5428c82e5139500d6001802112b2001c1928d19125625fc76b8003004e0054029402f80060c8c44240299c36000a010c0350cb2201c4028a8114b62784017806f00723894268827b0672275c69d8c49004239f43ab82ed0632034406085690ba2072c0144039800600bc32c880513c2201c5408035000e0c9401880390076010465f80490b1207fc364855108ba058c05883d104d221f2024c01503fd01064ba8f131dfd00562a8809f002900e632c880514b601bc0658020805f196440280350062139c0174021900a278452d8117100d001e00380eb017a00e406b40078062139c010899f1352253442e8659100e201452d89e1000e00be19c827b14b627840178890804300844d989590073144413d89ca8043008401bc00312ea350423e8027120d00be69d8a9b005d008601a8659100e2adc5488021002100d6001894706b611f401388fa8063019c001402f826e152200fc5890cce180c326401b88f2049a003c06f00421234713827b0672233412b8e99009100161418003805e000c04880070036001200ec3130cf9006e008805500060294081858506c20db41a881330606146405584a50081001600180910022040c09e849f000a029408180550069001600d80050006001c1a48011020604f424f80a504e6069c00e807c800b00cc001810300aa02ac052801b000e09cc01881c50692004409e849f000a047c16b8037019a00e4090801f05fa168c1b4842107e100e62c485b9143e18dc6bd815b103e0de45ce8259167100de1a481511afe0fea00dc011000602ac081813d093e0154048811f014a04ec1b6816f04ea02dc18187b500e6) (ReplayFast.packedGroup 5 0x1e8c540874f055219c42bc8577040e0f5c1ed862900460f3c235873d0e4a0f0c50180530399003e00a8041001a003c36480190c06056431a81450a1900662d7806c802b0004003801700220db41a78091002a04cc01e800b0a32023412e80770ff6205c26987e1004201fa007c001001d0056000800d014a050c00880ab06da0d3c0488019002a033401f80010366066c00386c9004e057c01480bf018e343c0df875904d22a047eb838280330004006800f815604f42aa855117c6027403a8032801b00040558091011e006400f802b02860d3c00680cd001e04cc01e805f0141003e0ff8041009602d4364802713d2115402e400d8002001c00b80ab0122023c0a1804105c2144422e809f014600ec0078133007a002c5d88a750faa09f455b874f101222642bc838d07220f2c01183af0e7a0144006400f813e117402086c9016a012c03c800d0a1a003c1d7815d00c210247ef402b80821b24040836b015e057437981ff09ae00b436488f1160e0f94034401f8002007c0a1836d003202440478511069e023419c81b317922cac3ac82b5057a343c04d80bf022200fc014401f8002004400c8091000200b405586c9069e015400f84c503fe00ac4788b07081a01c200fc001000e005c0478511011a1fec3d884a506da01dc24985db0bf217ec07880f300560d9406680bb16a10066003801700020044047834f0122185c09e849f099200641708041015611cc0b688170f7e2ccc68480590b52020c085810509ea124c3a081311052303c224401b99761a1a00cc001027a02440478511069e0db404680ab17ce001c000808f0a2201140988bfd11820bb457b8001000e005c0478d1f060a091200bc0010275001e08180018002001c2c28030800f001c0428019002e001c0008063117100660278011003619644028a5b100e1d0454087a3002e00041708063003e129402c8cbf02d200d40978a5300e6043c0828479006e11ac6c28a5f1a7a0d0400c401f8cb2201452d897912ea21443ab8a5314be34f41a0801f063100d600383f8803f246400388ff0cb220144f0880d140e399c0448a050a96146c1fb80c10a85006e00b8007000200cc00981fe802f005c0038084802f013400f8001002e006c0088667000e22e45bb8659101a281c24f85851bd5007e00b8001000e010404a83491e5e00745bf80ac8037009400bc011003e199c0268017199200d200bc007003625fc00b8974809f001c727401f800e007c04c813e803f013400f8035800e385a00fc00100820134018804b0d9200d405a8007100e2a04335804f013e1174301800d003e143402b83730125013e00381fe806b)) (q (ReplayFast.packedGroup 4 0x4048808f0026005c003800f000200441b0813d001202aa009c00b0002003c0038091069e048c2f28011002a002c00081230026033400c809703fe009c0374019800202ac239813d005e066a009c00b0002003c0038091069e17940918011002600560998519001a050c5d88187003500360058001000e0d44031808d0019004e007800b0002001c04881230116050c0d98011015612941d9834f0bca004c65f80651cee207426884d3067e2d8407083188027001c00780010016004c04881230116050c00880ab094a0ecc1a785e50b1216942d18015016a01ac00c809b00760af400f882b003a0e7422b806d19ae0f2a00fc001028606cc3ad8b6116b6152c1d38d610a85007600780170bca34f4246868901620ccc1b2801d1e2a093200cc0a900f90056000800f000e005c2d185a5036617941b6808d07162c3453a882b10520c1c28d8b610e8209342a58789083d004e005800f000e0004048834f0bca048c09e80110992127c3b286870b1216942d1882b10522d843a0804302862df40d6800f002e1794249810501060b8c29b82e70a36319a007c00b0002047a006c0470155002e0128001002e001c1a78011001e00f40058765027a02440998519001a02940a180ab094a00541708525002603340d98a75176209f413f87d50fb6) (q (ReplayFast.packedGroup 3 0x1f541a480a70e9e3f12002c007001e002c0008091000604cc2ee83510026004400a800b000e003c00080050286023c04880030266177428c8351002600441d980090b0a37e41b64005800e003c000800b0026024400181330bba0d440088005002b0334505804902790016007800b0002001c0e2808f0122000c09985dd0a320d440098011076600242c2836d011a02ac1f687d504ba077c5a08a01140a205c0f2839700420012004c001002e001c007813d093e00240b586e7162e10fc2218825070a0e62001c001002a004c1b0813d015615541b08033000616e42dd80748007009c03e80390006016c1ce807a802b) (ReplayFast.packedGroup 1 0x202440098003000a001c0058001026614641a88011001a050c00780010bba14646a88b5b011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462268 : (runProg 6 (evenMask 217) (s2462268,get4 s2462268 0) p2462268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h44 h52 h58 h59 h61 h64 h91 h96 h105 h107 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2462268 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1054 u69 69),(R u70 Z1941 70),Z2835⟩,⟨⟨(R u71 Z310 71),Z3944,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1234 57),(R u44 Z2241 44),(R Z3210 u122 122)⟩,⟨⟨Z633,(R Z4023 u109 109),Z633,Z633⟩,Z1487,Z2471,Z3386⟩,⟨⟨Z849,(R Z4132 u109 109),Z849,Z849⟩,(R u96 Z1638 96),(R (R Z2748 u113 113) u125 125),Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3878,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1095 70),(R u7 Z1977 7),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z376 1),Z3966,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u27 Z1327 27),Z2333,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z673 70),(R Z4042 u115 115),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1517,(R u57 Z2506 57),Z3483⟩,⟨⟨Z892,Z4148,Z892,Z892⟩,(R (R Z1743 u97 97) u106 106),Z2766,Z3707⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3905,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1129 7),Z2023,Z2902⟩,⟨⟨(R u27 Z477 27),Z3982,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u27 Z1385 27),(R (R Z2378 u106 106) u109 109),(R u96 Z3306 96)⟩,⟨⟨(R u71 Z723 71),Z4061,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1553 27),(R Z2593 u122 122),Z3534⟩,⟨⟨(R (R Z949 u91 91) u115 115),Z4164,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1812,Z2790,Z3759⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3927 u115 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1184 u32 32),Z2060,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z575 u108 108),(R Z4004 u115 115),(R Z575 u108 108),(R Z575 u108 108)⟩,Z1428,(R u107 Z2425 107),Z3333⟩,⟨⟨Z787,Z4106,Z787,Z787⟩,(R u96 Z1621 96),Z2693,Z3589⟩,⟨Z1003,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2809,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1067 6),(R u70 Z1949 70),Z2846⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3948,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1281,(R u44 (R Z2248 u43 43) 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4027,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1499,(R Z2484 u108 108),Z3410⟩,⟨⟨Z860,(R Z4136 u109 109),Z860,Z860⟩,(R u1 Z1653 1),Z2753,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),(R u71 Z1993 71),Z2887⟩,⟨⟨Z421,Z3970,Z421,Z421⟩,(R u27 Z1339 27),Z2337,(R u96 Z3294 96)⟩,⟨⟨(R u70 Z679 70),Z4046,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1522 96),(R (R Z2562 u52 52) u58 58),Z3491⟩,⟨⟨Z898,Z4152,Z898,Z898⟩,Z1749,Z2771,Z3729⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3911,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1146 71),Z2034,Z2907⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3988,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,Z1395,Z2385,(R u96 Z3310 96)⟩,⟨⟨(R u71 Z732 71),(R Z4081 u109 109),(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1564 96),(R (R Z2618 u52 52) u59 59),Z3550⟩,⟨Z956,(R Z1846 u108 108),Z2794,Z3775⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3931,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u96 Z1198 96),(R u44 Z2132 44),Z3158⟩,⟨⟨(R Z579 u108 108),Z4008,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1439,Z2437,Z3351⟩,⟨⟨(R u1 Z800 1),Z4110,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1625 96),Z2700,Z3598⟩,⟨Z1022,(R u6 Z1914 6),Z2813,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3864,Z35,Z35⟩,(R u6 Z1074 6),(R u7 Z1962 7),(R Z2855 u115 115)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3956,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1294 u58 58),(R (R Z2297 u41 41) u61 61),Z3245⟩,⟨⟨(R u6 Z651 6),Z4031,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1508 96),(R u57 Z2490 57),Z3425⟩,⟨⟨Z870,Z4140,Z870,Z870⟩,Z1701,Z2757,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1113 7),(R u71 Z2000 71),Z2893⟩,⟨⟨Z433,Z3974,Z433,Z433⟩,(R (R u27 Z1347 27) u59 59),Z2345,Z3298⟩,⟨⟨(R u7 Z700 7),(R Z4052 u106 106),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1532,Z2580,Z3509⟩,⟨⟨Z905,(R Z4156 u115 115),Z905,Z905⟩,(R (R Z1795 u97 97) u115 115),Z2781,Z3737⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3917 u106 106),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),Z2042,Z2911⟩,⟨⟨(R u44 Z537 44),(R Z3994 u106 106),(R u44 Z537 44),(R u44 Z537 44)⟩,Z1415,Z2396,Z3319⟩,⟨⟨(R Z760 u32 32),Z4085,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1576,Z2685,Z3566⟩,⟨(R Z976 u52 52),(R Z1850 u108 108),Z2801,Z3783⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3935,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1212,(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z590,Z4012,Z590,Z590⟩,(R Z1454 u61 61),(R u44 Z2446 44),Z3373⟩,⟨⟨(R u1 Z811 1),(R Z4115 u106 106),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1629 96),Z2707,Z3606⟩,⟨Z1035,(R u6 Z1921 6),Z2818,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3874,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),(R u7 Z1971 7),Z2863⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3962 u109 109),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2302 u41 41) u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),(R Z4037 u106 106),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1512,(R u57 Z2499 57),Z3446⟩,⟨⟨Z880,Z4144,Z880,Z880⟩,Z1715,Z2761,Z3675⟩⟩,⟨⟨⟨Z187,Z3901,Z187,Z187⟩,(R u7 Z1122 7),Z2005,Z2898⟩,⟨⟨Z459,Z3978,Z459,Z459⟩,(R u27 Z1378 27),Z2369,Z3302⟩,⟨⟨(R u7 Z706 7),(R Z4057 u115 115),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1547 27),(R (R Z2589 u113 113) u122 122),Z3517⟩,⟨⟨(R u27 Z916 27),Z4160,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u44 Z1804 44),Z2785,Z3752⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3923,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,Z2049,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z555,Z4000,Z555,Z555⟩,(R u96 Z1419 96),(R u107 Z2414 107),Z3325⟩,⟨⟨(R u96 Z775 96),Z4089,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1616 96),Z2689,Z3574⟩,⟨Z999,Z1866,Z2805,Z3789⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3939,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1226 57),(R u44 Z2237 44),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4016,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1479 u89 89) u125 125),Z2464,Z3380⟩,⟨⟨(R u65 Z830 65),(R Z4119 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1634 96),(R Z2722 u61 61),Z3613⟩,⟨Z1045,Z1926,Z2823,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1060 6),(R u70 Z1944 70),Z2836⟩,⟨⟨(R u71 Z311 71),Z3945,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R u44 Z2242 44),Z3211⟩,⟨⟨(R u6 Z638 6),Z4024,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1488,Z2476,Z3388⟩,⟨⟨Z854,(R Z4133 u109 109),Z854,Z854⟩,(R u96 Z1639 96),(R Z2750 u125 125),Z3639⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R u7 Z1978 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),(R Z3967 u115 115),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u27 Z1328 27),Z2334,Z3291⟩,⟨⟨(R u70 Z674 70),Z4043,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1518 96),Z2511,Z3486⟩,⟨⟨Z894,Z4149,Z894,Z894⟩,(R (R Z1744 u97 97) u106 106),Z2767,Z3708⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3906,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),Z2025,Z2903⟩,⟨⟨(R u27 Z480 27),Z3983,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1389,(R (R Z2380 u106 106) u109 109),Z3307⟩,⟨⟨(R u71 Z726 71),Z4062,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1558 u32 32),Z2610,Z3545⟩,⟨⟨(R (R Z950 u91 91) u115 115),Z4165,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u44 Z1814 44),Z2791,Z3762⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3928 u115 115),(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1187 u32 32),Z2061,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z576 u108 108),Z4005,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1431,(R u107 Z2427 107),Z3335⟩,⟨⟨Z792,(R Z4107 u115 115),Z792,Z792⟩,(R u96 Z1622 96),(R Z2695 u115 115),Z3591⟩,⟨Z1004,Z1905,Z2810,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1069 6),(R u70 Z1950 70),Z2847⟩,⟨⟨Z315,Z3951,Z315,Z315⟩,(R Z1291 u58 58),Z2278,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4028,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1500,Z2485,Z3413⟩,⟨⟨Z863,(R Z4137 u109 109),Z863,Z863⟩,(R u1 Z1659 1),Z2754,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),(R u71 Z1994 71),Z2888⟩,⟨⟨Z424,Z3971,Z424,Z424⟩,(R (R u27 Z1344 27) u59 59),Z2339,Z3295⟩,⟨⟨Z686,Z4047,Z686,Z686⟩,(R u96 Z1523 96),(R (R Z2563 u52 52) u58 58),Z3495⟩,⟨⟨(R u27 Z900 27),(R Z4153 u115 115),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1752,Z2776,Z3732⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3912,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1148 71),Z2038,Z2908⟩,⟨⟨Z527,Z3991,Z527,Z527⟩,(R u96 Z1412 96),Z2386,Z3311⟩,⟨⟨Z735,Z4082,Z735,Z735⟩,(R u96 Z1569 96),(R (R Z2619 u52 52) u59 59),Z3551⟩,⟨(R Z973 u52 52),(R Z1847 u108 108),Z2796,Z3776⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3932,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u96 Z1200 96),(R (R Z2142 u41 41) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z580,Z4009,Z580,Z580⟩,(R Z1450 u61 61),Z2439,Z3352⟩,⟨⟨(R u1 Z802 1),Z4111,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1626 96),Z2703,Z3599⟩,⟨(R Z1025 u5 5),(R u6 Z1915 6),Z2814,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3866,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1076 6),(R u7 Z1965 7),(R Z2857 u115 115)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3957 u106 106),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1295 u58 58),(R (R Z2299 u41 41) u61 61),Z3246⟩,⟨⟨(R u6 Z653 6),Z4032,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1509 96),(R u57 Z2493 57),Z3434⟩,⟨⟨Z873,(R Z4141 u115 115),Z873,Z873⟩,Z1705,Z2758,Z3665⟩⟩,⟨⟨⟨Z161,Z3897,Z161,Z161⟩,(R u7 Z1116 7),(R u71 Z2002 71),Z2894⟩,⟨⟨Z437,Z3975,Z437,Z437⟩,(R (R u27 Z1348 27) u59 59),Z2346,(R u96 Z3299 96)⟩,⟨⟨(R u7 Z701 7),(R Z4054 u109 109),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1534,Z2583,Z3510⟩,⟨⟨(R u27 Z907 27),(R Z4157 u115 115),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1799,Z2782,Z3739⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3918 u106 106),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z2043,(R u57 Z2927 57)⟩,⟨⟨(R u44 Z543 44),(R Z3997 u109 109),(R u44 Z543 44),(R u44 Z543 44)⟩,Z1416,Z2398,Z3320⟩,⟨⟨(R Z763 u32 32),Z4086,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1586 u91 91),Z2686,Z3568⟩,⟨(R Z977 u52 52),(R Z1851 u108 108),Z2802,Z3784⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3936,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 (R u27 Z1220 27) 57),(R u44 Z2234 44),Z3198⟩,⟨⟨Z596,Z4013,Z596,Z596⟩,(R (R Z1476 u89 89) u125 125),(R u44 Z2448 44),Z3375⟩,⟨⟨Z814,(R Z4116 u106 106),Z814,Z814⟩,(R u96 Z1630 96),Z2713,Z3608⟩,⟨Z1039,(R u6 Z1923 6),Z2819,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3875,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u7 Z1973 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3963,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1319 u89 89) u122 122),Z2329,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z4039 u109 109),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1513,(R u57 Z2502 57),Z3451⟩,⟨⟨Z884,Z4145,Z884,Z884⟩,Z1716,Z2762,Z3689⟩⟩,⟨⟨⟨Z188,Z3902,Z188,Z188⟩,(R u7 Z1124 7),Z2011,Z2899⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3979,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R u27 Z1379 27),Z2371,(R u96 Z3303 96)⟩,⟨⟨(R u71 Z714 71),Z4058,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1549,(R Z2590 u113 113),Z3519⟩,⟨⟨Z921,Z4161,Z921,Z921⟩,Z1806,Z2786,Z3756⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3924,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1164,Z2051,Z3096⟩,⟨⟨Z558,Z4001,Z558,Z558⟩,(R u96 Z1420 96),(R u107 Z2415 107),Z3327⟩,⟨⟨(R u96 Z777 96),(R Z4102 u106 106),(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1617 96),Z2690,Z3575⟩,⟨Z1000,Z1869,Z2806,Z3792⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3940,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 (R u27 Z1229 27) 57),(R u44 Z2238 44),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z609,Z4018,Z609,Z609⟩,(R (R Z1480 u89 89) u125 125),Z2465,Z3382⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4120 u106 106),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1635 96),(R Z2724 u61 61),Z3620⟩,⟨Z1048,(R u70 Z1935 70),Z2824,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),(R u70 Z1946 70),Z2840⟩,⟨⟨(R u71 Z312 71),Z3946,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1274,(R u44 Z2243 44),Z3231⟩,⟨⟨(R u6 Z641 6),Z4025,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1490,(R Z2482 u108 108),Z3390⟩,⟨⟨Z856,(R (R Z4134 u109 109) u115 115),Z856,Z856⟩,(R u1 Z1644 1),(R (R Z2751 u113 113) u125 125),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),(R u71 Z1988 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z385 1),(R Z3968 u115 115),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u27 Z1330 27),Z2335,Z3292⟩,⟨⟨(R u70 Z676 70),Z4044,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1519 96),Z2541,Z3488⟩,⟨⟨Z896,Z4150,Z896,Z896⟩,(R Z1745 u106 106),Z2768,Z3710⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3907,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),Z2028,Z2904⟩,⟨⟨(R Z496 u43 43),Z3984,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1390,Z2382,(R u96 Z3308 96)⟩,⟨⟨(R u71 Z727 71),Z4078,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1562 96),(R (R Z2615 u52 52) u59 59),Z3546⟩,⟨⟨Z951,Z4166,Z951,Z951⟩,Z1828,Z2792,Z3763⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3929,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1189 u32 32),(R u44 Z2128 44),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z577 u108 108),Z4006,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1433,(R Z2432 u109 109),Z3339⟩,⟨⟨(R u1 Z795 1),Z4108,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1623 96),(R Z2696 u115 115),Z3593⟩,⟨Z1013,(R u6 Z1909 6),Z2811,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1071 6),(R u70 Z1951 70),(R Z2853 u115 115)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3952,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1292 u58 58),Z2280,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4029,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1502 u32 32),(R Z2486 u108 108),Z3417⟩,⟨⟨Z866,(R Z4138 u109 109),Z866,Z866⟩,Z1693,Z2755,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,(R u71 Z1997 71),Z2889⟩,⟨⟨Z425,Z3972,Z425,Z425⟩,(R (R u27 Z1345 27) u59 59),Z2341,Z3296⟩,⟨⟨(R u7 Z688 7),Z4049,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1525,(R (R Z2565 u52 52) u58 58),Z3501⟩,⟨⟨Z902,(R Z4154 u115 115),Z902,Z902⟩,(R Z1768 u43 43),Z2777,Z3733⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3915,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),Z2039,Z2909⟩,⟨⟨Z529,Z3992,Z529,Z529⟩,(R u96 Z1413 96),Z2390,Z3317⟩,⟨⟨Z739,Z4083,Z739,Z739⟩,(R u96 Z1570 96),(R Z2620 u59 59),Z3563⟩,⟨(R Z974 u52 52),Z1848,Z2797,Z3778⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3933,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u96 Z1204 96),(R u107 (R u105 Z2207 105) 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z584,Z4010,Z584,Z584⟩,(R Z1451 u61 61),(R u44 Z2440 44),Z3353⟩,⟨⟨(R u1 Z804 1),Z4112,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1627 96),Z2704,Z3602⟩,⟨(R Z1027 u5 5),(R u6 Z1918 6),Z2815,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3868,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1077 6),(R u7 Z1967 7),(R Z2858 u115 115)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3958 u106 106),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1307,(R Z2300 u61 61),Z3247⟩,⟨⟨Z656,Z4034,Z656,Z656⟩,(R u96 Z1510 96),(R u57 Z2496 57),Z3441⟩,⟨⟨Z875,Z4142,Z875,Z875⟩,Z1707,Z2759,Z3668⟩⟩,⟨⟨⟨Z163,Z3898,Z163,Z163⟩,(R u7 Z1118 7),(R u71 Z2003 71),Z2895⟩,⟨⟨Z440,Z3976,Z440,Z440⟩,Z1375,Z2348,(R u96 Z3300 96)⟩,⟨⟨(R u7 Z703 7),Z4055,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1545 27),Z2586,Z3512⟩,⟨⟨Z911,Z4158,Z911,Z911⟩,Z1800,Z2783,Z3743⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3921 u109 109),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1156 71),Z2045,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z548,(R Z3998 u109 109),Z548,Z548⟩,Z1417,(R Z2404 u43 43),Z3321⟩,⟨⟨(R u96 Z771 96),Z4087,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1614 96),Z2687,Z3570⟩,⟨Z986,Z1852,Z2803,Z3786⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3937,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1223 57),(R u44 Z2235 44),Z3204⟩,⟨⟨Z599,Z4014,Z599,Z599⟩,(R (R Z1477 u89 89) u125 125),(R Z2459 u64 64),Z3376⟩,⟨⟨(R u65 Z821 65),(R (R Z4117 u106 106) u115 115),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1631 96),Z2719,Z3610⟩,⟨Z1041,(R u6 Z1924 6),Z2820,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3876,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u7 Z1974 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3964,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1320 u89 89) u122 122),Z2330,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4040,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1514,(R u57 Z2503 57),Z3470⟩,⟨⟨Z886,Z4146,Z886,Z886⟩,Z1731,Z2764,Z3690⟩⟩,⟨⟨⟨Z189,Z3903,Z189,Z189⟩,(R u7 Z1126 7),Z2017,Z2900⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3980,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,(R u27 Z1383 27),(R (R Z2376 u106 106) u109 109),Z3304⟩,⟨⟨(R u71 Z717 71),Z4059,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1550,(R (R Z2591 u113 113) u122 122),Z3521⟩,⟨⟨Z925,Z4162,Z925,Z925⟩,(R u44 Z1808 44),Z2787,Z3757⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3925,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1170,Z2054,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z564,Z4002,Z564,Z564⟩,Z1421,Z2416,Z3328⟩,⟨⟨(R u96 Z781 96),(R Z4104 u109 109),(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1619 96),Z2691,Z3577⟩,⟨Z1001,(R Z1874 u5 5),Z2807,Z3801⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3942,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 (R u27 Z1231 27) 57),(R u44 Z2239 44),(R Z3208 u125 125)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z4020,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1481,Z2469,Z3384⟩,⟨⟨Z845,(R Z4121 u106 106),Z845,Z845⟩,(R u96 Z1636 96),(R Z2726 u61 61),Z3632⟩,⟨(R Z1051 u69 69),(R u70 Z1938 70),Z2829,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1065 6),(R u70 Z1947 70),Z2841⟩,⟨⟨(R u71 Z313 71),Z3947,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1280,(R u44 (R Z2245 u43 43) 44),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z642 6),(R Z4026 u115 115),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1491,(R Z2483 u108 108),Z3403⟩,⟨⟨Z858,(R Z4135 u109 109),Z858,Z858⟩,(R u1 Z1647 1),(R (R Z2752 u113 113) u125 125),Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),(R u71 Z1991 71),Z2886⟩,⟨⟨(R Z391 u41 41),Z3969,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u27 Z1333 27),Z2336,Z3293⟩,⟨⟨(R u70 Z677 70),Z4045,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1520 96),Z2548,Z3489⟩,⟨⟨Z897,Z4151,Z897,Z897⟩,Z1746,Z2770,Z3712⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3908,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),Z2033,Z2906⟩,⟨⟨(R u107 Z507 107),Z3987,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1391,Z2384,(R u96 Z3309 96)⟩,⟨⟨(R u71 Z729 71),(R Z4079 u106 106),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1563 96),(R (R Z2616 u52 52) u59 59),Z3547⟩,⟨⟨Z952,Z4167,Z952,Z952⟩,Z1837,Z2793,Z3767⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3930,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u96 Z1194 96),(R u44 Z2130 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z578 u108 108),Z4007,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1434,Z2435,Z3341⟩,⟨⟨(R u1 Z798 1),Z4109,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1624 96),(R Z2698 u115 115),Z3596⟩,⟨Z1019,(R u6 Z1912 6),Z2812,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3863,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u6 Z1073 6),Z1958,(R Z2854 u115 115)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3955,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1293 u58 58),Z2291,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),Z4030,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1505 u32 32),(R Z2487 u108 108),Z3424⟩,⟨⟨Z868,(R Z4139 u109 109),Z868,Z868⟩,Z1694,Z2756,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,(R u71 Z1999 71),Z2891⟩,⟨⟨Z431,Z3973,Z431,Z431⟩,(R (R u27 Z1346 27) u59 59),Z2343,(R u96 Z3297 96)⟩,⟨⟨(R u7 Z697 7),Z4051,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1526,(R (R Z2567 u52 52) u58 58),Z3508⟩,⟨⟨(R u27 Z903 27),(R Z4155 u115 115),(R u27 Z903 27),(R u27 Z903 27)⟩,(R u107 Z1777 107),Z2780,Z3735⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3916,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),Z2040,Z2910⟩,⟨⟨(R u44 Z531 44),(R Z3993 u106 106),(R u44 Z531 44),(R u44 Z531 44)⟩,(R u96 Z1414 96),Z2392,Z3318⟩,⟨⟨Z743,(R Z4084 u115 115),Z743,Z743⟩,Z1575,Z2684,Z3564⟩,⟨(R Z975 u52 52),(R Z1849 u108 108),Z2800,Z3780⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3934,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1207 96),(R u107 Z2214 107),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z587,Z4011,Z587,Z587⟩,(R Z1453 u61 61),(R u44 Z2442 44),Z3372⟩,⟨⟨(R u1 Z806 1),(R (R Z4114 u106 106) u109 109),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1628 96),Z2706,Z3603⟩,⟨Z1034,(R u6 Z1920 6),Z2817,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3873,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1079,(R u7 Z1968 7),Z2859⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3961 u109 109),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2301 u41 41) u61 61),Z3257⟩,⟨⟨(R u70 Z661 70),Z4036,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1511 96),(R u57 Z2497 57),Z3443⟩,⟨⟨Z876,Z4143,Z876,Z876⟩,Z1710,Z2760,Z3670⟩⟩,⟨⟨⟨Z164,Z3900,Z164,Z164⟩,(R u7 Z1120 7),(R u71 Z2004 71),Z2896⟩,⟨⟨Z443,Z3977,Z443,Z443⟩,(R u27 Z1377 27),Z2351,Z3301⟩,⟨⟨(R u7 Z704 7),Z4056,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1546 27),(R (R Z2588 u113 113) u122 122),Z3515⟩,⟨⟨(R u27 Z913 27),Z4159,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u44 Z1801 44),Z2784,Z3746⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3922 u109 109),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1158,Z2048,Z3052⟩,⟨⟨Z554,Z3999,Z554,Z554⟩,(R u96 Z1418 96),(R u107 Z2413 107),Z3323⟩,⟨⟨Z772,Z4088,Z772,Z772⟩,(R u96 Z1615 96),Z2688,Z3572⟩,⟨Z998,Z1860,Z2804,Z3787⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3938,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1225 57),(R u44 Z2236 44),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z601 u5 5),Z4015,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1478 u125 125),Z2463,Z3378⟩,⟨⟨(R u65 Z824 65),(R Z4118 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1633 96),(R Z2721 u61 61),Z3611⟩,⟨Z1043,(R u6 Z1925 6),Z2821,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3877,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),(R u7 Z1976 7),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z373 1),Z3965,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1321 u122 122),Z2332,(R Z3261 u125 125)⟩,⟨⟨(R u70 Z670 70),Z4041,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1516,(R u57 Z2505 57),Z3472⟩,⟨⟨Z889,(R Z4147 u115 115),Z889,Z889⟩,(R (R Z1741 u97 97) u106 106),Z2765,Z3696⟩⟩,⟨⟨⟨Z190,Z3904,Z190,Z190⟩,(R u7 Z1127 7),Z2019,Z2901⟩,⟨⟨Z474,Z3981,Z474,Z474⟩,(R u27 Z1384 27),(R (R Z2377 u106 106) u109 109),(R u96 Z3305 96)⟩,⟨⟨(R u71 Z721 71),Z4060,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1552 27),(R (R Z2592 u113 113) u122 122),Z3524⟩,⟨⟨(R (R Z948 u91 91) u115 115),Z4163,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u44 Z1810 44),Z2788,Z3758⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3926,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1176,Z2059,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z574,(R Z4003 u115 115),Z574,Z574⟩,(R Z1425 u91 91),Z2418,Z3331⟩,⟨⟨(R u96 Z784 96),Z4105,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1620 96),Z2692,Z3579⟩,⟨Z1002,(R Z1875 u5 5),Z2808,Z3803⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3943,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 (R u27 Z1232 27) 57),(R u44 Z2240 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),(R Z4021 u106 106),(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1486,Z2470,Z3385⟩,⟨⟨Z847,(R Z4122 u106 106),Z847,Z847⟩,(R u96 Z1637 96),(R (R Z2747 u113 113) u125 125),Z3633⟩,⟨(R Z1053 u69 69),(R u70 Z1940 70),Z2834,Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462268 ok2462268)
