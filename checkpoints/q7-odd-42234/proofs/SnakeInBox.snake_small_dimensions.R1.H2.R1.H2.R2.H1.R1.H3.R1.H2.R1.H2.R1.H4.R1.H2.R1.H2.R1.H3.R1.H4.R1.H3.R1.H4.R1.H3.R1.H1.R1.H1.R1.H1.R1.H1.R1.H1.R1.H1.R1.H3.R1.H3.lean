import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1144046262788145326) (lf 286739) (lf 286739)) (node (lf 100067236438178) (lf 3441003) (lf 100067236438178) (lf 100067236438178)) (lf 69823216705591) (lf 119311441764505)) (node (node (lf 117110136283283) (lf 1720444884026638398) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 117659019165736) (lf 15906218149) (lf 15906218149)) (lf 42336097181763) (lf 69825498701903)) (node (node (lf 7969822190145161560200) (lf 3195157) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638579221) (lf 1736788) (lf 31339638579221) (lf 31339638579221)) (lf 8560262142083443769480) (lf 15369789635)) (node (node (lf 1297089471455674396) (lf 3522875) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 101716973658265) (lf 62128917192783) (lf 1071986469458493610))) (node (node (node (lf 13423149193) (lf 141303419347121) (lf 13423149193) (lf 13423149193)) (node (lf 101716168319113) (lf 3473779) (lf 101716168319113) (lf 101716168319113)) (lf 105015911309487) (lf 136903761928345)) (node (node (lf 47832447049751) (lf 17249067257) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040468655) (lf 123157382692916) (lf 16040468655) (lf 16040468655)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 120409073868947) (lf 3244315) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 125358956118106) (lf 828761849185206420) (lf 828761849185206420)) (lf 129206509461699) (lf 128108474425509)) (node (node (lf 87650737709102135901454371) (lf 3408201) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11584834534455804051498) (lf 1008921229322191048) (lf 68727060930637))) (node (node (node (lf 13825851550) (lf 1851570) (lf 13825851550) (lf 13825851550)) (node (lf 102816082665643) (lf 3441021) (lf 102816082665643) (lf 102816082665643)) (lf 17248542897) (lf 14967070875)) (node (node (lf 963870386017198226) (lf 3187075) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 11879702701) (lf 128655075131446) (lf 11879702701) (lf 11879702701)) (lf 113812943986883) (lf 1843297)) (node (node (lf 10805813397) (lf 3309863) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 131956697071716) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 136904835899561)) (node (node (lf 55528357437477) (lf 3391829) (lf 55528357437477) (lf 55528357437477)) (lf 855787295844155546) (lf 186922681647172) (lf 132507057823917))) (node (node (node (lf 801725406134829203) (lf 2072701) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315234859) (lf 116558433779736) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 16980385949)) (node (node (lf 88520954929289) (lf 3178765) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691405347) (lf 139650460008506) (lf 3691405347) (lf 3691405347)) (lf 1477224663142137864) (lf 15101272273)) (node (node (lf 6375858207) (lf 3424565) (lf 6375858207) (lf 6375858207)) (node (lf 66524279021593) (lf 138555109113976) (lf 66524279021593) (lf 66524279021593)) (lf 7449731143) (lf 61030076801067)) (node (node (lf 1026915284316102818) (lf 3342687) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 16980091067) (lf 1540278906820018198) (lf 69826572574767)))) (node (node (node (node (lf 1335443) (lf 1657386792662171728) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 3211631) (lf 31338833158153) (lf 31338833158153)) (lf 69823216672799) (lf 136903762043081)) (node (node (lf 117110136348821) (lf 140203773386943) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 1376296) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 52232909938719)) (node (node (lf 50031738707987) (lf 3162391) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638464533) (lf 138552693194836) (lf 31339638464533) (lf 31339638464533)) (lf 58829040083011) (lf 1053967672365564066)) (node (node (lf 10805813401) (lf 3277119) (lf 10805813401) (lf 10805813401)) (lf 16711622825) (lf 62128917192777) (lf 62129722712165))) (node (node (node (lf 147339658756124) (lf 132506789224625) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118009301034123428) (lf 3375481) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866527) (lf 9150562459341049888920)) (node (node (lf 87421443301523) (lf 141304224751857) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 1286173) (lf 3522845) (lf 1286173) (lf 1286173)) (node (lf 34638441930775) (lf 136354072559706) (lf 34638441930775) (lf 34638441930775)) (lf 1053955576194228418) (lf 130307766132901)) (node (node (lf 15235063971) (lf 3162443) (lf 15235063971) (lf 15235063971)) (lf 105016045559987) (lf 5839167571) (lf 110016382146554406048989228))) (node (node (node (lf 3422724115) (lf 25233924152) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 3359103) (lf 129205167038635) (lf 129205167038635)) (lf 17248526521) (lf 15101288653)) (node (node (lf 18143619768341) (lf 3260675) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686383) (lf 139650191573046) (lf 16174686383) (lf 16174686383)) (lf 113263121064130) (lf 193520556818464)) (node (node (lf 1286293) (lf 3195179) (lf 1286293) (lf 1286293)) (node (lf 855785096552431766) (lf 1917034) (lf 855785096552431766) (lf 855785096552431766)) (lf 1679557) (lf 132506789159081)) (node (node (lf 10773348923201055662114) (lf 3539285) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 33539064504365) (lf 186922681532436) (lf 139104127590573))) (node (node (node (lf 46732801122323) (lf 208915598770236) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 125354526933016) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 1008926177527169180)) (node (node (lf 88520954912905) (lf 3293453) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282405043) (lf 123158724870216) (lf 12282405043) (lf 12282405043)) (lf 128107668906183) (lf 15101206689)) (node (node (lf 14966595743) (lf 3359031) (lf 14966595743) (lf 14966595743)) (lf 101717107974313) (lf 14966989007) (lf 13355938164155175485482)) (node (node (lf 25841275035683) (lf 3490145) (lf 25841275035683) (lf 25841275035683)) (lf 139100906021037) (lf 122610110881943) (lf 13503584176538449985582)))) (node (node (node (node (lf 1122313) (lf 1657386792527724592) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145800) (lf 3375473) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12819325103) (lf 136904298930389)) (node (node (lf 954862087519273109) (lf 1153061708313116862) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7449468971) (lf 138549740404776) (lf 7449468971) (lf 7449468971)) (lf 55531042086981) (lf 69825364418591)) (node (node (lf 102815008792731) (lf 3375385) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363446580124630417428) (lf 125358687682646) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175256455500821782594) (lf 55531981545509)) (node (node (lf 1008894837821505688) (lf 3195205) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1531963) (lf 114912858317001) (lf 68726792478821))) (node (node (node (lf 13691617436) (lf 9445818464107209818288) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034107016) (lf 3473785) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12819341497) (lf 52232909905995)) (node (node (lf 118208171548823) (lf 17249050865) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 102266795671606) (lf 1450033) (lf 1450033)) (lf 1026937276696404162) (lf 140202699579599)) (node (node (lf 2214830101) (lf 3293473) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947542) (lf 1835104) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5167996997) (lf 1062977070778040484)) (node (node (lf 12013887651) (lf 3293515) (lf 12013887651) (lf 12013887651)) (lf 103916399648923) (lf 6107619411) (lf 132507057873069))) (node (node (node (lf 5570224147) (lf 141303956185273) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 3473791) (lf 129205167022243) (lf 129205167022243)) (lf 17248493729) (lf 16980336853)) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16174686377) (lf 119859250413626) (lf 16174686377) (lf 16174686377)) (lf 1646665) (lf 15101321433)) (node (node (lf 2214846487) (lf 3522861) (lf 2214846487) (lf 2214846487)) (node (lf 31339772813337) (lf 2080894) (lf 31339772813337) (lf 31339772813337)) (lf 5436465227) (lf 1080992018976014504)) (node (node (lf 99517413499043) (lf 3490135) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860061) (lf 14295802005) (lf 9298240007368015970476))) (node (node (node (lf 46732801187861) (lf 16980484285) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 136349643374616) (lf 11879686315) (lf 11879686315)) (lf 13356277955) (lf 1135030265628426396)) (node (node (lf 119307280490633) (lf 3244303) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550856883) (lf 131954818023496) (lf 12550856883) (lf 12550856883)) (lf 128107668906181) (lf 1859683)) (node (node (lf 12819095703) (lf 3522871) (lf 12819095703) (lf 12819095703)) (lf 12416639129) (lf 16040714443) (lf 130307900334251)) (node (node (lf 1324087980348203042) (lf 3375461) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 16980091061) (lf 999917878962077846) (lf 140203907735759)))) (node (node (node (node (lf 145140367032329) (lf 132507192074449) (lf 145140367032329) (lf 145140367032329)) (node (lf 97318121824393) (lf 3482023) (lf 97318121824393) (lf 97318121824393)) (lf 12819292319) (lf 136903762026649)) (node (node (lf 30238650343447) (lf 141304359002337) (lf 30238650343447) (lf 30238650343447)) (node (lf 91277957943850287122169894) (lf 109963242962996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 120409073885339) (lf 3490073) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996995733) (lf 136353804124246) (lf 103915996995733) (lf 103915996995733)) (lf 120410282221763) (lf 1603336999258325028)) (node (node (lf 6644080675) (lf 3211591) (lf 6644080675) (lf 6644080675)) (lf 33539064487963) (lf 123709085556937) (lf 68726792478765))) (node (node (node (lf 148439304618014) (lf 811059) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831894059) (lf 3219847) (lf 58827831894059) (lf 58827831894059)) (lf 12819308721) (lf 1558297154224209946)) (node (node (lf 118209782145171) (lf 17249018081) (lf 118209782145171) (lf 118209782145171)) (node (lf 1369121227842879528) (lf 119858981978166) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 47833655337027) (lf 9371954918371161194654)) (node (node (lf 10805813403) (lf 3195173) (lf 10805813403) (lf 10805813403)) (node (lf 101717107957911) (lf 138553498501216) (lf 101717107957911) (lf 101717107957911)) (lf 7315497029) (lf 136905372803301)) (node (node (lf 29139809902627) (lf 3342673) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 6107586579) (lf 139104127639757))) (node (node (node (lf 12013707411) (lf 140754200363192) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064422562) (lf 98966247473176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1153025970829459616) (lf 15101239501)) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 128655343566906) (lf 3959857203) (lf 3959857203)) (lf 44535120437257) (lf 123710025179297)) (node (node (lf 4228112411) (lf 3244337) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136281) (lf 139653681234026) (lf 66524279136281) (lf 66524279136281)) (lf 5302214727) (lf 61030211084363)) (node (node (lf 125905692598437) (lf 3440987) (lf 125905692598437) (lf 125905692598437)) (lf 11658900734477227884572) (lf 52232641372183) (lf 69826572574827))) (node (node (node (lf 99516071190675) (lf 210015244632158) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 100066832859176) (lf 11879686309) (lf 11879686309)) (lf 15235342531) (lf 69825498701915)) (node (node (lf 7969714099905612644488) (lf 3391763) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824083) (lf 117661971955796) (lf 12550824083) (lf 12550824083)) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 1318945) (lf 3359035) (lf 1318945) (lf 1318945)) (lf 136901614297241) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 100617059360931) (lf 3506533) (lf 100617059360931) (lf 100617059360931)) (lf 139100905971869) (lf 122060220711062) (lf 1144046262788374734))))) (node (node (node (node (node (lf 548883) (lf 1144045712696787118) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 3457387) (lf 1384489) (lf 1384489)) (lf 69823216705583) (lf 123709622509769)) (node (node (lf 99516339658901) (lf 141304358887647) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 119858042454056) (lf 15906349229) (lf 15906349229)) (lf 46734143692867) (lf 69825498701855)) (node (node (lf 1269787) (lf 3227925) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 128657088397396) (lf 33538661834773) (lf 33538661834773)) (lf 8560262142083443753096) (lf 15369789603)) (node (node (lf 10805829789) (lf 3178813) (lf 10805829789) (lf 10805829789)) (lf 136901614280873) (lf 53331750395977) (lf 1062978719843958954))) (node (node (node (lf 368669) (lf 132507057660081) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 3506547) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309471) (lf 9150593986187843240136)) (node (node (lf 10256632915856673923090) (lf 141304358904033) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 11745452199) (lf 125356405981236) (lf 11745452199) (lf 11745452199)) (lf 125908377182403) (lf 140202833862863)) (node (node (lf 837756402579759250) (lf 3277083) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846776247694688404) (lf 1785946) (lf 846776247694688404) (lf 846776247694688404)) (lf 129207314800843) (lf 130307497681061)) (node (node (lf 11208532131) (lf 3424585) (lf 11208532131) (lf 11208532131)) (lf 11584834534455804051482) (lf 1080978823360118984) (lf 68727060930605))) (node (node (node (lf 1204243) (lf 2039929) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 3473789) (lf 129204361732267) (lf 129204361732267)) (lf 17248542881) (lf 14698504347)) (node (node (lf 963870386419859607) (lf 3195139) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 132503030849709) (lf 131953610063926) (lf 132503030849709) (lf 132503030849709)) (lf 118210990497987) (lf 53332689952801)) (node (node (lf 12684894365) (lf 3424553) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552530086) (lf 136354743648356) (lf 855785096552530086) (lf 855785096552530086)) (lf 14027432133) (lf 128108474212521)) (node (node (lf 55528894308389) (lf 3424597) (lf 55528894308389) (lf 55528894308389)) (lf 846779546229620890) (lf 186922681647124) (lf 139104396091597))) (node (node (node (lf 1220629) (lf 25502392428) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 117657945423896) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 16980287693)) (node (node (lf 119307817394327) (lf 3195149) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691405331) (lf 116561655005256) (lf 3691405331) (lf 3691405331)) (lf 119310502125765) (lf 17248821465)) (node (node (lf 10805829787) (lf 3473717) (lf 10805829787) (lf 10805829787)) (node (lf 11511025036863824265240) (lf 139654620758136) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7449862223) (lf 13355938164705535475786)) (node (node (lf 1026919682362613922) (lf 3375457) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 103916399665325) (lf 1540282755446259734) (lf 69826438324303)))) (node (node (node (node (lf 1597587) (lf 1657386792662171696) (lf 1597587) (lf 1597587)) (node (lf 89462576903014139050622984) (lf 3285391) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11732412989545260630046) (lf 119311441666201)) (node (node (lf 810733705035423890) (lf 140754603065566) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228259887) (lf 128654135607336) (lf 4228259887) (lf 4228259887)) (lf 46734412161093) (lf 69825364451407)) (node (node (lf 10404224882845128286226) (lf 3211543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 139652204838996) (lf 33538661720085) (lf 33538661720085)) (lf 58829979623499) (lf 1876069)) (node (node (lf 123705863938201) (lf 3350935) (lf 123705863938201) (lf 123705863938201)) (lf 16711622809) (lf 12396644407632502292552) (lf 68727060930667))) (node (node (node (lf 1417373) (lf 9445818464107210014928) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 3408249) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551833775) (lf 9150593986187843141784)) (node (node (lf 100615582834835) (lf 141304224751841) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 34638307680279) (lf 138553095848026) (lf 34638307680279) (lf 34638307680279)) (lf 1053962173398221003) (lf 128108474179749)) (node (node (lf 11476983971) (lf 3195211) (lf 11476983971) (lf 11476983971)) (lf 105016045559979) (lf 6107603027) (lf 132507057873125))) (node (node (node (lf 5570207763) (lf 25233924152) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 3383707) (lf 102816082649251) (lf 102816082649251)) (lf 12685025441) (lf 16980386011)) (node (node (lf 31338296188951) (lf 3326211) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879686313) (lf 109963645616186) (lf 11879686313) (lf 11879686313)) (lf 117661167575234) (lf 1585320401457250336)) (node (node (lf 1548445) (lf 3260715) (lf 1548445) (lf 1548445)) (node (lf 855784546461073558) (lf 1966192) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906480325) (lf 136904835670185)) (node (node (lf 95119098552483) (lf 3359063) (lf 95119098552483) (lf 95119098552483)) (lf 33539064504349) (lf 14564368581) (lf 9298240007368016167116))) (node (node (node (lf 29139004497941) (lf 208915598770236) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 1245208) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 1135030266031145116)) (node (node (lf 101715631349909) (lf 3326221) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 125357748158536) (lf 12550840499) (lf 12550840499)) (lf 128106595147913) (lf 17248821409)) (node (node (lf 10671579287) (lf 3408183) (lf 10671579287) (lf 10671579287)) (lf 101717107974297) (lf 16040730831) (lf 131407546245347)) (node (node (lf 30239321546787) (lf 3514795) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 119311441649815) (lf 140203907735787)))) (node (node (node (node (lf 40134926082057) (lf 132507192107241) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218129416) (lf 3408241) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12819325087) (lf 123709622493337)) (node (node (lf 1237015) (lf 140203706269886) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 139649252048936) (lf 4228243495) (lf 4228243495)) (lf 11953868503918762827842) (lf 105784551419033653416149022)) (node (node (lf 120407194837147) (lf 3408153) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464594523139899412) (lf 1753174) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175328513094859710530) (lf 59930162274341)) (node (node (lf 1335331) (lf 3227973) (lf 1335331) (lf 1335331)) (lf 34638710399019) (lf 123709085573321) (lf 59930565189709))) (node (node (node (lf 385055) (lf 9445818464106941382832) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 3506553) (lf 1400875) (lf 1400875)) (lf 12819341489) (lf 52232909905947)) (node (node (lf 118209782161559) (lf 17249050849) (lf 118209782161559) (lf 118209782161559)) (node (lf 26941189365801) (lf 109963377180726) (lf 26941189365801) (lf 26941189365801)) (lf 1026937276964839618) (lf 140202699579551)) (node (node (lf 4093911069) (lf 3326241) (lf 4093911069) (lf 4093911069)) (node (lf 11437233557518980268054) (lf 128657893703776) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497035) (lf 1044961022799544484)) (node (node (lf 15235113123) (lf 3342667) (lf 15235113123) (lf 15235113123)) (lf 103916399583387) (lf 5839151171) (lf 139104127639781))) (node (node (node (lf 82814444134824463330082835) (lf 141303956054201) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 3506559) (lf 837765199746654370) (lf 837765199746654370)) (lf 17248428193) (lf 14698586269)) (node (node (lf 10330428896601853558792) (lf 3482023) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1080961229026328744) (lf 123157785346106) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 44535120453701) (lf 15101321425)) (node (node (lf 4228128799) (lf 3440943) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136309) (lf 131957099724906) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 1117020815994978472)) (node (node (lf 125905692565667) (lf 3539287) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810925) (lf 118761551593620) (lf 9298226494919463764140))) (node (node (node (lf 10182836931263069331474) (lf 140754468831420) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11611234469) (lf 138548666662936) (lf 11611234469) (lf 11611234469)) (lf 13624713411) (lf 1826911)) (node (node (lf 119309428007061) (lf 3260687) (lf 119309428007061) (lf 119309428007061)) (node (lf 12282388643) (lf 136352864600136) (lf 12282388643) (lf 12282388643)) (lf 119310502109321) (lf 7181475939)) (node (node (lf 14966579351) (lf 3178809) (lf 14966579351) (lf 14966579351)) (lf 16711622839) (lf 14966972615) (lf 130307900137643)) (node (node (lf 96218610196643) (lf 3391845) (lf 96218610196643) (lf 96218610196643)) (lf 16980091053) (lf 122060287959190) (lf 140203907735727)))) (node (node (node (node (lf 110512261243017) (lf 132507192074417) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 3359091) (lf 128104984289447) (lf 128104984289447)) (lf 17114325175) (lf 136904298930377)) (node (node (lf 47830836387863) (lf 17249067261) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 116560312827956) (lf 11879702699) (lf 11879702699)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 102815008776339) (lf 3522841) (lf 102815008776339) (lf 102815008776339)) (node (lf 99517816152213) (lf 138552827412566) (lf 99517816152213) (lf 99517816152213)) (lf 129206375243971) (lf 1603340847750348836)) (node (node (lf 2886000675) (lf 3227975) (lf 2886000675) (lf 2886000675)) (lf 34638576115755) (lf 132505178579145) (lf 68727060930661))) (node (node (node (lf 1433759) (lf 679987) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 3375485) (lf 58827831861283) (lf 58827831861283)) (lf 12819308705) (lf 1558295504352788506)) (node (node (lf 118209782210711) (lf 17248952545) (lf 118209782210711) (lf 118209782210711)) (node (lf 1369155862660497452) (lf 123157516910646) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 47834058006599) (lf 9371954918371161129118)) (node (node (lf 10537361557) (lf 3227941) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091735) (lf 139653010145376) (lf 105015777091735) (lf 105015777091735)) (lf 14027432139) (lf 132506789388489)) (node (node (lf 55528088969251) (lf 3162451) (lf 55528088969251) (lf 55528088969251)) (lf 102816351084699) (lf 102157552558725185994768402) (lf 139104127639725))) (node (node (node (lf 10403111059) (lf 140754200232120) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 100065759117336) (lf 1417261) (lf 1417261)) (lf 1153025970829394080) (lf 16980386005)) (node (node (lf 84122774184073) (lf 3178761) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 131953878499386) (lf 3557187619) (lf 3557187619)) (lf 1477224663142154308) (lf 141302345490641)) (node (node (lf 6375596059) (lf 3309873) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 136355548954736) (lf 31339638497305) (lf 31339638497305)) (lf 6375989323) (lf 61030211084331)) (node (node (lf 125906229469349) (lf 3490139) (lf 125906229469349) (lf 125906229469349)) (lf 12685107381) (lf 1540282755446358086) (lf 62129856929871))) (node (node (node (lf 117108257235091) (lf 210015244632126) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 102265856147496) (lf 12685025453) (lf 12685025453)) (lf 15235375299) (lf 53332690034719)) (node (node (lf 7969822190145161576596) (lf 3490067) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 6863008549520194945170) (lf 119860995244116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 53328528793625) (lf 3391803) (lf 53328528793625) (lf 53328528793625)) (lf 12416622761) (lf 1712209) (lf 129207851638955)) (node (node (lf 95668787273890) (lf 3539301) (lf 95668787273890) (lf 95668787273890)) (lf 9298010295745849426076) (lf 123709622509781) (lf 1144046262788374702))))) (node (node (node (node (node (lf 548899) (lf 1974385) (lf 548899) (lf 548899)) (node (lf 31339370061861) (lf 3342701) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705567) (lf 136904298930391)) (node (node (lf 117108525703317) (lf 141304358887615) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 123156577386536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530236715075) (lf 52232909938767)) (node (node (lf 50031738724379) (lf 3277077) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 131955623329876) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 15772442819)) (node (node (lf 10805829785) (lf 3277117) (lf 10805829785) (lf 10805829785)) (lf 136901614280857) (lf 62127843418185) (lf 1071985919098699946))) (node (node (node (lf 630813) (lf 141303419314385) (lf 630813) (lf 630813)) (node (lf 128104447385737) (lf 3539315) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866551) (lf 8265118743802991411352)) (node (node (lf 10256777031044749778962) (lf 17249067249) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819226795) (lf 1474612) (lf 12819226795) (lf 12819226795)) (lf 117111747322053) (lf 140202833862815)) (node (node (lf 981871590655615122) (lf 3440925) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 128657491050586) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314768067) (lf 125909316706469)) (node (node (lf 11476967587) (lf 3457353) (lf 11476967587) (lf 11476967587)) (lf 11584825526706189451290) (lf 1080987069898670284) (lf 68726792429645))) (node (node (node (lf 1543675923) (lf 3080313) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 3506557) (lf 102815948431523) (lf 102815948431523)) (lf 12685090993) (lf 122060489179290)) (node (node (lf 963870386419851410) (lf 3219847) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11879702697) (lf 136351656640566) (lf 11879702697) (lf 11879702697)) (lf 118211393167559) (lf 193520556818512)) (node (node (lf 1319069) (lf 3457321) (lf 1319069) (lf 1319069)) (node (lf 855785096552530070) (lf 138553766936676) (lf 855785096552530070) (lf 855785096552530070)) (lf 1712333) (lf 136905372803273)) (node (node (lf 55528894341157) (lf 3473749) (lf 55528894341157) (lf 55528894341157)) (lf 855786745484361882) (lf 1531270608053633044) (lf 139104396091565))) (node (node (node (lf 29138736029715) (lf 208915598770236) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 119856968712216) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 16980287645)) (node (node (lf 119307280507017) (lf 3244301) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959840803) (lf 117661166649416) (lf 3959840803) (lf 3959840803)) (lf 128106595147973) (lf 15101272225)) (node (node (lf 10805829783) (lf 3506485) (lf 10805829783) (lf 10805829783)) (node (lf 11511308765289750265880) (lf 139654889193596) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14027448523) (lf 13355938164705535475754)) (node (node (lf 1026919682631049378) (lf 3408225) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 103916399665309) (lf 12617996332616565440534) (lf 69826438324271)))) (node (node (node (node (lf 1597603) (lf 13577312605488510795824) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 3309935) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11732696719070832476190) (lf 136903762043033)) (node (node (lf 954848893111279762) (lf 140754603065534) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449485359) (lf 131952670539816) (lf 7449485359) (lf 7449485359)) (lf 55530505183301) (lf 69825364451359)) (node (node (lf 10404368998033204142098) (lf 3227927) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 119861129461846) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979639883) (lf 59930162520133)) (node (node (lf 15100813469) (lf 3547567) (lf 15100813469) (lf 15100813469)) (lf 136901614182553) (lf 12396716465226540220488) (lf 62129722712141))) (node (node (node (lf 1679517) (lf 9445818464107210014896) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 3424633) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833759) (lf 9150593986187708924056)) (node (node (lf 118207768879251) (lf 17249050873) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 138550545711156) (lf 16040583343) (lf 16040583343)) (lf 954875284611965122) (lf 140202699612367)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 34638307581975) (lf 139652607492186) (lf 34638307581975) (lf 34638307581975)) (lf 1679437) (lf 130307497435301)) (node (node (lf 12013854883) (lf 3244363) (lf 12013854883) (lf 12013854883)) (lf 105016045559963) (lf 5704933443) (lf 139104396091627))) (node (node (node (lf 1812127763) (lf 25233924152) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 3408255) (lf 129204361715875) (lf 129204361715875)) (lf 17248526513) (lf 15101288605)) (node (node (lf 18143619751945) (lf 3350935) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833321) (lf 116560715481146) (lf 132503030833321) (lf 132503030833321)) (lf 117661570236615) (lf 1585320401457250336)) (node (node (lf 1302559) (lf 3309867) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 2031736) (lf 1515577) (lf 1515577)) (lf 1941709) (lf 1117024664621449416)) (node (node (lf 99517145063587) (lf 3408215) (lf 99517145063587) (lf 99517145063587)) (lf 68723570860085) (lf 14564368533) (lf 9298240007368016167084))) (node (node (node (lf 46731190542357) (lf 17249050861) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 128653061865496) (lf 7315365933) (lf 7315365933)) (lf 6644359235) (lf 1135030266031079580)) (node (node (lf 119307817394325) (lf 3162383) (lf 119307817394325) (lf 119307817394325)) (node (lf 12148170915) (lf 1638472) (lf 12148170915) (lf 12148170915)) (lf 119311039013061) (lf 123709622460577)) (node (node (lf 12819095707) (lf 3424567) (lf 12819095707) (lf 12819095707)) (lf 136901614297269) (lf 13893198023) (lf 131407546245323)) (node (node (lf 30239724216359) (lf 3195235) (lf 30239724216359) (lf 30239724216359)) (lf 12685058221) (lf 122609976533143) (lf 132507192090831)))) (node (node (node (node (lf 145138219417609) (lf 132507192107185) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121824421) (lf 3441009) (lf 97318121824421) (lf 97318121824421)) (lf 17114325179) (lf 136903762026697)) (node (node (lf 30238247673875) (lf 141304359002361) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468967) (lf 100067638165556) (lf 7449468967) (lf 7449468967)) (lf 11953940561512800755778) (lf 123710025195735)) (node (node (lf 102814874558611) (lf 3424537) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973740197) (lf 128657222615126) (lf 101716973740197) (lf 101716973740197)) (lf 113813212455107) (lf 1603340847750594628)) (node (node (lf 2617548835) (lf 3342661) (lf 2617548835) (lf 2617548835)) (lf 34638710399003) (lf 132505178595529) (lf 59930565189677))) (node (node (node (lf 647199) (lf 9445818463007429755056) (lf 647199) (lf 647199)) (node (lf 32438613270563) (lf 3539321) (lf 32438613270563) (lf 32438613270563)) (lf 12819341473) (lf 1558297154224275530)) (node (node (lf 100615985488019) (lf 141303956250849) (lf 100615985488019) (lf 100615985488019)) (node (lf 62125695688745) (lf 116560447045686) (lf 62125695688745) (lf 62125695688745)) (lf 1026937276964864197) (lf 9371954918371161194702)) (node (node (lf 4093878293) (lf 3391779) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579116744491030) (lf 131956428636256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436448837) (lf 1062975421309026468)) (node (node (lf 8338730055520019054755) (lf 3178833) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276715) (lf 5839151123) (lf 130307900350669))) (node (node (node (lf 10134659219) (lf 136904835801273) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 3539327) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 855787295642878112) (lf 16980336845)) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466419) (lf 125356808634426) (lf 1466419) (lf 1466419)) (lf 40136939708425) (lf 17248821471)) (node (node (lf 6375612447) (lf 3178801) (lf 6375612447) (lf 6375612447)) (node (lf 31339772715033) (lf 136355146301546) (lf 31339772715033) (lf 31339772715033)) (lf 6376005711) (lf 1117024664621220008)) (node (node (lf 125906229436579) (lf 3359067) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810909) (lf 1761367) (lf 9298240007367613317292))) (node (node (node (lf 10182981046451145187346) (lf 2089087) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12684992683) (lf 139648178307096) (lf 12684992683) (lf 12684992683)) (lf 15235326147) (lf 53332690034775)) (node (node (lf 119307817394313) (lf 3293455) (lf 119307817394313) (lf 119307817394313)) (node (lf 12282388627) (lf 138551887888456) (lf 12282388627) (lf 12282388627)) (lf 128106595131529) (lf 6778806339)) (node (node (lf 14966841503) (lf 3211577) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 16040714439) (lf 131407411962059)) (node (node (lf 100616656707747) (lf 3424613) (lf 100616656707747) (lf 100616656707747)) (lf 16980091037) (lf 118761685827734) (lf 140203773485263)))) (node (node (node (node (lf 11275534473) (lf 141303419347177) (lf 11275534473) (lf 11275534473)) (node (lf 128105521160359) (lf 3391859) (lf 128105521160359) (lf 128105521160359)) (lf 17114325167) (lf 123709622395033)) (node (node (lf 47832447000599) (lf 141304358969585) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 120407194820755) (lf 3162395) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 139652339056726) (lf 846777897163571364) (lf 846777897163571364)) (lf 129207314784459) (lf 130307766132963)) (node (node (lf 6644097059) (lf 3342663) (lf 6644097059) (lf 6644097059)) (lf 34638576115739) (lf 132506252353741) (lf 62129722662989))) (node (node (node (lf 1695903) (lf 203416228479026) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 3391869) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 17248542905) (lf 12765570287405265141786)) (node (node (lf 819742003801809042) (lf 9482770506747171700960) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1369155862660481064) (lf 125356540198966) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 1468216364308684866) (lf 9371954918370892693662)) (node (node (lf 12684861595) (lf 3211559) (lf 12684861595) (lf 12684861595)) (node (lf 101717107859607) (lf 1867876) (lf 101717107859607) (lf 101717107859607)) (lf 13758980293) (lf 132506789388457)) (node (node (lf 55528894275619) (lf 3277139) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844221098) (lf 1744981) (lf 139104396091621))) (node (node (node (lf 12013723795) (lf 136904768684216) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 1153025970560958624) (lf 15101239453)) (node (node (lf 101715094462613) (lf 3211529) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 136351925076026) (lf 3557187603) (lf 3557187603)) (lf 1477220814650114056) (lf 123710025113761)) (node (node (lf 4228112407) (lf 3375413) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 138554572243056) (lf 66524279119913) (lf 66524279119913)) (lf 7449731147) (lf 59930565173323)) (node (node (lf 125906229502117) (lf 3244383) (lf 125906229502117) (lf 125906229502117)) (lf 12685107373) (lf 12617996332616565440534) (lf 62129856929839))) (node (node (node (lf 99516339626131) (lf 210015244501054) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 109962437656616) (lf 15906250925) (lf 15906250925)) (lf 1017924579749298371) (lf 69825498701911)) (node (node (lf 7969822186296669536392) (lf 3522835) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 123159530176596) (lf 1482805) (lf 1482805)) (lf 8560226109437932765320) (lf 13060772240729089523746)) (node (node (lf 53328528777241) (lf 3440955) (lf 53328528777241) (lf 53328528777241)) (lf 12416622745) (lf 53331750412361) (lf 1071986469458690250)) (node (node (lf 100066833784994) (lf 3359083) (lf 100066833784994) (lf 100066833784994)) (lf 1564735) (lf 119311441764553) (lf 1080995317913600174))))) (node (node (node (node (node (lf 141841429446674) (lf 62129856946257) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786647049) (lf 3162479) (lf 26940786647049) (lf 26940786647049)) (lf 69823216672815) (lf 123709622509721)) (node (node (lf 117110136316053) (lf 141304358756543) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (lf 46734412128323) (lf 69825364451415)) (node (node (lf 50031738740763) (lf 3326229) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286629) (lf 136353669906516) (lf 33538930286629) (lf 33538930286629)) (lf 50032947060803) (lf 15772442787)) (node (node (lf 15100813471) (lf 3162431) (lf 15100813471) (lf 15100813471)) (lf 12416524441) (lf 62128917192781) (lf 1941613))) (node (node (node (lf 630829) (lf 141303419314353) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 3252619) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 9150593986187843240088)) (node (node (lf 10256777044239291965458) (lf 17249067233) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 981886983818403986) (lf 3490077) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (lf 981897982156300482) (lf 130307766132933)) (node (node (lf 12013838499) (lf 3490121) (lf 12013838499) (lf 12013838499)) (lf 11584834533905444192282) (lf 1080987069898653896) (lf 68726792429613))) (node (node (node (lf 1812111379) (lf 25233924152) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 3539325) (lf 129204227498147) (lf 129204227498147)) (lf 12685090977) (lf 15101288661)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 138550679928886) (lf 132503030849705) (lf 132503030849705)) (lf 118211393151171) (lf 1585320401457250336)) (node (node (lf 12684861589) (lf 3522857) (lf 12684861589) (lf 12684861589)) (node (lf 828762948696850582) (lf 139653278580836) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906513101) (lf 136905372803241)) (node (node (lf 10773132750418941878306) (lf 3490133) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1548349) (lf 1531270608053633044) (lf 139104127590605))) (node (node (node (lf 46730922074131) (lf 25502392380) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 123155503644696) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 1135030266031145164)) (node (node (lf 119309428007063) (lf 3260685) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959840787) (lf 119860189937736) (lf 3959840787) (lf 3959840787)) (lf 119311039013063) (lf 17248821457)) (node (node (lf 12819112095) (lf 3522869) (lf 12819112095) (lf 12819112095)) (lf 12416639157) (lf 14027448519) (lf 13355929156955920744490)) (node (node (lf 1368103) (lf 3440993) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 122610110881991) (lf 13503521126143666798638)))) (node (node (node (node (lf 13020446866) (lf 1657386792661942320) (lf 13020446866) (lf 13020446866)) (node (lf 10920724715757726105608) (lf 3342703) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12819325111) (lf 123709622493385)) (node (node (lf 954862087519248530) (lf 140754602934462) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228243499) (lf 136350717116456) (lf 4228243499) (lf 4228243499)) (lf 55531042054213) (lf 69825364418639)) (node (node (lf 10404369013426501156891) (lf 3277079) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608782356) (lf 123159664394326) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979607107) (lf 59930162520101)) (node (node (lf 15100813465) (lf 3178821) (lf 15100813465) (lf 15100813465)) (lf 9150418326558640242840) (lf 12396716473473078771788) (lf 62129722712109))) (node (node (node (lf 1679533) (lf 8892402629997261095088) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 3449251) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371806279240076607646) (lf 1794139)) (node (node (lf 100615985504407) (lf 141304224686305) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 139650057355316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026932878649893058) (lf 140202699612319)) (node (node (lf 4093878299) (lf 3277089) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947558) (lf 125359358771296) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448843) (lf 1062977070778040516)) (node (node (lf 15235080355) (lf 3260747) (lf 15235080355) (lf 15235080355)) (lf 103916399648939) (lf 5704933395) (lf 132507057873101))) (node (node (node (lf 3422740499) (lf 141303956185305) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 3441023) (lf 129205167055019) (lf 129205167055019)) (lf 17248526497) (lf 14698586317)) (node (node (lf 10330320810210796666888) (lf 3416479) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16174686381) (lf 117660227125306) (lf 16174686381) (lf 16174686381)) (lf 117661570228418) (lf 193520556703776)) (node (node (lf 2214846491) (lf 3457325) (lf 2214846491) (lf 2214846491)) (node (lf 31339772813353) (lf 2064508) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 1117024664621449384)) (node (node (lf 125905424130211) (lf 3424599) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860077) (lf 119311307415701) (lf 8855504637150434525356))) (node (node (node (lf 46732801155093) (lf 17249050813) (lf 46732801155093) (lf 46732801155093)) (node (lf 90673421238059478307651620) (lf 131951596797976) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644392003) (lf 1135026967093543068)) (node (node (lf 101715094446217) (lf 3211535) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170899) (lf 128656283091016) (lf 12148170899) (lf 12148170899)) (lf 128107132035269) (lf 9445746397715736690848)) (node (node (lf 14966579355) (lf 3506487) (lf 14966579355) (lf 14966579355)) (lf 12416639145) (lf 14966972619) (lf 131407546245291)) (node (node (lf 1324083581899038754) (lf 3228003) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 12685058205) (lf 122060287959238) (lf 132507192090799)))) (node (node (node (node (lf 145140366901257) (lf 141303419363561) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447402149) (lf 3457393) (lf 128104447402149) (lf 128104447402149)) (lf 12819292335) (lf 119311307448473)) (node (node (lf 47830433718291) (lf 141304359002353) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 102266661453876) (lf 7449600047) (lf 7449600047)) (lf 11953940565911115702338) (lf 123710025195727)) (node (node (lf 120407060603027) (lf 3473689) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973740181) (lf 131955757547606) (lf 101716973740181) (lf 101716973740181)) (lf 129206509478091) (lf 1603340847750594596)) (node (node (lf 2885984291) (lf 3162439) (lf 2885984291) (lf 2885984291)) (lf 33539064487979) (lf 132506252353743) (lf 68726792478797))) (node (node (node (lf 647215) (lf 811091) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 3187075) (lf 58827831877675) (lf 58827831877675)) (lf 17248542909) (lf 1558297154224275482)) (node (node (lf 118208171532435) (lf 17249018097) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695672361) (lf 117659958689846) (lf 62125695672361) (lf 62125695672361)) (lf 1630279) (lf 8265145767599913156766)) (node (node (lf 10478020867438799962132) (lf 3178789) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 101717107957927) (lf 136354475212896) (lf 101717107957927) (lf 101717107957927)) (lf 7315529805) (lf 1062977070777794724)) (node (node (lf 1351717) (lf 3211601) (lf 1351717) (lf 1351717)) (lf 105015911276699) (lf 6107586627) (lf 130307900350637))) (node (node (node (lf 10403094675) (lf 140754200363224) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 92369177608216) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1153025970829459632) (lf 16980336797)) (node (node (lf 10330428900450345582600) (lf 3547567) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3691421747) (lf 1523770) (lf 3691421747) (lf 3691421747)) (lf 44535120453641) (lf 15101321377)) (node (node (lf 2080595991) (lf 3211569) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136297) (lf 138554169589866) (lf 66524279136297) (lf 66524279136297)) (lf 7449747535) (lf 1925227)) (node (node (lf 99517413531813) (lf 3391835) (lf 99517413531813) (lf 99517413531813)) (lf 11658617006051033448476) (lf 52232641470487) (lf 1957999))) (node (node (node (lf 86321931657363) (lf 69826438225983) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 98967321215016) (lf 15906218155) (lf 15906218155)) (lf 13624729795) (lf 53332690034767)) (node (node (lf 6789122479188201341064) (lf 3326223) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824099) (lf 139651399532616) (lf 12550824099) (lf 12550824099)) (lf 128107668971721) (lf 6778806307)) (node (node (lf 8191210140627843104918) (lf 3309881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614297257) (lf 16040845519) (lf 131407411962027)) (node (node (lf 100617059377319) (lf 3457381) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971885) (lf 999917878962077846) (lf 140203773485231)))) (node (node (node (node (lf 13423018121) (lf 132507057856689) (lf 13423018121) (lf 13423018121)) (node (lf 128104984289445) (lf 3424627) (lf 128104984289445) (lf 128104984289445)) (lf 17114325151) (lf 136904298930329)) (node (node (lf 47832446984211) (lf 141304358969569) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819243183) (lf 119858847760436) (lf 12819243183) (lf 12819243183)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 120409073901723) (lf 3195163) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 123159932829786) (lf 846777897163571348) (lf 846777897163571348)) (lf 120410416439491) (lf 128108474425541)) (node (node (lf 6644129827) (lf 3375433) (lf 6644129827) (lf 6644129827)) (lf 34638576050203) (lf 132506252353737) (lf 62129722662957))) (node (node (node (lf 1695919) (lf 1859763) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 3416479) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12819243169) (lf 14967070923)) (node (node (lf 963857191877664914) (lf 3162371) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 97318524526761) (lf 1490998) (lf 97318524526761) (lf 97318524526761)) (lf 1468220762757849154) (lf 9371950412022486253726)) (node (node (lf 1286299) (lf 3227943) (lf 1286299) (lf 1286299)) (node (lf 105015642841239) (lf 128658162139236) (lf 105015642841239) (lf 105015642841239)) (lf 1679563) (lf 136904835899593)) (node (node (lf 29140078370853) (lf 3375445) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844221082) (lf 46734814781461) (lf 132507057823949))) (node (node (node (lf 12013756563) (lf 1153058409375531192) (lf 12013756563) (lf 12013756563)) (node (lf 4094009387) (lf 109961363914776) (lf 4094009387) (lf 4094009387)) (lf 1153024871049330848) (lf 16980385997)) (node (node (lf 119307280507029) (lf 3227913) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959873587) (lf 138550948364346) (lf 3959873587) (lf 3959873587)) (lf 1477224663142154248) (lf 141302345490593)) (node (node (lf 6375596055) (lf 3391797) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119897) (lf 139654083887216) (lf 66524279119897) (lf 66524279119897)) (lf 6375989319) (lf 61030076801099)) (node (node (lf 810742502202319010) (lf 3318163) (lf 810742502202319010) (lf 810742502202319010)) (lf 12685107357) (lf 1540282755446358038) (lf 69826572574799))) (node (node (node (lf 117108525670547) (lf 1720444884026638398) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 116559507521576) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 53332690001951)) (node (node (lf 7969822190145161576584) (lf 3178773) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286643) (lf 125358553464916) (lf 33538930286643) (lf 33538930286643)) (lf 8560262138234951729288) (lf 15772459235)) (node (node (lf 1297054836638056472) (lf 3506491) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 16711622837) (lf 62127843434569) (lf 1071986469458690218)) (node (node (lf 100067236446375) (lf 3391851) (lf 100067236446375) (lf 100067236446375)) (lf 34638576148511) (lf 136903762043093) (lf 9372026984762365821102))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x28cc62585c29b0f106c22e4d8580de0c3a6c1c71516f227d26c0c78b1aff218c694cd29147935f64fb85c09af700e43f388f513be28326bcc237047618dc31a81051aef0424287850b172135d661d8716935328dc4d44d7388e614f4259433d83460cf41904d6f916235bc6b8c66318a935be4398d6d8cca32d26b5c867147623645248b8299af167466b4d6980ba02f262ac3f518a9359e2a385430e5d35961b783429ac7197c64288730cc231526b0c88b111e107c5f547d38a9a00c433087d29abf15242564d5d965e18145884d5b9ab62ba43028ae49ab7182430d8b0e9ab315242594d579a9e35563e48bac9aa7353c6a8c7c51759353e43983f3175935361ad801301ad352e0b2817108b52eb632b8bac9a9315c42b2883293fb23644fe8a1b0ec618c441e4d478fe216544194d458836223a6a1c387031e03fa6a0c61d0ddd34fe1f8831e9a7b18042fa4d3b85d20d1269cc145196934de16884569a6b2f544224d33919e27943644d3183e608b2697c1f5068d34b62e28d2b938234a64678d2794562112692ccaf1089269650c89a49a471a742fbc4c50bed34863c3872e9a3f19d43644d1d8802332a68dcc3f1455346613f80309a2f0e1442d4d15870a2162689c34d10b534460f383469a1f218c686cc331475342e306885c9a131fac5ef4d0791b229246654d059836176a681ca2f139d340652589ca99ff00e420588f31416262267ec6ff1081328626384a1194133ee4848a37125532f62aa8cbc99f30dec6494cf786f6318a67ac2c508a933ce17583db063933c61bd82d108a923de4f088cd8072233447b4cef879a0e8a676c5b10cea18da675c83f0efd33a6090864499cf270451f89e499cb16242704ce388e21322670c1210789251e3df803091af235c4a34943945e250a66fcc3313e133766238c0299b712a43974cd98f8620d266bc7bf106933560f3820e996b1f0c65a4cd38836319a668cb7712c1333e5bb89c2991f103c6474ccd85e210941df4ccb8cfa21f2664c87b170f2e1c5244cc79866278a662c2a90081330e46889e69983271c43388d514892ec65d88a48997f23545198848997b155c43c4cbb86fe216a4afca3f12bd32e66298878996f1a542f949f3947e27ca65ac7c5006132ce519891993d62462658c74510ad32be4688a2c923b28dc48e4cad8ce6325a655c8d1145a211a61ec74b187932a643e856310f5329e3588040994b00e408688ef123f28e448f4ca385e20f841df4ca18a2a11f264fc849193b30d443e4c9b8bb6158443c4c998fbe21e264bc8d9149221f264ac3f106ce1162649c2d108b932461f383be991f0bc41a24c8d895600c2645c5a90b892516174836d0689234e469894499131a9c643c5230c8932163e4803099070e2442c4c81909631fe4338c7d945631ee51f8a3c98f3181463bc8b910ad31d62ff885c98e717fc42d4c7186fe2162637c60910ad31b620a8b8498d719e443e4c698ce617ca633c2e906ce0d12612cc25041d319635585f898c70b4422f4c6198220c3262fc8d9149221ea62ec5250c89259e46b896698b71fcc0204c599382233c62bca2b109131561f9803098a730d44244c51909628ac51f895f0621313e1748369068d31362e28c4b91aa271a624c8ad10b5311e2e289f793ee28644e24c458622310e4e38c4193d6259261fca3f1381267e619899e987b0e0c42e4c3b9786258a61cc37b03b608a261bc87b186b28a4619ca4b149130c64078c2f945a28bc50a4c2d8d5217e249fca27127d30ae4568c2986e621624bcc8d912f1309e514884a984b25144698c2098471cec2548502984328c442549a791aa269a60fc7b310e5307630a88569837273c5178a4e98330dfc45b8858982f23c44cdca27133530562fe85f49827229c301869f0ddd30464258bd397a6257a607c2e906da0d1a606c8b510ad302e44d8c0987e221ca4a5ca0b1295301e16c83cd061930162a480309807123c38c4c01829619b429f854d0f052ffe44f861f10b52ff61918bfb87de2fe61f6803097ef16ac41e4bf58bfe17ca5f9c4650a62144424a8bf1935228dc4c74bef8e661cc42a587c100612fb639987310a9612b25f5c57517c12fa6128878497cf1bcc3c4876497cb28ec5f1ca4b13f92f86156804097bf22744454bdd84820f025edc429084e01025ecc70310812f5e3f8889711152f564f98bd3947e28aa5e8ca6700de2a825e7c0630b852f361868bcb836e1cd25e4c4290d66224a5e3c413077d2f1638a8bc391a627da5e0c09d06612efe5d889ca977b1dbc441887297771abc5dcc6ad00812ede4628069176b230c0034bb3919e27042e14bb191b226fa5d7c7350e5e1d040ef4b8f800e07145c74bad8caa00c25d5c3eb0f712ea617b8ba785f2003a5d2c77f0f0a0a0c2a0803097471fdc5d0c7f500812e7e4778b9d80522e6e46288e29733230403488bf917e001a5cbc7050a4a1e0a5cac7050e0e003a5c9c06900e22e460038b8f805222fc51b88e0971b28a45c5ca4b12d12e264e58b8791b228a442247b98f761ee40184b8585d60f6c1df4b83880221ea5c0c4c10a3e11f25bfc00716fb00e44618a3911dd2dee477803896f3218c5bbc8d114812dd641e88471436292c5144b7388ea11cc3be4b7186ea03fa5b7c0b30be92db625185d296d7021c2e94b6983b61cca5b3c13b0061) (ReplayFast.packedGroup 6 0x16245088dc09e9705a422e4f4987c221cc7a3c45708b209f42a68f45828a00c27a1c60d10b53bee77d88089e83378c79fcd0d1c9d3cf60c6845a9187230c0034b9b857200a45cd895699d733ac1de4f3b8052124c4728993944e264a79cc28b05120cba79bc24f0779264651c89909e6b0f844394f338e96188442f49cf945e273c2ef4f318e962162797c0570276023a796c1a503c93cae00d80f6835b06b40d583bc9e5320fc37f870304aa0ef2793c01b0c4203fa792c09d14c13c8e68688649e43059406245418a821f4278fc25107793c7626185f49e37076c6794f19898617ba78bc6a911253c3e25b8f0e9e2b058c09c81909e2708cc5f34f1188fe3c3e2bd84fa9e1b1d1c42c4f0b878e2192784c74b1c213c1e3a5885c9e0b131c2f74f038a4211f2780c5b115f53bfe45d859f10653bf64058efb90ca31ec5094ef9894e1cba5d2c0930691251e1e283bd027a2e923e6c7c1128d1f2e3e5802f0f993bde01c88ed12a9265e51b89969deb0b7c20083a29de700b401587ce9de314fc0184eef82e205d45fa4eed9482279c74288669dd71024348887c9dd328445c14ee7854e0952772c6650cc600c2771c65f0cc200c2110c2230442140a770c449086e0d0a76fc321063a051c0464edd883202bc1a24edb8a8e168276cc7471bb53b5e51f85ab143b287441e4ed589a61b12769c1cf0e612fde2478aec938f271c5fb89eb14453b463f9842711193b3e3f98ecd883a2232653c6b3194d37be2d58dee9d9318246584ec19d821fcc3f88ec90d6601024fbc1c3091e27da765c7390e6d3b2644e87f10fe63b1e4478ec5883e0102761c13d00613b0644e888b111a3afe35886b31d6d3af621580409d770b6416b8ab0978b123c5e28bf69d7315142d04eb7883a010275ac54510613ac60208bdb1d613ace020842d1d631acc4474eaf8bfe2c4a756c1710bf136b63798b489a6736b46998df491db28dc4764bc5978a2882755c4730a513aa60a38cb49d4f20f469985da9d4b10544494a07946e281a751c039014623cc505890e9d430b6418649f78b8227dc38c4e9f8f3e1c5a74ec0c91bb13a6e44a888a9d33227442b4e978f0e218a46ac06f11aa291274ac79b091e3a4e4318ccf0b81270e51789c29d2319f47064e8f8bb2137a468c8d110c527d651789f4922b28bc48a4e8d9142216a745c8b719753a263bd86449d0f29044d1ca2f13453a1609986c892e326344b84e838dfe1cba6e7c00b00b6373a6c8cd9110f53a060ed82269cff017c0914e7d85d2210273dc79b10c539e617888409cef1f5c4044e75870e1152739c3fd10f539c661a88789cdf0bec4204e6d8f3635fa735c7d710f539a61758cfc942f286450b4e678b12136a68dc8451a361702732c2ef1081398e39d8cda9c2b19e470a4c41938e31041874e618f123742682cd0510f1397e50d83309cbb1cec41a48f191e200e25bec00703da2df272dc85508b939663de8dcc9caf1f5c4184e55998e1b22729c87d1c120cc25c6c3fd171928b6516884c9ca3226c6a249e993d627a2727c78b10c5393600581211b9d2f965f287649c9731f44354e4989361d32723c525172e0eec3224e458f361c52721c7870e6139066fe845a9c7f0f344334e3d908a1e1c5bc4e3b9a02278a51ec7871c5d233e4678a3d10c52926423879b16f128464048a491496284271cc2eb077d38de04381009c6b34344334e3390c638c668688789c5f2de44234e2d98f62792715c37901fd38a67098e0c9c4f0bc41de4e258f0e21ca711c3fd1119387e0318e1e9c4302041914d3d816634f270fc47f0ba5387638488409c3711fc27d4e198eee0f1270bc60d1a2d38565c38878982f305c01c4e13945a2112708c60910b9383e03783109c1b16243624e0b865e3826527896d945e25b2703c0b306e203fa702c06f1c0736244254a1b93a227ac4b748d991b2286c41e47098012002c3844d33939a28fc50e49c19a662702700c47908ea13f26ffc84919871b24516ccc3145937f61e3886691ab23544e38dd89397272c46c89e30d9137ee1b0884a9bf334045144df798b237626fac09d0bbd37ce2ef8cbf997e27426f8c9bf013a23644e585de9bcb37941874def891e17026f6c7d7105d37ae2d485c09bd316246f3c6750d893796680895c9bc71f6443c4de18de61e246e34ddf8ce61f5c4454ddd9a6a300a6edc38310b137662d485c29baf34d438b4dd5909a2f5438b4dd38b522dd26e3c7d91b8e21e26e8c6f30e2d373e29486449b9b225c4394dcb9b2a123c6234dc98e1221026e3ca4911b237164f887169b871f646e048d1948223444fa87169b8319f443c4dbf96ee36ba672c48f19c92dde5bb89f49b7b0db4174831c9b7716244044db9891a1c526dbc485097213726dac5b3117d36ce2d685af17212e364258b8d066136c6379879309221c524b4c969149624426d7c79110c936b616f883c9b5712dc27e86249b531bcc5dac7890e2913562f084d501a5230e51c88c2918b23142448bb4973f2e7c01c4da7896e17826d2c2d70661368e3b487650a6614426d0c06b061d322e0378c8a91c323840144d9f8386300a6cec3c71b3734a44334b7996f228b26ccc5a91b2f01bc2e14d95891e1c526c9c35f109123066238714917f230445f4d9187fa0f1c22d4d8f8f22218a6c6cb791385362e422806f1b13)) (q (ReplayFast.packedGroup 6 0x42c16d85dd918e2482051c105020e27344f286c50d9205e4297855102fe028c495892d0bba116422e89a911da2e7423583c70562144c11c879511f5410e1bc8858a0831bdc81445598ab240a4289848d0a661c6a81fc559207b12544c7903b932e12f281cc403202940de2ed85df0ab2134c36289e3186621f47e6903588063a8a819c90d11e140c617981faa05f3f3480dc9bb149933ee29f854908f926be2d582d9135e27344f285db0bbe1b14364855302a2406c1a7835b014618dc4ec89c3204e24a2051c151020a04240bf8cfb0145406e2a981c30b5640bc37a86f7204e26fc4e4898112ce18dc31a8ea1020a0424297901aa04f1bdc37a85c11bb2123c0349026a05f070c2d582d9125224d441e89d91896259c31b86351bb23a84082852f00de0f24816c17f2057232c49749af8b560b6461f898d137617046ec86370c6a1bd437b86f3091e1244038806f00d2041c81485db1a02278c36286c90aa205fc28989af125d40a62ac9027897a001c4ce502585b230fc4af89bb06223a8437a86f700e201a41e488bf11c2408e24885c0935b231c4d65021953e19d454e501f96462c4c33a8b30a03b299c80a8a64a0370f245c85019917e041c80bc92b02fd40562d586c50d9232f4473892f02fe04ac09886370b86270c4ec5013923e2dea808c5b10bbd403e5278caf201b211c805d00b06ae0d7454a500b94ee0d4c53c5009a012402c58f8687161d402e33c867d1619402659d8b1d0cea2cb2803c2df065d40161218780a007174c23885f4a00315a42b985009fff09444a34ffd966e2d6c53886c90d8a05f47fdc17b1ff3161c2c08b9e9fef31f46d74ff581120fbc18f4ff3813a178a7eccfd914e93fc67f88a7906c2296a7f8c35906ae295a7f7cac10f222af27f6c3610026084a7f5c16903213fa63e6803109561cd27f3cac515ba3f345b14fe584a23dcc3bf4fe39ee61df27f0c03f0ade3f7e3c289d704a53f762b9856f08f93f6e0b980c29fb329747e68a5a9faf15cc2674fd39fa62d643c88b469fab3f345618de315813f4e5ac8fcf168d3f466d687910e293f3e37987149f673ecc5a9879116813f36200887c9f9715dc35d8fc9807620027e3c57710023f1601d86bc9f871c1c35cc2ed10811ad635c803d0d693f0640b881d0ef93efe38288409f7b05cc05f4fbb894a13ea7dcc2ed108206a418e4fb7863e0c9417681e09f6b174c2a4866d028a040427a80209f671e2c3cd8b3e9f372a3c56e8aab144e2d0a6b1ca4b0cd9328e251800e949705242e94a1d8c9e287251fc0b9068928e6169827d04e21dfa51bc473093e288250cc00905de2862517ce3f10c61e6c5514a27879a1e6c512ca1f144733444324a218efa275c3ea49d5834a275250fc1c3180d287631f865313ae00c250cc08114170c8418f827f03c127be17982f5001d27b637f84a313d7149423e49df8c2a276e39f885c93af1df413b878493ab09cc0ef49d191623e6a4dec8b31ac5262e2078ca28053262c01440079316001a499c98b1265241e4c589068073277c01c49b193be26c2498c9df1261239e50588e69197282c46548c9941623224d7ca0b135d24965138924918f289c463493b944e24ea486ca271219240e513890291bf289c46f46fd94721bf24d5ca391355252651c8948927328e449c49019472240247eca3711f9261e51b8986921328dc4844929945e24a24ddca3f1439068651f81a080a728fc029498d947e275a4bdca3f12f5260652589d484df26341374137931a04da479c98d11e5254e4c689809237263448d48f993d623e2475c9eb11d525464f589da929f27ac4e848fb943223ea41eca25107924d6511883c9253287c41e4927944220f237ec9ed0df924964f786fc8b7726f42dd48fd937616ea14cc953053109be4a8826e91f7253c13741a1926a068209bc929026d23e6493813691eb249409b405391f2014a479c8fd00a523ae47d8052807323d401c48e791e600e2014c8eb0051239647280289197239c01440079196001a464c8c9000d231e46380069f6315340184be98e0e2fa27d7c6f3178923463cd88d09c3b017c70e4d539162354a7bec6ff1ef90cf6179833c9e670e347994c838e82320a793c38d1e4d3b761b88edc99230bac6484e118e7e3842796c2731e593eb64568f349f570dfc6794f1b86f63c6a755c53d1d553ea63a0885c9f4f1bfc3da87309f4b006c07f4fa38a461e0a664c3fd19913e862c884fa9f3f068c1004f9d8f5a21ca7cdc3e11f3334e422f4f978a461df27cac18908bd3e4e2bb856910653e46416856b10693e3e29185789f1b0d445e04a039432280a725ce4b10913e2e00d81009f1307641184f879866378a4b0ca2f12c13e163438afa9f0728ac4ffca3f13fd23be09c845891c73d8c3f1803911de28e447188630f321e5c0144f8184820aba7bfc49d08f93df63da877d0a7a1cba7bdc16f077d3de62d88af89eef1fbc7bac7ed008134e669c88729ee71ebc3d880309ee30994131830c9edf1ee44394f6d84920ef2476c8ed00713dae13b82549ed3152439a4f678d3e223a7b2c4df09c2118c24b4f6387aa219a7b0c297052a0cba7afc4091ebb1a0c43e406b80d60f541874f5b880e2e7a474c02913be23a27acc6871eaf16c42ed4f55906e1c527a9c78b10c93d4637688349e9f20b42a388329e9b) (ReplayFast.packedGroup 6 0x2cc2825c5b90b6e041c5bf429996a217fc42b87390532294c4f48b31120e1b12492cb530b122bba483c739210a16245a54299a0c2378c5a540a3a012028c3858299120e2c245958b39155a2c6c5488b650b520b6481c887d1f9a10142018ac7124a2d841ae8849145628cc61f89e90b8601bc80a4925924a30a281cc5a9149e294c4e18d03209a24a2483c70b2012241c81c8b6316762a4c58e8b0b209e2aba81cc9072012412c57c8b1915022c3454e8b0f0b560d744248a2b145228cc61f898d186627a42e1863710fa01bc0839038a0974024483904aa12f27a4362504b954a2c8c59882d90e16425c2d88a4f14a6270c6818caf125227a42ed884520962c1a84bc87d080a100c2d88b4d160221145198d8b13d2405284ac6ff0f66422e3be88730a7e423a483c90716a140de4be89d91af20e82483cb130e1640248459091206e2a9c54d8aa1153e16a484a8a4f149a294c4e18d03131a27a42e185c10bb6177c31a86370d8a1b2402284630a16041426980c9092a01cc4838994a12b3f346148a94a06f2c8c81b8b30a1270f2447050918dfe1ecc439872f0a92423e0a58668a06f402481b894f14a6423a81bc5b10e16176c16c8b01206e423e7e68c29157d422e552908b1645423660d8878a11724945985037949e294c4e1892913d2412a492c5b10e722c048428b4b1c1a279c4f289c31a0626342e185c10c6e18d40378069020e40da14cc0a305322d3c5a88aa5124a2cc2844c559156d421e1c58a6aa10b1cfc57650838716217a492d00916262494591508188020cc283fca4d10f124964929060a0fb0dcc7ea50719bea2b0a492d07d124a16c46f187d9149e29345288a531a06263450b89e90bb612dc840907115da1854254907ea0e31bec37c85b120e1420637d86f90b621cfc57690718b1212ec40490710eba042431e507f90be13fc1c5801ca0fb16c416c89bb149a41ee8308de3124b35bc5a5429981461c2c804892516562ce45568b6116362a445b285b105b20d744248a2b1452257c4c689bb18660a62492c925154941ce3ec8e14924b24945a85071800e267470684bc924b2c4c544900920e62494527905f995e41c282dc4a308f9249682d898d12be1c2c5a68b2310fa100c2028879106e0a6482a8b330df21bec3af87e30c7a23c408488c685330d7443e8403080a21e441b8849145228cc68089e90bb6177c236856120be23c40dc8299124941ce16c9073151e2a0c2d890759376349a839c2d920b626ec82ec5b11645416e51590708147028c59e49af856a203a14cc8c70ebe4172051c391135e4024051829916562ce45568b6116362a445b285b120de070c8394299a0120a6458c8b1d15022a741ae906f03860b645158a2913e6257c6199055061a21f443c8b1507960f2420284030de61f8c38b8b7b0f262e7214cd00920b62abc5508aab153e16c414c88451c2a28ac514898d1376340461982e505ce176c2ef887d0ac20574201839d11e218f423588c6a0b7402416c905b20ea2cb45418b2903860d748378a2b145241544f9895f18662c9438b830d10fa21e43f187930f2a0f2c83cc40508062e7a83ac2d90b6223645149075108a2a3a83bc83f068941d616c85b111b228a4838cb4d20df0d74423505ba0de4024379905b20e2415459250718de641c482a8a8a9a0f341c5145073945628a4519895f131a340461989e90bb6177c82f887ca0e31bcc839835d108e30d48385073a0aa2d52838c1c30de620dc82a887d16aa0d744238a2b145228cc4af898d1a0227a42ed905f0bbd41be16c8a85163e2cdc2d8835d108e41545158b330de626ea051d00901462c4a836c0c90d9141ae14489570575028e0518b22a0d30b7c80d455986e6216a051cb3101462d3c55283fd0b620b642ac89bb149a21f45a8455995121bcc82d81c307fa156466550678c3241961bc885a8147028c55249ad81260d1214cc6f320aa2a9a051c0a3151107a61a6830e81470b642d881c3014607a45b28ccb149e156449441e985b216c44d688d9126a26ec4948ea713c6253c4a8896b149a25f436286c90bbe18dc31a887d0aa614bc0bc8151020a0424235905b1af20e841e383c908b2116c470834d06e60ac447688bf15923d840f48298935b070c379855910fa416a2acc6f30dee1bd42d88a4f149a27d4681898d0bb618dc31a8109135a156282cc6191351028e16c85b120b2236449a89bb124e278c4ae894f12a2177c0e182d90b6218dc31a86c9072a0c4c75080c9069a0d3c05150639206239282fc15d080621e42b088e7125e18dc364810520bd41665a786f70dea070c16c85b10b7a41644af898d0c6e0414084839506263a841ad8075117e23fa830d0551691417e1ca817f06b63a8282ec04d0c79416637986f50b6227344f28a4d0bb6177c0ae86c50aa6416482dd05516b14166201887920ae00e47068a0d0fcd415e20188790ac2305c25e50558cca198c829c7b9203f315443949af935e2b5a47dc98d0c6e23ec31a49afa03e26ba828cb110cea2c82827c35d05b216a44248a2b145228cc61f89bb1a0241364f485db209740f4362504995062ca40e1835d1092409451549af935e2cf2823c495000e265281ec46d0aa617042698535207926be5808b1316462cc455289af1511411616c89ba93530e2c42d48fb8bb6177c82081571376))) (q (q (ReplayFast.packedGroup 6 0xe2c7a150f78e2e20dc81250f5838643ce6ab8b3ca1e327a436450efa05a1b22876cd57157943ae3c38cb51aae2d04874c80b10120ad47fc50e78b5a439637c8928a1c718342f985ef016202b409186450ada11dc294800f0f72438638382470efd436e6a98a8d0fb2436a86fc5a90bbd43760e28d57150d436e0d08a8aa0330b641e58071061d0ace05182b320322d3a86cc16908b5435e187812d074543560098210a1a71d942998768a1a3247c4a4823f074a011c08650cf92922dea866c6ff0f6e1cd2865c01309c140663289019160d42463ce8587101141260bf86caa03329fc1ae884714562eb44f983f31aae21cc57f87870f76070c80c501f838630447504de183861c6a159c0a3169e0acc3288b0a8567194453f82b30cfa2be4824901f1bc132961488ca4a0930d341ad885b0c1a298280fcbad0cae19548248a4f203e0a0c3dc8cb504fa2c0c58287d910f62e0c1fe8ab520a70dcc22b5049838627d44b08ea1078e21cc3c386570f7240666e88b0285670acc6f0cd5715fd0ace0e18d53160a378458181a18caa195c82940a3954a028c59841078fb22e0a051cb510342028c544810706ba0acc33c86830d022bec5959049164221245158a31145228cc61f895f13fe234c61989e920322dec47888ed1256255484890a31b2e17042e18071173a14d485550a386ba426e16c909aa123237c57d835d05b220dc2d685af118e06e41888ea100e201bc1e4817f173a1b3c2bd85830a5e161c5738017164e0aec39d820b2122428c0cd8b250fae1da2159ca8906ba2c044248a29146630cc4f482b3164541261ae88491456257c4f9884305b2070c82490c98622431e41b85bf0e310ace43e8403080a311480a4107820e2c245958b610cf20acc43e8fcd188a2b1c53990af86e63d0a159c5ab149e270c6cb8a730c1a421a083c107215e0aca84ac58309c140762348494a033100c43d87d70fca42545924917934a245a159c2b316453f661888c430b910ace43c87d710fa100c20283fd05b20e441598b071fce16ac6228a7101660dc41a2834905e60bd40078fd90c16405457989e713ca270c494898d0b8218d4247875f168642545aa4fd98bea17cc26386bb007607ea159c8790fae21f4201840505b20e4458085ab05663114843860d14d2407484a89e713ca29b46bcc929131a1d7c31a4c458b560b641ad806f1b2e26fc4e4898112ce18dc1ca830e8567070c159860d0c12295480e8a5f13ce123c4e185c094ab0d6c13742b390b60d34137855907163f62137c06f188a365a083ca5313d229344c68a4f13860b641c89019160e2ca42d586791252365c31b86350de2041408481070a0a431c5a1826f16aa42543d988730f06052c13a82a70cd2094c2a481a50e6909be2378a4d131a29546bc86fb0a1614343ae88c3117e23845bd83c9037e0acc13750c788de1bcc37b88c3000e24b44d9817f0d9614bc2a88512a03342bc80c8b22a18316b42d788bea033294c4f48a4f1386430480c90c70b56365c843860d0c121b145368a6914be1624848873914dd421e843885aa18f2bfc58190910e721cfc5828e0d15c5431623788c6a18738345375019949e270c52682d9215a294c4f4898d160216ac49486371b2e1b2437d810502124062860ca4f138643041a6835b10b618343048a611bde297a860c1c3149e258475083c72182293c4b08ea107920f2c16c831114a627a452688370dee1bd4861860d0c1240945308ae300ca231c362858311c9430e527896105b20c4442d8b0100de421a860ca4f13ea389438b50bf8b562c0285ec0b301f5068659881a1154942d62dc88c68343068485a50bb82f21b2285cc8730cca1ee285ad061169d06860d08a888533211c61a8fcc83432d4414c80a3169e42bc0d0507d8b121f6440448fd8bfe215a0d0c8fd167a070c6f081a1149a41f45a68ec9169541f643c87e310fa100c20281c30de61d5c83e896312ba2f0c4c087170f261e543ac8b230c7204145cf507da16a21e43eb82d90622018c5a685ff0ba6216c33286631dca12bc23890030bde05cc35d856920fa32d485bc2cf1061068647e8b3d0386378437982d913e6257c4dd871908ce42d4188804b034142d61a68c73169906860e186f313e61c5c3ca87930f0e257c3ab82d90722387c75085ff0c020f1c1e58b5b11ca199477288c7059e064c11d81a103c607ac1428ac504b200ec20b819108b523f616c85bd0baa0d7485a867916421bcc0e18847145627cc4af89bb0e2e1c64186831100961e4c3ca8467079623f447050b5a16a17f41ae82d9108e28ac59e86f30386387a85ac35d05b216f42ea8847145628a44f9895f186621f443c8de3080a100c3f190b516422b9c37981c311ce236438c8311009612142dd50b586ba211c515895f131a27cc85a835d05b21bcc0e18717061a1d641ca8638a16b35bc5a04e1f93e6257c38c8e1f06210a6614c8b30a1671804858c0b30be50a6614c8b51215f19e459150ad8df216dc4dd50ab82fe1b3a14cc29916a142a6167857b106141ee476898e85330a645a7907b1549429e2c186c4a14305e422d507ba14241ea852c7330e5e0a040ef50a38f7a20aa6b3cd670b414286527909f995e2d348378a88a13b02cc1a2509b879206fc1865099842608440ca81f08533028c5a7829916a2413e591904d8cf2) (ReplayFast.packedGroup 6 0x455e750909b22ab06e45c851538b6a01342ef514f909228ac4af909b173a2dec340914ea2a30b6484d830f1196011c491810ca29f293c4f3892d229e2dea608cc112145453e65e9048819f033c5a8514582a61b22067c0a3019e4514598476185b2290451d8961125225e41d183a1033e1d8411f8023037e04348a6c0690625452e6549149a256293289fc3cd11ce248c71f82d9148228ec4b08979227e0e8a8a3c761047d451671f8a3b186621f4340868310f60f3416c897907420a441d18a4112c2270c31790f311ce2dec491810d00e20c4c2e181972211450e0388312a283183485851258372449289fc2d920320c3c034810ca27b01c489dc3130b8644e60dc9108a1e716bc03485c2819f028c87980cf1661326e42d873f0c4925ce3478c9a86cb15842ed40cf88061004202862f079a38fc5208a3b148a270c48a89611a0625e461989e9227644e453c837310860b6487688ed16f623c44b9891f121a0d940378d97062617246ec85af22122a040538197037a0e94543810d1c2205f453e86cf09b2033a89cc4010806101416c8ea120320c3c034806f14ae30cc89c81bd038a449289dd12706b638fc1e68a6b147630cc52289e921da29046818961138627d420082d92272070c889831300d244ec33e85a91aea177a89dcf43211218845725139a27219f42d486c50bb640f446c5139a11218345895137a11244d62ac8a5aa1133d0c84450f3a1e62a3c899cd291c7d43ce8798b3722630d74897c847225b28ac895cc7b1c7d43ce8799126a2531b2443c86c502f2155c22c845d11da09ec49583fb025205fa893ce3f148a27a451d8c33148225844e18403080a0b641e68ea12032426c18781b900d2449681290ed8d0243b2051c0a31549448e7fc86c4a2431bcc553511f954e1f64554511d9aaa21ca243c8ed16f6121c8848e02890f01b403388e1090e230a462d11b11b21c6417288c4a2371bdc37a88c2a23319f486f40a381462cc288bcb350fb22cca051c0a3169d44566cb91098b5a16bc46150ff809a029a86ec9651896258c5e19112a1b711fc39950358dfe1cc2812c8ed11e2231c24388e09b8b06ac1294d75880a40d2634c96b149a0cc443e82b3812631a209bc8491456257c84d9019146627a45148c33037244348848405080621dc87b40a38566028c09b8b508d8716a458e45bf98823762184c8d91b8904de6ba902521fe2a3c8058d57026e0c241cfcb8710f90c26543835f14ae19cc33e8a81016617cc3058a7d091e211451589f3187e17042e488370612300a09bc403080a355c54382d90cae436c6a98d4f151a1e1c3dc8a8b108a1bcc5158a31145228d44dd89f313fe285c6198da90e2e2f9c40488790b7e0c1c86e839f0d8604dc7fc50ffa04a35d4879c35d169940966ba9025169a212451590ff21e543de87b817f0d91082e16c88491456257c188806f00d2426c80c8a3313d228a46198a3111a625ec43d887d0d061a04888910511da2dec46d892b12aa238448f817f021a1b3c1d385830b0e066c00b82bb0415444e24785c1106e300a888c28d052a0832882c849145630fc882510d909228a4619887d0d021a0c43d8a2b12be40644bd8c3f03720b6487e910d0b5a1704887c4691375443646488c7124623c4086910ca04b0b645478d57150e212451589f312be40946ab8a8721ba06f486d9108a21b0a441d3510b91da238424885c8a2132124515895f203228a46198c3f10f221ec34186810806441647688f111c2121c87e88c6a1ff257c4f982d9038640968649024a1fb16bc0348e02890f16b424385c0a0670cc47b09033014943ee2e086f108fe1cd287cc58309b543de49588ed21db32f436250e3a1ce08fa6bac391151235d41ad865721da43dc339867d1aa6438c6a750f785b22a24876835b21fa353c87d90eb13e227e46808c33189621f4202840321ee16a42ed88d90ac211b437b8b7b20ae230c24780690b8943de32b8d530f72414c3ec8b131e8629ba876c35b069a353c876867d21f2070c87589f1186621ec1fe90fea1db0d3c1ad8d4f10f2293c52889f5142e43dc3c390eb21da15646ab8d5314d22d0431088090b122baa87bc35b03860c244e18dd921f143ae3c386570e2e1ee46d65053962a3d0c5364d75951243ac87e90530ce619f46a782d9072243ec3c386571aa6438c0378a55062220dc6ba50e38f722eb432a87d7220a1f6458a8655175a1ee48718a6ca0a7353c87d8d4f21ee354c438887d07fa195c5d687b904fa414c7ea50f78f0e293c52689f521ed43f60e190fca20b29bc8718b16a1fb353c87dc6571aae354c3dc90f596821f6459f50eb951243d434186810cfa43ec875887b17060ff420182d91a9e43f44b28919220a353a883c6f3162944164388bad04fa115c22d910302f201bc52a80d111ce16bc48780a6a1fb0b647508311078e01bc87e910387160dcc52d51018e7e215a875ca4f14a2258450b901921363a841e388730cae43ac52789611d420f1c439878713ea195c84d901914a2285c38b86f30f0e354c3dc90e916a543ee54481c321f621ec5c183fd21da0dcc6a790ff90e243f622b827d175943ee54481bf038643d43418a4f14a2258450b90191a9e195c87550f595120b6443c8a4f149a27d44b090f51d420c441e3806f10e61e1c87b903921f3355c5348b111e87)) (q (ReplayFast.packedGroup 6 0x364c6088a2b187e257c18881b9090d082e544820b20bf2c045a6858390fa100c202918b20de28cc4f490f684170b6405186730cfa082c5848b0714c22be41ae80b3108e17cc2fc8a2b146228cc30584b712be26944f4802115c60dc44588b050b121b3c26d817908fe03dc0318f2f062219140db81c3175a195423b856d15fe4334294420b8146160c43d867d0ce60b6482f8961134632bc8378b6114e22c6405985f30bf2182c25b8af304160f2c0389019062608248c484de8417417c657906f0cfa2c645388673016617cc3058af30bf212dc5b089c321e6268c34086830c5e0b6410589e5116225ec5ad87e10b122dec26d891f091604345ce83c90745417e33e867305b225f482f83cb23160e8c5388b19020602cc32285f30bf211dc2b6860b0991417e317905f026e29c282fc9e7041719f4317820b026e2c62105c6810d0619cc31780b30be6182c09b8b6115e622c45ad87e10b1223b489b413786ba04dc1054583a0be160c33e918b14e245cc58c518b86ba21245e99018a2e701c41e583fd0ce602cc2f9860b00420dc405985f902520d1417982f5011e03dc0bc88f50206191423b800e8b07279c33e8583004e45cc58c835d229d45ce3398c1114e202cc2f9860b22e530461ae8c10a2e7279c20186810d0623b4495817f0d9e45cc1ae8b6115e646262c488b116b545ce013914f1699160e201867d0d021a0c2c18b1b116223b48b98b16a30b3fe485551739ff244de49590aa8b07100c34086830ce644a44768b9d125605fc3678ff90b0644dc53988b114dd44de05985f30c162bd46a98af084c30f3c4328261074126be3f089aea25310142018b7aa1e332f42b084dea1030b7c84040a381462a92808c87d0806101443388630d8a43b41e78537173d384e5cb800e819f384c067452f8a761682067d0ed11da45bc49585372155028e0518b50819b141c31a40cb95ee38345af40a3819e0e440518861019a0d342978a85150619e48a88e3f07fa10142008403148228ec5228a791386340c61989e921e229fc8948a8f20ce295c42d85ff0d922a040659010a2532a145418679069a0d7c89450f18cf20d342d58d97225114be06680cf01460d3c1ae835b0a5e44dc55d8b3721e2299a89bd15115722ca453290f1a1e245ea297cb31019a0d341a7835d06b6028c067852f226e100c20283fd072221848b9452f880610141fe839110c214bc71f8a3b148a30cc4f491850cf244a28c2cab914ca44a4878d0af201114be201840505b22c1c59485ab0cf238fc5208a3b148a24a44c08c3313d218d431b88790aba1d7c2378105119a239c4d9892f0a2605fc29786ca819b033c16c80a3079a03345428a830cf2454471f84050802100c5208a3b148a29e44b08d03195e260461989e91d420c3c43c8849151e0dcc8788a7f20ce216c52b85ff0d922a040649010a1e316ac03489290c6a066487840cd9662033c05180cd22a22c8a066c0cd224f259c5238e3e819b449c8c28403080a0b641e68ea121360c3c0dc80cd0cf238fc51d8a45130230cc4f491891c7e29144f48a3b1866405e87686c911da04c480b40cd88022ae48b39067019a29928c2c403080210141fe82d9079a21841c8917d1c7e290451d8a4512c232bc4c08c3313d23a8484d830f0372211c8c29189a2f201948c3c67921da1b145bd8b9d118614bc2db8634a30b2b1433c8a7106e244a28c1c145020146061b8909ca2fb44bc594512785b20f34893915115f638fc51d897918660e8443d887d19520a44341913ea2a319e48bd4d0d9a1a21f2893d127160143c62ae846f16fd055e0ab804d0219033e0678b50928715f425d84de924305648a840cf9662033c0518943151243c4490834d069e0d741ad913722f545d620b8040a26f19f489b916b10b544de562913714e1248649090d785b20f3486b49218c5e0b641e68e3f148228ec4b0897918660c3c1d1887d008e1a0c0868921120645dc03a50f1a1e245f41ad9174a1af3d8c5208a3b12c225e486b517fa2f618bc16c867d1c7e45dc57c8c7b14c21834634517d8c5e0b648ba917922ee45ee8a4887ca2f33d8c668806aa2ef1a0434182d9079a38fc5208a3b12c225e4619830f07460e8443d8065194945d68ba91491995418e8318074a2eb29847a18af8a1e344c4583494392862a2284fd0f114893f463ab8fd09287033c0518943213e2c04200835b069a2afc201840507fa21841c8855922d619f48b9ce3f1476291461989e9225145c602285b50bbd45be5ce90ed16f545b639c8c28a2bb1bfc39a509f8146427c8b3515b837e0c4a89bc6730cfa42cc58c4943a2ca18bc8b39137019b0f3416c8961061e01940358ea10372426c4a18e3f148628ec5228a0312f230cc4f485090806100420290ed0d921b1401c80cd1ff225044ad915c8a13100c20282d9079a1a0443b88f116f6231c5ce90d10a121e5c37c8762a26f25841e682d9061e100471f8a4513d2456c09886c90ce619f48b4913722d717fc30c8a62a2b738fc52289e9147630cc2018401080a43b41e689611d4206e484d894311ce00e44788b7b125e25044ad88df173a05fc3678ff90b060aec00b915aa2d32ad4530914115f1459e5208e3ea2cb38fc8b1ca4122bf32bc8af516189521cda8afc8491699457615d915b83e208428acc9ef1081453e2018405229d) (ReplayFast.packedGroup 6 0x425433986790046402459385ff090e4694532885d21663ed455c806308020d3c187895f18d1121e33c86810d060b641ad917922ee21dc71f91291482290c4b08a172326426c3d090e8804722dc4a590f9090e1a043418679079a0b6471f8a41147625844bc8c3307460e8443d87e10fb200e4473894d1246456c0868023025a08fc0dc8312a2b70004023915b047d45ae102880e890f19f48b5867305b22c5c243834f1c7e31ec63450f9880243e28c3cce30ba543e633e867314d62c4c8598abea12f0adc3d1880a890f121c537494b8d0619e445b83cd05b20d6c8bc90970a1238fc5208a3b12c225e41878c0721360e8c1d0806503720434491894b186621ec3f087d9047d14261ad82d922f20f3471f8a41148628ec4b08a0312f20c3c603909b00ca06e433c8508a12f0b641ad9179018e19f434086790ce62c5c8bb85ff0bde2fd42009129096e2b0c1b980b910ba193c3298e3f011600c452085d304b6268c23f84e5173a43e45785095a32245248d088790fbe21f420184051bc604dc8c890950146461c1e68e3f148228ec522896112f227a484b505790fa10147e690571aea17928d2d103071610048a88a64a343028c09b88b71695461e45b91872292468443e51a39c1a38b471f51a18806101416c835b22f2459c4b0909b1ff2467e71f919d9c5a1b128c3c2d906b645e41e68b2722a238fc2028403148228ec5228961130230cc4f4830f180e426c03281b9230d425609b80a3232242548a4887d10f222dc5a58de30fbe38fc5208a3b148a25844bc89e9080610141e69097a252252484b86c92337008c16c813102560c4c8ccc3a5037208fa84bd0ab0d9142568c89149026e464405188b70c5e21e484a87df1bc6425c43e509590f23f3443e82d906b60f34561837323322bc4009916712c2268c603830f21e206e403291291186464c2409094a12f459c4b0835b180e06e484d83cd05b20c3c201840522f244a47fc90d1212e25fa8ccc61513b62d2c5138b3ca32f16a42ed44bf802612fa715c0b30c1a38aa8cac589101d12fe86584df090612fa8c8d191169d464e1ad8da121362e728c8c137115a028a8adc2d90792456a8c7c7ab0e5d04de09b8b4ca31b230c8944137826e462e1ae8a88826f44bc09b51898e6a45ce4ea8782a29f0bd4420513996aa1bcc5a1502b8d921b140a8817f0b0e40aa09bc137226f2e1c5a64137826e2cc23c6c5850f1a2022892c2f322471c1c42050ff8026353482fc0d500ca029a7ecc2f317b1244e0828636826f2d345a78a89026e028c1ae8fd91226417c05150ab82fe239c4974fd99fb2417e4588b4aa02b14940074fd986ba364c515895f1b4228cc4f48c111fb221f27fec097118616cc4dd846d0bb53f9e0fc83429fb3100c2029122994b04ec02b808a9227211c5158a3312be27a48518912826f2d3c33c8137188b19445914a55822e003a47ac651169d121e56190b3162d04de09b8b3084170b6418783a3074201a40ad8ca4826f0b64051820b026e21f443c8405080623d45488a83151e29fc2d588b1151a378c3ef91291356362c24348f590fa100c202905f06b6295443e8c4511e9244e43e8403080a21e43ef88e7125e0b64489901707960c3a243c5ab202a279c4f289c3125226342e0863508d214c428941378cf21a0c3408a8316562bec5948487182241bc8c581371466100c4f488e7125e22c40bf8b271ff21b3a489c17f1ff21b322c1c949047d138e23b856d0991082e31780a30722082c2718fcd1fce29e455a8ffd0b05138e16c86830d0219f42718a8f14fe29e4805884908022e0c87e8a2b145230fc4af8b8b2066401c7b0806f1b2e2dec18881952211138e34086830c5e0b64271835b12262c245838ab51b2630442008b83145628a44af897b1716368419890071ec222c404a81eb16f62c1448f89490fb2043411f83a6922718bc2438ac508023f62243c6810d06121c201891289c719f4340868305b2138c5848b07156a0d742008b83108e28ac514895f171640cc1988f6111620004001804500a22dec582831113761f640e186fc89c718bc5a6918b026e0d748378a3313d232bc34086830802100c56388b111da453c561892b0b0e42aa105c62f05b2028c10584e310fa10142018ffd15222a3c53f835f1b2601bc4588a2b14662a344af89e920320c3c36283c91ff13ff643e8403080a0d6c47a8a5596122c1c6c98c11116228ac5198b0512be27a46d0912291eb0d6c43e8403080a21e416c90ff16c222c45ad87df2252247c47a83c9037e426c52a895d0b5e44244bc8235074a008c08648f586b601bc0638ffd11ea279a886c1b9062143fe6c98487146627a487644e389c62a22848c7b30e69138e2718b009b430b641e58da089c7138c7ecc62f169a244e037835b05b2364c515895f221a0c42271c40300de0d6c340868305b2121c5b0912911622d6c27188f5938625846cb91390621138e3408683080623c4486806f06b619f419384e3079605f480c88f512ca43fc48c80d089c719cc34186810806121c894867d16323f6450a89e710ee01bc1ad82d9224a244c2714fd984b62eb2271c06f06b6031c5ce8ff909c6024c069880f21d2081c29c8fd889c717cc2fc862d09c613a487490910f0e1e345a18e8316a9449616c8c3f12be43cc84d91250621121e037835b05b2)))) (q (q (q (ReplayFast.packedGroup 6 0x25fc58391490b520b6443c8de30fbe45f40318069020235d401084d11c7e290468189290bca11b482b517da2520f3416c83130372070c71f8a41138624a42e384690df925fe480835d06b629c41a68647165245242d888791bc61f7c4bf806301f6024c2ef912da25627324bfd129079a0b6418981b9038638fc5208a3b1252260437e846f0c692406893890122f6141e4bf85b1229221e43ef8c070372426c16c83cd061e44a48968847160e40640349079118638fc283915f9476260431a497fa29221e43ef8de30806101460381b921360b641e6830f225244ac5158847160e40648688e3f12a6291a480c647120221f48af8a4e920345242018c070372426c16c83cd061e16f451388791bc61f7c8fb917d0b6244a44808949047e47ec1d2897d12fe24a44a886fd08de18f28fdc109020a01d28fbc8790fbe378c2018405180e06e484d82d9079a0c3c035806523ee16c471f8a3b130223c483c80cd118d47de20184051652211c8948a2b12f643428eed13116b542f61b890bc93fb27f45444b99989624d24fecb99203a47dc4fe8b4ea3a7174c32c91bb89ca43ae23884aea0a748245bd491780de0d6c80c9193030216142458d4d122e432a4fec8b905b21b045a589fd0c3e1844302905321d635745318af903860d6c03791d906222c544b18bc31cc143ae82989fd0c36184430f88b905b21a44347868723760d6c5348a6114ca070c8ec85a91a9e29b487586f323d146ee8ee91d312c625945e18c4b1cc246ec53451d3a3a6293c4fa8e6114d22bfc9008aeaa3a71f648f2887b23a6070c7308ea113e20e4c5f18be6a3a729a457f8aeb16f6464c9008a150f19414e4fe8605162622e434391d293fb22e416c8559137a27f41a782d9117215644de920b240a293c4fa896123f6414a902c2d9117215644de89fd17061f648ec8b48a0a722e48ec905291ef23dc34949fd957a48148ec8ac10fb21bcc3c48e6113fa27c2905c2d90d221a3c34392050802482c527896d0662401c2eb809f03da07ac49491dd0df22dfa905c68717061f648ee5209a23623628eed1d923b9481e8ec8b3ea40b192c55c52038ab22afa900c0130b5201bc1ad82d9138624544b089290b8a034c1888da12136122c234809722a947fe3308f6ea3ef2e6480e8b4b23ee2d3a8fec6fb118d414e45c8559167e2b0482981c3069e0c44037865b160547ee59e8e61838639828fccc430b8947de45c89bd167a070c8ec91f31b5a293c4fa871723eb1e245a451f39bc62d228f8c61110b52e665cc8a88a3b319848ec51ef8d421a7402051ed9b5247ae66f8de2a3d32f0c49351e7942e20228f2c40323c71f8443d51e18cc232163e38c84a3bf123c6d451dd8c962c928edc18f06e211628eac35b069e29c48d98ac4934f269c4b251cf830243fa8d9c18f0c0e381a5ccd1b316962e645a651bf942620225cccb4f06ba211c515895f05b227cc80e91cf23aa2cf40e191bf0622431c5cc89baa3b33dbc8ebc3f31dc547564de901ca3a7355c59151d19aae2c328e7c35d108e28ac4f991cd0386407c1e3865b0cc23dbc7308b02a39b26f459e4b998dea1bdc5cc51cb8fb221ea8e4c64b15f5471e29a9078937b19844de51c58426083c14482baa387162c8e0c0291371450e16c83cb22852e6616c909b20320c445cc88e0a37f12443ce8de0a37b0fd44de51bb9b322bfa8d9d1b3203946e624585c0a36f056c05151b5997a157c26f4e8f9b42004c84d86910d1e46d443d87e111ce2dec49791930302161474780d4a36b21dc83c8585101214e486551b391662d3a8d8c065223546be8d091ada35223848d5c7a110c546a61e888669fcf0bcc7f351a78f46469615b8810a3430f3c8ccc7a310c93a7668189c31d3a437a836c9c31a0627a46ec906d21bd46467168862a30b23b44788955127e426415d8267079e21928bfc79910c945e630590b0a2ef11cc29e84aea03b40745525169a13e38fa8a6c6ff1ed245328adc5870a7220228a6c6ff0e6a1cc440b873b16e612b286bc5ab0b81425625c8486a03b008c5a84d8580e2122c83c49218386453488d45838c42276a11ac8e9129a0f3416c8920826f100c202912920f21e34868402380462cc2051cb7b0fb2160a011ca89232204dc0518023046a45441e6917b0d061a046c290179c7e28ec619887b0ec30b6451d897907420a441d18a4112c200e44738b7b129a248c3b085af221204340dc91429b0b36148bd867d0ce6454457d9169069e435c8bf4fb58e621cd439f84ac9b0b45247da887c8a130d6c6c24235880222dc80b86730cfa14248b484010ce619e433e901d05b20f3471f8a4112c228ec4bc89c30d02100c202912911e2247c89d806900e204341d29095046a4424463892921f311a42e050959c7e101403886810806239c4978a4513d2461280ecac314de450458b4cd199a20c3a80bd095202e38fc52289e9147630cc43c82d9079a29044b089a313862c0487c802500e20c4c10481b90386456c80e90ed225140764e18991221224a480e85c6a2b743c42e19109225143e6201840521ed405e71f8a4513d228ec6198a41079a0b644b0830f0806101480b5095879a0b641ad8e3f14822584187806f16012486603892123313ed616c835b22f219e48bb494b8952174a243c5b30bb5008e09b9191079a218416c80a3116e) (ReplayFast.packedGroup 6 0xb640cf81c30f3621945208a3b13ea25844bc8c330e2e0e8c8f28ca902b624845bd419f840a0d6c1a7846d079a0b6471f8a411476270c4bc8c3307420e8c8f2887b1952056c3ec876116f616ac494819f21f21bf2236c46d0eb7120458043a5836e390a102c3cd05b2452c71f8a41147625844bc8c33180e426c1d083a323ca21ec0dc91b6820b0a4406683cd05b21b0443b81050c3e1844302861b074a0d6c53082351c7e44a45208a431476270c4b08a1712f230cc84b820522761e844bf43a585b20f341038235224e100c20283cd05b24064603830f213606e40348e3f199e409211ac68f0abe15546ad8a63002614244d384de840f298457c8ae31c7e29045218a3b122a25844d18a1718663a3a082c0cd0522081c1e68e3f1482258451d8c3312f2290c50b8a45046a100c36082050f421e8c3c583a50d1644a483c894900e2466c08288f8874b1b0411a8e3f1482290c50b8a3b12f230cc10287a30f4225841ad88770eb61a3c1d290bc8eb710044be4205879a25844e18877101232f489483a50b561d6c77e9097040a450c5ce475b8a6a17021d2c405080623344f088f105b20f344b088772252270c34985a912521d6c29a83a50b8e439c37d8069118d1d6e1e6909720ad0e960138f9a846b21dc20183cd05b238fc5208a431476258450b897918664064603830f213606e403483a510121e843c590790d1608d21d2c9c30806101465e9024840f0334103840106b60e944be86870c8e1d6a103c0cd10ee100c200840505220f3416c86c1074a38fc5208961180e0c3c323875b0d161a1c89488ed11ce24ac487897d232601ac3d08181040e258a4bec46d117242224b1c91520bd081e1038efc8eb704dc55c448191724162236c8b922690e9609b8ab4852303341d2846d0c3e18445378b0506b60a42236c48108da0a461e682d91c7e290451d896112f230cc603830f21360e841d1887b195206e4034815b052223c401c88c7129a438a319c97d149e1d6a240cb0509020d6c1a78a6f158622e48334481960a0f3416c8e3f148228ec4b089791866301c187909b07420e8c43d8ca90372011c0ad829111e200e44638647129a2c9c11f863321c90e96240861f0c22181430d8a6f160a2c5c578920122cd0336066861f0c22181430d83a522f60b641e68e3f148228ec4b08c33160214244cf8a62922f035448d89d2874b0f3416c8a6f160a2c5c578835b0a1216a4900801312c625745208a4f11a6340443e8fcd10f2176c20284030ac24612066d17b122e03341ad88b9210d03362018405079a0b6471f8a41147625844bc89811866301c187909b10f2378c0dc87df16f6252411f83a5025a011c5ce90d11186412c0664917890245ea236c34f08d91206200846d958604de45c8558814727f41e6901d08da477489880a3026e245c240835b14e2181c3098b19160e1a443479016922f44c41e682d90d0e38fc58c8a410c0e17ec4b08a710a122c1a240d131026e0f3416c8e3f148228ec4b0897918662edc603830f074647946548b070372056c2408b7a826f21dc48b813706b629c430e86070c262bcc58c8b070d1e38fc5208a431386285c84b8deb1b0a37624bfc07120f1245e20184050d821a2c343912911da2c6449586030c0e17ec5798a71160e449c48b413790ee0f3416c8e3f1482290c51d8961142e25e4603830f213606e44bf8b070a124064538861d0c0e2bcc58c868f026d25fe2fd8e870d1e2c62051d1310ce625fc051835b069e29c45628d750d0e273a89ec4c5008135d6898834f158a0d6c5388673079a2ca48588b190d221a3c71f8a3b186621ec3b08d74814725fc8ee83cd05b244f4345868d1c7e290451d896112f230cc603909b0742479443d81b9014544f68ee9131165238fc51d8d75176f0f3416c897918660e8c8f28ca902b644fa4bfd1310ce61004562897f06b629c471f8a412162258458c868723ba44c41ad8a711c7e28ec4bc8a43142e29042008ac510ee19cc1e682d9165242c458c868f1aea16a446c8bb710121e843d190bda0f245ac8a14bb78b5244a459489c30806101416c864d0c9200c412d90570a6a3e6c2e390e70df62eda82bd12905b244f483c4f9b923e0b6401285350b8e01a4868810d033e0e926bac647160d273e8588b1892ff477489883911f36449c8988401158a21dc33983cd05b2301c18781b900c638fc5218a3b142e273c345868722522c646ba8b070a1225fa6bad0b314e2174c8c984a90f422bcc2c28808939f25e416c830f00c6426c2008ac5080610145948647160e142480c806914e2063c85e8b190d1e16a489488d921a21be4461475b87421d6c43d4507995e41ba236c9fd203a11b48ee917b2262141c1ad8a710c0e184c58c8b072292267e89385a9080221e46f187df22fa38fc0348a411aea273a283d131079a0b648938c07061e06e4283860f0bf6184c5798b1914e2004c74387df0afe12ec43c899f09bd3a1e20184052252120624088f08a0f0f3416c8b070a0e142458c860714e112061e6860f0c262bcc53880652326231c3d085850902219474390ca92ff29c40c790bc88db27f480e846d22f60ff42009165069a0d741ad8b19158a29c48ea80b300420d1417982f50bea2406261800e88db40744fe91dd12020d741ad8a71031e45ec893890106ba0d6c538834f069a)) (q (ReplayFast.packedGroup 6 0x16a4843830f12ba2594680891909a931060378c411b3137c62d58d990d0e37c286ec06f21b925a60698969066548d62b685f8a46722dc3a2885ea46344245bd522f8fc623b2916c8b110e5057e204833102be21f2915c7a510c548a6023810aa3330f4c8cc52278812026419852259092488e6fc85e0a44319e443e863707fa040c1df498587b2232c4c24d37916234da4bcc61f12f1487e1908431064548762328510a4371bcc5ba4bff87162ffa90cc67f2289485e05085dea42b212c5148b8b06650f5e465898507ad484e00c80d2a4230f841de520f87b60ef2906c2a105a53d762028f5c846b0d7c11a520b8b56170a904c89b1ac1481e79c880ea40b226444552038a6a37aa900c1351bb147ee30585f2a3f316ac6c551f78fbe1a0443c51e9870e3faa8f3c3af04a508163478204a3bb1a6444751db879a392a8eac1f7082e0d228e7cd2910c947262038f6110f5471e127877ea37b16c45ba51b798f6218c386cc3f13761c342e04c2791b20d7c613519b838637528c6c17502de0f028c2c6a317ad45f6049817901ed45ee302916d917232ea8b5c6f50dee22fa86ec1c321ba0c428b3c1c3091e300c188883723f145961c6885aa2971a7c6554a2394460c3a6f2c5a900de37946fa51438f5a1df289fc415227722844475135a3223832893d0f3038a06f403890ff892212245c850f991b228ea878c5a9177f37d45df8d969f630a047d850e5838a3742871c7b70f6a00c2868c087063d42f63a28502a1530fdc1fc8030980b21cc1fb83f91809426643987310296346284bc9bb139942262d58d96a10f16a40378c410b89418623884cea0bf0efc13a83c4985f20246178846a0af38e41e182a51ed5412e0ed8730a04b27cc509501f8de647a473050178e2e3ff641c830c9fbf10941de4f9b8a62124a747d1e90e293a1e0ed8e438f6e1ed418e8321028e00c25c7c1bd171d37ce1e98d858f4e21926bac6f705b626ea682c36d068532ae6b085ee98870c3c62185c298bf0df46794c2391423d0a608c8a71ecd2fe60b580bc976f157c4fec16116f527861988293066512e62d984b90bc1273e03282dd061d269e45b916c933f174c0a58c8c92ff3fd45fc497d907e3f7a4bcc18f0201141e39d84a90a0e1cda1d1c3a322622d324b1c2cf1293197432c8030927b17d42b98ce291f30b2402045078cba1f321d1c291203a0e8c2838b4e918b18442ac4507a3ae23141fe88b50a0d231645a840124050e8e2008291100a0b6480e83a3118a0f1c8eb8ac716c20d748378a2b1452257c680830d061e06e403188f9161208d40348a730c3a181c0c7837100422bd458d80f70b52024c86f85e10d1e12e48c648f9a0de28a46198a31134a234c515895f18220d743098a731b4223e2490c68b10f123164628b4e91f3100c20084050c1e17ec57a8b1b002623e425d88f1007224fc4ad82bb213123e626f84dd197a471a462c8af07fa141e372845b059e3b8a236c68716210e8e148901d07462d3420083fd05b20e441ae846d078e08d48eb8ac714e622ec0c7837108ba09ec0a583fa88db0d7420083fd05b211b480f8235124222bc4a48abd23b629a2236cb4f100a100420183c90a0e0d7416c81c3108e28ac5188a2913e6257c469831100d2431c46289bb127a255c37b846c8a0f22bc1ca83c9079623e44a492071aa62c842d5868b20f2142c31d850713b1252645787bd10e5243e167845a91f30d74423839507fa28ac4c6864b0ec22c843de88f88ec316ac31b43a385220e8c5b08d6f160d1bf602a808a87470a4480e83a316020d7437e901f0cb62d144238401158e19cc1ae8403080a0b643608a2b1466257c48c830f00c6191c595868b0d0e239c58d890f125e42cc2e98a73095236848e78af48dfb0d742018401080a0ff416c83c707960f2437e81c3108e28ac4af83110cb6248403282d90c8e2cac34591292236387a37ec3c706ba2014360865b168a2484063801d0ec22bd40098847146228a451988d3134a30cc48c91b511ce00e4497895b03020aec06b830b1fd90e8e1ae83fd052240741d1901f0dfa2c2457f87bd237a23e64578ee3059e116c37488310fae32e237ec40107fa0a4480e839111f2196c56388bb0dfa29cc0c7837108ba09ec32e83fa8dfb0d7480f8b450806100420282d90d82031c00e876115ea004c4238a2b146228a4519895f134a340461989191b420c3443c90f10372239c323890f125e2cac0c086fd21fd23e620083fd11f2196c490cac714e622ec8ed48f986ba211c063835d203e0b645158a311452257c4d28c33061e21e403187d70cb62d1400e88bb0ec2174c57a865d0cb211fc00984e10f9a42a401847618b3e308a37ec5b10bbe176c7fe856122510e8e1ae8cab074514260c784588747293c43c89d9072a0f241e58403080a20141d1850920f2233450787e70a1618e2284ca4f10f21f8c5808b4f115e4182236c1f1057608321d1c3a323922c221d1c65b0c8e2caa148c0a3151108d60378d9317a60c3a102c7df097634120cfd1e7148504160cc81c8819b16a46f940a393fa407436080a3019a0a44082819f0c3e1844302861b05b20f34102835b14c2298c11a86910d0e405a103cc5f1475081616c83cd040e08d471f8a41147625844bc8c330a120e8c43d8a6302b61a1c3b0419f840a0d6c1a7846d079a) (ReplayFast.packedGroup 6 0x28fa335c7f9007e1fea333c667005a19aa47dc5b111f5261e1ea89868747080c1d140a390ea028a148c2fd052145363d5914c804721d401152e98a2a4be28cdc35d233537961a88de4946f11d451b50418de64ba2814c46b205111be23790409fc315dc7f052e38e0e4b8a8eac36f23a93e6e2328f9a9fbf0bc47ef505b8e02416a6e2c2a31b89479e0d891e6a54b06949524bf980b62fe29ddc4ff0ace140a943c05b250d4ee60ef8734a76f0de42c153b586ce106c1a153b38802401a9d8c0b925214ebe00481d51dbd4eb69878a52a7570bdc420507d94a2285c83e53a9a35241e29d3c8670d9209b49d2c1550af94e8e0328310a7430bc42128342a73f19f42f18c1b19954e7617480b306d60d1a9cdc0b306e240c29ccc2e91dbe4c9c0049290a72f002c091506d948241b452253958e7230628abd1b90906455a9c9c3cd14454e460378351061d4e3e043838106414e365208caf1b254e2e1e68864a713076c9c3c37b06394e161788cfca70722dc8415381914241629bfc5a91d294df63108750a6f711dc4be5379834a07829bbc1b70b924dd60318324a6e709443bf5371878e473a7aacc3f13e63d529b7c1f506854db64228df924d14dae1c08617010e3e2a80bc9f312be405a9b4c7eb114a4d9e20a888ca6cb00240d18edea6c71e6c7aacf550b814d8600684b2a6bf0b5c1994a0f891e360a04cc09901a9065637b81950e2d1fa650787e8a6bb106c6b24dd78de61e246eb4d85879e36127c6c2d71f194d6e82c8cbb01154d66005808aa6af38d443d53558a6e1b3a9a9c1e1063934161748d049b5f1e443798daf0e2e0f1c0db831c8f3f1e7c4705351949e340c86f534f846208bc0d181e4a69b08041134bcb8f0e2f2a9a5c6131c6d28de2518a369e171e1c785534990fa4d1e0ae85dea68b233c4e65343820203fc02a808ea0630d148188348a68316a468d533f8e5e1cd41118754a67b18d443185050f0e1df299dd1b709294ce61fe8e6aa66f024c4a253358fc24cce203887a86cb158c1b249739a0230cc4b9533183aa0c8a997ca4f149a270c63d85c1265b218c690c47f1a41333e667920aa6570234191532985d60c8a2aac5550ac62022993c32100aa3b7a0bdc17b0d914c9623c84c8a64711e42675321869608741a2531f908a2f5438c531d82420f0a695cd2b0b854c6e3c88716a63320fc1b78344a62f18d43ac88789b071e6c6c14e938f163a4a98ac47509654c4e63d8e4ea62316242478809204a1c52987c9e91c194c3623a84aea61726ec984c96b17814c1e2d8901b24d94c1602e8840a21b0b6c8865303880e1f8443f53019866326297fc10101fe015406252fd8e3220e418852fb8a02418428152f98f6a12843be857508f94bde20792f502762e1297ac367063d4bce168882ca5e31d1c977c37710b14bb61f392eb85d60ef2974c7890ec54a469488346a5cf05246af92e580160232971c2510f054b6e190831d028e4b6a970c2eb063a4b7e1f183e500614b76176870306420c743988733028e152c96dc2830061283e4668a0ea5b319f443c85db0ac212f28f1c28b23c54b5e00e84fca2070dfc8818d99152925464a88a52a5ab1c0c39a50b58a9a052c01845b78b6e42d2969c13902494b464c686350ec221f42ae8159008e04b414b88e711e22dec49188c72236042c17289baa59f19847718cb507d221ca966c5ab16e94b2e4fa89611ffa1c626dcc7a51b714b260c18030930f0f341e9840b130e23822bed0a70d8a1b242be8133173d4b1e35992c5883e223a961c7010e06003a960c8b105a220d295fc2ed05de003a95ec029140a1ea295dc84717aa36a295cc587171d4ade5898331013a29aa243c4f11abd118e2318486a56b052c09f83c0a24f449c6ec52b38d0e21e2958c6f320e94abe29e8526a3cf09d48f352ad8cf20e7a955c25905094aa61fb8ee4a54f052433485d10b9a13ea952c27304a54a8e2478d1aa543050422d529f828a064294ec13f024931861a982d718c13a061bd8e8093fb15544fe529b863e0c8c1c181e083df066c0f74b8f8cfa1b122f0c49109122e3a2afc5e10abe177a8ecc8b323b14a660e081bb17214a5e0de82db06214a561b78348a5271d149425291a4b60d12623c06f188d4a3e3a3885ea51b106c60848c591722312945c74718194a2644b888ca50f05ac05f51678d0e378a623c48f188e459a942c61b10ad4a0e2d886750bb54a0604d868921bd49fe346887ca487490c0fd527d853a1172921c2ab248549ee2d58d1aa4f3116422a8827117949d62d89274a2cf070c8b38839180549de24286f50e3134460498d10a4eb1a1c2ef52739076365a938c425111949be308889f10b549b6343887ca4d7225c44752698b6219d42ef526791422162932c8ad10b1498e2bb877ca4c31fd4356889282ab054c0aa887ca4bf224c40b888ea4bb0dc40598c8ea4b70aa40fd525986e2063c22a5257914a495a50acd251429495e20d888ca1231bfc84842e385c616bc4dd52558aa6163a929c6cf0aaa1632928c4831721493e2478d95106e1712926c09d21bd492e4b58c3f1bd549261f3832291e701a447952478c02174a922c24f0789490e151877ea48324fc0f7523f849e1e1291ec24f084e0f1291dc255078545560df9154a4731a3c25d85daa46f21f465488f692cb19d46fa44d580de))) (q (q (ReplayFast.packedGroup 6 0x55145a7554796c64c7c5a3554596622d345808aa52a8751445895533aa662d3aaa0c383292954cea9a8fb316962d44a9991f2aa7f2d9458d867d167154f6a9d8b50aa4f549c588553b966219f4589553996be2c5c33e8b34aa6f2d745b28b1b16ae2d1459c87890e2a337c6e155359b5a2cf2a99ca4f2a6327d438a8b3caa5f54bc58e552daa5a2d6aa97cdeb161554b65aa8e93160d54ae58c867d166d54a61658284aa4f19f45975525908a2d32a91c31d06460e0404655218de64c7aa8fcaff16162c0c8f68b04aa3b2c4458b8da91629546e4b58a2b108a2b145388f8d1631546629b946eaa2f09b45cf55158d560102a89c54d0ef95446018851d1fc5543e0b8816b078954360b5805b0189542e3c486f31d1d5426016802f07f5541e0808fa90041541645d9228aa07076c1bd8324aa030f3457054ff858a53f620b845ca9f72eb41f986570c96262c207811f29f3115c22d8371032153de1fb87c510e549261759248a9eb37ac2e085ab161953ce24c84fd0a7611f2a51c03117f6528aa78c03b007a1ff2a77c54917f535062cf8d40a9db0b9c46c54eba57e2102a74c589288d539e41f8320a9cb02dc2fc4d21942e26944048d2109b5538e0eb8324a9c3021c92354dfa29e003a7bdc16f05e20f147bd827504a9537608f8040a9b7247408554d98166535e1b88348a5131fcc94454d5879a3d4aa69c5fd283553462168040a99f174c525808aa99b02cc8598375194e532e0fb8348a40b1a8c90254c9858a089aa63c041098e52c2a62c40f077d530e1678feb08b5530614f8830a97f15dc0ba8be0a97b02e42fc54bb883245d249dc93b11c952e62929436a9270fbc0c852558fe6524a26ec4dd24aa1382a5bc7f511253b7e174836927a532ce76f808d00560782426c3610026213465980d2984b0d840098c24a96b09e416954b383ba4b6c39a54b1994e17e2a57c425112552b6176800e9d4f16a475354ab853a0b4aa54c54d115a52a422d8457028a0e2c018827707820ef478a816305f2192c09254a98a9a09f4018813f256a0efc14d82f705a61eb412a4f458712115c22c82cb1e89529e3c0877d0366094a917c7e5245d52961b88c8ea44716a49118844a947020c18f54a18c3a0ba49ce80b3213a3b746918cc4904f209c40e8284a93f16ac701537d9a2a4df468b549d916e3b22a4dc5ff0bdd4aa61f48f6c98774aa44394a1f9cc230ec50f5499839e1ccaa4bc8ad20a952560e6831c872f293c52689ff12520e5c3b24921945628a463d8c3323ca5254a4b87df1241525e20291ada34246b2a4aca29186647945158c7b234221f4654868d235b23b48d654938fe20102a48c01d09f509361268040a91f05d43518eb6a91b1adc449548b83ea1d52a44c6a50081521e3f28b9ea90b0f0c0b68124a9071ff4449548187be0f74018547f87d60fa40184fc9807a3f22a3ec3e91dc94b3e45792cea8f7103c1a1547990f632a46bd5477911a223c15394758aee0102a39c3b9286551c61a68321201551be13683d6a53b0f0c1de816d253951b63d68780a8d7194c3278030a8d30c840e6800ea6371bcc98d546784fe0792a32c3752139518e854887305020c8aa30c6af0081517e44692e90695517677287d0a8b7076c82587330a964b6a2d1c6ef0a8a168aa2cc8b51d91515e629926ca8ab0a0c1408324a8a7020c1be8fb6a8a3211451989e9145230cc5158c7b0cfa16a46e08f630d92362c876887d02aa0a5c855544f8e02003aa26c7b90efd512e2f785f90c1602f2a24c3e91759511e3c5819f1c9d51162b894438c8a30b4a20c13f27b950fe2f9943d80aa02f2a1dc427077a0a9c4494f7b82ea3deaa1cd31f108a20dc88d86f5145226646198d0125b150de3c1877d054e094aa1ac77d0f021c1ca19c2a504a550c68548f6ea85f22b40d04fb189521cbc3998a4b1f614a3e1c488b7251d50b62b684770a4d50ae006852104a950a628e94278c9a00c2a12c0b90695508e17b800ea843002c05f53dd82d64f72a0fc78b154d507624784daa83713142f754198e924be2a0bc35915293af62168ebca453063c377415b8c7618d40ad9228a82b1fc444554138e9220d2a08c41f1d6d503e167845ea81b05c4030540b8aca14baa04c7790c890cd620082df0669501e054800ea80b407454b54038dba06347b988309acb07dc6b254018c12138a9ffc6050bdd4ff64dd8a4d11014fee7188d8ea7f315cc66253f784fe0ef29fac69700814fce619898110fa21e431a82970aba35ea9f8c373068542f63a2859f0c3648cc1c58389003a42f428084711ab14fbe3a2861b09f14fb616f93e6a7d714fc29453e98b524f9e87c8862a7cb2b540e18a7aa7c7191409f8122a7c300ac33853df95b61e6c56a53dd80b6048a9dfc88f277e222a733caed091e399a9edd3d70c8a04fc9ecc5450ce14f5e2b2853b0b494f566b98645027e152433853d383ee0d0a9e8c3c5035607ea9e7c17325d14f3621593c6a7971ac49e4c7f511154f1e3fb888ca78b0ab43fe4bb385ae16a4037835117822ecc4b553c3899e4f0627f85010a8612ca9dfc17117d54ef600d8230a5f3006c11752e985560102872c0bb0be540f641b903ca04f16a481343a385fa0e8a051c203014543761ad90dc852321d4148402385fa008a6f2c70525d128fe16b8de48ff71e5487247f985ea) (ReplayFast.packedGroup 6 0x3c378883f0c861d3c030833b1a0f089c0db95472b2634323bad46b0c8e13441fe87450e9258d4a1c87ef085e05b432287752b9a40745a89585159e341c56954398c8e51ac8709559001e010c50c901d16a22b545678ad315ba572ca1c562dac5a10bab1ad6350fde1fb420c8040ac6f0ba4ae056359f1e43848ba963382e205b400782f500c12e865da961109de15248dd841f083a2e82b17ce65001d58b6ac095f1001e030c41f864300c1573673295b99f86003aac3c061001d2e865d095319f1e010264ecbb5193a05d431f86a72be2010264ec5492376327427885ee993b152425a91770ca6172cb0f4bb5976a191c328946b2b0e56e43398175193a54c435e85690aee5894ae65531993a56e40ba9587176a51ac32885d10c8e152423f86a7008258b420b962f09361d2ca9892bf06fe58c65fd831eac5f4c342578841001600343a882fb0712075c5fd8324ac5b56e43538175176a327402082ad0c8e56b4b12946a993b56e43399587176a194464e54c1855a5302adcd587176a51ac32885d10c8e152423f95b92c22126c3a5953106fe2fec50c962b864a074400756118a9245dcb0884aeac53216cb13c3770ea154c680e8ad915aa2b7c3c89530ab73561c2a491bb176a172c2f7847f0ca2191cadc5625916e42dab11ca19001d56e61fe95b8ac4300fc217561f8be24f743225587abfe561a69acd351f9d561eac3960b801611ccb075587976a5864a3586510ca6152423f84af09de582cb0d961f1142222c2b89586ac3f5874accd5352b323432b0ec8a50fe242dab0dc0412c3300f40b68eab0c89582e5da8653007e00ec75595878c8a38740914d0d96862d846c18b5a976b152423f8d73096256446ac9315096a002c27895fd1a1a192c32281752c162ed4ac386bd007e10bcb0bc8ad0ab1561e2fa8841067e35a4aa4c8ad1e852ed6b0581750ce62eb4aa480410aee2ed4aa8c2cf2b4555265d686732a6a0a7c15283fd18aa0a140db95872aa221f452789f52a915856420833f0be9582e006800b110e1ab475e8873215239bab03caff2c034d045a149f993f22f0c6258a312a6f21145838deb163134362a484b509ea13c46ac95911ae60ff423f96012c2605d468680412ac21a5c35387451f67581ca9b4d0dac162d3c14f82ad007e05d433983fd1f661af436a88312b12218c68695a09f6719cc1fe86950ce205240a29531169a556c7d9834d0e92040420b8ff0ac2735cc6ac96118016583eafe8644ac1b1e4459e560b8e8a58265a79607ab1254c2b02c6ef0876216aa98d5352a61580e5848b1b26822d82a98c8632a622902b00c00b2bfa1914affc1750d5a3adaafec13f02da048aafdd2df064557e63a28800abef05d4afacfe1008157ce422931f14522b5455e8b4718663f32af8c2ad200a50d2af7cbfb1c430bbc710497f85d20d9c4bf831cabdb2d344228a2b195e31ec5a88aa516922d3caf5cad705b20f34319938aabd357545a855dfaade16a4aef55e796a221f45268c7b10ce2d3aaf2c5f90bde18345fc54d5945628a463d8c3310fa2b84a6a8b64aa0354045b255dd96a22d34807887caa032d645b18d8116bd3e1e5a688452a0228a45ab8b651f0e2d72a80c8452bba28a46198aa510fa5402abfcadd16c655fc54755ddabba211288fd11f155d14f629e8473095953565ac8b5f29aa2aba75dcebb1549578e56f8b6505222ab2af0cacf05222a72aefc78b162957765158a2918f630cc432887d2bb72d643c58b5eabb3559c5678df514b9575eae995d5954a0a4456b55d3a03a2b8264ec3fd08fe3272ae8c473001d573e1748320ab9b11fca9955c7ab8e003aae5d3e5152d57262fd95b6ab8f015494855c595920d4c55755c38b2e0102ae0c367141556fe02a800eab7b22dc2ac55bb8d4e0102adccbd52b262d32adbc5f30bde010405c84c7001d56d6040800eab6702e400755b180b602faad7c381063d56b627785430b4156ae0f18284aaf70484007555baaf63f4c43e8a4f195e211caad4bb587fa2ed2ad4c2e91a7d54de5a28b570de654daad3cb4716162d6457b8b6516be1bcc50755a588fe5582ad1c8b110612ed6a9a95a110fa293c4fa8caf108a2d0c5aa8bb516b556865b18d352b3f2d1c5ac8da916bd55de02b9576ab3b003c23a8840ab3754b4accc8451456565e4f99596aa5b2c1c5b08b190b5254b2acbcc7b2b2e3ecc4315597968a2d5c5da8b5cab2b3ecc4325593970e554a7e9cfd316c956462778543096912c62728471096156267d995891689563e12581b4ab1b10a4020558baa6a2d4459e887d149e27d438a8fb32b132d5c3c48b5caaa354d4aa85587968e2d64a908b62ab0b40748068adcab072b74566823514b9560615682a50efd55fe0518aaaaafb22ec418557b93e22f0c6198a3110fa211c5b1557985e655ac04481d1006155de09d8122aaeb1d04ab65573a03a2b7aab8cb4516ba36a45ab556f960a16a458b556da03a2b5aab5cbfb2ad30d9c18e5567959e16a4566556589e2558e27285eeaac319cc64e555f967a5576a9a87191fa22a9c0e18a8a993b32745ea555b96aa2d0c7e88b60aab310f421c8830aaaf0df486855559866554ea9d887c97ab2d8c5b2884517aa3f4aaa8ca2b13e61c6459e554f96c6346c585554da26e21eaaa5ccaf2a49327664e9524aa931c644228b42aa8b)) (q (ReplayFast.packedGroup 6 0x56147d194deab272abcac98aaaac8f0ff480e8ad315ba29ec5708a9706ba211c5148c33199621ec56787d708324384adb56138e561c7c2a4847f1abe121c27287430e76591c21781710be25734b0956478bde51c4b0955ff867e0cec38f95ff0c7e22243be55ff867e0cec38f95ff0c9a107cb23565b95ba38fc5555647ab02591ab2cc31d064a0bbc04655ff867e0cec38f95812bfe194c20f96479082558e73f9562abff0cfc19d871f2b02152420f8c590ce257ae09f95638c8a148c0204f8780161494b0747759abe121cab1433f86761cac38f854907fa11fc3ba8175067e128caff8f870e721d04b2396590d2e1934325804100620a9414f828517f657aab2cc1750d7a588473e9574aca722b46ab564782ea1a9c34a80412c8e2eb420b9652acab2b8c57e8e0d1609591e3a087390ce205240a595d72bfb0dfc1924f87abfe0cec19f84a3093a00343ba81750e56152423f8f872bfa2eb432586bd007e09646ab8c5508820a12afec00b02ea0ff4b2a87552c8e2d34afe8b51085e564c1bd8bfb053e1b5436b845eacab002c0ba873d2caa57f4ab6960b8d2e1b54369960aacab05d4b10842f0d7a0ab414f86d32af957f61748ba12bf93e1eaff833b067e12743ba81750ce61cac1fe86a70d2a0104ad682a5053e3e1c5d6828510de5304b2a965796c62bcc5ad8b37275a21f2b2ac845145230cc43e8af7167638a45af4f878eea1a54aff833b0ce60ff4b2a956d0e7a3e1ab2ac33b067e128c2a487750d2a19c40a5814902ea1a9c02082ad2b5a1274395832506f655643aa561596022d3c5898deb13862904a6acb49295b218c3c58b4aa43f37ac589433f8eea05d419d872b0e3e535432384a90ba2172caff921f067e1af4aba962106da573a19fc1750d4e210426485f5067e35a41c58f430886541a90fd5ff29aa191c32885d1067612a43ba86730e5615241fe921f0eaa586c7c3521f8e7a55b4af794ad243d57feaff8774ac17530402054d58eea05d419d872b0e3e152423f8d5f090e3ed427287430e76582ca6a8bad0c965954b2996152c25594e2178d5718aa1104b295655a1523014a388441085e594e1528284a9ab19cc1fe94eb29aa2114abf5651961216a458d564f908a2d8ab26c6950ce2592e95f8ba0ac1711fc4208c590d5254b4afa8845145630fc63d92bf2c8a2c246f58b1a8eeb582c3ba55ebabc650e4b2595e11bd6270c5208aa52c8a57ac56c564b96b22c745af85a91d2559262e48b00ac8f2d3469495f52c76591671f96439552393c5535641853e0102a9bc9c3195e54dab1fc323063a0dac046563d969e38fc55255fd969a57f4046836b063a34a46fe963b96124d0458d55fdab9e0c8c1a68847145631eca98cdfd169d2e860a4814b06451dd619d872b1742191c2e895312bfa58ec3ba9574ac77194432385cb0ba212a439583fd0eaa58ec5a69621099217bcb1e5621807a5882b1dd6352c7558f6ac98b50ac7748a45a6563586d2573aafed5311742174419d86470e56152439e956d2bde487cafe82ed176954c65d0865306761c7cb0c95312c6a210473f86451d5615c4b1cc8a1111558d632885d1067612a42a487552c362d34b16c845145631ec5a7961d954a2d2c71f8e4f15b1586e5fd9502aa632e8432395312b5a15ac412888aaa6351ac20e961d2c352e8619d872b0e3e152423f8d5f090e3ed427284ef0e861cec5d09531175a192c2f78d5718aa110421e82852c260c7415282ed04b1584eabf9611a03a57d656695671a3554c62a49531029219c4ab595e917f60c7402c94acaad710ec21e86eeaa6357a43bad21f0eea52b2a38c2e92ad550e65668b0b05222a6a914cb4f22eb21145158c7b22c72a9471f8ad6993b15e40204ba19742316644d8d56976731646f54ba18a923ed42f78c9d17662e828acc8a724512eceb0c95770c8a3aac2b888a711152e862a485ef193a1934018915907fa11fc5a7841d114e1bbc21d818f087e10d4192828504b206c45d08b0716322b145558bb314e12e86a38900d22c628ac61f8ba0a2c7458c4334d0786d6573a64ec54908fe19c4a968149027e052c5a78845145630fc63d886717420c8c17682ef176b57443224ba1962637ac55283cd15991dd6177921e86772ed43ba81750c7e57c419d947516e50cee5da87750c7e57c40ba8ba128d63e8c2e886470c8232742a484af09ea341c35e842f001e15dc4f7878100c24a94138833b068257bc113956c9a0f05d45dc4ba18a92356498a800d2be91dd664e8bb50a9246ec23f961109e213d427796130c8e194c2e8865128d6126c5d0877522ea341c3a59439007a00ec0b8816d2bf24384007806105de55b2a1cd46b085e0ab4870962d0716416422192fe9a0f191c328946b07fa341c01e803b02e205b4a98800f00c20bbca928a29186650e456f963396722c6c5638d1d16c950e65148c33145631ec431955327be28bc5af4d078c8e1944a3583fd085e0ab4154829f2b024384378962d0e9e0e1c6835175ab0a50e43a59175055a57e47d1852313de0dcc92d864527ba0d1a8bacf8f22e9561601e803b2c6654c640090e0a87322f41fe94390fae0ab402085230e9e1914165836f27ba03f478a845f04ea1e0c3789531108a3432a98ca29186621ec5a84fa3848e01043838fa2a8730ff47c790e12a62331414f95812be2) (ReplayFast.packedGroup 6 0xc2b3fd66d0a9246ec25784ef1f1e1fac6ac946b2cfe5a0607c925eacff1abc31f9005008159f6870800eacf301fc00756738686003c0fc8040acdb51d4aee566188022ad2b05cadd16862d545b08ac50f223f3466f8fceaab7556cb058846a26f44dc43c565788022b02affc357151530866108b4d2bfe3fc442355ff945628a44f98c33169e21f47f7cfef080257fa790c10114323c8407e4fd3968e2d645b28fd316ee363ab05ca2b13e62cf45a78fd11fde100456c4c2196c62b247e98a7517860d6461055ffabfe2b527f7cfef157957fe7e88ad89fdf2b047f78fceabbb11fc5a68845145627cc5a795dd16910e8e5448ad707462a92af3c549095d57767e88b3cab3b070c55654758ca235627d1c2c910612ee678a845a8677191c6ac40f988fe0ff42a4833b01f23e8c239847108ea51d4b0c959d0e56128c39c8bb90cd6577401595e700823eb41ee86710d2e19142bc83b90af60a141588b512bfe58065a587d9169157fe43d8a51142e203c5a555e787fa54041e383ad07d2191433995e6abbb0ff401881190c8a2d44339887d149e270c20880410d4e487e90f8b00ab3b0cec7d1947508fe57743289609067603e47d195dd28d61744006874707ba567472481e32bef0dfc18f559dabba51ac19d8fa3059e003400595f72b3957e672495f6abbb0cec7d1947501f2152423f84b50e8a3eb4b0455618d2e15e27d1c0f9067615241d48fa32ac21c7c3958fb528d61054b3455619f46152407c83a906760ff48dd84b3095e191c328946b09de0924ab09669107e1c1caee863f0c86526c1e183c72bf1108e2118421008157e65a78b511c6a554aaeec781055a57e42bb8ce999d2003aab0c427085259b27d1c33b2ce23e8a91dd5bb29353e8e2a480f9075211fc25986512c113926175967887531ce43a284ae81f30cec07c84751c921cacb3080f91c92128c24e872b067651d4b0c847508e615247d1923b0c9a00c442083b7075219149fa9501854a0a7c1424bb99772558291dc3fd0ce204643228673177254041cf96569f473924395833b01f251d4b0c847108e615247d1864d0062582c32283b9075a0a1441495fe9f4739242a4833b01f211cc23894752c32128c7d1873d0e5600341fe8671005604640a4814b0c8a4d0c33995dd08420bc491d4fa3884e3e8c02085690b2e3dd6322813f0ce1392619d80f928ea3dd47249600a8eb11d423987832b022dcc1dc864502ea51d2b00c549096a13c4ac88f7501f211c4239833b08fe5864b00866b2a3a104402086a70af15806afd951d93f2547457f8b051b522c0aa8ec9f92a3a581c9a08b551b522d6a686cb4316aa1bcc68655a595fe58045884bb9884e2ee27bac0f908ea11cc19d8f7528d658cc07c8f750ca211d4239833b07fa1054ad29560ac6709243c14f759aa60cec07c847308ea3dd4ab0d5610c8957fe41382852982206c64e5561876e21027bac33b01f211cc23895911f4611d423f81752ac256047ba8b72aac30ff4ab04fa3884e10a402086ad0fe215e207cc33b01f251ac7d196330e3e1cac16595feac6703e4b1985491f4656ac19d847f28d60f743289609049259a4383883f2cd539165a38b5f1c8a2d92ad5c73d0e9212ba7d1cfa301f256acb39561982ea5862b39cfa30e9d441e8838b10ab5712a43aa4fa381f21944323963328d6096c2e8833b0a920ff47d1872b2686103c1ee82cf050a09245a88b4d290f40345158a2918f630cc5a7887b10fa32a44318867154a0f545a494870d062cc2a43c797290d3e8e07c865128d6174419d854908fe1044209840f07ba0b3c7d182eb2ce53e8e5a7955f04923e8cad5555f969a557c806567b945627ccaae567985ee078ab3bc83f0e0e561ab3ac2eb25be59ce9a1827303a259aab38c71f2cdf2ea4420566d80823e3e35687f51f1d59aeabd83c2aabf28ac4f9955eabf71aa42f7534385d657ea07cc4870676152423f8d591abe1c7c39584f509de1d0c39d963301f2193401893432cd35604124877f0f06148c40053438c9619341fe833f1cf22d345a7900d145628a461f8c7b1866590c4318b012bb621f4339956b2cce063c9a156678b9259760378a6a81f335642a4847f2cba03e2b32d2e3001d03e607c95812b0a5994291878307721912b32d58110021dfc1da8cfc81f339e407c9661975a0fa488e84412bfd03e61fe8b4d201619c445e8b4f005605240a2814b2cc2104404982d301f2598e1c7845eacc340345158a2918f62e2c4318b011a3620ec198965f95821e2c561565d8a920bac5d092e10ce210f46025647975a0fa488e5633882a0ceab09c249050957fe42095f7876a0ea4142551b848a003a3bac6a90ee90cfe17588408677152419d871f0e560cfcac095ff2bee546c3a08fb50c8e5734ab655f7801a57dc7c3551babfe0cfc19d871f2b02584c323951b02ea28742bb95bb0d79584e24395ff067e0cec38f958108fe357c27287430e765614b19842f02e217c4ae69612ac6717bc73e9613a87255fcac9d3412bc22c72ac2c63f0efa15dc40044878b96121aa8dd5ff067e0cec38f958107fa584c25485d10b961944a3595852c4210bc0b881672b9a55b439e82cb0992200445e85f10efe564c13a845f070e546c63d9633149e32bc422965b16c158ceb19955315c158ce71f9632ab0b560473e96470e7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c261dd8782adf71e0c1dd88409e3f0bdc78f556585ee5bea7e8d535108a28ac5148a3313e630cc4f48b3d10f21c547e882970f4e2c54577956516655c1e59e8791169139c6b008e70ae0b580443c4fa38fe622947d1570396aa2d846df8b42ae03398453c56ffac0238c25f2c78b17ca3d4ab7ec217055d5676ace8a90adf709441e256f985d60f6caab40f3864603cc18e56f79dd62deaacad5352b122cf438a8bc3148656545a74dbf9b7e3f42b7acdc116295bce7a98b4aab1f563c020532b85d60f6c62f932aac571df4b448800ab2744645894fc5807e3f1203fd1dd00fe579a50cc0d908a901feb7985cf00fe1d2cab69593094a01fc3a591dd06fe2fec50c85d12c5651aab79d1dd06755bbe1c4885a9fdf3fbc7ea5575855e01028eec07f0e3e173c8ee94eb2ae9575e3a095d6aaeb191caba56ed85222a92b75cb010b522c4ab74c61f22d9173e2e7807f112a194443985491ab22eb413f871f1f69173e07c807f0b9e5ba4af384f10e963a341a6837f169e2b5c5a58b3d1512289c55256e9913a497cb26c88d0d5e1ab462d55cf85d20db4ae788410352282ab24cfc32b69173e03f9593169e2b5c39584ab1142173c07c888f0ce6121cafacb31154a241c8cf45cf99760dfc5fd85cf0649564e6ac91dd80fe1cfc6af477586460c741c2808c890f227c8ee407f80fe1cac24386511abe1d0c3ba8b4d0c9655b4328854908fe59223bac4870ca211fc3ba8b4d0ca254c658993411601121ea98854900fe1cac243873b0e7a357c2e886472bea55b2ab2d2190af9121e5a695310a9201fc2438d5f0eaa1744b754487890e1524395847f09ca12a43a195932aca17bc34a956caacb1524b269564ab27564cb24d5f500c621145158c3f2c9157d695f8bfcab27564ca1c5531969a03e403f96e92bea51ac32996ed0e7a21145158c7b2de654c416788a508b6115cb7796f124aa06141c756f3914a42dc44885692b595bc61b88feb1a895bbe1be8feb24bd5bb603f96e92bea12a42e885490eaa5baeb0d9228ad432a94b2dc3cd15ad57d62a4872b08fe19c43ba95f516c22c1c58c8deb13862904b25965aabeb57d4422963b145630fc63d8e3f2c965a82b74c0f90d32229c44756e7878e366c5a756e5813a4202af6d5ed16a15b8e414845cabdb0e8caf656e1868603741a5521faa4a28ac61f921eadbf2c546f58b02adbb15cc26456d9ac025b62b6dcb871fa95aee3c5880aa70f2fec9c34fd59faa5aec56c56bd966221e45c196bcadb328a461996d795ae5b565c18abeada7580465c56d194de1e2c53656cf95b60a4455456cd95b20a4455356cb80b6003aa0fd41f15515b2680e8ad2ad8f54ecaf956c5908a28a4b61cc332be5553e361954ead83580455f8845145230ccb5fcb8315ad5af633e8ab6aa5754ac5b146c38d862c2ab5dcde315b55ae636e845aad6f090cb5ac2c10509498e2919262ad672b4c33e8acead630ba41b4831cad5f04f473f56ad8e3e2102b55d2e906915aa65898df514d55a9e58a8df514d95a9611a8a6a84cf203c1338808ad4738fc56756a1953a37ac54d569f8fd62242477c13d11dd5a763c591da9bf321146fc90dea543051c950569980de34b2b4ac45708b60e1c78a5583ab062a5a0e3c93b038d5a46a9a968f957e51d616f89ba80ff51d403f55d9abb22ac2ad0d5a1226f580489b407f867601fab44c77d054e1e0a56ec35306be296a089cad517062af203fd689022603e456e96910ce65a745a6807f007605ccac2883f108a4c84b4a407f82265a24b48969d1ab201fc7e386bd007e148c3be8781107e1c1c952825304ea17445a68b4f06465a3a03fc1132d122b743a696912d3a2d3445e807ead2b28a4619967d96a257ce56b8e459f9a2afa03fc6a7008213c42728d59094a19cc27a80f908fe01fc329946b0c7e1904121967d200a1e0c00787d70de220fc03080ad2be6211c65c8a2b13e6391203fc6a700825a8403f802b2d320afc121877f05565a5402c85f52d0e022c06e81cb044d5a56b50802b0ce6090c3bf87d705565a54007807b2be632e45a856998102075c020800f05da090cb4c800e80ff00c40a3807f02825a7ab50c7072d0d5a7e020800f049a0a8422d569d82265a243a6969109ca13bc7c78d590d5e51ac31f80412d371fdc802569983e606d2b4bcb1b16122ab46458a72ad23044c56e874d27aa12942e8946b2d264afcb485695839606d2b49cb4f169a5a3e4228a2b18f65a3ab48c1d717f95a3eb468a2f1cda2b52b46cadb1c7e2aa2b45cad927162a9ab44c1132cff11fcacc5657acae2b62b3bc1d706393fbe66f8feeacdb0b1422b55f3869a3fac162845cab830c7c1118322ab5716a4747554784ea0c8a9fac69b27e92b763a78113acda03e423f967f0a9235642e8946b067656ac167956d17f657cc089881708b6352c0b196772b99044eab6811321c2003c17780612bde570405b81b704e61dfc3788add2a76551aaf9c54917f63564a3582cf2b560cecb3680f92be6205cb41c45b08ae0df494f55f38a922fec2578d5928d6174487095f30a4618fc32196830efe20fcab295c12aae030cac355f3a00a1e044be92a517f92b76aa395f315ba2d0c562871919be3f32b43d5bf0be90936383824d0efd59f638382470f05044e089811d2cf95a1633e8cb8ad07090c020567dacfa) (ReplayFast.packedGroup 6 0x924a8dd6330c8647b25eac65101f211fc5ea921f0e9a126c03f8cc72b313086610963297ab172c067854917aa487c8dd85eea597090464e4fef8c8a5cf482f82f92ba1331ea358249198e3f4e41f87072af6417a5eac651243e191ca3580cf01f211fc7f7847308ea126c322875325963f4c5a78b4d108a28ac5148c7b1866218c59e879116662c5433e8bd519954b2e1678b971f8209d4b4a4fefa8d6152407c807f29022ea41df83bd0242546a0f1d48104923c7c0f18ba6998f51ac3c18c218c865cfa5d3c2cf29020a122e7c7390e8a12d219cc2750f05033e06786410c7e19cc2a480f908fe0ce42e786950d521a9c3558ba7198e1cfc3a59315008258ac6108fc50ce22d44015814902963fbcab6836d1f6d30866108bdd175930866108670998f2e9c2e786ab0d4e1aa434a80cf0672152407c84b50e5601047e286710292052c61095fd2bad30860a58145256a0a6c4284ba78c8203e4a358ba70936331a5d3c651019e173c35483390c7e152423f8ba723764c34b9d9689184147b6a4083c098432d44a9a867323d92e9ea35864101f25ab42518ba700fd173e0678fc5184203e40678487067215242e78671005605140a592cb096a1d2cac552cb9842173c35786ad067218fc23f871f00825a24b0a45cf8672308490f946b0ba2172c06786af0d5a03e4320863f08fe547c2e7800b001a11d424d804110821d44b4d952d0706075c9658324aa5b0bec1bb8e8caa3f417c41f963308fe010412083c125970f1caca521fad5a128c5d4807e9843033c6108fc5915a353a610c339019e19cc2a48c21243e3f1496593152b0a5ce2428c45b10a21152965d21f28d6308419c86731f8e4b2ca61cb4f16a24fee5a4960127f62cf2965c63f16e61e04124807ea43f308419c863f0ce611fc19d847527ea5a24a9951edae0a565c5264c218672033c31f86730e3e30847e3877d2e71331eb9f807e9843033c39f87410e3e0ce431f854901f2191c368864d0d2e1a6c36a86d7095a00c4b158041001a19ac160855908b607f413a82ae8673033c320863f0a9203e423f87390e8a1d1c1d491bb261a12d4005800d0b961744a358651198e3084355923b20062104b4491ed1d160bec19c88b710b547b673c824105d62d3c1e083c7167a219c6df970f14822a2c560834f03864b2a663c89d2c99308606787390a921d1425a86470ca251ac32985cb075200343a380f908fe3f146108cc704b23a2c0f1901d059e0a14ab983c72e4d331e45b948120b2530a610c0cf0e7215243a284b50c8e51ac98683a90c7e03e45b98b9724c63f0440d827521b21af2067d53723da1aa406796711842192c339847f198e19ccad04cc7893a487c59b8b5b15e62d8c7068cc72e09487e90f8845145230ccb828b3b1c522bda90fce7116bd47a662a845b23d2115a7e8c2a32e312f761f48bdc9843354c06743a385d258fa067cfd12a6e19cc23f80cf066e1aa4b914337aa5a58ecb888845145630fc63d8e4f2dbd033e2a48fd1074619c40a581452a6e190407c847f23da1aa435580cf096a1d246108e39077e0bc4aaf8b4e819f0e8c8f695372ce254542a48fd10ce2052c0a2802b025211d4006864101f21cf40678257066d033e3548287078238e473c829b08aa0d341c780c7169a19cc5a7900d145631ec433886304da28a46198b511972033c3cb87e316622afc7af8b9e819f2ccc5608f5f019d47b67e88d0d88fe487a1d1cfd12a6e19cc23f86990d2a0e8caee951f1a1a3f4c9a08b15162e47b458855dd88fe1a5434c8fd10746152432680310dae1b54b3893f52a6e19cc07c849d2a5a2d443aa960119720afc1a6845c8747152432680310dae1b4c36a93f51fa254dc07c847f058620c43eb83a30d321a5434d86732c063f4c43c8a4d18f6219c1e397208747152434c86d701f21cf4aee83a2ae8728ec6fe55dd8c9a59c4b9593f49fa354dc3289671094657725eacbd5169e2d347e88d9aaa6f59c423a863f08fe2dcc93196890fae545402097432a6d553e7e08872aa6f1abc339954f10f254dc5275743ace218fc23a968924c60104357962b2ce218fc23a968924c601045cb946b04e209d40b480f91f82116ab38c0f92ce201fa5d3d73d174d59c62a497432ce212caba1c6412e8351acb9fd73d174e417ab9ec2f7048a0f12ac5c8a108b648344464fefab163fbc5a755158d4e5452b9dc6ab24751ffe2bb87feae6f5cac0069736ae732d44b828a4d14a631ec4f48b4f2e725624431573996622d2c7069084ae6f078cb5a84990ea15cd617583db06fe5cbab99c80b2e631e2c5a4572f877a0a6c22b572d95de2a2c58a8aa7160629b42d48c46ae571cac25096b5a9025ad401857298592116ab93cad91b7e2b529add2a126b55c96168836f08a95c8e89b8b50aab70d5c55a43a38d3619ccb908bfb169a2d444228a2918660e8c43e4c218ce65c8493c955b0e9255b41b3837d18415c8645d86972c1723e422d555b8ea60b4422a834d06de2f54aad960a843b0b1422a821d055d0cde39e82c908b6115440b82af03fa0cdcb56571f8f121bcc3ec9310ae3b2a6c0e18a7e9ce339c4422571bae2a209ab8cc29d05095c5e96f83bcae2b39241de571387ba5ad2b88cb0526822c5ab5ac2412d695c3e5518aad1b7e2a9ab7ec2412dfa0a12b86c5690aee20c2b85c89d1da1)) (q (ReplayFast.packedGroup 6 0xb3c45d948118621b94303840f2cc50b0e4238a2b187e2c046ec8b12857f138c674427584fe0f0207cc37f1415033e020811f0c8901fe1618fc500fe0cdc2a484b305862eb425a84f1237611fc06795fb01f254745cb8275113621ca07cc4b5096611fca9b88970e92301468640cf80fe0cdc6b985490966033c16186450cae002c25a84f1262a46ec23f80f92c3e048c01e82bf2c56547215fc07f066e35cc2a484b3019e0b0c322800b0cae03e4091803b0c9646ec25a84f12c3e2eb498a82bf172e09d4aa742bf896a1d24259800d08fe54d412c89f91eea30148548827036e1c64ad240f980fe0cdc6b98549019e0b0c3228bad2b224c548dd80f907d258cc08f84ef0e9e19ac2bc8041057e5bf2277c07f066e35cc2a480cf0586191408f8bad07d212d4ac891bb01f21d2427788729a1b54d44fc8b4d1626581c9a0971d0e3113be40b92cb2e350b0e03f8337019e03e416184ef090e4f52277c4ef00fe152419b84b5058612cc00584f12b2235cc06793d50c8a1934091816311721bba277c07f0a920cdc25a82c30e96173c2599591262a35cc8dd80cf01f24f54322864d023e00c4b19866b0af2010445c97352e6d0b0e03f83370a9212cc00584b509e256446b980cf27aa191432682c309de048c0b188a70ddd13be07c854900fe0cdc06793d523760b0c7e9864d006235cc322931508fe047cb19951d2a66228c02087f311210b0e2a4807f066e12cc06793d50c9a35cc322800b096a13c4ac89315237611fc16181232c3e00f40b186ef09de3f04b1544efaa6a22ecacd42c380fe34342a4807f066e4c546b984b3019e4f5432680312c66191408f84b509e256448dd80f908fe39e42f882c30e9e19ac2bc8041057e5204b7e42c38c8a2fe4006874903fa2d3459e82c3102e350406c952d169e59ec8064337866e3f14277471f9fa207ea19bc549019e01fc19b91dd08e6127427785cf001603e4322813f024600c4338803d02c622e42d1885508b209ec22e44ef89de316419b91dd001613bc32b8473019e1914091803b007a2eb424e800d0e561c7c2a48d9c9eeb58445a64e6fa15258fa6cecd5318aa1d54b1582cb255530c632686e50dc6243c0184825aa962902277c33723ba11cc005807f019e152407c8645027e048c0188671007a00ec0b184ef104a520c5cb827504e2229c22d44ef866e477423980cf0c8a002c09f8123007600f42a4803100fe1274238800d0e561c7c23f88250eaa58ac12c84ef169a580c1658d9d0509209619b91dd08e6033c322800b027e048c0b1807f0a9200c4238800d0e561c7c07c8825229a2dcc5cb881b04ea116a412c645027e048c0b1803b0a9219c4018847f04b213bc45d82cf08ba0a141a68bfb169a39bc1b8884b145630fc63d8dfd2d2d13be09f93dd0bf10cde03f80cf0a9203e427783370e7e121c447853d112a3dd219bc0f9066e2eb40678fef0c86209424e80cf2a3e1912412c337175a0fa4277864b104a1cac38f807f019e03e429e86451082224c1dd87d7050a0ac45a58aed166254942c48c3089cb2bf42c48ae2866f13bc412871f00fe033c2a480f908fe447427884e5093a57ec19b913b0ce2046495a9409112544ee3268c210061447627788250e3e01fc067854901f211fc29e84ad0eaa11c4322813f006219c4b198fd3114e520458082cb08ae0d345a78b4d108e2ecc5158b1726262c527e9cf670dc657ea277c8250e561c7c03f80cf0a9203e4277873f1f6a14f42388645027e047c01896331f8a04fc335867129025ad402085790af61ba44288b4b05622d3c7e9880f10225804aed4fd394263ece63d8f819c9e2d225dad2df05d61dd2277c8250e561c7c03f80cf0a9203e45da8bad0cae192cb5a8f8109ca13bc24e8c210cd6447424e8e4d1f653e0629e84ad0b4e58cc238866b0c8a15e4a6e4bb5819e152407c8f81006204640a583bf05ee0be45da4f81904a1c7c06780f91f021394277849d184219ac7e9911d8af2190c7f74fd381f21c7c7c0849d184200ac39580cf0a923934b5a8fb38082047cb9e800e9f0301fc2a4802b0ce2209438f80cf01f214f425687552c6619ac7f7811f08e200ac2a494812e560b2c02085790dce2f56374845a904b1ce4395807f019e152439d853d095a11c4322813f023e00c47c08bd507d2447441288172596209a7c0c2eb2d592f5603f85490e7614f40678645027e19c438f80310e7a03e473c8c9c8587191408f82c317aa3e040204c9d91760b3ca40845b08ae063c1c74bd58b2e5582161c8290586327203fc0cf01f22f5489d807e998f075c190407f819e487c7e986510ca611fc663807f001611cc23a8645024600f4b159608998f2f540678549243e46eca4d86471fa6194407c847f1f6651ac6638249172d547e090800f05ee5ab27e9cbd5019e152439c83a900161d148bb864728d6194c07c86451fa6547c091803d007656b44019624aa5b4d0c17582732e2d547e45b82cf2902116c22b838b1e293f4e5ea87390e8a45dc06786450a924c341d4946b01f22dcc5cb96890fda206c13a804102c621425eac6510a9203e423f952d17aa1d3424d807f2b3251ac7e9951e97ab2f540679680aa6f1fac5b955338fe222444128578aa5b1944a3580cf01f2128c03f8b4f1fde2d340908845145631ec00782f7048a37f41de551fa8d6) (ReplayFast.packedGroup 6 0x367637f873d102e27543bf42bf96a22d3415f8f3f2c0201145d683e9108a28a46198e731b390afe022807f0e6a0afc8aec1d917590afe022807f0e6a3cfc3aa915d0e6a146433589d503be09fc64e8b81057e48d620991c7882201028aec1d3175944de17b83c5055e537279fcd530089327617c931c8a3307745d642bf83be09fc13c89d5077a09d4178811f238d011628c86ff008a0afc931863f2c550afe03f80450a32457437f8c37057e599464e851d0a4609440e9877f00622004ac092b4857f0be4090921f0c8a59a4ac0851d0a4600c415f8040993b01fc0078c378a4a11f43be85752c5514665a880450a3244dc61b82eb2c02327479f514d9a1e21ea64ec7210e060bac8a6834d25c200bc64e92c2a29b58044238a29186621ec1fe921f258544de19f8518993b0bac0908c9c9993130c23e4519808a146461b883f2c02332479fcb5b16c22d54961921f07fa3cfc43d4cc9907e58049618cc9243d14660229601186e14641fe954c986f19cc89b4be58ce639c228ccbe50e86011403f8841267e1cd40ec821f042e1464322911d0a7e22f4018814b08ad146617c82f70cd6046408f83bb00620abc0078519008211f4263946b223a55125f2c0452c0230dc8a686f1107e1c0c9618121243e0f1482f83bf0ce608cc12a83c72e0a0a8c5278caf246a2d6c5b08be516a948d665c900d069a0d0a90fc12120be0efc322946b223a052c29f8670a29b011461b807f229a047c39a89d504ea0bdc1e24c37ac0230dc5a6514da28a01fc0228755229a077c17b89d5077a4776b738b4ca29b2754b00866b04f209fc0e9914d1699471e0fe9574a29b30dc1de82f905e207f4157804117032e04007514580fe1cd289dcc7b1ea538e6b798b48986f0ff443d840f201d01160228b5084eb275413a81de89670df4a514045808a2d3215fc1710965011602282bf108a28ac63d8e39169d12ce0a48060857f011437f8f3708161cf403f86ff108a1cd44ea877f0f061f5c61b83fd0a3a2754020811f057e12cc95a86709e6f1fbc8e34e3985d61bfc2058867078e3cdc020811f082638e279bd5811e6d447632494269fdf181ca824fd1a7ee077a7bac4e30bf1102e29187ed0ef90afe08f8275285101160228b50841f103ca6b4045841e1cec15f8fd1008a2d3219bc4112e510116339833705fa19cc1c88f750d2e1a6c5a78b4916022c4ca9280410b5228ac514828712e630fc63d8c331a0221e443e90df02ba48bc47f840b018e37644338135008a01ca205cb1321be057447389890b525aa42054fd1857e083c39d8b4d0ce63f4419bcb4f108a28ac5148a3315da31ec61989e90c8e0cda7e8cb4d108a28ac5148c3f18f630cc680887910fa2d245a78aed16022a9458982970fc616a486f91b902ba3f427e9c3d322fd3f466ec886700e20f4c5cf4337866e2cc215fc73b041e19cc34a82bf05fa0e445a68f75908a28ac5198caf18f627a45a78aed16623bb443190a719d351bc4334c9787a6219a19bc87d10f20a5ca3588670d92096c9d242bf969a21145158a29146631ec61989e910f221f414b8aa5057e2d3c598914511c50afe43e8879052e2d5c5778b33274e218a107cb51066e083c03f82bf19d22d345a78845145628a45198c7b186627a45a48aa52a762c4c5988c9710f21f9490c88e2857f083c03f82bf19d333a47adc2eb001204840408c9d0c9e07749a14ce9a8d6077467442bf969a1cec10782bf066e1cf48068a2918662cc455f8f5f169e28ac63d8aa51ec62d2451989e928d6218c876825b0f2e3d6ca4342bf9cf21c0438182bf297a4b0a686d05f28d512ce1e0827f28d50cde323820f8e761cf419b84b31a1a083c1ed82eb081e0d9c97b8b85077a33cc18f9279024207740ea808d01b2095415183489a1b55145a844b3866e1cec39e84b31a1a083e5a8820f169934361b38e7d0e4233ca107c845146627a448c8a29186628c44698a2b18f630fc17e8391169e2a245768b4916022afc598886306ae3d7c43390ed0f2e51bc09a81330b86172436785ad0b5e136406b8a6b18be06dc1078b7d83d62df2259cb51169a0cdc39d873d00fe21145158c7b1ae634345a78867078e103c17883bd1eea092c0d6939b09660d2a7bac25505460d2ca6c84b3812612ca686c845145631ec5a7886710c60f1c136948707fa34346cec83f258604841df4d0d9ae6343417b93b89ae700bc9f04d0d908a28ac63d8b4f10c6219c136948707fa0f1c1df813f0ce200bc29683fd201a28ac63d8867078e0ef44ea83bf023e218c1368a29186634340d6958f0a9e2a9455f8b3107aa3d7c7ad4d0da01a28ac63d886310ce09b451989e9145230cc12a8287154a2afc59883d51ebe45ba674d2c30e693276322853f25be27e671c83c3054a0952413c47d001d1c7e85b80308dcb25cc5cf4629a5862102259caa515122bb45808a6b00de213219bc6490c9a00c439d873d066e12cc17581dd25c2317c99586290242393482f84ef8b2e55aa259c8bb09660ff42088413081e2d345a8900b108e28a4619887b0fae570c85b44b3859e22eca408c9d08b60bc492c818720be0ef4ad8824504e61c7c1a543378c921934018833705d607745fe932b0242393402a92350c890cde324864d00621cec39e83370bde138c3228121258639e442083b719390cde324864d0062))) (q (q (ReplayFast.packedGroup 6 0x5a543224d4b9a9635ca9f0cdfd001e072e0e582470509352e18581e327c22d3c69482cd0ce6219c45d83c7108a28ac5148c331a961c142928f8708165a2422d81870081352e16695fd187e0b3445d8867078e5774339874908b6117c1fe822306de21ecb5b842f2c421f5c6a584c92afa1b842f88b1316022a946cc8a6aabfb061c3748f772af957761c3818f08bd4f8669493e0a81b1c1429289d6a7c3078c5a781d7059a37f49f082850e0a090c205940ca7c3075c16686731bfa0a141238243001e4f843228523281b010445d818719ed4f8617795dc86170c2c863c845145631ec74b8b4e861719cc02281e32c120c2c5a293e128d621145158c7b218d4f86022830b168a078c3399609108a28ac63d95fd10ce0f1c9f08251049e003ca0681210ce2147432253e1a7c23274338800f25c7147497150c7805e431aafeca2b18f62d14324911d2c12431e12490c6a6530524018430b8ce658240f1830b28d609245a78845145631ec01790c790ce0f1cafe8ba68617078c3a48845145627cc61f8c7b15da2c045a7848f10ce17042e483c700c6431c0db830b26522a92a06c14902321914291800f243f0be490f940d00814f8608c814b27c15826382852508163cdc067560782920c92b01c1190c8957f664e81cb001d57ee1f182cd0492075c14241e383c62d32afcc12105f2487c64483c50d56566612780409fff1c1c17b8ffe99934b8c78f851d29011c4e17c921e83c701140f18b3c852b1c142928cc883c71c4c32895990e260a540f180450ea65664389864f0c8e2a245a795f9203a2a9456b835d108e32e45158a290fae31ec619887d07fa5692afccb4f166201fc693942918f629ac1b08847145228cc6578c3313d23bb443e83fd12fe404456b55a5a8d6219c12483c719d525fe17592df2b61078eacc871303c60a563d8946a83c701143a995990e26193c544884514522e2c6198a3111a628ac63d86472a7617f459886830d022d3c03f81e315ae40748d49429149629ac018836104b6218c3d28b9f20f2444443d81b7052a25fc8038abe83c719cc323953b0bfa193c0f19481102e206c3f687ef0082352c2f941e3abf65204a3595a503c60b3cafc55fba5be0bacad2d46b049257ec3c04e4180f6003a389d599008a1d4c3898b3d1aa62d3c26888051c8221145988a2b145228cc6578c7b186627a4776886310f221f487687a50f4e0a5cad24e419c822112afdc643078516364da858cabbb015c19155c797f6116238fcf730e3d56c61df83bd0232571a389cd532b6219cc02295990ea613444028a8916022d3c4228a2b146228a45198e41187e31ec4698c3313d22cc4a9d88630d021a0c43387a50f4e5774389911106ae0d8455f917914d54446888887b05160a4c106471383761c4c2e48d1b026a36caaeec8ed2bf62e7a720ca29186628ac63d88bb2bba1f5c40d87ed0fde21ec02083fd030e3902afdc9b50266163436755ed86ce0ba426284c329761fe4b3949eb8e0a27aaaeec59f117644743d890b6abaf2fec174840f25ee0ef4ae3c249006156c60228b3cab5b14e443155a580522e744dc8b7b0b1a0554366537984e64de2674c8631dda40446745599ab322d22ad0d20110cd566e24887a50e2956660228b3d108a28ac89d8d53169d565e2ad921c9b5f27cc63d8daeab2b22ec6a0c18f1a8155d60e1931aa27731ec6c74bcb86ba2f2c4234397949a0e5c89d555f817224028aec58915d93556a5d83448c6700bca59425987fa2e1c98e404596a2509c31982590f661bfc39a915d284e18cc12c87b30dfe1cd4022851923b255b212ccb4d1aaa18cc12c82e906ce0fc428c831c84b33554aaf80450c6655d45c38d5711661d0cb00931d2e0a0ff433982590f0e21145188a1715da2d2c6dd8b30ab1f2d4c599892510110966a138d570caa2eb443781d905961cd4142870326324b0c12c803f1b9d55d602286331aae22ccab64d559aaa2d32ab9c34d290e3fc2ab0cadb17062b0a6aad55f2d8201163198d550089557e6a9863297972f2c515554f8d2a180c2f8554d8dfe149461b94dd8c8a04fc87146338c662d32a14c61716d53a1e0ed86ff1d0e1cd2319d4290c665374422554b8156003aaa2c2e90e6a0c8438087032b8d5376a6e8b4f0dfe509c5bc87872a6f30dca99c73503aa58baa8fc1dd223953765a794d796965cc45bc4e438e52390aa62c7290f6a438c5fd948781060c92a41d601145230ccb6a52798bf213a42f94c0785b22a925e5c95f18f64e2c5e58c068c67509ca4186330f561bfc39a81dd24f20754a1b85252c5d520e5a69429a4f248a2a11cc7b2c7950261ae836114b118ce5a88b4f281249e439e86330e7a0d9c1748e7d0e021c0c39095c729cd18ce5a68845145632bc63d8ad716922afc16f8401284618cc4325423945230cc55f82df15120d5c5c58a2b12f631ec200826107a2508c79f54278e4e01faa11cb49157e1e5c16f815f170648bc4705409a4f21cf4af653f7a90249629f0c3c3193a508a9d3cf3f108d4e964238c35263b580443d52cb87ba4aae13b83bca4f32d345a78e3d0089498e2a687d0a4b30bc4a624f3f945631ec4318b4e9ce7105492f86ad0d5e229476880409b3b1ab4a0a4c2180820edc28f8644857f10541de404580fe011415f86ff0e6a1464b238d9d186e2eb437f96691841) (ReplayFast.packedGroup 6 0xf401f85230efa57ac8714e8786f63a1abb4c6ff007e148cbb0878504a606c44205767a822224abb2c65328d6438c86682730efd5d8e74b8734aec3148c4eb575f8836224abadd75b111d5d762918a20aeb70ab4b958beb288a0102990c041015e0ba4990575982ce05c407f575786f60734192575586f658c2ba9ca2b18f65d465a58e7b167951d6ab794751585544e28e9512ae9f56246bf574d96965d2e7368b3cae930b2c22a5745948e598ab91cb09163636645564a47948e2d32739c7f3083a2242523ce73148d495621497229ce739cc0224fc1849251aa205c6ff0815291e523873b008a5d2435686af0d323f043de88971b9a2eb432a827b24a93f0602297490d32291c39d86af0d5a19ccba28b4f108a28ac63d8fc11d6e0104164886710c60f1c3c3845b08ae3e8c1be85a1005a06427e0c845146627a45158c7b1f8149562d0925510613f064318fc100821e1c2bd8fa2ae930114ba4925e97972a245528bcb15ad5d2602297452dcd5d1e29f8644adcf107cb735745914a0112b8dc2f91a195a062919680948f5c6c5a6495392a6291c433571b967a354c4228a2b169e31ec6c7971aae7f53dc5d6571bae362d22b9dca2b18f62d245a797399b1e2cf2686c6411a195cde215888cae571aa40b8816d0c8a49e47ba5729870e1172b93c4271ffe003ab91c713001d3a260908e8919395c6e02287eb114a56bcb8d4fc18d8a3f02accd59919d55c86015946aae372234b73cd9d1d6d59ce382800ea74f0d349d355af883e1abc4485473815a003a46ed5af110f01e40074491910e51cc3224045808a2d420f1c0690bc101160228b3d03c62d3212cd21d1362256a0f1c2592dce59cc02281e30e9a13443a78203154a29ac1af8847145628cc61f895f123229ac1af8651175a192c580825b166201bc6c592970b924424860849111ba238400c817d01ad5c669eb85a50ad61df2b8bc2491939096612c8b4cae1f2eb443682cb08ad41fe15181ab04010a56822907e84b301140f1874f0e9a59ccb738aa5052a0962789d53b1ce109665a4960116960e1c7898bad10e221b4165825908ad3c4e32a8bad18aa0b2c4228dd7145606dc4ff8f1305090a563258b311696031c14a860b2e1d0a563258b311696031c14a970f962621145158a29146630fc68089e90ca22eb4580825b2e1d0a5614a97118cae1ee214ac01b00fe0a541c386510caa2eb45808c55059621140e58a2b001e30fc05680fd01fe018c02b81850b86322441b883b00825adc8ea81b7157e0d4c864570f8cfa44646ec86c9026240aab7ec83b0b855bce13f827b044d5b9eb39804503c61d343a796dfad2e006cb60c37b07e219545d681d705965854a38831d05da080415482a308ae21b4142569786f60fc43288bad0cae59660eb9658ad03275ca35567ba8aa51aaa77c6a70d56475402054c9a9c2532424d92bea9935384a77955683e707cca644da586a636920dac251036959ce0f180452ce32d34b31cb4b167a39b45a7564d8282050c18f4f199e324afa297c8310a5e1e02a76d0c129da22fa0f1c1e316a1591e17b83c2a1b305d486c563f854a0efab1dc2d911b1500e16487ef280558be12083bca9231b640c79490ac4b5204208845aa19327cc4af90c91375587e004808cac2b0dec0eb8226ac231c2417c8840abf70c1469641e39aa6078aad2c36f283b088c3fc800ea6df2b3c16c8a9c9e7f2b4c16c8aa083c72d3402281e3169e1c7e79f8b3c8aaf44ec51541e383c62d32111c2f326dd078e0228b3d170e155ca0e822310f221f414b81e3108a28ac5198c7b13d22d3c56b8b311eba46a46c290a722dd078e2ab822310fa21e43eb81e307fa1c7caf94557970e2d3c2ab822310f221f43eb83fd108a28ac63d946b0f625692ae0cfbf001d50760f1874915d9281e178840f12ff5204ad845578aae2d3238fc36f05a21d2432488bb08ba115c0c68187031e00c438f801f04fe165c11381f70081155e3ab8223008a078c3a4880512fe2bb459e8b01169e2a944228a2b146228a44f98c3f18f626946198df31ec621e443e82972a62238450387e70ac2155ca0e55319b7220dc8dc4ce9860a17124bfcb4f12fe088c02281e30e9233a45768ad7108a28ac5148a3318f630cc4f48d8510f221f41fe8297080a54c4598857d10cd33a617e874915d621145158a29146632bc63d8c3313d221f41fe9531165e429c67455318c9254429d4cd8527515446168837b11762fec22b497f969e078c9f08223008a1d24ae08aed1602123c4228a29186621e443e87d707fa3ffc4bf802d2a221c1400795f92a61570617e8845145628a45198caf18f630cc4f4887d07fa25fc296864919d22cba111c223169936ce2e485c100e236ca9f0c7b12bf5088e0228b3d169e088c79fcf3f1089458e1f181d705d60c7279fca2b22762d22185c8dd136e005426e4223a18e088a166cf3f1089088e166946b169e21141858a2b18f6458c0f1830b059a28ac63d94b90ce64f8443382ef078e570428e80310292088c5d055c185de191402b95c08447088c18f5375836e4dd2a5cc00d0e0a52e29f0ca2b18f6219c0f183c7001e07341768ba105da0734a914d4b917633da166cb4f0ce60c2c6a581e3059a45d27e0cad31c7e2a82166c1d7108a28ac63d8dfd1c42191c1668dfd27c21c142928f871f82)) (q (ReplayFast.packedGroup 6 0x32dc589578f96022cf411c833d169e03e4aa6874b15da4dfc5a5554da6ea1d4207cc33d01f2303ea13954c81f32b5c5a88c0f157e100419e8b4f16022d2c11c8b3d2ea2290451d89f5138630ccaa980f926c71d2c576848f26c5303e19e8b4f16022d2c11c96e3167a303c589978f0e965e469bf8aecaf1f08e4bc6d6e30ecd5e2e5a78b012ea2290451d8d0318664cda607c33d2dc6303c07c533796622d445899553223233be1fe933692a70f344a98ceeaac72284447841d083e194cab15789869e0d6c52d57879172187c0c7838b0b4600f497f4be197c208e2bc2c61b026d5e0eb678b5eaf030aa4100577d9172115ab91d72314e55dee2a687d48d731c0c35c576983ba539ca2a8734ae57509c87195369f0f3a345fd85cd0649331e11c8fc3070649e43a59721198e3e1c007554584720e0c3a5833d2a8a579eaf3807f093e1f542e89454aa8b08e43a595cf07065c847c38cc7001e0bb4aa0864f17f5331e1778081198e51aa7c3c9eb02461332390c37f1d19044e0898b46862f0cf43a8831700fe129424d87d505060a0471095b8862f0cf411c87510c2a50a42e9808128d6191c7e1800f0e0a3efc7c38525186e0c5c18c864504fa3c5422a471d8e421c74aa255cd8dfe08e439f94272ed213344f595cc8c6718cc88e554d8dfe5534a7553af85da4ebaa9bc6ff2a6d5b8e37f8e7ca2830db48a0527984720cf493c874b17c32894427888f2dbe222cb9593cb17c149e611c833d0ea2182493c85ef11424efab61d5bf141552f62478af6981f08e47e1874b05d22104382800f297a02e427184c9181e191401e82172aee58d207cc751047218242f784c31e3249e47e195bf01f1067e0cf8862a6eb186c8b64a039142351219ec2390e8a1ce43a38021067a342456b8a8916a2280c32395cf2a7640743b38abf1e4257cc20082df14d6492e527835512da4ada501cb4f04720cf46848ad70e8e1d14501924b196e4072925cad7154a0f3416c82390e722cf43a28aed1602123c3a38a8916264074925937514d5492e1ad9086940708e439c8b3d0e8a2bb4580848f067a34245a8874715122b5c5018cb70ece2afc20094b916ef2b5c16f8b1314d60d5492592b694070cf411c87470e721d145018b0104721d145768d0916a21ce459e848f2a762c4c6f589bf16ee5b0a790c087070a186479055cf8bfe28929bad3752971419630f9064a97322d43a2874700420e2c0c7861f01fe1bbc97f81712dc54dd61b987450e8e00840c7861f01fe0404055864d011d4a660c7861f01fe4bfc0b8845899bb123c66e82d511b227c44df8c0326ea171266ec48f063e0c7403181b719b936de0d1800e96ef1d1c39c8766944b5e0c2f9476786da1d9a501c37f1f86280c2718645027e35cc7b981e1297250dc007805729cd280e7e193d50bf227aca2095bf0a3a35cc338814b1f6d1d9e7e182e92b9e210494887052b7d0cf611c88b72ef608e439c95350e8e1d14317833d16ee2b5c5448b3d16622d445a48aed169e1e44512953b162640743b38abf2be60b7c5278a4d125227d463d85b30b6a4c6c6dc91a925311d9e3c8837f144a2c4c83382e914d636bc00989a1139a27945268db71286429c66583fd22524ea41a289ab1486024c2888a030bbe1d9c2da823b118528962ff885b069a0dfc55283cd14492dde11c87390e8a2cf45a48b0115da2d3c3c8848f1b1e2ddc7e75141a2824e62aaec48f2ab956ae00580bc91832b548228aa2867b08e43a387390e8a32dcbbe8647162654d456b8b3d16922c045768b4f2b56123c3c885a906e63a3c46082d505b2018c1a28343154a0cf407c5661acc22b32bbec2390e8a32dc39c86472efa5e0265bc605196e5e0e2f784e328815e06a5d95aaaeff2af416f8ad4aefb08e4bbe8b130c0a32dc2f7856d28815df632482390e725decb1088c506e654d43a28ad7167a2d245808aed169e1e442d4848f1d1e230416a82d900c658c4552577b84725de644e888f1b3a222c3f98ec4ab5754d456b8b492b562d3abbbc7f528215b7e44596df111d56ae59e8b0116262bb455f8791091e0b7cad55773a9e256babadc34f15555b7ea2293c4a8835104322423984722d32b47c5c303c701c40f151278f92074c39a4e2583ba1cd25e5c5710a5115460ed963484732f2c0228c5904710966b478ad68473291c3a6874f2ee62f2c022977711365d6c44d865104062eb4a8e83f32dbe096c4228a2b187e1f5c31791271c4a21145188a17145627fc514953516925de43b187651016202429885510472096415c5779aade58ec55457779796011444d888aaeeb10ac449512795aa2b6c5668ad9152e2b3c8938dd6824700f4005851f02461912bb9cbcb2ede0112bb8cab5152a365c52d576f91360682bb5c1d72d61209e2ba8571104d5d164538d44ad470a0c19155eb914e4b127cbc7f51f2d51162ba944497972f2c52394ddaed62d3a6e7c05b2e8e373a964cd7329b92f2e5a79745284e4b243a195eb0dfe57345e555eba9ba1edc8668273172d4cfeb518a9ca5935d14af58b4f008a1fd43fb8845145631ec0208045083e509c52387552eda1bfc4338863078e1e1c99f8735039e087ca1b84550a3a4b22a6ec52529ba52e2bb6c1d9219957aeaf58b4eaed7535c42255eb9a52291caf594d4aecf20fc390831cabd70114ba297670dfe) (ReplayFast.packedGroup 6 0xcec2815533913e215a5bbc4b70af613e226ace9501f22ddc1a68b0106e642f41bf8389071631e475d93ed15aa2af45888aa314d22bac04e83cd09a94fb65898aa5151229ac9f68aec86771404238833a96ef2ddc56b53ed8b52311e1ad8c4696ef3a5407c88b518522dda99bc2d1045e08c40d1946703ca117c1408f5096ef3a5407c88b510be181499b861f0c36007c3768a8916022cf455f8aed16a210042478b768ddb0b4411782310346080415582a910661bb422e5337916a5b9c2434e95969e3a5450193372a660d341bf838907162b5c5138ad727da5512513caff15362c145138a7eaa673a548bec8a122f94d8e5a5979116254cdebbc8e949eeb1824020816d02e23dd43224e95a5b62cc49b18b4f16022cf45a5879b2ea229044e18d03147630cc52289e901f23a545528ad705b2409c1e6896116a23d748f2953314d601bc876831316f606f488a502796a22c4ca9d85a927d2176c87690269d2b2d2c99b885d0c122bb450788371d294cde5a893372d8d551675d8aa9158629bcb4683cd06a201bc668553381f2342aa59c057027602329b1c8b726c54e2e306838d10b92f3e16a883b179e0c7a9b1d17d25b70dfc1c4956c862f08e418b86708473153411c517d81f2216218bc14b028a117a11cc545106903e607c865104720c5c62c80f8847303e4325823922fa1d1c18b80f9112a223c74d8fc503424f1470ec5710a9a3874b075279967a2bb4925c48f13ed46fe5518789154d387670e8bcaa2fb45f43a8831701f208e444a888f1d363f146b086570342107c9e2856b175a21c413e91bf10aa0e2c00e84fb024635628dfc85b08be18840c8517d9aa603e28abc85b01ee18925e5c00b179619128a0c655175a42a41408872862f03e411c9653062d421622f962102ce33127c3cb4b16022d447c38b3c862f03e43258316998f2eb432b865506ee3f1462a82cb2e1e117c20c8190862f2cf411c83170e96331c07c8b0116a23e1e5988aed100a3f1445681a10f0e54d4b009310862f0c5c07c864b2ad9331e07c8d53169527de5cc85c0867b2abc57b8a930d8627da18bc0f90472192c19e83171f0e1d2c1c18cc715ae2c045a88b3d16622afc5768b132a76100424785890b52332c5278a531386268c68189e90b8a1384b5491190d9a018c008917c9f0f08e460780f8862f08e407c831716950cf611c833d01f139de1c18fc5115a5a5cb608bad1a2e03c4a2a4cc784720e0c3a580f9144a195432b8bad0c1a42a4b2c4c0f862e3f14456837f0cae0fc45d6937d17c30a04a2a936306391c765818b1522322cca19ec2e906da3f142a692db05022eb218bc8a92e7d03e611c833d15ae2d2c5a780f9062e1c7439f8be11626303c55283cd198e2d247a988a114064e04520888f157e29ac4b683fd1f19331e37f95631081303e38e823901f20c5c1bf864f28d607747c3471d862e08e407c8b4f067a2d2c56b8b3d0c8e1e6c598871d154a4e2c5218a1727da1d2c576858924f2202238ecb4f067a2d2c11c80f90c8e2cc459e83170e3a1d2c5768589181e2d243cd88a12276222c5098e76981f0cf407c831704721c743a583832bce331a38ec7510c2a1c8218bc23901f22b5c5a883170e82191c38e802315491c7618b823901f2509c3238b31120e1d0419e8b4f16a22b5c5a58c0f169258043c58ee9157e0db4174871d0c9e52cca354c0f862e03e4b90833d2e550c5e19e8b4f16a203e45a58ad704722cf43cd864716620c5c552829127161d2c5228aed13d2573ca9d8e0c862f2d3c19e8b4b167a1e6c5a880f904720c5c3a5954515da2d24b008589227646fa18bcb4f167a0cf45a5879b16a208e407c8ad70ea20c5c30a8b492c021f2c03f94290ba6007432780812276067c526857b1b862e0c27d8b13157e130cabc800e81f32b5c19e823901f2303c55291410e7e1d048428be115122c4c9258b010b522d3c1e682d91c7e16fc520806900e2270c4b091571bd5421e8438a6aa2832cf460780f9169e2b5c19e8b4b04724fb43a58aed17c2450458953ed967a2a945448a272497280c1a78abe981f03e411c8c0f284e492c324837f17fe19345fd80312ece5da4a59936380b20232925c239181e421407c8b4f067a2d2c598858924962d243c5819f24f31f5cb1c524b8472303c842833d16962cc42c48b4f01f21cfc5f094270dfe57343eb87f5033e13343c389eb2a65303e11c80f9067a2d2c59e92791626303c3a58aed22832c049bf8b4e981f2c0407c9279162616a45a7833d16962cf43cd823915ae218c52089f51386170c0318633169254d498d81b7181e4fb455f4c0f86da341c9cc46339142223cbbb888a81f32c0407c8aa50c660cf45a88ad70472303c59e8cb78e820a42607cb4f15ae0cf45a5823905221d2c5768cb726fe2c4a319cad7169e03e4552833d16022d2c11c8e3f148227d44e18633167a1d0480e4633a6c6407207cc33d16a22b5c5a5823901f22d24b008c0f22821d04544917b2dd229ac3198abf05be10049258b828c671d041bf942705d21c74319514184720cf45a58b4f01f22c0459e953522821d2c5078aeca28308e456b833d16962d4407c8b492c025534607cb4f0f162cc4431819f148228ec483858913ea30cc59e8aed26362e0c6e1874b036e2afc8a08b1281f30cf460780f9067a08e4aa6874b2f1e)))) (q (q (q (ReplayFast.packedGroup 6 0xf347938a3f16960a44bc788651ea61e1c3cd8b492c562cf429e87410e5d5e3e5208a3b1a0630cc86f95f30126475251fc04116262c0445c867305fa23541648a6b147e2afc1b989a7082e54d436f845c9e4f2d4445c82fd0c363c9c99bc291233f0e243a5885ea1f307a487c864b169d43e65808b130b5243e456b4f2791aa1d1430d859f251e007497d48d59172420c0c7838b0c3e48cc3a3802125fe040407f80ab0082023c16484172541134e1c49337251d07a6b9781e9208a2c4c5808b3115ae20dc33982fd169e5e3cab688d5233e38fc7938a4115da270c6818deb09a6176abc7cb4f16022c4c33982fd0d5a1abc4508041083a22343fb953511aa57d41c58858a08b594ca1795349db720cc76d882c83d35cbc3398b3116022c4c56b85a905b207a45a89045125224d44f28a4d1482312cb87978f20222d3abc7d42f1aa65dde5a48dc3169507a635686af0082228420e888d0fee2d24b9f8b4b16262c042d48ad703d25ddcbc78b4f2ca62cf2bc7c2d92c76407c4f88a8923be50467998aeca78f36346cc5169883a4f1a0f4c6af0d5a19cc0f486571fd601047e288a1083a22341508ba5a16a116a0f4c2d911422e945878b1b0082298c1e6841d00de38fc8b4888d148205e4150896103d211725d2c2d9114216a4bbb941114e6223497489bb1a66273456390df06e62e92919c38b0c4248cabbcc74518515dde2d490f8aed329d46fa8ac8aecb4bc480e573f883a22743f9888c9e4f188400d874b20021af40b981691e4d4bbe3a592eeae6b002c00682fa8a8f151c2d2572f89aa2d32b95c2cb03b24ef266cc59b19b15c3e03885c2a5a316ac96848e38fca238a1cbc78b072d331e3258cc6a6433b7c9904e6f85d239ba9d8c0092761509636080229ef705d47bd487190e23eb2a01c3ef280518ee2d5863a91e70b7447952f785ea50921f2c3e525ed22be45794f71dc5082e2b1820a8a831c042a0533791764cda90fc121243d4c061b3972a998f22b466346e38d1e4c0219dc6e306754ec617a93b0a9231b74a4854b9a972420ab78d0b52e1d541e208972e93f30bac4fc4c318c9230c2a54c4512de13dee01d8f7aa8c7160ca83487190e252a2a29c02f28c5500e0159452a2070dcc881505785d6415a051c2fd01451b7e36f9402ae4f1bfcbb256af88225cd2ab9d57320152e9e0178ba6aa5b00bca9655df8b7a577aa50c36b2941510e3549442a7270b649c948f38b5e23cab0ac7f72e4d57ae35295eaabd30b2cb0a55518f8a5542aa0c2ed2a8153fe1b794fea8bb1534a2e53ef8b3e4fba886c35d22194bde17492f6ab9b229c8a54fe58e0e3f92739c8a51ce5449e3819126ab2f14c4acb55a986ce56a2a15c03f28554876298921ca5cf1744973555f87625aba969c16325a54abe23992aea16b0a0c85a50f985b243e471f53bd870e4ef2a74c7b3206950065eb8ebd24d5102e3d5840aa6231bfc3d9872f2b9a1cc27bacb3116962d247ba8aeca10f4b0c73e5085aa6a26ea838c5f3280217e26abd56f162e29bca9c90708dcf5aa455f44d589aa22b43734c418c1217ccaaf85ee8dcf355c26a80f90c963104373885906ee55b2620c4d52ca6135407c8c411bb6303a620cd571882135407c95e9175a3f1413e82810caa31541c4970f210a08a27bac78926213c9631088569c3b20d47c885a09aaf1354a1784d5112a31044478e9b278a355c70e8fc49883354c26a46299e4a2be226ac0f9188231e426a40b9817218a226acc4109aa0dfc1c4956d01f2228442b90871ee945f670490809eeb222cb6f888f27961fdc7ba50879116223c6ce87f31ee9135626a8b4e8a831cbc2a0847c89ab310426a80f910b222dc843917d1c222d44b008b3116962d24a748aecae57076cb58844d04615c8696e81db2dcf08c411682c50401421e62084d501f2384437f92c910822fb40d3800f00be017464484c90bf1310607c8c41210e5b0645c8c70acb719245fd5087969e2c4c07c84d51882421cb60965b06fe2c04b719601166216a46e0932f149e293437889c3125231ec6fe8bceacb72b5cb6080f909aa2c042d48b31157e596c16f8d1d0de2406ab63c1db2d6136d62da8db4a5bb075496e56c181f231041bf926716a15a5e399849d257d421e07c8c19188135862a4872e98832d3c5898aa501f213546208c29117222844d38d61276e2d4456b8b31169654ec8d18aec9ac32a9456b8b0111ab29ac46a8e3e988335845a78b1301f2420c45c8859069a2b5c75d8aa5079a2c046208a6a9ac32d3c26a870b1ac2421ab2dc5a90cfa4cbcaf950879d765a5a6b0d6c109aa03e4450888f1116215c42c8c831ac210741c586252eee0e2c00e8ebb0ffa2a942b584fd08fe2c4cb2d838b069a421c58056c19d76135438597792d2f2b5c5808b3116262d4455f867d20723472b2cc8b7251e0b442768834ac730ab4401560f8c3e583a8b9c6ff0f561cbc398853d22e5583e1c6885eabcf1e1c40455cf8dfe1eac39787310a7a07740ea9436ab9b14f4ab1d6892a8b4a943c150db836e436a9dfc14502ed3a561c6858289ab2d3c74a80f918f213529b1c6050be64ffc44f93be89ab2cf45808e9509aa55149b150839172187c8415545917203e430d954510be55365a8837f07125752aa2c8b90c36217c24395eb083a55ac2c980408dcf0db442c433b8dce) (ReplayFast.packedGroup 6 0x440c5fc80bd0c8a00f49f553d389fe11d49e0532d85e210849e951bfa37e2aa2971ca5313d22cc45a591919c1a2bb2881c5ef0be611dc873cbf90c8940e69d5800ea04f5c2cac24d2f816634ba705d71128913636bd096328817102c5894cd188ba115c5d8c14303212e6622f8413253d26b6705887a8b07334443344919732365a205c843072e102c5d8858305d63eac1ed8491082a5ecc9bc83bc8923160c1bf8843072e0bac1ed831f00c62ec445b8b0116622d44a9d8dd9092230fc1fe89e5217611622c1cbb110860e5c996840b1762354c421839707223634a9a8b0116622a9459e8b5116922d3c3c8886327d2290416a82d713862afc2c19103081e26b27e3c8b72ef1160e2d491190b06273461f90229b1b102c5d88d53100a1d5c6c68b0116622a9459e8b51169e2afc2d482d7236e25ac4e689e5149a44648768dc11ebe332c1948f611af53636421839705e2103c4bf87af25c60dcc1a288b7185215647df8745001e02ac3124bb197620dfc421839705d60f6c18f80630816303c64dcb01167a2d2c5a7879b1b1a37625d8c40b10860e5c64d8bb1114210544479773111a1ab49748fc71b7e2c04ac49535154a2d3c55f82d727d136fe20a88a107c219546b3cf4510e12ec62058c9b2a6a359cac48b3116022d3c9f48bb110c6290451d89f518665ddc557958d168d359e5988b0110860e5c4568fc5175a09f4a7d8c9b16a216a433e8d6707120e2c43883fd2f62293c68186e69acf22b41f0845708be0ff40bc867d1caa5ec264dc40b10860e5ca179615081650bc5988b01169e210c1cb8c9b0b522a9459e8b4b157e0b5c3cd91b710c627344f28a4d1482270c8134c9b96620e44193840f05e20dcc647897f012614b45a885838cfa44644e68d0318f6279c5278eed10c6219c3648dc1199651bc0aa8297130d102e205939508160dfc421839705d60f6c18f8fab03ba3c6c2c188a10e421054ac580ed1935160eb298843072e102c7d581dd06fe0bac1ed831f0b065e9a5d8cdd9137e270c6198a4110c65ddcaed4583acca4ca2248c67d10fa2ec46ec440b90860e5c248932d0922594c421839708162c0459885a9134e1c2c5a78aa516a22d24a9d8abf05ae40e46e08eeb0fc61f9447188f11482270c49490e721e647f2205c7390dfe102cbcd87ab1e6e1cc42c1917313aa5eb424e9481193a010400784131991160e45b873905a259646b3883489232c0442183970b0612444509773082a223444786ad25d23f1c339965316622a945a58b49169e2afc16b90f10f1629ac9f4838b1b7d3f1e1b993a08b071244b2997a68923594c421839709222c0442183972cca5204b2997b50dfe1c2c5988aa516962d4455f8b4f2a760b5c87890392cb629acaa9838b07fa56c417c8583001e2bb47e38e0d0f0e4642bdbc38b0b053f1e2928e471f8e1df2bdac6ff081e0bc41b98fbf229e0d0c00781ad19920f7c87157b3913a3b62bd8c67d2c0221fa054c07901520182ac2c525186e5a24ac293d4af5f1abc92a57ad8f7e3be20dac6ff05d607540da57ab805607745f757a9a5be00c408c89f8a5c30bac96f92e1063e0774a5989f89ac31efc6b04c9b99362162bd3cb4f16962d44b008b311b823ece7d98a4caccb1bfc3da851d2d1258acac28de50c8a0484b3257a585d64b7c970831f03ba020c01857a38e6a01fc39857a18c860f02248c6ff2f2a2f6c35687f52ec2148c4458be909221e12bcad23d24c25e54020579fa0be0952bcec2f10685005e46d88e1002e06fc109579b8e7233babccc17d0d915126a248872af2f0104bbdc4292f295856bbd8bdb2f2a010491ed61505f2048491e5795823e5594bc9c03b0d5e4954bc8c525019d58563fb824f2c2a1c14bc5c5250f095dee35692610a461fd43228d732ef60ee61dc8780ae1735ccbbd565b90fa21e41fe87d71ffd51860f1830ca65b5c2c44e8d9d28c24cb2ac6c3050e2d535689d8a4ca65b2274b85927dab1a223a8c7c61b0e7e217a87cc4d50d361a5c36c8c0f06fe22e434c867321f201045808b1316a22cf45a78abf169616a43cd95f3149e29346818c7b1bea219453583c7031e117c14f8458a1f3135434d86970db21a641bf88b90ce62c04589804116a216a487c953520d11b661bf88b9026e0ba4a5d83430db249f402050f985921b7cb2d845ea08b187c97f4397872e2d32817c2df205d3c9e61f8c7b265a37aa677c6ff231d0e5e79384d50ce60e5c378883710724114552837f16622c045898b4f1b7e2d446778c3f18f646dc6f58863167a11fc3c3872f0e7254dca6a4cef939a293488c95f319de21f26dfd045169e1ab435788a124ce0104b9f841d169622343eb87f7169254d43b3c78b120e067a1cbc4d50ce62c045898ad7154a16a46078b4f21f22d4483487672f162d2cb718b492e0a58041cb4767981e2d3c580837f162616a445b89a725e230a459e874515da337424783c71b7e1d9c5a4506995ae2afc83495f2a1f32c4c35686af1142010487c973f083a2afc5a5888d05be1fdcb9893e89cef270c2e14c0faca639dc60750f99142106c68290f900815e3e16a93f11d753cc61c18f3085eb0bd405f572f83f6532e0ed9326a1f30aac4464f2783d22d32288d0411b62144251fc375299507a6b9781e921f22b5c37886990d2e1a6c339904516022c4c0208b51169e)) (q (ReplayFast.packedGroup 6 0x102e20580910d520c4e89f84d4819f105444740cb945e5a32048c40b0122135433980cb019e527418994c30816033c3048091115a303c8cf956c8627102c06780910625033e065809109aa19cc0678d530a5e173c5a78b51167a2d24a6a95f28b9f033c20588b71e86024426a86ab0d4e0dcc620452f819e3c3404893952ad9033e04880cb09aa19cc06740cb8816024426a86ab0d4e19cca1780cb293a0c4c96d8b9916a2569caf94313a5b63842065c40b0122135435586a70626032c45b8f0d1e8655b41bf8fc318323a2c2f380410a5e20fc177800f0a4a27acb44854b0b9d14be7df8a0b0fde0b24007807d1ee63fac29782a508b907965af879b168d032e189942f03ca024426a86731662563451d8a45186627a4af980ca8627024420583131e1a573c39c917286271bfc42081e5012213543398313198e0dfc66894272a6e438c39483ef2c0d3346205809109aa19cc0f286ff10820c4c6638cd105de3f0c1bf86a710ba179c007852513d658ac250872d17f64b9c1924cd186fe342ca1394c52a6d331eae99783203a5b24af993ad15950c4ea1782d50dfe024426a867308160e247d487410c1a007cac59515058a08bc11882a3055606dc3bf8787169e5a844328a411476258461995f3161629d4557806f06250796a17840b0122135435586a706e607945cc88b71e8631060208c218592105c6684b998082105c3fc8fe7001e1c1481345ed805a00ac3ea41e586e6102c04884d50d561a9c37f8841229e0bcc0f294270082003c20b852513d617b45cc41e583ca102c37f884105e65b8c1b9809109aa217485285e90a7a545420b8b9986920a8c18bc2ab0f0907962058373012213547d485e929dd02462058b990d561a9c3398091062e0794620949d1842530a64ed6ff10c530863048e112c7e5edc39f8f1d10ae0be40908041089257925ccc40b0122182418b8c41220617bc2f9838b246602c426284c31b9e0104335800f0822092c17b83bd10b6210422681af226d024620581e5062e024433980cf116e3d0c3558b4f2a2a0b245cc929f2c4a153475a4b9988221f5c1538b99078e2ee41e04b9996a211ee71a8878819f2d44971970481232e6445b81e5081631046b9831701223d0c64e9611019e0bdc42081a91f562c0459e8a89157e2a9457690dd14d5033e45b8f43001e11ec42080cf0826104461040cf801e22dc067929f017a41c42fc8645098e557cb054c9d881622dc7a1873910b2331c21c8413082208e402086711a92580a5ccc1e51ae60c5c0488f752c7e498c5cc8701001e04843898645082214fc12a948119392e66b1f884105d6077c3989427175d0c5e20581e517320c5c61bc6090bde17cc26284c32246003cadf95f90822487a5ccc1e508162e6461b923f1f0e448c0074f878d561a9c8e395f8986f102c8ce91231f8a1ebcb04800e973307942058b99062f19cc35386ab062d2e665cc81e5224630da79bc4112a292e6620581e52c7e3cdcb328cfd05f23f1435586a7238e102c0f2963f1e6e599467e82f91f8a1aac35394810082093c32083c083cb0244620840b115a50bcb2988711e865844209841103ca1824add93e883cb354cb298f868123102c1c48b9901220f6c78d95411e123c347ba93d5186d02462058b990712310478481e50d4e1aac78693d51eea3ea43a0963f0c1a17a42f3801f2dce0764b78800f05f2048402095e500c20f7c04856f1aa2a1044a8a8541058a1284117948100620a8c08c83c0abb70d4470753d588161aac353867317320c5e89183169e1b0e2445b8f0c862f0104208824f2bf2003c3828525172e1e143c387d716a238cc5a741e588160e247848b99188207949ea8f75116e0b443a38316a7ab102c1c48f091732320c7d487412c7e183400f8cc70822110480ac201045d331e205963f1ae61c4c06780bd20e217e4322800f023211ec23886710a9a1cba067c03d0076047c06782550a7e47b20f2c40b173231041c48f091ae6448c6639015003e30dc3a381e4986f102c9ea8c412e1630dc007919dabf2048420984111912010261bc47b186d405620591231732320c67e88b705f259947e2c671023240543224cc78816448c5cc838918821834b888fa90be64f54056800f08f65c2c61b4b99871222b47e283e11e862eb4b7882cb173131062078cc710e20bc41b9840b213a0074bce87f91cf24b0c0d7800f03f63efc23a8479053a0a8c1de83c5078e3c5422e88b71eea2cc43048c4109f619cc2bd8b4f233a219a663c40b06e6323c05d840f0ff20bc484e95db265a088c020800f0a3e131c3228119198e19c42a285490a9a15e44f5866b116e0b443a38834858f0b1cba8c1f7045d573e39c86ff0f56573c42087310c120c544ed57118e8e4e2ab2cc49d214958fe38193aaabcb58fc1e150398be617bc05684c3258640e291fc7050a4a54543f7923e88f711ec23c95e4a1bb0b5c86e56158176010278ec00f017a3c72af2d5e50c89448e17b912283cb0794b7355db86ee4cb4a8a54498052265424a51038bde17cc88184c52891439e2f785f309c6439a79bc6ff2f361eac29e8f372df6545432255b18a0213fc2a185a4ab4f293463d958daea22d3aac5c74107065c82ac2cb2f166a2ba48ef8b32a9f70ddc783544997f24fae9f586449eeb2c04a9a95a7167a58047ba53e98be6) (ReplayFast.packedGroup 6 0xa840458e5b10ae185479e85cb0e65022e950808a80bf45a402086ad279101664208e4711420bec02f8dbf00b21ab4445864f179501664508e4705f6210402f8dbf0ca20164732800b1dfa4e0402093eb083a1a644468c0f0fae0a8472d88570c2a3cf42e590a49cb7396ca1387cb00fd396e2e9929f1cb536fe8b48041190f1ab464342fb9c8e0bec356800f0a3e44fc9f142fb9c8e4e044508dbf05f645a40204dbf9c8e2284501841b06e61aa44468fbd2d550bee723938105f60e249378041181f0e24450841d181e0b14447845d02863faa17dc8411dfa391c4508041083a003c243888f111a1aa43eb8f1d099a3c8c63882fb1b7e3cf425190a49e7b2d2c59e958915122bb45a48b31154a1624730902510113c8e3a8863f20b53c769c0849b0c2a1c84a674efd9c8e22846ce973f0081393620d83732061391e45086af258938e64558856996732cc5054e358c8a04fc0914e13916e30a26e7c03b001e0be46a44d8d84e209526a4d79f078925a64b48b0499c3123c5728d9914bd334612487b10efd332657887d915dd30de87a8b4698630484ba38e4c974f579490f4b99891e2b9251ccae515d22bc46e18aee9403365c54e49a795460b5c55e497f96162bdc5578a9314ea311c5a349698fb22c0a3e8d11716750cf6379833c86271954a3f8bad0cae1ee41248d8c83d307a4205869906251616b2e85c289ab159c377438d8e960e3497c420586ee4cb20f4c40b03d21a5430284d50c9622e47a1813721ce30dc88141e98816210c102858503d22a9445c837f231e43e22c2c40b040a16143e890bc8b0b102c45c82050c36467c2c282eb1f560f6c1bf96af296a463c22f831f26f2063ca5983c28b0b102c45c82050c361614209841100821a5c2c9960491ab0a6c1de45858816081430d88b9233e21c446a85852b1225a22c2c40b1172081430d919f10e216144bf86970082093c4d3878712d32a9442d838b12d1269e25a8cc91c2525fe20582050c3622e48cf8871154a1c4c324948112fe3c7c007885b1c8e0e2c3c3896996022d3c58993c714d5235620582050fa3186c45c91008ddb059c37746d985d64b7c95587d08bcf0b5c80d45858d36179a25ac2f919c108162058843040a12d40f48aa5272a43e225ac40b040a22d425a82eb1f560f6c1bf831f0b0a103c36c88d5003e52cc1e193790e8e1bb246ad08312d21d1c01046d9aa3e3eaa2c2c3db170a11640c794b2896b081420584b50826103c208858509a6008471a4585881622d439c804119a235247c844b5840a12d436c840b09a600fc01d88d50b091b66164840b116a1ce466b9625031a1f347a88856896b081420592cf116a12d43eb89a709a600846e78b4f17324fd436c80410fda30c4409881b0c9252044288457031a0d340188e39174e08cc580953514722804b068764974f5c545d34c31840a102c96784b5116a4fd436c804119a23e4485a8c3110ad38e6b968b3e934f102c45a89a70e72420c00f86ed22e6200c6688cd71f22520479e87cc896b081420588b5096a134c0108dcf1c6b16145ccd4b90d362e626e7c2f106e641946478343250e4f42269c8b50e8e134cb07801e896b102c45a89a70e72420c00f86ed0cd61674a408d49105a12d416789d503be0bdc1de4d498f82447225ac7391d9612d43984cd1859e4472376c8b507121bb49474a3994722bb2663cf2310f92ed694383c4947327d4aae8b3c8b0b161458046d9807a179c401466b905620cc13e911c896b11d425642058816210c10281e909aa1a5c34d8aa50db243e4205884303d22a941bf88b909aa1a6c34b86732ca62ed400f93af2b162c0451c8b512c024fd45a7866b198e0ac4bbe83fd096a2202663cb512c022d2c8f98a51142e5cca335cb512c0219ac0fe83c707da095c66382b1055e0ff44408a4d18f638e2663cb512c022d2cb988efc94731bfc6638a3919a20a7cac0845f031a438a668c6ff08b2115c0c682a10536438c3bf4a39885e200451c8456998f1bfc5fd83ed0a3a1ed4a1b42058816081434b869b11721b5c324911d008231061609624981f0e24b364bb5a1060e2c0c7861f25fe1d040104b998716063c8224a2f8282117a4b4c8b907164a62488c6ff0492438c3c148278c3e45943a888568b0b4fb459e44b5949e340c58985a90dcd0816205864b117212d41028b012b1254d45a88b4f162616a4324948110c64f9c51d82d518664c741fe8f45077a1d449bc8b3d21063eac9f642078716063c30f80fa840b12d420588b90c96320c0108649104e0ff42079787040a0dfc9d792e0840b2d3c5a882052c02081c2c248278816447432686491172320c010864b096a1c4c4138a2f2f0e5bac1024585aade218c72795df160508165a7820516a258045a58aed0f4216140cf4205969e2d4455f8b1316022d2c5448aa515da29ac5a4978905ae01bc04e80130f16081451180d312d20f541e9891103da2e7c4f5cc331dd512d6205864b13d62d3c324911d29025c5c5cc8413082201045da870709692ed61fe96692eba1e1c3eb914d16a12e6688e97171e3e12d2510c2d7272127ae20596650dfe193488e90e3049259a4a8d482783ba2ed225ac00f0e0a149432484b5144227ac41384cc945f58fca278e788fdf1ccc140872e8bcf173c08f87132aca003a2e7c03b007a5e42297c38d1f51))) (q (q (ReplayFast.packedGroup 6 0x1ee7c480591f1e194447a807b169923d6178842510821c4c961407b9f123e3c0a684a91e46174c47a9035024201ec32293d70ada13e427d8743003923d60a68f8f09523c8c2e980631f1223d46188f750f0e597ca0f835305ae4b0c39a81b718a13dd67c48c311f1e053425488f528d658fc00787010fde1d0c5bc900c9e473e247c7814d09521944a35865300b2185c79190351ee93c8e0a685fd0c2e00247915035829a12a496193ab17013dd675294f10ffa4f1496181910fde1d0c1c78f749f3710a408f905e9f133e240a68f8f095251ac32786511f36077481a95ef258540d60ee90c70e693e6e7cd90258ca258b27cdc6410c9e51ac0a68f8f095210548f68d0d04e609dc41f8734879b0f3456b4f8f859a3e2602c8b4c9df73e6c5f8921c9b7f11fc6df8d2690d721ac5a74e3593fe31ecac487632d1640926dfd58913e631ec4319570859b194416641b3836621026cec5350d8934a65ab86f3168934863a792d693db112422792fe8db310743fb8890829b01645a6864702991686870803f0a4638d4007878112fa02049529546829b1b640a687eb1a52224c20f814d0b4222946ce45a1829a016452380410db21fac6948893053e194c3278f730b41169e0ee90cc829b27b48e3814d1a5203e43288a2516962d3ca35864f0b9639b47c48b3c829b21145188a17145631ec36c8d29233a27b48e385a711ea01040a680f915da2cc45a58ad7162616248d491a12e9636fc37f8e970fae412c404880f1a422a243d084bb056a2e7a6dfc41f1125319637f87ee97d31fd42918be91b7d27b68ce8d290db2471c07c865113da3e3c3eb87f500822bb45988b4b15ae2d3c1e690350b123bec05d87870f36319459e921fa64a338c39749ed8db234a48e386510b4e3e3c3eb84cd01f22bb45988b4b15ae2d3c1e690350b123bec3cd8b3d0dfe3f644f694de9f1f471c3288d2901f21b64baf90348b4f34a436c85231c6a193c26585a71f1d40d65a58aa515ae2d3c1e68abf18c20d4c72581b70f0e1e6c81a8b3ca38f467436c8651238e1fd4bcb51c79a523a928cecd290db245ce3fb8fc5883a224a694c059169a016434c86af0d5a3f145238d28a29f226c82a4fc58d3219cc7e25135a47a2eea36cc6470db142f685e8b4a8db3016436c8b4c9f13077435c87ef0e0257bc0074af385963e2236cd1350c9e2fec32886d915e603e4a35914f1ce622941678e1d0f0e0a04af791730fe2010420f93a708ad45ce45288331db656bc2b293e2a29f2d3c6bf87872b120774af792c30e6137b62bd8deca26b194436c8af301f2193ca359135114a0b3c5a78e3d1c3944d6328962d0db30164328864f28d62bcc20a83dd229e44d436c82eb2a5a0ef42e88273270e1d5442287372e7544d6579946b0c9e453c32884150e260f745a791352ebe0bc47ef93f728761ff412286430aea003c82d974ea29f105489bc8a5111d44d655f8b4f154a0d4ca6b8848a22f5ce45a442cdab120b320e9c70303a61cc27e2caed166238a45a54af395e6016452386990d5a1abc6944f87810e0c92694c0410fe622941648eda95e7016435486990d5a13343398af328d6193c328863f20b62d347c38fc5169a34a435c8bfb03ba4406710800e9a5334a4b0e4f878c8251ac3568f8717b65cf27c3c6a90d5a1334579863f20b61abc7c38040a1f30e04a2d50f5969242f65528b4f06a65a721e6caa5079a2d3a830cb4b2e62392a579c6990ce601643288af2a08b2d14556919b1521409e08e93eaa04b2d745ab90411689406e5158a3113fe285cac787630de62d045758dbb165d2bceac4901b15e62cdc5ad913516c1406e4228a2b18f6218c7e2cb5d167238a457a4f3d81023cf27c3c4272e36003a7bac3dd058211527a8cb5516862d845478f750de6363c7a88a409ceb061473a45a18b4220ba7bacb5516861e445b04f5193ea32bc38b900d03862aaa294d4410a524fac01693dc9e7b0bac9a183e304e60f0a791c00b05f2048492a80c30b9a018278ed0612b613bf62e98a1d00f659ca72dc2d915ad391e41f847c8a5f18642974dbf8d5a1fd429196810c8a1c14abd4c87a24636fc91e8c8700821c143fa96809b7f00f4bc94c87a47a5ebc00780410242321a60ec6ff1f61303e15080409797003c5cac07b0ba52dae52289e92321254e04383852cf618641c28b6b00fe2172384c641143a173441f87052b0d12d63838a1c890f1fd45ed42fb85025a8a045c61922c9017e30a919e80b3194445080590d5a44fc6a2888f111603e41fe857118e219140818b4f1d762b5c4a98aa480b3017c02c883f0ca2191c77e8e4727022284020841d22d2223c44694770e1219cc35487d725d20a8425a82f727e2022a17bc73f1839022e0618b4f0116215c5a585cd00c23c5422d83c716922cc4576878b0b123bea045cad7169e396c04095f480bf391c450805f0d5a44fc045405f80be016432886471dfa391c9c088a100821074607888f111a007435487d705424c8c17d800f0e060bdc30a95b126b6396a17bc75105ed0bee02c88a12702391c77e805f0082107444786a9264622343eb8647181e19443808f1d1e460bde6388f3c80bf2e5402cce471142210402c800905ee017c02086ad0117222c2b893e280bf2284723805900be210432881a705da002477e9381083a121c4468c0f0fae) (ReplayFast.packedGroup 6 0x53ca6e8a1d0b522d3c5d28b49104a211261ccf9f277920965158c7b1662219c2d48abf15ae0f3478e88251df92e96a9a8845145626ec5d28ac105be2b625d2cc7b1376363cbbf482585a20dec61c92dd04011c4e003814d082a1c4c89b88248e2701640a6800716021054389814f169e2e9489b841500b238d41ed82eb170a0ef408c8f5b2e9d38d65a98ac315520d4c71a4f5ba65607540ee82549e7b28ac793cc7b222d3c7616f88491ba628ac51486f90df631ec5c58d0110ce218c8d486af079e1e5c2af4ecd90924c4c5154e358b5221247018a2b18f6393cb21886315860b5c87e80710f2e1e646e988e50df247f25ddc3531775157e47288e1118e157c04f89e09aa301e42a84c59891e2cf25d2cba5000f01640a68c591ca214441cb80071aa60966a9a82591a4d001e5898059029e053462c889b100a5dcc2888397108a01042a78a291a0228ac3178b011662001c56b45119136033a003c9ff13e62d242d48b3d210a36a48ef82e705ca12244618007118e26644d984bd0a22465c3ee867f11e1353e13982549a43076c1c0831c97770b5c6e946ad8f1e0adc405455f91da22fc04f855e8d53354456c4541891e34b2294c48b173d053e02c81e9029d0ffe0058d4e829f2d340a69173029a39cc0a6803f0d52016435683ff177600ec9ed8fc501f21f5c9e292e905423b34a6c92f727c614147558529029e1504a9a9589108a406c5158d211dbe38d2294c03f0a5202a4007454180b24f6c0a785ef0c5a13f400e836f18621502766cb4b0d520ffc0a68ecd1f8a0a8401f803b25d203e45a78d47157e43d47368a41167a32bc61c88491dfb0d5c5444ecd95be2b646c08ada977739cc41243ff829a0ffcbb786a917760534710c89b2dbd354656591df15a92eee3568b12904b2c5458b884518fa2eea354c4270d5248f43568b131e2e1fcc4124d4f8986512a356cb4d029a39cc02c814d0d5a353c5808d5101f23882763cf271a4d38865a788250dfe3c9c5159524904b20946a34d51829a39cc35696629a9f05342138d4f0fe6224a6a7c6ad247a53726a3cb4b1f022d3a5f4cbef03b200c2357c67f242d1ab662c8a1d0d525dbc2d485d500b20e5c4228a2b029a2b5c72896908d530534213889b111d0ffe3f98a47112e0ffc14f8d5110590ffe3f988971121053e23b93e2829b1abc356804100b207a40a687f7247a1aa402c976f072e053c92b8d4716362c5c4228e6d14562c4463d86ff1cfa4cfa0a7c14d247a1aa402c83972ede10743fb82870ce6351c5878acf16362adc0a78be9162d053e16f88451cda28ac5198caf162231ec4bd89e91dda1bfc43191a10d8a1b243c38ff90efe0ffc0a78233074d351e50e814d247a1aa402c83972ede19cc5988287169e2114064ca2b145228cc6578c3f1a0227a47768dd9232e437c36286c90aa603225f4c8a50592291c41688330f0e15ec5f44bdd8f664514a74414d80b207a45a686a916261074339814d1aa61fcc45282c9148e3d3c41688330f0e15ec643834d17ba2122643c45708ba52045fd828302860fea5eecb4f17ba2cc25f4c84517bb28ac5198c7b13d2219436683c7214105360a694dc974b2d244228a2b18f6393c5a74259a8ea2b6a0a6c673143a21145148d0121be16a45158093174a053462c953504b12e9644d841d0d5e1ab4b9b92e905420d246a7865729522e920a6c41d029903260a880c921552eee7278b1a943b0164580470996662cbc5508e61150916865788d95168113962728b04829b2eb43208bdc823b561457e40eb95fa3764587406188b603ac22b4059823a01844528e7300b20534523946b059e351c763456da53e116a10ec56d0c8907e62148892823b018435686af00821fcc4528ecc816f0a8c1de40a9885607e4179834a80f70dd400d82c680c3191c03d814d043a12a42528bbb143a2fa417780810ca2321c07c8e211dfa168401e811d015201842e580b71e3a1c2400e45a180821fd42d0946a9dfb01ec50e91729c4338843ea4be9843a2eec03d814d093656e250ecbbb00f61ab43578a1d05de020402087f717d1388614182811c412fa6a35863f05f6401250ec07b029a087424d8a1d001d2eee0a6821d095201ec3288059190e5a4a50ec6af0d5a1c1c02087f714391c2604082cd85de5d5210ec07b043a1944a358059059a03e46329670859b194403d923d059912d601e852327c50b3603d8be92f2d087603d82cd0c7e0874a3586530dfe5c9c87190cd0fee551210ecefd00b21ab432785a50c7e51ac35786a900f6053494f8bbb0fee090cb4d8a1d216a20fc9918d211e463f6c25a84f9083a087225ac7f7096a1c2277ec07b029a185c5dd87f7143a1c1c77e4f2383ee4d726dfc74329312b765a78aa523b62b5a47acadd282e2962166d13500f7191c02c8b4d029a01ec25486511b7d01ee47a807b1f120b3407c86b928d607743f787370e0242d48804c3183b208a247ac05911ea2d322b6c56d08ee4faa47ac07b20490f8ea78816d11250afe1c38fa480f73e2403d82bf1eb60baca3583e31f3623d481a80409703075496a42bf80f6053415f849b094a51ac2e89674857f01eca35864f057e2e040908f3c857f0bac1f18245057d2e0603d82eb28d60f8c47a8f9b0c9e01647c4814d285201045c0800f08f23a942b58d2103ae4e1a47ac4272c5d)) (q (ReplayFast.packedGroup 6 0x2bc05582e91e223e5c031808301b238ec6fc901b1fb611fc5808b4d1eea34b280dc5930b32010420b90349fb7006c7cf843f059a0ba4788874b0126431c27d4e3b87e2150c1d195bf03ae087c0188455093252ec2608fa09bf33e5c06c808300c60b341748f11015610fc3a590cd0e921d0c7cf8093070e006c6fc8e3b083615ec111800f264240d424c84c109f53e5e16682e91e2210fc3a590cd0e921d0c7cf8093070e006c7c595a902f2063c4e54f119f3e021c2e985492ea90b367cf8f1126d6021c0c285d3018a15241664f11887e1d2c86687490e863e7c049838700363e5c97f80c502f2063c06c82ef1a7e272e78e89cb15f22c1c9b68afa93973c747888b29163219d44e592689e2321145158a2918f634047ed901b1e2239ec58d4f11908a28cc4f48a2b187e488c25b8deb1e221b3a6fccb01169a2c4c8048df8a19b001c0224f97887e1d2c7cf8093070e006c0c28f8b01063e5c863c4b7217b2c045a6922316253e5e0b890351f2e56fc850c49920953e5e0b890350e863e5c825c54509f538ee78e8e3b108a28ac5148c3f1a023e6c57c926915f53e6e7ba85c29c772ca458c92691c76379a7cbc00d1ab13dd62d585a916193c7659b8b35167239b45974d318b32356427d4543839a0bb41f89522887f3e7c1c3801b087e00f405880af030a5c849b58543001a4f0a2a1cf9f070e10fc0c28f8b010602c4057801b007a4becb7381d70a8a00c221fcf9f01260e1c00d8d311f16150c0c78189187a3c7402084c5200213042ba85671eea140c00480ab2dce08040eb822f0062114c21f84a511223e6a78ecf9f0a860e1c00d82c5277a08bc0e681f71e3a02b44804d319f3e0e1c00d808700f2020c06c8d312b7e3e5c27f84c10986010406282c52ea134c600681cd25ba34c40208f75098a4f027cbd5bf09322fec01882cb1f2d40d65fd9749006140962c884fca0372c9c59a9269162d3f6e5908b2f24d22c427cfcf9f070e188406f860b01c6006c7d28fdb2036226c8029670a037116420f841b018a0bbc18f5005914a33da7edcf9f000e182c30e862101260f1c1f89525145628a463d8d0110ce2c6c59c926916553f161c3801b277a08b4162963504020bb41904fa58aa21d0cb904f9f8c16185c30e862101263e6e5898b0116622d344228a291a0244645a84f979f1e08bc22a834104013e3e01f803b058a08bc66284548a870e1c00d8f8b0a0213fc0c485431f132feca7180309e3b080401f803b1e3909662888b3d169a375c12c4f75801e03147adc1cd03ea08b278ec4cf1e2f002c0624ef186be0b749d14ecd8ad615dc3774ec786fe3fd2762c089070a18648c14ea58b562cb2744c3f1115a21ca733c8731c6b197c8544e218b7a07a24b2c69f26c522162d889649107220c44281769c17001c3c281b112fa50cc01f803b2919371e37f90e30e6a07740ea8ef1286d2f96328865b15a219e45694b639a4a293c5a896012d7d2d5606d85f082a7054c0a88330944b2d345f28699800e2d42288cb592db62d52091cb0b297a2d1a02ccdd70de6371c5b1400780b207a409180070d3214449e48a24991309f4141845a944b048c2888a24944f07743984a25800e45a46c04775adc62cf2335c7f72ee9048e5a680070d32289c6448a2502465114445412396922c4c64480070d32289c51280f90cd628943ba8c89000e1a64ba280f90c92218402c8b0115ae2afc5a585a905be42f476692b1069a0d5c1ac8b3d151229ac96e961b00f2020c091800e944b28940038d81abd60102644ca27191119ae2cb87f10cd532260038699019d2f6e212888e944f2d2400388a3169636043ba4a258a22001c34c8825883a223a3bacb4f0c96001a288c8a7000d12d60c2972887731fccb9b400780b207a40034313944e2b320fccba10ee9053e58284e5033d05361a88582800f001c5a64117823e4faa003c14d029e001c1dc944503f20164288882519121bfc25a8117062520961dc81f9029a001c0a7944511162294a6e4511829a001c0a783b9288a222c45281f92cc50ee60a7814d077207e40a78007082a3c5c3f894dc83f35dbc0a78007029a2f5c710814d0a21053e0a6800703f2053c0208bdb2ef6209451294e52886149400786b9245130b623f85c8944b001c0a6814f008207e45ed977b104a30b451286ff098653ac9144c2daef601640588add185a4b24264482583f22f6c0a6814f0082107c4124a2580b218b45124bdbaede07e25d2cb4b1cce2cf256ec0b123f50e5e8978aa483f30534003814f00820e5c0fc4a1d95b62b547368ade872f05c40b6821d185907e678b888f114a1ff2003c05903f2001c1cb45cf987e257ca3085c0800f001c50e92610836053400381f90b9e28743fa814f11164984220843d01f2148c5d286ff2ec23e5c3c28787254a3714a19822925ba402c56e4ba5800e173c50e814d0fea222c4529662943b2c4c02c814d000e07e42e78a1d160203e437f8ec7169d28760a78ec5000e173c0a68825acc61c4e452969e8b9f5dbc00341f9800e05340fc83b98fea3a920fccbdb03f10c4ea89867083f307e4bca800683f3001c0a7814d03f21fd45ed80410b9e047cab28e0b001e21bc744831283f305340a781f91126222c02085230c8a21b41dc4007969a1c4c0a68d45114a001ca6e47139626053438980f9000e) (ReplayFast.packedGroup 6 0x11610a83ff071a018430586170c3a18840558387003608bc9de81b703b6075c0e6803103e656a469f8f2b012220fc175818509620aac1518045201214fc3c28b4b0a222cf43c4805883e70e349de81d7006207341c3801b045e08541f8806100f203b46db8f8f03e614ea21fc47d110d0ffe1c680610c2e18743a48d53196a4b042a28668842b0184310860b0c3a02ac1c3801b07fe018c7d28f2b02f2085417785f70d6e0b44a0c843f063d1ade00d838707fe018c7d280610c4259c210ac0ab070e0ffc0318f2b02f2006c7d280610c42182c30e82150bef1d248668f1d0bee211451989e90d6e1af658d8d1f16551ade3649051164619d47368b168bef3c745ad8b2916c22d0c58c879b0cea427c431421581560e1c1ff80631e5606141c68f8900363f140e68215045e0b142ecc00f0a77126429d8040842b02ac1c383ff00c63cac0c2838d1f12006c0078499042a331429dc4c12049085603086210c3a02ac1c383ff00c63cac0c28fc5042a10fc258838d1f12319c22b8091117a0aac2cd854d105d12c6030860b0c3a02ac6698091007e0aac15480ad112510fe1ff80631f8a085405583871e560e347c4801b1f4a01843108435089e319c04882ab1e9e59c21ffc0610c16185c3108b01169a2c4c42285a91b1107ce10a81f304010e3605583870106062479541f3883239d2048c387003630e411740618156006c1c380fd00f20e3415f818507fe07cc258806102f2021c031853b1a8602442ec874b087d176605582bf00360e1c07e80790a76021c030838d07fe06140f984b10082475403192fb2dce5c840eb80310b36326c5894091800e024486693d925f512c648085f087ff0e3405585f700360e1c05580fd010e14ec6a183ff000e024486684b1059600c42c885490a0512c6055801b1a860e1c07e8087000e024486680790a7608bc9de81a3001e076c0eb84c127a653cc01843ff807e02ac15f8185070e006c1ff874b29f63ccc4f684532a8240521ffc06101560afc0bc801b070e03f403c808700c6350c21f84b107fe5c8496182e921f112c61c3801b05a2165411793bd0a02068c260800e887f1d0c3a483ff93963c741ff8845145628a46618c3f1a023e6c57c8afb0bb24a0a1ffcb0716522c647cd867513810e36055801b070e03f40438063071a40042b985690e96433427d847f169a2c0469685ab16450e3605582bf030a006c1c380fd00f2350c05681f31202006c05582bf030a350c1c641f3839a07cc020438d8bea02b2030c0ab057e061400d838701fa01e4043853b1a86150c0078061050a428401881d705964ef4737874b0962433405683ff0d750a1626184c1015b1adc00386bc80c3006c1c380ab01fa01e4043853b0a86003c1f882bf030a350c05684c100820b148ea804500c250641548d36808b001c0488bad008a095e0eb96e680c302ac00d838701fa01e4043853b0a86003c15f8185098201048ea82c509860fc46a18061083a3314221841120123a041c682271ede06dc12c40618156006c1c380fd00f2021c29d8543001e11e4030831b1081018600d8387015603f403c80870a76150c00784c31a860afc0c284c100820b141f88061115a226c80492d31922475423c8477277a548c113874305aa0aac15187850a222cf45808f7525622d32056c01b070e02ac07e8079010e14ec2a1800f07e2350c2f890a10062075caf49523107e0b2ca3893bd04020a8c3a482850036080415582a3007e51342a38e1b277a1d0c3a5951c81573e7c05594c9015a02cc058853b04ae150c00784c328963e7c21f874b219a02aca64853b04ae02b42a1800f09860ffc1f880b10166006c25880410d760b1445995dc896300fc2b4820109f657a424c803087ff0fc444d85ef10e61a7c166c54d0cd1095e12b83ff015602c4056843f0e9643347cf853b024a02cc1c3801b09621b2c16282a9044e57a40e68031001e126428d84c3059a11f2365c041085e13141ed82eb078609241288031001e12647d044b1883a010426286ca87ff095c7cf843f0e9602ac3a180b1015a1d241c3801b0f960ffcb3f84b08d971ac42f743ff9f3e14ec05580b3299210fc3a590cd0e86006c00684c3059a0ffc27d849917f600c40eb95e92a02080229dc387010611d60c48f8a87ff564423e853b0aca14aa166c0ab098602c4059843f0e9643347cf801b107e11d41ff84fb0ad20104662841d2bd21aec2cc84b284af10fc3a580ab01661d0c05880ad219a1d247cf838700360b34258800d098613ec2bd8a1d005a00bc2cc85910a760494020847d058a1c141ff8b852b12095c33986cb23ba1152365c83f0de205e406c94e7063e06dc10b83c7055e1f5c36589f318f61c5c4338b448d97279450988090d962cd250ecf9f070e28747c581891f1128761c3808301b240d2258d2bf001e07340f98041098a13ec2c88bfb06390b3605580b1016602b41c3801b059a03640c484b100823e2424c800f039a07ca258c03f0962003424c82012bd200c2258d2bf28d10b3605594c9087e1d0c258847f0e9602c486687491f3e0e1c00d8f8b00c6020c81a8499257e56fc0c981cd03e601041668b01169a34c445e8459108a0f6c6968a1d1a4a28a441b85ab0b5a29045958b2729da46ba166c6b1296e0c741e396632e0502ae21f874b219a3e7c1c3801b059a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x184430f884f1dc619841fb8be11ee94c4e3438b228f3f1e7c31b4f099e12007a673cb4b15da339c59e4bbd977a463297cca6b21e22c4a97bcef310e52efe5508b0f177e299a2c2c58515493d160f4866703f22c041c483e11f5a22b42a68f450cd20ff420a814508be0b445988b23154a2d445a5867910fa293c52989c313d24224706941114d5359ea4088ad1acd4b9e33c8e32a5c3194c0f452cb877e4b2c09f8030a5bf07a45808df116454b6e16b95daa5ab1a0c8d64ccf999e218a969c2e906da4a4401d817103f63412968d4ab08b94946b268190a37316ac90585c1237201b40339250a59b0944b23515fa2be218a964cabb1f9a2b4a6dfc4a91b7d4b1e24d84f8991b1cc439781dd19194b0e53a87d914d94aae14081e0a54355845af529d90c62d9294dc67915f94a665a38b2f0cf22c82947c41307791f56016802b07de020ca8187d4a507087c22f526f94ea0d645644ead82ea3ab2930c8ad18e149565908b251bae2c9a91fc37b1fea2fec2ec523d907e001c44d852b1fba222a914cb1b163a2b3c58b89211619488e091952ea42f5204209845aa3fb063c30e82bea3f71a1c59551e18bf617ba8eeca6315022b9457c8c471621476e4508c28a38f09c4169519d959e0b7c55b518986d642728c1ca29186628ac4c69316a2e719e47af91350af9458e451869f112145166198b8b1f9a175c84042b38566420270dc61d0036386a60dd26d183649d2831c1bd00024a5c186813520c544de4c08a3a8ebb1d7431a513590f20a5c43e511986fa0fc422c4c93870e324a880c74124cd43ee3a18cdaa1f316240cf50f5abd6227c8b480410d464f22870c41510e1431e7cf8c7084b3478412c50a186fe22e442f50998dfe1ecc39785492131427e3028e38a11b0dfc6245057891e297a0fcc8ad03f14146017802b0cd140961b6831ea02b1c0442041f9a02a07e480dc65103d140561f388730a9a27e41758009202a3dbc018905700ae514a80ac02b02924a6a0fcc3e710e615344fc82eb253a09dc772803103f205240d2929a9fb715344394fc585d60f9ca4292ec9f774004ad84fa5986626049104ce79c1a339c6f749f985d60f9c4398c1f190a1f2409f8ba103aa27e27cfc89506fe3a241f887211f4a3e7c4de861b0ea13e961f88e8906fe22549be8fa1990a1ca4a434f9f9f3e116444781451fd53e7e20f841d253e117c13e82d29f3b22847cbd16927964b1c0204f7587ee21ca799caeb0f122bba795c79710c53c76188830d026a09b44c24f119b3a1702780cc672039399e44c8e669dff1ecc37f91889df316c434492169d0330fc87d89ba89d713ac12c446b8b621a1c31a85db08d6144a737c8e310f621e4203868111d938ee2d5826e9c37167c3a485009bf30b443a48efe9b6f24644a780d50bbe05e433985a29b1349d4343908c9a870dcc698c41b0691349630a83fe99f716647dd4ce38b3e13ea661c8b11f3932ce2d986f9137532c62a485d29937052c3374c9185d2516a627ce891de60b323c7c78f234930e69688878968722b45a14b9587e21ef49164a058a920c8c5d085d10cd1241603180870f53170c585463b9172186c8cf4339a16a052c38287350a9211cc19c8030842f128c85a8734842b0dec8b1404998f630fc2d5886710c6170413681350a7223844658029120a2654502863b009201cc1818215042e26ea024c00300924cea31dcc3f0b56170429c898d091e120c3d4821500e6012402389bb0eba18ea10acc3f0b8214e48798215117d2ae633e86751592001c55c4b5b8ba612ac3364b439d8a254ca7085490cd92876015866c80ab282c02a8cb294272c3c2d48afc93db19f46658c1b232d1b0e3618007138327047ba8af893972bd42478b44811b052404649c19eea3c0249ec51519c600f4a1e49018ac2099a3cfc12f28dd1b2e55d867915711ade33c8e0c80bf22b402f45f78b121e2440445d9acee00c22a1cad31596383456d45158bfe150a02fc5ff00be23f442d808b0e820e0c1bb85110a2a150e49e8bf48a2b145429dc03d02e6338ca4d4515817a002c33184ae8a23174ca67805500162fd4b6e85f489ef18645ca44f18f3a1e7a275c7bb1dc512c60ee803087ff22dc65843e989d600821d1c353071b0b5c96643179156096643983e91dc5085e8b586f90f5108566ba82db0f5207ce37d89ba81e730dc08940ab9b8a0c5a03cc17301590186466899d0b52437c2ed8ea3000612f202cc031190a3be2022c38d00c2182c30b861d0c4202ac1c3801b042a0fc41ff80450e8613c427b84e900b23e24018807901da075caf48543206a5ac4bc0405987e20e1c02c8d3f2eae0bbc007853f1c8d016686683f1070e01e40768543001e016416291d508aa0aa415682a5082210741139009036e0964382944c80b301e42a1800f01da43341f8838700b203cc0f9831d107e33ea0f9d0cd0962402401e8801005e06dc10f8455082609643dc851b294d03ce03c8543001e03b41f883870082145472380f3043e11541fe804100c60fc41c3821f08be226c35a90090af22c043eb8f750b8626fc61f8c33145621fcb2740598746085c6274045842a0e340308617070e006c02282cb058a00c402c80790a86003c2a28e0103e62102258c89b083e11620f9c2e906365b9a02cc3f101560e1c00d8d3f1e565d5c17781850bb1) (ReplayFast.packedGroup 6 0x9fc3eb881310363a247d6887321163b043f69535067a437481883fd086a22048ab8a4f00c639da86ec09301c611741fe93fd11024d449b7508b855a0aac9ea80e306913b0602080af083240c271dc4390e8e22a4760973f1c76280c92b940f1c9a1fc403c4e3b88721d1c13f88a91c760e2c8458a2f1d11422e7608edb08972afc2258aa49c7710e43a390e1203622a4b9f8e3b00821fc444685bd230a41445eb856f23ba422c2b48ec11db61d143128c491d160d34aac8ebb24961e1c9894e3b88721d1c87085bd1db6406c3a2827f11522fac20f95eb1026206c3f5926b21163a240b48ebb2496117455f89f7069a0e2c86e8e3b17b9422e80d827f11521bc4a9a87ad0fd6422a623caa51512311c53552798d0e2c4a76dd01b1ade2fda6cfd29b15f52fde85f8b22811b0234ad4483d963a16c4596444b9ade10e416b924b0e8a1d1c13f844b23b254d44938bc315da2a246cf8b0089db5984585444b84fe10e43a3874520360b5c2768bf724f220f44548ad71db6423c2a28b511602100422585bf869e2a22225ccc3078e0b5c21c87450e8e008458983310b7e024c03192b7071603dc22581851eee568a93cc7ad1db73b6c5804bf7a03610e43a2874704fe3eb43c387ad103e27441a6838b288920f692584390e8a25ac61f8b0117ee1702276c2d7203610e43a3827f11523b046b790e1138213b44b5908523b21eb43f58d09198622345f580ad0ade0fcca1a44ed9d82406c6b789c108721d1c870973f05ae492c3a2827f09da0ff420f80410a9e1fc45eb85690ade55448ee883d069e49e4580483d93820b5c589832f0662028441e8b00a3bb1eb4a1a483d85ae54d441e892711b22b5c4b38bc3137e2d2480c90230ff62e7c670c1ed151113b6760901b1ade270421c87470e8a09fc454926b111a13b42bb80ad10361fac0b4953508ba23641c589bf23ba2c046708deaa49709fc59e4e3ba4f238ec890924b153149e65458a7d0de6492a71dc1c31c7543765908ae715062a7c53290dd15f53b2e01e803b100530668c284ed077253425efca7b05b229da276d289275649aa21cc27f09da1eb43e28bad1d963b945ef8cb5027e42d43c388a928963064a9a89c10872249c49a8aa5167a2f0c6258e8f0e2e5a3c580443985aa3aec1df843910b144868908aa29d9713b45ef87c51dca2eb413f87ad0f0e22a4764885910ae30641a6860d06e63c3421c88711d762c04765943315453b2ea9a8b230b5612449898a6897bf3c345ef4beb911a05d44454bdf915209fc27687ad0f8a1f4c5f58ec11d9649e402080ad0fe62f7a93cccb5028a42d47c9c41f08b53b2e7c98bd6836304fc95a83bf036209525f5c4ed0f5a09fc60c88a910ae1f147728cb5028a2eb43e990b50f86512c7658beb0c1a27045528b01157e0b5c76dd53524f12fae22d8edb2c42215c5f586249db758e476d4beb88b6589490b80411f26584405e85f90ace2fac419531585ae2afa765c7ad04fe54d445488570f8a3b9465a8145175a1f4c85a87c30c1218844e0900916a20074765845b2c4a485c1fe80410b2a20cc3eb857527fa13f416a93151081512e4548c28a88b54d459e9313924e2f0c38b93132e39510e16c8acd188e2972a20cae105b22aba05ac0b5001d4c4e9899433954e2a7c7d78a98a6274c4c5458a570de61242989c1c304de29945368faf14bd0cf65a38b0b067a2d62752cea5161548ce96f8a6a9d9754d475d8935129e48cc37346e1a6262c4a236c46d164113b6454887318aa22a442c8445888a08e213fc8a90e721ef413f8859088a21ca13fc7bd0e7222a441a885710e61b8411c814b1c3a00c4276827f1d954d9e450936682770bac1f392490786015c09d8fc493632a648ef8a9a8ab7156c11e894d136200e43469596a85f05142d15429831e22ec22f4c2180763082a0bc73b2f5932561748345192a0594928541185d2106c1a1941103f6068ca3886592731504673986d727a9503e1dc9056a7eb0b2420e845ca7e320bc226882aa597153485a92caa7db130c9f5c60b16dd4fa69c3888ca7c70bc422a93e304e20ef29f1c2f111aa0b4a9ebd3d71dc5023e0a3808f27b300240fd53d787e6503a9eac2c929f9415e9d58d44981f106c72895eb111a1a8c6074bdda0ae2982502c6ff21222f7450253d38e621cdc3808d5ea6c70bb49b152f78702521a7fdc6c91ff61b12166c2cd10e53dbe1fc92f69e6322b41f88e891ede1eec79853d1a3fe1d42759d3cb279a3aca810ca9d204219f40038aaea79302741aa8df51436420219cd33f06714f1e04e8d889f6f1cbc25080309bb71d046ed4a2f87e232d43e2881f145e3eda847d08f10e54f0e38181dea783020c1b5831e9b8f19e46f14c0593f21ecc60f8c050296371a03ec07d001d4eb63e48a26a7571a8ca4453a7a9660c7a83ed07d1b854e8e44a9391911e2234a7893878aee02b29bec8ad19054db6258831ca6d7286c442536385d60bbcae8943689e71d04b908fa90e6613cc00f535b82823ed622c845f053e0b4a798c14906fe3cc47db43398dfe1ecc60f814b006209fc19c8fb4a67f14fc2a48efe9c5b38b46f44ca38c2a307217cc6ff224633f485282f919454cee17583c2a6571dfc2b88782a48b0dbc647442188424912990c619070a021c07e5317871631228ffc383262d38d671a91fea62f)) (q (ReplayFast.packedGroup 6 0x33f4b2c8ba89c1742e45a7414182821eac871865d01e21ecc3c38b4f16a22d2c59887a995da1624431819f148a21dc98745eb994e17ba078c7b3215e43d4078866689e722842ac41418e7e328a078c8a101e103d698280c081e343d43d987ab0f0e0bdc078888d0fae2d3c5a58aed21f22cc2078d0e30f5243d43db86ff082a45a420f80410fea222c2b78e0b108103960a090f519fa0bac17481410f6e438c37f8ea50706562c0ed84f31f523a546ed87410bd603d407280f1064a14bc399813d0a7a382c3fb87f511060102752c1410f6e438c3d590b5028a0dfc4508fb49ccb227c447888d0fee4eaa721ce652b81050637f833f0f6642bc87187b50f0e05040448b511d8e0dfc5fd82e9064a1cb4525865d0bfe40245a78d0f9a1e57ca3d4c5ff11fa1c9c52541418f662d3c3da8bfb06fe390c17490af0f6e438c3d587871d4a1d04394832500c605047da88b90f513a961bf88591172218c51d8c3316a2413caf94a6594ce19e45324e438f6642bc3da87870dfe0dfc721885917f622e418f80631cfa2d3c3d4c8631482270c86d8ea50f51436e4318a3b186629044e195f31b3e2fdc2e150b9a012270485c95f3265e13b214fc45f053e116285ccd0f2aa542be87192e10f662d3c3c38d7f1699423e3d98b4e9bcb578c81d8de5203a2ac281dcae1161629d45498aaf06b601bc9c94de5a03a50e44148a9710c601bc52089c312c2172486d92da98bb364c5354ba7a5ba01f418f482990522962090c7b7024251ac0f441218f6e44745a68ba71cd2048487187b51bca001c3398787147a3174ae28d0f10f937963d587b3000e22f45d3878707fa37941e38e2f069a3d1a6f2cba70f0e473a5d3ce690f661eac09090e30f6e1ed45ae8b3916c22e9ca358b08974f001c5b28aad0ce604a45d38c5d158e0d4c4248a2b145228cc4af8c33171627a498182d70d921b140a985811ff209a496d90aa98bb04649fb4ba78ce604645d393f7158d2e9e0038b6502520b5c1a98235109228a45198c33171627a498186c90d8a054c2c090aa8243438c08c812102964b32090d0e3023231745d487b70f66048400790b502922e9a090c5230c8a04fc09080311bca003a7e2c5a912e53c8633c9704810305247728651010209cc7e24ec587e221cc0a49141190a0a043dc854d0fa65174334429d86860a7482b44f78baa1b0433a84f72a7121fe2038f6110fd154e8cb8deb0d921b14231817f0aa640ec4954e17907e0d1c0d792909a33020cad4429f853e52d2064ca29019230cc89a4c3b810e0df461d94551dc91bae45c8f4289ef001c59342ef810e0e1430c80211d8a38dc990816509ee1bac0628f2105de12ac8688d1906411bae3758e1689ef4c841c286191c6e059427b94e10189341e0438d06a117068c0fe5051a742109444f888f111a1a9435192e8a04f51f485c4fbd812649d2019c033006a1f9a184c2d703860c227cdc41508b13c2630c885a96872c145938b5d187e01247cd46eb870a18345a186eb1c6d1d9e0038b5103d221743238b3116921ce4b00901b0e722d3c3b38b4a9d6b1d4474cc1e91d6a1d2c003901b0c8e2cc4ac48e9910c6290c50b8b512b1258045768dbb16953b6eac48b512c022bb47a68b4a9d6b07a47548ea7000e406c5898b312b122d3c5a8867d19393aa632381e89d4f17fc1c4885c9d33406c5a74ab995762ae455b4e779cee1914ae894ce9cef002c01e90269c77117c22b8167253d36ae5728b11161e2c54b8f8b1693db1b046d589ec9acf3eb420a854d1acd0fae1e195e504a9016e178842517b622342bb94f10ffa517c1538fdf078a0fac02d8124989722ac12c4c47855207fa5efc7391d312e6634f888a95cf22e45984529856a14a48654a2f8cf2339a4e3c2d704dd26c6200915092ff44dc31b48c19b2e17045ee8a68915300f40c386a10b4520a61488a5c90371ac4a0a4813965e2ccc3c48b348fff2aa44d88aa2887310e458147c3938e42222f5c7412716562c1c18f088b0b293c225c9c30b0a2c0221cca6d164a42245534435994e1ffa046cd6f011a2c0213fc2d91269023621a84391db61d143a3827f115202347a1833c811b023476d844b086b10e43a3827f11520dfc1f88a2f10e510ce6f78b3c867b2cf46238aec81c70d141a193d91f7902361b9843911520cf443991d7115210e41b9833d0ab216f480d874701c642bc610908f0a7e151404690310bd202ec2f58041253e15e440d845c811b09fc21c87451db622a407190af1c761d1c2de8373276202344bf901b067a3eb41fe841908661f5c7bb95350f864a64409893513ee312c21a481397be3cfc33c8ae728862a7a3e1c881149e29344e185c1118210d62de848f17ba2b9c8448a98867b1f0c40f8c551f31038e80d85bd20a20dcc45485591c7610e43a290090d6a189419e843501be038c05795a927aa010440984330f86207c62a845e902722a41b993d508723b6c3a2874704fe21c422c845d18aa20a440f853f294e15e4a9a84b7099600340fd978f167a27dc7538b98886b0cf41b985bd203610e43a388a9086a423c219854520620b24ad144359152156421c87450b7a189465a81890872207c1b985bd0e8a1d1c01088a922ae3aa422f44338b7a406c4548873211e10cc75a433d9152156421c87450b7a189480d8e3b20120dcc76d87470042) (ReplayFast.packedGroup 6 0x235c66a52c78ce6526a344cabf0c3256f204dc5b10d12026c2ef50f9994e534c56e8040a1cb130c96350d18d424392401c5751005419e2a4930c9d0b0dac86842ef916e419c87c874705dd381e2ff8e8a82a3390407e407b8c16006c03d8e07030a42c48008040809f19d45158a29146631ec68089e910ce09b44c685b10bbe3a1436489bb0c6e054402788e10732536a9c1c8bb05a2167ca0950b7a16e25229b7c8a31da24eac4455351823e2e129a4c82d1f22200a704d6e505c3382468e41f385c207ca997c6912691316662c89f69aab0ba46aa5321a976049a98bd707169d4c4e45d8bfb08b2115c0c6930f859e00c2982d3ab11214bc616f835724351d7e31a875f13754b861ed82eb07ca0d9c2078c8f06864a6c1e082a30356353c679529ba53605ac004529bad9605ac0924d87914e361a94cc1871f2511ae5148d0114562634235524bab6617ca90cc8e109e2071438d51dd891e20dc98f8d95038607140de90c111b6238429b85c909c201bc00a518982aa060263ec84518fa3d8a8c2c35305ae057a8abc35322a30f546404c93831e22ec6495141817657b263bc61118ed44de14f8324a23b05c405f507d8f1641f268bc61f1a2d32663478c98981b1ce460645a5ab6614522a3c4a90a8e169466d8737005e4f0a87cc61927054376648855125ba436e38095b4913b227497850c38a2a174a836c67520da39ea85cc621262d40c6934809320614296ab197a2a10f186442e5071837a382c6ba5057831e0dc422e503b8b1236ec4088555051a23b267cc2d1114a106c6698fbd19f20594a494fbd88360dbc22b4f9f85a2167c3a488351dab1eb43de87c50fa53b1ea9a8b749d6b01b47014ea5909228ac63d95ad17653a76917887a9d2b1a0c0aa86c882f71a0c0bd4049987e01249054e2b85ba01a41884e0b906e20ec8644de5a756223a6e7c5fd1f61354623184949a5f1e2c3ec90f89a1f181c8584a0f967a2bb45a78a0f1601333e2d88d32998b22544464907920e2cc2105d0190415016e003805a994717543734c9b811a4e8a5b8c08d1f3d0f8e0b783e296d74afcb614a159d6a4332500c2f31a5d24ce08d8dce8ff30ba49e0442185e21082093c2e9231104560038b22801f0454007411b8236003a03bc077001d017602e800e80af015c00740438086003a005c00b024d049600581248183002c06040098012049205ec009017902fe00480be818b0024062442d926610b43fc9086885b10b46624933807e1ae49d782e92e5e334a35cc2e9231202cc9ce842d0856531c35c81fb1aa2003a427c4c50c1617c20e7c1cf044e08a43a1801e907b16ac2458d1a8cd728546dd444b807e00ec056866a8893229c9e690568317006c5b841418d12028486f40e5a15e438c09487b30f0e039407881410316112c5a7874121061122414c6871c651126580844915491ea65958b390cea2c6a225c70b071244045a7886316262c048048b31148a27a45208d03138627046f585db0bbe1ea422584631b3a3b540a8849502fe24cc4ca47a993822d3c4318b012012290422589c31d3a28020c5c141215e1ecc0c586668e4f2ea467e418b81e21d0463c414181e21d0475380f10a5e438c32e80f102821d0485787b30f561e1c0c591db169e2d2c8048b3116d6218a0c5cb310f6642bc078838922022d3c804878710c6290451d8d031866062c58e883d2ed1062e07881410f561e1caa987a9169505063a08ca281e3438c0c5865d01e2050407286ff1cf255b20c5c7b3169e03945528141215e1e1c0c593b7160211265918a6b00de333a0c5cb010f5600842248141215e03c487187870e4e20a459188631482340c53583790c3e062c71580ff1f7a2c4a414c787215e01bc6678b228e4f218c52089c30e4e01bc9058b228e4f218c52289e910521c9c591482994be299c53290c28e4f29044e1812906f21c9c0c481010ee7018c9054727948a27a451d8c330c1a554c8048b3110f20a5c589844b21da4864855444981e22d420a0c0f10f6642bc07287b721c61ed43d5878702822d445a7865d031a22e4552829116462c0456b8863290229047da89c30716422453541418f662d3c0788141215e1e1c5a88863147630cc827887c82831ecc85781410892199a225ca4513d21b2459844498896213c224814107fa03c407290af21c61ecc3d58787117231e40c6872709da2d3c414903a8e4f1edc3da87ab0dfe520478f845b214a0b4c906829b0a7a1e12225c84f089205041fe80f101ca42bc3db90e30f6a1ecc3d587870dfe1c9c64d94810896063442882d305364ad2225d4810f0e343c428813903060efc8f68ba9049e1dcc0208e47098e27045a7886308962902687c2d3241a0a6c01f803b077a1e1435d8d690a0a41c44e09009169e457c5914c9b87fa2d9c64d956d031a3ed4428885505a600fca178673169e343c81d484f8f56112401083fd01e203943db90e30f6a06241c58de5109e2d9c22c814712f255b25b3c8b92ad9213e1c5948108aa3ed4169829b109e0f045b394629bcb05043d990af2106199a224d7b701ca0ff439f8e0b028203c485787b30f0e1bfc224861b0c123792705c7b50dfe520474a444982820ff407880e5089120a6b7688292bc22a5c5588df115a1379670595d288931cfc3d987ab0f0e1bfc4ed8857089222e46f28e959e3e))) (q (q (ReplayFast.packedGroup 6 0x2c4a3afc37f24cd0e0e4df8d0124e9098eb0089f51626098c80d8b230b621f6c55f8b5101aa2cc45a487d7112a2fac74d80ad0a9e33141fe86731ace022c56b8aa51d760e0c4e6898d0ebd0e0e80d8b230b622d2c5a487dd110a29ac85c905915da2c0493486af212a027c4768b7b11861becb1d892913ee26fc81b848b2e1e424a045c89501aa406c5b883831bb6313c744808b11a127d65a882630fae331475f8e9a933f16c41a882d7261525964428a1b1781234677290b504fa38ea3edc7d716a2098c20d8cc486430ba464a8321083249423c7c61122d9098eb008b51000e098c3a0896516962bb45a7960116a22d245448b2301aa1f6c3ee8b31120e1e3c9c08a6b0026393c5208a45134627a426f8de90d8a12dc9638b128f1f2c8c3c58bf71602218c5208a43148a3a4c4e18a1713d2122c905878f1c1a1b3c33d8131173d098e4b28b4b169e5804ac4875104060e24a9a8aed16a22cf406a8b31141e39ec4688e8d04c63aba4b2c965169525be33a8d3292cb2d2439f8b4f2c021d2c5a88b3d1512001c06a8b23166239ec52089f52aea2a9439086150c1218845808b1320da29aa4aeca2918665afc5a844eb915613aa4aac60527fe17d435095aa927b2aec59d87d1170524d656b8867078e57dcb22492790c2199a48bcbf10a2523ae3ec90408cff52ec020974903ee5bca13dc41b06e2063c82b845904f60b4c906973686430fc414f831c851b085c0ee899f0ba60c7c25192be842f0c8410b832484c716245218a45142e27a4404881104c60a3415c8e0d12aa19fc81d454789521cfc30a850309fe159c2a3489f8fbe1a2c65c488985d240923f9c3c71901085e41f8217257d0fde77283f70fe521364268d11184921ae38190da8fe719947728c8503ba1fcc1918869907e4afc40cc4a30e691fce77281dd0cca32142e88735224e436a3e0c02f0f8e4ee2376d3ab24f91a8e39987370e061c043e687c107be003c1f545a38dd618148bd85a30daa196432e8bf529361bf487585d28b471bac35186ed0cb2168a376c6052c5223f2351c60510b623f437696270d451bb630291d28d471bac49e860522f61bac28845a38c0a4ffc2fa86a109ab50f4ad584af0ba510ee3cd8b3c83c709dc1e040d5913e078c06a89a886f31a7c2f784d50b45078e1bc90f5113e03540f1885b181a222c44793c508763b321bcc0d503c613cc87a89bd113e216c1a695330e821cfc60680070ce61a7c9d586a3169e2d2c20e888d05420de40bc8b1315da29ac5448abf20ba004c04e89171be90de6003845b078e2c4c5768b4914d62a2455f905d0f16004c04e8db7148a21a20f1c37901aa227ca9987f3111e0ab40f187f110321bb402041e3913e035442d953303c61b423f9c1e306f24eac3f9889f01aa216ca9986d187121d42352c1251751078e44f80d5233e45b41bc8a1f27561fdca9a82ab1112259459e800710b62ffc1a686a510c2359c32d86d115ae5e3c46c8b0112ba2c4c552901903c61e1c8eb887283c7249c5e189351d1e1c5c0f181c30bc22a0c52b8109012e23aa352c96506f2287c9d580d5113e2ffc8cf916d0fee0a9c15087f311121a9400388752b121f2c4b79535180a0b545d48e4910d600b40c6962490d704949ac96b5078212641e385d30d86236451d886a980b0ef41e283df024a00246e44a1f86f2035444f863310b64a4c447956b0b264f12368c0071382196c58d85b116550de606a916d000e0de450f8abf154a0354a99889f10b62cf41c48751151202343688b4f1cca458cb839535162641741844379913e0de4662920517d63ada1bcc89f06f239945dad48f11150de69c580d52a661d1444f885b069a0de459e95352b122a24552896b03861c5c4fd8967079a0c324b7d38b01aa54cc3a2889f10b60d3456b896f1679287e44f80d50ab125be5528b4b16922d3c50f8a8886f3227c4b583791d7525ae446888b084e4eaa1bcc379129f301c56b46d1883a107c02093ab01aa165cab58e8c86f3227c212905117b622347b383790d4a4eac35182a71769035630280d5162509fe626827e81ab1b4420d93b10da20ff4302861f113e31c406a896b157e320c5448ad705be4adc1aa8a6a81ab2afc638860527622b5c36883fd10ea1844361861b0c3e227c16f8aed160229ac4dd90f5169232cc37d80d519062a2206ac09d000e2c8c16f86c100260d545e0896f1232253c06a80d3250204c403388c3125a060219ccc05067131c659e86052762184430d861f18e22b5c43a86c3000e2bb45808abf091e0b7c4fb93b72a6a27346848673194531c630293b115ae1b441fe88750c221b0c30d861f113e001c5768b0114d62afc247809d05be4edc4b589cd1f1a0cc46518aa506aa19cc6388a890c6647fca9a95891d1d4ede5808c3f29e94ec620a86d0976b0bc45da945ea7475e2452c835515291b4644f86d1111d45fe1e7917ea7274ebc0fd538b8c361d2ca994e138c0a04da682ca41149e3d7c47148d79e1a2cf45448689157e231478695bd0bfe280c46b8b48940722dc1b98c211c9a280c92b857700f1235e55f8e132b7a17fc45b83730d1223146108f0d1a4a2d441b98a6b16622bb4589953b0026235c1748daf139a293443e83fd1a0a251407181fb0346024c7d5926919ab03e459148d786e62a94ab681c32aea0d6c20789fb2f3a) (ReplayFast.packedGroup 6 0x78296fc59f2a0a35e48f752cb808a2a22963c7d717054adea1e8d69064540ee7398040974f4afc5d3427b914e40ec13d52af9a8a449e1dc8ca699e30f6c17580cf2a0e329a500c37514012fbe0ed837b05a21cf496e823104522fbca8196b1224e5e0400f80e919e12fbe1bd873d03b60b4411892dd17f60fbc3df8bef0e6e1c04a7384a7110e007a949c7011cf94a068b081d91dc9322620e8c888b8f1c0c3808bca872b1a2c3468847145631ec431886704da28a4619898d16f6171c7b183948b8f247c2d5898d187e171a1cac26d0b56346c7018539026a2e741eb83950d1a1a2c5bd43958c6e0e5443e50538c0e4562195cd0121be027c6198fc510fa44d41959052a4fb219c56f525b84a2092408d81110a3600c2929c2d9092148360468b4ca40b1d249794383a1e6027c1c151fba3f62c6a8ffc79b165d475e1f08cc29b2328ac5148c7b186636444324091855602428e9c5fd0952292a1bcc8a706f1458e3c48c2e8ddb228c9b78ed10fe21bb2887c2d1221d449e3a181db063a20fcb4b510f870e506287ad2cb10e543ae00780308a130e1c28450dd831e0dbc30e874300363e2cb958d092651436e1b4874321b942860ed903ea127106c728888d096a15dc9c392e929b1401645283f11a72401272bc54d1cae4d5a66bc73d19ad41b69bd89eea0cf1d0c6485051a71e412e0eb8948a0870bc4a3d503f85d20fc4ab4503b86ce50446a293ab031e4f5281bc2e92769409633990b29a9b01bc6a64ff79fee21127d4c8ef25353e16a748519275a1ecc3979563180e3b9429e4f678936174a15cd1e30571289e37f8a269ecb0ba497a4ebfa57e48fa75bd2530d913abe1be94289d370dec6794e93803e0b1a747d0b51f21360605a80408db31a7c45386d9114e4f2c6c04e65a7ea4eaa5dacbb51119393639e92f292771cf4168836f046109ae2c48f64820b09ac49d81049c93223472687f500f1376e1c48fa89b6f0bf49d18a7906a2295a011c2d100450416387810488cf119c8874d83916641526bcc2c91176063ca14845d216a530268ac02f005619ba237c4690c6a465c298846f207d171e5ce85330a72056c2e34d1185d24e7492d909c9a1b21145158c3f21e6346cb8790fe9a1751ac686905f17f22fd264ec49b26b2174a5e6cfbf2b692f1e564835715250c0e18196fc977f047c5e345818b0219dc3624b5d83d60cca592c60b219a140a54fc2e92ad129962fe94e10ba6292c00e95b50062130c8254a1b98f63d8a507c6f705ca23624f6c83f05aa2f324c2c1c306ba261474f826522d6005a06bc133026a035a414c00d0e0e2dc2236c46d14d22af49268b1088734dd403e8b5103d220a4580904f08721d5c5a78b4b167a07a43cd8bf71646218c8af8a3b130224d631b879b10c628ec6198a41138621e443e91350fbe05645bd89ab126a14c42448512926b360c2e38047223510e65a8807d03d220a4827843890530fc44568f310d973dbc1664439ab1232745a7407d96a21cfc4f6807d2f6e10e41bf8e1125ba07a44e086cb20125c145278a4d1a0631ec41482e925a64b849489421012656fc2ef8935163520a680489c1169e5c145278a4d1a0631ec6ab8e4f2d4e2b02365c61b214110e60f489ed169e27b441488b900fa5edc5a8960116ba38441a683730d9610e454f8a0f15411b2e5828b0315f6286c57e4439ac0210e443c887b14ca1b2c0b0840705ae2efc598806f0b060f541e98679164a3fe4a234bbf964e19e459a4b5da0125c1421cca4f149a270c63d94ad087120a64f6807d2f6e2d44b00873f185232545ae8bbf153e507c4148a9c977f2afc078ca6b25be2c4a03ec1e9177e1bfc39f837f25ba03c4398872f03ba129c24e936317f601f40184b5d96562d7458d8b5722ce293c4e19722977f1cfc07286ff177d34262cc8c71894e140a626cf8515f12efe398872f13aa129c24e8b7096ef37ac23f86c516ee465a4f6cc71189e07a4626873f16a222b47d6887107c242646148c950f9232141fe81452c02270480488811f6a293c529838b138625b44f49771177e1b142bd89ed15362be47c68a6093db0074a7a847f0a0627b45894bbf977e2bf264ac73f18dd31c66268ad7203a313e39f88ab2509313639f9260980f1bfca7487b32ac61cbc95784a7093a00fc9528b70980b01944634bff88fe4242146c087051901f603e95f69113018c4444bf18bfe381c28844d58bfe526c2fa817309a905b60b6800896e31dfc3c185710a4d108e21183bc943f22d49494a1b8f164b9a507caad283e4b9a4fbc8b9190527d6bdb89df06fe0e2400e854681df1cfc2548c7501de491a42fc8ad06fe0fc471d48598716421a3edc5ff20ce174a1e6c06f1b95098eb008b4b16a21f5c1e68b4f1d3619cc131889510ae0354598800716922c8c3ed8d15208618643108aa5157e2fdc57682d71c1a279c6bc89e48fb758045a883cd04c62d3c44a87d710b203545988a6b000e2c8c1a68cc507fa3a6c93093671856107455f8ebb194e2c4c9b592b6879b58045a880d51662001c13187d710c22c8c9b388a10ebe476c56b8aa5079a2afcb1e8a4112c2340c3ed8a6b1442221458088fd16251f6e430960116a2098c3af87d726ce2b5cb1e8a4513d222841c587db10be188457647dd8716499a3edd60116962d441318007164603545988de91a16)) (q (ReplayFast.packedGroup 6 0x28ac51483c717f631ec4c68d010b3249f48ac82df0ce626ec4338b2b16362c2431b8bb3021211ba0d0c00725e903ae1ed8f9a818b0cb4062861728d60fb48d340c5818a2afc965804506fa031c2688b5101d6212451989e9145228ac63d8caf034211a416f8395109228ac61f8bcf08d321245148b8b186628ac63d8c3f02be47242348b0f16723f14752886710c65684a8b4469909228a46198b8b2392057c51989e9145643b447688f116f6263c486846915022c6c71785db0b5e44240528b5c8bb730fc2e091b708ce14e424a4469909228a46198b8b2392057c51989e921da23b44c78a2b187e374c5c785a91bd619f42349203065612520d0cc3315f22bf458489eb0cfa0e82075d2cb157e03141968b5109a20fc44238a2b145230fc61980eb034221b45d686bd0bb62be457e8d1d1599176e5c58c3307e20df45e7815f2392176c20095528bb73404ab38acf15a625cc2e0867d119a118c2ed899d09791af61758c5f049207445cb966a81d74b2c19680c5108e28a46808c33157e2d440758b1516061c745998d1d0b52028433e8ad918be14641958b3e81d74b2c1968d53018a211c5148b8b186628ac4ff83f1157e2d44075862f106e20ec509956f02be47246e191f70fb2472c0838af9119a0ff4ab385ad13664bac1198da281d74b2c062832d16a2354c4238a29186628ac61f837d01d6018c69f82eb2a763f52075ce0301d62c146e18af8865b031455f92cb065a08445a888052012031c35e88b10d7d1e7e4588b9528060b3235fc37d10920a645148a33186627a443e83fd1e92446485d8ad28d7b27048048849145628a45198caf131a30cc4f4887d226a102435f8b2b16362c2459c876112e6527c35e812d21551afe1d0858b95fa012458f43a1a26a3bb487b42118c2e021c8d3821117f50cb60628abf2596134419683ed074211ae30b91a687430df4063846b074209e4679432d818a2afc9658045018e1344196846b07420f6c17582d3082223521d0d00906fa031c4e08847145628a461f8c7b131a30cc1d083f108d60bac69f8063120a03ac701922115f511ae4238a3313d228a46808a2b131a30fc4e0900908d62cec5968b0b163a2b842a9c9130d5e154a235ca3313d228a4619829910fa21e489a92c915b62b4456784090fbe1f6446692b9136611aa1d0c843117a2d4414c887d07fa115c1cac3c707b649f2196c617010e4c2c2598211894a174a062c0c5117626e42c5852d042218740c78abf25960df417e84d10cb2211c1968391108e28a46198a2b131a31ec61f83a1169e27046408863072a31343cf8afa872b32049b78b0d162e51bc99a812f072a1d821d0cb6516162c7494e92e1190103164dc858b005e084430e818f157e4b2c022837d09a219640628fb5108e0f6c19640c586fa08444dc858b0b320e84994853f0a9a18740c785490dde00bc06293f109f23b3435f8ecb26463f5c161c00d286d03161be89b90b16166432c818f0c3a1bbc96580450e760b0c03180fb02e63c5c0628b6a87430df49bd89b90b1616640c7861d0dde153432c92cb008a0f6c22c8413008215dc415873b074126e64598e648b1718745fd91a70422063c3608abf259601141be84d10b16167c9948d1505d612ca2c5c37d108e28ac63d832d2f4a26e42c58b17163639ec58849b996ca2d7c5248b468b17211c5148c331462285c5158c7b187e3bac5808fc513722a0c5958b2716423a94ad093350f3623b44da88e10b1646924dccd0124ea024c3b980fa865b28a46198a2b18f630fc91489b9065a024c07d80631efa13b49368afa9efb2e2c6198fc51efa482c5684f7d9dd60b7c7e691c90d0e47ec47691af164d26e663d8b6516162d7c570886723562ecc8d08a4905be0f442339448865b34045c5908124ea2b42108c61d031e0844324864b2b2a191c3608abf259601142688847145230cc5c589b9065a2d44775919d02bd26e60c7861d008a4b2c323864917f60df4bd283a18742018c16143a185d60c9407d93792a1a0f0a196c847145230cc5188a17145631ec61f832d15be2b845678a7b159a2b6c99a8fc51d4a23345bd89b90b1656848af432d971630cc4bd862f06fa0b7c5a89081239210049d98b83012632a491b80fb11ce00e48a280831246253446c8031033a096c8a3815787420e9c097815684232afc965837d108619cc34b869b00824dec1088a2523b22d9414c8adf07b6104412792ea84230df434b869b00824dec30e818f25fe00443398647157e4b2c022884316a2211c5158a2918f630cc7e6887910fa1f5c10883c717f60f6c43293df1faa43347be421187fa211c51888d3271611545678a7b159a0ac4066832d04214e2e20892eb053611529bdc59f1af14dbe4248a2b187e3a94970536ba65e33fa970d20128dd469e9859556a2bf469c5ce4e6587e201141be818f26d512661be831d063e07740ea888709661c0424c84c30a7e11f249ac5ab0f36457c4318a3b186626046f189349a83229c0c78e651a810c660c792bf06fa4dbc5da80fb1d9a0c6497053758092349a9b5c8af26d53d9e95f86171ecd4b2e9658357157d4dbeae695eb1e2d4dae439935788be09f47da53298c3a063c45d95051af2116496f93ab2c4205d435f530ba57e3d9e0438f66a5eb34547da52e1914e57ac22f964108b140e618e90391f72) (ReplayFast.packedGroup 6 0xe2c5a78b0116a21b8459188b91382482c2e0806308fe25e41f4802127de463c5a589351679162e13185628ad33014472456396262c8c9e38a6a8aa70d54544454b9c1a2d2a24cc3db251d11be98d8b45161234a44e58718872b187496b433b868e44741a140e982de4e1a06dc74909f1031600383f111361b2a039c37d00e6031412f818f0c16011442180e90d2a43343248f1917f611bc1ca954f063e0c7406d833b053d03a61be8073018a097c4dc94c90c16011407483db05d6126468a86d520711466b838e2e84bf182c96f40e980e603142ea8abf2596031c12f8bfb0932229c07444999372063ca64804506fa4bd2237c60b1e32126212fd2cb157e01cc062818f0b32304c12f4453914a4fd2227d2bf08dd10fe0c280b101f50cb6452881b2075092e9b081e081c34a6c2fa40c581c2031403994c90ccd0386039860b018a03841258bfb072a10fc55f92cb06fa114c020844f05aa3c642fa832d01260b245c68454889f092c03980c52992113a229c60b29921a9c78c844f9ae612ca21fc0b10d5617c21cac00700e6175455f92cb018e130c95f80e9177e0e52125c0e1018a210c00380730baa2afc965804506fa031c017824b117a3ed41ed80e8855f221ca3980fa849701cc3058843148e166c12583db05d62efc1ca854909f1092e00380730baa2afc965824a84bf1754125c0c701d3211c5158a2918662e2c5a88ad705be2e0c7e68401009a057c2b18051800240ca026c97b05be2e0c7e68401210247240af8563206600e4028804d129a26ec77a83a704be451a070c0c51086001c0398abf25960df40c48185055e291c125843f0986131495f8041059203840748887108e28a46198b51089e166c592854b105e4b1c56b444f97f600c40e8831c81c301cc26192bf06fa58c40c28073098a010416484c3257e210c523860b25960df42cd844f0ce617cc07085491649113e18f8007078e113c41a8f4f0f0e1f5c65c8e4b16c910fe523860b087e166c28080e10be910fe0c494c90ce1092e0c28395049654540208595087d092e17583db06fa1044af292eb0482093c12597a9063e55ec2cd80e91c0253ca1cac2eb07b6130c262804108225794975824b2af50abe0c28073000e031430594c906fa210c45e832d1e324f6c21f84c5072a0abc020443f8c1617c486680e10a010e569658073018a06140038abf02f21314020828716a20b045988ad7108e1a0c16f8401169e28ac5148a331c5e31ec4bd8c3313d24d548d4826122dd0cb603995150ce6001c0628843117a4b2c1be832d07b60baca83432d800e2d44160cc532be50abe1ed9506818b01cc3058abf259601141be884307e203140038d530582061419680e901b243341ca8f19109e0c740208ec50a32422c221845326f24bac15743958c163eec2618fb9110d0cb66a983f1064a34fc28c8fb9257e3c649bc92ab172e2892160c0730c160df4421832d1a7e3c6432b82c0865b01cc965884301060b041f8837d0c163c6418e80450a324de46a981a1000e210c5d6886d04f2074422a888707fa130c5cb85f1219a036c27f884708fe28ac51489f318664c74acf42c19aa60fc41be8a252a2a1ee49c58bad0c7e0b04af88454818b0fc403994c9008a1e7c02280732992031455f832d072a0fc4039860b008a0df44218d3f063a03a406c843f098a213c800856909f61cac3a7443f872a0df469f80d907e20c740c28189008a01cca6480c50c162afc96586bb008217c416684c30886114c8458887034a4bb4157c2af108e1f5c4ae4395872a0df4022886d03410e560228073299203141f88abf06fa210c1968d3f063a020c334802f0a8a152429f839508d210fc59844698352221c38081e0887f06dc03992cb008a210cb158847145230cc21f84c3110e07545a897050cf2495221fc60b09f21d3c0ea843e872b182c26284f909f6036c427874f03aa5d9c7ee8886865b182c41f82eb05da4afc78c84c30bea02c435d8fe116c506861f88fb526ae3dd2062c3f106fa0682039c04506fa0314003821100e60fc44dc81a191361e7c166887303124d5a039d2cb157e03141088007008a0df406382fd09a20684424846901d60e5419683fd083a107c0208ad70a9e20144248a3313d228a46808b8b1382134416f900706622cc458986af013e338447689b500e600940998eb680e723b447f8849146627a485580730d92380c2d7432d818e001c1ca83c7114a201451989e91456116422b8179030a0b2402087f1112219cc56b832d0d92162a075c8a5000e0df41ed82eb18da105407588ef030a0494004846f910e0c7a234c849146627a4515898d000e2d0c234846f15ae0f6c1758c6d082a040c1de829b08aa05e43648afd0ec22c7a14dc29b238d11be4248a2b18f6001c4e082fd0f5211bc57c8e0310ce218c09a91ab28dd11be4248a2b18f630fc00382fd0b5e219c43191ab25c111a65158c7b13820e4416f839508d21ea443191a107a21e842a9846f0b5f2bec33a8afc88d30e441ca82df146627a45148d01145631ec4e0832d10c646841e887a108d2154e57c846f805226542ed44698bbe1e84014902b132a176c57e4395945631ec93e88670f520cb651989e914523404515898d187e27045958b1b1612154c59c41a1800e08444e0804506fa13440c7861d114e350407588470342)))) (q (q (q (ReplayFast.packedGroup 6 0x4a6a414ca851502194633e86750b2304545a84547aa7a2cc40038b23096b19d45894475883e12d209dc37d1f0d020682a82eb0ca23b9412492a9027610f40408d3e8887110c57640fb9ade2d2c6c1949701f619445a68b2315da2cc4221c6791c51091e1af8a6a8487385459840fba29e2d4206cd055229e360ca4b860110da03ec2c88ee50cc61944437824301b2574cb67901d2afe2b2c5698be51c51090e124963316e250b429085470bdd03ee82a860110da453c6c1824307c23b943318651048e092423a8ba91c8251cc1de8443087a03ea23ac6010936130c38284e9248e5c642a38b5509f5090e300847515ad03661c385910ca2453c6c19055292e3b94331824710de0b2c12185d11c8213a441480410d765604b449749285a03642f84829816239d40ba8a470be113a62638f0284870b2c1c39247087e090c251847108e62dbc3c195630e9a13a2121d47316e2090c0208fe10be5164637f87050e0e23bc5e544758ca2360c23a8387003608b43dc82470b221c14720947301f9164633182472e32164492380fd093651ca2c8ce4109864a9a23ad14f1b064072116c08504590dd625485c71cc5091e3318ee50ca2091c414418b86ba062a13cd2bb166908b61c384748317070c628416b82c605ac07f415180360dd40a8804103ee08b401884a50a8a140a057c0af0315054600d83750b2200c49dd849b045a07d4aa58150845b08b413c822e8b2312942c88502964b0dd47c54afb90e63bcc16648d581aa3a2446a8afa81d30dfc45080d518da033c67880e926cd2c7e1b98c8f081e3ea492c4b0d8fbe2dea57dc08d115a0dfc1f881a1028a0b32194c9c31a060ca2523c477148d2416381890495a327547e84a8f8e021c0c3e6800f216a0efa541cf9d22d2035420d8e48948f131cb1545e981aa023420d8e510ab233149c88ca70bd20aac6a149179c8e2ea242fc2eb241d1a9601f803b015914c600391ed077a0f8c35243f982920fe418f44659d0e12ac91f436d98aa54a2190c389220108ae2328531122e08aa10fc08d06da40fc456885f043e0c82522c8ad20b128b62b9943e867705d49fc42f385e60cea512c575099928761e282a31a91284e4f795b3252127aeada92d3284113fe25484ff0a06159c9918fb08a7714ec28a49b98a9246ec26a4979870a39043808bae870b18641c2828c91ab22b482c88d48a8f463435d40ef80be0234627854701de00723f7c0d51936225404687ef278a2faa499c7430cca24ca4aec74323a624ce642928092531ac4a6949058e02552c70b4903805e287247fc6ff215e4292477c6632619235642f827d1dc9214e1748e8490870e04a714825915a23f227bc4f7162d1fbe0568825008103be07785468f933b941678e3a8f53021c1c081db042d14be297838913be007c64193012b150886254854d0a8a08848b044b1896251c23cfc08910d63894018472b83b61d0c8b046cb8dfe558c39a44e79ae221ca24bc4a90dfe43ec77f445182e635a213aca2d1c1909c63838782845714c424b421d8e021c0c44341e7807e0dbca5d8cf483a706fc1e98c60822f073474d40e783a6003408b8647023e00ec003841326a209d46a484e705e251ac10e86510c9e0f748f6827704e23cb40738179030a059473b85f90456115c22888bd03ce291c35f84e9a0fe08a2228c007116e0cce30a8120845705e41a6845103ce185442a8e1d0241079e0f391171482291465789e910922cdc36586c883cf2d84a9f8dff1671039e2099351022e047c273864f23da3cb4a35827104ea194401e86451d560f740e9800d0076352417882d5107e05dc90b845501260d3406e8e7701ea17f4429801f071e433411581e701ce2d8490a8ac681cf445c520896d195e0ccc4248ac481bb039c06e85d289cf001c35581d3001a09d47bd81690826047c01d8d4905aa20fc9a881170c8e0e44328946b0ca6193c31f83dd23da09dc138921708aa1cac2e5885308fa22f43cf84e909ce3b2c417479f869a18ac1c38f51109228ac63d895f222e2d5c5568d29168a4114ace874f8f263c72395c16908aa1aac1a680070e3a0e2c45b8c9d02411c765a797071c5e2d3213ac413023e193ca35824923d9074e08f8ba928d6104c82f412196623b6c5894117823e048408b81d32e81078e7e08b9683a7128c380812128d643343f74121824251aa0b8d63f0e4e24ca090c11f0242128c5d487272c32417a090d63f023e104c82f883f05d61fbc3a082750e6a0a0c0f1411782ea51ac38e8117023e51ac0b894272c32128c0908ba903a6561a38ec17528d6174408bd0cd007a1fbc6328701022d1b863cc879711c11b2e59b8b192a5619d40038b288d7f402c547975b15891af60ea8c5e865327a45bb40758b7a185430c8a5f14ce01d44e68d0318f6279c5278867192e45ca03ac2d70cce16c484a923924d21abc03a8a4d14a631ec4f48f63192e429c8774075813e0b5c665913507420ca447889611206231c0cc8ffd06220f5403a43a193ce0e82333c5b1260e26ec4948409139a279452688850741176e4fa807c8b5f31ec4c6933c87d3198c7728c550f9221ca1c1d37f1679081e1a7820316462d445808b131be229ac0c7838b0c3e1b844e0838307d226fc4e48d011302259c93a8f590c6a024c10380ff00c6008418884d1037240a21f4c2032106) (ReplayFast.packedGroup 6 0x6c61b3859d0b2e52ec9894023ac02008c0d8922c804706c4b0087d707e231541f08aa50a8a197c56b80232b4515ee61f8837160217042e1846709162e4c37d8b4889a7466c544446d85a25772223ca29171630cc51593b303d601321e6c455104211620d8d601011a2d343c387bd1ada2cf45a48b01036229ac1e68aed091e34d20d8d601196a19845988657011a2d346b687bd164619e45808bf7029254d485a87c503622b5c8178abf2b52494c55241b1827e05144588337131606c455f83fd06b2327a1e6d601196a19845988657011a2d346b687bd164619e45fb813f028a54d485a87c511620f3456b8337131606c455f807307fa2a942f3887c879b21d4458902f157e34641b88c6320390e0e34481e886b707648b0432596da1c9a0ffc0bd160104be553806f14d902f605e8a7d01aa2d442de837f2dd245ec0f48b23138204bc5208a3b1a0630cc589868724ea49b4651809307fa34ea097c0bd14fa45ec4338b13078e16f405e8a7d22f607a44e08b2301aa5ba45a88687025e270c681920b1112328a09bc325063a0f3495f40f18082165c34e8fee817b02f40788a7d0b7a07a45918a6b154a01bc90589c3148238fc4338ad7078e22e458f40bd81e202f40ff8a7d20ca22d45a586eb15da0e0c58940f194fa22e41ad8a7d117203545a885bd026e0e2442d8abf154a18140784137826e29f405e81ff0b7a2a940f4846d0ea231e2103d3a31b6e29da09bca7d1c422c8c05e85ab03fe134c19e40e58ffe2a9a05eca7d13ee081c53e8605181a1bac09b8e21164603545a895d501ca186c346868b017a2904527886710c6590c98e826d07aa597c20388ed033e1b845a9419fa3562e7a05eca7d03fe081c30280d516a221842de8e21164604dc60686eb2baa0394b00861b0ce617cc04993ff0d161a344b68abf0c3e28ec619931d07fa2d2c45c882710b622a40cf95ab017a15ec26486ef007e34546af844724c6077c7948734904f5cc45a5461f90ce218cb21826d1b6e3d8c16b89e116f623b45ce86e10f422d4a30dd7051f662d2a072c605181a035437f80e52cde291c4aa412f8b5629f406a8b5113b22904527812f10c5081e10389f714f9081e09b8e21040d0d6e30f89a8840f2a9453e80d50b7a218455f8a8905ae081a09bcaa514fa035430d89350e821ce4710882715ae0d6c535861f026d0d6e59185ab03fe29f406a8b5100de2a241ad8373191e024c2e189bf1392340448d927501a6004c57249359c2629f230dca7d117230a20ffca7d0c3603541ff8a7d0c3603542de81e903fe287c5d7863b178a2a94bc2846d94fa03545918b51169611b452088630f362c445bb8abc88db2584681846d126a1a1c5318a81156e2f2e0e192da978b29f445c861b13512ebe61e843883ff29f4a2c8a7d0c762eba0fec1fd03fe311c1558ffe88430dcc2078b1f068a0d0c1ef929b2aca10840fd4baf94fa384c2de8a7d175e2a9455f8b4b15122cf473d81c3117229047a18961177f4b6c5354baf8c36035461e9459087105b60b683c290373b4440d8eb095070dcc450926725de1d145414bada32e40f46f34b95a4d22c4a5c6cc33130221f443c91350c6a18dc0ac855d19fd2dc654c806f14bd04b6023812d021504be1368637025e18d4299887d10f244d40ac855d173d2dbe1318e31222d29f62de892783d2249a4e3c06f009122ae1aa81c3138d102e2058b228c974d9c450837317b6410c6478577279d13ae1e89078879b4b94015935a84b3192c5914237969e2dbc455823704b20c5e80d83e1163d096680d8b23062e1e1c2758c4b0cb607e412c808d079a29f441d82d7134e2a645538a9b0ffe123c6be43cd95822a5455e8a5b15662ad437983cc94fb406c591865b217e406c59183170f0e13ac32d8c4b03f22c0453e8a99154e3ebc5514a7d9896196c2758b0101aa2d44455901b16460c5c3c382590d8202345b88b8d15e22bbc52f901f14fa0e246f88d5b10b52dc606a88ab20362c8c625825916a21b045bb8b111aba5bbc5b84b8daa6a2f125bbcdf114d12dc60468c4b16e109fe2d88b12846f2d3c5b791cd046e5b048b6870b011a4f4211bc65b15ae2c0480d8b2323b2096404685ab046e29645368a6f17ba0b64a85423795da406c59185ab0e1602348ec8263091e54d411b806f04fd2dc63a8909e846f16ac3858aa7224246fc3ff8faf1b9627c4173806d17c623643b1876505ca143c28582371721209e65b8b50879b16ac1e64259904e22ac30f80d5011a459468b8b5104b25752413c8ab011a209a5b7cb4f16d6186cb0b4b6b8c3638e43a5873f2036023484691d916d518c65f188d90c6223aa5b5cabf167a2a245a58aa516920b5c80f865b17ed12264e68d03187e293c6f585c3091230e2194ca4f0652294a5b1c11b077d26b66f78b0883db1f840f689ac8bdb17fc45b8bf11372215a2c6ccbd0b19176e8b587188b1b23b42c642e185c242022d2c6151e0d02de0d780b703f5064674c8ea7224a176c2d2807f0a76127c8dd90b50bda06440f3923a8bb717fc288864f05d248fa1ffc73f16be0ffc6ed85da96bf22e49424b5d8aa24a42541cb5d150618ca5aec41b114203549c84b55834607ea5a1cfe700a92cb663986d111f92cae380833e85db0bb49984b2999064072593c2eb07b60cfc43595f689ef13dc59a48ef827a)) (q (ReplayFast.packedGroup 6 0xebc21085ff086215340188a4b08e217bc8f783b688631df45b9851b149600c2210c0b7029a20fc061838304923f045d483af12920edc30c80f526ce1ad41dd824f08421df428d852100624efc0204421818602dc0a6883f070609247e08ba9075e25241db8619292e2d3c2a38b230f0e2c4c2d8934519450edea4b83b7093e28dc5b98031116e051442b881f10a10ede6b1854d0a7e1df203ac611013a01d452c414d81860edc1df8fff10821bc47df83831f8209240a58ee5129200c4210814d2b0e11e403c889316a22d3c2a380b71646030c55f8b8516622c4c55282d70ccd05361c180c31ffe09247728b4f076e0efc1e38fbf016e053455f442181863ffc1c182491dca2d3c1db83bf029600c41e38fbf016e2afc01e8421029b018cb248e41154a29ac16b814c8843192cac343b78706030c7ff88410ef63efc7e0824f0492003c02b811b0062010423c89490a9215142e98615099615e49b386b48707030c7ff8383076e20fcbc58ba8876f3efcabd83c487070e0c06192b5075a00c41db82830f720ef41e0866d05d6120465243b7a90233aa1c1c383075b153429f87808707030c95a9497290219b41de8ceb0c222ea47b98a370ba5030e06183b7224621043788fbf2af62c8c67e800f2d96015c1d683fd016e2afca4b9235082a57dc1c18b51154a33c458943838bfe1f6c23c8d230cd9030e89180c2862f4b9c5984205912a409a061c317040a2c8c1fe80b7157e104c20a84f52cde1084378843708623c2442d8c730186184435a838289eb10545a89497169e48d41028b231f7e1c1429083b50f0a1e0c3eb94bf0ad61e1c9738b310c2222e4b024421816e2afc20a8b51040a525c2099235062e0ff45d487272cde0f0c37882490842561c049864b006213d44a48aa514d6413c16b83511ca513d61c586190902421c0c48d63020213d4257464b88f2030c30c8cb088f317fc658442196460ff4adf8e41070615cc4a485cd2d0e1ad21c1cbf5154a29ac4cf8b12862f0bac7df83db2c9257da102d2350a46193ca35864529020924a5f83c3107e5d8205bcd35062e02dc3278a06816f0dcc102831705e234d4420946b005e103c8219481016d0816207820486ef1d043a38a14840b08141bb831705e234d442080e7064e088c1a28d492af61c0423c8e9924760e0c94343178c96108418b8b4e971b47d459e4a1dacb65c12210c421270a0dcc6479043081e0bc45c688410e025b2c50e4b8d835606b41e2950f07be0022210cd3505e20c9c5c68f0d11ae22dc2104b8d86e6323c6a08b2316a2413c5c693fb05e23efc89195b2971b0dcc647840f16a20bc4193839116262dbc2d88fbf171a28ec43383c71e3e5b2c92c4d41918a34d269dd1eb2ae934d618b8cf49a532cc4ac98b008ee31c143b8800f078534663828a129a2f33d443082371e8934566738b3099eb07fc5a74317915a0c5a0b6c16d077933c616b930699af070c8cd818b061a04d4278434785d20d1c9b29290998b1c1c9b94cb7902e20025aed35510c5176617490a90ff21762028c36b05d242a43fc936c809b32a416f80510099252e2fe894a843b1c0c10e954b06d62d72388c8370e2234b264fcd9d0925206638088189907409c4368c7999d6092477243ab8fd6225c1d5888c918f0b7446348e38d0600cc43c41ef945628a463d8c3311c621e20abc1ef02ad31965148b8b1b4a024c2fc481591620f8420a926b111a4e1c86c88151e692ef61f0889b082a033c4468bbd270d14c66b783e1229e226c20a88731dca198c33282770a61318e44d87b3183e315429f84a70d950fa644d83e898a30f6c1758323063e0dec0f047998f3209a47254c4f8f2e38ba626c799079e392a196c8a5065a3b3c653432d914a4b141964c4b82c6116a22ac2e906ce049c633845501764942623c3f1198530f61b382e9068530e609e800886b71d0c1ad4c35a9664922211c2f1084623be47783c498530b4466b4c1d85ae4722609c59f0e7620aa606c24f0492496c0208517285643aa604d10d218130164238c35020d2fde45d85970b3a01045fd8e73083a0b24b5c4bf185a20dec22b4beb84ca3fb25edc55511ed2f3e2078bce97af52cc92c47d39166476460482810fa52f3e63383e525362e12421c8491466246406b8c8082cb0d9c17494bb08aa49440b2803b16aa0d221f6c08712920fb44214bc585d2196491f446b831e184c32c8e3717f6352c2358020976b00848d94bafa3ca46b25bbcf152e49054630b822d02a202be0c280ae860f1c5c183886496db0b44a144b21826a0f5a58fc743183929f647783bc943f2c840038b4693ef212451489731d4a2e7a4ecc38700ee03da4e4d46b201126a63818dbe92c328cc4f485e721da33fa1d0ccaf0bce0e823aec6f32379013e515898d18f6218c3ae804e87ff18541ff45af93ce29045278eed0d8a218c43390112a3115be41b86f10b5d0dd630b8374884f4fa46a243ab8852109c02087f10f5a2f5c2b78781075621ca4aac539257904160828864926b0d8486a48b5831e0dac1ed840f08b222ec9f148a9843a539a444c7f7194d209e0ef9160872f0e5c56b4821883a107c02088a30fe22ed23ffd1bd16251a2616b89e08cc31cec254860f0b3e252428181d90039197e5a7938d10c5187e28586348c370e1c7ca45e7946627a45148c331d29) (ReplayFast.packedGroup 6 0x2c0203fc07f154a22dc786808d169e017c06082eb01d23eac1ed837f1d164e545a881b72bee54d4b839379167a1c5c4f8955507fa11641e0816301d901fe06e814f01822a947d5807f03b6053474c8b2280ff2d3c060805f0a8e053c5a89705149a31ec0f1837f018601fc42e41e3817a03041928b0280ff02dc02f8b4f0a8e03040a78b4b04c62d44b828a4f1626030c1bf8a51142e340c55f96f9003a078c4ef9707029a1f2c5358809164601fc7878ff283c70304131805f016e2afc3a887670ac5030e5a780bd029e017c06080c306662c02061cb4f017a053c5a881e3164e030a0f1c61500f906960d28d4e82db4a0c14f40ed81da49420a7c05f0182228420a93908237433c11e40f58c8e2c8a073c6150e7e13fa02fc0f500be22dc07340f580be03be0468cf481cf017c76480ef016e3d0c2f6405f8182098c077805f0bfe181430480e7169e562405e814e81cf07a406083e1115a2bea02fc05f01de03040738861203607e4aa483e1115a21c47d6823715f63b947778ef3165a09dc0f18c9d02da3722073cb4f017a2c0407780c1169e017ca9a80b7157e039c06a878f0c8e2d445528b2305ae2d2c5448b49167a398407a8d3a81cf03bc08d8b31016e2d4406095890f962d3c131805f157e053459180e716962164b7c8a8900fe2a94a35834f248e0b5c8a6886304b6018c2048a431446285c1ea90e881cf039c06080b703c60814881946b0d4e54541ee8241246a0ef2102c0e703c602dc8738f371a15078e05b82eb175235a42fa84c308e2144208dc0ef016e228489f9381165a1acc08d8ba91ad20a142fa411ba6ce44fc65382a72702105407483c5077a329423c948080bf03bc0608d170bfe017c08d8f0d1d322c8c1c48e8d029b03041318b4f2e0e0c5c5a8411b8bfe4a2c31d85a281df03bc0f180ef04420814110814d01de07a459180c104c6046c2d580bd169e07e4870887116622d441fe86790b0a2202192ce4f1609088607781ff83fe08da102c08d124e2d3a0f1d37d19e90536aa480ef19e9046e58080ef8bfe03bc00684a31496046c37581e3029a32147d641e38ba600bc2a68978829b0304336838b0ecd046e2ff80ef0946174c5258701067e4d62077d63f02362ea406080ef0056052c1f540ef81de56fc0a685ff0ba62ea4b5685ff104a31dc5ad414d81de51ccadf85ff0ba62ea406080b7284e1d9c685843d11f903be08d8ba90bfe2fd42fa95870ae656d4b3c84c905ee277c39f80ef0daa053400383fe829b240c33682210a9a209a08dc5ff2c7e015cb65894b218501d60608b4f0a8e098c43c8a4d18f62c8c03a8b151c9e2c5a03ac0b700ea2afa07ac63113e1030e57184e515fa2c140608263160607a46cf8d2f10f22d3c5288fad142e579a060c0c3018208da061c0c3169e030605e80c11601030e0618fac81bb07e455240c3a2462eac3dc80dd01862102070d0f114d5030e3dc813f1756023405b80e10ede0f04156848701ea200401e85770aea030a07ac0c101c21ee4456813f17561dbc1e08487028a3d143dd8b5103f2023405b8abf1f6a0e2c5899233154903863dc80c11e8a448c5d580dd175221c41da92350a421e1206ec83f0ee1030e2f785f90c1a35a2060c0dd029a1f5c0619123018203845d4966f001e55ec08d877717460ef407a817387ba252207ac3c716a2402407a866308f62d3a07ad47f0cd9038606080c31f7e0eec95a80c11f7e0eec38280e10f06146c28281e3020603d459180dd029a1f5c336820516a2402431c895110f103d60608fbf07761c14070878308e60bac30885d309024d62070c0c11f7e0ec41dd80dd029a1f5c0618787256a15343dc803104fa038432388b918960492070cb4f0a8e19b471986988183053406180c10ede42d41e040c1818605342108fbf018203d419285d301c218440b94325893e0e0c01841738c2a078c06e8fbf029a172c336851b144a245a07ac0c3029a10840f180c11f7e0bac9ac848101c203d4124824f0ef200c424f8917270215d442c8cb720b103d63828c0107810386813886f1dca09241e040c18292030c0a680c10ef24ad2060c0c3029a10847df80dd0182185407087f5099a172c72340e181ba02dc061814d08421c14060861901ea18443c18fc11f7e5a2435a80e080eb01d46c440e18b96051448b81770aea0102060c0c3029a108438287831f8200ac06e87d714960c9424d8949028a151c06080e116a21ad40bb8f7725c621e2070cba30fd6220c42d86d110ad030638280dd029a02dc78b80c1007a05cc319838b10b6217440b962a81bb053406180b72246037407083af001e10821d7c5ff149600ac01687050936128c239847109aa5a242fa85ef0ca625242f580b10aee1aea070c0dd2246053406180e1006211e41d783b708432ea470c966e876f0374070803108f217fc0a68fbf0e0a127c28d82eb122e13a4b44864f26b22524261804101622fd444481691f965c44010838b01fd0ebe02b8fbf0e0a146cb844383907e2ea4239963281c3030c2ff80dd07ba09241de83c1107e2ea4b198b9708ee038206ec5ff029a030c3b5854d0ede1db485a8841067e59bc1e092b500621ee47b990e304fa0e0c48b85d3098632942d189030c822fd406e8a18870717fc24d84710b4617bc3208902829b030c1c18249049e3f040a6883f1752))) (q (q (ReplayFast.packedGroup 6 0x2f45a785bd00fa0c844568339164616ac046805f0bd23aec5528263006a13442c48237184636dc535826f00de365c24881b71886271437883c7142e210416688732e6a05143c3935717da203442a82b108b63e4c20e8d69194e17ca03ecb23017a2d3c456823700be2b5c03e8b29167901f65a88679006a02f45a7808d1bde30fc4f2854a806b2bb403e8035157e13cc3048a82806b030c03e88a1006a039c3a5874501c2431c67a40e1806a01f407180c301ce1d143a588a101aa042407690b903362a9443a86c3029a2c040df80e114c506fe87888ab1621066e01a8a811052295c53b90f114fd042619382070c42344a071c07d184601f43048e8d006a01f406180e70e8a3e74450860919761d2c02f8ad705be001c591834d01c503b602f80ed169d039e4508f2518de039a076c0bd0625039e0a680d510ea1b0c3af80e7169e49941c480ed160203845888a6311562a02076c75f1549030e03e88a101aa001c5918875006a017c56b870b2f6e1cfc64a91db0ebe1b0c55f80e7169e030c580814d02122a7452c8aa71a66493437d86f9139a30fc4c694f50b86187c076414d81aa151a084d267069a476c02f875f1d762c0443a86c30642001c5918ad70212298c5408b1500de42241378c43137e06e40df83cb130218d46bb87608213476c55f80e11601039e02f8ad7017a151c57c8a61153644b46fa407d806a017c56b8b5101ce1cfc5af8109157e053403e93952039053602f8ad708021cfc5af97b707124df47088b4f017a2be43148c1b0815042639f814c81cf00d4073819b03c6017c56b8cf510c204220f1c19b1f8e10e20cdc74b029b30ac67a40e7806a2afc0738b5103d22c8c67a90b916d62c040a68b132a6a3cc45528df114d505360f4900913822d4402f906881cf039c304805f15ae33d4074908d16d64072073c6092c2e33d201ac03515da039c5898d25169618540a6908d169e1e3c4fa8b3d0f3607e417481e303362f0c5218e7a8337066ca64801d0c2a32ec38b8715036e11fca388dbd0a8a10dc27d9141128907e60a68d250c2a42343c789f5299229ac5a7819b16a2017c56b8abf05be10045a58b3d15121e6c1aa88cf18d1078e3788840829b066c6928615154a2d440a7814c83370e242d2414f80be2d9a0a6c05f266e2b5a084c2372039039e589861511423a341a682f7233e1c8402f84f31d764e040038b231a4a3e74071c26300be2b5c5a58b3d14d62a945448b49038639844f889fb17c6259c8208be721360c446d0850f0a1608ec2b440cb8d024b5201ac05f15ae00d40658ae901aa08dc46288b909021e3c3088b51157e216c52f8ebb153210041a6912b2611032e06580d51661032e69286150196017caa640cb95ce216a01ac5d50d8200d41b98aed1a4a18544ed961709e62d440718b2301962d2a071c61506e6276c02f8ad70b4a13cc2ac901d05d221744a980f900fe1a9407182f3034610dc6de40cb969e194402f8ad70b62032c3ef8b3d0f3639ec4678a3b149a26046658637225204241ce911b27cd032e21d92e6806b194402f8ad7157e00d49c08b51080221f45268c7b15da21645228b4f0c324e04360805f0e9655b46fe91a6806b2afc36085d500be2b5c01a8aed0c2a032c80d949718920d3407383fd08020532073cb23157e017c56b82df12ca29aa065c6151a4a007455f805f15ae17545a780e7029e001c591872101962904681888514d5053e02f8ad716a229ac04e855305c100d602f8ad705be194478683890b4a297c578809d029e2a640f18b23000e406c5a88b4f080221f49cf8a4f149a25b46818c7b12f60cd42ef85b50b6646bc8d4891d132e36d40cd84bd074e00d408641e380be2b5c93489cd1a0631ec52781e31a3a2d420f1cf0d07121694578832124ce2bac73d8b4f0117525c045414f813a1b0402f8ad706a2053c4428b23000e0b845a8414f86a2175402f8ad7139a274c8958971169e3e34b72949707fa053664d8b508243222cb9b8ca681db019c82340dd80be55b2069cf3315e1030e02f873f180d030695f8f190986114460a40b786362f3203fc2e9141627ac94840758e0a50da02fc05f162601d4544812101da22dc02f80c301ba2d3c2a380bd00fe02dc0608abf07220d3c5a48b011a4a41645768a6b002602740a6800716a2053c48a8d0301a63fcc84a8065097625b41a782d726be489c34481eb16fd053e5278d051b81053604e8b2320ba22144e689d3131a246c4b886370c6a034c7c6868902b204b428690128243030c59840ed81862d2c59880c301ba2d3c060805f029e2d442a39705149a31ec0f18a5313d22dbc7068f4113ea2bba06ec075018602dc55f807f05ae017c060808d203622b46b3887104c62c8c5a8900907fa22045278a53138625b468189e9162616c47c68a6b27fa2cc482c8b011b5a2eb203ac0c31e8a030c03f82fd00be030406e86190c2a007c07683891e1a053c5a880751d320ddc579946a81db037430c80c3071222b44688fac81bb03745a780e98712312206ec0c300be030443083891bb63c3474685a50241030e11b80bd1172030c580838923e1030e0ff8647046e01fc05b805f01822afc5918b13151216c406195352e0e0c2459e40c381aa2d4402f81ff18ee030c06080b7157e1ce42c540c3846e02f43ad407f80fe2a9411b80bd0f1e) (ReplayFast.packedGroup 6 0x1bb41788425069602f40fd82ab0d4a52ba05ec2f1084a0f141a580070e06068c05e816f24be1cc2070c42505e2001c07088ef077903861788007084a038407382a724e20a8c0748ee1077d03a617880e1202a5b2a073cd4904aa00ac94d40e3aa1e02f2070c2f117b1037601a8b4c817b0ef461c83c4811b2ea45b1408b8efe30343be407780ee561a03fd269163501f62e085c300da43fa02fc61709fd00d601a80dd164500d601a807d017a1e3c598807f1696162402f8ad701c22cf40718b4f292e2914045808d04c62d245a88abf0f123ba2071c0e1167a03a4589807f169601f405e878f166200d47168e7a81c303a458985b100fa02f43c78b31006a01fc5a5858901ce16f4385838501c2038c5358a89169e004c6f489e713ca268c4c688cf2196250c31a878b045503760748b1300fe2d2c03e80bd0f1e2cc401a805f15ae001c80d895316a22d3c53580ed01c22a2483e8b492dc6037455f40ed80fe001c80d8b4f017a00d42688b5101d22c4c5a5807d0f1e2cc459e879b1db63d343eb8fc328d602f403e837f005e503475f962281d301fc5a5807d017a1e3c59885ff211a2d3c3908b5101ce00d402f8d2f169238344f289e318f630cc73d87752be5039e05e807d06fe017c33980e701d217fc63a872116a219e466a40e980fa02f43c7854681cf01f405e878f1661038e05e83f700f903863a0852e811b01f405e878f043e4982045c07d0ebe01fc04580bc80ff023403f8007017a00d42688b5100fa0bbc45b8ed91c0e1e3c02f8ad714d62a245988b1301bb0d54704408d811a2d3c03e88b71db24e5405e8abf2f1a235a03fc07d017a381c591827f017a01f4703837f01ba2d44591878f011a2d3c2a3803509a20bbc45b8ed9272a201417e805f15ae29ac5448b3116264f2455f88d70b5e01fc3ab8d0305e6026c0d193f32e8636f206ecb2301c216c406e40e1817a01f47038b1281bb017c56b80bd006a134403e82ef1c0e1e3c45b8ed914062afc16f8547272a1b9c5358a89162627344e98355013a42144b883310fd6388a05ec0ef017a07fc01a84d101ba33d480d95491646038458090091a29038603e8cf507e24984456901b017a07fc1bf88d5059a06240b692f681bb02f467a807d06fe49841f88fa11d1102f603e837f160202f45a7808d115a49841f880dd26fa04dc3948e8881bb07fc01a84d100fa2c0405e8b4f211a189404680dd1f3a031206ecb01017a2d3c5a8901b164600d4268808d145e07fc59840c38cf2134470689e7138637bc4608aa280fb01f400380c303d23c3402f8ad70c8e4072061c07d00be038407380e3018603e406e863f11fd037607380e300fa017c0038b5103d22cc406180f92a2a037480d8b4f006a134456b8aa5165a053c8958a4d2be6064405991d481cf3aa403e40e380fa151c5988aa520362d3c01a805f01ce2b5a070c07d01c23aa459840e180fa406c5a7800716a2017c56b80dd2e0a452455240c380fa001c5a881e900be030a06ec07d000e2d4436081e900be19cc2a380f901873a9caea407d80fa030c58040d593e6257c80b87fb139e36840de8b90818703745a888a101c2525c2f48abf07d254d406180d527021b04591805f15ae151c5898ccf14d503860618b4f01aa1b0406e8b512702038c070889d1405038e06a8b1301aa2c8c06186c10a8e03745a8938100be2b5c2d88ca32846273206ec0c31646017c56b80e9157e037407140e981d2037601a80c3011a0354a4b8aa504c62c8c33c805f15ae5c145288a1701ba4df459e9535052a16c458b85f71629037606188750d820372074c0d510ea030c360805f15ae2d3c07088b72ec9038659180c3006a017c56b8aa516262d2c89589e51bd1035606186c1164600d402f8ad70bfe03545a8867901c2585cade8b4f154a039e8d18b4a81c3030c36080d516a22c8c02f8ad7157e038452280e3969e26c455240e180be030c36080d516a22afc59186790bfe00d42688ad70a22145429d8549012656ac2578ddb01c22d3c4d8940481c3017c56b8401011a525c6248263069a45f444040d58bfe00d426888a127023e7427988fd0a2226e41f4890717be2d245a78b4b04c6511a061c0c3166201f458080d516a2181445c803509a2017c56b8c7320b223f446283890a2219644dc84a307525bb2061cae716622a9406a8b51046e01f4591805f15ae44ac4e68b130b621a1c5809059118a328a03ec0bd046e2cc405e8b4f011a2d2c06180350b1201f407080e30c663e743398aa50b7a02f45a780e9046e00d42688625018e0e2493288ad1646017c56b82d901ce2c4c08490df01da024c55f8d310436424a084c035139a30fc21940ed962600d459185ab00be2b5c59e909521be1abc6f786f7013e26fc61f88c91302279449789132091039e01a8b230b563162071c07d006a2c8c05e8b4f115a16ac02f85e92a6a3aec62c40e1818601f459180bd169e02342d5803509a21d443ee833c818700d42c480bd169e01f445682370b7a2c8c19083390bd22afc55280c30fde053464d854f07fa03842df838b0b56017c75d8abf154a00d4268802115ae2c4c07185c30b8243cc031848301ce278c363817901ee024c72f90de81cf2e2c6808a89200e1abc5be40e3806a017c56b89bf171634045448331200e4254357809f16f9038697c8abe8187)) (q (ReplayFast.packedGroup 6 0x171a31cd53b2e09171e2e3874309521cac5b4883f10d60bec93145c7954a2d3c06e85c700be2d2431c8b4a8c7f091c552463b82de0d7c531405f8e86006c02f45c781ba25743a18dcf129621ac2fe84a90b8e2d2c5a78aa5169218e6535878b0cbd18de91a83be8c67482c12c4631805e00ac27c462f96aa1cd2316c3750cba196425885fb0be6478437e91868c57120c24380308c4f14042ba92fa8c4b22ec61442a785920a9c4184057824a015a311c483090e4c3c45d8f91106a48d45ea46158df21852310c59f1cb9187e1fe8c928c332fec2ce8fee8c2b1bec5c9431b9136394420d8121063653621dcd4172f56528a05ac8a5107e1c04381832d07fe0ee40fd80b486d70dac96e839c816b02d41a54611893a01640c489d887770eec41f85a5077d0eee42087310e6a0eec3a1853d04c5183e439849f28fd18363808f7e8c1308ec98c46058e063b4a2ffc23310bd046e147811a8bef1c04251872e8bdb12ec2c545eba96616122f4c5fd09522e0452583f714ca00bc28245df8cf216ba2ecd61f05d9173e9498a128b97166c6384273881e132c25e948127ee00c41de8273048a206427445bf893a04da2d2d01509d106b620783bd2086541c22b81ad1b19168e09f800903a2162e24f80308b0b4cecaf281a4807700ec0d2928e8af322c479a456f916215622b4c16d0bdd158e24d847900811566439849f18a9154ea5d94f88a972e345a5442b8a962a942a9842b0ab20aac61e45598ab210ac44d888c8ab310ac76f803b007e1e1cac487f7049a40dc1b38d192485154e2a58aa50aa65624653975f19a602ec5d14553994e39422a5c0e90a0e4c5a2a3cb17162a1e2c58d453b94ce49a45314507912e449ca0043758a0e19743e683748a0f1984283452f8e861cda295c72f0e6a1d0c4ea4529813e230a293c9bd11363acc5de8c628a4b0b5475d83e121e9013e2d88a2b009e1e5c467452386be2b5c8958a728a3f202c29b880e8a3b180c8f7941b00810aa69ce82a9024d14568f78d0e88d719d45d642b7856e14a215ec68708d50ae615c82bc818716f40614511801a0e72228c75708a10a761b3829c8a1b0b6c83140c98cfa0322211c40f084503062fe80c087d7196c1f54319914e0c621d8c02b0761022e662808a89cf226c273421d8e0208721bbc32d06ed0c9644d83248a1700ac48845058c5e19b227fc62f0d7513e6317866e89eb18bc334400b8c5e002a004c62f00110496317812489e718bc29544eb8c5e149a274d57b1645135652a8b22899b147c59144cb8c9e2c8a25ec653164512ee32b8b22895f190c591411982322c8a08fc11f1645127e32a8b2289371aac59144998d362c8a248c6971645122634a8b22890f193459144838c922c8a240c523164511e63538b2288ef149459144738a3a2c8a237c5451cad11ae2d88488818716ac06144518e1611ba14ec2e9053910e62e78c42886f2184ba7443586a630720f6c40703d910ce3828a46886333bc35144278b7a2302212c4732479108e1b893e2884348ac9d440c19ece0302205c3cf09d50ffe20d842687d721b446843b7907e2a3a18cc2e906310ed61b7867e87670dc476043b185062f821d7cebd28bd0eae39e8be8875316ac30f436d805e0db21cec36b1a210e561ca84f880f71d2403d439998ba03721c7c2e119f10e2e45993d687130dec81a419b908a066a1c2d1ef2b910e0e20b8d6486ff0dac2ec421da57e08721bbd2cf10290dce1be846a86ab1c14274422d8c2e08b21a8c8a51a890d3e37f8f8486870da4833433f914a4aba19ec2eb09310ce64539298866b17f4872433386ce3552198c3691eb50c961f88fda864342d47a3431b855610d218bc8b31f3d0c4e44d8c3a861320fc9b142f79132303a177c36919210b86452940e859b1d0cb9542b186f63e22151c60f19f50a7e0178c40852b094460642858f6e289a13fc897183109be07480a884c71914591423d86ea12a430b8a4b0f9908ee38087032b6508de0598a3e80ef51cc03b422b86b229aa110c34306ce0dbc80e4035806a1afa10fc0352271086e01a90bc840f00d4ac14205806a522a0ffc0350c4507e601a8b3683d300d431341e3806a0e3a0dfc035158906ce01a88bc833700d45b04191806a18aa0b7c035163105b601a862c829f00d4583414d806a2aaa09ec03514e104de01a8754821300d43a640f9806a1d4a077d1d5082e3c02042c601010a400a076c10b0c7103a601a80e9000e2d32074c7eb0756225c3d68dcd07e63154446853f2869001e9b480e716622b5c1968007164609fc1968007164612d43f58007164621145158b4f131a18dc63d856f10ce0e644dd40e79042228c3f593050e261b7c164845b216a1b4c7d1407f80fe2ce2071d4730bf103869d59744815302f421282f1000e038401d80e3069602a415183bd078a372409e812481c70384071803f017a1094003842305464e841a6953501ba2f3c28c80bd05e222949ae95892089038e01d803f084a0bc4003927128be0a9c21140e185e2001c21280e101ce06cc07140e79a92039c53e40e1806a0bc42128345069a1c7405ec42505e203841a580bd035a3f7c15181fb01c2491205ec2f1084a03841a580bd03560a8c1d98d48817b02f41788425078e03841a2834d169e00d48308b4c817b0bc421283c5027a03843e69245065a) (ReplayFast.packedGroup 6 0x3f5433c88d4921708541a98849145230cc12e8903a09a57ca10ac2151216311412e8353109228a46198a31142e28ac4ff83911dca096c7908b33166a240c550490b988a0d4c4248907945223f661988fc91ff2c4c2d886e691fb41541f0825d10da41343b546b781f61ada477d11b0e2913de56184f705322b6a35bc25d11fa0d4c4248a29186623fc477825d109228cc4f48a29186628c450b8a2b13fe0e446228ee510b2096c4818b330d6e2bba481c7d90e3a2cbc4098dd7037a046a47fc25d06a6212451989e914522e2c6198a2b13e62d045618b53155229bc5788b35230a1fec21a8c4521da19e45bd9799214e2e7247ec84504ba28a4619821511df3f5446a88d78cf2311246ac93d15a5085610a8ee491a3502454441a186fa0682464c37d031e0682463cc53116d09764de825c918b22f455448c187e24e2245ec353154e2a546028a9684bb476412e439b891e150490c806922d509765a88b3d0cb62d2c4228a2b145230cc580825d0b56096212ec9ff13e62d243ec8dd71b5223ac8e58de317ce4ac40cb828f04ba0e6c2ad48b990c201a4715830f04d20f6245bcb0309da472a459c5ab1ef1175e4248a29186647945c5815f08020a645c19081246e195c04f85d70f7522b614896cd15aa4f946eb47ff9d761ffa2eecc3f025a43cc2ee48ab91861a22451ce7915ad054e33d81530d911a264858b7b014a1a22450cc3f104e0c123f4cf610fd122765c98711062111ae2358b2e91331bcc16b8b74912f16ac44ad315137521466328ab484ef22644578f6f04ed0f9e1f392cd039a30d238dc6770e3510a63798a2b145230fc4c689bb1a02283c2e0863505ce3d5c247902885f70f9c1758851196a2e8409f858484ef399c08a83e705d63b8c13b82fb25da4cec214800900ad220e402875710e62c02440c84510e719e42d58a290bce4fca40fcc331716207a096c5ab187e04b2414d2ad16611e560ee85ec860b27cc41487fb187e1bcc83890c113760b7487f85c5060a54820e0c6f30f2a0702096c98d0b8604b43b0458d8d8a179c2c641c183821c5a438d109137520a66d8882890df53dc2f64653a112194c36448698976127ca18485b93fe27cc42d8da890bb54ec65c485ba43a23aa42ccaa71b8e2a8242bcb7b220a4424b8747f5945230cc5188a17145627fc3fa4855945230cc5188a17145627fc3fa8b3290a30f9c439460f8c1e12ec64247f785ba43fc3fb42db838616ac379884b243628ac16d82dd13e630fc3fd8719104e43fa414c7fb11c1209e2d5970e8bc31e1c65a87170e2a04a42f0406d80da4702412c58f097d207e8e49478902f1f5c6098aec902b2c0c3798afe901b1a1c14c48098b564bc2287c50f16fd200658096a515491f6e2d58e048a3f147c3ed47f799d21c623fad07102351fbe4f98c3f137633a4601432b8b520caa3f5c11900611f7624c80408f6f2c4c3db8aec8fb7470c40740cd8b56408a050c691014203323e5c1db026d0946128808c8f77446c83a47b7891e4d023d8cf83108d16865828b5316821bcc2d0478f8e2e377406945a1908a28a46198a31142e28ac4ff89f302c241d40698ddd060a15020b0c717038a06f42d0811b15de3654581411b9bc6472c3ec855502c2046a2d0c5a116091dee5598ac31582477c55a477796062c148b38af885f304dc17c477598a61d2a3b8c2db118d1dbe5d185ef098602323b6c1bd263d1dae43e887907fa1f5c63c4767a24a41b4420475f8e0a146c3be46af8d5e047c7bb475b95462a9c8df8fce8eab17ec8a5475380563b92275d32b09d51d4616b91bc8237046c5f3474d94ba2214567474ba56621e433c8b0e8e8f19e4b6947458cea19e458e47418cea328a39fcc6b24da2c3a39ccc6b16611cc67df9649064508c600f810904610bce0fa82f28e5305849a347278cb603746b78b330e435804622871d8cf232e238dc67b16f51c4e2d5969884f32ccc13c8b2e8dd700f451641f9908a07e236fcc6b18891b5627b91cb16291b4637f870726a51b1e241862b17f60b3c3d895fd08bd08a611382290e92007a35fd2bf292a56d235dc4730f0511960ed886908c91ad60458b848d5f04643558fe509d11aae23b87050ef91a9e4589621085e3ae4a6042bf830a0afa351cb1f0b8d1a6e239962a8d331a5c99586948d2f20fc38284e907851a561249633246a12bc8f6467fa2b61722337c6ff2df519b612787f70efd19a699a887913fa21ea333c18f0cc248d431583dd2e911986240850b0c55195e3f08b0c8cab4cd47af8b0d10f1194e99a8f5f10f21f7c85546518efa3344239803081230244902464f98663f14b7b464d90f237b436241c78e2a1c6c37b8269038d0fd61688cb511620fd2325c01b0e924d3c14082308aff15fc3ef8a1119310c1e4f98c7b060d0f363e6818907be0f3215fc0b10c160afa141c1851cea02c41418ec302ed192616582832bb9186e4228a2b146228a463d8a17186621948d5880b266a09945cd43f587ea186a1a9cabf01ba0d4c55242b9914a0b449798f9118b5099e341868110ee203c13391e31dee0ae2323ca29186619e41d0449b87ea01620b5c0b1030a5d640b5849b02ed0246887874905a20242322c89b21f2198c162841d23d1190e2d58d2a86cb16c49599135265e4b641b28c168c2f185c146464196961e2c5a745c79266))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a01cc0391fe209744238a291a022e2c6198a2b0186039459882c1125e5af49d9908105be100468e8f5d009a195c31480951502446c0f5887085833fc44238a2916622e2c6198a2b0baa0b04341868116022b5c8f293b321020b7c2008b83009a2dec54481eb012a44243dd42c19fe20b0211fcf5f0caa247c09640e580723fc412e8847145230cc0618b310dbe10045f295f281872d2c59e80e5018600e47f88847145628a44ff8c33047e2d221d3c5ab1f4908fe8e587d907fa17fc5f34231908e28a46198a2b13fe2a145458de30fb223ac95d878923ee19e43358efa81cb2d2c01c900d145627cc06180e5157a03ce56097011529039601c825d201a28ac4f980c30e1228cc4f48a29171630cc5188a1712be30fc1c88ff101ca2c040b086830d0203cc61b8b3f14d22a8c543887b00de1ab4203910d10ad03ce5148c33145627fc4f980f3223e46fc553875b14ee448499a87631baa1d940e081bb0ab503ce515895f04162a2c5e58a6c81cb00e48068a2b13e6030c5148c3312be3fc412e870901ca30dc70a8c4481cb097438486df188a1024203867910b2227c38e8de30caa0b5c47692c31516062c8d88cd68187097407280c301e641340ca40f38072030c4228a2b187e03cc55e8ab5152a296c53c806f04575bf40c540f3967a29ac07988451456257c1158bcb154908ae01c8a8881e7030c58040e58072030c4228a2b12be03940ca80f316822b0c5468b0515522f2c537419587c20bac43484bb093e00c412492a9267610f49d340f384ba030c01c8845146627a4515895f13e603cc0ca8ff1157a2ad454a8a5b14f201bc0e1979903164a5c77892fd10723a7c87f419584ba00e406188451456257c0798ff1032a2114515895f154a2a2459e81c3177d06564228a2918664c0c5c58a2b12be2bfc54d8a7f14c25c7416b8ef102be47dc0ca865481e72cbc55d8afd14ce2a845e58a8481cb00e412e80c3108a28a461987570722596c43e83fd045603cc0728b0484570bac5c292a929663142072cff1113e21145148c33226a21f4515895f01e6039457f8ab5153629fc530971d0caa102416b8ef1032b23b488d8cd6818731140408039120e403201ccb4b04ba00e40618845145230cc8268b8b145625ec1018195042b08ac55f419596621a043418ad723ca23c4473893f12462afc0abd3b321020b7c200815681875b1401cc03906f6097410a82eb01a634fca598b8507fa20a434c403986a621245148c330072030c08ed6012dad04364638b04818700e410a825d06a6212451989e914522e2c6198a2b12be30fc1c88b01023a065434186810186257c1a98b4115862d4c5548a6f0de60b5c03789bb086a4a5c91840c384ba0d4c10a884900720e44580811d145630fc4af8a2918662e2c51989e9032a1a0406184d1021a08c488f8aa3154e2a548b1885b135619a2118c21506a6212401c839116022d2459e820b945627cc3c487fb0fe906561a9816116822b0c5a98aa914de0b5c43f806f046a489c707979910f209a43f1910a82c30d4c6f18ac114da2a9c16b887f046a383cbcc82691ff5047651589f3165e2cd4599881315421fec42a410d86a6212451989e9145230cc515898d01e6039433c8de3226a0ea42c6403984ba08541a9811d1d76058448b8757109228a46198a2b12be30fc0ca86830d022c0456b8b4b23ca2a9401c88e72032248c879810c807309741a98ebb122e2b5c3408683109228a46198a2b23ca2a9401c894d2daa25ec4af887704160e9c59e83c920e208fa0cac11d0d6d05861a98849145230cc07286792be503961a988491456257c57e85ab01c904763ab821504ba0e44580869901e70d4c4248a29186628ac4af85ab01ca19e42f38873025a21e448f865681cb0d4c5978abb14ce2a845e882d71c1e1c445ba40c384ba08544228a2b145227cc6198195023a030c1bd80d31faa19e425d849f00620b2c0eb823081a70fc41758cf30bd634fa061c215108a28ac4f98195145230cc06180f30ef65804580956117061aa2061c25d042a030c0ca8845145627cc072811d146627a45148c331462269450b89ff187e05b41c88b0102c2109c48d80d282c3211451589f3023a28cc4f48a291a0230cc6ab8a391d2236aa069c83701a621e40b08c3681a7034c7148b4114de1684bcc91dc84af249c497419587ce06541bd8215003e042425d849f056200c4b0f825687cf0f9c12e8845145230cc48143e7832a0dec10a801f05d633cc1f38d3f29663b145c2844102125e04117419584ba08544228a3313d228a46808c331462285c5158c3f13e6080c1a980c30d323aec2a18d57032a24bcb5e91e5122e47dc2f3880711da2e3c3678b1114c605f4278492fad665762493d6bd1c8a21dcaa941959d760d4c5c58c33124e24bca9396b30aaa47949d9815f11e20654920492f9a0230cc7e695d8924f1cfc55a454384ba08540618699108a28cc4f48a29186605b42a1891b8ce6245248bcb2f166a2aec2eb8ad2922b17bc2f984e312172fe413145439c8a150a39fcabd152a296c559806f249d1a661f084bb093e1ee401882490596072c34c40c3960221145158c3f0e7e42245378a670186297a39fcaa11552030c54c4215842a311235bc3530581085610a86b712162e1c48a825d0e961cfc43b95f2922b198c060923e9223) (ReplayFast.packedGroup 6 0x30cc51580171e42046c8fb931d021a2b5c89489ab0376216c118c35f14d9043612e8039108a28a46198065002e030c790811b263a47dc5158ad7225204344d581ba82370dbc1f0840f13163c5408c97490b1504364228a2918663d748fb91e516f626ac515895f187e046c80c810d04130c1453641bb954e216442d411b960625a438e885a818721145148c331462285c51589ff12be27cc5998a6715422bf4061835f047d019612e8039108a28ac4af8c3f1452005c032901d023604c41f0840f13160bc4954805302af04642c5413191a2572ca1c8a5d152e49cc707411b91a2299c5508afd150a070c7058d8a80cb18fc03240e594c20d7c54d406584ba005c01c8b31108a28a461991f700ca28ac61f895f01ca1a0c56b91e516022a94535810d85b2406403782350792442a072c845145230cc8fb8a2b187e21f45528b0115ae44a45359071222903565d28b0080cb0f84178869900a70e9c5804039967a18fc12e803900a61c845998a670fa2204c5698aa101ca3cfc1af884704f2458c5158a2908ce14d461980d50726472a029c63f0072575404b825d108e28a461986df07fa00e42de801701f613440868ad714d6211c5148c3323ca47dc7ae88ed225228ac51989e91a0221744c8895f10ee2a9458982d91b4213c40298467193d014e4f9871511de20dc032915300a504361b785fd283a1d4c64e41078d0633fa01cc01704ba262c78a8039020e234201cc0170072211c51589ff002e103c1789211046658045f38726820f103c1f0836f2e923b92072cb3314ce1f445508be706be1ec201cc2f1081e4aa4772401796962cf400b8039021a01cc072811b108a28ac51489f318661dec45b86a9020e2d2208dc0e5007204341f8801704ba04ec0db811b170e235c7ea411b9666204c46a8cdf1ba1039601c810d00e6005c063809701ca03ec4228a2b146228a44f98c3f134a30cc8fb811b15622ad455991e51eba123c2c488ed09c2236c00a82092225046e04b810d007201cc07d8845145230cc8fb8a31134a039406383571ebe4cd447688db002a2c046728aec81cb025c01c810d00e6005c4238a2b145228cc61f8c3313d203ec8fb80e515622ad455991e51eba123c2c488ed1eaa1724367813109e103964238a29186601cc8fb8b8b145630fc4f980c701ca3d7c99a811b16f6055c2008d1d031701345c14157959a2b2c88992a30376442208dc84714522e2c6198a31134a28ac4bd91f71ebe4cd45bd88ed11e2247c46d893f02ae00545668ce51595043600b8039018e09741a98ebb108e28ac514895f18662e2c08d818b1faa19e4622810d117a22b4101823115822ac411fd0190609062e12e8039018e005c1a98ebb108e28ac5148c331716257c08d818b047e2ac454a8ab5203247947ae91f720e244141e481c51d4108fe0c5825d0072031c00b83531d76211c51589f312be28c44698c3f10c208fc80e95cb287229ec54b8c611c1638ac811970f20ea0e6c4c2423f84ba005c1a988470072031c75d8a2b145230cc5c5811b031603941018231908e28ac5148b8b186625ec8fb933502be23b45bd88f11306247c49f8157152e08fc56640e5945230cc33c8c6b1f9a0394276411b95762b4c08d815f08022e0c2ea804c83170d4c12e8847145230cc00b8ebb0072036408d825d01b20d4c4238a2918661b7c0c5840104272ae4af9418b84ba03641a98847145230ccb5995f282374b245878687122d03ce0de8e1e802f2d2c00b8b3c804f16241334017804e00e4063825d0236005c039837d05d6317cb7c8d3f036e018c6eb8aef1606084c6ee401787220d4c8068a2b13e61c2400b8b010462062c0794231945230cc515835310b203944508ac0802f0d4c8068a2b13e628a461983910b7a08c4622835310b2227c73080171581046e0138039070e046c03982eb18be5be44228d3f036e2c0451580631bae27cc577878f042720dc2a0411b804e0e4412e8353108e046c6228b0104262b041058a94842709741c88847145627cc4ff8a31142e28a461980c302363114580818b908e28ac5148c3323ee4cd47af88ed119a2dec4c189b3047e216c553411b908e28ac4f989ff1462285c5148c331e42030e59987d110262a843fd8be71ba2065c08d4027804e2cf2040c0e51601009e01c825d018602041a98845145628a40138c3304250206061803904ba211c5148c330102084c0c58abe84270f84a018c5f0f724de442f833d26760ff491a85a318d61a5c995418b84ba00e406180810722031c0c58c45108e28ac5148c3323ee4cd47af821311da2dec5528983047f257c61f82d720e24424b8790751172446a0c5c847145230cc1c880c7113e1c7407287d70316084e53f80171535062e63583fd07c2320a040c847145230cc515895f0722031c4308abb150a009c55082d70386005c3ef8cbd185e1e7478e4027987e27cc039808118be2ba457e81b72225005e4238a2918664cd45c58a3111a6285c51589f310c20b5c8c281c3031623b4630813513060f6413284f1004e084c4088de109b2005a061c3e10072097434c80c306a601cc04082eb108a2c0451485ab074e4a8c57440c3957e211c51486990722025c07280c3160103965148c33145619e411f40c398660f848138c450cf221b43b5409784ba2cc201ccb4b167a00e455f4053812e)) (q (ReplayFast.packedGroup 6 0x1d0c1b783e1081e262c17880031e2a079cba48f2904aa016400681f50222507405f929481f7580412140c380aa005c00080fb0186575406181290e8604d4a7441298f661bfc08ec5ed0976127cbb6853d095a1df4b158fc90aee4e5c131411b98aa0fcc22686bb08e63714ab1822681f7097402a8017064e03ec468901d1092055c086ca290cf230cc89a896110f903ee00086ff0f66005c07d874329d21cbc0ec84a7093a126c02c813f028a262c0f39563254a13aa07dc25d00aa110c5338aa123f22bf202acc45012e19e47388c4500021ecc37f80d507ee034c4ea877f0fae234438e805481a7424425480fa80ab00041fb80d511a2043200bcb4b0002097400b8ff1025221245148c3300aa046c098811d07e227e406982eb087a0efca59952d0bd9046e02a83f104ba04a400b8001023606542f6834f0b4e077450285bf257d046e00080550dfe1ecc00b8ff1109228a461980970cf231ac43c83fd0fae1ad4af9405584ba04a400b8ff1109228cc4f48a29171630cc515895f000206ec0b0809700aa1a0c340811b0cfa2ae436a902123a2298c5408af905ae101c03792db221a21b45bd81b722123a0208dc09704ba04a400b8ff1109228ac4af8a2918662e2c51989e90376015434086830ce605840009601023613445808aa51fe221245148c331462285c5158c3f157e1c2c535806f1b16172433f85ad092a4cd483d41bb802e00043d981610bda127caea81978dfe1a54240850a82c304a400b825d203a3fc442481570103020455f415784ba299c55087db15f904a600083f7188a04a400b825d201e04c67908b308253005c000825d0f661bfc094900d145230cc07d84a90a561dfc3eb874b188904a600086ff0f6603ec254894b0cc6125c62286650a564d64275410d84ba2a84148884715a628a447e8c44802f000400b83f11182540c95f83f702924b9200bc20300021c2c12e8353002e04a40988849145628a461f895f13fe30cc0ab810d0cf219f434186811572408458a8a6315f21b5420387d900de288496d88ed119a09a449b89b30392172437d81972b2e1da20abc353109228ac61f8a6715422c3c6cc8afc826304a412e801706a6080c00085c7109228c45148a17186628e4aaa87271662009c6f1412984ba005c1a98001012e03544248a2918663404094869904ad04a633c88b30dcd035637f87b321f603ea00bc3530002097400b809701aa21245148c331e420434339813102522312098c135026104a600b809706a621245148c331e420004094813583b217b2094c25d002e025c06a810d0ce60d4c4248a2918663c845188a171456257c61f9601040600040988ebb116e4e9413385870b122bb43a181290e6e11fcb3341298f0e3214405812905163dc45cd413187c2183c08d874310da17b430282cb2e260db410083bb025f10f4618411b82da2452086c353109228cc4f48a29171630cc515895f00a9035600b809706a6080c000895d109228c45148a1718661b7c3938de3014f4574133405582c22c0200bc0970002005c1a98aa500aa06dc0ec806186a64c544248a3313d228a46198a2b12be30fc1868311026a17b433c8abf0ca62c0202ac001002e1bfc3d9825d212253a43a1816d0a7a58ac3be87d70aee15d438e890b0be1005e4ae80fa80032d2c59e8017000240fc02a81b71bae2d2202ac00100aa005c81f95a905d20fc412e87f910a61ee40309379014e0744138853f0965029e9bc888703c21c14017878309ea11da032c2a916aa4e72030c3f1002e1fe43dc903f2b520974bb5837f039a211424f853f110e28a4382875f186650dc3eb925d0e95015600b800100c20d9c1748065068e3f0c02a4065a07e56a43319579016d018600b80012b5240fc0e683f12ed6018c05b8b010c8617b2001c40f2421000659e80970006000400b825d00c24074b008f13016647544228e151462158c85980a680c3025c001801700020974b00806115b21e243358acb170e21e433991792d6501860019601012e000400b840f05e249749088233108a28ac51489ff18662f9cb7a40038002005c12e80970072000c03280612039028e05993eb057e475489e4061818e0c9c4228a29146630cc68089e923ca3d748fb80a3160254ec5898e9100c1028e4228a29186628c4053867301462c02053c0b3134a42c42fc860b096e0352051c0b323aa28041b8887d10f20ff43eb9465283a4c644be876708ee4fac6734003802e000404b80c7064e03644228a29186647dc03291e51eba03ec2688c45108a28a46808c330cf22c4c934836500063a8a032c0970002005c56b8039864e0e4492e80c31c2a19e442287e10fbe0e7c5148cff1a0205745ca4001802e0c9c12e803900ca2cbc5348aa315fe364c037835f145628c4514949f187e257c50b88d31866000456a80c3186e2cfc6f191cb23ee1a0c67f91e30526046c543867f0d5a443449a90fd1b2e36cc2d690468003364c5198919145230cc515895f187e0d7c03780a323ca3d746d082d923ee2dec47688f1046a383c49c88db121a0f240e48b9f1bb200042e480a70916484a061c40f13160bc4954815680cb097401c8017108a28ac61f895f13fe0194061901d0262103c1788b01242208cc086911f17ce2a9a086ca2b11a230fc105812f04562a2a061c25d0072019406188451452) (ReplayFast.packedGroup 6 0xa842738ef3216a154a02cc027000200e4728889b083622342bb8aa510ea3acc8a793cd0d86015e1d9803a80ab2bfc6c58a6880772c046c58a6a807300ec02a800100724764a9a8027154a462c08a85310ffd0156000803911361d5401d4039967a009c02a8001154a00e427387872a6a134a02ac001229e00e2013c0011136009c20d805101c20bdc94695eb1e46475482b82f480a3394444d841b111a15dc02894f10ffa4e1c11b82c529fe2ec47de405191360dbc20d8e51111a15dc75993cd174601e40b48321068a4c6422c91e70f0614fc62a4027804e2d2a026c6c316e9009e013803b800200e48ec953506a62a9443a884b145600ec3618894807728ac552811518221a7c1fe84152412214475d8ed6807300045988353108e28ac5148b8b1a0228cc4f480392a6a2a9408a8897160100e661f8353154a226c08a88751f2e1b0c5de8ebb160200e4588846b137500e661f80cd08722afc844970f02a600e468f8b12807340b41e48ad6804f196c000914f0a623aeca9a8353022a2cc44238a2b137616c40138b13229e139c779889b0bfa198c65587cf194e19147f58c88804f0004273878715da226c3358ddf06a609d200bc37d0312020c08040118276555c0d392aa80032d4412e8001002e00441fb8027214256a481f805100c607540ee88870a2221145148c330072127c4228a291866190c3bb40398f8e1d7c2f687d70e95009e0008017002209740398027007221145188a29142e30cc5a5803b07ee013409b960115da36ec3c3879527a5013601d837d11aa127cbd2403b86fa0fc448886bd05d6317cbd285851a7e00ec01680568073005c00883f100024e240ed95030f5220fc97b8063108a32145808a2b0e6a30fc6164027802e0044039837d07e2031c000825d0eae0fdc013803900c204dc1a74039908a28cc4f48a29186628ac4c680390cf2179cb2a91350d921d8409588730b0242aa01cca29186628ac61f8abb15fa2a142d583570b86018c18f82eb15a64b243438446804f0fdc1f886ff0f664e240ed8f1b257e4bdc848853d09422dccb1584f51f9215dc73f826280232d2c5c380110072000401381352baa000401c802700ba005a013c09700220c9c02c803900020974013901d00aa2b2c53d88450b1228c450b89af01022b646f191cb23ee041a013c059012e00e40008203004e580443c887b108a28c450b80a6804f1ecc37f8061023900465a5835318a6025c02c825d004e40740088039002e17b412d835316922c0455288490bce47dc6e191cb14522e2c515895f187e031c54490fd009a2afc8fb93350d123fe4038970f221a4422026ca3313d228a46198a31142e28ac4af89af0d9e258485582d700e204cc18740278072005c000805d012e080c0088353109228c45148a17186601347ea8aed004e4c72026c35300b221245148c33002200e400083e10c1e17b443681d906da09145a48de3239619cc1fe83ba80230d4c01c8017018e000412e806100222b6c59a84f7158610042ea8849053228ac514868318662e2c02695608023000401c806106a6016400b825d00225752040c061026e4c42030c7b30bda127c0cb4011870e004402ec2cd0bd9004634c87b30ab21bfc9888849146226945768b310b12004408d85ed03b20b2c0e596b726990046008822517fe138202ccc4500732d2c06180170002097402c901d00720174030808102520dc448283e105e2108c001818913aa321439a84a709e9020605f8e152316447a030c7d115422b4c8c5925d0ee900e602c805d012e005c01c95d480bb030c12e8059203a0d4c04b80811091016612e80fb002e00043d986ff00b201744228a3313d2025c33c919080bb0b343a1801b0c0a1cbc308849d2a95016600086ff0f66005c1c380c306a6025c03082cd0e86006c302872f09360164308849d0312501ca39805d1f1e22cc0208849265628a47d2825280c3025c33c835300021bfc3d980c3109228a461988790fae1df429e90912eda06dc0308aa481872d2c12e80170186035406980d90e8e462c8398aa681b31f4455081112316314a069c001002e03541b880c3120a09743d980d313aa1dfc3eb813081ab0d4c06a8747012d02fe33c80be81ab030c00b800104ba1ecc37f80d9201a28a4619874b0fae1dfc4ea80d28187005c000825d01aa030cb0081318222293c6578e1503f1044643c90250e95030e1a980970cf2000406a85c7017f1c7413a8cc880ab04d409840179696005c00080bf207e07742f6801700aa02fcad494b31316000481f81dd03aa018c1b390a105d2097406181111c2a190c4b4411194ce2bf454285ab06c2380a061c7b30dfe50dc1fc853f09e902fe12e8017000202fc80e811101862b5c09ac98b05e2000c08f85ed095e0904122804109d2130430640c38222097402a80bf11a221245198919145230cc51889a5142e40740618017000204c4b669439152e2b4c52e8a7b15961f646f191f71a9a1624341817d056e203a098c98b05e2000c08c89d5190a04dc9e94129ad9a41cc56940bf8186097402a80170002580409480bf16622a9456b82d9160229ac1af8d93046a4e945158a2907920f2c1c984050806257c4ff8c331c1e47dc88290790332434c5a441298186080c12e8845166228c45148a1718664c7405391f28223030c12e80fa817f))) (q (q (ReplayFast.packedGroup 6 0x29c43a8069160254d455f8bbb154901a616888b107e20dec67b8bf1028a27440b38cb500d21a9a053c04d01ba00e46238353157e476401d80391ade2c043ab8805166254ec14c884915ae21cc34c408180b200e2034c2d111621d2466c809118aa38ea026c0dd007200ec1b7804d014e01a4a9a80c3062e01644598b01167a2c4c56b8aed0d0e03140118080818b0fc466e4081960222cc3609535154a0b64040861f27f9030e01c8069009a0dbc06e887505a222c401d805911662cf45988b01162654ec95182bd15da34a43a48cd9012631548ea8d3726920ff41fa8c6b03d20ca205fc8b1017e08e462a40bf91623e6202cc8b100b101a601c88b10f5a02fc3eb80690ab102fe8ec87ad014e0b444588831240a502c8a1946d107e1c1c661838307e6094a053c36f07c2103c69b406981ba4764121404d9ade00e201dc03911620b44196804d00761ef439e9099258201a403c80a700b501e645887bd0a8a3872034c8b10e7a42643de80691c99013645883f11a7233da01dc0391ade00e41968b5100f200e401d83f501ba0134458802304861562053c0a30121013601c832d16a200e403c803b014e48343ab8805009a2c02053c3f50add01364408b30807700e41968b5100720cb403c803b014e016c3e2804d0bd9016e16887491162336462a920526923b2c156856c809b00e401d80a705a21d244588cd918aa016c580953500f200e416888b10b5602fc1b7804d08be34dc0bc83fd018619e472a8c6a81872a8479f8c2714cd02fe1a985ab2a6a212c51589f31376269c75d8579154a0b742f0405b807200ec053953500f205340a7813d00b61f0c0268e5a814f0b443a488b119b23154661403b80f205b401c80a70076037406180bf1601030e458836f009a30842b185f30bde138c13184bb27b902fe5528b3d06a6212c51589f3187e54d401c88b10ab21e1c2f082e30e7d029e01c88b10f5a156401dc039241a2c042d5803b154901e601c80a51ade01e2052c18f070e0e2a03cc25900f200e48ec8b0101ba0c5c360808111620dbc16a894f012f0f840d640818b5654d44dd88d9134228ac4f889bf1096020404b8a691b262a8a04bc80504062a9406687fb104e0d7c5ce8a5f17ba0c2a040c231154d01e601c831723b20374a9a825906a6212c5158b01187e16ac4dd89a70c6617042478b7080d30b444588ed526924b04156859d18aa2f52030caaf1616048c3898a7480bb061c20c845c80b705340a7821f037e04f416b87c280b315643e285ec80a348d422d404d86de0f84207898b05e24cb411192111e2a5d2412a403981ba000600088751136009c0268039137a1f4c71a82770cb63b8ca9a903f15ae096c02886c311923fc44258a2b187e26ec16f82e705ca2af455a807d14b5014601c802707e200046058ee304fa0ce44de87d3207e226c71a8c110d3e2e6490493c50ad6414c95b85f8807301340008027064a0fc444d8115007213d40158149028a3ed4ad481a1069a0164013804d0002226c1928115007213d40a281a1029256a41f8802b1f6a302c7cb80c500b6210402892bf08e212740b68cab0bea1acc6b4405b907e1c8c5d040518002226c7cb804d004e0c9408a8841257e0c543998137098611f4212857109e500e60008027062600e41a6836700a2045402cc84b145234045988055962616c43a04051804e000401c836718163b94140827d0626453c19283f1113601444459209195617e4a7885cd1ad22ff2028cca70d661074b41404d8002009c1928c0b113604541bd8039009a13d401886490761013600080271136302c1bd8321083a107c020841507e20fe40a4883f2a065d5c7798fe11746222a01ccc0b06260faa013c001004e00e4026805500a22d2a02ac9bd1136106c1ff888d29e24264293813680a300045528027137a00e48c5804d109228cc4f48a291a022e2c5158c3f07d21c2c08a805b16622c0441390f321122afc25a8050809b2d2c000889b1f2e2a9401c918b004e26f4026841b1ca20c6c0908ca70d621acc94f82a11092116c51583c718aa42d44af854913da02e41d7404d8002226c55280392316009c4de83e90e16045402d8b311602527c2d5807100de01a44248a2b145228cc61f8b8b1a0227a4026867300a22afa026c1150b02175444783fd009901462c085ab0b8238a4788805480732d2c0008027137a014402d83e910ea00e436183530e162a9408a8849145628a45198c3f171634044f48b31096a016202dc89b1d76105429240598d8a161c71485811602422441385c121e62afc02ac6c902a642ac0bf89e1125624b448489911aa2029201ccb4b0002226c7cb85d5004e26f4028835307d22a9408a8849145628a45198039171627a4904888f1116033c1fe93c51d76153c598804d0b562142026cc3f13762c0484485c121e6119c55f8153065e067445540398002226c01389bd00a2329c20e8525058a0a1c33983e9154a045485f8a3313d228a45c58a2b131a30fc1a98b310b021b240bc845d08b60e1c1e383e12ee2081c0a989131602362c855402780022a9444d8875004e462c01c80592a6a016c02a928d15ae0b64026865b00ab0164000889b0072106c44694f11ca2009c5528115270e0c6c02e918b109628ac61f8b010b56362c413820900a9017644d841b111a53c472885770ffa) (ReplayFast.packedGroup 6 0x27cc63d895f20e237cc7b1922b1c56238487f85da804f21245148d0118664cbc4fb4023891217ca001c3df00a1000600189bd01ba000c01188af0001008e06e80231ade009a011c03900064764011403babfa116a011c0dd00b200ec011832706a6011c5438a8b14ee29fc379838c808f2cf400192cf00460c9c1a98ebb008e2c0c553806115b1011e1938353154a0b6c580402380762a2459e80030046063c02980471581014e011803b00a6015e8c58aa480a7000c0c7805305b6011c55a4053831e2a54023c3710715008e01d8a890076234400192cf00462cfc5818aa715b229b40e182d910962f4c7074023807623440118a6114b20b6c534402380064b3c01d88d100462a8c57f8ad50b560b6476340238076234440280030d82008c268884b145628a44f98c3f0382011c54d8a970b56486c50782e700f9011e4258a2b13e607044af86f303860b6c38c8717159a1e4c16c8da1215a3cea011c03b11a2212c5158a3113e630fc4d281c100462a6c54c85ab1b62123c00984dd00da1712011c84b145627cc0e08a3111a6257c37981c305b6008c38c8ae31b42123403c4023909628ac4f981c11462234c4af86f310c20b6c0e1871915c61c5c6128fed091a121414482bb1e3a1dc44ac400381ba000c6b780008007037401183f1000600ec0008059188e014c023887518160cb472c8cb50d86500c7f8805b00ae2a1c5428a8b14f62a0452b86f312dd015e01d80030046000402c8c4700a6011c19683f11cb221d43618c0b196a500c7f8805b00ae01a416f8ec680d332fc3a6405780ae2cba02dcac1157a2ad45588ab7157210a4425404780762a245a88003004600040298c4700b22afc1ab8b310cf20a6402380c480af2bf4599880915a5014e62388b105f5008e06e803b004e008c45887bd1e6a014c1f4956c80a72a94013802300ae22c43de8f3500063aec02c83530076014c1968e5911660f1c62a83f30a5a152456b805b0e76212c515895f13762a24851830f160215ec30a8aee80b71cbc9e1873680a72cc401380690045011e0238acc8047009c6b7802700460162026c6810fc632e2011c02700060d4c01188b3009a0ddc07480d2809b020401188b300060d4c3a2804d168e2c745648aaf1616212c16b8a2b14522ecc21c8df700b630fc6808463091e48048b8839111f501360408023004e000c026839107c2330c02940818046009c001835300762cbc5428b0f15762a8457e884b03860b6c16b8a2b1452432459990711a021bd407481411676016c34383910bb9014e1a98849004e201402988731605014e1a988491456257c01d8861008e2a6c57f8a7f156a205416b971d0e9e466a023c679109228a461988790fc644d46358a2b131a16aca4f89610ec218d42f381f3008e143a011c027065a2d4400183531096009c1968b31110600ec0118b4716b22abc54982db1615008e0118e148007037401c88b1000621bc174836700a656a403186431601014e1f888b12aae1f22001caa50072000c59888b10f7a3cd401d80530836396405a8c550a923f643e0406991621ef479a803b00a5015e458803b183e4cfc62a405396a2509456b4003807200ec06e80030a0e015c1f082f124ba01646b788d1109628a4598805316a1015e01c80030a0e00eca02808100ae00e4001850701ba201401d918b00d22d1c5ac8a9315c2510437982db03862c2c4258a2b146227cc4af8e1f11a61c5c0e085fd0c021e4c57b8a7523263fb48358c2480d303740408057064e01a4598407991d2004c4ad91c480d300ec8c58861284a19e456a8a7b15b2572c42386f3197228ac514919b0fca1f8c3ac895f131a30cc3c98c6b1e3a33fc41d81590c79015e01c91d7007235bc001850701ba00ec04094052316015c5a38a9315c2510458580618b56212c5158c3f12be35d43868f55104e43cc85190fe80af1d5c40296c9284a22045664003807222c4030805707c2103c4c582f10006025c1b892871e2a0d2c19b845b03560b3c12a40578102018406e8039064e00ec034841b251235bc92b8aa511661fc402b4069807601e40348b5080f32cbc5428b33161e2a8479f835d0eb901a601d8745203a2a5c56c8acf2316212c2d8877514520e7c3f287e31a021ca467f406181ba00e46b780e90102475c02dcb5100765b24026c03b203a2a5c5678acd2316033201dc03b137a013401c803b0f7a1cf496088b121320b4403c8cd90122315472c805a809b00e401d873d05a20dbc05f403b807200ec0268069014e22bc1a9806102de2c7455b8a9d01ce35bc16b86c31d8d0186053803900d201341a980c30b6201845a883771d763b1c06e4061862e48346b780e7014a0182053c03900d2013413f8b5080d3013401c803b014e01a4067816f163a2adc54e81151ade03a457c9107074501a6802806881a73aec76340cf8072013405380c3019e034c1bb8ebb01ba0d4c2d88ec6812322c41fa809081a7037405383530072013406180cf0b622d1c5648b5911322aba067c0e916a1030e0268590814f013401d803905a20dbc5a888b12802106c7a583fe809b00e406192cf0072030c457803b1626020434385b1014e00e4061804d014a3aeca9a909719450336343884928ae179c6298a2b145244d40968961123e193a062cac105322b62061c03b162600e46b780dd009a)) (q (ReplayFast.packedGroup 6 0x2fa076c4cb00724fda002c001000a2d3c5248b4b00c303a428c4005800200140708b4e80a31e94717404b8ce6098a021c039077e579491a856300671204131400580a62d4462b8043004a16f40028805154a01445988c7b245637cc7b188e1123a2e7450488cb22562b5c4c6895f13e617544028847145228cc6198b8b12320184544803301da10d455f836f081e4974a0e8a6b248a118404985bb0096273c06883c702f25c92076cc7b1be648ac7b18b9d1412211c5148c3301da44ec47140ed98f637cc9158f63108e28cc4f48a29186645ba019c847145230cc33c871d1b1e16e489a87e70aba00cc0764061908e28cc4f48a29186628c44698060808700942de8005100a2a940288b31100a211c5158a2918f644ac6198b8b24563d8c6f98ad7173a23844728a0901e62a2407d810713761bc4a9a86f322d600e447180430ce61a041318b9f08e610d49fb8abe808732e4b2d87d7008611dc3c28263049e158a083c2d70ee22afc230836f081e507207dcc330cf2363c47193f281e7211c5158c7b245637cc7b18b9d141228cc4f48a29186628c446989f300c3070caba911111c645ba028cb312a762c4c4248a2b145232bc63d8c331dda48ac6f99135008e20ec4248a2b12be32bc7768c7b1be648ac4708db5037a0c3441b88e9141a28a46199135146627a44f980612636238c2be40479a0230cc99786e4800b00145528001169e038462b800101d254d45a7811522562b5c196826f16261d4455f400580a603840128847145603d40298b51154a03ec002802522562b5c0838a6b18f63d8c6f9895f0eae20144238a29008e2bb402c8b130bf603cc02888630f4a1c3c4708ef122d501468958ad713e636e402888e481e719747b94051820e27cc02889bb01e616da028c2d70ee22afc93b81b700a1041e45d8106819f17ec1788383019d041e0b9846c81f7014c5a48557108d039e6808b8b1fe621dc7c6400596a2014c552800501c329245a54005800a009206cc8bb1eee20ac416859711f100164238a29186628c446988050b7a2a240e1911101ea001471740d58b3e42da069c7a11c5d031634390950189033e8f785ee819b2e2c6198401056621f2062c5b10d0e4acc9368d750e5244d493a86570a5233fa061c4770f0902fe51989e9145230cc5158c7b10c61e1c32640a79a0230cc2d88687256625cc99791351af502360468040814b28a42d8868723064fca02dcd01186616c402d872924d900163d38847145631ec7b187a511d2256c15d88e5132625045ce879114522e2c6198a3111a6257c4f981c3000a08348c281eb16f616dc34593f2800b070c88882bb041a07c4002850d0dee3fb42498718800706340014079826651ba02dcc3300b248bc95940599a0230cc2d8926d25664cbc91c82971af5009606e8b01167a009402c807900a6016c1a980a5022a16ac6938c7b1aea37cc68640a586be462c5988b5114d6029442280c901462c4a02dc05b00f300045568e6d155101665808b3d00f22a943db805906a6462c1af806914d501e6552807900b22cf203ccaa506a6462c1af8a6b0c3a063c05180af23fa006c5928b130126018c2d4821b1a5a12dc23f84fb0b26166402083b50062051c0f34025804a0372036cb7724b100965808001004a2014036835300f22d14551835f14d221149ba8a2b143e44ac05f925d15a901e6036835300f22a9402980a586be1edc4228c7d145628c44f98c3f2256269405291b723ba2b2c92e8a5e80db00040128079100a01b45a28b2f15462bac424912f145628a45198ad5187e31ec50d8c33171627a488b886710c61d5c07483c707a61e1c95e8b4709164d542f390ed10e61724357806f24b242ac21a8abc812f000459c8b6518663d7ca9f832b163501e6580809706a600940538aa323160d7c3a482d114d201ec03c80bf168e229423a82b8817f00045888b2f28a22d12053c001012e0d4c1a68aa523160d7c3a482d1014e03a4452841b1f7a088c1e39467277a29cc7fb8a6c814f014c5a8809706a62a948c5835f014e028c53540a7812e0094552918b06be2cc405282d10e9229ac589953b00f216a48db89e5149a1932052c30105fe3304b7e409796022cf4036caa500b321245158c3f18f6257c0298df300da025c02c406d909228ac41c883b00d9025e41b86f70dea408c44e40919176063c9ea851481030b446fc88bb06de017411481f725d247bca0d4025804a037203cc2d1070e192a038c3d500e2160a036c9f3187e31ec83889bb1be63d8c3fb40698166475428a4025804a2c02030c5b30b6a00a44708995117e124c3b64025804a2cf201cc1191ee61aba012caa50072014c576848f108a009451588370dee1bd44f98c3f18f61504a988df3172500964228ddd145628c40de81c513e630fc3f789a523ba00946d94039954a0184034805300da00e430e859f15121d2400d8e1b0a06130c6ac4069954a0184036806900a501b68c595951c36443c19d8c9280b3212c515907100b101a601c861d0b3e2a243a4801b0c4e37e2030caa500a6091c02dc845145641c402c8837107246da02cc845145631ec6f989f318fa566c47090c120ea0b7487f95fb263d014e0008b4e80a322ec168836f00ba08a47bb81f72b8655f2023c8bb27060b446fc87871ee61f5c7bb81831b2100e60e1906f1456) (ReplayFast.packedGroup 6 0x47820e1c45f08b6103c0f141b99176063ca14833708b601048f784ee830322ec39e8180831b014c01981bf06ea03cc0478805031a065c0d4418d86ea20140c681a9960206a4589418d8e7622ec0c681c3003a097c0dc84452901070e30183750e76167c45d85011a1213140d980410592000a0dcc8bb2b2a063c19b91ee831b180c1ba88bb0c4a0b446fc81b3031a3b340014197830e22ec2cf8196835306a442441978d42180c377418192920b3c32e87cd0bee20d47c886d309924782087c849145230cc5c59185086a48da047c0dd16a22a940798391038600cc36081bf0e16065c0fc805316922a2458081f7162616a47528849145628c45148a33146a30fc63d89ff11a630cc6808fc512323d8c7e9932f173a238401489f7125a247491781c5132a0604087887b157e0a3c100802115da35348888a6b0372023c04984b911e622fa100c4d1041229ac6458bf3092a1be43b441f780a62c040cb8b490d8207bc0fb8aed14d6211c5158a29146631f463d8c3312323cac7e98200811f103c45d818f06e2083c9ea80f7011e1162104c8bb2b2a063c24884990c560a7c02041978f56120c0cb862a840335345ce892d231107e6312873d2902121c3e6862283ef122445d818f1fde16742cb862b290248d448740f381e603720efc8bb0f56077a0f7c1ef090e1f320f7c8bb03bf18840ecc2cf0c55070e07a80328353068c51541918dc2218a0aecb0301922c52019c0dd16a22cc4029803302ba2c0442481bf1c5e55b45528a2b18f6219c1e3826d019230fc51989e9145230cc4af870b1ec606a45898b491512064492e86e114d601bc6048d96811b28a46198327021a02320aec0dd02ba2d420d4c8050eae4af429b85390d8a170433985ab025d05760ae8b30811b1bfc3d5808c834730fc6cc8048811b103c1788039011a0f143eb8779009621e20aec03316020574424805302e30324589415d81e60574598408d807255943bf877d0ca21aac127848107be02320aec1bf0e7a21240ae805280db49140e0806d2b4a08eca4084cd098e128423e415d946627a45148c33145631ec16880bf10c61e1c433864d078e19cc097806d03862a92036c40f24ba01b2097c03904c611dc2408ba90c6d03ee56680fb01922b3a079caa515ae44bc029403381ba00cc5a8408b87a6392a019c053025e40740198171166206fc4248ad7145230cc402808b2aaa2a944248a2b18f63d8c51989e9145234046198a3111a654ec5768b1316922a2489a90a71fa607bc4708b9d008e05540ae8db512ae1b342f181b909ae4712045c7ab0116132c0cb80f282e32cc455281bf09521cec677812f203a212456b8a29186628ac63d81910e7612a419382f1081e043421881a303522b42019caa516a204bc80e80531662211c56b81710066070e5158a2918f630cc0c8cf6316922afc7e98f2b038623820b8c1bf064e103c424810d02e20edc73c417185e209ca019c033166206fc629808b8cf21eac37f8c6b10f2596c1fe87d719a2022c0ef88191fd22ea41ef83be825f2a9402982d1037e1cf40c881f102e221240ec84ab09462ea467e8b51025e08240fb412f97525204168873d0c0a387410084e9078657941df907f025e09520eccb51037e1cf442481f105a207e441f843103b2080425e84cb006107e64248a2b18f606fc74b872e82e32d440df819103e205c44248a2918661cf425489a905a208240fc883f0e0210c427481d90e46272443e887907fa1f5c1df882f0b365202104c849040302fc59841f98e7a336c0fbc4bd0f9905c64d4823d0e7a17f46e791d312961c043e686fd2d0e0d6c2f986eb006248d4265817109fd06460df873d06de44bc0f8840f05e207e41008191095226a4424843103b227240fb8b3b16b22c7402781a30e024cb42748d488347336ca0b87cd02324fda0c8c207040207e4207836f05a21cf400f8191045e0b1c49d81a3034a082439284ab094652041d5800f0781082639e85d314961f3437e93190e5d081e178840f06de1cf41e686050bee552c72093192b0e1cbc00784ab0755080639e86ff0f5633bc30285f709560eac00793f683f30bc4207836f0e7a4974a0e932d044633f42fb8f6b0f9a0f7cb928f15078107de5148c33064e21f489a8961166107c642381e7945644ac56b41e18f0e331a067c0cf081e070426395a48397103c713403b9176252416783dd007505360a68fdc8393103c178925d24b20ef478a829b08b50716917933311d9070e7af8e6e83830bc492283832c2906fe00280dc8003000431841bd800219020ddc0010a0906ce00084f8835b000429141a78002151a003c001000d02a600080a8817b000405e407f800201fa0d0c00113590676000865e83370004228419980024c5a0cac0010fa9060e00089ca82f30004b28416f8002321a0b4c0011a8d059e000958c82c300046b94159800254fa0abc0010335053e0009508829b000451b414780022d5a0a2c001036505060008ac6827b00045564135800229ca099c001161104c60008b38825b00045b2412b80022bd2094c0011635048e0008670824300041fd411d80022d1208dc001152103ee0008ade806703ec01c923508f200ca002c0051679044678f85fd12520444444876e82232f24acc41078002218c5a240fb899600e48f6824901e712f401840bf8cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x2a420d81c1194e52da01ac015154a002c01a8849145631ec43383c700ee49149438ccc806b001400a841b154a002cad28701073228ac89588a2802b2a945a88015203a017c598800b11a200cc4248a2918660c9c05680052baa2c4ca9d803480bf005400588d1006605145a895d50fe6072200ac00b048e2d4400a8b31006621245148c33225e0c9c0568005162654ec56b8035ad0a0324b8287d701022c0200acb5116620014193800b073244bc0868ad7081e0704ad28479099a1c04263805b20b615a2005c0531662031c0058015009e2a9408a8035000a028c55f8a8905ae211c8989151145228cc71780d303a62b5c5c589e90f0e1e2c5a4805f1626054c8168d1e80bf1bfc3368415194e224c5d1818501622b740bb94b109c619ba027cb5116622a9401a80a3157e2a2416b884703da454451481d318663d7c8fb80d3173d00560058015154a017c0278ad322622a1202fc41b06e202a492e82f12742112c76e81fb17463ffa027c00b002a2a948c5841b022a0dc402f8849145628a4027912b1a02112c8188ace80bf00cc55280572316106c1b8939b29b2427415589ef112619cc71493ed01d9015e56d913115190056005805716622d4400a925d1092017c0b88b0080bf00cc92e8849145230cc0638647000a2c4ca9d96852e0a1f5c0404015aada002e0298b3100f60e4406d8aa5022a002c1a980050e16080c0638033014621245158a31145228cc63d89a51a0227a47b18863192e219c72785810f4200a446588e5132a26cc49188df002a03dc58080f300be09ac5728675205649a207bc8491456263461f85ab293e0c0c2e0815b08ce144a079c70b0b7a1804351826b15d903be2be86770e3642ac9aa8b9c80f701ec55240eda25e2b2a06dc053154a036c59840e5973a2e6c334880e81b7002c0198b51018e0d4c5a58849145631ec7b18a3313d228a4619919923ee2afc99a8f5f21562d745cf40a380662d2a005c3870066036c43a8115154a106c111800b00f602a4178932d294a3b74aa58ba300821c1444985210ce61df43c380a3004a1b0c3da93f70206423c4bf886281471c140a6400b883604541c38033014602cc92e94d9046e5694a638ca7299a52c4238818502ee0f8c01284e31e5e002c36580f7005a086414140db954a2d440638b31108a28ac5148c3300a644ac56b925d162619f41d040bf945230cca9d8878815b043459840818dfe103c17889470492132c3f593f680b32c040b88b308067020402c803305c20d4a040c03300b22a94040918b01b902060198353069a229420d80e901520b447de845d029e050c0b780811fd6223a040c2d1114a0cfc1a884752e1a02b202cc0dd154a0164019835f231629ac45d82d100660d4c649846d031e52ec74785970e7a00943098ecd216a55f202cc0dd00b22a92036c0c910890166019835f14d60164019918b00da0d4c0408b5116022cc4aa18052810b03ec5694081840e01ee029807783ce211202cc03323160d7c0368353004a016403b8a6a80b32d444228a2b00a6016459e97072a6a0c1a02cc757108a28a4515880522562b5c5898aed00b203b203bc74902a101b606e8aa500660d3403688bb06a6024446882d100ba20141af813500ee1cf431280bf010a039403d801f15e600c49ba848680f7167c301938300f6020439680da810b1cf41ba8e93070901de019806d06a60d3404888d1004a033c099406d81ba00cc079807711a21cf4168806d01de2abc09e8085154103be0198077048d01b60368aa4817f07d40e7406d80660d4c079807711a202fc207806c817f04cc019407b89861314a5d95a480ef03cc0198353069a02cc92e80ef00f62abc09e8aa1280a1cf41688077010b02fc422407b80660d4c92e80b301de021406380f3069a20148c5807700f604c49ba8afc80f7014c0198353064e44cc570810d108901de50082d10e7a02cc2b185f900f652ec2ba84c70ace27bc41787cd09aa01da03dc07b0166158c2fc82d10e7a569483b84c70082487c6b08282826706b469340f3954a00940428247006502160198353069a02cc859925d1a7a15cca5d909d13de02140778563076601040dd82d1029e39d2077c35323aa03bc8c58a96811f1cec2fe894b09520524281859b037500ce06e8053011e00cc55286ed03e1023e0298805037e1c2c019811501d22a9404780f316262cc401d884a81e72ccc58a86750b6221245158caf18f626344678eed192e18d429992bc811f03740298033154a229440d81f080b7130c7bf404f945644ac5698ad9159e00ee33a804e806703745a88aa501e6023c0198805031a04cc0298173108e28ac0c08053037e211c5158c7b1ec628a4402805b08261eac01d4173811e04cc029880502e606a20c0cb0103462c4a0b9c08f031a04cc02980f3006606fc4028849145628a463d8f6302e6016e5898aed1692016c0c841738dfe3ddc6688948826703cc047803302e6104c0c08187037204d48fc8132837320144248a2b160230fc4e3920a830f1a840c380b11fde05dc2ce813f036506060c388bb0cb2258c90b417380a60634079808f006605cc0c08849145630fc53590891601060645d818f01e21fcc19b4173806622ec0df85fb02e6060432e89490f9a0b3c4238a29186606e40e186d70dd255f43eb887b07fa115c0f1862d0aea) (ReplayFast.packedGroup 6 0x28a46198c7b06d236145988b011c5e01448d48d8f0f0e5c1c44090ed20f221ec3eb86ab283a52ec2408161286901ae0358052812b00142fd90d1012a52ec20b869d2b6e252432c81d128e102560028367262600bc4a4406b96a203140568847145628a45c58c3300d6175407a8ad7124200dc5448abf2cfa111c16f8b832766420434591c91af607ac04a8b7b215a230a062cb51000a01ac07a85fb21a20ba40568847145619741b38ad712422cf45a58daf11762d247b98f7701b2035407c40bda0960012057c0050cb25442056cb51108e28a4056806b15ae17ec0668abe815b01ac5e2800480d701ac02980a395ae2d444238a2b14522e2c6198b3d18f636145988abf2cfa01448d48f5d05be1a0404fd1c9173d02660028087097a132c158406b80a601ac423806f1455022e02f8b470bbe2cba040c00500ca341a037c00505d20d9c037800505d244947df95b52c6d01ae0028847145631ec1b482e919020f1cb58831f01025c1c0358106810300140e680b680f700141748077899648fa037cb3d00d700146d78b4880bf0bf4002c00501b9015e1ee8f6c806f101493f403382aa0262014d1b519710096135898f132a23b4480802880373d84903400ba3ee067a002c053001600141a68353154a462c1af8a6b031e006c5a888a70836361c01b85090596052c090401b801600141a98aa523160d7c535806916260c9c0518033003643745768845145628c45148c7b2256285c6198d010dc62b5c178840f004a1a1c2d8926d009f44d49b5402580ae01dc5a491f3263a5aec3c68f530d22478c4c3401b801600141a98aa523160d7c53580691626028c0128b3d0f3645d41c880f500362bb4422857f145628a46198d010189006e207861300d22c4c0c7803323fa006c592822d015e013c63d913b10ca2d241e38f1f24b204947204037889202a2011c4891a1d0016552839707220014051800b0d8200cc0118b1300d616c403d8b51114e017c55f82d70102211c5448a2b146228a40e9898d1376285c4698b8b1a02034c8a88b9d0de2022c77c80370d0a2e7c0378ce1056a1344106880b026e0e9201bcef91196262449188e515120b5c2d880ad006e10346d2832f013e07ac08590c50c7902b65ce8a8905ae2e7c0378ce1056a278484a820d013e4552045c7d712d502060058005072e01ec5a8805f157e1054453806b0046028c10182d7162616c442380d316ea45445158a2918f62e2c6809199173a02041e3850914d65aa404e8f8d244a27845db4081820a318203dc06b00462c4c3438cb900d6008c58985b101461f844238a2b145231ec06991991ec6011a035c0231626028c005859100f62afc16b915100d6211c5448a2903a607b46198c991dd602b45cf406b8016028c002807b157e45442c8802316260e5c019806b19721a443478081015a2e7c3d1808a815b3a9407a8b008103314c99a406b85ae164458996010fc21f7c02b8a6b1b2628ac5148c7b12be30cc5c580e7233201ac7758bc1096e2e7c1fe8ea500ee2c045d4847720b501ee2c88397022a008c5898391000a028c0058033064e0bc42078077108e28c45148a17186632e464c887b0d2233fc145828710165aec3c38b490dfe1984b15804108e6047c9fb40778fae580437f8947049218aa037cb7b056a147a011c3970146002c011806f00e22afc5a8884701a6227c8a88a2b145231ec6198b8b23324cd48c28b9e80e31054608406f804617541cb80050146002c3608033022a2afc5a882d700de211c5448a2b146228a40e981ed18f6285c6198b8b22ae461491b83fd00e21bfc8d5807b173e195c334854f185e1e1cb15847308ee2ea4a4083bd052a0efa038c11516a22d248f981bd17b501be0118abf05ae04545a885d50146002c360820300de03d4535880107aa0f4c6c9810f145628c45148409080e31ec50b8c33235601ec32b80e480df080c0118abf05ae04545a88397000a028c005803300ae03d4b008b49160206f4038861a80470e5c1c880050146002c019832700be49745a88a6b00461f6c58080cf270a211c5449601169228c45148cb9037a285c619889f0d1a202c98e82b519fd008e92e8a6b00be2d4436080f51602364c0378a2b145228cc61f8c7b1866246403b8f6300f62a2449691891a9a034457680930c06008a03dd19923563d8c5ce407786de103ca0e81c10e0213342638c2d08f9017e22480bc80af0e1c333404f8b621a1c04989cd149a179450e84b72b7e0a8c09293f6806b1a44202887c8017002c02940158bfa1a8a005cb31154a00d4005801511ea001401980a3009e045455f8a8914d60e640ce9131145628a43c3878b19022b5c61f8d0116920f1c20a9089110a2c04589811105f100d659880a3006a045455288750016005447a800510922afc535819d145628c45148a3305ae1e1c3d1878b0f4230fc63d8a17171627a45a490891ec616040a986ff16021fa45cf90fb1e7246545764035954a2cc45a8800b002a23d44248a2b145231ec6198f63014646648fb8abf266a3d7c0cf401580160054552803511a2001402b8a8914d60674898878b15ae4e145a4405791a200140198057270a02a201ac015154a04540058033006a0d7c5378a6700be18ec4228675145628a45198caf1dda233c68089e90f4640ac29d405f954a002c099836f265a)) (q (ReplayFast.packedGroup 6 0x2c4a016c00503620d9c5f7873b01720074098802d07de2e9c989849d2976130427e4131800a2fbc05c801d0e7606c445d87cd0962304c31084a7059213f46778802823f001417483671fea044632c84b0808f039455d400b800a002c0118ad7108e28ac5148c7b1866042c02386c100d604c407a8b01235216a47e281110dfe047c3d5802d005604cc5c0814e823f00143e6811f000a1bfc0a1884100620b540ee8e80822316a475280351692044462687e513ed04c6011810b15ae211c51480470d8201ac45d8c33145631ec00584d106ea077c58091a91d4a3f140888a3d102d044643d8b8320f2313456040478046011c085c00500160164243814c81db00140a184b080b3008c00580db00b2211a065c73b017207a400e85cb000a02e400e873b06ce2fec2589471174e1c0424e85032776042c39740b9800a0d9c39d82e9043a0ee202dc3cf11c24af42058e9c80472b5c4238a2b145231ec6198b8b004600dc05c805b2be61a2c06582df08022e0c8e4931d11da1d5c8d78d7a81972484561405b800a002c56b8847145230cc0658023017203b41b38069275e016c98e809f0b9e0ff4304405b800a0d9c03493af108e28ac63d870b0eae016c4908af1160a20f48d4886710c60f3c95e405b800a1bfc03483670c060d0c868801d142657b424e805b0bde13ec1aa851b29221b6ca5d95c680d30014a508069176903b60a2873907fa02ec20095f301b319e455d40bb800a0ba41b38149096200bc61e918118ce02ec993925103b64b4205cc0050046032c4238a31134a28ac63d85d515ae002c385880517de03b436080910172007458091a910ce218c2d583cf01b21e1c0888d1b26ea14e495e8b9d230626644db8aed15121a2c412411191761cec301859f0c42304c28082c910050366402870b0eae255468d40b9900a211c5148c33006e1754063813126ea2ad2048c00517de0ba41b3809101720d1a011c0cb108e28a42ea800b02221b0406c800506ce008c9d7815107de5b1c2e74151800a053624184b0829700145f7836700464e640ee862a8223032c423800b022205340a581551c5e1e1c0a84155800a00340ea964a82a3001437f802b029f50dc23b94ea8297438c0a58121024505365158c7b02d1052e00290e30246129c5c08142810700140a2837d00e6520c0a5802b07de020c0c495031f69052e09190e302410526002836705d200ac1f7964d2d8e3ed20a1c02f0dfe438c2399436827b001410e809e8223032c4238a29171630cc5158c7b15ae002c4028111166259f455f91a91eba38bc34082df1706472447686e11af504ce29e82c3095904c65148b8b186628ac200818a8243001401786ff08e650dc08fc00d1abe2e02088c00517de0ba41b3810d15da2a2464083c71eca0c7403181b700ca2134535410f800a0874032839d0e6a00346af410d800a0d9c5f7873b06d64b7400e9399068e284c11d849d0986016ca0b872f09fa13345fd810b90460592065c84715ae002c06580ed020a041e4908b4a80a30014254805112950416002865d129200bc0ee87cd10324afc5fe85d10f3d03ce00282e906ce3fd425880f301ee04dc96e85ce81ef00142a685e881e700142a8886b1cf903b665780e79662039602f85de8197002c4238a3313d228a46198a2b18f62b5c03380f515da2cc40728b4b23ca032c70640e5908e28a46198ad7001603d45988f5d145631ec8d48b8b12f6201406d967d157e1a0416f8401170647241308d7b189e2e7a070c00506f6076c10b808921c6119206dc00505d20d9c7fa84cb096102b600280a38ee63d9204fce7d000901f6002837d0c020a32033c0050952252c2658051947a1e7a005c053167a2d44005806700fa0144005806715ae2afc5898b0101420b7c20088490192374c2eb8a290de6207a028c00b00ce014403ecad7157e2034589405181ea0142035c06b156d014600580a2808f2124013ca29186654ecb3e400b967a00141b3806715ae2d44589800b1602212475280c90b5228ac5148b3118f630cc4b98d85235200d483c8027175e515c43d87e516962d2445d86c68017002c0028b1306ce0ba44238a2b145224846d780a6801703d400282e906ce211c5158daf16922c4c5148c33006a31ec6c28d011fea2cc4a9d8dc123520144665913511c22e7c1fe800b008e15845a58db50bc63dcc0c9809309960d2483b923f2485019e0298067167901ae20082df18662e2c0568fcc80cf2d4404f86c100fa01ac2ea8ad7160221245158a29187e31ec06c8d8500ce248402440d995ae2afc20082df18662e2cb3e80ada39232a405640d5800a22ecb83837b0d8d034602f88671642482a04fcb3d16a2212451989e914522e2c6198a2b18f601f456b8b31157e36148d48f5f00a243b416f809e815b057c47b407d80a62cf403580ad15ae2c044238a2b18f636140708005108e28ac61f8a2906ce02445358067019a38ba033c5ab2416283c033807c819f00140d888bb06ce01743c397071eee20c2066c00511760d9c3639706815b014c59e8b51015a211c5158a3313d228a46198c7b00d62b5c6c2816716622c044028e2f235243b40288d8f10e61e1cb8390791cd60316002836705d21aac50987070efa1dfc24081ab29760882056cb51108e28ac63d8167167a0014402806b15ae211c5158a3313d2) (ReplayFast.packedGroup 6 0x98c09f8f7281ef2a141b08a6681830ccca5d8b4301b1006e002808b01020aa49ce80b3264201941ce801b0ac606bc0d585f9108a138c2ba8a2b18f61e1488b94710f7e043a045c00517de03044228a2b195e30fc63d80f701162cc4072810715ee37bc5854107800a0ba491f802f070603645f791171c7a1fb428b94a68203001491f854929c103de0028bef001603044228a2b18f60ba41c180d905a20d342b1807b01de05b42f785f3098e5074ad98341039a08a2077c00505d20e0c2b180d9273a02cc50085f9098e15d4443958709aa0ac40178dc5075a445a060c00505d20e0c06c8bef05a21d2438f8e3d018103660029615066503062ca87ed105d02b600282d1069a01cc3a4926f015a48fc265859b094a153419a882f0ba61f5c35f83c71ad6036423d40ad81820012012ca2b18f630fc0128867078e02b2069c7a10f2e2d4a051d4b3056101862ec8004804b2c2c0128acc807732bc5a880e515a6248459a402592422c1200dc47922f1002e0298005020e009400d803b0016045443a8061109628ac61f8c7b1696028c3618b012416219c72785c110c6018c1e3847f0f0e540c09b8e831691028e63d86d91f01018603081070e16009400d803b00160454268805d02b621245158c3f18f6028c8d091ab235203da051c0ef0f4635fa02ec005114e0ba41b3841b206e334c0a4829d085a4c9c2588d8700ba076c5aa84a7284200fc15584cf29222242030c0050016006c4538107004a00ec43a837d031e01844238a2b18f602743618b011c06219c03183c72a0644da04ec18f0c0e0de204dc005031e0df4453841b053a361a030c00500e6011413d4025820e006c01d800b022a01540308025108e28ac5148c7b171634045a58ad7014629ac55f8b1311fe0b7c04d809d0d0a27848d640a38bf65732030c0050016006c08380610076015403988a7022a211c5158a2918f62e2c6808b4b01a62b5c8d08a6b0eaa2c4c2d8809b157e2d2416f8f5303e632cc1e8855e80c3001425485a71291015600288a702920442012c0050c26021c1be818f0632040482880208037014c598803b00aa211c5158c7b0016045401288630f0e01840b68a3313d228c44d28c3f020e219c13680ef1696393c069801b02a22bb470685891bd219cc58985ef096e138c26d84df08fe004c3658a8a8037001401d8055108e28ac63d800b022a30fc012886310ce09b407791a91466041c5148d0101462d2c0698b9d078e1e1c4f48b8b1462285ca8181db2712018c09882d51c1a527c2c4871b00362ad2012c025166103860028b350f0e1e2c59980e119fa04dc2fb92be804b00142de806100aa00ec4238a3313d228a45c58a31134a285c5158c7b020e1c2c005811510c6219c3c383c702be056c0b381370bee4afc67e88630f42393c56c8abf15162bbc4928a6b23520b7c009801b02a6009426f4167800a540c0ed837b10321afa0afc0052d8e2a7c7b2813703aa17dcada4055820e00ec0058055109228ac5148c7b1a02218c5988c7b187e1344385811510ce09b407791a901462d2c3d080f791ca264c61f8abf16020b7c2d585c108ce1252051c005022a0d9c81b8cd3085a024c051405580aa2cc200ac01501ee014202ac03b020e211c515800b02be0014005811500c231ec43187870e5617a44248a291a0201520afc005022a0ba41b38cd321b63fd404984b101ee21245158a2918f63404431926919fa069a0adc03b1695055663d816681cf001466980931662017c08a886324d210ac589406180a6031c01d800b022a01844238a2b146630fc63d89e901ce218c09980d30f4603bc5988151a3522bb42c48e29029f1b3c33d902c82674dd458240ef95b62b348d580d081cf001401d8061108e28ac63d80e7026e0df4083800525ba218c4338787078e17dc2274061800a0df4083800b022a01cc6698061012621245158a29187e31ec68080ef1662028e002886724d20f1c0518af881df185c00240e7800a039c4238a2b18f60e04063800b020e076c3d488a910c61e1c39a847f01de106c669947104461284aa540ef801604544238a2b187e02e4077927b15f903be002800b022a00ec4238a2b03b631ec4318787026228cc4f48a29171628c450b886723520f1c1e793892a060b54031949f160a2ad42728153003603ba098cab315c60b7c2d58e80820f00ec083410ba3fe2cd2083d753108d039e0228004807700ec02940b9a1ae2b32035d3751601018635c8004807700140308bef001603a408a8ad716922a2405c8a6b00760b8455f806b15da37ec51580e7020a2c02073cc7b187e16ac0f9917f237101ae00282e1157e02e45358bef022a1cec1ba859f16020cb44598b13109602745d98a2908fe34046d383948077002c0748b49022a2cc4423803b00d62c4a05cc005114a0df405c818f1042114c6f240b9818e03a45a48805022a2cc4423803b14562c4c024807d1601027e9ba8a6080d70cb4005406180c2002e0058052806f1bfc04f400b80162d42011c00503b6120ca38400b8046002c56b8107108d008e56b8023001600dc360810b01ea211c5158a2918f630cc0358b01006b00d47e28baf1695029600281db0a5d01660028c8d0f961cd201bc02315ae21245148caf1866554c200821301ce0162005c02315ae002c4238a29186600dc4028e2f014a))) (q (q (ReplayFast.packedGroup 6 0x1a48288b13160200d64228a2b145231ec5a88053186600d2016ccaf0c8e0d64023401f801600b410a8005005a00040a28b5100160d3403b801f2d8e05245fd806b00b221149d780bf00a6580401d814280b300142a8886b0956153402c406b800a007cb638bfb03b600b403b800105d205145a8800b069a01ac0b6884501764c9c51483fd195a17ca035c00101e6132a00fc05f005a01dc0008b51166221146578075000a007c084833116a22cc44228caf00d60ba41c180d90ac601ec0b680c5249501de00282e9005a00045a8800b069a016cb6390db0e86076c17783c717f64c9c7d384a720ee02941fe8787263a293463d886500a501d6589867d0b5e014a035c0e500a500b6002802d00022d4402d88452db201ac0ca90e280d700140008045005a016c3d4884516a2014c01d96d9145230ccaf9867303b6002c1a688a90e6a14f403581211f92098cabb961a80d700044228b510efa5b6202dc001009321140aa8a2a805b001401696c7078e211463f8052805b00b40638b5116622114029864700ed00b600282e900022d44005834d264242740598a0107fa21141cf8a2b0ce631ec2fc84c700a6221c01d855101dd009e08d83570281006e02480e515f9003608d8361026900060298005100a002c00d8027001a00047f880c706e601aa000c00d004e20140058001010201aa000c005005a009c000800b013e21145148a2b05d2003400d8805069a047c0488daf014e2c4a016c005003600340638373100a01aa006c005004e006c45d800b069a00347f88bc7031e07640459428801b0014013801b00160d34243805b013e00b442281d9029a00140d888bb01f2033c006402d803600b403a4091950e0d84534405b800a120c3158bfb059e3aba01bc4910fb9009e0058027042a001402d800100362014063837319260ff45a8839f26ea1a1c57c400d945628a463d8c3310ca0f1c01b4001800a006c45d800b069a00340008ff1178e01cc303818f004203fc05880f10592117c045c45d078e2fec1fe846e80030014006801b1176002c1a681b1012a022c048800101f221145bc87870332033c41582c90fda0362000c00500d2007404a8603032e57b467180010a922fec0d9824b2c0d027e549836114e9022e04a814b00eb03346bf403790664ce422b400d80362014005834d004e016c01b800d0186027a006c005006e0b4405e80af04525e0400686591d7d00de0028c9316da00dc0ba842f17f616746bc405b800a2fbc00d80d51afd00de002861916d9009e00d800517de0b440678d7e803700dc00d8b51004e2112025c0e516a100de5a88b31006e211465780e4806f2d4403a801b100a002c025870b01b621145158c7b011603dc07d803702ba3cac040805a8117001400d80750096036c065884503fe00843858805018e005c258852d15ae2cc402dca2b145230cc63d91a91eba022c340805a809701d4005804b015729ac040c3611511012e5988075108a28ac0378caf00160d3479e804b08e600143d7802f05d23b747bb875f294e00fc040404b809611dc2408081800a52ec1d983331fce552a03acb3116a200145f7801b00160d3403b807b108a3cf4040802f0f5e11cc00282e9070601d43f694a68103020423b8481015501d6179807501570014174838305e636041994081995e012e02f8123027e012c2d7407780be080c193800b018e0d8c4ba8977108a24c45158a29146631ec61989e900f603ec7ae91a902fe2d745ce8d851679006e005801b00ee3fc40638845178e0264323808081332a141ab8aba8103001403b801b00163fc4039884514560d3463d80df15ae46a4040870b145230cc06388051eba022c33986810132218c02d87972bfe2b0202dc86300b6219a04cc00500163fc43d586ff0242048c5fd957303aa0304ab140819662001403b801b00163fc4039884514560d3463d80df145230cc0638ad716a2022c339911701321f5c0404099822602ac43d40818102026400684c90bf202c474b824c8133030404c80ac81bf0014010807d0c025384a01816b099645dc9868031222e3ddc4eb4077800a006c402800b17de0854063807300ee21145158c7b26ea037c5a884ed020d037e002800b069a0404300808729c220fc21f9177222e218c7bb89d70f0e0c22061c359157d01de598800517de21145158c7b222e2d440028bef003601cc4228a2b145230cc63d80c700ee2b5c04586730d02030c06f87d70226108443d40df800a1c1c0068081015a132423985ef0bf22fec06f975681870014060826302c204fc4338f73078e50dc41f870511b9030623b84e301c502b6131813f1fc50266382932501c5022e5148c330741020601f84790902098c0b0813f1ee6529a03bc00517de006c56b800b069a0264422926f145628a463d8c330102007c79380771f86022c3eb811310f221ec5c18abb01571a04210408b800a4afc23b883f05a225f4061877d13ae02ac15287af02de2074117407780ee0012040c5fd0159006e402800b0116006c0028845145603040638081024e01241fe8b0b020f4ab457e40c1908a32bc07b8a6b01ca0d84549401b800a022c56b800b069a006c06080db275e4e640868a1302da21145158c7b018a03641648dfd02c9031623c8f04818300141748845145631ec03780c108f2445c3f68481018a) (ReplayFast.packedGroup 6 0xc7c017831d08d2210200bc05f00020e445978b4110c616246cd91ab00f21b3a005c00b00a5004661f8c7b01a1002eba6800500025be41c8800b003603ac008812d0236009c1ab925d116a05e4094815902ae0e7c5148c331a0225cc0274011800a000400d80eb00162014b7c83db018e005c00888b51d5e00849ba81d8802f0014000801b01d62014b7c83db018e01cc45a8845145632bc63d801724b200e488b401b800a0004b7c837d07b601145b68b01003e00ac08e812b030621145158a2913e630fc0d0801b004900ae002800107b60df45b6801f2df201140638011908a28ac65780108017002c029401b800a00041ed800d0072025c92c81408017001400080eb100a5be41be83db018e002c4258a2b145232bc61f8c330022063c45d8eaf066e11641fe841301e20764911937524da2be2008cc7b187e201488b8011002f4dd400d8b0a80170014000800b06fa0f6c1758073081e0f9428c80571e3e3dcc368831f24865b82005c00500025be41be83db018e01145b68b010016007c00b8849023a05040958183145628a44f98c3f012e06840068025828e4ddc0cd401f800a0b441ed8c6d082a2294b4a4017960221245158c3f100a14649ba8011800a00041ed8039001a2e1491183fd073e19cc097400d800a0f6c17580428017001400096f907b62c0440280c700a64dd492c80390a310006002800100160d34008801f1fe240dc00b800d114e0b84012813725ba07ec1559736804b015402e400d800a005c00080110016007c7f8903708360ba4006834d004a00b47fa84b1005e2114a558a2b145231ec680886700560f1c22a402d800a002c1a680010022007c7f88017206e10b45c4802b800a002c008801f01ee00047f88cd301260454934853b06c22a02012c005206e22946109393000a40dc20d82e91fea12c43e684ab016a18ba00fc01f0022002c09e8efd157d007e0028011000204540058025004e334c13d80930166007a012c001000f21145158c7b222e001cba64011801600940088214804b014c002802b008a0004012802d00160d340ed88a9006a027408a8845145631ec01d847f2ec500ee4598d1b160100d60028001022a0094022802b005a002c1a681db1152031c6bf8133108a1e1c3d087a3145628cc39a8c3f18f627a423f80b910ce0f1c1e8950300c6482c57e84e5029e5952016c0532e9a00ae002800101d22fbc38f8052804b0014008800b002e1ea410a40178092014c00080e90e3d0046002800100160d341748cd300220094a658016804b00140008011071e002c1a682e91fea48fc00b90db00b1005e00b8052803f2e2403f401780020044002838f0836005c4538449053a152c9b88fbc802f21145158a2918f634040734011800a017c000800b19a6024c1938203022a031c059836312ea004404d8017108a28ac5148c7b1a022b5c03f813310c6468443387a107a22e7200bc00519a602cc04d8093022a1ea44228a2b145231ec68080e700fd004600282e91e463b74020841b114a1fc44464001802e002c00f80250022016c000803d1fe2003404f88451242120c0028487096100960058a5d06c229ea008c845000a002c1a68001003e004402d80171fe24ebc0a280250292003404f8a29007630cc0768638804b00140a484b10176284ca5d870119410086aad8a7e802f001400f8001004a01cc010800b004e2f1c02d834d008e04dc0158035000a063c14292dd0dfe181c00b82af21c63eda015c01f000200940058027178e2b5c02d8011013221140168082804b014c02d802b00ca0044012402b800a0ba4258802b09650196002805b043a004400f800100160d345a88145029212c4017806500d221145148c3300da021431c90e312421a6a036c01f000200fc1698001028a2d44005834d108a28ac5148c7b1866554c1fe8dfd08ad01a65828b3500da2c5a032c005043a0ba484e939d01664c841ce806506d60ff4102831d094e213c1e387350ce6078201eca6f06c22a32011cb5116622c4c58080c900a5004600f800b0156014c0028001003e002c1a68023004200f4008807d108a28a46198a2b18f605145a881372aa62b5c2008213043a214c0a48f0b191900f6002818f269500460298011003e21145148c3314562d445988ad7162601bc68e8abe80230014000801f00160d340118021010e1804a7080fd22ee15240598bfb261a009c008813b2ac610da011c2110009007e005802300a60854011801f16a200d60008845145628a46198c7b15ae2d2c5898abf235e47947758c9911d9007e000800b003e008c01a834d007a2d44023c0012c0221145158a31145231ec50b8c332be64c7495091ab2cae1e2c7a98ad70aaa102a01ec00503b622a40c7803d0f6a3da201ec00503b62fec9c492f7257e438c018838908665adc756842e806b001401a8023040600040058ad7042a2c040228aed00a621145158c7b2352017c4228a2b18f627cc5a58b3d2356123c3cd81c7239d00d6011801f001608541f68004804b000442280250905008e0348035003e00040118845004a014a01ac01f00022b5c0238069160200f401a8b12807b0014174838323de036401e851d00a62c045a8884515da01d4035843680eb16ac49092a3168101ae0028481090e120c051826280d30014174923f0cb2007a023c00505d2)) (q (ReplayFast.packedGroup 5 0x2774349913480332cc400580050002011c00885bd108e006c006801d003238bc6408b5109a2002c0028001008e16f400e8805146627a45148c33145631ec1c885e721da2d2455f8f2b038a013c4da817d1d6d007602280550125006e000801b0009005e4238a2b18f630fc00083910b56219c9ba8e2f21ae3ad429c804e8023001400088471602004400b801d16a228a4680800b24f223fa00ec001000a2c0400b811f003d005e04b807500b10046423800500222c040828017003a007e5988847195e012a00ec00500ce2cc400ccaed001a2d4442380050002011c5148c331462234c5448b49157e004c627804d1ebe210c0e286e111c2392c3cc8bea802f04140008047001a002c00e802b195e00b406d8079008a01fc010808f036e018c4268aec80232c040028105000a211c5a88b310002011c1c8808d003d00360058a6a800f16ac75a400580a6001c0008005001a002c00c8ff10a310016ba680050022000401c802b025e00f433983fd073e2d42008c01116010016005800d000200647f88017005600b47df80231eee01047178787198a01bc002804901124de402b87810aca5562011c02b00ee104c12840219526039454240198056072c9bc8078801b01a40068001001600b4015802100e652cc01a400d8e3e000400b800b00d20034580802d108a004401180370c5601ac91a8056802321145158c7b0022218a006c71f00020194006800b00f5005e208824f010100360348b01001a00462d58001072221146cd8d1b145609b429c8010801b00043c3802500ca080c0058391001a07945358abf042a211c5158a29146631ec619891913d218ac0858b4b02f647dc5248c810f424cd44788017009e237c00c80d6804b00ac01282cb2c25019603281c1081e56942a4835480d301a46bf407b842a38ba034c43b16965c1c0008069010601ec045808880b3132c25e8059004e00c204bc02d108101b6717878700d900163988004812b1ad400240938b9e0012048ce430009022e05b800481133144002408797ee0012042cb2b0009020e08b80048103217c002407f9eca001203ec2ed000901ee74d800480f32a7c0024077867a001203ac86b000901ce636800480df56d4002406d991a001202fc05f07ad01a69f0800480cb575c002405daa5a001202dcbfd000901669a1800480ab4ebc002404f80be51ba024ca0b0009011e78d8004808b0d9c00240438112001201ecb85000900ee1918004806b0c7c002402d85d60012015c3db0009009e0ee8004804b075c002402186f6001200fc00505d61bfc0fe81b51c85006e734800480170014005800107b60bac690837d2f4a) (q (ReplayFast.packedGroup 4 0x204039802b000a002c01680e9065a229400694b300fa00ec02e8ee7034a224401f82c9066e1a9436e80030f9a3e8a006c007114a03a40008415010201cc08a80050016003409c81631e2a1f340048125010e0a9c12a806f00b90036015802d08b60cdc1678f29034a00ec0218fe8800f014c0068007000a00460058001008e00647f8400d800e0014000834d001600b40158047006a3fc403a8e78800f211c5148c33000a002c000802d0022006c5a8931d2e0a001c1fe8b13005619f43438b31007a046407a80610b49001e00d8011108e28a46198a2b18f600140008391263a0ff4009800d002e2c044338863000e034c0274017800a0004008801b108e28a4619931d008e0ff40098f21166200b44a4865d005e009c028805b026e01d403640138002002c0158047010200f414d801301ea52cc02e862a802705145dc401196a2211c008801b002616f44028017003200745148c33145631ec61f8b4916262afc79595a11f8a02840e288e104b618aa00ecb3102e22d4200cc0010056002c5eb807e802700044028011000a011c00d800d002e16f400585d5003a006436081ef15da2d4400b8847146624645148c33146226945158c7b15122d2455f80131e5600cc00f87e30051007e5148c33146226940e289b50b1e12fc4ce899b119a) (ReplayFast.packedGroup 3 0x6e8053001a0014000800700120044001811500160e446bf8b012da2034c64085ab1d6a013a006c007000a1bfc00084151afe1e1c04a8ba3010a008a004c0050002011c00384150102000c14d80730056045400688a70672116c09c8009024a01bc02e8948801b003c00580050002011c003800d01523fc40398103022a211c515898d162633b4598400f801600140008047000e10540408003001a02a47f88073005604540168391010a2104038870300ea0054007803b00ba211c01881a5195e14b47178c812876038413686731dda017a006c415005600b437f8f1f0121000e0008007082a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h96 h105 h110 h115 h122 h123 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2857 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z950 u67 67) u115 115),Z3805,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1547,Z2253⟩,⟨⟨Z457,(R (R Z3237 u59 59) u61 61),Z457,Z457⟩,⟨(R u70 Z1102 70),Z4038,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1694,Z2390⟩,⟨⟨Z579,Z3413,Z579,Z579⟩,⟨Z1272,(R (R Z4117 u51 51) u115 115),Z1272,Z1272⟩,Z1850,(R u121 Z2522 121)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3596,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1415,Z2019,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2900,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z991,Z3839,Z991,Z991⟩,Z1571,Z2269⟩,⟨⟨Z493,(R u96 Z3297 96),Z493,Z493⟩,⟨(R u71 Z1146 71),Z4055,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1725,Z2415⟩,⟨⟨Z625,Z3445,Z625,Z625⟩,⟨(R Z1319 u122 122),Z4133,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1890,Z2571⟩,⟨⟨Z814,Z3653,Z814,Z814⟩,(R Z1450 u61 61),(R Z2059 u72 72),Z2767⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1032,Z3876,Z1032,Z1032⟩,(R u96 Z1622 96),(R u110 Z2306 110)⟩,⟨⟨(R Z524 u67 67),Z3318,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u96 Z1191 96),Z4072,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1773,Z2435⟩,⟨⟨(R u70 Z670 70),Z3505,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4149,Z1365,Z1365⟩,(R u70 Z1941 70),Z2688⟩,⟨⟨Z858,Z3708,Z858,Z858⟩,(R Z1478 u125 125),(R (R (R Z2138 u44 44) u46 46) u58 58),Z2792⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3158,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1067 6),Z4021,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,(R u110 Z2371 110)⟩,⟨⟨Z558,Z3372,Z558,Z558⟩,⟨(R u57 Z1231 57),Z4089,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1825 u44 44) u52 52),(R u110 Z2472 110)⟩,⟨⟨(R u7 Z706 7),Z3566,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1395,Z4165,Z1395,Z1395⟩,(R u7 Z1977 7),Z2713⟩,⟨⟨(R Z894 u66 66),Z3757,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u96 Z1511 96),(R (R Z2194 u44 44) u59 59),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2880 u52 52) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z965,Z3820,Z965,Z965⟩,Z1553,Z2257⟩,⟨⟨Z466,Z3257,Z466,Z466⟩,⟨(R u7 Z1116 7),(R (R Z4042 u51 51) u115 115),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,Z2395⟩,⟨⟨Z599,Z3422,Z599,Z599⟩,⟨Z1283,Z4121,Z1283,Z1283⟩,Z1858,(R Z2537 u115 115)⟩,⟨⟨(R u96 Z777 96),Z3610,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1419 96),Z2028,Z2754⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2904,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z999,Z3858,Z999,Z999⟩,Z1576,Z2273⟩,⟨⟨Z501,Z3301,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4059,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1733,Z2420⟩,⟨⟨Z633,Z3458,Z633,Z633⟩,⟨Z1328,Z4137,Z1328,Z1328⟩,(R Z1901 u69 69),Z2580⟩,⟨⟨(R u65 Z828 65),Z3661,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1455,(R u57 Z2067 57),Z2776⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z3880,Z1039,Z1039⟩,(R u96 Z1626 96),(R u110 Z2357 110)⟩,⟨⟨Z528,Z3323,Z528,Z528⟩,⟨(R u96 Z1198 96),Z4076,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R (R Z1795 u67 67) u115 115),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3519,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨(R Z1373 u123 123),(R (R Z4153 u51 51) u115 115),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u110 (R u70 Z1949 70) 110),Z2692⟩,⟨⟨(R Z868 u2 2),Z3715,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1486,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2797⟩⟩,⟨⟨⟨Z431,(R (R (R Z3183 u46 46) u58 58) u61 61),Z431,Z431⟩,⟨(R u6 Z1074 6),Z4025,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),(R u110 Z2377 110)⟩,⟨⟨Z564,Z3378,Z564,Z564⟩,⟨(R u121 Z1246 121),Z4105,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1833,(R u110 Z2476 110)⟩,⟨⟨(R u71 Z721 71),Z3572,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1403,(R u71 Z1993 71),(R Z2726 u61 61)⟩,⟨⟨Z899,Z3762,Z899,Z899⟩,Z1516,Z2203,(R Z2832 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z2885 u52 52) u64 64),Z141,Z141⟩,⟨(R Z976 u52 52),Z3826,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1562 96),Z2261⟩,⟨⟨(R Z473 u66 66),(R Z3261 u125 125),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1126 7),Z4046,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1710,Z2401⟩,⟨⟨Z609,Z3432,Z609,Z609⟩,⟨(R Z1293 u58 58),Z4125,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1874 u5 5),Z2551⟩,⟨⟨(R Z787 u72 72),Z3633,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1428,Z2038,Z2758⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2909,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1003,Z3862,Z1003,Z1003⟩,(R u96 Z1614 96),Z2287⟩,⟨⟨Z507,(R u96 Z3305 96),Z507,Z507⟩,⟨Z1163,Z4063,Z1163,Z1163⟩,(R Z1743 u66 66),Z2425⟩,⟨⟨(R u6 Z644 6),Z3473,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1345 u59 59),(R (R Z4141 u51 51) u115 115),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1912 6),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3668,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1460,(R u57 Z2076 57),Z2783⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3096,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,Z3884,Z1048,Z1048⟩,(R u96 Z1632 96),(R u110 Z2361 110)⟩,⟨⟨(R Z550 u44 44),Z3333,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u96 Z1207 96),Z4081,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1799,(R u110 Z2462 110)⟩,⟨⟨(R u7 Z691 7),Z3534,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1378,(R (R Z4157 u51 51) u115 115),Z1378,Z1378⟩,(R u7 Z1962 7),(R Z2696 u115 115)⟩,⟨⟨Z876,Z3722,Z876,Z876⟩,Z1491,(R u110 Z2161 110),Z2803⟩⟩,⟨⟨⟨Z440,(R u110 Z3204 110),Z440,Z440⟩,⟨(R u70 Z1086 70),Z4029,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1670 65),(R u110 Z2381 110)⟩,⟨⟨Z568,Z3385,Z568,Z568⟩,⟨(R u121 Z1255 121),Z4109,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1839,Z2488⟩,⟨⟨(R u71 Z729 71),Z3579,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1407 96),(R u71 Z2000 71),Z2733⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z3775,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,(R u96 Z1520 96),(R Z2218 u105 105),Z2840⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2891,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z983,Z3830,Z983,Z983⟩,(R u96 Z1566 96),Z2265⟩,⟨⟨Z480,Z3293,Z480,Z480⟩,⟨Z1132,Z4051,Z1132,Z1132⟩,Z1720,Z2411⟩,⟨⟨Z616,Z3437,Z616,Z616⟩,⟨Z1301,Z4129,Z1301,Z1301⟩,Z1883,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u1 Z802 1),Z3644,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1434,Z2048,Z2762⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z2927 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1019,Z3868,Z1019,Z1019⟩,(R u96 Z1618 96),(R (R Z2300 u46 46) u61 61)⟩,⟨⟨Z516,(R u96 Z3309 96),Z516,Z516⟩,⟨(R (R Z1184 u8 8) u32 32),Z4068,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,Z1748,Z2431⟩,⟨⟨(R u70 Z661 70),Z3489,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1351,Z4145,Z1351,Z1351⟩,(R u6 Z1924 6),Z2684⟩,⟨⟨Z847,Z3696,Z847,Z847⟩,Z1468,(R u57 Z2083 57),Z2787⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z3100 u122 122) u123 123),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1056 u69 69),Z4016,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u96 Z1636 96),(R u110 Z2366 110)⟩,⟨⟨Z554,Z3341,Z554,Z554⟩,⟨(R u57 Z1223 57),Z4085,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1812,Z2468⟩,⟨⟨(R u7 Z700 7),Z3547,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1385,Z4161,Z1385,Z1385⟩,(R u7 Z1971 7),Z2703⟩,⟨⟨Z884,Z3737,Z884,Z884⟩,(R Z1505 u32 32),Z2188,Z2808⟩⟩,⟨⟨⟨Z450,(R (R (R Z3232 u59 59) u61 61) u64 64),Z450,Z450⟩,⟨(R u70 Z1095 70),Z4033,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1682 65),Z2385⟩,⟨⟨Z575,Z3403,Z575,Z575⟩,⟨(R u121 Z1261 121),Z4113,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1846,(R u57 Z2505 57)⟩,⟨⟨Z739,Z3589,Z739,Z739⟩,Z1411,Z2005,Z2742⟩,⟨⟨Z935,Z3782,Z935,Z935⟩,Z1526,(R (R Z2222 u105 105) u123 123),(R Z2853 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2858 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z3806,Z951,Z951⟩,Z1549,Z2254⟩,⟨⟨Z459,Z3245,Z459,Z459⟩,⟨(R u70 Z1103 70),Z4039,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1695,Z2392⟩,⟨⟨Z580,Z3415,Z580,Z580⟩,⟨Z1275,Z4118,Z1275,Z1275⟩,Z1851,(R u121 Z2523 121)⟩,⟨⟨(R u96 Z768 96),Z3598,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1416,Z2022,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2901,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z3840,Z992,Z992⟩,Z1572,Z2270⟩,⟨⟨(R Z495 u3 3),Z3298,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1148 71),Z4056,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1727,Z2416⟩,⟨⟨(R Z627 u69 69),Z3446,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1320 u122 122),(R (R Z4134 u51 51) u115 115),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1892,Z2574⟩,⟨⟨(R u65 Z821 65),Z3654,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1451 u61 61),(R Z2060 u72 72),Z2768⟩⟩,⟨⟨⟨Z368,Z3052,Z368,Z368⟩,⟨Z1034,Z3877,Z1034,Z1034⟩,(R u96 Z1623 96),(R u110 Z2311 110)⟩,⟨⟨(R Z525 u67 67),Z3319,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1193,Z4073,Z1193,Z1193⟩,Z1774,Z2444⟩,⟨⟨(R u70 Z673 70),Z3510,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1370 u123 123),Z4150,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1944 70),Z2689⟩,⟨⟨Z860,Z3710,Z860,Z860⟩,(R Z1479 u125 125),(R (R (R Z2140 u44 44) u46 46) u58 58),Z2793⟩⟩,⟨⟨⟨Z421,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z421,Z421⟩,⟨(R u6 Z1069 6),Z4022,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R u110 Z2372 110)⟩,⟨⟨Z560,Z3373,Z560,Z560⟩,⟨(R u57 Z1232 57),Z4102,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1827,(R u110 Z2473 110)⟩,⟨⟨(R u71 Z714 71),Z3568,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1396 u32 32),Z4166,(R Z1396 u32 32),(R Z1396 u32 32)⟩,(R u7 Z1978 7),(R Z2721 u61 61)⟩,⟨⟨(R Z895 u66 66),Z3758,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1512,(R (R Z2195 u44 44) u59 59),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2881 u52 52) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z3823,Z972,Z972⟩,(R Z1555 u32 32),Z2258⟩,⟨⟨(R Z468 u66 66),(R (R Z3258 u123 123) u125 125),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1118 7),Z4043,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1704,Z2396⟩,⟨⟨(R Z601 u5 5),Z3424,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1286,Z4122,Z1286,Z1286⟩,Z1860,Z2541⟩,⟨⟨Z778,Z3613,Z778,Z778⟩,(R u96 Z1420 96),(R Z2033 u8 8),Z2755⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2906,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z3859,Z1000,Z1000⟩,Z1578,Z2274⟩,⟨⟨Z503,Z3302,Z503,Z503⟩,⟨(R u71 Z1155 71),Z4060,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1736,Z2421⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1334,Z4138,Z1334,Z1334⟩,(R Z1902 u69 69),Z2583⟩,⟨⟨(R u65 Z830 65),Z3663,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1456,(R u57 Z2070 57),Z2780⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z3881,Z1041,Z1041⟩,(R u96 Z1627 96),(R u110 Z2358 110)⟩,⟨⟨Z533,Z3327,Z533,Z533⟩,⟨(R u96 Z1200 96),Z4078,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R (R Z1796 u67 67) u115 115),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3522,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨(R Z1374 u123 123),(R (R Z4154 u51 51) u115 115),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1950 70),Z2693⟩,⟨⟨Z872,Z3716,Z872,Z872⟩,Z1487,(R u110 Z2154 110),Z2800⟩⟩,⟨⟨⟨Z433,(R (R (R Z3184 u46 46) u58 58) u64 64),Z433,Z433⟩,⟨(R u6 Z1076 6),(R (R Z4026 u51 51) u115 115),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),(R u110 Z2378 110)⟩,⟨⟨Z565,Z3380,Z565,Z565⟩,⟨(R u121 Z1249 121),Z4106,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1835,(R u110 Z2477 110)⟩,⟨⟨(R u71 Z723 71),Z3574,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1404,(R u71 Z1994 71),Z2727⟩,⟨⟨Z900,Z3763,Z900,Z900⟩,Z1517,Z2205,Z2834⟩⟩⟩,⟨⟨⟨⟨Z161,Z2886,Z161,Z161⟩,⟨(R Z977 u52 52),Z3827,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1563 96),Z2262⟩,⟨⟨Z474,(R (R Z3263 u123 123) u125 125),Z474,Z474⟩,⟨(R u7 Z1127 7),Z4047,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1715 u2 2),Z2404⟩,⟨⟨Z610,Z3433,Z610,Z610⟩,⟨(R Z1294 u58 58),(R (R Z4126 u51 51) u115 115),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1875 u5 5),Z2560⟩,⟨⟨Z792,Z3635,Z792,Z792⟩,Z1430,Z2042,Z2759⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2910,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z3863,Z1004,Z1004⟩,(R u96 Z1615 96),Z2289⟩,⟨⟨Z510,(R u96 Z3306 96),Z510,Z510⟩,⟨Z1164,Z4065,Z1164,Z1164⟩,(R Z1744 u66 66),Z2427⟩,⟨⟨(R u6 Z647 6),Z3475,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1346 u59 59),Z4142,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1915 6),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z837 65),Z3670,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1462,(R u57 Z2078 57),Z2784⟩⟩,⟨⟨⟨Z391,Z3097,Z391,Z391⟩,⟨(R Z1051 u69 69),Z3885,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1633 96),(R u110 Z2362 110)⟩,⟨⟨(R Z551 u44 44),Z3335,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1212 u72 72),Z4082,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1800,(R u110 Z2463 110)⟩,⟨⟨(R u7 Z694 7),Z3539,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1379,Z4158,Z1379,Z1379⟩,(R u7 Z1965 7),(R Z2697 u115 115)⟩,⟨⟨Z878,Z3724,Z878,Z878⟩,Z1499,(R (R Z2167 u105 105) u122 122),Z2804⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3206 u122 122) u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1089 70),Z4030,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z569,Z3386,Z569,Z569⟩,⟨(R u121 Z1257 121),Z4110,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1840,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z730 71),Z3581,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1408 96),(R u71 Z2002 71),Z2736⟩,⟨⟨Z925,Z3776,Z925,Z925⟩,(R u96 Z1522 96),(R (R Z2219 u105 105) u123 123),Z2841⟩⟩⟩,⟨⟨⟨⟨Z187,Z2892,Z187,Z187⟩,⟨Z984,Z3833,Z984,Z984⟩,(R u96 Z1567 96),Z2266⟩,⟨⟨Z481,(R u96 Z3294 96),Z481,Z481⟩,⟨(R u71 Z1139 71),Z4052,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1721,Z2412⟩,⟨⟨Z618,Z3439,Z618,Z618⟩,⟨Z1303,Z4130,Z1303,Z1303⟩,Z1884,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z804 1),Z3645,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1439,Z2049,Z2764⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2928 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3873,Z1022,Z1022⟩,(R u96 Z1619 96),(R (R Z2301 u46 46) u61 61)⟩,⟨⟨Z519,(R u96 Z3310 96),Z519,Z519⟩,⟨(R (R Z1187 u8 8) u32 32),Z4069,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,Z1751,Z2432⟩,⟨⟨(R u70 Z664 70),Z3491,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1354,Z4146,Z1354,Z1354⟩,(R u70 Z1935 70),Z2685⟩,⟨⟨Z849,Z3697,Z849,Z849⟩,Z1471,Z2086,Z2788⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z3101 u122 122) u123 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4017,Z1057,Z1057⟩,(R u96 Z1637 96),(R u110 Z2367 110)⟩,⟨⟨Z555,Z3351,Z555,Z555⟩,⟨(R u57 Z1225 57),Z4086,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1820 u44 44) u52 52),Z2469⟩,⟨⟨(R u7 Z701 7),Z3550,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,Z4162,Z1389,Z1389⟩,(R u7 Z1973 7),Z2704⟩,⟨⟨Z886,Z3739,Z886,Z886⟩,(R u96 Z1508 96),(R (R Z2191 u44 44) u59 59),Z2809⟩⟩,⟨⟨⟨Z451,(R (R (R Z3233 u59 59) u61 61) u64 64),Z451,Z451⟩,⟨(R u70 Z1097 70),Z4034,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1685 65),Z2386⟩,⟨⟨Z576,Z3408,Z576,Z576⟩,⟨Z1263,Z4114,Z1263,Z1263⟩,Z1847,(R u57 Z2506 57)⟩,⟨⟨Z746,Z3591,Z746,Z746⟩,(R u96 Z1412 96),Z2011,Z2745⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3783,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1532,Z2250,(R Z2854 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z962,Z3817,Z962,Z962⟩,Z1550,Z2255⟩,⟨⟨Z460,Z3246,Z460,Z460⟩,⟨Z1105,Z4040,Z1105,Z1105⟩,Z1696,Z2393⟩,⟨⟨Z590,Z3417,Z590,Z590⟩,⟨Z1277,Z4119,Z1277,Z1277⟩,Z1852,(R u121 Z2531 121)⟩,⟨⟨(R u96 Z771 96),Z3602,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1417,Z2023,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2902,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z993,Z3841,Z993,Z993⟩,Z1573,Z2271⟩,⟨⟨(R Z496 u3 3),(R u96 Z3299 96),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1150 71),(R (R Z4057 u51 51) u115 115),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1730,Z2418⟩,⟨⟨(R Z628 u69 69),Z3454,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4135,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1895,Z2577⟩,⟨⟨(R u65 Z824 65),Z3656,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1453 u61 61),(R Z2061 u72 72),Z2770⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z3878,Z1035,Z1035⟩,(R u96 Z1624 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z526 u67 67),Z3320,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u96 Z1194 96),Z4074,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1777,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3512,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R Z1371 u123 123),Z4151,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u110 (R u70 Z1946 70) 110),Z2690⟩,⟨⟨Z863,Z3712,Z863,Z863⟩,(R Z1480 u125 125),(R (R Z2141 u44 44) u58 58),Z2794⟩⟩,⟨⟨⟨Z424,(R (R (R Z3180 u58 58) u61 61) u64 64),Z424,Z424⟩,⟨(R u6 Z1071 6),Z4023,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R u110 Z2374 110)⟩,⟨⟨Z562,Z3375,Z562,Z562⟩,⟨(R u57 Z1234 57),Z4103,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1828,(R u110 Z2474 110)⟩,⟨⟨(R u71 Z717 71),Z3569,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1400 u32 32),Z4167,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u71 Z1988 71),(R Z2722 u61 61)⟩,⟨⟨(R Z896 u66 66),Z3759,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1513,(R Z2196 u59 59),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z2882 u52 52),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z973 u52 52),Z3824,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1558 u32 32),Z2259⟩,⟨⟨(R Z469 u66 66),(R (R Z3259 u123 123) u125 125),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1120 7),Z4044,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1705,Z2398⟩,⟨⟨(R Z602 u5 5),Z3425,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4123,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1866,Z2547⟩,⟨⟨(R u96 Z781 96),Z3620,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1421,(R Z2034 u8 8),Z2756⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2907,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z3860,Z1001,Z1001⟩,Z1579,Z2275⟩,⟨⟨Z504,(R u96 Z3303 96),Z504,Z504⟩,⟨(R u71 Z1156 71),Z4061,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1741 u66 66),Z2422⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1339,Z4139,Z1339,Z1339⟩,Z1905,Z2586⟩,⟨⟨(R u65 Z832 65),Z3665,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1457,(R u57 Z2072 57),Z2781⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3882,Z1043,Z1043⟩,(R u96 Z1628 96),(R u110 Z2359 110)⟩,⟨⟨Z538,Z3328,Z538,Z538⟩,⟨Z1202,Z4079,Z1202,Z1202⟩,(R (R Z1797 u67 67) u115 115),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z686,Z3524,Z686,Z686⟩,⟨Z1375,(R (R Z4155 u51 51) u115 115),Z1375,Z1375⟩,(R u110 (R u70 Z1951 70) 110),(R Z2694 u115 115)⟩,⟨⟨Z873,Z3718,Z873,Z873⟩,Z1488,(R u110 Z2156 110),Z2801⟩⟩,⟨⟨⟨Z434,(R u110 Z3198 110),Z434,Z434⟩,⟨(R u6 Z1077 6),Z4027,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1656 1),(R u110 Z2379 110)⟩,⟨⟨Z566,Z3382,Z566,Z566⟩,⟨(R u121 Z1251 121),(R (R Z4107 u51 51) u115 115),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1836,Z2479⟩,⟨⟨(R u71 Z726 71),Z3575,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1405,(R u71 Z1997 71),Z2729⟩,⟨⟨Z903,Z3767,Z903,Z903⟩,(R u96 Z1518 96),Z2214,Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2889,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z978,Z3828,Z978,Z978⟩,(R u96 Z1564 96),Z2263⟩,⟨⟨Z477,Z3291,Z477,Z477⟩,⟨(R u7 Z1129 7),Z4048,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1716 u2 2),Z2409⟩,⟨⟨Z612,Z3434,Z612,Z612⟩,⟨Z1297,Z4127,Z1297,Z1297⟩,Z1879,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3641,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1431,Z2043,Z2760⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2911,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1009,Z3864,Z1009,Z1009⟩,(R u96 Z1616 96),(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z512,Z3307,Z512,Z512⟩,⟨Z1170,Z4066,Z1170,Z1170⟩,(R Z1745 u66 66),Z2429⟩,⟨⟨(R u6 Z650 6),Z3479,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1348 u59 59),Z4143,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1918 6),(R Z2592 u122 122)⟩,⟨⟨Z840,Z3689,Z840,Z840⟩,Z1465,(R u57 Z2080 57),Z2785⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3098,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3886,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u96 Z1634 96),(R u110 Z2363 110)⟩,⟨⟨(R Z552 u44 44),Z3337,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1216,Z4083,Z1216,Z1216⟩,Z1803,(R u110 Z2464 110)⟩,⟨⟨(R u7 Z695 7),Z3545,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1383,Z4159,Z1383,Z1383⟩,(R u7 Z1967 7),(R Z2698 u115 115)⟩,⟨⟨Z880,Z3733,Z880,Z880⟩,Z1500,Z2170,Z2805⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3211,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1091 70),Z4031,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1676 65),Z2383⟩,⟨⟨Z571,Z3388,Z571,Z571⟩,⟨(R u121 Z1258 121),Z4111,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1841,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z732 71),Z3582,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,(R u71 Z2003 71),Z2738⟩,⟨⟨Z926,Z3778,Z926,Z926⟩,(R u96 Z1523 96),(R (R Z2220 u105 105) u123 123),Z2846⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2896,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z986,Z3835,Z986,Z986⟩,(R u96 Z1569 96),Z2267⟩,⟨⟨Z484,Z3295,Z484,Z484⟩,⟨(R u71 Z1142 71),Z4053,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1722,Z2413⟩,⟨⟨Z619,Z3441,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4131,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1886,Z2568⟩,⟨⟨(R u1 Z808 1),Z3651,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1440,Z2051,Z2765⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3874,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u96 Z1620 96),(R Z2302 u61 61)⟩,⟨⟨(R Z521 u67 67),Z3311,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R (R Z1189 u8 8) u32 32),Z4070,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,(R (R Z1769 u3 3) u51 51),Z2433⟩,⟨⟨(R u70 Z667 70),Z3500,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1356,(R (R Z4147 u51 51) u115 115),Z1356,Z1356⟩,(R u70 Z1938 70),Z2686⟩,⟨⟨Z854,Z3703,Z854,Z854⟩,(R Z1476 u125 125),Z2117,Z2790⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z3102 u122 122) u123 123),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1638 96),(R u110 Z2368 110)⟩,⟨⟨Z556,Z3352,Z556,Z556⟩,⟨(R u57 Z1226 57),Z4087,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R Z1823 u44 44) u52 52),Z2470⟩,⟨⟨(R u7 Z703 7),Z3563,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,Z4163,Z1390,Z1390⟩,(R u7 Z1974 7),Z2706⟩,⟨⟨Z889,Z3753,Z889,Z889⟩,(R u96 Z1509 96),(R Z2192 u44 44),Z2810⟩⟩,⟨⟨⟨Z453,(R (R (R Z3234 u59 59) u61 61) u64 64),Z453,Z453⟩,⟨(R u70 Z1099 70),Z4036,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1687 u105 105),Z2388⟩,⟨⟨Z577,Z3410,Z577,Z577⟩,⟨Z1269,Z4115,Z1269,Z1269⟩,Z1848,(R Z2511 u51 51)⟩,⟨⟨Z752,Z3593,Z752,Z752⟩,(R u96 Z1413 96),Z2016,(R Z2747 u125 125)⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z3801,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1534,Z2251,(R Z2855 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2862,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z963,Z3818,Z963,Z963⟩,Z1552,Z2256⟩,⟨⟨Z463,Z3247,Z463,Z463⟩,⟨Z1110,Z4041,Z1110,Z1110⟩,Z1698,Z2394⟩,⟨⟨Z596,Z3420,Z596,Z596⟩,⟨Z1280,Z4120,Z1280,Z1280⟩,Z1857,(R u121 Z2532 121)⟩,⟨⟨(R u96 Z775 96),Z3606,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1418 96),Z2025,Z2753⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2903,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z3854,Z998,Z998⟩,Z1575,Z2272⟩,⟨⟨(R Z500 u3 3),(R u96 Z3300 96),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1152 71),Z4058,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1731,Z2419⟩,⟨⟨(R Z631 u69 69),Z3456,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1322,Z4136,Z1322,Z1322⟩,(R Z1900 u69 69),Z2579⟩,⟨⟨(R u65 Z826 65),Z3658,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1454 u61 61),(R Z2063 u72 72),Z2771⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z3879,Z1037,Z1037⟩,(R u96 Z1625 96),(R u110 Z2356 110)⟩,⟨⟨Z527,Z3321,Z527,Z527⟩,⟨Z1196,Z4075,Z1196,Z1196⟩,Z1783,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R u70 Z676 70),Z3515,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1372 u123 123),Z4152,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1947 70),Z2691⟩,⟨⟨(R Z866 u2 2),Z3713,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1481,(R (R Z2142 u46 46) u58 58),Z2796⟩⟩,⟨⟨⟨Z425,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z425,Z425⟩,⟨(R u6 Z1073 6),Z4024,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),(R u110 Z2376 110)⟩,⟨⟨Z563,Z3376,Z563,Z563⟩,⟨(R u57 Z1235 57),Z4104,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1830,(R u110 Z2475 110)⟩,⟨⟨(R u71 Z720 71),Z3570,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1402 96),(R u71 Z1991 71),(R Z2725 u61 61)⟩,⟨⟨Z898,Z3760,Z898,Z898⟩,Z1514,Z2201,(R Z2829 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z2884 u52 52) u64 64),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z975 u52 52),Z3825,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1561 96),Z2260⟩,⟨⟨(R Z472 u66 66),(R (R Z3260 u123 123) u125 125),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1124 7),Z4045,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1707,Z2399⟩,⟨⟨(R Z604 u5 5),Z3427,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1292 u58 58),Z4124,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1869,Z2548⟩,⟨⟨(R u96 Z784 96),Z3632,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1425,(R Z2035 u8 8),Z2757⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2908,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3861,Z1002,Z1002⟩,Z1586,Z2276⟩,⟨⟨Z506,Z3304,Z506,Z506⟩,⟨Z1158,Z4062,Z1158,Z1158⟩,(R Z1742 u66 66),Z2424⟩,⟨⟨(R u6 Z641 6),Z3472,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1344 u59 59),Z4140,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1909 6),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3666,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1459,(R u57 Z2074 57),Z2782⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3095,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,Z3883,Z1045,Z1045⟩,(R u96 Z1629 96),(R u110 Z2360 110)⟩,⟨⟨(R Z549 u44 44),Z3331,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u96 Z1204 96),Z4080,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R (R Z1798 u67 67) u115 115),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3531,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1377,(R (R Z4156 u51 51) u115 115),Z1377,Z1377⟩,Z1958,(R Z2695 u115 115)⟩,⟨⟨Z875,Z3719,Z875,Z875⟩,Z1490,Z2158,Z2802⟩⟩,⟨⟨⟨Z437,(R u110 Z3200 110),Z437,Z437⟩,⟨Z1079,Z4028,Z1079,Z1079⟩,(R u1 Z1659 1),(R u110 Z2380 110)⟩,⟨⟨Z567,Z3384,Z567,Z567⟩,⟨(R u121 Z1252 121),Z4108,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1837,Z2486⟩,⟨⟨(R u71 Z727 71),Z3578,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1406 96),(R u71 Z1999 71),Z2730⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z3769,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,(R u96 Z1519 96),(R (R Z2217 u105 105) u123 123),Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2890,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z981,Z3829,Z981,Z981⟩,(R u96 Z1565 96),Z2264⟩,⟨⟨Z478,Z3292,Z478,Z478⟩,⟨(R u7 Z1130 7),Z4049,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1718 u2 2),Z2410⟩,⟨⟨Z613,Z3436,Z613,Z613⟩,⟨Z1298,Z4128,Z1298,Z1298⟩,Z1881,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3642,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1433,Z2045,Z2761⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z2926 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3866,Z1013,Z1013⟩,(R u96 Z1617 96),(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z513,(R u96 Z3308 96),Z513,Z513⟩,⟨Z1176,Z4067,Z1176,Z1176⟩,Z1746,Z2430⟩,⟨⟨(R Z656 u46 46),Z3488,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨Z1350,Z4144,Z1350,Z1350⟩,(R u6 Z1921 6),(R Z2593 u122 122)⟩,⟨⟨Z845,Z3690,Z845,Z845⟩,Z1466,(R u57 Z2081 57),Z2786⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3099 u122 122) u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1055 u69 69),Z4015,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u96 Z1635 96),(R u110 Z2365 110)⟩,⟨⟨(R Z553 u44 44),Z3339,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1220 57),(R (R Z4084 u51 51) u115 115),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1806,(R u110 Z2465 110)⟩,⟨⟨(R u7 Z697 7),Z3546,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1384,Z4160,Z1384,Z1384⟩,(R u7 Z1968 7),Z2700⟩,⟨⟨Z882,Z3735,Z882,Z882⟩,(R Z1502 u32 32),Z2183,Z2806⟩⟩,⟨⟨⟨Z448,Z3231,Z448,Z448⟩,⟨(R u70 Z1093 70),Z4032,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1679 65),Z2384⟩,⟨⟨Z574,Z3390,Z574,Z574⟩,⟨(R u121 Z1260 121),Z4112,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1842,(R u57 Z2497 57)⟩,⟨⟨Z735,Z3586,Z735,Z735⟩,Z1410,(R u71 Z2004 71),Z2739⟩,⟨⟨Z929,Z3780,Z929,Z929⟩,Z1525,(R Z2221 u123 123),Z2847⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2898,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z990,Z3837,Z990,Z990⟩,(R u96 Z1570 96),Z2268⟩,⟨⟨Z490,Z3296,Z490,Z490⟩,⟨(R u71 Z1144 71),Z4054,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1724,Z2414⟩,⟨⟨Z622,Z3443,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4132,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1889,Z2570⟩,⟨⟨(R u1 Z811 1),Z3652,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1442,Z2054,Z2766⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z2943 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3875,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1621 96),(R u110 Z2304 110)⟩,⟨⟨(R Z522 u67 67),Z3317,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1190,(R (R Z4071 u51 51) u115 115),Z1190,Z1190⟩,(R (R Z1772 u3 3) u51 51),Z2434⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3501,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨Z1360,Z4148,Z1360,Z1360⟩,(R u110 (R u70 Z1940 70) 110),Z2687⟩,⟨⟨Z856,Z3707,Z856,Z856⟩,(R Z1477 u125 125),Z2126,Z2791⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z3104 u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1065 6),Z4020,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u96 Z1639 96),(R u110 Z2369 110)⟩,⟨⟨Z557,Z3353,Z557,Z557⟩,⟨(R u57 Z1229 57),Z4088,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1824 u44 44) u52 52),Z2471⟩,⟨⟨(R u7 Z704 7),Z3564,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1391,Z4164,Z1391,Z1391⟩,(R u7 Z1976 7),Z2712⟩,⟨⟨(R Z892 u66 66),Z3756,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u96 Z1510 96),(R (R Z2193 u44 44) u59 59),Z2814⟩⟩,⟨⟨⟨Z454,(R (R Z3236 u59 59) u64 64),Z454,Z454⟩,⟨(R u70 Z1100 70),Z4037,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,Z2389⟩,⟨⟨Z578,Z3412,Z578,Z578⟩,⟨Z1270,Z4116,Z1270,Z1270⟩,Z1849,(R u121 Z2519 121)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3595,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R u96 Z1414 96),Z2017,(R Z2748 u125 125)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z3803,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1546,Z2252,Z2856⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
