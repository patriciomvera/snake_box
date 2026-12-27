import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s2305664 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3244303) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 11274616849) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969645944864) (lf 7181459491)) (node (node (lf 647199) (lf 3522875) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (lf 58829979623499) (lf 130307900334283)) (node (node (lf 10268893331) (lf 3514795) (lf 10268893331) (lf 10268893331)) (lf 3557187619) (lf 7583965257) (lf 69826572574767)) (node (node (lf 12684861595) (lf 1187845) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 122060489179290) (lf 140754200232120))) (node (node (node (lf 873787397950718084) (lf 3424537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10846892702916925472774) (lf 15704342545) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 15235342531) (lf 130307766132963)) (node (node (lf 401425) (lf 3490115) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 17046683720) (lf 11879686309) (lf 11879686309)) (lf 1053955576194228418) (lf 62129722712109)) (node (node (lf 10330428900450345598984) (lf 3441003) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11363464596172608782356) (lf 5704933397) (lf 1144046262788374734)) (node (node (lf 10805829787) (lf 14362386518) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 1024077) (lf 1720444884026638398))) (node (node (node (lf 1237127) (lf 3309861) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 119856968712216) (lf 101716168335525) (lf 101716168335525)) (lf 125908377182403) (lf 7449665575)) (node (node (lf 10403094675) (lf 3244363) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (lf 14027432133) (lf 110016824881924623227781164)) (node (node (lf 50031738724379) (lf 3391859) (lf 50031738724379) (lf 50031738724379)) (lf 104465954029718) (lf 1540278906820018198) (lf 141303419363565)) (node (node (lf 2214830105) (lf 1105937) (lf 2214830105) (lf 2214830105)) (lf 103916332482716) (lf 69825364451415) (lf 141304291885304))) (node (node (node (lf 630829) (lf 3309867) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 136350717116456) (lf 58827831861283) (lf 58827831861283)) (lf 5839118407) (lf 1925227)) (node (node (lf 83418980840616371454885892) (lf 3539285) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695688745) (lf 138554572243056) (lf 62125695688745) (lf 62125695688745)) (lf 14966989007) (lf 139104127590573)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 136354006221012) (lf 679987)) (node (node (lf 11208532131) (lf 14630469639) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 1144036915530023070) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3490067) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 12482723857) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 15772442819)) (node (node (lf 1433745) (lf 3309887) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 131953878499386) (lf 7315234859) (lf 7315234859)) (lf 12175256455500821782594) (lf 131407411962027)) (node (node (lf 14429659287) (lf 3424613) (lf 14429659287) (lf 14429659287)) (lf 1532083) (lf 5839167571) (lf 69826438324303)) (node (node (lf 1302559) (lf 10201636888) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 122060489179290) (lf 208915598770236))) (node (node (node (lf 303109) (lf 3162395) (lf 303109) (lf 303109)) (node (lf 11745419427) (lf 16643981329) (lf 11745419427) (lf 11745419427)) (lf 55530236715075) (lf 125909316706469)) (node (node (lf 1450129) (lf 3162439) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 128657088397396) (lf 15906218149) (lf 15906218149)) (lf 5167996997) (lf 68726792478797)) (node (node (lf 119307817394327) (lf 3309933) (lf 119307817394327) (lf 119307817394327)) (lf 12819308723) (lf 119311307415701) (lf 1144045712696787118)) (node (node (lf 10671579287) (lf 15301910628) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 12839492371139302883356) (lf 141304358887615))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716705222821) (lf 136349643374616) (lf 101716705222821) (lf 101716705222821)) (lf 1026937276495052932) (lf 196819158614054)) (node (node (lf 12013756563) (lf 3211601) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 138553095848026) (lf 11879702695) (lf 11879702695)) (lf 1695823) (lf 132507057873069)) (node (node (lf 10404368998033204142098) (lf 3539315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639449) (lf 122610110881943) (lf 141303419347177)) (node (node (lf 88521290481808) (lf 11274616839) (lf 88521290481808) (lf 88521290481808)) (lf 1564735) (lf 69825364418639) (lf 3162371))) (node (node (node (lf 1679505) (lf 3211569) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 589876) (lf 102816082665643) (lf 102816082665643)) (lf 113263053914246) (lf 59930565173291)) (node (node (lf 117108525703317) (lf 3473751) (lf 117108525703317) (lf 117108525703317)) (node (lf 7583703085) (lf 139654889193596) (lf 7583703085) (lf 7583703085)) (lf 16040714443) (lf 9298240007368015970476)) (node (node (lf 2214830107) (lf 3506557) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 1794139) (lf 2039929)) (node (node (lf 12013854883) (lf 15704342535) (lf 12013854883) (lf 12013854883)) (lf 1144019321196232862) (lf 6376005665) (lf 3178761)))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1335429) (lf 1335429)) (node (lf 774711505958748292) (lf 14227767313) (lf 774711505958748292) (lf 774711505958748292)) (lf 5033746499) (lf 59930162520101)) (node (node (lf 1695879) (lf 3408193) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 14227767368) (lf 4094009381) (lf 4094009381)) (lf 120410282221763) (lf 1071986469458690218)) (node (node (lf 14429708439) (lf 3359079) (lf 14429708439) (lf 14429708439)) (lf 12550824083) (lf 6107619411) (lf 110621361578709332567638062)) (node (node (lf 6375612447) (lf 1089588) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 745501) (lf 17181941948))) (node (node (node (lf 1351813) (lf 3408159) (lf 1351813) (lf 1351813)) (node (lf 31338833174565) (lf 17046683665) (lf 31338833174565) (lf 31338833174565)) (lf 55530505183301) (lf 130307497435301)) (node (node (lf 1812111379) (lf 3375433) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 139652204838996) (lf 3288719403) (lf 3288719403)) (lf 663629) (lf 62129722662957)) (node (node (lf 119309428007061) (lf 3375473) (lf 119309428007061) (lf 119309428007061)) (lf 12416508055) (lf 118761551593620) (lf 62129856716849)) (node (node (lf 14966579351) (lf 16107217008) (lf 14966579351) (lf 14966579351)) (lf 8389107765) (lf 8523604059) (lf 140754603065534))) (node (node (node (lf 684626317392527492) (lf 3424553) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560081976655523119240) (lf 102265856147496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 43435608825923) (lf 132506789388457)) (node (node (lf 29139004465171) (lf 3227987) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 5302214727) (lf 139104127639757)) (node (node (lf 120407194837147) (lf 3424633) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119897) (lf 122060287959190) (lf 9445818464107210014928)) (node (node (lf 2885984291) (lf 12482723847) (lf 2885984291) (lf 2885984291)) (lf 8523341871) (lf 122610245099679) (lf 3227907))) (node (node (node (lf 1417373) (lf 3391797) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 15301640244) (lf 129205167038635) (lf 129205167038635)) (lf 40136939708425) (lf 13355938164705535475754)) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (lf 132503030849709) (lf 8781650092566125297862) (lf 7584211051)) (node (node (lf 2214830101) (lf 3408255) (lf 2214830101) (lf 2214830101)) (lf 32439015923739) (lf 6107586635) (lf 25233924152)) (node (node (lf 8338730055520019054755) (lf 16643981319) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228325409) (lf 827491) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3227927) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 14630469649) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 1603340847750594596)) (node (node (lf 927837191354318982) (lf 3522881) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 15704342600) (lf 11879686315) (lf 11879686315)) (lf 129206509461699) (lf 1941613)) (node (node (lf 31337759301641) (lf 3506535) (lf 31337759301641) (lf 31337759301641)) (lf 29140480991253) (lf 6107586579) (lf 140203907735759)) (node (node (lf 4228112407) (lf 1089608) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 8389353501) (lf 69826438225983))) (node (node (node (lf 188423) (lf 3522851) (lf 188423) (lf 188423)) (node (lf 10920724719606218145828) (lf 102264782405656) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 97926681079912863791333380) (lf 1062975421309026468)) (node (node (lf 5570224147) (lf 3490121) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 131955757547606) (lf 3154468903) (lf 3154468903)) (lf 893005) (lf 68726792429613)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819161239) (lf 52232641470535) (lf 13577312605488510795824)) (node (node (lf 2214846493) (lf 16912523388) (lf 2214846493) (lf 2214846493)) (lf 68723570810909) (lf 6376054815) (lf 141304359002361))) (node (node (node (lf 630801) (lf 3162411) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 5302198343) (lf 1117024664621449384)) (node (node (lf 46732801155093) (lf 3391829) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (lf 7449731143) (lf 132507057823917)) (node (node (lf 102815008776339) (lf 3539321) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 136903762043093) (lf 9445818464106941382832)) (node (node (lf 3422871587) (lf 14227767303) (lf 3422871587) (lf 3422871587)) (lf 11732696719070832476190) (lf 140202699579551) (lf 3326211))) (node (node (node (lf 253969) (lf 3522869) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 16912449588) (lf 129205167022243) (lf 129205167022243)) (lf 1477220814650114056) (lf 13355938164155175485482)) (node (node (lf 10256524826167014998022) (lf 3408225) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1080961229026328720) (lf 7583965263) (lf 8523751535)) (node (node (lf 237589) (lf 3539327) (lf 237589) (lf 237589)) (lf 11584825526706189451290) (lf 50033349713947) (lf 141303956054201)) (node (node (lf 29140078338083) (lf 17046683655) (lf 29140078338083) (lf 29140078338083)) (lf 3825606689) (lf 876643) (lf 3293453))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 11275477032) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969377509408) (lf 15772459235)) (node (node (lf 647215) (lf 3277117) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 119859250413626) (lf 3288703019) (lf 3288703019)) (lf 58829174300739) (lf 130307900334251)) (node (node (lf 118207768879251) (lf 3539297) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 101553901283135817486237712) (lf 8523735147)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 14899962010) (lf 136904768684216))) (node (node (node (lf 1089541) (lf 3473689) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 15704662122) (lf 96218610196643) (lf 96218610196643)) (lf 15235375299) (lf 128108474425541)) (node (node (lf 663569) (lf 3178821) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 117661971955796) (lf 12685025453) (lf 12685025453)) (lf 1053962173398221003) (lf 68726792478821)) (node (node (lf 10330428900450345582600) (lf 3457387) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363446580124630417428) (lf 46734814781461) (lf 1144046262788374702)) (node (node (lf 10805829783) (lf 14630469637) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 1024029) (lf 1720444884026638398))) (node (node (node (lf 1368199) (lf 3162407) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 125354526933016) (lf 128104447402149) (lf 128104447402149)) (lf 125908377247941) (lf 196819964149830)) (node (node (lf 12013707411) (lf 3293515) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 128657491050586) (lf 7449600047) (lf 7449600047)) (lf 15906513101) (lf 132507057873125)) (node (node (lf 50031738740763) (lf 3424627) (lf 50031738740763) (lf 50031738740763)) (lf 104465551376534) (lf 1540282755446259734) (lf 141303419363561)) (node (node (lf 270365) (lf 1187975) (lf 270365) (lf 270365)) (lf 138551150198956) (lf 52232909938719) (lf 141304291885296))) (node (node (node (lf 9887797121271134814212) (lf 3457325) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 138549740404776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98530627489893313900199942) (lf 61030211084387)) (node (node (lf 86321931657363) (lf 3359063) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703087) (lf 139654083887216) (lf 7583703087) (lf 7583703087)) (lf 16040730831) (lf 9298240007368016167116)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858360472) (lf 119311374647448) (lf 203416228479026)) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 1144036915261587614) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3522835) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 12483436602) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 15772442787)) (node (node (lf 1695889) (lf 3326271) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (lf 12175328519692063703115) (lf 131407411765419)) (node (node (lf 10671546515) (lf 3457381) (lf 10671546515) (lf 10671546515)) (lf 1466531) (lf 6107603027) (lf 69826438324271)) (node (node (lf 2214846491) (lf 11274616837) (lf 2214846491) (lf 2214846491)) (lf 105015911276699) (lf 745557) (lf 141304224653501))) (node (node (node (lf 565253) (lf 3195163) (lf 565253) (lf 565253)) (node (lf 783718705347707014) (lf 16644186232) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530505150531) (lf 130307766132933)) (node (node (lf 1712273) (lf 3211591) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 131955623329876) (lf 15906349229) (lf 15906349229)) (lf 630859) (lf 68726792478765)) (node (node (lf 119307280507017) (lf 3342701) (lf 119307280507017) (lf 119307280507017)) (lf 12416606375) (lf 14497259716) (lf 1974385)) (node (node (lf 12819095707) (lf 15704342533) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 1826911) (lf 141304358756543))) (node (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 138548666662936) (lf 128105521160357) (lf 128105521160357)) (lf 8412670172895966150788) (lf 196819963920422)) (node (node (lf 801725406134829203) (lf 3342673) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819243183) (lf 139652607492186) (lf 12819243183) (lf 12819243183)) (lf 5436465223) (lf 139104127639781)) (node (node (lf 10404369013426501156891) (lf 3252619) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8120639541) (lf 119311441649815) (lf 141303419347121)) (node (node (lf 88521156264080) (lf 11275395112) (lf 88521156264080) (lf 88521156264080)) (lf 4228341807) (lf 69825364418591) (lf 3187075))) (node (node (node (lf 1286277) (lf 3244337) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 14227767348) (lf 129204361732267) (lf 129204361732267)) (lf 117661100425350) (lf 59930564976683)) (node (node (lf 702645114753925252) (lf 3490135) (lf 702645114753925252) (lf 702645114753925252)) (lf 7583703081) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 1946378261) (lf 3539325) (lf 1946378261) (lf 1946378261)) (lf 33539064487979) (lf 6376087635) (lf 3080313)) (node (node (lf 15235080355) (lf 15704580202) (lf 15235080355) (lf 15235080355)) (lf 4228358193) (lf 663585) (lf 3211529)))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 14228267092) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 5570617411) (lf 55531981545509)) (node (node (lf 1433759) (lf 3440961) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 14362001480) (lf 7315234853) (lf 7315234853)) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 7895918115861830975622) (lf 3408231) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339638579221) (lf 5839151171) (lf 140203907735787)) (node (node (lf 2080595991) (lf 12482723845) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 6107603021) (lf 16980476092))) (node (node (node (lf 1613957) (lf 3522847) (lf 1613957) (lf 1613957)) (node (lf 22542605918217) (lf 17046839422) (lf 22542605918217) (lf 22542605918217)) (lf 55531042054213) (lf 1062977070778040516)) (node (node (lf 5570207763) (lf 3408201) (lf 5570207763) (lf 5570207763)) (node (lf 3288719399) (lf 119861129461846) (lf 3288719399) (lf 3288719399)) (lf 7315529805) (lf 68727060930637)) (node (node (lf 6789122479188201341064) (lf 3408241) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819259559) (lf 14295793812) (lf 62129722499121)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 8389107757) (lf 6376087583) (lf 140754602934462))) (node (node (node (lf 756683911430455428) (lf 3457321) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8560118005452542083208) (lf 11274879016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 47833655337027) (lf 136904835899561)) (node (node (lf 46731190509587) (lf 3277139) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452267) (lf 138553766936676) (lf 16040452267) (lf 16040452267)) (lf 6375989323) (lf 139104127639725)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 118761685827734) (lf 9445818464107210014896)) (node (node (lf 3422855203) (lf 12483354682) (lf 3422855203) (lf 3422855203)) (lf 8523341855) (lf 140202699612367) (lf 3252619))) (node (node (node (lf 1679517) (lf 3424565) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 15704342580) (lf 102816082649251) (lf 102816082649251)) (lf 44535120437257) (lf 109411845445267746617638954)) (node (node (lf 47830433718291) (lf 3342685) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849705) (lf 1712209) (lf 69826572574827)) (node (node (lf 4093911069) (lf 3441023) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051498) (lf 6107586587) (lf 25233924152)) (node (node (lf 1351717) (lf 16644104312) (lf 1351717) (lf 1351717)) (lf 4228259873) (lf 7181475939) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 14630920282) (lf 2751782947) (lf 2751782947)) (lf 13624713411) (lf 1603336999258325028)) (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 16107044936) (lf 11611234469) (lf 11611234469)) (lf 129207314800843) (lf 62129722712165)) (node (node (lf 10330320810210796666888) (lf 3539303) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33538930286629) (lf 102157552558725185994768402) (lf 140203907735727)) (node (node (lf 6375596055) (lf 14227767301) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 696397) (lf 210015244632158))) (node (node (node (lf 319495) (lf 3178789) (lf 319495) (lf 319495)) (node (lf 10920724715757726105608) (lf 10201137176) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926681115943859833552900) (lf 1062977070777794724)) (node (node (lf 5570256915) (lf 3539273) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 136353804124246) (lf 4228243499) (lf 4228243499)) (lf 14027432139) (lf 110016382146554406048989228)) (node (node (lf 7969822190145161560200) (lf 3506545) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954128038) (lf 52232641372183) (lf 1657386792661942320)) (node (node (lf 2214846489) (lf 17046683653) (lf 2214846489) (lf 2214846489)) (lf 95509714816837451367415836) (lf 8523604047) (lf 141304359002353))) (node (node (node (lf 368645) (lf 3195179) (lf 368645) (lf 368645)) (node (lf 58827831877675) (lf 125355600674856) (lf 58827831877675) (lf 58827831877675)) (lf 5839069255) (lf 131957033566376)) (node (node (lf 46732801187861) (lf 3424597) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 138554169589866) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449862223) (lf 139104396091597)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 12416524441) (lf 119311441764505) (lf 9445818463007429755056)) (node (node (lf 3422904355) (lf 14228185172) (lf 3422904355) (lf 3422904355)) (lf 12819325103) (lf 1144036915530088654) (lf 3350935))) (node (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 17046683700) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154248) (lf 131407546245347)) (node (node (lf 10256777031044749778950) (lf 3440993) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 1080961228892078224) (lf 5436448841) (lf 7584211023)) (node (node (lf 499741) (lf 1105925) (lf 499741) (lf 499741)) (lf 11584834533905444192282) (lf 12765570287405265141786) (lf 136904835801273)) (node (node (lf 55528894275619) (lf 17046757502) (lf 55528894275619) (lf 55528894275619)) (lf 11806195463340117327904) (lf 811075) (lf 3326221))))) (node (node (node (node (node (lf 548871) (lf 3293455) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 426001) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441184869865881632) (lf 15369789635)) (node (node (lf 9961593105864873607174) (lf 3162431) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 125356808634426) (lf 3020251173) (lf 3020251173)) (lf 58829979639883) (lf 130307900137643)) (node (node (lf 10671562903) (lf 3375461) (lf 10671562903) (lf 10671562903)) (lf 3959840803) (lf 114912791199888) (lf 7449960527)) (node (node (lf 12684861589) (lf 1187973) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 122060489179290) (lf 2072701))) (node (node (node (lf 73733) (lf 3490073) (lf 73733) (lf 73733)) (node (lf 11342766243) (lf 16107044881) (lf 11342766243) (lf 11342766243)) (lf 1017924579749298371) (lf 130307497681093)) (node (node (lf 1187977) (lf 3195205) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 119860995244116) (lf 15906250925) (lf 15906250925)) (lf 1679437) (lf 59930565189709)) (node (node (lf 101715094462613) (lf 3178861) (lf 101715094462613) (lf 101715094462613)) (lf 11363464594523139899412) (lf 5704818709) (lf 1080995317913600174)) (node (node (lf 12819112095) (lf 14630821978) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 8389304397) (lf 1720444884026638398))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 101716705222823) (lf 128653061865496) (lf 101716705222823) (lf 101716705222823)) (lf 954875284410613892) (lf 196819964149798)) (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122169894) (lf 131956025983066) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15906480325) (lf 139104396091627)) (node (node (lf 50031738707987) (lf 3473779) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 12617996332616565440534) (lf 132507192074449)) (node (node (lf 270361) (lf 10200743943) (lf 270361) (lf 270361)) (lf 138551150198940) (lf 69825364451407) (lf 141304291852528))) (node (node (node (lf 1286289) (lf 3440943) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 139649252048936) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 118211393151171) (lf 61030211084363)) (node (node (lf 117108257235091) (lf 3408215) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703017) (lf 138555109113976) (lf 3288703017) (lf 3288703017)) (lf 13893198023) (lf 9298240007368016167084)) (node (node (lf 981886983952629915) (lf 3441021) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 136354006220952) (lf 1859763)) (node (node (lf 12013838499) (lf 15301640199) (lf 12013838499) (lf 12013838499)) (lf 17114325167) (lf 778321) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178773) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 589841) (lf 125905692565667) (lf 125905692565667)) (lf 5570601027) (lf 1053967672365564066)) (node (node (lf 1302663) (lf 3350935) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (lf 120410416455883) (lf 129207851638955)) (node (node (lf 118208171532435) (lf 3506533) (lf 118208171532435) (lf 118208171532435)) (lf 1466515) (lf 5704933443) (lf 8523735119)) (node (node (lf 2214846487) (lf 11275378728) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 745549) (lf 17181941996))) (node (node (node (lf 1122437) (lf 3244315) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 16912449553) (lf 1384489) (lf 1384489)) (lf 55531042021443) (lf 130307766132901)) (node (node (lf 1204243) (lf 3227975) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 136353669906516) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315497035) (lf 68727060930661)) (node (node (lf 119309428007063) (lf 3285391) (lf 119309428007063) (lf 119309428007063)) (lf 12416606359) (lf 118761551593620) (lf 62129856946257)) (node (node (lf 14966579355) (lf 15704563818) (lf 14966579355) (lf 14966579355)) (lf 4094074925) (lf 6376087639) (lf 140203773386943))) (node (node (node (lf 79791760533807327459983364) (lf 3375401) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 139648178307096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276964839556) (lf 1612349146315407398)) (node (node (lf 1220629) (lf 3162451) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 6376005711) (lf 130307900350669)) (node (node (lf 87421711769747) (lf 3375481) (lf 87421711769747) (lf 87421711769747)) (lf 31339638497305) (lf 122609976533143) (lf 141303419314385)) (node (node (lf 1335331) (lf 425991) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 122610245099727) (lf 3195139))) (node (node (node (lf 1417349) (lf 3309873) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 14362001460) (lf 102815948431523) (lf 102815948431523)) (lf 117661570228358) (lf 61030076801067)) (node (node (lf 954848892909928580) (lf 3539287) (lf 954848892909928580) (lf 954848892909928580)) (lf 91882494582086001678942224) (lf 16040714439) (lf 9298240007367613317292)) (node (node (lf 4093878299) (lf 3359103) (lf 4093878299) (lf 4093878299)) (lf 33539064422427) (lf 6376087627) (lf 25233924152)) (node (node (lf 12013887651) (lf 16107044871) (lf 12013887651) (lf 12013887651)) (lf 4228358177) (lf 193520355377184) (lf 3227913)))) (node (node (node (node (lf 1204359) (lf 3162391) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 14362001425) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6644359235) (lf 59930162274341)) (node (node (lf 1695903) (lf 3473729) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 14630469704) (lf 7315365933) (lf 7315365933)) (lf 129207314784459) (lf 1062978719843958954)) (node (node (lf 1253401) (lf 3424615) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 5839151123) (lf 132507192090831)) (node (node (lf 4228112411) (lf 12483338298) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 8389353557) (lf 140754468831420))) (node (node (node (lf 1105927) (lf 3359011) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 92369177608216) (lf 26940786663433) (lf 26940786663433)) (lf 55531042086981) (lf 1062977070778040484)) (node (node (lf 1812127763) (lf 3424585) (lf 1812127763) (lf 1812127763)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (lf 630853) (lf 68727060930605)) (node (node (lf 7969714099905612644488) (lf 3441009) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819259543) (lf 118761551593620) (lf 1657386792662171728)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107741) (lf 6376054863) (lf 1153061708313116862))) (node (node (node (lf 237585) (lf 3506473) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4899528771) (lf 136905372803241)) (node (node (lf 46732801122323) (lf 3342675) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 139653278580836) (lf 12819226791) (lf 12819226791)) (lf 7449731147) (lf 139104396091621)) (node (node (lf 120407060603027) (lf 3473785) (lf 120407060603027) (lf 120407060603027)) (lf 8120639529) (lf 999917878962077846) (lf 8892402629997261095088)) (node (node (lf 6644080675) (lf 589831) (lf 6644080675) (lf 6644080675)) (lf 69823216705583) (lf 140202699612319) (lf 3260675))) (node (node (node (lf 1679533) (lf 3473717) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 16107044916) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142154308) (lf 13355938164705535279146)) (node (node (lf 47830836387863) (lf 3318163) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 62127843434573) (lf 62129856929871)) (node (node (lf 270365) (lf 3473791) (lf 270365) (lf 270365)) (lf 11584834534455804051482) (lf 6107521051) (lf 141303956185305)) (node (node (lf 29139809902627) (lf 16912449543) (lf 29139809902627) (lf 29139809902627)) (lf 4094107697) (lf 6778806339) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3375385) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 15301640209) (lf 3154452519) (lf 3154452519)) (lf 15235326147) (lf 13134568224772871192612)) (node (node (lf 139273) (lf 3391811) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 16643981384) (lf 12684992683) (lf 12684992683)) (lf 129207314768067) (lf 68727060930667)) (node (node (lf 10330428900450345598996) (lf 3359083) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339638464533) (lf 1744981) (lf 140203773485263)) (node (node (lf 6375858207) (lf 14228168788) (lf 6375858207) (lf 6375858207)) (lf 4094124085) (lf 1024085) (lf 210015244632126))) (node (node (node (lf 581639) (lf 3195173) (lf 581639) (lf 581639)) (node (lf 10920724719606218145800) (lf 116558433779736) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 117111747289283) (lf 7449894983)) (node (node (lf 82814444134824463330082835) (lf 3162443) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468971) (lf 138552827412566) (lf 7449468971) (lf 7449468971)) (lf 13758980293) (lf 110016824881924623630434348)) (node (node (lf 1269787) (lf 3539313) (lf 1269787) (lf 1269787)) (lf 104465954128022) (lf 1540282755446358086) (lf 1657386792527724592)) (node (node (lf 2214846489) (lf 17046741118) (lf 2214846489) (lf 2214846489)) (lf 139100906021037) (lf 8523603999) (lf 141304358969585))) (node (node (node (lf 368669) (lf 3244331) (lf 368669) (lf 368669)) (node (lf 58827026554915) (lf 128654135607336) (lf 58827026554915) (lf 58827026554915)) (lf 5302181955) (lf 136355080077480)) (node (node (lf 83417800140907063963435012) (lf 3473749) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 139653681234026) (lf 1450033) (lf 1450033)) (lf 14027448523) (lf 139104396091565)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 16711622825) (lf 136903762043033) (lf 811091)) (node (node (lf 6644129827) (lf 14362001415) (lf 6644129827) (lf 6644129827)) (lf 12819325087) (lf 1004422578034032798) (lf 3416479))) (node (node (node (lf 647185) (lf 3391803) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 12482838586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142137864) (lf 131407546245323)) (node (node (lf 10256777031044682629126) (lf 3473761) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1466419) (lf 62127843418185) (lf 7584210991)) (node (node (lf 10805813403) (lf 1089543) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 122610245001371) (lf 140754200363224)) (node (node (lf 29140078370853) (lf 10200743953) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969646010416) (lf 811043) (lf 3162383))))) (node (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1187892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 15369789603)) (node (node (lf 1302673) (lf 3277119) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 128655343566906) (lf 4094009387) (lf 4094009387)) (lf 58829979607107) (lf 131407411962059)) (node (node (lf 118208171548823) (lf 3391845) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 131955422773392) (lf 7449960495)) (node (node (lf 846764701413228692) (lf 10200743941) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399583387) (lf 14698496154) (lf 8389500989))) (node (node (node (lf 172037) (lf 3522841) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 16107315312) (lf 11745435815) (lf 11745435815)) (lf 1613893) (lf 130307497681061)) (node (node (lf 1319057) (lf 3342661) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 125358553464916) (lf 12684992677) (lf 12684992677)) (lf 5436448843) (lf 59930565189677)) (node (node (lf 119307280507029) (lf 3195245) (lf 119307280507029) (lf 119307280507029)) (lf 11363464596172608667668) (lf 1531270608053633044) (lf 1144046262788145326)) (node (node (lf 14966595743) (lf 15301640197) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 8389304349) (lf 141304358887647))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 131951596797976) (lf 128105521160359) (lf 128105521160359)) (lf 1026932878448541828) (lf 1612349146315407398)) (node (node (lf 12013723795) (lf 3178833) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (lf 1062963875027697860) (lf 132507057873101)) (node (node (lf 10404224882845128286226) (lf 3506547) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639465) (lf 122610110881991) (lf 132507192074417)) (node (node (lf 88521290514576) (lf 10201653272) (lf 88521290514576) (lf 88521290514576)) (lf 138551150084252) (lf 69825364451359) (lf 141304157634800))) (node (node (node (lf 1417361) (lf 3178801) (lf 1417361) (lf 1417361)) (node (lf 10994736881380318609451) (lf 12482723892) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 963883583311200390) (lf 61030211084331)) (node (node (lf 117108525670547) (lf 3424599) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695672361) (lf 139654620758136) (lf 62125695672361) (lf 62125695672361)) (lf 14966972619) (lf 8855504637150434525356)) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 34638710399027) (lf 136354006204568) (lf 1851570)) (node (node (lf 11476983971) (lf 15301927012) (lf 11476983971) (lf 11476983971)) (lf 17114325151) (lf 778273) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 1187912) (lf 125905692598437) (lf 125905692598437)) (lf 6644342851) (lf 1876069)) (node (node (lf 1433735) (lf 3375425) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 129206509478091) (lf 1071986469458690250)) (node (node (lf 14429642899) (lf 3539301) (lf 14429642899) (lf 14429642899)) (lf 12550824099) (lf 5704933395) (lf 8523735087)) (node (node (lf 4228128799) (lf 425989) (lf 4228128799) (lf 4228128799)) (lf 102816351084699) (lf 1024091) (lf 140754468831420))) (node (node (node (lf 1220741) (lf 3277083) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 16912621692) (lf 26940786663461) (lf 26940786663461)) (lf 46734412161093) (lf 128108474179749)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 138552693194836) (lf 1433647) (lf 1433647)) (lf 5436448837) (lf 62129722662989)) (node (node (lf 119307280490633) (lf 3342703) (lf 119307280490633) (lf 119307280490633)) (lf 12819308695) (lf 14497259668) (lf 62129856946225)) (node (node (lf 12819095703) (lf 16107044869) (lf 12819095703) (lf 12819095703)) (lf 4094074909) (lf 6376087631) (lf 140754603065566))) (node (node (node (lf 79791760605864921497911300) (lf 3408169) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 11274715176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 136905372803301)) (node (node (lf 29138736029715) (lf 3195219) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 7449747535) (lf 130307900350637)) (node (node (lf 102815008792731) (lf 3408249) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 122060287959238) (lf 141303419314353)) (node (node (lf 2617548835) (lf 1105972) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 140202699612375) (lf 3219847))) (node (node (node (lf 1679493) (lf 3375413) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 14630469684) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453701) (lf 13355938164705535475786)) (node (node (lf 954848893111279748) (lf 3391835) (lf 954848893111279748) (lf 954848893111279748)) (lf 97318524526761) (lf 16040845519) (lf 1957999)) (node (node (lf 237595) (lf 3383707) (lf 237595) (lf 237595)) (lf 34638576115739) (lf 6376087579) (lf 25233924152)) (node (node (lf 15235113123) (lf 16107233392) (lf 15235113123) (lf 15235113123)) (lf 4228325425) (lf 1859683) (lf 3326217)))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1335431) (lf 1335431)) (node (lf 1026915284316102788) (lf 14362484822) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 97322144410151951708749891) (lf 1603340847750594628)) (node (node (lf 1695919) (lf 3506497) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 15301640264) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 120410416439491) (lf 1071985919098699946)) (node (node (lf 13745439023113) (lf 3457383) (lf 13745439023113) (lf 13745439023113)) (lf 33538661834773) (lf 6107586627) (lf 132507192090799)) (node (node (lf 6375596059) (lf 589829) (lf 6375596059) (lf 6375596059)) (lf 846779546229620890) (lf 8389353549) (lf 2089087))) (node (node (node (lf 73735) (lf 3457315) (lf 73735) (lf 73735)) (node (lf 26940786647049) (lf 10200973336) (lf 26940786647049) (lf 26940786647049)) (lf 97926090784102505085681668) (lf 1044961022799544484)) (node (node (lf 3422740499) (lf 3457353) (lf 3422740499) (lf 3422740499)) (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (lf 7315497029) (lf 68726792429645)) (node (node (lf 7969822186296669536392) (lf 3457393) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12013854871) (lf 1761367) (lf 1657386792662171696)) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (lf 68723570810925) (lf 8523604055) (lf 140203706269886))) (node (node (node (lf 368657) (lf 3522857) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 117659019165736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 47834058006599) (lf 136355549880548)) (node (node (lf 29139004497941) (lf 3375445) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 131957099724906) (lf 16040452263) (lf 16040452263)) (lf 6375989319) (lf 132507057823949)) (node (node (lf 120409073885339) (lf 3506553) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 122060220711062) (lf 9445818464107209818288)) (node (node (lf 2886000675) (lf 1105992) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 140202699579599) (lf 3293443))) (node (node (node (lf 918828892453732484) (lf 3506485) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 16643981364) (lf 129205167055019) (lf 129205167055019)) (lf 12101424440460528091144) (lf 13355929156955920744490)) (node (node (lf 47830836371475) (lf 3375457) (lf 47830836371475) (lf 47830836371475)) (lf 797232803100295312) (lf 5436465225) (lf 62129856929839)) (node (node (lf 4093878293) (lf 3506559) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 52232909905995) (lf 141303956185273)) (node (node (lf 55528088969251) (lf 16912539772) (lf 55528088969251) (lf 55528088969251)) (lf 4094042145) (lf 6778806307) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3408153) (lf 1597603) (lf 1597603)) (node (lf 3154436131) (lf 15302008932) (lf 3154436131) (lf 3154436131)) (lf 13624729795) (lf 1603340847750348836)) (node (node (lf 270353) (lf 3424579) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 16912449608) (lf 15906218155) (lf 15906218155)) (lf 981897982156300482) (lf 62129722712141)) (node (node (lf 10330428896601853558792) (lf 3391851) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11363464596172608782372) (lf 5704933445) (lf 140203773485231)) (node (node (lf 86441664369572614550798358) (lf 14362001413) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124077) (lf 696349) (lf 210015244501054))) (node (node (node (lf 1122439) (lf 3227941) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218129416) (lf 117657945423896) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 125907840311491) (lf 7449894951)) (node (node (lf 10134659219) (lf 3195211) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 139652339056726) (lf 4228243495) (lf 4228243495)) (lf 15906480331) (lf 110016824868412175078228012)) (node (node (lf 32437673631771) (lf 3359091) (lf 32437673631771) (lf 32437673631771)) (lf 101167016493206) (lf 1540282755446358038) (lf 132507192107241)) (node (node (lf 270367) (lf 1187847) (lf 270367) (lf 270367)) (lf 139100906021021) (lf 52232909938767) (lf 141304224751857))) (node (node (node (lf 630813) (lf 3260715) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 131952670539816) (lf 58827831894059) (lf 58827831894059)) (lf 5839052867) (lf 136355549880488)) (node (node (lf 83418980732527781374738436) (lf 3490133) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 136355548954736) (lf 3288719401) (lf 3288719401)) (lf 14027448519) (lf 139104127590605)) (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (lf 16711622809) (lf 136903762026649) (lf 811059)) (node (node (lf 87650737709102135901454371) (lf 14362402902) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17114325179) (lf 1144036915530088606) (lf 3449251))) (node (node (node (lf 385055) (lf 3440955) (lf 385055) (lf 385055)) (node (lf 1053944578930204834) (lf 116560715481146) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1663051) (lf 131407546245291)) (node (node (lf 87421443301523) (lf 3490145) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 7583965261) (lf 69826572574799)) (node (node (lf 10537361557) (lf 1106053) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 14899962058) (lf 140754200363192)) (node (node (lf 55528357437477) (lf 10201735192) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969646010400) (lf 7181459523) (lf 3211535))))))
set_option maxRecDepth 524288 in
private def p2305664 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ea63fccaf131e00a4013878318fe1efc3dc89af137614ec17e83090646264c43783cf194d14ee0788029004a0cf419f83c90432327c4c589970a7608ea63fc029004e26dc65883b10f7a0c9c4d788730fbe259457e852b134e11043118b9f0ecd2e5e4d9898f1172261c078899f0aba32bc5cb899b19122e5c4cd8c870fba22cc01580250f7e31fc4d74c87805600a40138c86972f00ac0128b6d0aa6113c275899708f222cc3ee8871172d30c66508c30972f00a4013832317220bf44c98b97067932c60148027136e1f0c1d88ca1177a0c9a657c8b906be261a656c5b718a232ae5c3853c91cf254c4734ca992de238a5c0c7810abe266c6018b8111b9329e3f3896d18a12cb62af899b18062cb46284ca585d608fa651cb75120932863278c8c993f194c4d38c670df2242c3ce87e112e932760db8138993719543e14887900624b44434c998bf2325e22d864298fb180c3484c3d8c061d9a45cc8b913660d5c0138025187a31da61bc4cd186d201e015802518f91f6e04287db100d310e20187310bd92f363ee85f1179922e662188b8992b0ea41ba4c818a0217b262ac91112de22c245ccc81038a315229dc02b004a213442a87e70fc625b445c879f0a7611e2649c7650d2132462db8c0e991f057c2c44c8d98ce269a640cc431901322e1a28780991316744db4bc3805600945e14c81933e32042ac899b005600a40138025038a048c40f87dd131e321e43888d9064632163b08526990717ac23e4c8181e2267c013802519021f844118c769903154c227802b004a22dc23c899698ff265c63ec50108f931ee2d5879e98f310642344c77838a048a63ac15f073131ce36b807690af1f9442b485192a62142638cbb3120931be386879a98db30fc1934c6b97962dca634c5bb0f45319e0158029174930b636d8c2c98cb2bd44394c638c9217bc3b34c618df2317e2f8864298bb116c62dc5f10c913166601899a98af17c437c864498ab009c012812310462e063f088b7005600945c04c5386120f7c1c94c518b6e1e7a627c79d189b2c2c4b64c4b976623da624c029004e00940918327188f30d440f4bd98f622f643d94c4585aa0262621c349131d31063ef88fa965b2cb44b64c3f986a224261ec82518771f8c4ab876e987316ec2f68c37899e1e6a61ac96310e130ce5e9879a986314044d74c2f92c6241a616c6dd00ed30ae4ab8c2992022092613cb7511ed3096381864c98471f7c4a8482992b620a2610c95112a6224a60fc6f90f3930763ef89510ed9306e1ff8c1987361e4260bc08502921ffc415c95d105530563568b70982730244374c118fce25b4607c6f90f3530363b78bb50f3d302e29e84d90f3530263f3896d0f3d301e184833c980b25b43f389310e6d300e015802717f930063b785f917ff255459f864497fb142429348538fc2214a5fdc86f12de24fa5fcc5cd17ef126c2c44bf58dc201da5f9c94f17e3258c4b04bef8ab21e0a5f6c5590f012fae2ac855297d31f744894be78b621e7a5f2c5ab0aa12e865d0885297c717442ab4be196f60c7a5efc7e712da1e725eec49d0b112f6e3ff870f010921e63f2887897b3176438d809897af1f745eac94f0edd2f4e5da876e97a31dc44a7896310e20c8a5e7c7e311bd2f36483861a9797149c5e4c90b127223725e3c8df120221da5e2c96311b12f0e28086f908fa1e745d988b097830c8c5dfc61b177b2cc443a4bbb8e1a1e725dcc6f90ee62ede3ce8bb5929a2ece4b7896c9763190c5d7cb7512992eb65a18770975725444a989349753173c2ab4ba788b2190a5d2c5f10c352e8e45b8ba1927225525cfc97b00462e76186830b00412e6e4a5884697330dcc43dc7e710f52e5e4c0897b07ba0f6c04c4b958fce2e4e4a6877097230bfc5c7c029004e0c8a5c6c7e311712e2e365878e9713118429e84db0c852e1e4738b8592a625ca456c94b11592e0e2fc87629703265c5bfc45b08f116fe28885bf16fb118429e4b7b8ee22d065a0887096f320bc42fc92d10bd2dde17f83a9063d2dd64b7891096e710cc30d4b718be218625b7c50b0ec52db62ac855096d70ac41314b698c6e18d426286d900ed2d9e31b8635098a11125b2c2790d2d2d8e2f9869b0ce12d862f986a30cdd2d7e2f986a315f619bc5aec95f123b25bc48e4b5b8f7a1eba5acc5f30cf12d5e25f829f00ed2d56139839896a724444b7884c96a312fc3c64b4f870a160a5a6c26907292d2e1f183e101312d263038766968f1c645a2c7bb0f5d2d0e4838b4192c6253a59fc939122d2cf618f8b3b83e618e259cc3e30bb21eda59bc3930366160a59ac15f0b052cce30b8b318fc2242a597c5d50ba60262596c7e711ad2cae31c86330ca60842582c7e716092c4e006820316252ca61df8b02964f1a4434b82ab097e01da592c49500ed2c8e3ff8b2180c61f3c3f94b1f8de2191258ec7cb01aa2c6e3e4800c9633182424e8694962f18243058020962b0034589c0630f922c464ad87f0960f2c1c3fe4b0f8f721ec2586c8e316171f9c584c94d0ed52c1e4ad88c6960b24443214b038da61b4403b4b0189362bfe2e9857e95fb1ab457dc3b10f112be600680850f9a25743ff4af78ffe021257ac7df12c92bce3b1876d127e25bc4a64af1883a106c3474aef8212154a576c161001e01da575c02f018205fc0b0808700ed) (ReplayFast.packedGroup 6 0x17b26b9c06900ce183c3758a230be602ac05487570dde325a6b8ca230be635be65c86189adb1dcc5a186189ac714245794d139a26358c3c84d518de635443cd4d6b838a32026b4c76f1acf25343f3896d1acb1c0c3cd4d639a26183c03480671ac628ac3df86e70f25358e65c8d5f01a6288c6b0c5f30c31357e6898a230d321a8c3c98a2e9abb0f3c5f34d5b8f761e3a6accd531465355e1e78d55838a0ffa6a9c7bb0f19344e6898a2b073603340698a0706a235165bd83269a7b0d5c3b84d13822a01944c28d13142e15640774d138736288c69e8d450d321a6c6894d4d8c1a1d9a44cc97907fe1f963f288989a8b0e6c69e80d3144617cc6a68d451aa325b43f389050c31353e39487589a9b0e6c06680d3144617cc30c890512161f9c3f088e3122221d4507845b0c861bbc3818a330f5e16ac29e8761064a281a6a5c45b1a931c0c3214d47873603341a28327140d35163df87b9144e28cc6a1c6f31a1934f60698a230be628bc3518d0f12ca1f7c48486189a6f28cc686c5b70f35034e51185f303e6034c3ee8913196a28ac69e8d371a1935062ce8a129a7b32d45158d3d140d34fe57a8d0e9a7b080469dc35d140534e611787369a6f02a4052824d04ae086432a8b1f144d2bd657a89089a6b140439a4d338a021cf2673c0a9014a339a65accb501a534c622d86489a5f1c0c3224d2d845e0ff2695c4310c2d34a6214845308f1349e2898b1a9a4b071408e4d238b3a28ba690c4270a65347e34c87929a3b149c68dc59f1a3314342878b149a2f17cc35284350c2d345611b81229a2734245134cc7815602a434c869b198d344622d85409a1f1a8c3c440d381a634365018d0b8402281a684c7bf0f19341e3dc878c9a0b156450784331425340e2f98d018d36185a67fc1c101ae047267dc3c906852c8e00688450f9b25743e64b11838a1012582cb23010921c60318b1110851f8e148828b0809034e51185f30fc6289c34d86f101a5211e62a847481a7241c0f98617108e28ac3b5894d12a21f9c3ef8911126a191439b81cf0516034c5034847941e10cc5098559142e1f3e22d85010e6a2c1449840d3845a21c44df89810152029404d876b129a25443f387df122224d432286430e6a1cdc10c8409095e11bc1268345108e1f3c3e687f3114a003403184370606034c67cc17b0641211e15989bf108a08823f1c96103e6288c2f987e319f21de4515876b129a1f9c488896d140e07ec67d8a330e0608b44df809b0c8a190c50784590f361e7415f819d0fa7021440087d3108e088267ec6790ce212b42444cfb8f7628bc3518afa99f325842f980a9014a093412b82190eea28ac3b5894d0fce2444322870314661eec51786a319ef1e241d88a068fc7288c3f186990d461e345174cf58a12285a679c2fd05fe282c1ef83430a921eca674c0d706412ff606c8bfc8fc7241c0f98a230be6185c6748a2b19da1f8a677c64516172c2c4884ced8696281a412c1c50bd91f8e51185f303e6283c2198a1319d228ac3b889570fc620944a887df11f6224c4a687e7122210a467686ef0e0628cc677864908b6285c2ad89ff0f620f241ef8a0714160714678c39d07fd33be3818a330e0e1bbc0e7822d10fa21c44df898104421ec4503884507920f7c3e78a0b0f9a0bfc1ce8375001a02c41904ced8c86113c22d846f08e2285c2ad89ff038a17b409085ab01e2155a675c1c5024133a605480a50caa339e1ae825699cb0d2c671c2ff073a0c7a670c7290ead337e3f8806299bb08045b94cd18b5616c46684cdb97e61dba66cc76b1455335e5078cd58866185a669c3510edd33462bf8a1a999f0f241c84b1b8f962c6a666c76b129a332e3f388e31993116c29e4cc78eb6289a662c0d90641330e65a896099832ef430c4cbf879e1e8245ec95b11790f1620d84bd08950f0e1e28071078532f626184c10c6532be02080450aae277a643c34d0092048a5ebcabf0ab22ac2596c55b0aa50fb64cb83ed165a0fb464388b9130e32bc2ad899b07da2f5c4c74caf81e2154c22783ed195e265a65dc34b0edd32e65a1876a996f089419f48d98a4e236465ac7dd1967253c3b54cb198461daa596cb2d133d32be0158025195d22de49c88b6965b32845964caf88f2328645b87e1191725543b54c878696263a5ebcbd7190d30c634c863296ff26ac35189a6965b00ac0128b7e87df1dbc6018bc5129d0fb64d983ed07de22e44c38b2d1862322a64fc64918ff086419f4c31805600942af855d1336265c4cf8c3118052e5e3f388e30a792cb61a2877e87df0fb44d9898f165a0d1c4c586530caa269c4cb89af18ce241c48487dd0fbe24cc4b28afd136e1ee44dd86f90a021cec1f78c9e965b0d1445c898718fe267c3c1855f172e266c4cb88d90fba23e42ce89b70f7e1ee44d789bb0a022cb42db83f10bd932265d9895e98ff22e44c38c598aba1e0a5c0cca30c9114ee37c8bde87db26cc1f688b9130e14ec4cf835f170130c646c88dd0fba1f84459890b186211f25cbc55f18b1237e3898b5a8a7722e44c3855d195e1e021f6c9b3172e263c45c89870052009c29d855f1336265c6018c870b3a237c3ee89b70fc623e43df87b910ee26bc4dd83270a022cb42db83ed0bd914ee657898f0052009c63f899b1806167446f89b70fc61efc3dc88770f0626bc4dd832305fa)) (q (ReplayFast.packedGroup 6 0x6bc2ab4e6d8e361c6455189db1cd70264732c5d907ce1eca731c7131cb217c438d87190dde398c55489db133a28444ec899b0132354c0c48699185a059c1df818114fe0bfc5978aa50a223992731c5f11cc539a60c085869cc7354c72d8e630a652fa622d876317d2190a732c763128a250449c89631246239433786710b7e120412d8e6a9cc71bbc38987191aa6399434c8427006630b41df8e631cd139ae12f8b048ffb256c3fe4e69884e39a4599cb33128939a653e82ff0ec5399e5de831e9ccb396c36d86990a2214cc2138033185a39840c08587152a398e22d8e5e9cc3106c2504e5f8c86397665186169cb700bc0c28c2c9cb3395438d871315a2279c4d48acd154e17e46a9873f185a1df41df81810ab22a1455a8a9705fe116c72c8d850a222b04597cb2f0b0536163b18d850a7939662d585ad0b062b0272bc45b0b5a378a72ac7bb0f7a2b92729c02f006614ca728c7c70f5d393e04280f9100624b440d490792c6241a726c3c90f6d392e17f831e9c930f7c1a14e479aa214f2722c1f316e1390e3dc87ae9c831ef43be4e3f8432192271ec2eb0e79375e2f88dd69c7724c4703490992a6109c48486169c730c241a148db92a6236a71bc95312112c5e4c289c3021e2c5a410c9531041245e48b89749c6b1a342c44e3392a622d25d8c76b0be22ec2718c68d073138be04380651c4938b637886429c572e743b34e298ed62e8c23a4b9d930a270c5ce4e27810e01941848e25861a0582711c3b1064138862f886ad19a9387e18487669c3b1bbc3484e1b87921e7270ccb3f11d12e565ca89109c2f380444a4e15815602a437787570d8a384e3818a22970b1d8c3cd8b85128537566ea87349c231f7c6304e0f8a9e113c6304e0d87920cea705c1e50c71382608489fe9b8f1bcc6e38d709c0f0bac39d4e0585d6380e4ba873b1c0324e449b4dff88b637f628084749bef02240458df69bf71b5405580a90f7e193c3ad4df98b6236726fbc6030e4937d61e7879c9be70ad46f8c0850ffe257417487f300c537be22d8c5e9bdb1a6c6b04deb8df2116c655879a9b6f36dc1fe4cb594461a6c65a8d60900320040424de997621daa6f3c2eb1405379622d8de38a7a23a448bc939122e190a6f0c6511405377e3818d9c91ff240447f4ddd8e261eda6edc69b0c312d765ae86709bb3127458c838f0b11375e35686169bab14045074dd38d3218d26e8cca911ed373e51187130ead373638985f91445372e5ba895e9b93140437c879b1b8f1cd44b6c96d1b8b25bc4984dc38f821d5a6e0c6f91b3936fe3e1877c9b7b029c052810906be04e2483c90716e136ee37885f90c852d963058b649b730c241c84db787361a643c74db587921ec26bcc44f1af1369e0668da68fc31f8434c89371a6536ce1e487371b631bbc3d84daf814e02941a2835713fe04242ad81389b5b04245964dab889e2bba6d4c1c513fd369e21385309b4b361c3b34da384022dc26d0c55d13fd367e34483989b3b31343cd4d9b8e521d526cccc4d1ae12456377879a8fbf24543ef89730f35365e393868e9b2b1a6430b4d9392a21daa6c8c0d906452fa65f489409b1f25cc6c6c9531229362e100831f177a2dca6c4c39d06e935ee033898503ca084249fc321061235ea3f3c7e7127e1d8a6c3c01b003a18326c2c8e512c62502620c0a7014a0d141ab813913fd254662089509b0708041934d8184022e926bfc2eb047935f6654894c9af70e745054d738a7e30ee61d88ea9abf0f7c1e048e38846127a3eec0ab01521c4c36287568f97288c2f980d30fba1f2c30c89050fce244447180ab01521ef43ac86ef0c86354622d8a0e8f971a6c3e58a26998f0bac39b48e39466288c3ee80d30be6183c05580a9011602242db8d51144e1f2c30c89050fce25b46a780ab015201a403387bf0f361bac37787548fbb034c51185f30fba28cc2db8d51144e331c6af8a0e8fbb283c4718775144617cc0698a2f0d46186448287e71222241c3ee89331ae5238e3ba80d3144617cc471861919c31a643c648e3920a1f9c6bd8a0f11c614242888a1319c2286a6bdc77500ce183c03486e70f1935e637786429ae31bcc3cd4d5f8c3224143f389111a9535462f9869b1aa133862af89ff141e0fd43078a23010e01a40338065130a1ef467086eb0a661e44223841b083a00742c38767070a0582670c5f3015602a43ad87570caa1bbc501804908b6190c48887e71162348423c4cc7944602ac054808b01121a643e5877519c1238e22d87bd144617cc47189110a7a190c2d586ef0f5d31ae1ae833e8f971a8c66387bf145d0fd60698a230be603341fa89ff0f96284c6af855d142e283c284843318d5357e5158a2301a60fd44ff87cb142617cc5078d3799722dca3e5c7cb145e17cc2af855b1456285c3b5894d129e1f9c3ee896d120e186434c869b144e354c5198d138b6e35923f8c39b0f251f2e2f986a30b3a284c2af8d6f14550fd606680d31abe344c6b88a2b144617cc0698a2f00d2019c30786eb015602a430c8905120e24243f387dd0fbe24444b6881f11f224cc4b28d0f02f616742d08a130ab2283c50b8d730eea0fd451387550f7a1bbc69b43f5937e260404d85011a661cd415b828d0dea018c3f887cb0ffa07141fa8085023a066c2f64d73944635cc5138d778a021bc439a4d75837a) (ReplayFast.packedGroup 6 0x2f2440c89b1101209e44d88269017240440547fb92021fea44fc90111d50a5e49c829683bf24e40ef476392921d8a44ec9470ec521964a1876290c725143b1451b91a6146a41cc8cf0a3520de466851a906b235428d483391a2146a20bc89d082d20c644f84169017228420b42c590ca0b1214bc863052d077e41b81de901320e40ef4805906a077a0cfc833033d200e418819e817b202c05e47fb901202f2042c80501091fde401808480c71fec03147f58fea018a3ecc7f700c500363ec800c8faf1f5c00647d58faa00323e8c7d10019397e2f88e5e9b4b03246d24ef180523bc25b3c5f116cd3b963018ee499ff0d2467f4ef58de23262612c5f918490bb605082ec81bf009c06f40e1804e0382102c0290409081e014820681fb00e407e40f9807203e207dc03901f5088601d822088c700f42314439805610e221bc02b086d0136012804c8097009402545038146140a027c025009d037601380dc9ddf02a477744c38156130a6dec55d1b7931e60228c788fbb1eec3ee45078156141a233c04508cd11ae022846a88db01142364469808a11a2224c0330891014e01f80528a0b02ac28240eb805e03aa076c02f01d90bde05482f685f702a417d41c9814e07220e5c0a70395014601f805096d70a0c5b541138082044a222c033088903be01780ee85f302a417c42178062085a0e3c0a7038d08ae021822a889700cc22544478066111a226c033089908560188214842700c4109421180620842730c4bd1cc10f1601983c49de7194c3c14ef18be217ec2fe87c9801a081c3e4895b10753bbe14c82f89ddb07141a483fe9dd701d41e34ee9893615fa5c1c96d0f3925064b1894117053b9e24d868e9dc713bc270875889c71d4c271875a9dab11bc39a49239272248a48fcee30edd21ce4a988728fff258c48f47f38b461c2404287ff12ba1fcc76a86ab0d52018a772c6cd0d1e12f43194ee392c2253a770c1ad07253b7e36386c900ed3b76581878e9db709c41c847fd8ffa021276cc29f04f93a4622d8e909daf0a4c18f443b88f611f4204843a9dab1e241dc83b70b42018a769c5bd0f3d3b4606b83b906413b3e0bc83208ff3018c47a87f89d9b1704288853c9d971a743c44ec98bda24de49b893911f922d64a988b508f53a3674687349d8f1be45554eab9d56153a762c5f1154d221e44380848f9b1f340064ec3889e1e6c2d585569927324c1c84ec187363afe0668320914b25744524ebd8d362aa275dc1e903ce0e4275cc7650c06181c13e83909d6f17ac39e4eb599121e224b0c96312c21e22759c2cf07313ac634c875a9d5f16c46b24b07960e0212756c27907213aae2d5879a9d53086412a4ea783e6093a752c5cf0f6d3a8e16e8ea18432093274fc1b70bd93a4674886429d3b194c3bf4e9b8d5a3a3a6e2c735122337144884e99987a2aa274bc49908493a562fc8aa89d2714445524e918eba1502747c7371d1b1e24745cbf1126531ce1cc839103022c9a372c0850ffa1fa236cc6d918e51b8e37180750dc922a64ad88a89d13372c3224e8780e601c43734e858f223a0e2c1857f055606045a880769d0306bc0d98b6c9cff116c73ec76b1afa150a735c2d304f933ce2da85ed099614f2657c07300ea0f02622c5010de21a7439a4b678eda2ebc3244b2f96ce00cc31b44c389861412485c90b139e2cba5ecc2fd0ecd2cbe7358cf30f7a2f641f28b2e97d725043b14b2f99e639ac5974b6f841618d2485ce6b0f7a33cc29b890b0b9e1ecc3d78caf0e362cbe1f3809892171ef4597890b13ce2d2e36a878c921739ac67987bd17b239ac6798b4b12152cce0218c44965f39ac3de8cf30be22ccc2ac877d0f22242c32a839b1cf62dbc5f58b2e96671ef46708e6b0f7a33cc4858b331cf71c6c1f087b096672dbc5998b2e9cf3195473bc35d0efd39ae2eb8b46966717c45994e638e3639561f287b09667275c4f18b3313b5242e3de890b0f212fee01780330a612fae020804513ae2fac4e54aed8c9e18ea485c7bd19e6398c38c871b16de354c15586d50db61cfc3bf877d068a157448585cf0f66160c0d5818115d92dbe17e82ff1cd5242e3b487851caa1c4c1cd890b1582290c56680d90bf22dbc5fd83209ce30a8c1e04e63873633cc3de87af0f62175c2ec8e710efe1df42ac855d06ba0d141f28e6301320bfc4eb89cb13b6271c02481c501b2048c73acc47064139c63de8cf30f621ebc2eb85d90736193c32a83e51cc6026417f8041008a275c4f389cb0be22fae1a38d8b17d6276a736c5590a5d2cce2198b3316dd33ce3de806500ce1e441e087bd0f220e6c6a986991bf6287c3ee8a230be6281c736873f0efe1df41a285590aba34140698a1313fe283c30e80d919e6243c43c83209cdb1ef472ec3df0f6133ce17f875f05fa1bbc38c871b1cd634246fd8cf30d32287c10c84331cba1912735ce63165e01040218e48965f02645a58b2e9cc7274c7354b2f8bb21eca485c7bb1aa61cfc3bf83450d3217c41cd8b2f0866362c30b890b127221d419080d906ba28d2597cd530e3626644eb8c2d03022cbc72cc58b1529395638c871b1caa398c72c8e6d1aa6396c738873f0efa15644d08c2d077e2a0417f877f068a1a641cd8e6706ba295a733c2011cce368a738c9f31576026473885329ce727cc04c4e71811a176463c87b31cdf))) (q (q (ReplayFast.packedGroup 6 0x1cea7aec70315993d2652d836f9e923eaa14bcf43052e0dbc53c8a6318262ba21b7cf431eee3d0c7ae8a7b149e263c4e68a0514ee29bc2888f850ed637e44a7894d113622846548bb3060a0c1c29e853f0f3e13640cc83d506de20042bd84110fa13d767a185f11f423d727d7c3d707aa2c127d0c2ff0a221f9c4a68fa115ce3eac5324fad8eca0cf27d0c2ff0a223e827d5c34f0ed93ea64c28fa7968232ea653c76d079e329c4a642979e860a5c7bbcabf14ae304c5364297852e3ddc5654f6b81be1f544094f619f0221ba14bc5111ed60f2414b8a7915d20bfc7b04297879214447d38a7b149e31447c2897312ea25e447388650fca14f41828307131e273422f87d11c0228142c8858d0fea0a5c75bceb714e50a5e0ff839f05ca096c14b4eb78f221e341cd86990d8a29d41758eb708013e9e1e4851105fe17c43f388a110de25c43cf898514c93e962af8f7a9ed714447b58a7b149e263c4e68a0514f23e141e78c5112e625dc4bc88e710ca23fc3f2853f05fa03c419e8345138e03d40e285ed19e60ffc201839f05be1ff4258817b19bd3e16288875f0bea17dc2f98a73079e31444b9897112ea239c43e8e011f0a14f27d1c14516293e1650289cd131e1e443c6839b0d321b141ba837314ea050c0a28cc70fa2136415e88009ed7144417f8f851ed53e864508f689ec33d846284f9f8f9a3e7640b80f89f3720443fa4f998a0211ea7cbc0a3013e17b27bfcf7f1f2b29fc2c58a829f272ad42d68ac09437286c00c8015002e234a7c8c9a313c2286452c8ac704020d3c3b78f5b129d3e3e3f38f8d929a32ea7bfcf7f1f172a9c2c58ac09f1310e47c3c00d114d3dfe7bf8a55154a2a8c5358f858a223d7a7bfcf7f1f07162c5594f818be21f9a7bfc5090b163df652c8f5f14dd3dee1af87809ebf0bfc2f88f5e9ef30bfc4504f619ec225ca7bbca59182629ba7bacf51028d3dce3e8882c852f1a9c14b4f7186be1dfa7b7c6a712a53db644f89771e2d3dae5328f531ed325c478b4f67861608aa7b2c8a112e13d8e670861e9ec317c44324f5f8ec621e44c24f5d9596304c52c4f5b85fe30d445083231c9617d42fb80db01aa0e9458d859b19bd3d6653785ad14d93d5e7a6876c9eab2a942d68aa29ea717c44504c13879e304c4c24f5190562bda7a7c5110a7d3d361aa834b149d3d2e3b78f49929a3d1e5d98f16930b0e744c24f439e863d162d885b715653d0e55f85ad15953d0613586929e7f14c420c85529e7b163c5634f3b8bae176400c4f3987460ff279bc27918e53cd627f84f916093cce5f98d0e9e630d64024823e9e5f163c5654f2d8116021c2f04f2b8db201dc22186389e530b4c16b81f09e4f09e476f86909e4b3b7c3474f23812e139c790c69712c609ea78fc08d0122177278ec0450082154a283c4e10a0d3c6e5238e3d146934be2fc8d2e9e33163c5614f17879e1e7a787cf0f1e2b2b743518ad49e271bc43374f11835a0582787cadd1e0e2b52786c3f5143d3c2e2f886a30c2d3c2649688ef1e0f17cc30b4beb97d62b5c3518ace9e0b29345328aa11e071404024847a9e0313bc2f08eff81261c9a77ec4ef0e4e177e04985e28bb7177c04a85da9df7024404685e29df31d0c3a4868e9def18243b34eef8362044a632c0a500a52fae34e86ad159927ee3018441093a14cc34789630b0e1b3457549f78b1e2b024f9c01f03da127c34b49ef8c12182c01049eb821e0cf24f3c58f11a5274e20d843d13a5278e1d486ad1386277e632878893b70104021834093af01cc0b049d38d1e258c37649cf8d22272e31c895b83c6256a4e3c35f146d270e1008b7693830d7c52149b9893a12544d2c4470a55261617f834704020c7a4bfc30b061a249a4bdc603088225be24e842492c71a3c14f869692bb07141a9840492b70a6c108495383fe2dc2010c9b1004125264d08948928f26744a34945937225124a1c9b5128524e64de8938925b26b449649279332249a480c991120123d64c488f491df26a447748eb931a23aa46ac99511a9234e4d288d28133261404c48d1930a2342467c983119d00fe016803e806b25f401a488d804622324a5c2c71ddd014e016805280a300b4028404d813a0132025c09d0095013e04e804e809b00dc026404b806e012a027c037009d02664bf80988033006404c4017802e026200ac015013100864f780209293277c010494793b600824a2c9f70041250e4f98020927327ec010492d93d60082493c9d7004124064e7802091eb271c01048ef93ce0082475c9cb004123564e9802091a7278c01048d193860082467c9c10041023e0478020811b02340104045808a0082021c043004100fe01f8020806b00d4010488d92f60082048c09100410106020802080c72234031400d911a0032445c88d1115212e446884a8fdf22343f7408591ea02123ebc8f50fad230e47a88c28fef24b43fb47d9925a1f623eac92d0fa920ce4a588328fa3252c3e8483f929620fa40cc94b103120464a588108fdb252c3f6483992ba20e2466c95d124d22fe4ae88be90b7257442d483d92ba20f2407c95d101d20de4ad8836910b256c442485992b62162421c95b108520564ad881490cb254c432483192a620c2450c96317d5105e4b184169137258c477487d92c621f2402c96f1009202644d8808833f226c0cf40bd9136) (ReplayFast.packedGroup 6 0x103c21c50238b7a16c4286850f204540ae2ae877d0c9e2b14814c6f91be9408e4f089a30f9a07d417f8537069a0364191887718522a5402480fd023d3d861ea879d0e16408a68cc1f503fa3462678c8b710452f0657b80b50f99147e28f82010b6228644f089a30bce2f04520855d0f020d147ad83cf112233c25e0c20105fe0d3406c8f610645147e2d882ff0eba0804290851f205229042ae8781068a2f02814c201069a2f02812c5530aa211942f0809304553fce7f98aad203f162c5634ff392ea38044b98ff30b622a9480f8ac1204a193c5628a950df2409e2808e06a04b20843be855d14822a5406c85e7190d407e4b9887313093fce7f98aa518262b0480f90239f922b0a80fca1913c2268c4b9887305fe407c2ae8a41069a0364191832103ea07f41d3859b19be2e14810c50d0a1e2c6a80fc9731c660bfc3be87810c9e0d7c5628a9514822e1428080490a3e11f27f9cff312f21f944b8887d12e621cc17f83cf073a0d1c1ba8e4b07fe0dcc1fe8b8f028207d40fe809f05be0994430858d0ff13fce4bc87e512e6363443983cf073a0d1c7f9501d94aa406e2c58a589ef715747bd5015879e400e381879c83bf0a5c80181df149e29e453785b1079e1e7c4bc87e5202a15643c0901b038a271a80dc5590f020d1460d5015981a29da809c5190fa130361e783551819077e80181df052e404c80a834f1f522b047a5c5b11e95406630d8af7096e2c8280bc6bd00c624aa80ad01515822b442d885591e2e1e044bc87e513830f3c1ce8eed1381405660985b1158e15643c083cf130a0e7461a88911dda0d7c5205013a0060a5c52c85b1079e0e743cf897312f2308c3f28eed146a156c8098f5714c1404e7bd8a34a023099442f88129b8f1a6c2808dc6a01f15643be500b869e35a2801c1df052e29ec17f8ae914ca2b548018ae7073a402a806c95d06be2932805c5590f020d14804cce11ccd401e30d9005884e14aa801cad51f5229927f0c55b1f0704242a841df9f0616ac7f0829703be16c42de85bb14b229bc5648ac71f922b0c1a78a950ede253c4aa8957167e30a461a82ff143227844d187030bf234bc32188a1043a086c227845510021f4405c80b30a9e0c8c2ad8233023e29020efcf831fc22b9c4dd89f9146229945748acb14f63f241a785af0b662b743b6894f03be2552800c5ff1fff145c45041df967e0bfc2fc88a10a32145c7f186450e0e20043e8826103ea077a7f1c21d04362be27c1cfe11f062b9c5328ae9159629ec7e4834f05fe2b742fc876d129e228428c85171fc62a827fec39d06413f8e53d8a311fc62d2c5714fe3869e1db44aa8b3f1c02253c61a85f90a021bc42c6873b0c8a0b9c7f14ffb89e61d5a7fcc1bd0ffa228a7fbc55b0a553fd60f98ce49f073f847c18a7914c60dbc5724f839f063c5c4b9897910e6363461187e519760e741e78a611f920d1c56c8ff387fa392c1178d2e9fe318dc31982a9042132f665e85049fdf0bac1fe4fed82120cf27f5c3a51fd307f418f4fe1852e15643be87810c9e3f845648a7914c62ba457085b10df21e6c1af897914961f941ce8fe785d62572702c5011c093f9628c851702862be27f1c03b05fe2e3c10d822f0fa2392c1d387f49fc315643be852b0c561e327efc50115293db656b85011531329e45e8cde852f0a5c6538f6d1fbb2abc2c58ac89fb72ac47dbc58b15952e5e5cb894c9f0729dc5378fb71f9229ca7b6cf431eda2afc5588a7b0a120bfc7e54f6d9eda3e0c5514f6d9fae3f247a18f6d05fe2a945618fd98a122e127b6c2ff1f923d0c2888b851532144422d8f6d0a793f5e5358fd58b1629ba7e7c5091bd53d265c3879a994f0a5c7a18ca71e922b2453c8abd15d214447e7877d0abe0f3c1ce8a4b1fa731447768fd18fca25e27e7c64f1f9b2b846f58a9e9e933d0c7a48abf159629ec17f85111f972a8422d8d850bf22b747e4c6cb0f193d267a18f4914de29b428883cf1f8f31444b988e71f8b14f422d8a689f8717e46f24fc18c9e18d27dfc2eb068e0ff27a4cf431e92295c78b89790fca0f3c1a3839d1dda0ff451f82eb0abe2ae4327877c9e930bfc28e8f4914b20f3c1a3839d18a23ef64b9897112f221cc43e87e51f770c841ba8eed07fe05a4058818b1f73052406f881110593d2617f85111e92262c4e483cf073a31444b9897112f2239c432887d0fca14f429f837306ea3bb420a81dd028605147cf4b858bf21c0c5c24f6b92e21e6a7a4c51105fe14741e78347073a31444b9897112f221cc473886510fa1f9472583210a7a14fc1ba8eed005207d4057803d082a05047b54ca79e9229ec53b8a6d1e9a329a7dbc7031bf13d267a18f4915ce299455f8acb069e14443b7894d195214f422d8aa09f6b18d434c86d515c62a841758d329f67064c2bd4f499e863d2455d836f14ad3ec63818ab69e933d0c7a48a611ed3313478b4f499e863d2478b897318463da47d58ac69ed325cc6118fab12f21f947b4887d186a0bfc28e89b313e20f3c1a3839d1dda0c841ba83731c960ff40a0814503a207f416f80df101a3e8642c8b1b0bfe09927c2c44108493d2617f8f4914c229642888f7f914232ca7a4c2ff1ed22284288836f158d0a5e7a183651efe0a5c5388ad51e922b4478b89790fca0f3c1ce8eed1486157c4e087809eef17e456642e185c2)) (q (ReplayFast.packedGroup 6 0xc6e18d8ce321063d345305085989a1e7a841c34719c5420661785f116e541fe04e80a1047d41f61ba907b827a160a83cc2b7058208e283bc2bd160941c63b7894d17661e7c2dd85bd0f3a07f40148bdba0462f6a834c40f114141468118af69eb730d461782ff0402148c7ad4ce38636338c83885ab0ad241bc17f83cf073a1e743c686991cce0d948349050a0eb20bc42f870304c941ce2138638a0e315a478b906f92e621cc7f5904905fe2e3c4bc87e512e221f461183cf073a41341fe837506e6392c19082df03a203543b5814913e23e76416882f0fa2217c82c826499c70bfc2b48a01139229841e7839d1f3a1dbc3ce879f129e16f42dd8c3510fa4124190837506e6035460b431b86360d1c671506193fe36f450b4ce3863641841b2906919c616ac3c690510d323d4617f839d1ccd338e18d8f5119c625cc78b506d8866187a7a8cf5104020d9478b85ab20d241ae828878ca0d30194033906587821e42828d05f1d052de60a48b7904c93d467a883d720a1417e4d486cb0daa26b437989b09ea315a482f85bb1ea1418683090651be9419e2f98ab6a0cb25cc671c87319c541868308df4a0c708646975061863641842dd85bd1ea30f3c4b98873209208042b4906312f21f941ce83ff07fa027c1758f5113ca1b544f6506392e621cc824897110fa07f40fa82ff0ad21e3c1cd832106ea0dcc06a8149105e217c4bc87e512e636341fe82df045e34bc13250618f3625e43f2906107ae41327d0c59b0a42337c7d08864a0c315a418d879b20bf25cc4b8887d12f21f9482ec87320920bfc5c783cf073a304c77683fd1c960c841ba837305d60b7c17281f501aa0524416882f10be099482c87d1138a27944f6905b86be193c3bf50598a1a17fc432431b9406263480e831aa0af03647768c3f0641413e5818bc18c1609bc348431b9392262c50082ff06360f3c1ce879f12e625c44bc88e710fa1f941ba83731dda0af451a8f9d068a415c3c0855d14ae1424432853d0a7e077426c841517813e764bc87e512e221f44b98873073a0f3c4c58a010ad2392c826904f1f39414e1e78f9d0f3d0c6e3cd897311ce25c443e831b07ae414c82bc34505fe0e741a48375146a064c3c0855d14ae4156284853ea0a70c6c1eb879b20a325e43f2904d873a06fc1ff431b8f3625d4700897110fa0bfc18d83a50f1a413434c828304b61cdc52e86c514bd413e1d282ff050a41361e783729f3b25cc439904912e221f417f83cf073a0dd47ce83208637167c18d504b8a12219218dc79b0ad20c6c4b8887d12e621cc4c58a0105fe0f3c1ce8375064a3e7605881491f2320bc2cd87d886373e441a2879b12e221f44b988e71316280417f831b079e0d241ba8a350f02157452b85090a7e408c05a8f9c9f231e6c4b9887320923e44671504985fe0e9c7dec0db06413e464b8887d12e621cc71b89c91316280417f8569079e0e747a8832106ea0dcc04180d503a20524416882f107e217c3ec82071a2e09927a8c9790fca25c443e897310e60bfc1e7839d06ea0dcc19083fd016205241588f509d0b077c7c88e851f7a2ba2823c019002a010a256c671095a19e27decae514c615a47de50459056216c1328379208702c40a450418c061b3c31c503f89f63f6e024847c9f7b0d3c51689f5079e3eec3ce879f09b616f481b4e8586ca3a144de8a3314ca2ac4573834f0f221e34741839b055640ec56a86cb1fb60f02742ce851f7a2ab281ec6af09fe1cd280cc2010be2368c38790189f7b29541a789d914223ef42de85bb206f1db4819c94f12b230d443e87e502d30bfc1e7839d02d13a16819834720661e443c682ab0736394c1b290371e2e16ac74285830afe01a40458a2b15d640ec2998a1f0d96398281dc20116f6392a81cc2010c3d40de2b48fbaa067298481989731e9a3072819ce5314063a0c2d58f169f23077c2b48f91155e298c5748347206616dc55e8559201e3eec81b8ad30c9e40a457050378f020f3c4c2839d186a2244776903586be292a819ca63068e3eec78b50318df22b827ddc9790fca25c443e897310e60bfc1e7839d1f7540be031902d91e616a27c8c3651f2228cc14b8ab09f233e44509899d14aa3ef480ec5ab1d05305e15e8c1682d30c841ba83fd1dda0ffc058816905be037c40888009d071e44741878c9f7b0bfc2b483cf073a0d1c7de879e9f7302c47dc4f9186ca3e4414bc7910f1a0aac7298e85052e1b2c36f80771fb706040c285870a663f5e2738e609f231e443c682ab06ca01941e04e698a3e0dd214bc7910f1a0aac7298e85052e061403b8b510b0e030478842978556394c29984c5088e01dc20d8e6883bf077c14b8fd69ec317e43f3451f910225e214bc1df052e3f6a257c427146227e44dd81f303ea18e458d87d10d321b2c36a8cdf10022b7457184af0dee1cd21b7c4190aad0a5e0ef8297203a147c1a7836f0b6216f42dd8aa51346278450c8ac91f222b043b7894f129a30d45d98f6115ee3fcc811c59f0b362c827f9c34f1fd70bfc7f54f91869e1dbc4a78c35185e1da417f82011f22148e191875d0a46186a1b7c36f2039147e7ee8ff31e2e16c42de85bb154a268c4f08a19158e147c5608f6115ee20043fe88a5103240ac520902301b20d3417f85e70b3e166c66f83a503fa0c9c43788770fce2f3c6148527190e) (q (ReplayFast.packedGroup 6 0x343c03f82649733168c4e48a0105fe0ea42de85bb173225944af887310f62ecc190837506e61e740588c16973316dc52b85bb0b7a16ac2d189c91316280417f83a90f1216842f28b990ede29842ac8e6d0a56153c0668427089e0c845298e7590ea22dc23a4b9985fe253c4a68c3510fa2ecc72583730f3a0a4c83b4005868e0012464c0b101bd217e00b8942906742bc5244005a19215a417f83a90b460014336896512be21cc43d8bb31c963fac190837506e61e743cf81f501620af42de9075029119b62d182ff07521e242d08b9910661e7c4b9897112ee2084439887d11fe2e3c725832106ea0dcc0fa80b11f2e2c843fa87f90cd920ce2f385b70b560bfc1d490d51066027450a8fe11cda2db44fe80cd01e239d409048338bce16dc2de85ab07521e245cc85a10b460bfc86787d9000600e401b89dd105e3f840a489c506ea0484410887e8cdb4074464881110c2435a002c56905fe0ea4850896512be2084439887b17662e3c7258feb06420dd41b98c510f3a1e7c0fa80b1057a16f40a4882d105e204440c885f01be03f4132866d10ca20cc00290d3013e027409050a18ad20bfc1d487890b422e6485090cd0f3e25cc4b88977104221cc43e88ff171e392c190837506e62c8466f87d903ea02c480e88c910b2204c86bc07f0102064c0c580df04ca1a742f681210092140a866c3a90b5616dc2f390cd21ab31244cf8fe1130d433686390cf0ede27c2864d0c9068e2764508899b0ad243342d190cb21a716ec2de82ff0752433c4b2895f10e621ec5d9832106ea0dcc3ce90d1819e305a867c5bb0b7a0bfc1d487890b422e6459087f915ee24a4867879d12e625c4439887d203a0dd2867c2ff07521c2c15e870106e61aec43f887313852e6617f8b98a19b28444cd82ff075243342db8c5112e621cc4738feb0642168c85d85a11f373e6c06f50cd8ad2429c2d590cb9f761e7a864ca11133615a4556834f0eda431e17f83a9129e253461a887d1766168c1ba879f0b4216f480e50c588b6150a858c55b2161430e2a1853d017203e2860c5ab0b6e3f8452b50bf819a0c9285ecaf50f1142ee05785150a7d42e63018638a16f001c06f50b58e062b62859c4f70bd942c6084833d165a0d04185830d0a56106402150af8b5616dc7f08abaa15b15642af8a3ea15719a413250a9804e009445c811ea14f28f47c88aa2a14b1db451450a3821204da850c2ff075228a4508809d01461dbc4a78955186a22dc19080cd0a66109c84fc47d141942767258feb213707d458a50998a2a02d429f5095888214aa80ec2ff1fd60c843ec80b11f8f20bc0a44f6396f63fca75bc59d03bd2e667f58289173221ba6dbc0db064932ae17f9049064203540a44c1b967e218a605c5c918152f6e2e48cab18dd0c6e2ab8219089e192a0efc36503be0c6c53d8a0714f22f6c14b8a6a97b729e45278bdb14ee0f3c84a8a711f8e40743cf89790fca36dc5368f7b146e071460d4db78a1240743cf89731c6e25d470089790fca25c43ff8db71ec607dc0ff909914ea1bcc75b50998f1a38dc50289cd140e263c4c886990d8a30b453981670be6345c30b886519be10b484b4f639ec641aa6dbc5091c6e36dc53a8f6303ee07fc3c68e37140a2734503898f13221a643628c2d14e6059c2f98d170cde337c30b88650816425e1838b1a9b6f0bac6db8cc69ec71e3434c86c51ec5425684a8fc786a628dc7bd8a6d0b6e14247e350958f220e6c80e879f12f21f941fe82eb169629d280eca0713224072835c6f914e92f6e53c8a05139a263c52783cf20d61dac4a7894d17661e743cf84db0b7a42040ff8bdaa127071451b5081a10229a2848c43308f141ae5038f4d0ede25345d9879d0f3e16ac835508f8bee17d43e64f639ac229ca742c5b720a90c6e17f81df1d0a0c6c5318ae91ec6292c1a683cf0c7d4236286850f0f99422e43b8c2910ea22dc06c8049086642266418c86a0e3180c31a505d83ce09ea7b1ca63068e3d8a7e5c7d1032620b40a44f6394c615a47b18ae5079e3dec55e85b718a225cc4b8897910fa1f94826905c9f2315747c14be581e22f927b1ca2d13ea1dbc4a78c35079e34668388ce486373a1418d81de895f036c06a8cdf0fea2c6c3f6821b009a08ea18dc31b14ca0d1c17f8f91095e293431fc39d20ad12be7c88a651a322b9c7bd8abf0a120e7417f835f0efe2a8431f820103fa2b543278fcb15c616e42da82eb0a02116c1fe8f63112622542f785fb10e638cc7009049064211d406a84aea107142455f4f9194ca34645738a3113f226ec17f8f91157e14248418a4d01b20e741e583cd038a0c844378877186a32a447f889119e625742cf859b0ffa421e1728cdea107299468c8ae71f222afc2848a3113f226ec17f83cb079a0d7c3bf8aa10c7e08040fe8ad51f9616d48284f63914222cc489847b0466192231fc39d05fe392c43a886f1662380442987e70c7e2b542198f628c7f193c57182eb0a0208e431f873a9f230bfc1ce8f7b149a03640e2832110ee30a46438aa09a3328c44dd82ff0ad20d3c3b7894f12b230d443e87e520923fac1ce832101aa3e4468c904d02920dd268cc34f0ede253c61a82ff146227e44dd839d0642035467281f51fd641244aa88b707960f348288aa10b3613dc68c8cdf11422c6c292841508e9338e185830d1271) (ReplayFast.packedGroup 6 0xc28e83cf21e2278450c9032a1e321f42d590ef85fe160c09e8d889f3300f401b8f9913a943b6729852b0a5e160c2bf80cd02fe03040b0841b097a0c8404a80870736128458187929a33000c2db85ab20ea34644fe8fe114293b3e17f8ecea1d33d0c7f08a409a3316dc2d58d19138a3f844ee4d19869e3eac2dd85bd0a3a40ca60bc2ff06420dd41b980d5032e305a001c0031e2e16c44f08a1914b22a9456383cf1a31000e0018f16a1bf1b2c3c94ecf874e3b3a001c2ff0b5616f42dd80031402262c4e48a6114aa15fc2c1813d21d228d41a88cd301b2253c61a887d06420e9481190e521be1e72874c5b714ae16ac87450df86f60dd414382bd20a1000e2dd85bd21be000a875c79921ca1cd4798c4b91641000e2dd85bd00063cc2874c10905c1000e2f285b70b5643a47d5800312aa02744fe8a15116e04242ab844f08f62832874ca4915760424873c2e10afd000e2cd859f0b7a15a417f834f02363eac4a78c3510fa2e4466f8829079e346400181491b1134661a78fab129e30d468c50e38d9618e286fc34d21be28444ec8aad2066334a674c2ff074e33a286fc34d219f0f3c31fc2ff0c7d40de025847a9ec709643484f3194222764556834f206d33c62c482e18aae077e20f84e508d106f61a7876f1682412208dc34f1ec500160ef80050236163c537411b800a077c53d859d14d6293c79890df12e625c44ba8979104238cc4738d8d17e238042d085a319e2046a0cfc3ab0f120a241b9411b8fca29ac50289cd131e3e9451b90cf0efe1e042ac8a6d14d2012486e90e316421fd440890e505c22bdc07a81bd033e046c84c80e085c3439c53a85010e020b82873c64f14e2116c3878c5ea1cb0f5c1ea8af6a1c70eac3c486b90d6a29c43278a74a1bf00140ef8a7b0b3a29ac7988f1719e316ac2db85e70bca29b42ac8b6d1cda153c3c0852b01e203342278345024a109c51b8a69023a33c423a50cf868a431e1e78d549e630014798897318461dac53b4f31800a29dc0ef8a7b140a27344c78a4f218e0d643b7894f12aa2fc442990cf0f3e168c1eb83d50b423cc46378a7aa19f293c1ac876f12aa214c4a7887d17e215a450289cd131e16f42dd85a10b46433c3ce870f15ee20ac59083ab0f120a2486bc37306ee0c1c0a450cf940a27344c783d51e632bdc59083ab0f120a3c1498f3114d1431e51b859d14d63c5c844c5ab0b6e3f845365043897614126aac3a31aa940ae50380150032005c4804f0583fe1ae45b8400583be0014797800503be3c148154f479e8e257a782c3471e0940960848341067a0c2c186902513b53c1600281df1e0a40ae2c78a589e0b00140ef83cf0b46163c4d189e11432431c3b68ac71e0a21bc43c8bb312d6433c3cf4f058b1e28644f089a30b4611dc28e89c315823c1452090d30f3e25c45f8866c9e0b163c782895f176631448158ab29e0b163c28e866c9d6f2c8486f44778b1e167455240059d6e00145328ab108ee0d3c1a6908915cd11de75b80051562299451889bb0ad20bfc0ef83a91e0a168c60e8ae708ee21bc43b887910f630a44b5837506e61e2414485a10fb220bc86a8fa5149a2a840248121023e06f482150d5832602d40a444779562307457383a908ee25ac3f28eed156242267d28a4c88ef0ea417f8321019a168c51889f913761e242d08e6d0a5e14cc55f855f084e293455080cf00924274289845308ee3fac3fc88611c9607d417f837506e6407403f81972156361260ecb7b07520bfc1908feb0b4628c44dd85a1183a1fd443f881106ea1dbc550901d0162255c0c9818b01be30a402481209e0b3adc0028ab114ca15a417f81df07524334573908912ca257c4398e3310f60c844e18ad51f4a293486a85a305fe21cc1908a4d019e299472581f51fd638cc51889f91376435c3fc909d06f2218415d82650bfe21942898413157e403c3278f0515c543560668ab121aa2f5c550804909f6436e22d847aa1ab14c4213903fa07e2a82844cab114ca433457385690752168c3c485a10d32435443a887710a622dc614908905021aac35a86b915ba2b8c56a86030c9e18d410881e50ecd42265588a3113f226ec5908fa5149a42245eb8aa10092436c86f90e1857e0ad411e50df95ee437627b845708f5436e0cc818f024143660ce85b515ed4226297852b019a109c55080492111435651889f913760bfc7258feb064207d43fc80cd10c239b42978533157e157c2138a4d1542033c024909d0a26114c86a90d706f211de43f8e3311ce11dc2f2853ca1af065480e50d585760994855866b10162272866ccdb0752168c3c485a116f60ea455882ff183a21fc51889f91376392c7f5832103ea1fd43fc80cd1022218429984270ede2a844a78955116e433406f909d009211e420a84131141433605880b306f2228415d90aaa19320ac0a450c190e621fa857c7d911e141de0bc8b9996f60c82002ceb70ad20bfc0ef83a9079e001452a8a0113162e641a290770f3e25cc4b888e718462fc443e85a30f120dd41b985a105121f64417876b14c21e042ac8a5714a642640a481932189428600b88eaa0ef0d142db8a5720ee2fb4530507786a241d68608a349733262c50082ff0752168c5cc879f12e625c44398bf110fa392c190837506e60a140e880b10b421fd43fc87d9107e218441782070292))))) (q (q (q (ReplayFast.packedGroup 6 0x5e406f880d163640fe2299110a05f205458d8453218519b61a7839d146227e44dd82ff19a6071408d894f12aa25344ab8959186a22dc6548c2911fe1f94672832119d217b41ff895d019e12c41e583cd046e19b484e90d10242145c40b8af719e603f27ddc7c50009307e066853282d3109c0b48aa095d7156c297466d8a3a28c44dd902f096a40fa0eec1dd2155000e575866d0006167452a40038cda2bac3c28003000a0d941e7858f14b2307c52f83c31f761e7c62885ab14ae41d408a911e9f77296428e898d14060ea417f897312e23eec4398bf110fa0d141a4878906ea0dcc51a8699027a09642af852f0a561e0c06680e90e9e0c940f982ad217f01dc25e8586983f163c60f8a59131628041d482ff12e625c44398bf110fa168c3c4837506e6067c2d086990d3a1ab409e82590fea1f643fc8a5d14b620fc41788610c061a442c1858709d242fc0a480070162081c19250bf831201fc2f182651cda074485f50cb8a02294a336caeb000619b41e7859d2196163c1a38fbb0f3e31442d590a6a19716741a6858f21a6432a886c4450c71434e1a6910d0b46163c4cd89d921a544ae1a68cc4a21b16745084fb98b3a3b1a336caeb0752000c17f851d221a16c42de83cf22560d1c2d1866d12ca257c439887b06423ee41ba512b8b6214741a6866d069a25ac3f28d54a2431c3422c891718dd443628e83cf0b1e44343cf51118a2614f2829c6b30e694096050873aa037239c2a24f3581463cd27cfcca9116132761d485a30f12168435c8cde95d7000c57583cf193a29547cf85ab0b6e295c31f8f91146918fe1a4863e9f3f406c1e7879f12f21f9488b8a3505fe0e744b8887d06e60dd44b989c9131628042b4841514ae3e7c2ae83451f2204242e88c65026e04e40c181c69f3f0bfc1ce83cf0f3e25c443e837312f21f944b988731c9641341429052882b239c17f85090a7a426482a8865082a064c0ee8f9e993b000c5758365193a16ac2d885b714b2295c655c55916da160c29781a9018a34640748160993b2bac002800314c60f3c3df8a5f131a1e7c4b9897712f2239c47f87e5222e28d42af8cab14b20d7c6328a530a02327452b8fe1204a04242a98e8122213e8628888a0995725e43f29117146a157c17f839d079e25c443e8375027a161c2c1852f0a56106c27380e51cc244144754aeb800600145758cab155e0f3c1a3863f149644841a383cf073a26dc51689f505fe1e7c4b9897112f221cc43e87e51fd64124725832106ea0dcc1fe81f501620b7c7d0512986be3162893c21918ad43a6284853c99570bfc3df8cab209e0f3c1ce834705d60ff44498891111e21cc43e8bb30642392c7f583750f3e1e745dd816b03ea065c2d887010de6278450c904515ed413e555858b158932ae2b4904f21d225cc4b8897910fa1f948928caa9f3b04242ae8138995721cc17f8aab13da26bc1e7839d068e41341fe83211c960dd41b98feb05be02c40fa8f9d195543a62b482ff21d2303c2de83cf073a0d1c175879d07fa1c043798893112221cc43e8feb0642392c1ba8373016205ac0fa8b78a1d3291c1e7879f18a216ac7c88ab8a09f0d3482791192051433e280873aa09f433c5554aeb85fe1474575904f13ea26dc56485b1079e0e741a3879f12e625c44bc887310fa1f9472583211fd60dcc1ba911707fa07d40a0814505be43a264ec5110a7e17b40788c9ca247116c55e50d1869a33a47f58b20a09f147400180050f7e413c868897312e225e443987e5224644961e78fbf873a3efa891c87d05fe2b144f689af079e0e741a383ff07fa0c84725837506e63fac0e182df016207d4874c0df101a216458d900104c9434682783cf0f3e16ac2d890e8a09f00140019119069a1efc1e782ff0f3e1e745dd85b10b7a278450c8ac5073a445c878870111261fdc439882f19d20c84067814895d714742b483cf15d644343cf8c510b562af48278fe11495413e3cf85bd17761e7451689f50ad20bfc1a6839d222e43c4449889110e621f4674832121a20dca575c3cf0ad21474575910d0f392bae00185690a3a0d943779123221a394c3cf8c510b5642b42bf85830a5e14ac25e841b1a3203a40728aeb02c2019c04a808d209e3982891c5690a3a4434878879f027a16ac2c151218b5616dc7c88abca23f39b4889cd190b0543de87b857e81071b0c3194003800631345308347010541be31c901f92b61a52041c08300063134556901f0006020c6268a61155a15a4837510fa1aa0dd2808c30d0ecd05a62808fda8107000c887911314c22b1c88c8347145227c428e89790fca25c443e89731b1a21cc17f8feb079e0e74826816906ea0dcc1fe8e4b0642020c0a0814503ea08bc06f8d2f202144762278daca2372b642f98ad0a23325e43f29117879e44561ce8eeca2273134001511189d61782887c003189a14742b48a61221b0d1c7dd510b8a0244260ba85eca20f13f434f8734a20b0c2c881c60b0ecd44061858b48a1ff0e6c68f400380063c5a87ec70315b543ee0248478a1f334642c350f7835a161a87ac4b10bd943ce114833a9a3305fc06080ea8007000c2d585b11a322b1c2c1813d079e20cc878c2ff073a3bb41ba903390fa224268ccd1906a21dbc4a7887d0b6216ac17f903314b2160c09e83cf1b1140ce68c83510ede253c2dd85bd0b62) (ReplayFast.packedGroup 6 0x34e45b8507581a21e143e08004a05f10a43e64e0385261e2264ec6ab0f1103460298a7b149e001453c80d10f7e29d41e782eb14d2140464e8e030f3932763df8a750df229ea606c353038a100a068c05314f229ec50289cd131e293c0028a7701a229ac64e876b129e25544a68959116e2ecc3f287c51e9a0f3c6068bbb0f3a31442d585b10b7a1bbc5368a6f205e28dc0848557089e1c0c53986c520ea29c42198b67210208cc23c50758c061d9c347830b061a1274480502f879e07146ab8403073e0b7c828501d8d621cda75bc5fd04361912608c76f18222532068c05314ee3d340298a77149e034464e876b12b21f944ab8c29129a2ecc53d83cf181a2eec3ce8c510b5616c42de8a6d14de15fc75b8a370ab64036295900788363e7625e84469d6f147450289cd009207146ab870f024604841d08af7015e203c0704c9d80a629a2068c05314ee3d340684c1d8b0619b668c853281a3014c53b8a7b149e034451b8c0d00a6422453d40d194f61dbc4ac87e51aae25345d98a6912aa380450289cd131e0e6c0bd90df14e6034453a8d710de614042dd879d0e760b9c87540d18daa1e4a029c00500062994029834701a105a6671876681a329940688ae7075228c44dd82ff02d22b5410089c310ea21bc43b8879186a2cc443d8c2911fe25ac44885a30f1232744148859183a19b45264c1d8b3a2ac42af852b084e2e92336c59d1376168451886b9164227e40e28d5507960f3457b866d17ae16d48598aa08cdb167455886b90b1e14bc29580cd084e047486a861b06f217dc855416994ca034457383a902d221d443b8879186a22dc614896b1122168c3c4859d15621a643c28a33137a19b4526855f0a5e14ac07280e90882110c49c80770c0e083431a864f0f8519b62ce8aa10b420ea45328a3113f226ec024866d17ae35544ae83cb079a0b9475b466d8b3a2ac4550852f019a114e0e28c8682d305a40dec59d156105a60b48a6501a22b9c1d482ff0a3a28c44fc89bb037a157c5eb8a4d0b5a16e42da8ed10b42434480e8af7079643c20dec3a9222105a63c287c30e5629940688ae707520bfc1908aa10a3a3fac3078a3113f226ec869855f17ae293476880cf0b421fe484e89290a26114c29e8d8511ca17fc5f886bb0f1103461a7859d0b1e433460e40538006299451889f91376001457480d10f7e2b8c1ce834705d6014c0b48ad50402261443a8c351c02214c448823f04722574202900d07fa011c15f8a4d036e070c2f48f9d0e7a2afc35786b1164243620b4c05314ca1efc57182eb068e0e740b48c35112219b20b4ca65068e0e7472581f305fe0c840668feb00a616ac3df8ae302d22ac4824912b01aa29348038893111e38cc81781bd02362b7436586030c6a1ddc63281090aba04da0dec9bb146227e455f81bd15ba1b2c3018639084e41ce6ff8aa0a08b116c23a502f8a123e4455f500794ca0bac336c5e7080905a60b48a6480a729943df8ae305d60d1c1ce805315aa08044c2887510de30d459888531952224411f823912ba101480683fd008e086452681b707923e741a08abf01e219b27ddc7ed0fe919b682a853f15621d742af900680a729943df8ae305d60d1c1ce866d1562014c4378c35195222444ae8405201a29340db8c6515423e7455f8e9f8a123322029ca65068e0e7472581f305fe0c84066866d156244ac52687bf15c60bac7dd8add0d96180c31a87750eee014c6328aa1112e04ec28088ff1d3d3eee5328347073a0bfc190852105d629941a3839d1c9607d417f832101aa03348958a4d20923fac51889f91376166c0de8cdf213a223c2ff840500a622840df855d11ca2a848178abe9f6b0f2c1e68af880a72994519895d080a403452681b700a604ea7cfc1c501bd19b653287bf15c60bac1a3839d0cda21bc61a8ca911222574202900d149a06dc2af8c65154204e40788109218a2afa7b0c53d1eb73e7c23a466d873a0bfc5328347064203343df8ae302d30bac299852f0abe29344ae88931c6605a208dc2ff1ec103460018a65146227e44dd8ae7069e03445588fab129e046c7ad8ad48237000c57480d10235180627f84b70e69105e0f99072837b148420b86010fcd046e0018a6515ce3eac4a78c35129a00143e28ab113760bfc1a7839d064203540de8a31023627e467281f503e61b541b28793195e19b420b8adc8cdb180c31c86350e862bc422244178b3614843fa87e70bfe1f42068c00314ca2b9c1a78ae9000a3eec1ce903b15aa1db44a7895512ae256461a8e0118521f9433685ab20ea29347f085ab073a0bfc1a78c350642033467281f503e63fcc43e86d50a3a28cc51889f9137626f47a18abf0ad215fc2c185330f2611fc25e813d0302109c5508077053a3ed456e8375208a0f2c06890d90f9a114c28985ff082d3ed651989bd0c062c9c3a18fb4a08b04f42dc836506ea0f2c86c880f208a037c33080ad1cc202540b05075873a0bfc5328ae7069e0c8467281f513f226ec1b28115038a3bb44ae80cf06c60f241e68237024203c483a853701fa0cf440b8ce3080e1f3283ac5ab1e861594876466d80062994573866d20e9444617f832121a703342975075949a0d3c1ce82ff20ea156c29780cd06422d047d55075873a0d3c17f851d13f226ec55f8cbb129e253461a8ca919ca0c840fa90bb1542)) (q (ReplayFast.packedGroup 6 0x71a8f9c549020e479c3d741b7802600440078415128601ac017802d0ede25344ac8ca90fca06dc09980f120aa16ac19a87b2836f06dc1ff83c9235e1eca8f8c0130022003c20a8943005e00b409b80f1214626843b78335129a1ecc65485ab20a947be1848995079e004c008800f082a250c1a582fd130625f43b7894f129a30d443e8bb320920dd43ce879f177615bc60b51eda0aa26828f5c1c507fe224c6118d3ca3cf1c6c38c8098882b10544c851b7a04220ec1024be5971a225a20ac415236e2f944c4855d21461ddc20a8be5225226228e9c35f0f054716100898312fa008c65591d316e5417e2fa85f716352f960078011002647144a291b7082a46d44ce81c501b20d243dc89bd0f7e00843b2803300de00c44cc850123ce26a488686370d32417c3ba873517ca24ea8f3c2fd082a46d44ce800f0022004c8e28945236e1efc1a480d91332479c3bc877523d223ac845c20121160c8a8f4c06d005a00c4129825705920be28f3c415236a26740078011002647144a291b701b207143df80210692266428087b9137a2f9444b911723a12f9661488ff023a2f942f64bc784022f1a8dbc0130022003c8e2894500da01ac8db4bc788662dcc191875d178d47960098011001e19546c088eaa3c70e748e851e199c2185a8efc55d23bb0d843c051db85d608e28ecc3b105d6475e37c8e8ea14700bc01690a2a3ab0d2447a51c5882a46d48e251d38bea17dc58a51d1861223524efc9df0641473e19487b2834704ec09b81a3038d4736362868e9ea733247a988e4a397192407a8fe2882b004c008800f1ca610548e28944a3931ab401051c787d600828e2c59d1339470e21a91c1885a2c528dcc6990d5a18e44d44415934246e44de85b71ca6267417e897d00260044011800f061224044ca839d079e314431f897312e221f41b9841506e946fe7e189aca37b17e46f151bb89ce161a8dcc06d00d61ee48dbc79106120f028dac55917f546ce2348556a36306943d951af834e071a8d6c1c7026535861018d60a3571b3c3668076a35301cc03886eaa34f15048d2ce190c91468e22d80490c92468662a847aa33f117c2308af8a33b0a5c3c8919b8f1a0ef41df84c500ed466657d8ae8a32f055c2c3519592ca1e228c9c2ed080946461c9829d0731463e39a918d97561db28c5c2b903ae098a8c4c3b1068e461e1009180a30b331c8c1cc2f1265460671b887322ff18648bec75f063d45ee1ef8390a2f312a421b5131a262185a8b9c5f706022192589c1fb1625383610c8e0ca2e30edc76ac6b90f1134e62fb830111410fae35685f10df234e43ce8ed50c86244c6c68bf1126a1e241f587369dab1be469c879d22e21e6c2f886ad007a3b5426b9173126a24cc71b8d8d17e22dc430b8c6718ae1e2420484b502f60a448ba917b1156118c29c9178a2f712d40e788a50f9a10dc287917990ca0c545025175807a45d28b9c6f91a721e6c35685e50e6934e637c85f10d5a25cc4b889751c6e36345f88e0116e2185c6338c571a721e248128291039e12d40bd87f910822bec1024ed58df217c435691730f3625cc4ba8e371c023b5430b517388b6113c37c85ab22e6409450a89351c6e308c7108a110ed628a48bbc5590a9d45ce37c86ad22ee1cdc8b98c67120a2cc45d989670f3a0fac3c45177807a1be42f886ad126a24cc4988e3717e22ecc5b8861718ce1e243ce8291086205ec8b89175964245ba8b9c03d0df217c435687350e6e13f42378617120a2cc45d989670f3a1e248b8916f02f60a3459051718df21ab415f82b518ae244439b516f89ae067457b516d819e45ae1818320a2d30ec41a488731c6e0c9c18f80d7019e1d7c18086190c361adc35c842916292c7e2fc8b1e9e431d947905167802e006402045c58b8a31ba8afc51122bd40ee1a7903aa2cb144c3e651638aa613ac63c516189da31e28afc5c1199117262e48c6ea13f028c04e909ea2bb17143cd515b884e307a8acc94117a9455e05f80eaa2ab03345cc5153a2a20dca5a0c0d919a62d04190515183a20a14132514f83aa081a6b9c5091ae5374e0f98dd2a29721fc4b9914aa29b209c476514b86e6199c3ce514984ca0abc39351478cbe18d25cbc76d0a122e5a8a2c88112d5450e3b68ba1047945060a2814101bd44fe17183fc998b0d24662453b868e0f3c118853b111d44f615583c0a277106422351399b1a44de47390ec9bdb08046f64bc7978e149a89ac45b152144ce6818c711ae144c65988862a25f00dc01d89e5040208ea812c0a3204944b6380879c97eb1b7c5fa512ba0fe080450e442f885e11d2888c6030d9600c40198638a1e724cc39a50f1807a00e42a050d18de61e726dbc2ff074e36da83acb1d19bd32ae21a86af20712c961a78bd484630e747f74053930a2b02002c36500a629ec0689075000a08c42d585b10b6e29bc536859d195629aa118c3cf0746293c3cf897312e225e471b8d8d17e21f943c4859d0b1e1a645358a6f21a228dc2af852b084e2c944e387830c9e08c453850ed88b643ae321875d0a792c9651b855f0a5e03a4072852b140e2644377870314e62bc4480860b0d221a3c1378b24a1a30d4c86342318be22e94322822f04620ff2002c0d10f0a1f0c00250cda11242aa862c30b21e542ae2d185a119bd42261d590818d6a1e2269ccc570d5a) (ReplayFast.packedGroup 6 0x4400784a711d6260c4be80230e061e743cd8d491a5e0f4c29c84d708be3f8c18188a0a3eb47d4928c1b700221ec43d991e70e3606c411583429a5b253c0098011001e23ac9258d2d0dde1c0c4de92510f621edc3dd85cf128a394c23b525190fa2fc40098011001e0f241ef83e507ce265404c839d05fe175c1b98b470cce2bec4a24d2d92aa2cfc0098011001e23ac3b481b70c8a0864696833b0686493e08483629a5b25643f2894d1766253c61a83c90f3a26f41ef8995073a34b4672524d8f3a26f2925c34f1321492639b91f1996224d22bbc9ad0de21cda253c011001e004c480834b0026003c008876f129e25544a687ff167e129c1cd890107620eb41d7839d128a44444d685f923e2008437885770c8947c636a91f08aef004c0078011135a17e446a8bb3130625f403580230c86492c924800b03b2075c33884ad0cf21f9c34c8cdf09a247c445e87fd004212240c485690aee058c6078c53137949261169249108a0882925c1b700da004415782bf04fa1e748bd89bca493260c011885b1642462c25644a78ede25643f28955167e253c61a8013001e0044116860f12fa00cc0118031094e1a6431c91f10bde180c01089ad13321a8437886430c8a11544809247248a0884422883d0f9a081c181831ea48b0afc922524783b2073c18f487190e20882922c2b307f9129e3b78955167e38044a787ff186a004c0078011045a260c016802300624914010891f128a44444d686f10bf2463c39b866f0ce2191416e82e305d2075c10c8221049a2e6c253835b10ba1fd447a890119d2462a871c60321c549160098011001e47c436a891f1289490e2f88616a48310cc66a875d0a4d48fe22d8502a373004c008800f237146fe3998404a3731a7435691b9125a180c4d4467f933a14243d887b30dde13bc2d5867f01321c7c8df467f836e01b40088093035a0e643c6867f04f93fa61d68fe8a47b0f841c8523b875a0c7c91cc28b07f902f606a80bca46f0ebc0e19222a46b1c4c3e3523384ee0e627ddcfbb00952fee2ad8bfaa46320fc103522f89ae190a916c2770d2d48ae13b83e1073148a638787a4a44f0ec41fe522584fa0e5a84dc1fd21353ef61d78fbca4471dbc61083fea44316ac3d7521f8b6a42ca90ec2d30731422e06c908aa437149423a52198e121ff2667c259199d485e45187e9009a036421b5215859e09f2840c3b72101481621884b108e947fe6be8540a3e300cc01886510c7547be09184730a05220e3ec8882a3db1a8c48f51cf881612228d7c5d50afd2ffe5ff876c9ffb1404493441589ca02620dbd1ff1ffa2624729899d23e2253465491ef137a48148f684150dde47c44a78c35001e004c0088309132a2404729899d209225643f289551c02473c0db802112fa01b4035802307821e4c34c87350e6e0b8c1748f35209b0f348264415a3e2253c61a800f0026004418489951202394c4ce90491ffa26248e7806d00d60f0468f91f112b21f944aa8e01129e30d4007801300220c244ca8901036e008420a894312fa008c8d7835b11d60bac1188ff30e7a0f2c1e68f34a35f01ac017802d242a04cc8d787b6a3db03c408491eca42b01ac017802d242948168f789bd23e2253c61a800f0026004418489951202394c4ce90491ffa26248e7806d00d600bc01685ab07821e4c34c92050dde1edc194921587ce0cd48d652058022003c0098901061226541ce91f112b21f944aa8e01036e008439a87370bd20b8c174920507fd47be729899d0026004400791ee9ffb394c4ce91f1129e30d40098011001e10544a189010612265417e835101b23ff2769c3d71da5484e1a88b4098d31bfc6344173880605cc1fe521182ea0ffa907c6ff0b761e6a906c38304f5473e00780130022473a905c3a30f1148261d4891ea40f330c3c452058792004c008800f036e008420a894312fa008c2d5819d0f6e3cd4377918ea4072c840cd8af6a37300cc01891b8a3df0c2448091ef1329474610183ad063d06de00780110026474400780110026394c4ce81b7137a24048f7c39d23dd48061e791d0a3ff004c008800f082a250c8fec34b132147ee13b86909f43004c008800f1f4147de7298946836f06dc8fac00f0022004c3dd91cf928a3e86019802f0b3a47d20dbc1b71f42473c4de83290f61473e0098011001e1d944c18033004600c48e7894f12aa25345f887ff167e2ecc8fb89a90c6e18e432886990d861b5447589ad128a34bc2fc87030cde1e241d9879b043a35243ce83b5095645d28fbc1b70026004400791cf129a2ecc4a7887d186a0d1417e898312fa17c41848901132a394c1ce83cf1bea26743cf8bbb114241242858c16a39f06dc1a291f69f4306dc1a280130022003c20a89430eda004c008800f1f4226f4377894d176637d48e84fa1836e0d140098011001e10544a182fd0e361c643898099135a17e43b6894f239e004c008800f0bb217544d08fa111a50df61be83c0a3f3144457951f78026004400784150ede250a0dbc033005e003c0098011036e47d62998946a3e71e244a251f180260044007841523c71dac4a141b780260044007890123c606da8d8c2011ad906de008800f0026240420a894306960bf40db8b4111e906de008800f002624048f789bd082a250c1a5806b005e00b48f881b7129247cc09991af2362))) (q (q (ReplayFast.packedGroup 6 0x224c094cc191dd900be0e280d9006626a401881b701e2047440f8c2f13321d9c21985ef23c100b6007801100263e844a281a30efe1e0448080331352394c4ce898312fa00bc0168023214604a44d08999026616dc21980f11d0a166c2cf88e511d2239c6178e0111f647943c680210d32140469987350bda0ba417186ff037e2c120d1c00f0022004c7d08945120200cc4d48e53133a00bc01687bf004210544d0850918d226240d181290eea266409991e9086603c44758e8511ca30bc5e290390a4e1ac406a81792389068e035802f005a068a634c415134216dc729899d002600440078fa1128a1efc0108901006203640e2859f18d217b47fe811d229a3a127fec013001e00444808031006626a40db80f101ea0cf419f83c904323ff444991279b1a315a7fec1c512fa008c7768403075a0b8c79a4c699ca6267420a89a10022003c0098901038a03647d089450f7e008401881b7130625f401188fb11ee240c4108bb30fca047407880f5067a0f24776840318d20eb4707c2e320a110560098011001e3e844a287bf00422404729899d006200cc4d481b7214623d406c81c5082a23ec4108d8d023a03c4893833e882b004c0078011214623d40e28fa1128a1efc0108ffd036e003c00880131f422514729899d0b16234c85188f5038a240406c87bf006216ac2f285830afe383c4118895023a445c07888d5067a155c0ae83db0829383e009800f0022428c47a8021006626a445b8b3f1c1e1dd44cc91e908663f6c4754e0f8066383c4d44ffd9ffa17b28f3c5f10c8947561e98b04a35b17043cf43398f761eca118c5110b5a14fa094c1b700d604a40e381a5067900c60098011001e00c44a3823112860d2c4804231868a004c008800f12024754035802f005a157c0d1403180260044007890123aa08c44de91e711ca47f44da80310671428e2ae90a2806300440078013068a2404035802f005a0d1c4c691f500610ce61a281b7067a03c40848e85134108c6008800f00260d148fe89b512020d1c1a4898d131208c49268926846301ac017802d07ce00c419c91ac806301b40168031049a094c32a8230a49b00cc4d485f1036e0cf419d80f1021208644d0850908b6469a8fac339026606940e351e78022003c009890123ce0d1c47551e7a3fa26d41a291e723d20d140098011001e1dfc3df91f38b3a25128f3c0331352004c00780110be22f14617898312fa008c32a8021133210cc5b9861705261abc48081fb063a34728dcc509114144462fd85fd0fa133ae2bf89b189de1a3a4d6c71d0ba61eda253c18f03221e7a118c2cb05f102663db87430f6501be34c8afa806700cc01884a7136a01bc04c89b10daa2bb204cc013001e00440379111135a00cc018872b0de208c431d869919d647a404c4ceb806200cc118863b0d3201bc88889ad0026003c00884a7136a1bc41ae809991d60bac04c87368463004425389b50ca62664009800f11d601bc88889ad0de21404175873b01330044007801312020d1c04c83c900de44444d686f1126224f45d987e5046223541ef924c999f0b5411540998e5601bc88889ad094e26d401980310de2026431d8699199e33ac1ae91e899d70864009800f00221bc4475822b05d60b5c39b89351b1a34bc58789bc999f00440078013036e0cec1a1834506be0d7407888f511d60bac39b89351042004c008800f19d60124493409980de44444d68013001e004437885f9094e26d448081b70ca623ac4cc82eb068e0264115833b06860d7c47a8049199e04444d0845b0a0246847164ccf8026003c00888f501e2333c08940998022003c0098901068e0bac4cc86f1036e024c04c833b06860d7c07888f502260124667d1b5133a036408f88231c02433a04cc0930022003c0098901068e0bac2fc821905ae333c04c835f11ea012411e884d16ea34bc3d889bc813306dc04c833c999f1bc43dc89bd0a0234bc488873a813303c400780991342044c22d8fa5234e14244ce40998022003c0098901068e3dec8da88f5133a012406c81c5047a321c614885480df00440078013094e26d44808945013226f4667802100de46e432991d911d5333e04c89bd001e00440098945094e26d448081b700da01ac019803115da193c1e386990d8618dc57d89ad0bde259c4af870312462ecc6fa86710f3a333c46a4099894e26d403691f313621ef4327877f06ba49441f283e705ee02648f38ee316b547ce009800f0022129c4da872b23e623ac4a291b9120200cc01891f50c72180c4d692538de2492e17583b11d1d47d603781b70c421d9a037c06d006601bc018863b0c6e180c37451f386ba194c8f44d2d8f1215de5f88890894f129c3b48033006234b42bb86990cbe18ea2bbc0130022003c25388eb24961db44aa8e01129e2fc4696802105d615dc39b86f1125a44448f945778026004400784a711d634b401082eb249624041d8876d128a25548888e010aed34b60098011001e129c475924b006600c469686390d321b544a2876d129e2fc457d89909a5b26440098011001e129c475924b0ee625643f2894f10fa30d430189ad0bde260c4be80231a5a268492989bd23ea0f241ef83e507ce265404c839d19ca0bfc1ba84c906e6488c1fe81f5114202ec0c582b124ab144c57c5253929a2ecc4aa8b3f129e180c4d685ef0026) (ReplayFast.packedGroup 6 0x2c0e0078b028f43003c59446e181b2071463f812320461fac02746db9e3e1b8447789270db61e443d0894318d2157c3df87b9129223d4010893908b614040e285b718c2309c2f647a1801e1b6c3c887a10dc2010c7fe88ef0d32023c01f876b129e30bc5b881f31aee01c44808da311d609443a582f89aef003c3b589551c02249c3d0869911a230b458180211aee24b236dc00f0f421b844698533124e011478f804111a21b6c0c28021160603ac4968b2d0abe25244a191b596163bd27fecf1f0dc21e847fe855f0eea234c8a687909ffb3ff43c886e10f42234436d8656a29b14cc8a3c18501d51b6e36d8e5b088e14ca7fec6e10f421d2432b4f1f8dc21e8429588d3898a111a370c00f0f42024436a86cb0dbe008449684a11ffa250c6348949124e1b8478f857f11a614442d690658de23f0a370c00f1ffa250c4938c6912921e84365892d0daa00844688bf50dc2010c047803f0a02419429984271c5b17e422d88471c5941963b28529030a1e443bc877505f209547f84f1f801e02443d086cb0dbe12844688bf51e3a14bc0bf85871e3d3ff649387a10daa0084365892d0d321dac4aa8e011aed3e9e07485649d8317043cd4ccf929e30bc9214c77884e490a634c00f1ff91e860078ccf00420104022878d1d82234c63b87b91272419437c92010aae16c43d0894912e614444738c6898ef003c047879321463b0466780210eca02444a18fa70a661dac4aa8957167e23fc63b8949217e1a544968ef5124d42fe25e849ea1470a74906507985460be27d3d0791f4e2402760c00f011a1e4c760878d199e010402288d120ca1ee45d487ab12861dac4a78c3520f214cc29790a3001e0ef41c283bf217d428e00782fd12861dac4a78c35073624041a5831f03e632bc4ed85650eca0d6c8a38446a0f30e6c17e80cd120241d61a58320a0cb003c04680910f8a178c7fec5591e39333e007808d00820114048878d0f26354c3df839b1272250c9008ccf1d82178c59688f51f430d5c8f54ec18b062d3c729c18102c1333e49c920111a616c48424c77801e01040228557165a16ac47a8d6b124d2f2e4b98c2323c52f1e14d827a9627142c2d88b849353172c1e987a2933b10d42168b1293071e4c760853292a72e2422f848b101507065b88953038125f610e90790c8907de0ff81c183ee2c520d1c5090a4e0804017842d06460c9c3af830302f618643e882950fe900ce2e08c0e8063003c021804105fa0bfc72488d4805f07ec1808322805b333c19e401181b20042011c7bb0f61004e0d48112802310cc5e58bc6801f00b401880331352004c008800f005e08b41ae835b128623d4480876b129e255c5e28c351852394c4ce80d918fe0704191800f00260044016802f12020d744a1835b11ea394c4ce8033135200c4116876b129e2f144ab8c29186a036463f81c11f7a30bc2f881fb0046068c30b4023806626a44c18023086a10cc59087eb009e31da0e0c0d9006626a44c180230ec2149c21a8433085a25f43f48cdf009e07040914c7f875a080c19349b588b6268628885ad0a7901b63bc878c80d708640788342805f00bc4d080130022003c4758033135231fc4da806d12861dac4a78955185e22dc03588f517f6249a036cc7f0026004400788eb005a00c41af890100da23d263fc0130022003c8fb4887910e0f62634ccc9124d26d6016803100260044007884f10a625543b989b506be240447a80d918d101ae01989a90026004400788eb0be200b4018835f128624043b591b10402253c5d28b73186a01aa5fdc45b086643ea017c0130022003c475802d0062240401789b506be46d447a899d00db071406c8c69103e321c493402f806626a40098011001e23ac48082010be200b401887690ed646c41b1894f12aa2fec6178bc5186a214c4ce8ba5005e01ae63484b7085a01b44be806a98d300cc4d48201185e30d46d18ba5064e0c8c14a83af18d106de02481b698d300cc4d48983004612dc216897d19bd30661dc80d7064d04a62888128978f08045e3875f16e526f627982dd0ea9266621485f50c3525f64be8023060626561808b1a93231c6c4c6c3db0f6d26260788c7e8dff0864129467f8ede25345d98d0c895f113c5b341298b8214fa016c9910062004c008800f005a250c3b98955116e214c4a78c35178a30bc01989a91ca626740948999086617c430b8b73052607ec0d180d501b2036c25c898312fa008c5908cdf0fd6105658d804b036f115423c41a3986a2f144c1897d0046149c3b0902109723ef466f4129806626a44c1897d004608040178da3174a10d4216806b06060c0458d87d100da0c9c1d683af0fe901b601989a9085a10d4100898312fa008c06c9217095e0a3c11f406b806626a4100898312fa008c1918fe901b212ba017c033135208044c1897d004610cc5b990390eba1d7c2fb85f50972149c7de8fe920e900b6008800f0026394c4ce802d137a00bc4c490a3134226648f9806d00d61ee483287b907be19fa017c02d137a004400780131202394c4ce81b7022a00bc19e859d128a1ee43c087b30a92158a017c3c907be18fc4ca402d8022003c00989011ca626740db8fa1128a068c3bf802d11ea00bc19e833f07920864493800f0026004401989a9038a036420a8c87131a19540108c5712361f9409444159042)) (q (ReplayFast.packedGroup 6 0x2ac05480890116167451787bf1216353a5e7cbcf140d376e4b988e71b1a43b45074bcf8c1e34ec2f780a9014a019c5e78ddb0c164a2c10a85591a0a283c50986170c36388434c8201145e280c3c6928f8ef21dd412b4ddb9446034c6ed528b942e2f3c30785ef137e026c4c080690c16182446880ad141e49f422d8cf5251628bc356924d182a185c10181fb08524a363e885a30fe94a2e3c687b914664a2637c8c611d5716dc3ef4cf588b6182c30488d100ce183c10a8d3b0eca17bc044808701161a6434086171b4610cc5018a13233a157c29982191a3202fc3248ce706ba0cf42c38b3f23560f2450d8975235a28ca5e7ca0f00d234ec3078cf51cae284c4868b8d08662f3c4ff855d1bfe285a5e7c0690c1e33d472b8a13086624345c68bcf120a2dd404480870116036429385090a16285c50d85010b3a11d47ed8a2f089e280c395860f00ce01a47558a230dce1a6c946878c9d57183c69d80670c1618244688215233a086462b810f175228ca72bd27d0a6533d64868b8d179e24145ba860f1a7617bc0338f0d0c1608545078cf50ab2157c50b89ff08b61404324847b043201248ce8a0299eb019450780cd142603bc219855d19ea149a69dc0691d56284c295841d1a76111a6cdcb3112ce2bf269dcd3b144e3aac509852b083a14bc2f78089010e022c03486030c0e11a451184a111a2283c37880c1017e161c2a98a1b142e144472b4d3b9d56284c2958d3b015602a4044808b0f7a4a2450f86030c4618946cd528980d23aac509852b083a183c2234eab9a764a247558a1f1a764a2c507928d8bde16749408a2f0df21ee4519528b9d56287c69d8089010e022c356869b145e288c3dc860b0c1228cc46886f92516318459f89751bea282c3cd85ab0b622cd450d528b889e354450b810f0aa53aae69d8eab2513289c943c7bf1a454a16505928382be161a755cd231a763aac3c187b914660d745018a0f0a02180c51186f10c0e181446880ad0bde26fc04d898105d61cec49a89311b1a2ecc6a486451ae2115422c85bd1fc53aae3018a230de218843298a0f14063aac517879307360bac280873b126a24f46c687e51dea25748304eab8ca6280c3018a230de21a749258a069a771df469d86210c461e342958dcf9a8228ba69dc06700d2373c7558a2f0f1a1b9c3048d3b134a284a69dca1f1b9e289c7558a2f0f1a1a6469d8a330df217bc50792818a0210cc39a91830c2d3aae69d8a331b9e289c1f58a1e9b9f287c0348a0f24fa14ac50984331a4634ec5198a0f0bde1e3470a86991cbe185c227845b120a285c5d98eaa9a771df42f780691a76289c3278a1f141e49f42958a1308661674517878d12161a6439f8a170c2e1ebc28489050b56332a6afc0ab01521a643518dce9a771df46af8a2f1a76188c93fc52b1a8134ee69d8a06a4f703340914d3b943e357c517878124f634ea93ec41d088d49ee35685ef0402186493ccb3124ef259c57d4d5f8f221e34033872b00d21df431086e70cf6357a93acc2f11c949ce20e88d2a4df14447b291aca2271a643aa4e478b6e1dac4aa894d167e391c5078de199522ecc4df80ab0152026c4c0845b1992150c875875d0a2a144c37786f90e061c343cf8649144e288c0cc86c31fc637843aa4e478b6e287c3b5894d1952255459f894f186a022c04385f1014e0294044911313fe391c29780cd205649cc0788139068a00bc93752738ed625346548d510a8549be6a88ca9176626fc04d89810a7a150c32490eb0a2a144c160870d18a21f440cc8800a227287c3b5894d19521e5c29b80870116178c723852f200a04543b5894f185e17c404480870116186c9379113143549c628185eca4df1dac4a68ca91766253c2f889bf0136260428891ad025237e4450853d058603d407981d3233d391e50985091c8d49b62bf8a1aa4d7186c3af8322a4d308046608984a4cf1a6c3374f9d95e23e72016c02d067d499613c8694a4c70f8438f87b6a25b0ad489651cb96ea32a4875853d0a861c343ae85130a2a472a875cb75195243aa930c2930632018c66f88a1125618440ea86bb0bfe2c6a92fc303162949762e8925b82b6160a92cc5590a55404e28b90129eeb15ec0ca816f1ee9495e3c8878d077e2da2579c50b15e5494671b887322fa186a926c6b71a55485e2f39222a41b1e745dd84a7056e2bda900c02b0052187a8fec98713fa1fe28fbc06312561aea8fac76d1686340a8ddd1bb0b0547ce4ff80170032005447a51eb94d229d4536845b1bc647a63788a72a3cb1ecc7778342a35708643298a1f141e195451391ab0eea195403380690ca61bb48e2c7911abf1ec403380651abd46ae34c85f10dde19146c689351a69467605480a504a21dec1264df387fe37cc202519b8aca14aa8b3c4270a6603340918471141d42c634c872f208f1e4c1cd8404801f003c8ce4ffd801e466a79bc00f22cd2fd60078bf49e57003c8d54edd801e3b72741c00f1d053c9e00790b09e4b003c8234f1f801e3caa78ec00f1e4d3bee0078f36811f003c0474edf801e3bea6bbc00f1e490236007808c8083003c02049db801e276a048c00f0121010e007804298e7003c78e4045801e011236cc00f0db130b60078c72984f003c76f4b69801e30b25abc00f16ad2cae0078b689653003c5954077801e01da593c00f164d) (q (ReplayFast.packedGroup 6 0x36a62d58cf512e623ec33d8a2b0c0e18144688603144617bc0448087011618843e5876b144e25543788c0f167e28cc32185cf089e286c507858b0a02284c2f6810f165a36a2376c76b12aa2cfc3764cd1815602a4044808b0daa1d543ad87bb0e511f2e034808b0c0618142508597145e354c5198cd10f961e6a376cef5141d1bae0af83968b2f01a42cb859d142614ac375927d0a56107433d8a2b011611a42a7876b142e255459f86ec9b871a8c30c45978dd619ec5158089010e022c03485970c06181430384a111a215fc50d8dc3142e384c4ff8595142603942998eb9172a1bb275cc0a7014a0d1408081329c2719ec5158e1306a2281a709c0870112022c37580690b2e180c30284a10afe286c6e18a170a2219ec515860711a2019c13e8a230f0a1d94032876f0b2a253c4aa8a1312822cfc3768533018240ac17f8a0b078e0e5a376c603144617bc507845b1dea190c51386ef0dd9370e37585970c0a181c468808b021e46ca2cbc6eb0cf628ac04480870116287c6e1860b0c1223443b580ad129e30d470983452056165c50985a51d72285c86689ff01b2165450d8b351416470617f83a90641433608191b29d7319ec515876b129e2f1461a8bf122e2433406d8509137e026c4c091c1133a3ae28e0c0db185e17bc4df809b1302185c30d86ad24c1433628489bf0136260401785270b4e16948e0459781160224043902b1b86182c866867b1456287c3b5894f17e2384c1a29171129a32a44aa8b3f186a182446880ad0dd617bc29980cd018202fc017858314364a4450b851111420bfc505859725154a4630491b2a5171d942f785112516192429e82190b820d0c1ef8a32a51726fc04d898108be4a32866c06924f93ae633d8a2b0ed6253c61785ef16e6283a709ca1f0cf628ac3b58955167e214c4a78c35185e2564304860b11a202b433086eb0eca17bc044808700ce022c81582151c261adc35c8eb9140608ac1a789c30402186c4be8427250a43342168a130a6602fc19f50cd9302026c3fa89bf219a4a1e10d87d0a50b30d41dc8179064d43364df809b13021fd466f87d110b20c0413388089d7323442f780a9014a022c1268219141e11a4324845b1caf285c710c10f0aad384e33d8a2b0ed6255459f894f185e182430588d1015a1bac2f789bf0152029404d8089010e26040458d6f0c2e368c10181fb084e12d4501824d043219242048b1b19be169c2cc8a13143614cc06085829b87287c33d8a2b0bde288c06986a31add1bae33d8a2b0dd628cc7098a1f0b561e1405580a907d61dac513894f129a30bc5f88bb30f361e7c63786ef0e06288c6e183c90eca17bc4df809b13021a6434187890c2e18641cd817b052212d41c88faf1415384e33d8a2b146616ac6ce87cb8c06384a376c0ab015201a493e86230c4a1d52375c7cb0f0a1bb43758a0e8ddb019c03486e90c061bb2375ce210f96395c3754ccd8a22333272bc0ab015218843ac86ef0cf628ac2d5876b12aa253459f8ca921da2f3c50b4e218f961a6433d8a2b0112019c3d5876b129e2fc4375878907360e8c75c8a0a8dd719ec3e5878500ce01a4375927d0b3a182c3048a1311a22f3c6fbc52b0a6603942b24da18dde37923e5ca0f0f962f3c2ce8a130a5614cc33d8a2b142e1dac4aa8b3f0eca17bc2b28131024e116c64f4bcf8112021c0458bce99eb19ec6588a2a8f970224043808b0f962f3e2e78d3a8f9710740348447083a022c30186070c4639844688bcf144e02b43018a23142e16ac043808b0bba1f2c9424bcf815602a43aa87a70eb51f2e33d8a2b0bde26fc04d89810de21a743b5894f129a2fc43ff90eb219a19c422f8261163519ee5078069011619ec50f86030c0a128404480870f9637dc67a8a33179e16ac721857f145e34ee2c78a1a979f33d451987cb144e140433d8a1f0c06288c3788d3b179e28bc3dc878d0d321cd449a893b1b1a23fc77a85ed142e07146d04bcf988a24d46c68ef5179d33d63e58a270a0219ec50f860314461bc4034808b0c0a128469d85ef137e026c4c08cd10f3644844b9897512ee363470088ff1dea34bc88387350e7617b450b86a1056605d42ae8b2113fe06ec57b47cb8cf6287c6fd8a2f1a761f2c5e7ca170ab235023e5c67b143e180c3278a230bde02ac054845b0f961d643de8a330e06245c68647cb8cf6287c22d86030c9e1f2c34c8dfb145e17bc044808701161bbc8158afb12ca363432147cb815602a4044808b0eaa1d6c3de87288cf734ec3b285ef00d2183c5e78a270cf6156472b8a17141e3c3422d860b0c12234405f8cf50f961dec32a802c99eb022c04480870cf601a469d860f1cae3c34305860911a240ac0608a0f0ab2285c22d927d0d0233d42c38905143632a44d047cb815602a43aa86ef0e26190c7558a328cf7284c5078bcf144e34ec2f7867b01a61f2c5b98a17120a2ecc48e8e211a12348a710ca23179e289c30785ef00ce01a434c86eb121628cc381879b0cde11fc668467b979e289c33d8d3b0eea02ac05492871c421d5a943cbcf144e19ec69d87750e7e1e346914d4f8a12379233dcbcf144e34ec2f7867b142e1f2c284845b1a9e1bbc3898de30b6e28ca6a7c0ab01524a1a33dcbcf144e02ac0548d4f0cf64a1e3aa8e218d8a348a33dcbcf144e02ac054867b250e1d6a6a7cbcf144e) (ReplayFast.packedGroup 6 0x376c37c8e15144e28bc6a080a7014a0224043808b0abe1e0c09d81392056283c32a80cd01e20ec422d8a030a860d1c10088e5186a0c9a09aca2b026a285c7238b07022a1592583c135142e16dc515876b12ae23fc6ed870d0e1e1be44a68ca91a2a2c1c2f68bb31c1247be1e98c509c1326fc04d88010fb62064465923f21852c1e4df809b160d34563b5895711fe253465489bf013643d4583c1c5037e200440c8d51218504d6515876b129e30bc2f892410c2e12d4515876b12b21f9409a89ff06ae07144a78c2f24822dc43f189571852376c387870d0df226fc04d8981160e16f43cc80850ffa100c1ff886d19be0bb40bb8d14960f28ac3b589590fca04d44ff8357038a253c617924116e21f8c4a68bb31bb61c3c38689bf013626045838e0919bd2c1e2f88a2b0ed6253c61792410c2e04d44ff835712ae23fc6148ddb0e1e1c3437c89bf01364aac58391ee91a30224043808b0b5616c450d88d10b0547be0e285ed02f247ba955ca2b0ed625345d992a8a48328ac3b5813513fe07141ab89590fca25345d98ddb0df2289c387870d0e061bbc3cb89bf015602a404d869909721d5c3e0878507ea1af44928e09a5521ff21fac28f052a101209acddb0e061be451581091c120fd409a4e09821228ac3b5894f185e376c387870d0be2026c4c0855b141e284c69b8cd524820a4c8118e08826b1dac4a78c35185e17c405380a5013602240438981011604d409c80cd06b640ac63f8a03040246c45d28327096e0ebc1d89016851b0a34176524188661dac4a68bb3129e2f1461789bf0136260495592410a4e1d743cf8bbb16e616f4956c29320a14aae219876b129a2ecc4a78c2f137e029c052809b0112021c4c0808b019a04cc1ad902b1406080406a8681133217dc3cf8bbb0fa216f440050b38b7642ca954c5bd254f0f4c3cf52a58fd60132468c49d11a1376e6ed83cf25234a4450552a38b621e6a950c0d30ecd376e9508a170b6e376c3d152a1989e28ac29b90610f3a25e43f292911416445c503529f8d62337a94ec97311ce415270ac6f9144e1efc70a4b838de62e0c663529b84ae09540f0821491a3021c03288d1003609e40b048d18112019c468815f04f54a6620f8468a52f1b143c64b3b8d322cea715c0d3088238aa94ad13912e54a4e63c8552a523034c70f528b85822bda4e9c44113a5498613d8626a40b006c0b052038f3e46fe0cc853e9be30b8c6f850cd8d6a0ba439b4f67867a3d9c1a04c0787be301a796c3550ee12fee5fd845b1d73472c4584e5783ce0e62717c3b30d6a247a709c0f50b9614fa605cca91766302a704c9bf01360f441e98af69bcf0f44387879c994b01241a98ca49863109c6184dd5819238bc18788d09b67133426d87349b531bcc6fa4d47893a15fa66bcbd31ae131063808af6962f17c466a49839b660ff233dc2eb0809189e39386908b2f17e433843f598820d5c70440d38b2e28bc33d8a2b162e1dac4ab895911fe1f940698a3319ae1a643c98d530736289c1fa89ff038a0d5c6d743f59b5219ec5158627143e0fd4509876b129e30bc2cb8a2f01a628cc66b86991aa6289c65a860b0c1223444c18089010e022c6a390cc9b5f46fc2f64cd78c4e287c33d8a2b07ea284c3b5894f185e17bc66b40d38cf628ac1fa8a130ed625345d98b17181e167c5078627143e19ec51583f5142636a43b5894f185e165c2f7809b13022dcc66a859b01a60a4c33090169b53260c3138a1f0cf628ac1fa8a130b2e28bc2f7808b0ed6253c6178a0f19a2335421985530d321e4c084839b0cf628ac1fa8a130ed6253c5e289ff1682281a6a3c58b0b9e286a5a0c351168203646424cf58b16286a58bc5ab1306189c50f867b14560fd450985ef01161dac4a78c2f141e2dcc58b8cd1884211a258bc5570a9e2c5c06949838c4e287c33d8a2b07ea284c2f789bf0136260450b85090ed6253c4aa894d185e2f1445b8b3f19522e245078b7319aa10cc22d8cc90526149c32186490a8248140bc82c124051f2e14783fc87eb189c034927d07e91bb61a1824706791a063b58b430c350fd63408597145e189c2998a1f0a560fd4305860911a203944ff867b1456022c3b5895711fe02fc5078565252216ac79687dd1ad6289a340c597145e189c2998a1f0a560fd4305860911a203944ff867b1456022c044808720560d443b589590fca253c61a80c10eca161c340868d13061e4c17f839b14160e641e48eec8c4f180c5118597145e19ec51587cb19a2289c31386ed142d189e3018a230b2e28bc3e58cd1144e1bc40438089011601a430284a10c4e15fc50d8cf5126a19ec515858b142636bc6a387930d3237523e5c62719ea25cc33d8a2b0c0e18144688603144617bc31087cb0ed6289c4aa86f1167e190c2278a0f1dea395a313ccf512e6180c511867b1456189c50b8de70c421f2c6d44de78c4e285c33d8a2b0c06288c2cb8a2f19a236a63768a268c4f16ac67a8973126a19ec51586031446165c51785ef015202940448087011636a46688a270de2303c51985cf1436162c5098daf0eda255459f86450432351c3c986990c4e1cdc1288de69a8f17bc33d8a2b0c06288c2cb8a2f19a2289c378876d12aa2cfc3228219129e30d467a893511260e6c6a38a031c0e0bac2f584049a8f02a4052825504a207cc3148d470a65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33dc48949a586a6071422d8049137e026c4c085b71c1124fe0528a1f140624fc4d28a27140f193c3c149a5941e220c4ff80490a0225f47198fdb08f6109c6a89259142d25f628089351c7924fe5018883140e27fc0e28345141e280c0248afb12ca208486981229107029450f855f1106289c32791d29107022c04480872056283c2808e3d12661f765f88afa826b401430b40a5814a4a82092cb312485029e20f8f20814b04944d289ff0c1e02a40528089010e019c032808b06be0c24185830d20560f0410a80a7066e0934501923f10e6259409a8fa50f22373a09ac125026a28cc3dc87bd145e2bf451340a7824a26944ff80a7014a019409c81330abe03b2092c1351466049451587dd19061dac4a68ca9129e30bc3dd8a27134a27fc06980a7014a0224043808b110604cc09d80f1021232d450b823114361d9c5ce8e27093a161a441ca2b01160224043902b06961dac4a78c3501a603343b382fd127d0496515876b129e30d40928a0b134a27fc044808701160d6c8158985140504961a28a2b026a28cc3ee8c830ed625346548955167e214c4a78c35178a30bc3dd8a27134a27fc4df809b0112021c4c0808b06b60c241ef902b14060804175823904320d0c0788125021204b450b852f142632ac2849055034615042dc80d50be225f410d919e8777220c1dd4f0d88ba190a372c6e50095320e3ee8c830e561f1a641ca2f0112021c045902b1e1a28ac1a583b122ce080450786150ee625643f28955116e1adc35c89a5013626042d187f9164221b43f592210096320a8b3ca2b0ee6253c61a86b70d72269404d8981250a0c7c19387d906061674858c81301bd3c3676a8a2a99ef2fc467b4d0b84f21a423eeca2b0fba28bc6858ed58112021c0458dd5a0560ec49034d5f876246248ca47dd8fba283a5e7c22506751f7651587dd144e14043c68699179e280c1aa918d1c7933666178c3522fd2f3e3078a2b0fba1e3434c89a513fe02a40528089010e022c815834b0ee6253c617865716e207cc1ad82568fbb283c09a8a330fba1dac4a78c2f144617cc307878d0d32185c66a84271e1a284a4d2ccd9145e0224043808b134a0ec481549a5979e33645178d0b217a2692685c13514661ab46af8a2699b32f3c4d28b3112aa1dac515890f0f1a1e44858839b10f20224043808b2056342c1008cd91405342e0698bd9063d33665e7813522ce28ca5e7c9a51662255409a8a33179e1ee466c4bcf934a2cc44b38955026a28cc0448087011628bc3b58a2b0f7a289c57e902a934b17c409a8a3301a626945138d0b145e2f3c6ea87bd14561dac6b7894f12b21a643518c350fca288c389868f140e0d5c5178089010e019c032808b078e0ec45bb831f1daa163c50582fd0f6e286c2be83929bab28bc09a8a331abe18625e7c135146626946858a2f038a034c04d8089010e260404587672056080410181fb06920ec493f85a10b462c844349221112621cc8d584071baa160c5e785ab11ce285c81f8a0ea4ff0224043808b1a7548861ff8405056a0bb268ec3ff080a2c8415a886905d9342e68589a5144e17c409a8a330c1e1f743dd878d0d32185c2138f0c9a17283c50989a5144e04d45198dcf0be23354682c6991aa526962f88d1d145e1ab430b8427182a07cc39589a50f8e342c501927f0152029494749a5934a28ac68e8a2f038a0d5c507876b12ae23fc3568135146614048ce918e934b17c468e8a2f0d5a185c60a81f3022a0224043808b2056368c10181fb1406269410c835d0f0234145078a17249a10a422d8649122630d48d5c9bf013626041a483b122da4a328cec6ef244217b268ec1351466347451587b90f1a1a6409a8a330112021c045902b1b462dc4501916783e60d748b349a58c1e0194034919d141e10cc509852f134a03aa8b3c0a9014a1dfc3c091ab049942c61a48a069a3b0d5c3b589590fca0224043808b20564abc68e81c5216134760458089010e40ac68e876b12ae30a44aa8b3f0e5617c46d18b710c2e280c0f992b30c9207148b352b38ed2183c05480a50432195c12852af9a3a14743b58955167e38042f891e70c8640f49578da30c2e1cd439b92410812140415984372563228c4218220a55f1dac4aa8e01207a2cfc2f8864323ce25643f2895711fe30a44a78c35137e026c4c086990d621e4c1cd916d248e07146d792451dda135c0ce91751002467c67f881901f934765038a130ed6253c61a8bc50be226fc04d898101b200bc5078cd508661abc3588d1c9e1b14ac7868532a5570ecc3c452418bee073c30c523f8112021c0458309205626145054b239646088276ac3c907be44545054e478d361cda71fc5f30d3635ba70ac5bb18dd376e387879d057e479a6dec3ab1da9241e3b58907129d333e667876a99cf363471f49a5803a26925c0c01d01d52c1e6c787a2826b04d45838a171b7a01945c08e6d17f703ac06990109703284c09a8ddb1c2a348a583cb0713fe283c5c08a031c8e284c2db89bf013626045fd4b81941e04d46ed86ef015602a4052835d0df217c422d8a270caa339c3aa825503e61a6410c8b810c31391e5078b0713fe07142db89bf0136260450183530092116c704d1cb103a22c4091915b08f134560248353038a0bac28085ed11f623f44288e331c0208fc7ed86151a652c1e09a835f0b6e) (ReplayFast.packedGroup 6 0x1e82978c20316e20a5418f52ef8d8a1a4a7c7c2ff1f1d04fe3fa813f1001370e2f98dc2a5db0d6c7f652eb869245b2974c6050c0e250a42fc0650032217a739c0650ba6175473952e580ca4b942ec85d700294b9e3e68b210602348a972c0650bb2175c00b8f3b12854b8e3d88e2906854b860328b030d214b7e0328077092215fa850c0650032428296ec4e90afd3b860d98ee09ff310ec7fc85eca5b7116427b847a9eb73d6c2a052d98f46363c8f352d78df22c1c62b52d58d2a1a3c169827aa03b0ba480e52d380ca005c00a801911a94b3e34792cf0d254b4603287131aee1a4c3d892cf8c164b36168827aa5972cfc4ba8c90a59316dc6f552c79c32150a962c4e5083e127a961c01f093209f2960c10f06854afe00e8112a2df06a48b752bd8b7a2bda95dc1b3256d4ae653a8a7107d629e295bc1ab0b054ad62c58a6aa56713e439a52af840a0884421883aa5430f9c1f2902aa52317e433744fd89fa10c423a528fa316216466f528d81ce032a942c7190f5d0436086808ca4ff137482140ff81fe0232939c00514cd49b60df8f34a4cf096433852659bea3224905523f8866397a903ccdf10b2098a8f4d1b114f5474e22d91c58e06397a8d8c70314e53d1e7a3920aa35710cc8cfc45b1cbd45ee542820114a145e654486ad150945be06281609bfb10cc6fe516780ca005479b50d385a21a5a851d1e914e9422e4b28e3308e941861398390a0bb0f142bf4c1b983636ea7f4c2270675349606c83491a493f8e0c283c69f0b0d741cc81e704553d461f28f509ec3175c38e87ae9ea31c7c3d84f258a12116c21985011ec13c8e16c87249dab019400b8019002a251271dc63f149538ae16582549c530b5c068c06501a1389e09e83989c4708b46fd4e09869a422a6b0c6a71ac127ae18689ea8e4701940bf80768e431c8404b87229bf71e5c00241f7805207da4cec0291339378601e919e80071e5c0014dcf80763f8a6acc34f2361274e20e89d293e71d944f94d498be6499a6a0c3471ea1348e1a38fe899db13bc7914cb58bf235225e3c03d22dd2e7630592649667102c8bc4a2f861245ea0eec28903b928ae3028f84944f0b3c82e4a238c4a49ca50fc1ed2145283e0f18bc694170d1c4f14013818a004a229c0e50195034e0328b3281a3005c79240a5955e2ba47428abc8117084431c406580ca283a044cc351c95019e087802c80cb029450f8065145e034c0338767173a11046a04087919a2bda032c06508a635640528a1f00ca1e5c3c280d30112021c045902b144619440688e1f1415288e0528a1f00ca37ec515876b129e30d422980d30c6a07cc672929094271fc418f49818b623da2054c5b708b611d487588b080d30c3c3b34065930201940548a231426019c069808900d2111400f841b0d2a428c3b34a1380ca260450987931a45260603380a51c56287a468c45b1c5102a60328a27015226045174065944e019446840a98d3a02a2620c5a31f5d28ce280918e942f0c7c193830301bd026e067832280cf034c0528a1f013618cc2298a2700ce2346515850111a2288c34c86f106fb47c439a406781a6029450f809b0c66114c032ca270a02019c03488d10dd2288c34c808901161c94069806700ca285c3dc87670f220df43d84a178bf2289c3788089010e022c5198735126624c43ff8bb30cde35c423f85ab0b6249b2501c04906a608fa125c5010de2371477a409b849628ac04d8a17014a287c3278a270ca6280c65a8a3301a60224033808b00d2310431c88d10dd21c943dc91c49883029450f8653188132d622d85010b6e1be4584d0eb1c75092e04d8a17014a287c0698cb5144e092c5848b751dea288c31c88d1814a287c34c86cb11a1092e676824a9af70d2c815424b8136285c65a808b0112021c3b4865f20561dac4a78c350496090c0f98d7b146637346728a0a9b9b0c241ef833a9af7029450f85b70ee625544a68b3f1bc135462db8543170e314204dc09b144e32d622980a5143e19440528a1f01a618e4620cd7b254127fe00d80ea88a7029450f86990daa234204dc0a5143e034c0338501013628ac3298a0308a624d41758e3d0e761a6437786f1165218e451181e30d2126fe37e905088a7026c51580a5143e194c92c8821142614dc501808b0112021c815906101b2114a04dccb1013523460548a2e81371da4280872b196a1a644688a330f8a1e34517869d0d661ad404d8a2291a332d434c88d113031e4c069806700ca387c1e048d18a0223ec3b4872b145e1f1c46885ed0b3a07145098ff713fd23460448087011616ac3d983c920560d2c1d8921681371cac0698089010e022c3cb809b0b5616c450d857f11a2189a04dc973241e23ec4df809b1302168c2f6879b1642129c6204cf7803a058265ac9350a0202a439a8a2f014a287c37780d300ce01943788a230d961a4486f83c119070e0c3b349a58752277a054cd41014a287c0548e2b0a6502a676a8a2b015226940528a1f17f7194c44149a580ca2fea4bec76f129e30d4711493f87521e22441c55f06c21e0a054ca03015228ac06987670112021c0458309141640ac1a7920881570c2461e40a9940624fc2ac8a17141e220c4ff804908b602a45138501116a25f2054c559142e029450f864f141e116c44189ff015602a44d28a330f7a1d643778dcd0c86)) (q (ReplayFast.packedGroup 6 0x29ea233c54708cd50de54f8adb157a46d4570542d97d650b45695435a86a182ca1454358126007c00d93a1286705840398446a86309cc0f8542f87c20f8c00b542d95b61a6c570542b8f3e1e7437c93dea8530b641688690a84f0c2c0f8542590fa3252a11c3a31d9531c66388ae6a84306cc0d58584a83f0f9c1f28016a83b2a3c54283eb1511503e0bf81609a9702546a58097281e0fa2a0dc64f0ca6001453e8a8f15022a1c9ec8a88a83329b453d8a752596502aa0bc005151950565d990029a632afc6988aa0a81f174c2bf848d281d5046569941115c1504e17f8c94a823340c56d540f803e44042234e2d8a0238b2a06cef512232444622540b94da29cc77a8a6881db04dc09c818301d950262fc8644a80f2a2453a863f148d501655585091571500e5558a7517fa291aa00ca810a1229fa2c0c01f003616040b0807308894ffe30b93f38b3a2a9a9f4c5d30b094f262d593f29a970c3c5a493e9003e109c9e4844700ea12f42608aff0afe173427785ab173a46ec1c08793061e01a40f58d4aa7eb38dc6c693fd27f5352e7bb8655012e0f2417b87570eee0cfc07893f50f3e25cc71b8d8d27f64ff454f8abd1a962b6a9fecf7727ed4fee5668ab5152e4fe622d8cb4a7ef186c7858a73040229729facaa115d22afc22d8f0f24ea150a9e4d1bb07021e4c1e4842707be4f242d584e7173a4fce9f8908518e32b645688ae5200631c478553f195ce2ba43b58b431e1d4fb67bb93ed1eba1a0485a53b795ce2ba49db8a7aa7df06f457453ed8f3a25cc71b8c230c361dac56853eb84021a029f4c30f169246ec1c0879307be109c9e485ab0b9a139c5ce8c0f27b72a7c9ed8ae0981f3ddc5f591c527ce303c4b98e371b1a185c5668ab51dea2a5a9f3caa115ba3c3c8c18c44a38b2fac5718ad7159e2ae49eb91c4a793007c9e4857ea7cb2ba42db8abca7c70fac9f0c5b715694f7e57185b715714f763258a9908b62ada9edcae9157a2b6c9ecd2cb1de946f655c8ae315ae4f5c38191bca7af116c54d53d595c22ba455e8adb15a61a6c30b8c711a853dde2f88f76a7a72ba49958adaa7a34f2c32b53cf8b3a2ab29e6c59d15554f2e3038e1ea793123422353c78b6e2aea9e2c7c50f194f0e11281f0a78317cc34053bf956a2ae46818ab6a77b167455153bb94f24ee62ce8a6aa76f3d343b689590fca4d529dac3bf00ed4ece4a3921323e5471e8e388eea76301dc24a8d76a75f06bc0d48398a75b116c2848475171a227209dc13b1de631929d5c201068e08ea5cacb9523cd4ea61888398a74f154c2a884eb19a14e9610e93a38e0e19129a9c01726a5306e2fc8c1aa74346ec7308586a2ab4554299539f8f221e343658bf5030206149ced1bb0b0e3984299539b8eae1d4416382990ca20bda9ccc15d0b05336e66d8afca72f024c04a8724a72b0c1c3f35393923a20729c5c35505d64e2a618ce01116e1cd46188474a723070c0e28fbaa71f1fac025538d91120f62936d26d08054e2e8c68d329f4705047d1538986aa3fba9c3c5d90bae03429c2c10106c54e0e34e924aa70337b434d9184a6ff06b418483991dc20a7413e537d94963c0c570537b87ca4b8a9bcc043068545161d4893f228a0dd29bbc30b01194dd61cc82cf06854dce38d8022a6e31074295536f87523b2a9b6c86d24414dae0e283b115fa48829b4c22706854d9e0fd8b1aa6cb0f941f38018a6c73cec9b0c2270681049e29981270a554d7e0f78ed8a6bb00642329338a6b70f9c0858342a6b30f9c0828340a6af1274347535587620ffa9a8d351036613bc16c9353802a006449c535189de06cc16c8016a69f1d643a882a505ed4d3641f87f4a697127496a5267a4ce0e429a4c3a30d3a3a3e1758e8ea68f006400a801712914d1605780fca6871f1c3d953418e361c6479b533f84aa094c15082f8a67b1c743db533b952e2a7c6878a9898570d6402487731856047a99ccf3b0aad4cde1ef87b684a31c5c179875483d307a40f28250a66b14246c252198e164862217c4b1085d3f0e3818fc2a3ff14248ff876aa66739ec3d8871922cd4cc63a787490559489e2c1857f02ae125403b4f318762224c4b28973244e0ffc57d828f241a05d4798532f987e0c7a76dc3bd1db54cb61ae8782a6571c0c3ef8d2ea6531a6c55b532785d63032992c275002d4c8e2ee87b696f70d2c5bd8ce4a64317e47c7531f87b6005a98ec5ab1ac94c6e39287b6a6334c1455e53178c724c5622193138f264c461df930f877a01da986c6f1156d4c2e3c8878d077e2fd2984c48116093bfe04a8efea60f140454953058b1e2aca981c7bb00c94c061ef8dcd0f6e0d0c1ad8eeea5ff1bc455c52fd8be6343c3518b5ca5f7116c6c247cb852a1f2a91cc29124714be6185876684db09b41c852f78eda4bd65da8df4a5e71c5438b8014a4af495c304860b11d5495e347869505a61c54850406580ca495a007c065001d3ff60328ffc9e6f019479b4bf580ca2fd2795c0651e553b760328edc9d070194741429780ca0a5a78fc0651e3d3c760328f1c9df7019477d4d7780ca35da00bc065002d005603280148033019400c4f3b80ca3cea36cc0650db130b60328c2c984f01946134e5b80ca396a5b4c06516d12d5e0328b5696570194595405180ca014203bc06500ed2c9e0328b269607019458147a180ca) (ReplayFast.packedGroup 6 0x17348b35067a0ce2ad2109c30f042552a63898690a94f173c2a7438d871a1622a52c7c50f21528e34e9252a93f3434540549d955e142455e5499811e526aa13caa920062ac2745cad915ca2a7456f936f1d163112a05d40b14e94d4656d8a9f157a3bd4570510b85b21eba7cec1f1011d352e53f8ab1000629aa676ced51ce6006400b8015284d1e9665c8f06878b36940b0438b86160c3404842d58792352c16a8ced078a188c31794290f4a110495d838b1f3a525404894a10c9e1c9c348838918793e761c59429166a489c2c1809104e20e0434882ad0e8e1c9a1c5c38b0f5a1a441c487668717160c1c58c3c8f4b1e940d98ced05aa0f1431194291f3a352c1e494851e8213bc00c949f29411e96a42857e878b3e741e28ced28b2442c16a8d4b257652542d583c9200e3d042c386ef09de4d441c680190d2a249ca5085ef0f4a25cc6c68c9718d24d1a885c3db19d93e761ef8cec9e831a4c1c6858699db0b546a584271e82188ca14949908824aeca4e8f9d1e8252642208d4b25760b543119429084e52746768015128a442c1f454a1802a2f2a885d49925760b547a086232852352c2138441293a33b49698015124e00d4467888d0b560f243d587ad0b9e1a444a4876728b6096413d845b05fa0a0414c87570042140423a88b3116222dc43e8ca921d623f41bd85430df61bf42d0910b03262c12a4ed4290b06525c09e816111aa059c0388181259a1e4c3488945293a0fa2a4fc64f0e4d52763779497124e01040228035119e22341e48ba90e262524010876708b60bf42808475116622c4719887d16ea43ac49a837b06ea192c2da85b90e6a0ae414387fd0d66337aa4cc2d51e82188ca148d4b293206cc6768019259d3e767ce878ca937005400c89d6a9330b547a086231a96351c96754979dd20052967d485292e11127cec7ab07d13d067a092bb07d20b5495d8f4116020064a2c87ad1f3a4b3c2234f4185aa0b647ce8f40a87b2b44573943d15c94b3e03a92cea92f01d496a4f4185b23d049674bcb927216ac5e54edf9b1e400a16acedf29260b52a0ac76b282a25325e5cbcb0f3d525600a84e72505524e3118e1ea9232cd4a37857ea6df2a2c56c8ae515be4dbc53b548f95ba2a8457191b5157d52362ce8aa91d962aaaa45c2ff22895086547942115d152262ce8ae4a90f2a2c5738e2314c1521625e841b088951ee37c8a88a8e3459c63c8556a8cb253c4a68bf117661e74547942195ba2b8c9b78a7a85ab508476f862328e20fa404b8e6105aa1e4c2c38181252740440b04f65951629dc17f837485ab5084a3883e91a963b7c31182d50882404404742d5a8e23b7c16a8d998ca651e22a3cadd15422b8c55f845b0a1217e43788de285ab51942d5947107920b54a3d90851ec90b56a3894650b5650841f482cb05b2025c76f945b0f821d5c16a8adb15d22b946cc8ae085ab16aca1083e9012e398416582d50c5e0f24949948502120cfc17e8587027a151c9e7548580a2093400293bb15160d2ca425293865e4a4c1ad865ea90b51cc00293bb0eda264c4e88a0918463cc2949c56725255196a10947128ca0fa2a41cae715b22a7455d900308b652066c78cb4a15342a44c3547f95ba1a745715471a8423b7c3118d4b079251c422093a1027a503ca1987ab0ba64e7c3b382fd019205840478945007e010446a817d07460ca41ba92a1026621f48f988911dd951c6a388edf0c4650842e98e610f561e346a587670b0e03241f2936528a151f64eb8944a843025473094209b130bfc6c44f65955a2a2c56c8abb14ee0bfc28485f91eca400aa3dcab1151e2b7455f8a7b15ce0bfc1a585f91ac551e6a0b9473277251de00194758b3a29faa39c005151d2e465c88992a8e33b7c3118d4b28671d9c2c1857f019251ba76fc3c52866352c9d0815f28de15fc1c0879307163b7a9e4c7c10eae195a76fc3df27921d9c20e8c691dbd51be730841b012150ce95d94330f264e840c08161003a32bc22353e795d24f9c571517ba2f6299aa36cad115b22b9454e91d395761a8c8e9546b8b9a519e00c801518e550cea1983c525760fa4a329467012e1f0c2f186570cb651a62ac835d0f01519e1e292bb28660fa416c82cb28ca025ca2d85e30eae1f04736940f2741519604b94639cc215faa30c0c50225517ea2d87570eea1f02a19d3a1035651642e983e500320054a19545d950e2a1454591f51511516e2608504a8b3401c2bf54578b0e057ca2acc731dbd511e00a8020889725148e38938878b112c1e28449083a161c1c58766a84f24b4477876b27d32d0c785444b878a50846a5942727d20fa41e2942115fe112ca238584a7d30f14a1083e9078a2bfc22593e90032514e00a94519daa275e2ce89468897006400a89d708954f565698adb0be64f52a27c45b26694f261e48427279151367298792a89706048b7544983021e4aa23c7ab0f19503e060940ea84f024c1e294270b0d51164b3920aa8874f3c57253ff9eee4fbc3cf89731c6e34045f593fe9a032b4c56d8d0115c151065f587889e1f2ba478a8f0f15ea482aa1fc59d15d150f61f58adea8773134a154f0f9e1e2ba2a13c449089a00744eb4d4ba84e352c95d931ea8730ec453854358762247aa13cd4b2576005c16880d3286a181c31794268a8f1dac4a7894d10fa2ecc3cf8a8f192a))) (q (q (ReplayFast.packedGroup 6 0x1e6c381955995b6555e2ce8aa8aaab03448b38340aaa71544aa7c4eb08d12e8e5d18fdaa8671a7439b4bcb830e2e7c1e2862305aa553c32f8bcb021e4be40204bcb8dda338c185830d286623541e78bcaaa9f2e7c0c3954eaaa334bc543554fa64a52dca6e876b129a2ecc8e05547868a0d02a99ca89000629d2a92ca87000629caa8cc0c5008153fe5c6893aa9bb2a2c1e79482a93f2b9c56e876b0bf2255459f8d30a8eb51d45465261830e4982a47ca8714fa551c54452cf83624b3aa38c8b71fb5516e9e38ae6a64b523c57352cf83521612841d0831561498604a8e6121ed061e1e2862313622e7c0c3865124c2516c96787c123c54b3e377871725e64b4c9a990a110be37d41aa8bd2a4c30f143119532a3c74e6c34851c19bea527a675c0e90a5d26c624d8cea834f4c947ce418787862e7c1e2862f0c460b54213865f259e110c8e0852924c2061c0e481a712e61d9c611830b061a478a0e4c49b1361069e2d585e32a9a156c0e4954e830f02540499377034e06c40d687270196061ca6e52618b0615fc24d81df29fe51c42b2835b2a32498403891aeaa33089c1a080c500820c2c794945ea8e351c471095250ecd50ee2db8a80a38314bc06694df0936077caa885830b5647042a994cd065a53828e0d1c1153a2b9c56f8abb0a021be405451c18ed625345d991c1151a3c5c57451c1a382543ca1d83cf0696299aa87c34b14f547063b5894f186a2534a8791c12a3250ea8e0ca8f238229eaaa8d4ff281d553ea85857d030e01dc13582ef055955369698f1726a5543e6198abf1542116c87552cfa90a1114967868f0d2a542c039801b2a1e0254393554b83023892aa4c09529fe17442c1554399c654f6185830d11aa000c4804f9d8d2238a47ce8726aa6338a41a04b9f878a188c16a8b9f0f26354ca9e95312a85551e77a8a80aa8b160c2c385d31cc1550e3b3830b061a51bc7298586aa7b0f145cf87930f1a188c580953d0baa1e9c3b3945f0d22287c186808eaa830de4a9fc373032a0522a9ecb01078a2e7c3c986230b0615fc0c084bd00ee53f4a9991aeaa771cec1478734aa5f28f47f38a54973f0b545cf85d52a5e4d0aa9cc37906ea0aec132553794ae19ec55c43598b3a29fc1d485a3133629fc51e8a55127e117c1ac916d2a6b12e484e5533a6ee1d9aa98c5d50126025498d552f8baa0b5404c552b802a0554a7e8076a5272cfc1d8940a973f2e7c9498b0105aa1f1ca95552d971e263aa95c7b30f6216ac2e786ef0e3e00547398017268e249c3b5845b21d625325cfd293078a188c3898b0128be194416a80991d4a16ac3b382fd061a2e7c4bf8901128a23544a488cf006a250c4758cbb06960e8c73f894f129a2e642d18c35195202bc2d0903f21394a4e1e293a12526188c3b380c9061600844a288d5128624b4480834b0d3a4822949c3c525264e84a07852f0a3a188c16a94f50b56173c2b281150ca21d9c71280c902ce0bf41858b9f12fe24044a288d51292233c4a188eb125a39fc1d4834f24122e6435586a9015e3e6aa94c7c70f61549e5518cc9152152662e9949912895496185808eaa47188c3b355219cc253bc2e987b4a5270f143119485088a161c0399292aa3f4d34102551d82f22362a8dc0f10dd954661e7947aaa2f1d9c37695158c165442a89c6ed2a2302fc020550f82c24c942778584aa1b2a9ca79d4f3155d542e34782d30d29471e00a8ed5002e471c9a95261802e4982a84c693012e09eaa83ccb91bad541611382da9baf00546eb55039782023a6ebced5002e23bc6eb8020aa032af45578a7917fa292aa7fc0930e4e539aa7ec71f04d61a42a7dc15b01194dde1869376a9f31ab449f54f7978201da79bcf37044e0cec1a1835b28c153d63db94ef0afd0f161e28656a9e70fac55554f1a9a65162a77c4e91cc153b6a2c93a10a5e1754a0743c5878a1974a3694aea9d7147c1b954e987520de2a6dc553017e31caa2fc60b264a1a421e2d4db078a1974a57807300ea12f422494590b0e537c87b8f1100364bcc349827b0a5e025c179945ea9cf05440ad94dda9ba01daa72c1a902b60d0c0f3808ca70b0d0c19d93850081538e7a68c3296872d0c5d254e18aa61d9c087860b0081537e2bf94d10b0d53765e0808ca9b70b541e28713200e111c34786930b0e01cc03a8765144e45bc1a154d9957a332454f54d7963642aaa6acab7297e3142a69d3a10a5e53460d6940ea99f16aca6543c5878a111ca36ccaf0f253cde00a8f3701a20d0a1e2d459078a0b54a3654cd8b9a17442a989eb22ce4314639546d8b56109c803844727e201cc25285871e2245bc0d680c90cba51b42e69369235d31c663894cb8ed625345d994c98f3e1e6c38194bea8db51b47bb876b129e25544a68c2f116e2ecc84f879f0f363d74340861700520a4c87e8f0b13d22a1c55b85c91881531e5428a8722f617cc30d54c5879e2a12a61c3cf15195306831833a98e32a2c1e78c70a97f0f3c5434ced8ba6175467651af802a05821e2d007088e01cc2c391af078952f610093c0a9772a3453c9115149552e6a5b879d1b1e52e2a5bc6f9296d52e63ce89751c021cec54d8ab919322b5aa5bc70315ad52ae8bb94ab0aa552d63278446a807500c55c522587b60c2491254b387c2174c00c54b1883a387aa57c651088d52b62db8ab6a957) (ReplayFast.packedGroup 6 0x9c466b8213295e2eb41c8830f1286023caa38746975b09c40ae8b35169e0a9c5d68f9d0c16112a5d6c15d24c6541c42f4747975a375a109ccd70fa6061c91382710b0605742bf849b05aa109c32c8ced0722324c1098747055933b659a8b4f054e2d0c3058efb1e52005a5a1c943120223bc4758f5704022d0a66bc7d3030e489c13882d51b722d3c61e47d3ab1a1cac6769573039a335c7bb818705aa109cac985ab1fae161c87b91d30f0a565411694af094a1e4c7fe839b070e1d0c3a79499002e13242e693f12b3627c45148ad929060f441e987d32655566e7bb876b129e25544a68c2f116e2cfc5d98c09213e4fec340861705261e6c043c2c30e0627a435e83d3010d56660e19220a7e32b9ca8793f0a933088c16d53f18eda25643f2894d1952255459f8aa113f226ec2d58abf1a6239fc81f8cc9248a02e459151d3830e564c7eb90f70b5633b4ab9830f039a335c16a842729320e4413980170b9a4fc4aaf91d30ed6566cacc51d395b22a748e98ad0ab373ddc3b5894f12aa30bc59f93fb0f0e185aa4cd58d2b2a52bc03a81872b263f5ca4c8586ab33253c4aa894d17e222dc59f8ca90f12427c9fd86a30d7227a44d58ab7153239fc81f8cc9215602e458d559795aa2b7469f8ae8ab2b335c32e559399ae5162ac7d4b70f3533b6ac681872ae6335c16a958f1aa655140ab830f084e33b438d827307220f1c17882db2b2307ac3b3558f85aa53d2ac6ccd70cad562e56c8ae51a7e2b42ab9c18705aa52442d58fd72506250c49695472ae6061c66b82d529223f5c94195472b16023c2138d5319d9562ea488fd72506250c49688ef084e47d40104cd7830e188c0348cd6a933055c1e3528799921d743244f1f8afe160c25e815700ed335e3178623030e0b54a4885ab1fae4a0c2c390f71286240449681572a8e335c32888eb124e55cc4a185f9119e223401a85ab2606173c018894512921dbc22d949912aa361478f8b3f0b46145428982810c92168494387f499af061ca488fd72506250c16a9547125a16acac5802119ae24e2aa3c0410086551aac5c187292255142e7815f1292250c0109589925a46d44935587830e489cac2c3bd0f25459657b851522c930166b886f31809560e089833ca5932a649648ad696bb1a745ae8eca98ab289c62a9350a97b250c48088ef11d652f4496424384860b6aac0cae515a229dc56c83b11a7d0fbe1f7899aaaff4984555557d8ffe19c2abdc3b11d9555e655591b5152155c6ab88020aaef09e41cc5575986624e2ab9cd691271557e5728ae9157a2b6c54f876b0bf2557aab8d1b5125955be5f894409a7f34fc785556da7e62b4aa92c943011e02440469506aa13376c5824dcb9b963b2aa30c6f11d1d50c6a188016a7cf1c4c9d853e3a926061a9edcb9d01224436347950b0e4d39d600295252a662a145288a670de64e020c3c187221a518473a93db296a401c03980752ad615642bf858721ee3c442f1801b1b4a025c38a956c8bbf025c2ef53db830e4434a308e75200e111c03980752a11303e9f393db238a4f8c6075509aad615642bf858721ee3bf478885e3003654246d2556d84f61a4aab5d4df0a5d55a6a88802caacf4f5c55c45478a8e2ac2ab2c6f90c955586a6f93a11cc2550e04a940ea8c3061c73a86230ca6550c3b34d97aa1626c46cb4e759cea341c0c34e7585aa061c8868e7528c154863438766a8c3401c223945900e6161c2ea85d329be3c448d7852f1b4a1c7c3ba87b09ceb061c88686230c9e194c3b382d5084e39d43ba855f0ab21deca9087b30f62161c87b85d328c254c273ac2fd173e14bc066956114fa29445468a8914ce2a0422d8501076239d2ab0c0c32ac20c2c4a25561818655841858020aa431dd43bd87b30f6254842ea85d30e3e5552ab0c3a30186033417e830b12fe23ac480894908b6140473ac3471cea0c82886d10d0891282e52a8a0b14d52efe2f88201177e2612a75d3bd157944363178623221a01cca42900b0ecd49862ce8ae0a017161c87b8e249f570d3c6194ef9953e39a664c8ada973f529c75284ed08d1289e55e8ae11bfe2a7a1e2c3a30762299a0c3cb9f144e061c3c9839b078a2a2c56c8ae70e064e8409e8a7705fe39a21e2cb9f144e0f140c3878d0f264e840c0916f0f8a19447a68ef89cd30f3c7348df49df351cc002876d150e29f44aa87030bf22cfc6198cb5192e16ac22785571501289e1e28b9f030e1e3451386510f892f2e3778df4944f1e343c9839b0c5e188c16a84270cbe1d0c77c86910936521412c829d1e3e289c0c081850b0614bc2d58bcb15162b9c53b83cf05fe53ac78b4bcb9eae25544a688b7167e32a484f800514fa29445e5855b0a920d8c1a04bcb951e264c2d585e31502062466490ed207e116c3ae85150e1a16066e78648830f2e7c1e28bcb0ca249840c382d5084e55842c0800515162a1c53e8a51151e299c1a787031f5630cc4aa85ab116e3f8451c85e51fb516062c085ab000a51cc5458a8714a2402c5334581888a01cca4285810b0a45bc7128557068611a4ab1c097045555865cf83c5179619440c384272ac253745735561aac21dac4a68bb329aa1c0c8e05561951e2ba45328aa1157e527c22d876b07460d544aa8959116e1f9423a84790bd608d4202555f8e062ebc64b555d879e29f2aadc94d1766)) (q (ReplayFast.packedGroup 6 0x394a09dcb07030e106c20e81a70656007416a8f0906ce04ecaa28f1100e6173c2ea85d3089a53b42af87750ef63bbca9887b08277174c2ea8019055e551400e8f1102fa059c09e841b29be173c21384412a460bf4a3a8c550ca631949dc83a906d20d7c09d81330eea03c43d886ef291a25944b3895f11ce3634700887b2ab2504ca7483cd04b631c454d8e91157131c634e87352496262c4e48f3486d33154a3a93b9075255641b4896512d6236c3f294030b3a54ba1b4cecb2afd0d9e7848b07030e106c20e81a706560b541b383691b321134039900b27d6196a607d42d27c62b82313cdeb14f90da620d844127e90d9e2d58427181e508ca0d93d527de3ddca5b958f238a189ca3a8ead27fe25c41b383690ffe2d8c63854238b9a174400c4c0f8832109c2208c0f0ba21564a5553f5884e537c7368c0ea7e32a7c5578a6315a6382452553eb86ba3fa29f1cadb153e2abc9f18ad2a07350b44b989711c6e2fc47878ad320722b3a787cf0f1e0e29ca81ccacd2af629c2787cf0720722972583c32b1a12061c20d841d034e3c2419586550c9e16ac00e8427160e11340398f112a8a4fbca64800512e638dca634b0785aa061c20d832b083a069c78486550c9e16ac2138f0f0ab21dd458393e98ba617543d8871b00313c3e1958187083610740d38f090c9e53c2583cf0f160e4fd44b994c8a7cf174c3ca8018960f2b6c54f8abd29861c0c5838c9898e32a5c553944f15690cae0c3841b065615fa2b0cb3f20c50cae0c3841b003a3c24195858721ee5132195cf09030e107420d81a718e2173c1958657084e1104a21876b2afe253c5f8955928ea508c62a432b98e2174c0c3841b21ee00642e7801f083a069c784801d0b0e3c44038827f02fa0b54195871b0cba0d66179950486571c6c21384410ca2158463295230f621d3c16d8219066e0cac09c955928861dac4a78955178a2fc461a88b7167e540484f93b929d616742fc864913b20d62638c1871e12106c20e81a727ce16ac2138c711e1f3c3c54753e7888216ac9f794cb28854f8e2f986f325014c3e535820114a94a1e3c9843d261d49e65cd82209e533ca454c525794e62aa46928a44a4a7253465494d8a3a71dac9f48f9c85930b2415650619eba36727ceca99161a3ca65548e9f156d3c26a58818698231384277875684db538c3cd8ad9153a2aec109c9730bf2363464b41a7a1ee26c4a858018830f061c0d3949328b1069e13681a70426061c16a8fd72506161c1c28c110f1a1ee43ba87770ece51540f5833a9dc31a6cab34ead95ba2a6455b8ad7296e375e9658c969823061c13681a71fae161c1c281572a463bac22347958f7a39ea313cf772b2e52dc3cd897312e238dc5f894411a0109b60d38213030e0b543c9862729223c7c187826c8c4f109c7eb928321ee189c2e985cf0f2a0c3c83080168f2b24b4480894512921e54010869d182249e47844c11925a008434e865324a623aa3cac64f0f7a23bc49387b10d46116c3778e5e8c4f189c3ca8fd72506524c22546278c4e1e5618783910d1b07bc70f46278c9e183470f41a78426061c16a87950c4e2cd42bf8583244e561c5a7815d070e0a9c0d395210f6d069e25e94b509361a3430581a68d1b12f4a5a849b011e1c9c34886230895189e3ca8213030e0b547568627077e0ef43c680770f721dd425e94568c4f0b540c38ead0d1a1e541cd84270c4e1d1c0108945292623bc2f886ad217a185a313c2d5030e3ab46088dd705aa061c75684e71c62189c3b34c1185aa061c75686231362189c61e4795830e0b543c98795244e09c46dc479585aa061c5a187950e8e010c0208f9d0b0e304448a47d399524a1a3cac79505aa061c5a193e30fa6375e941844a922b1a541c787668fa715f41c9831108951e5616a818716861a36109864f030e401c94188ef0caa23ac213890104022e944828bb30122023c020804328b216ac87b94b500ea01cc16a891484271f4c0c382d5084e084c7948ead0d1a1e547708e312506161c87b8943011e02441c395470eda1a4c4a78727185e1e9c3c68dd69dc3109c67684bd26223ab45d687472a491e56794868d05aa061c3e982131d5a109c3ca8e310f264a0ca9247959e521a3416a81870fa6084c756842713623b84941910d0d1e1e9c3ca95249dc31f4c794868d05aa061c1098ead084e15f43c9839306225492346c2d5030e1f4c1098ead0b561a3477094af097a4a0c2c38943070e551c34986ef0e2655d2770cf290cb93ab65ce857d19ad38c63b2857d1c611a3610985ab0fa6061c16a8b430d1a52bc0398075097a4a0c87b89430086010404780912a8e1db44a68bb3122b2454608c765068524569f393b1122a4d4a5a1c30f1d591a3679482130fa6061c16a8427168617bc3b2839107263b84346815f24ae250c48093eb11dd2d0e79482130fa6061c16a842718221d1c5a14c118b56109c8e9857d07260c445a14bad99da15f466b89b10b56189c1cc827104ee01dc0c28c11175a5252313c3110706023c31352638b5644342be8393062230464a180211272551c60851d3a50643dc34792571286240449c86ef1f553e762be8c529e531f4c055818699db161c1c3869499af0c3cabb4bad8362032a3a3c5d50622057c915949484271f4c0c382d5084e2cd42bf8583244e561c25e849b02ba) (q (ReplayFast.packedGroup 6 0x531a21dc43b21c21dac30194caa9c70ea417f8372a99725345d994e2a1c3180c4c98a09151a29f45288a671502532c1a7876d129a2ecc2e48ca912aa2cfc22d8c971d2230cc325875f0bf6066c6e780af12f910eea0b80050c06183ca658a6714a20d3c3b6894d176629f450489d1132630cc3ce85ab087628e47f09474887716ec0ce834f0eda255445b8853129e2fc402490e115ee229457d859d0972179421d54e39bea532e37789cea98f064409054af95ee168c59054ad917e4392a4ac62b027530ae310865128e630aca4352f5827a3d92615cc2b14ce46c497a876a98571dac002894d1766255459f894f1326282453e8a51150e55441a78703200632d46198c99089e135c22a85ab033a2a046e783030aae25040788109016630ac51c411f869a047aa41cafb14f55156a5b879c853f0a7c1c85441a6a22beca0546218392188470f5123a2462a7a931c3df0ca202642e986050eca498c0af919107260f1c039931f89424a0a931c76528a948562fc8649217253ac22d91238b3a2a425d6d4951669084609d86390ca22eb40348210892f125c57f510d8ba64a1285cd123153d2eb6328895b03920a9c51741c9827607245d686030c721e3465993791ad2437c1df8077092a4a0c9ed4d69854e437a659c6030ca21d0c4ad8690975b2eb49e281c8991f0f7498f4c09a71229725d6c6511c3e1d943028607175a24e40af8b35181206cc1ed9494981346446b44bad9c3e181c30287650ca22eb49748ad9166a16ac9958219270a0f241ee83db2906173400a4bad9c3e181c30287650392194409d8f4d175a16ac604878d0f261d341df83bd00ee131c2be8cb31ad20f746474d69873248549c24cb39ad224b2604c095012e52540484bad8c0e18143b28b350f26160ca01804307020d0a393cbb31812400ca5646eb861e0e6416d815d002d084e18886ea839332cc30182130e4e0724886849d175a0f24a1481b3002e52825d6c1c9221a12742be849519ae2eb493147278276084c65990b90c062cd4393820d244d1c9e09d93790122023c393869104e2489a9bcc49d084a1a3c276910c9967084c9bc8ae915ce29ec56e8ae319662fc4abd53798426387ca209379166a4ba29bccb350c0e1814a018091125a0114046808f124e00842ab9378a93f47ec33754418b56563c4b98975184638043b58a9d15be2b946228ad8a76f160c2bf8157092201da9bcd1b5268d47ee23f857e9f57500c9bc4bb7827618e2109c13b0ca2084c5db860304da3acc9a9815d07ba335c8fd4bb78426180c759826d0ca204ec5db8fab10be05740d98cd7036647ee31c895b288208427d5cbb70426194409d86031d6609b44e58faa9ff35274a6c4fab96321a4434a86ef0afa3eac0d9830907313eae2d58017002a40ac7d588ea976f084c328813b176e180c1368eb310be18e40ae895b16323fe410883dd19ad3fe6153820d072e0c444a1485f802a217a5dbc2130c063acc13686510276180c3b5863912b61a443778bb707924e644ad801704220a9c6dc4eb38e2e47ea083c557020e159a2c0c01922ce46ca136c49b0e2a1a3a109c26d154219445328ae715ba26ec51882130b56160455f949f08b639fc3b5894d195243ac81f8cc90e0a14546e7818d03324eda2c0c5cd0ba24d4c1848e1f07b61814303893902be3acc960426d84da084c2d586510b022a7456c8abb0e061f7e3ef8c988b0316ac3b58955129a2cfc5d98ca90f361e7c6378703144226ac54c8ab714ba40fc22d8e7f0b02332264ec3b7193909b610985ab0ca204ec2e685d104da2b6499582190612387c97492c1191f0f6c00a426d84da183c28e876b12aa25344ab88b7176630a447f879b0f3e31bc7cb82c323621c0c4f489ab15b62a6452e85a10a5614cc2ad80cd148a012464385eb1ff109b6a21955b0ed5084e09d826d0426323ca4f8219061214ac29985650262049c19f42138ca2323ca578a9d15b22aec38182131a1952beaaf876b129a32a45d98955167e15fc23f94af144226ac54c8ab714ba31442db845b0b9239fc664903f0b0306643ae85150b0152be3b5894f0ffe17e4381866f0d5652baa5ac70f0ff952be3b5894d1766255459f8703196a34bc80186a91a1a1e6c15f8a15133e168c8ba4c8f9c3e18143038c8f29573884a4954578e06378a24bc4970121509e24b801884db1944a2b955f037a509ca558ad928b61c0c13654ab9eae25345d994eb1a1a1e643818f9ca8af15fc0ef9456a927500c2ab54578aae51362a781090acd509ea418cc31e9a3d5c4aa894d12b2308c59f8bb319521f94a269427146226ec4fc8add14ca527c5508ae9157e29ec84193b70b4e17e45c4821d15f6169466481910ffa1f2c66f54558c0a181c0219384a89b1e748d89003144227a44d58f3115b5323e0ef8c8f008951061538394a80718143038040a7ff32d456c53f5a9fe3f6a9f8c01902ba16229f5caa1219e2b8a6c0ca6115a2360453b53e9876229da164c2c904554f8e1ce8378a7ab45bc2ab52c78a022a428e2d4090c96402e22d8a989e131c4c5784e7588b631c62fc8648969b29545548aa7270229aa583cc9908b64b1a1b4ce7528e50d9e3de93e885930b3c16442d5877a2d320c3ca7715ca2a2c1d4958a8277061c00e841b083a0b5409d857e86574fc453c42d58f26161c87b8767070a) (ReplayFast.packedGroup 6 0xeac2dd85bd0b3a16844ec8a112a110ab69e185ab02d20ab49a5955f0b0615fc24a807702a205546bb88eeaabf0ab409d93c30cc216acab9822d0e56567caaf89b713ea2a7c5578a8d0be234dc3b5894f129a30bc58b829302da0bfc0fd87e71f8f408425c89250d7905b65578a9f0be234dc3b5894f185e2c5c1498955167e21f42198a8d145a27d44db86610e5615a42dd85bd02da166ca8e901682db1d8428791b7039e07448f387990e1e0dec1b987f702da3f1aacfc5830afe12543918532aabf557c3b5559ba2e2337aaafc59d13b228444cd955e9aef182c1368d77002d4d2e00f8609269535e64c989d11412557a6bbc71728bd2f2e304849d084a35e46bb42ad8b564f0c5e5813b2ae6160c15680c10a650ab66a382f500e20ab41e18208a5e7264c4e88a092b3d2f2e03893c30b562f2c9f285830afe45bc1704bcb8ed625345d98d472ae60bd403a81691796160c2bf815b09364bccacd4bcba8ea275c5e58bc0855b02340b085828413082413782acab4b182424e8962a78716ac9e186c9244d56865698b17953e2c5c55753c38b5605a4ace93c3166a160c2bf95a111dd568e24a8b9ca7874f0cab955a182ba126cacb53c38b56489c13893c30b56489c140959d166a00d444688cf128a16ec2de876b129e25544a694ed167e2eccacfc5a32a115676304849d04da3acc9f8559b8a0a4f229e1c60b04120c3c9e155978c163acc00b5595855a084c0f982091a6e249aac9cad90e0628a44d98ca70f36363c9ff438d871a2cd49ab87150e2e4e6442f53579df6250c3049356871b0f741ed885f09361c541c68692ab1b057c1888b3517f20e6480cc5d104ee005277dc60b061e3bea6bac3d12031232e0318b21119635d2ac3c70d08c2190a6bacaf70a0635d2abbc3dd07b6217aabacf0515ea4aaaab9c1690cb9559e4ae80deaabf253c4aa894d17e253b459f8bb32556376ca57555b860e3782aa8d3110d8a1e4aa82c0051509428600a90a0a76b132c3214edbaa0a3b6c9da5549918e140aa82c3930722055ca82554787920f3c53f83091db6489a823c0a1208d4aae35c92aaaa6303c408e496f8c1225baa57c5bb0b7a52baa92c21d0e1e479aa83c4b90c2d54161388076a9e325643f283b5242153b661786b7096a490aa63c03d00761922a52c6c5244e09c41de8b19042623bc305830f168609b475983970356005aa4fc3d10f39492624a84c6a053018c59088cb15ee140c25385ec9b2b109c6ca813aa033169c8ea4435886a1adc30b4f0b89a6473a653c79b12e21ffc5f889731c6e370c7858d0f16c212d4148817b09a2329c8e74e8b89ae14e4209846299671c3480c4b7b8ffe47ec5b04a3381e2048221dcd2f15ad07263818a8682d310ec5738169292a28cc30186cb039218e454781f316f629ea519c43b1d162a841168add0bf232cc57186f115ce27e44dd8a7b2a1e32ec4a7895512b230d459f87e51b762c7c22a8a33151e33947c782ff073a073c5cc924501662c8a519c43b15ce072434c8a329d1710ec6598ae315ba1bc45738a6505d63a2c34c92489d173a2c659c43b02d2194436a81c928e510ee0b48cb308761b2c9e24cb3a0522b646598a8b08762b7ca5b83cf1bea25cc4b8897512f2363443e8e010fca4ffc6978a77145227c44d982ff1b120e747df83730572075c12d8221153a2e6c8838459027d524e6fa8a7ea8ab253c4aa87ff1c024a44a10cad71eda1cd2814c43b296e32cc658892112e65324a2a90290b5652fc34c85f9293d45266118d8d1976502a814c43b1d174f140b44cc38bd21012659c43b02d207245fa83bf294926c649189748c43077c2bf443b82d21b540e48651292a10ec002899313a228245458a6714a229f45438f4d1eae1c0c2fc894f12aa25346198c35167e16ac2db85bd0b7632d475b93a515022bdc22784551c42524c3e68639060607cc3f380b3064510ee36a86030c7232cc3c641698c4210ec4d88ae71d1629ec5748cc30c062a3ca4a893f0d324de40b44e8b998650825f0c5a70b4a337a4d8cbe1153a3a2c301843b15be1be43108a8b15ca525453b94c713622aec22d902912e625c44738d8d17e221f464b864b0bfa08648a483c90682532e0788e90a98f0d146fa8b3b12e126c65f08a771d16180c3108a8b15ca10eca4a902912e22fc449f869926f2365c4d884952a92217ca1490c513d6276a814cbe108761884545902915bd3a2e5f0843b0c423a2aa32c0f31bc13a3e1d18e8ea2932a2c5728adf145226cc9b78a7721121984301893f2826538c25c869902de096434886950ff2126c4309148a5ef0404020503795c21be4a61879ca06317ec3214c2b9b66135c49a8d8d196920d6006883497c31dac310843b17c240c430183cf129a2ecc3ce8c2b05fe41aa59dcc3517e224fc59d8b76a063180c3b58a890df225345d9879b0b561d9c185830d1a8e235270ec7ed206d30ae4a68bb30f3a41ac818894f17e2308c1d4893f0d3238725f0c62108762f8461592f7069629e297bc62108762f843b594b7079e5192615d4b725ed2f865468a7d15122a1c3b58bab188910ee3108c2b08762ba454786510d86180ca4a8a7b05fe0ea431c8ae714ca29ec1a781f317c1521e0aa858288771884328843b290d387643f897306e61e7412c8e1c8877188461586c30ca2525421d50e18336))))) (q (q (q (ReplayFast.packedGroup 6 0x351c2c1857f092a077c94b874329ce35dc4a180c50aad061e0b4816d2ae6061c3b5894f10fa16aca528a8514e253148774ca7873a0d2c1fe41878b56061c362813b0b0615fc3c98d470f1a14cc24a87430e46539c1de940e830f1b1409d8ca7030d367654082ff14d9146e2db8a92830f1dac4a78c2f18ce17c44a68bb312aa2cfc45b85ab030e146c3ce864323ce436c6f79547057e29b469b8bc70406408a653c5ab194e160c29585330ab63462653c5ab0be21dac4aa8b3f298e253c6178c67129a2ecc45b851b030e1e7432191e7033a0afcaa384d71b39061e2d5876b0a3617c40c38955167e531c4a78c2f18ce22dc43e879909b61c3c2de8ca71b3b10cc69b8cd5213e4ab2653c583027a29fc6c48a6a8a3716ac2f8818712aa2cfca63894f10fa25345068a7d0b7616f453482ff0fce43bc3cc83d50c861f6c4578e8a841304f46c441878d8a567491383bd05ea09c410495950426251a0b6c1690ad205b40c3851b15a2564c5724b17932e283454c87030f36329ca40451b830e05b40b4906102d2146c7bb8c4d0f361e7c63787030e1e28844f489ab0ed6253c5f8955f0d7235bc14887888a3743f46ce418782da05a476b89b313e228a45688a9d15ca17c489091971516061c55d845b1e2e25cc4b88e3711ce36345f8887d162e493487685431b7a168c3878b2114ee2bdc0c99412830f3b5c8cb8a8b153a05b4572816915a217c48908a2913e226cc0c3851d0cc215a429b8f1712e625c471b8bf110fa2c5c9268dbd0b461fe43ec886114ee20bc17f941329c6219405d81490a3601fc0058264979f0c2c5e74b17985e2fc49268b16a32f3b5c54e816d15ca05a456885f1224228a44f889b3232e25cc4b88e3711ce36345f88d95249a52b49168abb21da332481f8a770e1e14542d191710fea337c3e887fd039a06244a18bad0bbe2cd2916ced702d22b442f8919712e6363471b8d95295a48b4ac689432b4e40a2916ced7245a1c5438b885f03664e62916c3c92ae605a476b8ae5232e25c45f88ad10be225cc6c68e371b2a52b4a18894302be2cd492e928317f2528424a850505e64f240378a76a32f3b5c0c3816d02d21e6c3cf86ef079240a40af8311166a56342ef8bad284a06c4229919aa0533bec9ab8943184e12748cb4faf87920d0276bc16d02d23ebc3b5894d17661e7ca6281691f5e2b4c0b68a970ed625345d9879f07921e6c38786ef129e2fc44f28a1d134e31bc6548c3514e240a455a8cc92abe1d841d8834b1dae2bea814cefb2b1a48b44774faf989a40a40b6876b12ae23fc7cb8955167e253c5f88c2f0f3e1984a6185f118ce531c63794ed251a3ebc8b883d325e54a3678b8a66a05331340c3816d205217c43b5894f12aa30bc59f8d95295a4a32ad3ccd70e7e52d60ae8d76a863182c13c8b65061e3c74348849b00e21a649138b710ba207cc0699430a51b1e6c3cf86ef07923bec4a2815f06222cd4ac691910726177c5d681b1251a0f1a814d029030e05b40b4876b129e25544ab8b3f11fe5094ad4879b0dde1e7c1e48bf11f2e30bc77d82c30be2319ca638c6f2b4e0f24a5a8a6d02be0c449418e7f23221254078928d00ed48b6304849d1a8e48b4a1155a98f3e0f24ac6879b0dde2fc47cb8c2f1df60b0c2f88c67298e31bca5a95a7a2e2557e85583d30ff952d648094ad893a465c5e550db8146027486d8a14a84b04ec8039197184d40a654f816d0e5629a43b5894f129a2fc4a768bb322e2168c4cb8a0d13aa31bc3cd870f0ed625448144187830e510a9b6cf171515439611380d09f5f0bfc1d4894f129a2fc461a887d29da2ecc6de879f21ca3ebc42d817902de0c940fd953882eb05d49b64cb98632149a620cf6915092c5e6de8c40871b3c5c53f418782d2061c54f8aaf15a62c5c2f88d37052628b44db86610e5609d62cd86bd1252167c3fc418782d24fcc0b685f1224644843b5894f12aa25344ab8c2f17e253b45d988ff0f3e2cfc3cd82c31f2e319ca6385a3255647520b6c1690ad205b44f88a2915a22a7457285f104ea2b64351870314ee0e345458187127e10c4214896512ce257c6c6892317664ffc337879d09ae52b4244438d95b22bd438185f1153a28a44f889b306ca32e4489897127fe34bc3ce84d7057e067404287fd10c20e3257acd6115ea45c21c6c6a323164bf433883b91242337c71b924c84eb05b457285ab2ae629dc1c68a8b05fe50942c18d470afe04f424a849b00ee05440aa885f12861c5c1798275293235dc1e486992289509614085bb14ee2a2c17f8a2913e226cc2d585a10b0631046bc813d284a25c21c6c5ab244e1b241c64d798b7616f42d18c4119be52d43ce416d82d255cc116856902da3ddc6bc8a1d13ca3d7454b955f159935e60b681691eee55cc11685691af227d45168adb153e43f4aafc76b2787253c4aa894d0ffe2cfc5d98d2f196a400c15f84d7178e11540ce8801117e2e6c67e81d7044135e60b6876b129a2ecc4aa8b3f129e2fc465c8a2113d226aca768ddb14e645c4a574cb98b561c0c5bd4b1799722c5a156c091094105b62d58169055a309c0b68d792ad905b61568c270d324f0c2d581692ae608b40b68d798b0615fc0bf83aba00e14ca0b6c1670ed6253c6178bf102da2c5c49f947482db1dac4a78c2f240225345d98955167e2fc40b68d790f12) (ReplayFast.packedGroup 6 0x1dac4a78ae90be21f044a68ca912aa2cfc61a8bf113f226ec5188a7b2a1e0ec48b890b7157e34c4664903f248e1454a6b50b78762343c56e85cd0ba24d4c179871704ee01bc821c75720861a4a84bc4cf2769418666f9021272a2c6a658c08702d22b542f8906119622a3c1cd8ae714f6543c17f876d1732253c0668c2f186a36549788533151e29eca87876d129e30d467289f9137628c4558859b070532c66589061077e0ef496f8087166a24e498881690b0615fc74183870702057432e848d0e861d3ca4c9352a0c332c480ac7910e921e4a6dec433154132c6043816915aa32c44b28dbd202a0f0a817c21917294056574839b1a1e2b7491386c92b3a2cd42c194b512713f1e0ae83dd073136f66588965112621fc0438ae902d22b5457389bb146236f454783a32416343c35b86b91f8e14742c1813d0b46337c3fa8b2110b220444348a7b2a1e40ec17f8b9926d642dca9c4fc7810e4fba745c007060a0744aa04e5b86f20f340a44dbd810e36f40b48087196225945748f150f1205ec1d98add06ca248456a85f115ce26ec518857f08fe2d8433b8d6f0b421c1c0e892069b7b2cd46a3893904f20c3c5a183970356055c6138d769963021c6588ae69a370c3c1cb4c418706186a5f1c16d12252f2e16883928a470bfc3f3438d88fe161213ac791030f4a5c3c68b691cb606049ce416d985e30d429188a0810f05a40b681871eee021c54e8ad90e0609d41c685ab1aca25cc4bc8d8d0fca325c55d85d1173a2a2c5e5813b27421d246d28e530f212f2e295855b1492445c53b4b9d80ca1d2409d87930a5614cc1df855b01d61d166c3845386221d9a1c6c16d04ea061c043957302d2160c2bf8e83200e077c3a4853302fe0e349ea94dc871b160c29980c10f2614ac2bf815d077a4c441c08d19276e123409381311286217c111834084eb061c0438ad90e0655cc54e816915a228a44f889b31eee08b42b48aad086609d42d58d65265644844b989711c6e36343ff8d1716e63c1c9ff81cf0d4e11541c6874515150e3651489b306ca167c66f8859117a0e3213ac1692ae6061c0438a9d15a22ab42198ad9145227c44d98f77045a09d4545845312e625c471b8d8d1a2e2dcc78393ff1a5e073c35384550e8b0e0c10291b71076425c4504453a02a2a2a13ac1692ae6061c0438a9d15a22ab42198ad90e0628a44d98f7706ca09d46b2932b12e625c471b87ff1a2e3c1c353857f08fe167c947867884eb2ab454e8ad108662b643818a2913e226cc7bb945b0b7616f42bf847f03be29dc13a900327da25cc4b882031b1a1ffc697867920460ae457b427587920c2497685670a9d021e0b4818702da09d42d59061299e16ac7bb87850e56114c032874902761e4c299839b26220334252876b129a2ecc3a2876b12ae23fc7cb894d1766255459f894f186a30bc6b28c67298e29cc1a59155005e31fc181879f0f3631bc1e983d1010e2bdc817924288a73ddc3b5872b0b5625345d98745129e30bc3c28d6518ce114a3a2cd65153109d60c3816904ea1d14566876b129a2ecca6290028e8b0d943b58acd152e3d7450e8f770ad2253c4aa894d0ffe2cfc5d98d2f196a359480182bf09ae11545e3885b117e15fc67e847f23160a24337438385fe07ec68d88a084eb061c1c181692ae605b47bb822d0ad21d1413a8703173a160ca2c8e830a661dac3a4817f281e25544a689590f2645bc95d8b3f17661f941cd94c71a5e359410c93c30682027c050834508092e762b4876b0e0625544a688b7167e2ecca638b9d1ac909d63a28187070605a40b682750b0651642bf85330ed6077c0bf940f129a45bc5d98be329a91d160c38a9907065574a0a438382da55cc0c38b350706160c2bf8e8302ba1d243a1874f0f260ef4988838707021dac9db848d129a2ecc6b2892d2932005a13acf770f0a1cac51089ab155234dc3b5894f185e09d21c1c16d02d255cc0c38b351eee08b42b483830b0615fc0ab90070a5614cc075876b0ab625544a6851b0e4e22dc59f879921b6531c6f793c3156d0e0e116872b0ad20e0c3b58955116e2cfca6387450e062e769e18a110866427a3a2c94f185e319c3c2845394422aa469b827599aa0a4c13a4383932e275454c87030ed6253c4aa894d0afe30bc3ff8b3f08fe19bc3538bb307050e368c58cfc8707283454c8a91200632d469785b70b7616f468b82bf0fb61ff466f88af08c63a2c216951c830f05b43c2872b02d21984362813b030e0e0c5688a9d0be20e34545874512e625c44bc8d8d10fa1f9453b8b9d155a1e4c657878d0a660f3c6c48743030a04f403b8bcb222e2f044a18a492a220c342294b9d9c6e10cc5b98617052627c44d982ff03f63f1c4324745a6da0e36362813b21de55421c1c18702da55cc0b4838318821b1409d955100e601d424a924925062e743a288ef0c124ec21c1c6c5027617c41c187930f1a14cc3a68743030a1dac4aa894d167e2ecc5e5924900ee0a7434887650f3e0f24a8b438387061dac4a68bb31b7a0e321c1c76b129a2ecc362813b0f361e7c37783c907063b6c877c495098e1d343c643838eca1a441c187929daf0c6446c4dbd8ed625345d9879f0f361c3c637895711fe17c44aa8b3f298e253c6178c671e2e29f466a8d3705263e5c53f859b0b3e47520c3c187278e061c0b685ab0d8a)) (q (ReplayFast.packedGroup 6 0xfb46a9869916d2185c66a8167096a29ac2d48d61215d061e3b5895711fe3e5c4a78aa3133e2774536859b030d56765408a7d28023322acac6ef0e36005c00a8019268e249c6f788eeaa2f021ca4095172675564e54b8c97156955ce5518def1521545e3d7873f1aa54ec68869572a6773754a408f77010e4cec3b5894f12aa25346178bf1167e32a4a6b8adb2a2e173c9d88099221a1c6ca4b8ed4aae71ebc04c871b2aa30f9c76a533b9baa3ddc99d80872902547455e876b129e25643f28955167e2b6c5468a2d13ea26dc54f845b192e192438287072a8f29e48b2cc3505fe0d2c1ce904d1142491c8b2533baa8e16ac04394812a3a37543b5894f17e24ceaaa3c0870afe401ca4c551d8b9e4ec4886809929bb1c6c2c094978b9e33c60d781ab19e1520604394dd0b9e16ac6ea87bb1eee1dac4a78bf1292e2b6c55e8a8d15a628b44fa89b7186a30bc53c82ff06960e746728d6111420c840fd85130a2a05e43e894810d4a1fd2a4bc08729ba173c2d58dd50f764cee3b5894f12aa25344ab8959284a30d459f8ca911fe1f943c384b91f2e4ceca4b89a713ca2a1455a8a71159a0d2c82685a321da1aac59087050e0e2bdaa4bc6a30d7229cc4f489ab150e2adc6648ce5215640fca4b5517a9d62abc2848b8915a6345c51689f5136e2a7cad094d908b6325c21986a70b721924160951d1609537604387bb0e9204ec6ea8f770ed6253c6178bf12932535c4db89f5145a2b4c5468a7915b62abc68b8187153d535ea3a93f324161a8caab54b5951a29e4a56c39d0696529617f9154a933160c299940f035602627a0c01713ad37567a08c272932055c04387130d921b1434c92271602161c2ea8747093a52846ea8ed4a9430f8477d808ea9333d046138167010e1c4c3a493b10d8a1a643d785ab29031dac4a7894d12ae30bc61a8ca911fe3e5ca1289b713ea2b4c5468a9f14f2536455e85f11ade490c1a582ff25e2144c28a81fb08622c52a12c94f17e2482c4a78bf115f6299a9b3d459266350942c14f419e82021c3899331276209d49b381a70f5e16ac2ea87471aee1dac49388cf120200d4477888d129225144a7894d06960ec401885f1185e30d4654831f17324bc4926903f03f605e485d8b14a6cf021c9989367034e17546bb85d30b56410c38993b10cba14143b58757129e25344ab82f317e230d465488ff1daa3e5ca4c5367810e4f24998cf410276021c38987bb0e9a4d9c1e1865d290216ac2e985d50b9e1eac6bb876b129e25344ab8bf1186a32a447f8f97034e492412194991da9090e047824300ee039c29942438e9e4cc41358242a9330054969902b268e249c01a88ef111a0d2c5bb903f199245c4855949783f6145458d5481a6ce1d347a0813b010e51463898d470b064924a18533184d64cc2a18d4e7284b503c2995367810e1eec6ee85ab0baa173c6bb876b129e25544a6895717e230d459f8ca911fe3e5c3a381a7124e240401a88ef111a25244a2845b19920d2c1d8803122e217c481f86490a2a0c7c0e794d69bbb0f7c6ee52d1a792174c282504380e601d49684f41810e354c043871326ce3d0432e93c90ba617546bb81a728fa0054179875720861414135807325a14f2638987aea6cf3d0404387bb0ed6253c4a6895717e230d465488ff22464f2404c85ab0baa173c7cb8d7729d640fc73f803907da069ca3e80ad27da51d49f983a30f121ae42ce8a6b06962ddc9b390aaa7db3a7c55741a78c1212740d353c9810e4f241f38d76a793021c3d587bb07ca4fb27a0c0871aa6021c3898f410ed6253465487b10e260f841f18d7727913d06389943129023bec7a08157284a09dc04c85d30baa1d1c00c9450a9030f841f187ab1aee56745d6947c9c6b057c71a8212a8631c4c5e0827116321a44349849b27aa0f841f19452a84b1a443b28398a82b021c9ffc3df01314fb66a3809928fa4adca4b53d59c6202629e3c01500324f1a9e4c3e327621ebc88685ab296600549e3d347128e3a7c49353c38f624434a0f53b18b9e1eba968d2d100ed4e562ea8582a6db055c6294f4182761c4c03b849524923d043a687b0a6af0f8ca17801925e700544a3410382060102968c49525a14ab659f8e010dfa479c1598736a51f1abc9478cde92a7254c58d528f805e0c8c81086150a4d497606a899ca45b537c29948999132400a903d2eb0b3e26728eac5f123a91e863d08790a3ab2dc44ce86169ed714247b551b78a5e46dc29547ef8fde229a8dbcd192741391634d958f265630144b9821905ba38dc722824c9ed73de47b551979a1a2a8a893c15f012142de24a9310a02b2c0c3c94cb1a24e25ca5cec963244d05a613c81f0810f021c0b48656882b2ae41f58abc830f30bc5b982030705021e0438aa1216e32c42d5816915ce105480a839b030e1d243a6813b0ed625346548a7b2a1e45543b082ff19922a3c55f931124922e7220ac0872ae62a84116816915aa17c457389f9137628c455884331a6e1dac4a78955185e22dc66a859f0b360a4c66f87f50fda29ec0fd902111b2035406c8414a16f021cab98aa102d22b5457485f115ce1dac4a78c2f249a25643f28bf1045a26ec51893ef0a3a42dc54785a30746482c35c87f5164220444348a7b2a1e0bfc9b588a1173243be05980dea16f021c0b48ad5196216acab98aa115ce) (ReplayFast.packedGroup 6 0x2e7c55e8ed5153e3a441f393772a352e7ea4a80870e3a1c7c0c3865f23a6041c236896f0c06198c5cf86390416478e92d808c973f3cac33e81510b09041e0438581292e351c2348107173d474eacf91c9841e41027a0c47f12c53c4e30182428cb3517ca95808e84f7180c04b849b0cb21a5c13d81ed0ecd258e2fc8f128cb3126c4b142119e564f220d0c1a1030e196411680871e822b84569876b129e255461787ff1c023944377903d20862b4c2f88b3f0dde479c570856909921c74a168adb28224ab4920866f044208448e750438f660b64aa84fa7830e39440434f418342021c3d987af05b23d043b5894f1f4e40a638e8ff9a6ca0f9c3314fa797e2535a7a0c08703421ecc4e7d2b726cd06960d281af0271202696983ef2415198e00a8f4087df005400b91c911dd084642588c483431f1c0c3c087030e06841f791af15ca198c10893ce8cc7021c9ff83ef830e021c8d781870342021c1f78e730e365254331874f84d61ec2331cae50f561d3c3a48a9d0b9e2aec22d8e730e3616ac54586510ad2273c56c85f90cc6086432489131232246c59f887d113e332481f85a10ec214541d18a2913e226cca2285a30d56337c4148b1b04c23a2c404466385b6272c3b286050c0e4e121f7c1a1010e0fbc5a3866287df06841f794429ceb1eec13a46638cc602641f3885e8cc70f9404c43ef810e061ca4a94988343061c04381a107de16ac2e985d50b9e08443b5894d195239d433195a89ceb1b0c8149597278d084604385cf0baa174c3289495139e198c73a82110db214ac7d385329ceb021c3b291d28cc7021c8d7874924c608421f7d41503410fb659a808c84db180c13641a1830e021c8d780870342061c2e785ab0ca252541f68e750ed625346548ff91f3a53ac7a683ef0cc53e7630187130d86410c96891e29ceb173c2ea85d30b56273caa385cf139e174c2ea876b1e9a50943c38e7507ca4a84a5292d2939f180c38986c3139d0fb604381a1030e173c2ea85d30b561944a4a87490e8650c4aa395b1224653ac73f83ed0cc71dac4a68ca9129e448ca758e7f007256744aa88b7267625643f28b3f1f3a5094ad68663242a3a7c383870522ca29aaaa3c9b713ea28b45468adb14c62a7c76a8abd0bf20abc22d83550ee6253c4aa894d12b22cfc87587e50c921c14aa355b1810e06840c385cf292a19443a487430f5650c473ac76b12aa2cfc7a694250f0e14cc2958565024e04c41a0833d04320bf48aa8a7314d239d453654318c06273a0d0c187010e06848d7c6d51aa506860439431013105f60d0817d235d56b63b58955167e3264aac5431810e061ca1894952a3a1dac4aa8b3f2b5a0f9c1f2910d0f5e4d1c00a801700321bbc4968c99124d56be81583a925a556b638986c3279150c60c38651292a021c3a4874328621dac4a7895512b230d459f87e5279256b44db89f5145a2a3456d8aaf14c617e49d283e707ca3b542648a791fe70d547f9904d20a156b61e494310ed6253ca3a93b928a321f483d9412a863061ca4a93d58b0614cc0d5940ea793180ca1482438d22283c31c4187810e090c9818187010e090c9e48e7320520abc2e785ab1ec72b945688ad90d4629dc9f48afb2b16259471b88e71b1a46247b18a60a05340a43a48e7aa05309dc38d83e11d664f5434947479ce61c6c1f0874720514f2604393ff04852e7624d8b9c8487061c0438243279202649b98e72a793061c04382430f7609aa97ac7bb2791090e0c38ae5279e061c043824304d6026473992498e361ec2135c3e707ca443442f42438486061c5728ad115160e8c68789651c6e36344738d3f0d46021c3a1826b1d4a02642d58e73055e19747b1cabb13e226cc1168a9d08b610a46648c5b0a2a4904591426b8486061c5728ad115160e8c687895f10f6021c3d583c915ca2a2c1d192f50b05090e0c3808715b21c4c12193c904d61ec23a6c3a317e221f490583730d323d8a135c187010e0f947394243810e061c56c871315a21d2492489130e9a17542e787ab1ce635dc32e8abb0e9e1d2454e845b18b6086416d826b2696090a3a6c18715b21d24043813b0e9a5142924c74902761d343898a8b186a069c92494310baa1eac7398d77048629844c28a7684871d343a4813b24920f0c1215431834e04ec38994310b0556ae1e492f4ab530c248e95517869e270a99dd0db1419474e1ef933325c5375600b801911dd061e043933b2a2e56a42d5951d030e375498191d2ab53021c9ff8186aa2f1974043933b2a3a09d40c38dd50ed6255459f95a90ba61754aca83df2a2d56a6043933b04ea54743b58955167e061c6ea95ab2b5a2b4c54f95a9157956b64aa8b3f010e4ceca8e81871baa3ddcad68a97156a569c64b55ad929e021cad38b7aab571dac4aa8b3f159a2a6455b95a99bde569e3779336a7db569c54b51d38ed62534654894f17e23e7489194eb2b4e4fb48e986a308662bec535533b810e4cec3d585cf0baa174c3dd8743030e3754043865d2a2f0c2479b86ed23220e4c1cc9167078e0b3c2c380732602520600e84a0a677021c3a19337030f021ca40933b04ea1dac4a68ca91baa3ddc2b4951d2a2e16ac794959d2b42061cad3caa71d3e2ad20c3c76b129a32a4ace81872b432a445498a69215f142429141878ed6255c47f8f97129e30bc3c281871cfe))) (q (q (ReplayFast.packedGroup 6 0x1cfc32d84d915022a4c905850112ca259c71b8e011b2a311439a8ab70dde1ebc3db877507ca0f9c2989347281e2fda26cc35d0d5a099453e850109b237146f744d98dde1bc43d787b7150e1dd41f283e725a6516424d8e4c84cb1ab42f8822d241625944b3895f1c6e3634956887b24023054a638ea105fe07ec10188650a2614543e887cd10ba211411086490c8a2c7c22d84d904ca283440083cd29c53a864b28e37182a07cc4b38e011b1a38cc35685f114d21404699845b08f60b7432480471d4144de74d873f15721cfc56785f11536041cabf91371bde244c6178d950b0614ac299855f1a3144de37787af0eea51642954e9b8e7e3a6c5708ad3153e2ba455e90c788b64a2274dc73f1d362b3c54b8ad5156a4f84aed8d0d259644dc4b94e9b820e55fc39f941d0be20e8c3e18fa5218e1ab41f5920b137627e45188a7b157e2a84526896512d225ac17f8e9b038a0d248b4887310ca23fc3f2921f209a07ec9759254a18f29d457183cf0f8650ac7d28979148e1f941a490c6aaff55fc083873f2baa5546aa8810694172aac5058a7eabab196c1ae94f31d474fcc9de859d1d4629faabfc73f2baa303e9f7957f181e0fac9f955d59a8e1cfcaea95e11c43351c2bf876703be182c2ab8e2100815786a7987498e9206f2aefd53315c5577657086f915d1576e56786f915a957665468aaf15d2575e5258a79298618faaeac30b061a112aae9d4b70de22b72ae7caa92b9e2a42ae8c017288d3a3eabf95590de21a74ae88a7d1d1e294aae8c59d2b9f503455151a1a342190a756cead156e1d7496455cd8df24992ae5cd8d11ce2a8c2db90ecaaa34ec43ba94978f6604ac3d794971ec20b642c054f395a62abc4dfcabd0be22b8451689f5136e2a7c2198f25144e16d42dc88b3116230bc5ba8b730c2e37bc14989be9bab00546ea4ea395562a4428086ad08b6482c4b289671c6e38cc6c68e01182a11ec62d8d3303e6011c75152618e3a4b4a3a4d3f329e60fac930473f8e7e041c46f865528e61d240838a8d0e7e237c32a80048e931cfc08388df0caa193caa886212a0a195432785f1000a264c5048a8114a2274453e95cb08b616dcaba8a6722f60d1c3a48a39239645a44828f310b460f4c65947498abe3e943a495c9827614aa6c5ca5714da0d1c17f8d8aab8f07840214cad88b632b2aa8c1070e7e237c32a9478962f45a44b2473f8e7e041c32a94170e7e041c32a8b1728e518863109176962f041c32a873f2b9215a4083864f0caa1cfcaa895051eee571c58b86a30e064994ae54b178a362c5aae5ca811d573aac64b55c7a2ee113cae395c9800a2a1aae3c6a30e06397cad9c42724b15546083873f0caa505c083864f0e7e16745578a7f15522a9c5588fa70d464992a18c2fd11414ec6310854e9f633ec455f51d395321c0c55050419eba2b527d3caa90e062ac239fc1070f7a1ecc3d7873f02764f5408387bd0f5e1c6c377910d2a3a1ecc32793b107ce507c9b29347002a249c477892d128e116c351923e82571ebc09587b29c9b56cc2984107830e410408391d31f4d04ae96e8f22820f041c8208ad9286252540c38adf2b8e2a74726939726622ab470792dd0e4a38a4166812a9c1f140437885f9145227c44d98abb1932116c2848d8d1bc624d42dc85b50e7654ec7074e4d820e021c0c3904115be50c454e850115b21bc47269551157632644898d8d10fa24d439a86990b061e4c09e839b1ec9571e0c3865e9fd72aec28486f10bf228a44f889b305fe0d1c8e48c1b2b7e1f9c1e68461126a21bc3fe8cc720923fac34f8cdea3930bfc7df87e50ec54106a189495030e41048e4865ea08350c4a4a8107010e3e9c38e871f10be351c2c1857f02b6054424a894300ee083482048818d3617c417f88810a46306c1e583cd120a118457b8d612045571640f8d24a3c7351c8f155c396ea223a440c2ff0ec6218c44089231b12258c1c6c13d071957064b18737123b247449855bfa0962aea74dc2e30dfa3a6a08dd40515ae046c53a55bd9512331c52855b3a81e1622083c187020e197aa83cce514e5515652e85f914aa295c8578a4e8c5b29fc5338d251471041e0438107030e541ca1894952b664e5c99886ef1d06160c2bf87a908fe13a43928e29059a04ac79b876b2a961e4c34c94548257021c2bf81df0b060b84a53916f0ace04b40958181049a18b43c955bb97ea1e4c31c95b9854e0f02adbce25071601cc25055b3810e160c0c3950728625544ad955b5838a2912ad9c13d22931edc1e4876b22922554931887f167e3624a055551810e55442bf82e11d4a565c0878335284e2d2402055b1a48a4592ad6caab14ea3494523559f9d0e1e4aacbc3e50f6d5546a4b8ea49c8f29c48518e4714e9541e0c395070cbd551e86f8583054e54ae0c08076aa3740ac67292d2aa0f041ca1894952393472486f94a5878206042c14b7987fa0ffc158818b16f15266227896ea863061c32b5415896a541a9ffc5f114e14f1e1ce8a74a5a313b427484250121498e5448a7d150246d45434ee78e3a3b9a7a0d57f2ab215fc34e8f40a4b703142c152159e464d0a083cfa7030e041c8e9d1d31e464d0c04351d3a5ba3e9a5cfc6030ece351c9bb41a185362c62083c087034252540c3865f23a61dac4a68ca912aa2cfc7d3871f0e3a1bbc083846d12de) (ReplayFast.packedGroup 6 0xbfc28481c5069218fc66283cd079621bc43b8c35195223fc4488cf3080a2bdc1749022aa7b2d6c3de8719208520d641a94750ad21674887c3a315462ac453583cf0b6e168c2d0910f18a23d1c144897110fa538aa85c6030d864b563198635290a083c10592d4906b167441a48b59c7a22d2a4cce410f7a3dc42b148b585d24e4241acaa3008e041c41a8f710f7a2aacae7860315224b1c535845b14fe351c59788b512ca2bec34c8633291b5214968d50b141e1a5245ac1f305fe0e8c4398e3316ee0c9423a8347019a109c52a863304163cac4a38101061a0554065483595462a4422d8a7f0746041c41a8a3d0ac62aac3c192c706ba2954a978049116a224a82ec3610efd40d65518ab114d628f41e78ff9a22e3f446284d799af2180c6a3876706163d0618689469af30e8ca46896712463d0264ad397256e1eda4dfc76703ca18d241ac7bd0f662d6c38c871b1ff100461a680108dff1854192438d9b1a45a462d81f30dfd011e1c68835155e011c33dca790c8f2b845469035073a0bfc1a281c501b20c8461a835d112219ec5314047906a2b4c5578c95071a041c3c181e9008e292a0f4c55d137d011e5468a79073a0bfc5698ae10be22abc083863f01b207141a483c906421edc43a8877186a1bbc59f8c2911223494091840501e2011c16e82eb067a0d04531876503d20c3410c822720ba4b444ed864729321c9241ac38d106a282e2ce8aa706ba282a41ac59d2a7a14dc1c6856914fe266c4ec8aa714d62aac1d186ad0be22bf417f8d7912ca28f471b887310ca0d248b68c150c2e103441a553d871a1674751caa71d46282a1c6cc950f7a44345ad9043192a1ef43d98b5b0dde237c1c694d699e333c42c04b6187ce4d1a1c6c3c90b3a257c43d8967124629fc5358b61071a36225b0caa716c22aa2825d04b12e535e60838c58992b35e464a9145951a2abc57494c314f2505c31f8361149535e6a9e8107192a2a345578ae9298629e431f8c59149532560de859d14fe266c50889d9154e29ac17f83cf0b0604f464a914510fa1adc35c89711af23c5aa9ed53d151a2abc5698ae9157a4f9453c85f12aa314247bccf171ef225c2a9ec56928ea53ac9f9859d0b46168455885b707463d1c35c910f9336284466f8829156253ac2db8f1712e221f44b988e7079e53ac891952708b61d848878542a9ff378429e4e3b95d2530c71d427ba7ca5362083c10704f6146c14b87750a5e160c295817f02762c0cab0541b95022a8c31f8a3ea6fb293c5368a69138e116c28080492341146e9be851aa80f1f9488a537d820e09ec3dc8e82a6932ad45368a5727022ada99aca710d3629ca965ccc7149d2fdea038aaa973f1ecc1f382d907922e7c38e92a126ca507c00a91f30c7e251a28dc27b020e146c5fb8b098c9e194caef94730df200145408a5114fa116c2db850116114a2687589310e75495653d8aa114ca3824526513795562b3c2f892548a37041c13d8bf70a35429e5428a7115aa2a9c5218f6b879e18fa750ca7d188329a4aae863f1475307e53f8a6b214e44646fa451b9d4244dc2f880a9151e29ec55f8aa115620bfc2198501275902a62f886f924c2307c7b5851b0d621abc219850101522a044cf8a1513ba37d44b989711c6e310260fca6d183e29a27b5d2610be24a0428dca7d1526146c7b5526195464b2cab95137820e44dc32a8aab159e29d42f88a8905fe041c13d8bf724ab2ae49ef93d7266944de083827b0cb640a63df8e829ecf294c6a08a689d432a5c56a94c5154e2ad42848cac983f16dc7924bf7a7622e0e3ba8e8292232aa47428ab68e7f1a6c5c144d994ea29a4a05891114e509ee08384d9292a09ec39f8bf72aa2194c60f8a8d153e298c55e8a7908b60e746e28e9b8abe14aa60fc10709b2525413d873f17ee194c7478c1f1d362a2452894a3150d3a6eaa88107183e0ea474d8ea114a6295c52e8dcb9b963bd2750c1071ece0f2475087b29ecf51444488fbe9d372ae454d8ad71d363a863ba852a9d371ecc3d783c90dde51444898c98983f29d48518c1e9d1f180c6a3876726ee4cc2726ca5727062ada60fca67149e4d24539427b8e7e2fdcaa8827b151a2b845578a9f157a29e417f850908b6307c6cccc1b15b5307e39f810709b22fdcaa8827b153e194c5318abd08b629e4546839d1b8a366460f4dc595c20bac525937d17cb2f944ae4c1f8f5e1c748214b9f8f661ebc7a883e724c109ee39f810709b2194c5fb95511d1e041c26c8bf7183e1ddc13d871f0f521c745cf955484f71edc13d83e51ff1366608387750ca60d7c6cc871f0f521c747b381052aa93666083835f0ca631943db827b07ca0f9c8b3801501d9307e3d987af1ea240a25fbc107183e18845fb4c1f820e1364329941b28e6180c6a3953d0ecd2fde0838d9909b1273ea7f847a89b3041cabf862109b22a7c39f8ae12afe140455e8a8d14f20bfc56985f1073a273c6f78913123236346178c35171a24d46ca8a270e6a185460f8324939f55fc4e78e9a89b355fc74d873f226e136454b8ab508b6196c11689cf17ee325c2f78f770ece0c2c1868d4711dd2fde2808a85143a27944d38913123236345f88b8d11fe24d42d1908908ea11ec39d860116424e441719367243e062457b49cf8dde273c3db483583f620d226cd1370d5a17c4083957f1d36)) (q (ReplayFast.packedGroup 6 0x473e25491cea4530e14aa550bf883642fa911cb2119be2bdc10f8b1aa437180421c45e985160a4c3f185e90e7947ee1e681bf244544de3b5834b05fe0e745cc894d0a42148a786d2f123aa07ec357905119be1bec7868b1aa1ab027c0508404a13318ec31b8bf50c0a181ca43892ca0f71b2c838504b997625643f28955167e253c1a5839d13b228444cd8aa91d2a36ec58f84612b6140a60df85e929fd087e37e821f0c89122e1ce8509091621d44378c3516622cfc654889123aa2e242cd904d0d62337c3fe8f738dfa4914322448b873a0bfc28483211c96080c0fd925d0b360e7466f8b21117a2c6c22f8f731126413424589190c92190c922880b8df62bda245c89f101614f42da848a9ee7117c4738d8d10622e242454881808e2ab453b8abb15b222042b48047188229dc7b9834714c20bfc5568ad90bf256fc490887f073a2b7c8259029041e52943c948818a122b7c51489f1136622045684f73808e2ab455d850914ee0bfc56c85f90a4621bc48295bf124221fc56f839d0ad2310419090491c9603540f98f732052412e34c91fb12c540a602381070c76160cad594f49ee72b7c51489f115a21a6c8ea495381aa14242cd92f103f649740318cdf118a254a671c18b029132561e89228988326cc4f88aad157629dc573945b0a120bfc1ce83cf1e2e25cc4b888e710ca21f474285fb0bfa3d942cf90d521323dca60fcb4725420ce25e1c04704d71eec13583388707145465d894f186a33944ac87e5185e0e7417f834b20764bc40fd8d27101a219cacc80de84db1b0c1364369816254e213fc2ff0b3a0e749098ae4808f041c023902904fe0da464a93b11eb615748538ce3193e0e0c53f8a7d0df217c494086990afe160c3c982e1a8960b821c1d029008e09fc0838c9506d24ec42ae8ce3193e3d6c85385370df2307c62083cf0df217c494086b10a021e745e1838312ea25dc4e68a05146e380447f81c50e7617b485982e320464af21c1c6f90be24a0435786b108661e745e1897312e238dc7198b73213e3e641c14e2194d2445c51d4ce3992a09fc1b48d4719c638821b4d029008e09fc64a8369020e3d6c8258fcfaa7a02a455393e11f9e2a5a825d13714e93d6e30186cb0c66523431a4c9f97ee2a221b4cc95008e09fc083947306d2180c36592d486d332548148ae304fe51ccabf8aa10a022afc22d836121062ac456a85f1086637f47ad88b11a8e03c45ba8ce3193d09fe13f8f9104fe40a464a9419022a151ca5b836920962a0454393d914f9412e83d851f879e37d428f8d8886d32a2417f83688a8f2afc4fc8a3115ba2b8c55086f10bf2116c77a85010a8e46846c685b50b7224d49f582eb05c61b921b4d40515ae4f7c5c2427f808e3254814872106d2412c2c1857f08fe0b84078916f018a0444038818128061e4c3b3869906160cd419b95b704fe509c16d82dd243652dc9c9929915114e4e5fb94b725334a643ce897312e220843ff896324ad4a66ae094bea4372ac45268add15c629ec4b193931a49412e814904b24362a04a008a890b6e189a90dcc95020e00141ae85630f05412e64a90292afd40d6211860c86d3011c81483690b0615fc6d295cb00e245bc0b08557012a4a621b4cc95008e3ddc81483692afe52dc1ae85830afe3694ae5807122de05840d5833d05fa40d45409401243540d6abf904b2069572eae5879303020f02ae5c4bf0dcd55fe5589497151d54f60548ab4a26f2a2417f9136a9bb0bfc825c3cf1bea412c6784bf7879e2fdaa4bcabf137627e45188a4d14f633cc5715255a4aa2b52a0dc69b250140a6814804696971efc5a551458eb6138c2824d798ac61df264ac0470f72041c7b8877d192a525c2b14cf1a83629b264ac0471c861ee43d982d9020e242c97a910d0efe0d147b892a126ca0f9ca0f934723e600549698031128e142406c892d073a17e41908b9f8a4621ba597c52310de331205ac8290291011e64a80b51af219ec0238779276119ee33d8aae808f2e7c05a8047020e1df42ae8c95068a51dc3018d470ece2cbc67881e513ad2e7e05a81070efa15746bc87af173e04aa6bccc95228a1ef46bc5145820e011c80f8c95068a02d43be855d228a4fbca3b8a8d2bae2abaa3bd3ef0b3a29fc51e8aa907460f3c0e28898a28b1ebc3d9910d29b935e68a28c9506ba4fbca3b927299e303240638bf92365325605a81070f0615746bc8c95287e1674aeb8a8c992b35e405a81070efe1e0c2ae80510f7a54f45468a7915c2292c54f839d05fe18fc06c81c50a0233141e4887510ee1edc7008c290dde4b74678873b190e325416e8a631c520952a9ec59d1af133c602380b50c06351c80887670616276c1c5808f19e135e605a8047020e1dfc3c1855d155e29fc5358a3d074607141a48d790f862ac480f83cf11322aa26bccaaf14fe011c083877f0f7a35e2693c5151a4d542e37c95caa4372a1c2db8b84a03f542c7e5c6030d8618cc31a8835a90a407a323c6990e6902d641a8aaf157a14244fa89b7151a15a453c82ff0c8e2ba49f294c31e2e25cc4b888e710ca21f42cf80a50bf617f46c480b51f95191e41a8a8d14f20e7417f8aaf157a142402381072a7a2b843238a9f08b614046cc86031a8e2cbc0f9921b112640444a295c70616082c19d8a6307923efa90dc8731c66486c1924cf3873a) (q (ReplayFast.packedGroup 6 0x513a1fcc7bd249102a618e85ab141610bc0548a8128022a241fc8627151d0fe654685ab0ba617543dc92d31ea2567470c948e83d34f1c8458cf119c102a618e842f089a0bfc50585ab03d23ac45978a931572285455f899f13ba140437c953d1e2e3de4054839d079e2c244b9897512ee14347ad88731b1a380447f8ead29721914883953b0b3e17b41fc924717852cbe59781150a123de45718aa10a8e3c9456a8bf796123d6a597d49717ee1be4a6e41e9863a10bc22682ff141616ac2e985d5165e07a455c8abd268e1ee41ce947d25e62a4c52b850105d60d1c1f287b10dde1cec49a887310ca1484190547d8f724d1c55a8f5126932adc54991c98de2506a0f4c50905fe07a41af8d990f724bcc9a491c908b63a7c6f188ed0dde1f943d883c907ca3efc85051c98a123d9c1f287b11c5247229a4d3d71b0936662368ae11daa2a7ca6c83e508b623a48628d99116e180c5139011084e25bca3e41e985fe0d7c0f487b91ee2196c5cf9349116b3a7c47388fb11d222dc700845b1e4a140450e859b0f1a11ec2f68699116a34ca9a4c5091ece0f9411391c9868203c445088e520a93d9e00a8019002e249a5cfcacf153610cc74f8f6711c907a61af8ad32baa07a43c14b2f863a282c2ea85d3085e113417f8f130f721e441cd8b2f147e07141a48cc5186a422c4489536965f14245cf87b905fe422c6788b2f0a120bfc4e2898723e628d4a2a859f055e0bac3788523239224c443783cd0e76348c79a4cf185fe291c662886f0f1a1b2c08d4b9f8f722e7c55c8cf1268e0f243d886ef0e3e422c9a44b9f8f72422c6708b9f290f27944d38a1d19e6290a5cfc509173e4172a2ad1f31ea22912670cacf14be33846a04f13936e28b455e8ae113ea33cc525444d8b562aac2268ab11e2e25cc61fd50b152111365058aaf154616ac3dc8c3f089a4b1c548845b25e629541758f71292a4a2437786f10f622aa41f286cb1e254bce1b08e9c889b16ac3dc85d50ba62a8c55392c7152211b422d92f315521e34368844d12de3d4400a944f802e251a979c6f10d361cd48758930987f1ee41ce908b14aa54bc61f8895154e38043c686990d96331c8f0c6f11551422e1ae85630f0130fe1ce8a552a5e30fc4c2442f863a282c2d5842f151a29fc3df8b4b150a567453e88e508663d9e61791e09d47180c71dc6c3285110be18e8ea3141616ac21780050caa38ec75887bf1ee13ac655e955115d138ee71d8db5800a362e3df8e78885f0c747518a0b0ba617543de842f0c9e2d2c3bf835f1b6910be18e8a0b1d460bfc2d592f3289e3ac42178ab515260e746c5442f8b56282c17f8ea3289e0bfc1ce8f6713ca4fb454b89a7143a296c2cf88e511d223b422d8347186a22dc59f87e5063e348c2178649209a337c922823325b61ff27b3c7bd0f1a4a5c8458699120a3d9c2198f0ea89f2af4a278a9ea5e71ef42ea85d30b5636d43de82ff073a158c720865525e64fb452188e5186a3312979d05d10de422e3c692970d323504a2a505d873a0bfc66289851469415e3de8e789b6b0bfc5258ed5073a415c38d8db4a0130a8c3ab4ffb85ba3fea751ca0b1d462aba7a3ce7900093a8e5a587bf154e3a8c7588a5519c249a2758c7bf0caa4172751c7bf073a0bfc51e83491cf2402452a4a0b8f0a51d47a387850b56282ca7582ff0f0a142445088e51d3e448a505c5d31d622aac55192f31416180c963846d1522116c3b390110616251c0d3896f0d32109c845920a9417282c75152f3ab9e2aaa758c7851d6251d2887c5d30baa1ef473192d29d633ac47a3c59d05fe16ac2b48ab114222a8c4cd8f171e8e0f3c25c85a312e625c44328bf110fa1454a09819f027a337c2c3882909ce05240c485e29d633ac42e985d50b3a1ef438987b10e263d449e1936525e53ac6758859d0f0a15a48874eb18b561ef4a43859d0c9e1dfc1a282ff154652347b889d9133628441d18a3d038a39e47588a550b4616848b6909ca91b144c22f8d849d630e8c43b8c3510e623fc44889650bda101457d84f305ba3ac2a43c2ff0f0a535c4b2895f1c6e21cc6c688650b3a2a8c4cd89d915522a9c4c285130a2a568422d8def18b6370c16081cf164551ae1e78ae69787337c3fa8b1b107e03541908325068e081a28dc3cd1b110c76023831d0bf22b642f88aad0a361674a354881a046122e358820316e10c760238aad0b3a011c55d8a8b153a116c2b48aad0a1227c451489b30a362b945e18adf11021984a3584331bfa22cc6178bc516e6149c06a8179063a122aa35cae51eb62b425e1c569008e2a2c5e18c408fe71c2c3f9542b8f2e50aaa25d4cd0a9d019e00d8066a7274ddc9c953fd8ba251aa9c8c09f27214dfe0d9937ea5ab4ddc96a40bd860602f29f5c72b2ba54d6e186935aa5830c34960516580764592947c6b1251d1b861a486e08347300c0d14c1789b6305a465cf97119540a604f9028916b009445a536b86924daa0e0d20103814836050920ca0af0d2482b53d98c1e4ff25edc46117b5019e1868066a74b534c2955393835653928e3c019238d4e460129390a6ff024c9bf421f8bfa087a1f7c01907dd4b5618495b6a58717e49d249a585fe269291bc34b246d02f628780bca57b1c7ca50529985fe53a278ec1b329653c2e3058f1c895312a4785446789d6119a92ec0972585) (ReplayFast.packedGroup 6 0x26bc284822d27ae2a6c29e84330b3623944748c2f178a22dc30b8b7317fa11e41498fbaa117089c5d64f8599922a6a644c1bd0ce62a9c5588aab0df249825cfd1851b4519ce3a481bd0ed202a43dc878d0d321e843398acd156a2b3c1258a968ce71d243b480a90f721e343d08699037a19cc8518a6d14d646ac53446738e921da405487b90f1a1e8434c81bd0ad232247bb867326922ae245ac82110e61b82339cc891eee0d947c28921126a2e7c45a8672a03f38f439a86f114b919ce4cb8a990ce640763788fcf85c61cda45ac7b91f9e22d2339c59f0b3614247f58a0d15321bc439b873505d213e42f286729fd700f401c803b234d2e7e7bb87b9173e2a6c7e7c5ab23561bbc7214f859eee38dc46d882110e636347c28c031b46185c2198a0d1532294c3708b1f147608641b08dcc9f0b38dc7c2861699132aac55486f1191224d4651d2c70e6932266c68aa315521d3e77a8a908e934eec0de8c890e922af455789b713ea28b4aee874f15a532260de8c8929e519ce6f187f900c6117c43088c5091219cc131918b000e191465191d49f9b0f8c7e34f139e260c440af922a9f8f057466b83ec991306f42ce8c8887db024c2ea83ed1f0f12749f84f8588662a6a644c76901522a9c6448aaa9e271c7c13b92bd0c123ac624e869699c317c432292b119c13ab61f0935699c317c464b8643207a117c21b4c898d5a2a8c57e89651b1a462452a835d1b9a086489a8c5a8e9f2b8428485f115d24f942cf8de308be1d3a4d4c5f10a12378c230893512e6166c64a89a90ffa407466f474f8be21e6c4b98e3722e62194245859b24bd06f63b480a9037a198e3df8064837b4eec3a78663037a2b4c5578abd27ca167c28485f1145a27d44db8ae90992025c04a8769015215a4184859b175a322487e8adb0f362e144b9897106020c0c47387ff19c106f6a75859d0379322624d87151dee2d9404841bd8cc606f43a7876901522a9c644849b0e2a0c245b28ef7250602423a7c6630ed202a43a785e30bbe06b40d881b31c770c2419e8f8506851d3e9dd86630e9e2b4c5578abd27ca167c574876901520c2459a8e3b12e6344c56d8cf31dee251271dcb35155e166c18485f1157a142451689f5136e236c43988e722e62194052853d060603c422f8b1b19be0a049db8945191e0cf41a2835f18fe1494a80474f8b3a1d3a6ccc8e727d933ce3cf879b07921bbc77d474f8cc606f43b480a915462a9c64483091dee1d3c4b88bf115f61a6459a89d71aee09e47e3474f98a234341e486ef166a3bec4a346638ed202a43ca87bd221a1d3c2ea93e70cc63b523a7c7bd0f2a1ecc1f1874f1da9338629e845f0fa223043fa84890d4e19ba644cfa715520ec46868c891a1d3106aab857f0e0611fc5af4bf7893a09e4046474f8f7a1e543d9942f07c6526a20ac4151569064ea868ab08153064c0548a76863b383c54e40838c06020a0c9c1930bf202a418e8a6b07f24ffc5fb8a72863b011c2e985d50bf217bc53593ff14e640ac2ce8a790f7233820c9c0a914ce02a40c98a6d063a142453d83cf195a29a218ec31d008e0fe453685090b56174c2ea87b920563d448f5431d863a36d41fcc59d14f10c7602385d50ba640ac95083f8832729ac054c0a9032617e456c85f115a217bc5458aad063a15a462085d30baa39cc38f94890d96517c6cc419381522ab4545859d0326183c18e856918822b943a78adf1ce633cc56c86030d964be46ccd01129fa4d2c4a14cf38b562ab455d8a8b0a120bfc44e889f20aa03c43f3886f2b7e2484a468a29136627c46798a490b3e0abc2ce8ae50de236643d58e191fd6298270cc35b26c136661ce82ff0b361e3434c867104b609845e1419381522ab4545831d0ad231042ce8ae50e9e2b7c2d58e73055e2b44545839d05fe2aec28489f1145226ccadf889d0fce361443f889f120a118482a888115ee0f340c98f648e9f39cc38d87bb0e9d33c656a86cb15b907a66628a4281530c740f480a88c4f1d747e68ae8889b10e40798f8683d307a42fc85f10eba16ac2268a81151e2a1454387590c4e2a223acc64f203d11360f485df0bf217c42f787591dfa001422693bd156a2adc55e8653165f1b2c83d8a0f0d2111360f48759000a1d742fc85f1089a2cbc3298f5b25922b72597cad51f9e2b3a226c0050eba11342f887c3165e4bccab64b2f8b3a3c4a3acc1e90bf217c43ae875916961efc73c95048eb3113400286552ada407c33dc59d15b5113653f8aa315620f3c6568a9083d317542e985f90be217bc2d5844d0eb219ec3dc8b2f03d22a145438ce125a52cbe55a8ab719c24d1a0f4c1e90f7217e42f885ef165e33c49798ce115323db452e8ad708b60bac94483e51b6133c63dc8f511eed2cbe00a8019002e23bc7e4892c83d31ee40f48b2f0bf217c42f7948719c229144f489ab144233ca670c6cb0e3e50a43d84b2f802a006400b91f3119e00d44468cf28cf71d6422685d50ba616aca7585f10ebe1d742ce867b1b322b4a3acc5d50ba617e42f88b09165d130e3ac84c30ea52cbe3de80150032005c4968f9d11dd2c261f283f8889b17542e985f10eba17bc2d58e95154e11345578a0b8f723f22226c42f089a2aac38f8aa3258e2a44a93845b11ca23a45f888b715f611d434c842728be53f4594444d9c760fe2217c0150032))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x30fa724c0d122ce0c247244c3f8dde30fc57087950f7a2d6c88685d51da930fe37786f115b6180c61f4e1d916e38744004c3f86120f7c8088ef71df6251258ec6730b3a1da405481bd04f6150457480ab21f915063778b4b116a2c7457194b70c061b2c2a04b1d916a1bbc30786f10df24fac67886030a831a3c348948504e209e4594440fa32209f213dc769015206f458e88b50a8209ec49a8673081e1674531902715c2193ca4c4b1d837a1504339827b12e624d43b480a9163a3a4461f85011a1a1cec1758a649d233434a1f4d9987623f9a58ec27b12e62c7261fcb4b15c64f7c68987a323562b5a2a0c1bd0ce609ec4b9840f0a822ff62b1854786ba3bca2a0c76901520d842a3850908b6366448c889f0a8203c4603444d8a0211322a3cd0d022a1da405483091c3e30f42f785471a9e2d2c2ce93e4881f1da405481bd04f625cc2078b1d9a1a2a823f7c309067511366f8873a881f22d4891427b8ce6113413d8a7b0a12239c61f427b9b1a19cc13d844d11ce06f4307876901523b9c3f78ef9081e116c748864b01e20864945440f8c1e1fbc28488e721e2236c601859f1b1a1d24719885114a64cec1a382eb1d6e166c2078439163a149a3a4c45f206110e63f48cdf009a07f411f440f9b1a21cc307840f08721d2445383031a46018a3f7c50911ce43c446d8c031b1a208406c8349038a34945fe81230b3603cc20787ef1d3e321c2db8a648fdf1fbc75b8f889df3236c2ce850911ce43c46018a4d13fa28d42db8fba9dcf3634473876901523b9c22d8e9123d6192a773c769015206f4339844d1b1a239c1848aa1187a3a148f591c48fdf013c3f78438889b19cc0de87690152113445a83f89d5b116c781444d8ed202a40de88b50ce63ab43078ee714c611346c688e706120f7c1af833d29962a7a226cd8d1d6e27d44db882111b6292ca8080d9038a34942cd840f190e1132773cd8d10423b9c1b08d99153d3b9e5258d2501e20c241ef835d06793ab62ce86729b33116c32582191b991d263078f891d6e294a207c45f081e190a13dc6730e92239c284827b0379328e32780828e931da405481bd116a1d246c686730b3a2b843278fcb1df130fe2db8fc48e931d240de867311ce142413dc27b16964f7c7c2427b91ce14242ce827a8e9319cc0de8769015222d43a449c78baa26a61f187b28e93167482b8ae08ce706f43b480a90ce61d2447d893512e6271c37d86f9156222d44d48aaf0b42168c4ec8a1113362a449638d331be206fc2dc85ec938f271c33949a9916a26a24e3cd0d156222d44d48ca28e931da405481bd0ce61d243b480a90de202ac5544749837a1da405486730e9230fc55847498ce629ac45a8aaf1352271c3a44c898b4616846f849d78762101444a8e010bca1ce24e3c3b113ae29541a382eb0bce271a4ebc6532b9e2a44963860308b630c493b49c78e6e385c20249a9955e1a6434e89a88e933634473874893532aa43018f131dce3ab47e3842e916b1ee4985467394d62aac5a58aaf0ce62ac42db88b512ca25cc57d8d0d0d323e9c0d3860319e640444eb48b5955619cc45a80ab1f4d22d655586731562363447385b70e9343b454846738f2a1ef48868ead085e17543d941bd8ed202a40de86730e9228144e6898f14da29ac53893ff14ea29ec284906b0b6e378c45a859f135122d6284898f140a239c6c68e8518ae03c410c8309230a0cfc52789c72a4a3adc70994648e9306f433987490f0a1da40548c89116a2b544d389e5143a2ad49f095db159e366452d82eb1f7624d44b987371a861e8c34c8acd07920c2476d8ef7092a568c94188ee9f770bac1a3859f0a1221cc4738d8d0a7a3adc22f879b12ea25e470087e50e761cdc2cd8fbb0f960fd469183d1060640a27ddc7f919be24a458d86bf06062e126cccab51b3225cc6a187a3159a0f24184835d1db62f3c77b833d0676125447792cf2115337607b87d0916b32240de86730e9222d44cf8a1513ba2afc55c85f10df23eec28092810d321abc35892611c6e33747f55261926a1cec1718bc90b7a16ec8284bc992e624d447d8bc90bd93fae21985010be238dc4398e3316e637f423e81fb08aa167c811879319be1fac1cd8b1b25d6012a7ddc8b515253c9621982011c6e494487f906c995706fc2f64bc98f460fcc39d48b59f7617c464485090ce61da40548feb24c22f2493a85b70df2167c79288b511f63e5c4d44bc998062f2463348b59c6e214463388b514020d1c89548b59b1a315c10c88e71d0a03c465588b5146a4a2e184835f067d32ae1a382eb040217c42848feb1c6e236c42888731956068c440823f01b24a92930c5f1191214247dd8feb0ce61da4054926111f649d42db86f90b3e3c947cb8997135149d62f885091fd626ec5188aa11e4a497c2da85b9116622c46178b75110234c49458deea4c338cc4738d8d24be2a847428c5723d703c48f5525f88b637f2924cc2f110147ae10c9185861231aa7ddcc890ce61d240de876901524f7c2f88fbb14be08048c28e9f24ea2dca8c2c59f15c646144b98d1315ae50ac8d5c3c906123b6c77b86d1092a568c9418020a30b08041a385f1144a27b44d78e3711b6214443988e70c36166c0d18e85085a035406c80f125ce291c3f5835f0612013419f821927553eee0de867319124f7c2cf85f1144a) (ReplayFast.packedGroup 6 0x362c814856112e625c441092570e0631045538b7b155d31062ce8a4b1a4a29e25c1c35d1fd22e0a2b0c1bd1c3e01a432a835d0f06422c6ab8d870a96362c814855701e215845538aaf188229aa2b0c59d21fa292c53c8adb0f3a34941e488230ac21fba6abcd57037935a65258a79038a328e06c8122922b180c65186c3290a24542c34d5786120d7470f8fe90c0a181c81889eb07ba2eb264fd03d0be21404867843316e654ec23e85ed045e4e4241dc83b040d31667768a3c981f299c6ab8a3685a30d8462c40ef96ee374c57d406985a203bc034947885a303bc3e181bd00d2011c2e885cd06ba28cc8e38c0f044e0b442a4878086630f4c79a40ef866203bc0de8069008e16ac6b4855d193d35a61988c6501de01a402385ab037a03b464fcc9f15622b8c5328a4d154229ec9f58049038a0364813893d104e0d1c0914c9f993e52dcac789751c02001449cca7d204e2942076c10906be019e03380ec86630d7407781bd00d2011c2e885cd0b5624e42ae854900a235a432983309ad335a41138e2b068135a6068933e92730d7403480ef037a011c2d58ef31eee24e4a5b958f12e63634321844f0aa60424198c0511272563c4bb88ff214e327c7228e3481df01a402385ab037a03bc198865b225235a474eca8f156229ec17f92549ad3429c64f800514fa294468a8a38866306f403480470ba217341ae83311653152487282d1867e0d043b2830b061a0fa416882d91d62023a198c35d037a01a407780470b9a16ac85b87830662429c5948a8f15622b8c5268aa114f60bfc1ce81c50a0233142f688ff10ed2ca664f86f90be21e6c4b98e371b1a3654321844f12de154ca70833528950cc60848e190aa60b4416c81df19a21a5a077c6030d963d6c3b39495061618e46b48b2880d301a419880ef181d28ce1ae8e9c8e434e9c0878c72866301a407781bd0e8a0cc449c94b70aba0c2470f8721169a28cc2d585cd0a923814891932b04320d0c64783db28461832519c1bd296e3ddc5198ef901e2439a77cd4b71df243fc54d8a4714be07141a980490242207c6178b73040229d287fd1c914a64e045344ef995ae2a645228a5d1eda10cc9fa90268ce71a6c8e4867294672b3c52d8a43152e01240e283530a02409c8d08935089e208451985569c6b56d47b685ec9c0b2b3c5668a43152e07142808c4a927324e455847219c3e0d747f4854b0e422e0e2e685d10a9203448c2454b8a9633442109185044a0242390c35d1fd2387c2ae80510aae04448b3857f084602441128b83267d0cc671a80ef00d21c840de90ff27620cc47024b4d969a2aaa702cad515c6299456e93eb270229ea198d4b7037a42dc1ed85cd0b56387c1848f770cb633443be87830aa60cc470291230f3625c43ff91ab0f260ef417d82db03de3be28d5c6990f16499a891cad71532291468a8a5c9c0b2b3c5668a9714b638146b850ff837a0d747f493b1216f17342e8801727f93fa618483db1fd13b7e76f8cb49c6b40a40de4db9a7d64e02642c793098e4c4258ed33514e924e67bb8ad515c62a848e48adc81df2c7470f86070c0a1d9403481bd0aba24e40af8b35250617342a484a1019601cc0774939925a008449c8091011e023447a89270b02071428085ab189717b46258d64963b387c30386050eca06f46398b1d0b9a174400a8547188f057c7c8810f07b6032c1c9818501dd2fe66238d24963b496c2a8444b89224c42034c1bd015601a471a819280d302ac0de8c850f0a01a4304860b089656340af8bf907b60f748e34453854e085a034cc8501561e140de8b1d00d2114c2254b1d8f0a127458e8d470b0e508c0ab82770d2e0b646dc901985560f1a65bc109196d321605581bd21fe38d45698a79136e2ba451689f515c2298c2f895dd068e3e4452580d9190a2a7a7c8c3091f2204241af8fed0b9a323c0164e359c3e1e843b2912302be42dc5fc8397203238d2891c60b0c121d94639804300821de419f4c858866140494086b10b3e498446d8873190a4a3a3d0c7a10f1943fe84581bca16f4c4424a9282a1170c2470f835d1dee182c81889eb02be043c1ee8bf9206b034c19f50318082010c19f50298aba3e440848e1f0b9a33442a94feb887e18ca7e5c3c925b13f1e2db958e9f8b126c2c34fbba53a35927c4c9c71c912df624484a916f93e1652d8ad328c22b32781c3df179d3be61c38587206a1d9a773d4b70f453a467898b011b2f30fc1f68e48987f3c4c00b942f1f8d2c7624e8d968dd301cc37448b595c22a7c1258ada8dd301c437447399556573c5574673998e294a2a0c63904f704ec31a41bd8ed202a40de827b0a8222d4a75454184f653ac13d81bd0ed202a42a08a6d16962ae455f8aa313ba28544cf87690152166c2cf8673156e2c7461f85bd0b7617942f38df11d222bdc1e8900312ea25e470087e50e7243fc2004e918b562cd42f385e511b617e44ee8a15133e15a445f902305020eb435093b70e722524499893d039a1ffc3f2908d12c6101443284a90626149a61fc99f142a2774551859f0b36359461f8e9112ea38042268a929d2306fc6b2897711fe4c1c2f64c3f952617e48904b1d8b3e166c49a89731aca400c2de85bb0bca0f4457b8df120461a8439c46738612180c3658ef721be404485b93da84f71da405481bd04f615043398b1d0b3a)) (q (ReplayFast.packedGroup 6 0xd1c51a44d9837a391460e800f0f7a06f472289df09b2109ca7a857f079211fc7c48a89148e514444891149f1313647c4869d150e2adc54c8f6d28a2116c45984749f132bec4b38bf112463e226abc52b2ac214ba4efc00f0f720f7c4ef815f166a314c2e98d569c8b157c1af8783292a14aa4efc3df1c8906f600787bd0f721b8c0de855f06be57243c141bd801e1ef43dc84d9037a0d7477789df266e0f7c1848745272e560a4efc00f0f721ef426c81bd06ba3bbca16857f08fe2bec4b3892317e2277c7c4c963135627a45108ab7153256d464449df87622a2452382ff0692277a777c5d30baa1eacaaa822706820cec1868eee837b50b40de8afb12ca259c8c48e0114be294c6228a5c9da3174c2ea801887db3c4c2b083ed173a3b520ded43903792e762e9871d09362e742c48609224d00fe00a8019007d0fb604a83ec9913140447c8933243e17b469985b9191134863788e8c93bf3ddc51289ed135e291c55c8a9b159e2b5c57a8d3f1a1e277c218896501ae460443289c799be1eb60fd8d26801f003c69087ad138e0a5c3108f5114660d743bf81070ba6175476a801500324d1c96980171baa099401049c7801e3c4c4e34e4d9ba217b23d6c00f1ea21eb44e3c9c707be26b472447ad801e3d447d28d21052e18843d687b30f6226b42d585d50dde4b4c76a8015214200648f99347002e0e8c01082eb12ba224c89c8f668f5b3d443d687af020e1dfc19495210afd1eb61f383c90ba61eb49698ed5002a428400c902b283e47cc88a802106a60bfc44889e30e9a180c6ea4d5588b6140494446218b9e18822bbd0070aee1a4a690ce79001e237c2ea910d2b52003c38987b10792237c2ea910d04ea19847ce83e51f4a4f0c887936528aa3b547b380152142375495083491aaa223401a88cf040245a44494577a00e288c34b43678abe4772007c00f0ba64b743d7400f801e0d9c39287af0f62175400c8015002e24b40108e4907920a5c9698ed51f4a0e8c34e91f325423bb42bb893e86cf34847d283669a435474807436784ea003c73c8f891a421ecc3d883670b56175488786ef002a005c8f98ed51ece4d1c85083a306a624b44468035119e116c81585f921d6378c43785150a26168c2d0909c9a430f241f39365283e00548f98ed5268e4b4c8508353125a223401a88cf1aaa0e8c81585f91126224417f887310ca2fc490592eb1da2144ca9a400f9612003a583ca230275003e72a8fa51c9a1d9c04986ef05b238a41698b07001e1ecc2e78eef06124be41a0808f068a0d74933914d285a3eac90584d9074625944d281bd1c6e033469093d8a29b11047f8877b0a55393604986ef05b238a41698b070f66173c3b291e4801f1e44007914c960f31d458390109b0f55142994b079b0e28cc3b285ef052e1ecc2e785ab25c60cec0788e4d15b62a7c5838abc9c9b393454d8ad7160e2ae2726d37d1c9a49dc34e9274a4ef2a6471a913911f549d63e7924b14a543ce617850121e5499e5448a51150e2a349c18a66a4b705749ca52558be6506a6e2ca631b8a2a7a8f5ceeb263d471e1678c74a38b024c0468311081d448e24e90f6a2072ae4a02853c881f103c1cc50ff94ea2aaca028acf148e297c0088a9a9dd701cc77549b18cde26c43ce50e78032005c3ac50e5812e0254a13857e969f1d9c9138b4f0da61e4a77ccfe922ce3be27f4c35d1fd13ac67588a4aa11740641c850298922131a7d5cad315c229e45cf8a629f231814303808e9f0f1814303809098eb0c4463a4eb59d6a1e7a7c2c2f705320a8c1c84eb38d86180c7594f25966a09cc13493b7011d355e1848e1f1c8a18140af8d5725053be6184835d230a034c19e4d57894246446ab42a9855218cc25f80769d63291c1f58a429c8b4f2c1848e1f0c0a3eaa70dc4a707fd0aa631b82a90c65374e04980951f0d35a61b08ef29aaf01cc1e341bda85a3e145674047837a01a42e78047266e387c9cc92dd0b9e0f7c3d993371c5233446e68779294d311e3dc8bcb87be1eca5c1d2b914f52ca64d589e914422c1258bc9a713ca28745824759808a01042ab432b87d25552076c2f3044e0952034c32b00d206f458b875901da19545c14759962e1d6419580470b5601a40de87bf1b163deca3990a7299200144b98a7f14ce28e453e8a5106a63c9258bc1bd0656011c0348b1716520caca3c4b298ba2173432a835d16521e0a58bc7bf252d1d660de832b00d2193c5a58759170603b61959417037a319458b855d01d92e0e16895d9162f1674a3b8a3d069229aa48acbcb072d152e3ad8751059a0bda195c0690cc64fbc6e9891500d2198c2a581bd0612387c1958aa9147a29545488aaf14d60d4c0e283b111320f2458b8d5702be043c6238e3a962f2abc1d889d91422266c5538b8304022c5a6abc6050c0e251a195c54b0b3a0c240de8a7914c62a7c87e832b14960d1c02486050c0e35a44a2881d02be043c6238bb31c3638ea48ac54b00d224546ab8dd3065606f42b083091dee16744cd8a1113b22a9c51e8a55152229ac987894706a645a4ac683c91e610cae5578a4b065629e45698a63153e38ae3b080109ba706f42a58f909aaf1efc3d04c418d4629ca2a5c0690cc6152c9f74b838f12556435193f28ac30c3c881454b837a387c034865506ba1e0c8458d571b0e152c5c1855701e2) (ReplayFast.packedGroup 6 0x1f948b284cf08e914b63758ab5152e29c4542845b069632ec904894f129a21f4875866725310e0e7bb851d0dce234401380cd0a5a159408a892713d22adc54c8a87159a29cc22d838305fe3612493c0270dd6287455a8a9714e22a14a1c8e7f069602bc90491fb01f21aac40a90aa91a3249c3758a8711a229ca493ca71150a234617f834b12f91bae35186e9a84a1daa373cf77136e28b455e8a9f15b62b4c5468a7908b61dac1a5894f129a25645b390eb0fca112e3829164871f14cc295856501d2039436c92e90c650bbe56887a908b62b642fc8ae513e226cc53b93e915f6562c4b284291c6e239c6c691891b86332432481cf0a2a2c8a14fc5d50ba60bbc7eb93a125060a7c22093cb011e392214fc157054a003c0c38e750b9e17542e983df061256a479b8e490f4e0e3c282829f00ed0e3e213843d1dd60ab4a5e429f85e2130c3aa87ab20320a7a177c5cf001e14cc2958565024e04c460342ad861e005c139942f07210a962e782a505de0ab4007838f292a11049d086e70baa174c3e3844a8dcf3c4424886e90c0e26fa225c0c9018a4dec00a438f85de0a9429994df0ba60e3c00f860709421d9c25f8e0a871f0a9429985cf001e14ac2b280e501d2049c17794df055a109424886e70c0a0aa432f82db87ca3862156c2ef054a003c2e793a50aca0ab421382db153a2aec56c8e2d15bd0b6e00785cf054a0bbc9d28565055a110421382db2202112a16dc00f0b9e0a9417793a50aca0ab49d08443084e4e7c3d387ab0baa174c0648155002a1d9c5fa80770bde1e4c14e82a305b60864375838f156e2a647b688d08dd72ae49eb8a750c922ebc65d438f9616086458f42ad8a66537c07480e52b762fd430286070f2632bc15642ef854a17542e985cf071e0bbca4a8fd70882110c9d0928302ae01dc248830f041a005c139942f0c0e422c31a4491925a00844a48927281a2512212cad915be2b9434e8d5685df0a9429985cf001e14ac2b280e5071e4f2c17786e71ce50bbe9e585330b9e003c295856501ca04bc07481310ba611b42ea83e1011e3e44212849105521f1c03b865f0f62083c1778e2904991b9e2ea85d30b9e3b443739346871f0a9428385cf001e4e7c3d593cb071e109c7eb84412506112e4968021129238b4493438f8a6614ac2b280e901ca2fd42258c8511d6023c2be840e854b0a942ea85cf001e1bac21393a113f60e3a62ace8722790e3e7bb838e93f73694729959f1e211bae15285cf001e0bee16a876b24c6255459f94ad28150a9600789fb0b9e0a943b28d871b8a109c20e860d04e60e441cd82fb18aa562c3b5956f129d0bee00789fb054a1d946c38dc5083a1834139839103d649f403a93a10b9e17542e98ffd0f4e1bac79b82fa9b8b0a943b2800f13f6173c299852b0aca049c098833c9b0f17542e98ed1002e183216acad915be2b4434d8d56854b003c4fd8f770b9e0a9437787a705aa109c5f2942d1aae1dac4a78955185e380430b93bf28422b3c8da8a9697cb3ff43c842d5801e27ec2e782d5285a355c3b5894f12aa2fc459f944093f717542e985cf1e3a0f84a178e73268e0054373d5711ecd0a960078f770b9e1ec44fd8427054a0e3ea168d570ed6253c4aa8c2f167e4efc30b8acf152e3bd456642a58f6227ec9d081571fae4a0c213800f0b9e1d9c4759287071e3b4421e86990dce0a9416d821917ca355e54e8abb15b2092c56f4be59eee1dac4a78955185e2cfc30b8acf163e2b324fdc00f0f8e0b562e785d308da003c3b385330a561d142b288eb01d23b44212857d09220b5403b49e3951a445453c49df95a629e46ac8a6293b72b8456d8d4915a526b6a1689ad0ed62a7456f8ae5151629dc28083a91d1926b64a789550ffe3804a10866f0be62b3c69a8a9686fb1a6c1be491d97e221f457d88f59b122a32475c30f0db522d669390aa88972fd43c9844b19091ea656c8ad10d462b92310ca8522f6187226cc57f0942160c039916e87db2fc46444329838a290a0dec91d1a9102fe2f99268801f1884007404380260d0a007c00f0f7a1ee40218abd153e116c05f83ed220a2a340de86031c8a29e4808839d128a37146a3835d1ddd06f6021800f0f7202fc1f68a8d157a2a7c22d87bd13be06f41ae8eef1aad06f66e2839d14f102fe00787b900861ef45708a9f157a2b6c9a888b518aa1bc46c6942d084e24d4722902714c60d747778c1c8087003c3de81bd1d22441405f86031c8a1d9c808804306ba1ddc194914d1fe226b4047937712fe008447588f5084e56bc28082eb17ca3f6a021c0bf1c8a01440de8603202244140078e91008613643d587a713f6276a26cc00f0f7a180c3b382fd202244147488e8f084e11044ed897f004223ac47a88d507921ea42808fdb0e9a22ca021c00f0f7a194c7778c1d0882023c021933e817f06f40078e91017e1de426c40bf837a277c882800f0f723a443de8d870ba61e9c777846d017e401c4e9858713c6004c186802c817f25bc4f1830d005a02fc2994d879aae06f24f1c02111d623bc47a890111aa0d4c4f14d57a8b230744efce910abe13664dc956a837b06f4880800f13be391426c85d30baa1eac6ab87750ef23bbcaaa8d8720223fc4220808e9b0f003c0de8e4509b2277c6ab87791dde174c2ea87ab2aaa44043b28f91005a004c05f8d869f13))) (q (q (ReplayFast.packedGroup 6 0xfc06489f114522a747398abb15be0abc789871f08b614040be8475084e05840c6c7c71ea105f6280845b116222dc65490eb11fa33242a186fb0bda14540c681c51c9d0586299852b12de537c2b2849501ca03a40478b0329ed03260be800f0192173c01f85d30baa1f1c0b0876b12aa22dc4a78c3517e2109c5138f51284a3b44a8d88090d3207cc301827a82fb003c2e7919b007e173c2e985d5001e03243e38161245a12540be87b10ed6253c5f8846d12de14cca5a80e501d2509410880770d32540c404417d8e3e4b4ca56902a82c317542e985cf0b563c4c61f8ed1002a3d9c9a3902b1daa233c44680350042116c73f834b197600c44be850112aa25344ab80af02f2168459f8ca921d623fc29e903f0df617b43ae81bf02c1032601f80c9273e1e343c88b03030206141d58586819300fc0be87a70f5617542e985cf0b56003c0648495049e1594295852f1372180c86f9495030a0a7a127c03f001e16ac2e785d30baa1eac3d3817d0192125424e824f200e180c365876728be0c3436d424f8a6603940748b0300ee2f0429640c9aad6159428e811501922a6c4ea8a0d152629a453e8f670ed60d2c1ce82ff055e25348fd8b99195205e485d80df101a1ff437d846121d5032628e94df0a66109c08a878508da15a43b5894f12aa256461a88b70fca4cec06489dd268e2ae45408a6d055e14041a5847508fa3b3c82684590fb6200447987ed0b52012c25c938a819344143b5894d1952255459f88b7129e21f4617811529be14cc2138587027a116c73f8cc908ea43ac07880390eba1d8428a84cf0c92086416083430682393c3b280c90db60d6c0cc868f0d2e25ec34c825906f618820bec7a70f5617547898bad0ac23b4436d87671db638c436886930b0e0e1c3c941619c5e488a01fc161001e05f41528ae5007e093c545812b0746003c9d8855b149215fc2c181df027a155c0d480c526823a941e48a771eca40cc776424f82c20a9401f824f0afe160c59a81df02ba155c9a0933682c3003c0be82a9151629dc17f82a507862b941d18425030e2aec54e8a29136600fc28e857f0b0604f42d085a305de0e3cab084bd08823984a77852f012a13742b2811505e2058471280770db2006c05682810eaa1fd415082f51022298416480df068e4e1419083c910de21ec7b242f1801e05f454e82a515760aa4545803f0b0604f457285a10b460bbc2128187071e15fc0aa82f085df29dc5728ad9145227c44d98ad10f52522c57a83cb1642436417742a982fa003c1528425007e160c0ae899110be1c6499b42a582fa00fc0078e830f76160c2bf81df054a4ec42ab855b035203141549331200e0bc6880946e855315fc2c1933729de19b2152ca9d15be2b6437885010bf228a44f88abb1aae116c77a86a10d3e468448c8d8d171a23fc49a8475219e409c21382e3272214cc2f6921f1a3216e408a86e482571f1c095424f801e088e3e38bca82ff2adc54c8def159905f601f857f0b06077c0be817f0446155c06281a922ce4d0424b9337266244048034223801e088c127803f0afe401c73084dd097a106ca77817f1cea061c2c1813d29ea0f2496a91010ece125c51181550eaa01dc16e82f51e9a1dbc4a7895910fa1f9415282a91e72299a154c91d0f0e0ff2152c8f514f1093e111803f27aa003c0bf818704461b9c01f8583266214cc2958d1902623ddc9ac87b704321bbc6774223801e05fc0c3803f0b0615fc0ab8223200e524478f86d9041b181c1068634844700fc2bf817d0b060574a138157166a003c0bf818704461b64299852b055218ec68c81310eca500cae3833e844705fc73a803f0afe05f42c1815d284e2cd499b86ef0e32565400b8dd51daa244c5bd892c82ff05f401f857f03be160c0bf8557018a06a48b38497284e13a41c593371692401c998417f807e15fc007822302fe53bc728417f807e093c0838223001e15fc23f86e702fe3942127c223001e05f401f857f0b062cd40ae94270922005c2748e508447003c01f8583027a15fc1118107049e1b9ca779148853f2fd403b8793054e18d2127d00705f5088e01f817d0b0615fc59a815702ba509c475822307be509c1c89311091a4d1c7b380172ae1088e1c38b570f2505fe37789ac82fb025c01f857f1cc2024c2c185330a564cc40bf80c101d604c40498097266e38a46e64133837e37c201fc2a51cea17542e985cf0b56003c0c3803f10be0abc7b1838f27421104221850505e21b640aa9101128500fe152800f030e0a7c73a85cf07061b9cab093a10882110c2978565022a17542e985cf0b56088c9a380151ece005c8b392d3007e3b540be8e7f08b624b401a88cf02660e8c3b58345129a47ec65490eb19921c1438385151c9d088e2e985050b9e16ac17886990db218c40aa808f055e1baca12876f068a3d3411182f3049d0bc638d875505e201dc0aa8f91137e023a375c9b7145a2af454f8adb151a29e422d85f9089732ec4a78955129a256459f90eb0fca112c32446e78a6614aca6f856501d2039415486050c0e14b646a94ad12010e0e14f82a51cea1cac00785cf0baa174c2d58383055e3b4400a801725a63b546ea876b125a0e8c79943838706109c9d0813d1eee1b9c46880270a5a288455b8a99150e2b34539876b08b60d2c4a78955129a25645b388b721d6) (ReplayFast.packedGroup 6 0x141e10c8e38849f1dac4aa8b3f129e30bc34d8d031ac2345c900842d049e4bfc6dd837d0b3e13e466f88a908c5093e71f81fb0ed6253c617869b2402345c6b08d0306ca253465487ff0a1243c487490550b3e267466f80f710b222f482882630dea093a267caa3154e0d2c34d8da31c7e47d437881fb19c112fe6be8cba834708040d1852527810ab600785cf0b560ab405492630ed625544a68b3f1952502c794834b073a0bfc26e8b990a424c82224d2c7155510963c88c550f190ab615785cf001e0ab437787a708921ce4212859d286d11261b285690f224c2c1cd931105aa3ddc3b584a5129e25546178c350ffe22dc59f933b281605fc32295930c860d2c26e924718ce35842cf8cdf10b222f41318ee1049f19d41278f06855b0f8400785cf0ba616ac26782ad003a057c1888c7525061284aa2825908fe12fc3b387450bde18ec296895a855b387c2e785d307c21ec43e38507001e17542d585690bde1d947c882d50ed6253c4aa894d185e1ffc45b8b3f19524ceca058f2927da13742cf82ad26221e2c2248c85205215f45aa808e8893107422442ad98ce358468b8cdf117a216459f94c706ca1e4c1568699011e185c30c8cd523aa101c0fd8a931536143c5be826e899f0f84a9493d107c2141c00785cf0b56133c09d9313098e40a423f857d011e4ea418882590ece17bc32f852d8a5a2a7456c8adf1c1e2ab2296c76b129e25544a687ff167e32a479484dd05f603c482a92ff0cf11376551874f1555133e1f087b10f164db45fa8656892f2c841e590d889231a6492142c78e960b1c348448d84fa28ba1f8c71b2b2d08a61f2822906160d0a1f7cd1918a50f0e0bc87d9119642c21c7ca05225628021c5c71f2b2d0e0e3978b1114710bee1f293688593030c36d42a5a72e0b2213dcf25247909be37892ad04c619d2127c4d1239d056e2f987ad0a4503be546852314f103263788ace807f1f1c971400f807e003c38980c9054a041c178803f0192003c38982fb01920a949b3400f801e03bc15280c9020e00fc127826f1a8e15fc2c1849502a2056c03b8f2b041a250a137c00f01de2b442f8824f012a2a7456f8501054a2a2c064803f0afe09eca2c8abb08b629dc17f826f0dde19f43e78def0d5a244c48c8ae5186a2e34299879308ea03341cd86fe84df00fc07780c91a8e003c2c1815b1286182c2bf849502a201dc13781ab0f6a4b843e3424f807e2c0400780ef054a0324083803f10be1c7c12742a581de00fc0078f13054a3f3442f42ef953e2af462e8ad2855329f45428def150103be064803f001e03bc389818705520bec17786030d8609b40418ee50c6a1a4478485830cb2283a17dcd470afe160c24a8151184e539a178c6030d8609b465e86350d221d5450782f312b50bbe07782a901924d9a164c1ab0f6d0aa601f80c91bb90a9638e849b16ca2e7213dcd470b0611a40d48ba884a3334463c86328423349c45040ef801e032413d82110f8e03bc2c181ab0f6503be064825104f6084401f82a50e3a041c9698ed5205615fc65d834b24121a1c4a783ef17e230d407742a584f6084400780c91ca108460648107007e084488291e284f700fc128827b0e3a365a13dc00f007e0324913827b0f8e0f7c3da427b8da65612128c00f019200fc78981070e3e024c127ce5104234cc4a2c84432a8e41ea0b0c5fb2919049612c95408193003c01f85d301921c4c0b08e730e8e39d457285cf0baa16ac0c38a9d1576116c545846d14ee08442138a8b14ee0bfc1d18a9d030e04940d3827b10ea225447e8967049e11d42f688b3185e094430180ef07e21d32128c427088e3604260825084f72cc445b847509e61d5412882c718fa3602092c6990d8651140928ad084230bfc54e8abb08b628a44f889b312de0e3c56885f11b0a084434c827b288a2cc4926427b8d32309ca2281671662186410189c6849f13cc2f5875504a20b745308347080905861278427007e174c064800f030e39d439585cf08da17542d5816104f60a9415492d3002a3d9c00b9347205656bc467888d006a116c73f8cbb06960bfc48f8b99015e253c4aa894d12b230d445b8ca90fca168c6728475207e168414985eb213a3472154c6610ad20abc1548997141a2a4c5348a7d19760d2c1ce82ff129e2534a1291fb0b4630d443e8ca919ca0c842d0829321761fe43ec8861105e45440a4929885531c4c3b58955116e4cec4ac87e5129e30d4a1282af0b420aa44cf89dd150229b42d18ce506960a4c8268b2115ee13dc22c847485531a643b589590fca255445b845b08ea13cc3aa82510f0e17ac16e8f4d08090a9651689f5153e2af476a8a8d14f2116c73f82af19760d2c1ce82ff173225548fd80af116e11d423c84f7022e393a13dc1a712f61a643b5894f284a30bc9218ad282c317542e985cf0b563c4c7688160849f00fc2e980c9001e39d42e7846d0baa16ac4b7816108da25bc3b5824f153e3d9ca128699042335dc108424f830e1b9c3b58955116e4cec4a68ca9129e30d45f8846d12de52d4a1286991aee084400a934720563754a8d85a30b42223401a8cc922e2271a108cdf7011d05867898c3f002a3d9c9a3902b1daa00c4467888d006a116c65d834b0762253c4aa894d186a2cfc654831f19921d7448f86490526073c45a40c9801e173c2e9846d0b56)) (q (ReplayFast.packedGroup 6 0xabc04980971eee1dac4a78955129a30bc5e28e01167e32a460190f1097e1bbc169844b1712190c26e830907323cdc9eb86732b2513765108ad7159a29cc2dc888115ed12fe0359596889714dc26e423980d608e41e1c71b168908e611c806b0716003c555852d155909fe378876b129e25543ff8b3f1b761d2429c8cfd11420984aad4239801e2ab4035800f1e262aa41f095790e361eec3da406b801e011c03585d30baa39cc00b8ed1002a233c44680350b9e4d1c007842f0b563924969902b031b0bfc65d834b073a253c4a6895923f6484c61a8ca90fca0c8482a90e901aa118472780f90796205c91d902280d7003c023806a830f00e4727406b801e173c11c94eb001e173c0c38f1301521dac00785ab0b9e061c78980a9047206340359475129a255c4ac8687195223fc3f2803d089e118482a80f104523e5c1f286eb0b3a03c41578a790e6209fc8268e4e80d7003c2d585cf030e3c4c054872b055e17544cd8a1113b22a8c5578a7f0ed601ac4a7895708c2116c5f88c3511fe482c2d08699034e35dc4a380ad14d60e8c17f834b17322ddc14983c280d7003c0c38f130b9e2a8c1f285d50b561dac4aa894d08962cfc65486990a7a35dc3ae81a71e8201aa11cc1870a0e061c00785cf0c6212fc301860b0c12023c1f285ab1e2602a43b5895711fe3e5c4ac87e5185225346548955167e253c61a8c2f015a0abc373803d0472267c5408ab9156a167c53682ff06963394826867a8473061c00785cf0c6212fc301860b0c12023c78980a90ed6255459f894d1952255c614876507ca1b9c2d588ff1f2e214c056905501e20cf417d8343068a08642cf86ff007a2a245428a5108be166c17581f704711b9e3b285ef0b9e16ac874864904320d0c07881010dcb28fc6928a6c897f18c425f8187001e16ac78985cf01521dac4ab88ff1f2e25643f28955167e253c61a8c2f055e1b9c01e86ff133e1b9455c46ff889e00f41f2876b12ae23fc7cb89590fca253465489551c02253c5e282af18064154078822908c21bac39886ff14ea4f1c17f904d2426393a398c34526c23d3237fc59f055e1cc482686fe8e632bdc72781c50b36408c6f8839f08091bfe07881bf079a03d42f68403146e1ccc3988e1925951bae284876b129a32a405690bb011e2364213896e8dcf1dac4ab88ff1f2e25643f2894d1952255459f894f186a30bc88190e9133e2774372ca6d0b3e0d2c1ce82ff19ca41345cc81f301aa19ec55a86cb176e41ea33dc5f11e1912fe0c3800f0b9e18c42d58f1301521dac4ab88ff1f2e2534654894f185e50044c989d115122a0425f8a670a7e167c22f80f1045219ec54285f10916166c8dc8cdf016e265233dc6cb034e404446a4631830e3c4c2e7800f015218c4555406b8a8601ac3244631801e0abc2e78aa31e2629fc3b5913512b21f944a68ca912aa2cfc4a78aa31422266c2d590eb0a7a1bec3ae864922ca29aa283c7bb252d112e4a7868717e22abc9058a7e830f003c0238186855b0e8c4a7894d17e221f465485a324161aac3548cdf0896228429e8307060a0ab2225c8290ec2145469382612a8103be4a6867b0bf2167407742ad88be2c6a0c3c5cf001e0abc2d585070152112c0c3859d0dd5061e15681870e36174c3dd84c305964dca225c99b14222a8c5548e9514fe2a44535845b0895141e15685cf0b56003c1f085072606522400782ad2606173c2e994eb0c620ab42e7871b0dce1b947ab46e7855a003c98185ab0b9e0f84283894d1952173c2d585090b3a5362372c309044e4c02283caad15463a545488a6b1cfe116c65d80f112aa2cfc28386488d0f253465490e929d5195e5568aa9154e47b455744bf951650045408a67097e14f2318c01d07c2057c188937323d62452156c00f008e0ab2310d1831a65037622f86f10a121dac4a68ca921e2253c5e28c0312aa38044508307060a2c6c6f0880d114603d406e921b11b11376157876b12ae23fc7cb894d1952255459f8e01129e30bc9f68f2918ce1374874859f1a2e4f5c34d86f1163e331c39b924108af0ba443841338a02115c69981330bd9093e184824e8afb2a8c296ca6b209629fa127c7671f22471c1a141a3855e1dac4a681a3049e133e08d8a88849f1dac4ab88ff1f2e255459f8e01129e30bc4a68f77049e29ac53989cd131e428c99a8a6714e229b47238645207a1d242cf82e924824182127c76b12ae23fc7cb894d1952255459f894f186a30bc7bb824f155226ac4f48ab7159a2a1ca83859f06960e7417f89531731093e3b5895711fe3e5c4a68955167e38044a78c2f1eee133c1278ab5215e2a12127c76b12aa2cfc4a78c2f0d3638fc6f68d61240207ec811884504422c7a0d1c76b12ae23fc7cb894d1952255459f894f186a2f146178f77055e0f841278aab13da26bca028ab915ae29d4567859f0b3614fc5c4834b1ac2232c07881a3148e386452f424f8ed6255c47f8f97129a32a44aa8b3f1c02253c6178f77049e29ac53989cd131e428c99a8a7114da391c322903d0e9243ac2cf846120aa0ba46f8924119be03dc58d424f8ed6255c47f8f97129a32a44a78c2f049e2aa44d589e9156e2b342cf850921d2415424584610b36117c66f8b2901ee34e458d424f8ed6255c47f8f97129a32a44aa8b3f1c02253c61784cf049e2ad482a8b1f01e2) (q (ReplayFast.packedGroup 6 0x37497a876b129e25544a68959178a380465487e5085e09bc601818d07920f0c1f3902525a64a8413f859b069641342cf8df1194d0636077806b25ea1dac4a7842f04de255459f88b7186a0e941f88d47097e07c454284b1143a4bd456781890ed62534654827f12aa2cfc3778749129e2f1460189590fca380461a84570cfa125c0e6879314e20e6c1a582ff0b3e33940c6841f0bd212e45e1445788ae16120f8d3770dde37bc8f3821926b60d0c046860b05524b3c34581f103e6339453444bf81ba459c00a80d1002e37541a1802124be25fa258c60b23c5125e808808c88af05449c98b030d2910be00780ef0ed6255459f83a507e21bbcab98aa687e301ac06e810725ea003c3db8d470786507c1f3876b12aa22dc1f88015085e23bc92f8f6687e3180c59742ad9602217c6e983e3055a0fc21d2ce9101dd0b563db92350f650ab60ae8cd7169e02343448c7484d72c6c3e88cdf105a096c1d2811b82920de2077c11b01de2b9400793ce849f0f9c9b28015206103be135859d0ed6046c1358abd049e1424077426b8236093c0078569133628444ec8aa3155e2aa453f8e950b42168c135834b14d509ae1d1876f123e0ab43558497242d093e08d80dd00d64cdc1ef87b30f8e1c6492d8e488237046c00780dd015201ac99b826b08ae13a418484b105a9046e06e806b049e12fc08d8ab906722d1c5b044bf95ae0ce45a383e7283e4d9400a892c8237093c007806b097e2d1c2968a8914ea046c7c6452d849e01ac25f8b47266e1bbc53a8cbb12aa2cfc29c44bf8bf2003c03580dd097e142426e852d183e0ce41f38f8f25a514b61e1931a89bb4cdc1ef84cf86721c9225fcaab06722d1c1f3842e849f003c25f84cf049d13660b9926c899f12fc03580dd099e132426e84d9150e28843b5894f178a300c4ac87e504de29cc1a5839d031a167c826859b0bce37ca26cc56909921dac4a78bc5180625643f28955167e38043ff894d04de142439585f90de22c7c812874924c61f9c18383051f6a136226ec00f097e15f226cc307060a1f340068845118a33f412f836b27120882267c72b0e4a1edc1f3941f26ca0054ac444bf81ba1cac03593370e4a13a457f44b18ece12c42c4429b853609f2258c15f1f0d115e39283f110bd09fe230827e88970ba43508736883f409460187370e6a12c46f843f187c61eda1e1c3e7283e4d94a23431d8d420b9c39b427f8b6a43a2137c03d007247fc4ee412b953a10cc56840dd801e011c06e806b07ca1ecc3db871b0f8d0376095827f00d6037455d800f0126025cacb83e50e3e38a4960857f04de107c13d427f825601ac1e18adf01ba2aec0078aad145227c404980971e260f8459a8ad90f6e29dc2fc8e2905a60c245178343073603c40848e1f14924ba46928ad1103e1a6c6178c351e0e481c30c412b80d60e2c03583f1025508e61d1907c825701ac11c812a84df025c26c8229011d08e6035838b012e01ac11c826f0afe3984083876b129e255418e8c35167e2a1c13f84bf213109feacb86ef001e3ddc13f431d80d609bcacb86ef001e255459f85f904ff190c227827ba89a2ea2137c23901ba003c127caa3156e2a0453685f9226d08e603583f104720f84035934284730f840358f1306ca03741578093012e003c1e18239266e0c243778e2905a609ec1cc8dcd068631d41cd83bf077a0d1407892df011e07343b7894f12aa255c4ac8c2f0ffe380459f8c290fca093c3b381090afe4f2c2f790a924ae56b41b1847f0c8a40941168221108a216c1378d251102290a137ce0114e24cd472382e904dd093e1578093012e267c4ee8ab715723cdca9b8a57038606fc2254239801e01ac1e183e11e2603741578093012e266c5088aa315523a545358aab1d4a0d2c65d86f11c520b4c4a7895512ae256461a8b3f18521f943219409089e2ea407881091b9a28bc51e836307364c440e28cff045a491c25284570809037603583f100d60e2c03580dd012e4854acb41a39656083c03b40dd80d60f0c29b800f00d6093c08380a9034608e406e8a890ed6003c08d894c8473024c04b871f0c061b2c77294fd269619642c140dd801e14dc11c824f0152068c307806b020e0abc3b5894f186a09fc06e831d097f07cca83431d812e01aca31909881bb14243b5894d195243c44a78bc51806255459f8e010bf21bc48da93211b762e2481284bf0a7e167c06e427f801e14dc93180a8834701ac1c5800f0a6e093c054876b129a133c00785370472093c054876b12aa22dc2b4827f159a497c28485370ed6255459f8f77129a32a45c490f1129e2f146018c2f055e13740d1427f8472003c29b824f015215a429b876b12aa38043789025167e3bd42848f77129a32a45c490f1129e2f1460182af034616e43ed8af7118a09fc542924914cd093e11c824f15be3c4c29b831d15b1093e035898d05a61bbc11c8f130ed6255459f824f0a5a2b5c29ccc99153514b6284876b129a32a487889590fca255470083e11e260d9429b82af0126025c3cb90250a5a16e42da808511120c2451783d907320e6c79b8c088a5b1dac4aa8e01204a2cfc284894d195243c44a78bc518060abc2fc8b89097f16e457b85e52a76408a225ccc71c0e1a8479a424f847214243b5894d1952112c1f0853f01e2093a225c23907c23c4c2848537001e) (ReplayFast.packedGroup 6 0x8b401a888d0a22392446a951b073a3624450832101623bc2446c9010656217c815876f12b21f944ab88ff002e006400a88f5128e200c3ac9353008a459c9a38581165a3d9c2d591f3038a44549aa8c8111aa22344a2491d98763442480c32b1af6217a47ac75926a6003c50d850b0656217c401822d0032005c00a80351c922354815834b00620e743b7894f12b230d445087e52a360c8491d80d51de1200e4018ed50eb24d4c479c00f1a75200e3ac93531c92200a446d3030425200e19583c90eb24d4c42f91670032005c068801511aa0d04815834306b600c41ce86db27651fee1a58f308eb30cac42f876b0eb225345d987fb0f3222d23fdc94d17661e5c8b380d12a9a1e7c1848cfa8eb31d643fd879a8eb3006400b80150b5616dc3ac47fb8656313442f4647802e006400a804522ce14442859347165a251a2e1c5ab1bc509be0a181bb079a170c07a826f1005051617f8511028a03cc067916d0ff621da094c1290b823d22195cf67111a4d1c00b801500320cac010864710e24d4a323c017002a006419580210a0222342be9347001e286c4da88e91c02279c4a287b91c861e343778646911b459c068902b11e615748f98017003200546348947111a40c41a08309079218fc46a488d91e615748f980170032005463489472056036419580211ece1404467888d06ba42840e282eb0092321c41188211c0222dc44988fb1a66409c23d895d264e17b425c829505860ebc8ba48f3802e519a475c8a1006240aa195c015002e00644758c69268e40ac2be832b11be003c01880ef14363d9c2fc85110b5a4bea195c8f323e6071400a8017003223ac634934722ce0344815834926a60cac1ae890111ea251436d834300ca0fa2480c32b06ba4d4c47991f3038a459c068902b0692006400b80150f7e1de476a8c73268e23d600188d506120d0c1e48c511fa24d52475c0471436005c00c801511d523ce00c8017002a0d7c195800f0f7a286c7d288eb8b16251a195c019002e005481883090655234628985ff114122d600c8017002a1e7c62885ab0eb31d649a348098f02326c3c144c3898620249a748a9890a1c1433748899432003c51848818dca3ab2438c6f91d5616dc3ae8dea902f46048ca48098a0a01d417b47b595d216c456447ad904e04823add083001e14e63ad853915451e9e78a8ae88eef2b0456486a315851d6e29c8e928e9f025c17b474d86be3f8479381091b5a0c2c2758e8120691d1e57495dd0f351d168c88fe307250be62ac82f926591cce5448c6115090be62ac82f9066f042439c852a85f3496439c8653021e0be48bb913b00e603ac73642f98ab2194c80387450e720444a3487770f721ccc2f080970a5e043c02880eb00e601c4223927d05f2007c10a824d066e1d9a3a2d0f90a5d1ce62ac916316d91cce32a87bf201d1cc6357929e8dff2ac4375c58b008e2b2a248c4910f191b9e3e1900e8dcb22c4345cca913691a1e0f983268cf7080435691808ce7321c17280d71641196622a845915f10a2e5b8873724820a2c117951e8c9b11dc7ee46318b162aba314c7ab26c5179661a88a11a720c9c1818b1b075e337a2eec58f15c117562c58aaa8ba725b46fa45cf836215f22dad1e716e21bbc889457d8bba003c2f14087801e021a29cc50b0a122aca20ac415157d14b616f83cb1819026e1a883030135138e565858f15d113763148532899f12fc04b82cd197a1d4225fc4e3197a1d6a258c8210239125e0ef868e88af003c541442f950624fc537441f9516269453b43f1801e1a5c0f68f21259a025c04993228787153c2a985d70bb2031c02091670e3e27ca1d2c71d08d106860d0934a85ab3ddc30b42ad84321932128cab11b7a2b52109c0192ba107c635486ab0fe90416745820681df006400a801712590376378918e815307cc501406b873609841b9400f801e011c082800f155a52240778b0101de07c408280a901ba01ac007885f020e3d6c56883e71d4a09440888ba9089e003c55692f515be2a2c54e81df19a237f42c486950ece22cc53b813d04b20bf443e93e281df02a4035821301dd09be43e8d8881df041405480dd00d6217c95b80ee83e3041406e806b07be4cdc3d9826f04f607c2137d337055a4b7426e421384262ea4084826e84f71c643e3421389ca15fa082c00f020a02a4035857f09ca09ea082c0a901ba01ac2c08213020a0f9c16a426f801e159c9d8410580d602a406e858107ce01ac06e80a904260414083800f1eb601ac06e80a90426041475286ef0b0204445d4844f0ed609bc4a7887d04a233440ef85890d2a04f412c876705fa37a49f193fe84df2ec454242518cfa15fa109c06b01ba02a42c081f1256e3a943d981070e4a1d040888ba904a202a403580dd0b0204445d4844f256e3a943778f771bd1041691386d304e20ef41098b19020a2d0c3ac41f1815203740358b352732439a082c3e3285e00643ac40ef899e3a92054c00f074a02a4077806b1dd201ac06e810501dd06368448be0820b003c08282d51a8e507c1f39452820b03bc58080ef00d60e940c68a81020e1dac4a78c35020a41ec7fa8a6c820b003c0c68aa301de01ac06e876b12ae30a44aa8b3f268e0f9c3db86ef156a479c10c912326ee0d0c07881050dc90636077806b074a003c0838f5b01de0e941f886ef00d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc5a5852b0cc61e045abc739065a1e443b38caf24f91eae9958ab68a271efc7d286630eba09d405f86551696144c4cf8ab5156628544ee8a9314ae2a0451f8a6d068e01241008985038a21d443b8b3110a630a430d93ab1406048c218821b05ca035c3d545138a22144c28a8ac1152a29644d18a6f148228645418347130a01240e2887510ee214c45b8c2916ad2d865aa812096af04849d592db16ab03d46e74b4f957e14445654b4194f62b545478f5f14c92cbe55a8a8114da3d7c52b4b2b952e29a453e8f5f14a5230e5538a7f14aa3d7c53542758f7e09d402347aba0261fd2267ca6f0a1629aa17bc7ab14d902fe17b87bf0efa1dfc6c58065017e0d7c2b18b4b12163a7205fc2f70f7e1dfc1a2877d1b1634243c8839b00ca1b1434c8b4b0f2e230c595855d165e429c2678b4114d62aa405f8a7e968310cc787890f10f21f946078eed20ba28e2597cea115212cae3df877f06be1efc17b8d7891870bdc3df80651185270652882ff149d230e3cb88c300d21a2a461c3cf0dbb162c53f42f78f7e1df43bf83451b1634245b48791073601940b386c50d322d2c13a85590abe0bdc4e094bf298a17cc34586dd14da295c9348a808dbb52fc1e783d314ce28244e8899314a228e48c3889312e63b044ae858d2432421a345c3cf15050bde6c587bf0efe34243be855904ea0d1436e86c50d322d2c3458ac11f262ad456a8a970a22398c17b88c309861bbc7bb8de48d1709d47bb868b14b229945298a570b5a2caa345c2750d1629ec5378a6d1eb229a4595ce630a220bdc4618da109851a2e13a879107360194100868b1982392a345ca81150629f430c868b120927063cb8f430f3e0d144b9897112f2208443e87e52152303c59589c115092cae428838f10e638dc8c0917b03f6080c1008f0f05fe0dd47108053139210c42148fa29647297452993f914ad032e065808c96331ec40d987ae962300542be871b16b5230e7718b4682172a3c17f8a7a8083042c02044cf949e294451a8f6b14a912fe25f84cf0c6912a6269826310c2230c04285c709512c2e52e86a314b525463b5895119012c062fe88a103b2192257fcae315122b1455c85c11e2d289e7b08f511cca00524f9ca6d1eb216dc4f3c00f14f5271e0d9857c899f133c15082f6937f0bdc3aa49b98f721ecc3d89397135b13bc2be456d838a15b42f649a58b62312a4cac6030d863f024c6c60325a24c4486f45d38ba6409a26ec31101190bc60d8801484db04540288d8b15d2168c2d08f2f038a0ec428e865506ba1e0c5eb855915420d24395898d132a137443a886f186a2cfc6548891080a0b7412a82191a62116c3ae85f90a7a192c56e85ab0dde09b417844dd83e62ddc1938a8f019a137470f49959cf20d7432a825704a60b743a58219080a18d444985ef1b1a34c24c6c1c507620d7451889f913762b544c6825704a60b7410c845b080a570c62d498d838a0ec411681f322d2224c77683c9179e08541408d1c82332a845718501131a239c7198a4d08b611ec23a8119084e150c4c8c5ab183926367198873151e0ea417f8321019a14cc213904492ff180c2b08c3d1fe20c444bec441011903860908123015e03824bdc7150e2e0052375c61b1662255428e87710dd62b9a2f2c347040217c46178c351b46186c63f8323096e10b43b085e4916b334c4a78c35178a03641a886b112f623645a08761116925ee06c8351005e185404d832702f6470a4b7c6fb276a1cd2215c7cd08562c823eec7dd12e1254e1ed923292931bfc55f8aa115c614041b0855f0f0635a456a852b0be2116c2138475116622c46178ca91b2a2684565428b89161ac4145494795362a7c1f58a96928b48941c949439a262e1c8af45d98bb20052496ca691d3e29b2073c0e70119249e6a38901966a023247ac3eb27ae316a479c2791a3509b6301826d0d863acc3478691002a2cd45fb48ef8e1e0f543ce48eb8bf63ffa46ad2631515233e5268a41025228fa048c1b31cdd023e3798ade811b0234048808f002905460a88586916b05ec947488d955a1654563485f8b822b22401c00f15651eae51f8a5715262a8c0088ab48bbb1774562458183f6001c017831f02ee3e6a20bc00f082e1a4434792cd00ea4b1220bc00f0d9a1b3c96292cd0d2d0cae2e0945684270d7452e41e98e5e10120e0c3e7002903be1ce831f01de4174987405380a62962077c1e9154d03468f08aaa808b2b8c56e8abf006b092c55040319406105c7ed4019952e1a6c54c40179d7a2a9a00ac019002a005c06880310792459c01a9353079e38e446a40318656217c01890a106aa00d49a98773129a2ecc45a4035a2ce003c50d832b10be00c48508019002e005407788ef12021dc44a787ab0a224d1c2858947008a16042d58b2d23e63d9c28b8519185e233c01a8d150b1a164410989e7038234144a247ab8032005c00a80ef11de17c447547598dde409a323c6cb0c0641ba077c017003200540778947001e33d2077c0ef11e63b52077c03121420cac42f83550ee625346548019002e00547b386db001e286c8b380d11c920d0c46a802d01de1eac4da8581268d03be01890a10656217c1aa8773129a3f2407785f920560d8c3238522806340ac40189010eb24d4c00c8017002a00c4195885f0ede25643f2894f186a48ec43e800f1436) (ReplayFast.packedGroup 6 0x1e4c34c8c1d0b560a8c56e8ae3006a2f5a151d4b72b1e25c44bb87ff11fe4a4471a4297841a14ac2af80eb0a660a5c3ba80110f160a7c31d94df1a321c9465791bb29010a7e0c295b8841b03ac14b9561274214bc736855f0eea1de400980510622110c331878b03020f0414f82a7054608343b282570059198e9d084410f26288c5fa876702aa440436d431181d64e84008900721ee27ec2bf40eb81d6157c35a852a81d703ac0078011236e156433140eb8022003c0758ae306222b3c2f9867b236e156455c93df296e4f5c48b958e8cf7157c295852f01ca19ec3a694b1011919ee075801106222b3c0078ae315724f7cac794b712e636346f78a9a86230c442af86378a5614bc0748636862346dc2ac8311279602342f1c6051c3d03ae008800f0dd615642af867b0a66307468c85df2376178c95d831101d6451c3928071072a4f2c13e431180360c42392c0eb228e567a33dc6eb0abe19ec00884272742055c31b90070afe16ac8998e048dd714ac29793a11a321ad61af8e1f160e1e0a33dc00f14f619ec295852f2742055c68c863715aa1ad46dc8a648d6b004417c89488cf7003c28e855f17ae293455081c5001e14041258ef50d321a6c48c879315aa23fc98885ed08862642331cad715ba2adc54c8f6d296e16dc323d139179118de2218bf526250c46007815f06222cd48dd85df0bc64aec207462187c600522e1c2eb0d3618846f640c586120f7c5e587b109de4e5c39292e305a628bc1cc83bf018a058a289c64f1c8113ee1a38afd076219ec4b244d794e629d439f8a70899f3ac452644718d6a0ecc8eb43fb87f63e2451b43fb86920d4c527436f998e432c80f432b8bae4a1217bc7b90c990b2e38e871f002900c628082eb204e24d44288e33006107960cd80110c061b2c0f282cb008e3f243dc877505ee1b2c30181df0c8e458434742f78a9e154c0d88f010bc2139c34742cb987a0b2692c84410e72031c1858c6883cb066c83d82cb05ee156461e81e5059214ba17bc6030d9618cc41a907a8597180c17b419b8ca60b2c302819b05ef1b2c83d8633087e106c4c6419b85f20044023865305a2066c51e8aa508922aa40e289a514661ee4558419b80220be432982d1008e0b2c3028407049e066c3b08b710a16133c5ce8ac51346278450c8501038a0d242cd859f05ee208c43a88fd1a4a36442f680f103e616ac1b7863685ef1bc428585f91c022cfc4918c3108962c7c22c8cdf117a40840eb8cfc8337194c16882f90022011c1658605049e066c7ea82f70b16290217bc1c50b1603641a48ac5152a149c3788501084e18cc34c8735126a20846c6812308e236ea0cdcbc511f2238441388dd1c02194c16882f90022011c1658605049e162c56289a313c228645208a9514de1bc469281c50a02433c2f691071862167c26b819b1be10b2e51987b90a8e0be4023853705963edc5eb42cb86ba0b2c112808d13d60f241868c3d05f2004402394b70f3a25cc4bb8d8d11fe413c1658225011a0c3461e821905f2011c17b8b1f15850bde1658225011a0c3461e82190ca60b4400885b1163e38d2165c65305a200441ae805104aa4cfc16590c525820232127c58b158502fe24293088023198c3df824f0022144c05f86551696230c2ac878116ae14aa13ac00514a1093e3df80650022144c13a80bf0caa2d2c3df86eb05ee2a14504899314a22a0c53f8a810be23e9451c804906a6299c8bd832b1682093c3c88b11073613242d681c5136a08cc47288ed185e30d4413899925d62d82195c04908b6264c4e88a090b820cac6f291cb150e1bbc42688b10d8a280c7fd847a85ef004428980bf0caa2d2c461851304ea02fc32a8b4b05ee3df456042f7969602fc32a85130dd62cbc3df8fa508b636d43c8839b049e2c442648719168e1ec42d583c91992239447488ed113e30d445b8b3f104e1f9499d82f70b8629c452d8049069a09bc0e2859108f60fec27d82df05ca2c5a2e1c45b0be2316c1f38a4f131e01241a981c51a52048c09080af16a90f9e17f889c85ef290c51a8985146d093e22d8b1907ce1bbc38983391eee170a119c45b234a3322077c2192655004600880bf0f7e398c0778099168e0702077c0110cc608cc4e0890b0a3a144c05f8655169616ac07782f6846700443df8b7b138200444858513017e19545a587bf06be093c1198b2e849f2d2c3df92971eed08ce731845b049e1bbc3d785ab1b0a08cc53882ff1509093e6a78be90b560bf404c8b47283e093a5bdcbcb06be0c241ef833d03624cca4e0c7bf00ca1bae05f85130caa2d2c595401184ea396428e827516963e2c3df86eb1ef6144c13a80bf0caa162c52c8a6f00222902375c51d0a2609d405f865516962dec4e08a7b15aa29941288201068e17c43754b7b95822acc52c8a6f086608045d289051e86332a4e0c7bf00ca02fc289865516962cbc2e082332a0903be28e8cc911ca30d41198a71150a290c17f834901dd08ce66488e9167e22dc4728c2f08b610cc2f88f5318b611e45b982331381144e13a8513099e09d428987bf0a723dec5b880bf173a2d2c5be865516f61d843ae834d04022eb45b98bbd1b212eb605f865504ea144c3df8539121601946a54ba98b622a925ceca950a162a425becac10a162a9a5bdca590a1629525b8ca3d0a162902289c5130ab2)) (q (ReplayFast.packedGroup 6 0x2e7c8bc8a8d0f722a2c79689551c0224e251ac79715122a142f88a0913a21bec37e8a3515163cb44ac87e515fe0e6c53383b11ab2347c5464aff86aa0bac9c48405031e221a51ac00f1506280e3dc89fb8b1e2a32198ca890df22944175899313a21e6c4b9897512f2363470087e52a4a56f439d8591264e1ac419849efa9da54224f5c6b1075a080c8bf49c18e02527a4dcc1c5187105b63ae876102d910ae84786190c2e07ec21549a58082053406549918be208ca4c6c50115c125f6a63922292df412460b428b80c20a2a062c00f01890f0e00783c292db054c9c249538be225ba4a4c0111371242e007937891eb054ca7042a5835a0a92454c5f32391021e1888086859b17e445442c7859a0b1a470c30b196d1b360ac91c4861b376426e41638612254a0a9c30b02c502360a9808c829b0534046415982b20232087c10f0119038e071808c81cb0394046415f82be0232061c0c30119031e063808c818303040464163861a0232056c0ad0119007600e81628037006c0b141138036044a33ec35323b5164e2c78a78882f291c51a8fbf14710466365841700d22b2455785930d961b0c2368ae50ed625345d989551c0201a479581670d32046423688c30d861b2c3e38a2682332b845648a2d13ea26dc57495dd0232171433e8736882f1b2c361846d15ca230c57080690d32105c2ad8a4b07e21f1c54f83570a021dcc4aa894d12ae38045d988ff1a6a46743a34417918601a436686cb0d861a64301852b088223843b383c30d0a11a41d2841691c32a7c57095dd0e8e23764b68d34882f105c2eb933c8d2f47c469a441780d21b3430192c5082e07b434b48c388da1b2c03487b515922af42888ae524a61daa1c5c097012615f41c547b5959216b455e446d87da11b23a3c7b50e8d0fb60aa83ed0dd315642a343ed82aa2fec3018e1f00d21b2c36186990bba4c641f685110b5a1ba4367858f153d1ba647d88e7085f163ca6c43ed9346286456489e1152a290421781c507d91b3e2d685010bda163c1f8462b952a21c4559462794de000c54142c98f363c5ca3d41558d861b2c164862b0c4e180c3e18e1f02aa001448b95328c571b2c16486030c56387ca0b462b80d218ac537859514d519f61e98df08c57189c36186990c562aac8ec8a548c5f0404523462b8d321b0c03486270b2a2b148ec8a588c4f0b24365806909c511b603486cb0c990b263658069059219321f8c1c514950b2630183f105921d9a1f8c6270d9e180c70f8767220a0c3404684411fe21dd41f8871d0cfa11b451543f187e21ec424c93648c4f180c3b391050a560c344be45df99922a520aac559201e18ac295411995d257746274069801e1b2c361862f004201a434c86e880d323745744021801e1b0c317860302322b7c03486872202404401041198d963cac08c8155001e33ac2af855b153a2b9c4388aba823304643658155808e510a08cc00f0d961b0c3178f2b0d321a1c0aa88c30232156485b911e8233003c2ef8a8f15d22afc53d893f023225922efc00f0c4e23d448b41558c5e1a1c00786cb012e2384234890b0bbe05524a3cae90c4f4f94aee8abd153e189c6eb41558c5e1a1c0aa8f2a922f2a3c53e88711501242e2ac8e6d220a536a47ac6f911ea25c44ba8bf11c0224fc69a8a6891eb1e6c2d581558b060554880808c91c31a6446148dd8ed625345d9903691872b9457395cd151520d60aa808c8d0f1274220922c8c5f18bc795468589ba30f2317c1571f8a055c1848953002a0f741cc868502a1137618784dc8c471e4c31d839b0d0d15162d8958e827314dc2d6813927bd071e3b2833f03d600b2080c101008e413a033c10906be31940334139801e2b12080ce9b0c462b84392855f06be1e0c0e38a750a8a2ae4a4a8ac50a22194c57185c100062a241848101027246f2311c55f06be1e0c0e39495158a188c317862b0a8a2ae47d28a9b0f7226d44738973262e2bfa0e3c5451572157c1af87831f4a2a6c56781c70be21ee49ef8ae314ea20d456286e70f1604ea41ac511195a08cc7bc83c904321fbc54441c795c21c9456785451572109c54d8ae3038e50b4a5b919e838f157c1af878315c62b848038acf0a8a2ae441a8e1f038d15160848738838f15142d585c1038d20d64f780e50a5d151654d845b15120f3c2a2956b1589151628885f1235a49bc4b982fd11ce36342a2898911e91efe80d89728e7f401c39f474d8276274c469473f93a6234c3474725801e1bae2c78ac4838f041c56241a582120d7c1848c65026d040600d8101005904e618489ef0ecd04de19e8139026e069407481c68dcf157c075852f01d24052371c55f0f011b6e17c86e68d6b229c2c880628cc7003c8e980eb208243f418886551eee011c381870d0e1e46c433188831489198e22d85b7045a198c2d191710d6a25cc71b88e7249a150c07a8b288d6b26ac51089e90cf7557c62846638b6e25944af88e71b1a2ecc2a1864918a203c410982191f5d187e54c8eab156d0c4602380eb0dc6187c09d800f01d60c4492c8414854735941518cb4862350b4188461f81d6011ca16800f0dce1054188c0351f8e251c4b98d8d062221c45674311a96e37ba01acadd006a2b8a151c5ab089e45da14bc5591011083685e861e81d7011c008800f0a3a03ac106852b0a66157ca6f847f052e) (ReplayFast.packedGroup 6 0x2b52310c7190c421eca30fcc2f2b66185a266c7031d5506962af82a906be3e943c187bd1eee1954266861f0abe47a49398a7b1d560694536461f8abe0aa457d89651b1a187c5668ad527f636ac65a461f95f625946c6855f1abe09d453281a51645133654b8a531abe29a2154cbaf180e1e143d382a90f521dac4a68bb325521e1460387a7129a2ecc6f38f7712aa2cfc4c48c0d0b462f82196c6490582190a16fc3d31c350aa63c28bf705522edc023925905522edc02385590d3204ec3c187390f0a003c36e832d065e001405c8e1f083a49f40878eeb03de0e42154cb71055214dc7bb878505be1a8c60387a70c3e198c5fb42df85522fac5bf8e7885531e145858b7d05be00ec10d84cd16ae0aa47bb87850b1e1ddc00786e296ff3ddc5f587850f7a1b8e3d390411d550aa602483b108b63ddc5bf8c0d17d61a643c286a30d72080451091690552213c4598913047e11ec64b82dd09e61bbc3ab87bd0b921e9a266cb0b05be087401d878516fa0ec47bb8b7f17d61b8c3518201144213347d287bd183e1e9c890867b16f721cc473831f0ec23322266c78516f50b7e22d8f770c92244c6178c17183e0b7c5ab8fa50dc62ec421993f685bf1e145be8b0b08b63ddc324891b10ae24646148c0d0092468c9d590e1047a133456682df0b462f0260fcbeb0f0a1ef42db87a6982f1e145be8b0b08b63ddc324891b10ae44bc1c78919113e244c61a83b116fe3034119903f0ec2145418f832102f2426a2ecc5d70bb1303e3558d65200645d465a4c0d8d6e1aa45664c098ba2173400a4c078f0a003c5fbc58f0eed2fa62ac932c8dc71e141af86e316f72dec5d846e397d63ddc2af87850dc62d543de8655175e1e9c8208eab156a00140d280b897c32f0456686b916512f0635586a3162d2ef62e59202976f2adc3518ab497632aa43518aa6975f2a643518a96975b31346894b7d96fa298c1a38a78973f011c3264b9d9d562ad25becb0b068e2dc25bdc0470b2a1dda5b8cc4114e12d5e52286a314852d065da8be6962b2c540d4801a962b54640d4801c940702cc7cf49c798de1c34917420583a608124c4c70d174d171e2e392a69273139c4e341af835e044a48bc55f17011c862de8caa871b14046f8844d0e7a1c043fe8730817302e45ab40678aba019a198c1530ecd02e605c838d0662115e2ac91010a5611043a54331951229f41988a511502245c0078a83110228e45018fa4871b299c53e833114a2004454683c50e42157c2ac8a391502163c1c684568e43004454683c514ce02e4327833114a20d1c53e8993141227447208783151e0d7c51c8049038a1c8449c81cd071a2a042958739084e03c4090881f1046208461a88b71e624bac96d81b707a60f4457c438d838a0d1c4c98a0913a2116c2db91cb12be23dc44785a30b42487c1ff83d3071924e653e833114a2012405c8993141227447f8842708821d2c540845b0b6e3ae423c474b821e1ce2390ca7d0bde180c303860503923aac3908a80866302e4329854706ba28cc5fd855914fa0144540845b06622a3c2db89390eca054c22086330d3211b45438d65049625cc5448d8d0e963aa461249398ab22a0454785b714fa116c05c8733187a2a1a399cd6512e6239c6c68543131230921c6c34915f64d541fa83d116090cc605c8a33001e415c3dc8a8315121b3c6e889b481732a145ab80b9001e2a0c1988a0314fa0d740078a830be20d9c3c08a390ab22a0428885ad136a379447686ef0fca163c3d88a8d07921e441cd8eed14cd0cc605c800f15060cc400889fa8663294405c800f15062d5c5448a7d0cb624e43be900f0abe2a044408a38855317c4617924d133230bc61a8f05183245b458a40b986622a041548011151a2a3c5ab8a850be2264c50489d10e66157c51c8a7d00a216dc22d8eab22421c3c33d88e71b1a14f42a1903f18b602e407a8dcf14a2299c32a835d071919ee4b292ab12e619ea399c2a900222d043994b61995a38344c84b4185522d5c5478331150200445468a852aea08b44c98a0913a2299c8bd83c51abe0d1c35b85c910e649446d383268b9316dc4b985a30b9247bc64a8b0486630aa4008833116811cce52886dd86ba2022198cb570ab22a141548011151a2a3c2f88331150e07243519259084e185c72f89051766113c98e854e86632d5c2ac8331093a55aa198cb57220a156447a810f16da173423442a9951e2d5c54285f11512507454682a9150603ac1988a8105f2156492c956b084e45ec24e861b11ea24142278b750e650cc654290c714f90aa654785b115121be43cd89731b1a50745468b57150a1b7451c833105f20aa236eca85151250745468a8f0b621be43cd89731b1a25d470085910e66113c81e88e716ae264c50489d10dba2944ade82eb2a4a3adc6d686b10e762a0479a87f504621d2466e4b57808e3e525aac55f0f052d064fd8a82965f194c31a46dd951e2d045418011165e25cc47386dd03362d2e54089b514f91b765478b411506004459789731b1a2a2437c82a905f21b725a0c361001e011c2af88090dcf157c67580eb0dce14ac297956b16060a7c09d907b200d00863b480eb0042069e0d38b3582a630f2597c5b1059105b60fd816d1a712bfe2dd85af08af115c5474a3589b60adc3fe41ff8d6207fc8364939946a299c544822d150a))) (q (q (ReplayFast.packedGroup 6 0x1cf2248c49115d2131456a86770d3251fc3018a7b15ce1dac4a78c3515d20d2c2a081f316ee387c54745418a82138a33bcae709221dac4a78bf129062ba2262cae709222b8c3b5894f17e22ba43569482860b17dc18287e686fb13e437a837c89231f142628a7b28e62b9ca87810b0cee2ac4547876d129e30d467287c91f922b541ce8321019a30bc299842709211f2656e84c50f8a29eca398ae72a1e042c33b8ab1151e0e7457187c915aa47d421391548f9308b4307939f15962b741ce89bb13f24fac65d9321129e255428c8517186a380459f844b2812491c3e446f79082081a33bc22d151e0e745738ae3137627e43b7894f12aa30d47008b3f19ca0c8406a867715aa1bdc7e48add27d64c84225902110751bde0e78b1f19e21e32162c9590fca308c171924507961bdc12f82c48cef2a3c573876f12b21f94826894f186a41246728c2f073a2b8c51889bb13f227ac0fd859b2046337c58d905f0ede25643f28955167e3dcc405864308ba4142262c7c5098914963b282fd167913161b28ae715c628c44dd89f926162b543d0878d0f222b7434c839b262217cc25284c514f6543c6b6876d23ea080c0fd894f12ae30d43ff88ff0a4a2ac48aa83030cee16440e18acb1d0616ac6408aa08cef17cc3fc87f510c21f442058d490cee1bdc13145258b3e14948b5899c90ab12543688cec82a306140a8849d019514c60728530909f007c3058310904f1aa460741a18c0615040d0833089b716c456241e5800a02e209bc4dd0ecd02a653d86ff026e293455081e5157e221c01a801115d202a415484da8153221c01a8011026e293455081e5157e209c054869909b72ba4532834d009228c44fc81c507622bec4b2896912d6208447f87e5243e4d544ae82b5000a136a413c887006a00445748add14ca04dc526834d154201240f28abf146226ec4fc884f10aa214c5f88c2911fe22540e283b115f613a42d1921f26aa257435486ab01ea0ad458240a9910e299409b8a4d15420794413891b117600d43278add00922afc22d8c9908f611e437784f3084e1d5457682dd0151209e443803500222ba45328137149a0d34550804903ca2afc51889f9104e1f940e283b111864d544ae82b5000a437426d48c391622dd444387e5104e00d40088ae915ba29945508137149a01240f28abf146227e464c92c3000a1c1426d4887910e180c70f9472910f299409b8a4d069a2a840248a31137627e456a8201110e2ba4461890d10aa21dc4cc823b1832368c35b86b90fea0ec48b692470fa1230e44f8aa103ca2afc22d88c31e862d3c29e48c3980e51ca443c01115c6187e6528c3f10a9136e1d884e91dda03d444343378a5e14ac074825196064a1a09bc6ff06be31942af8c3b04a200443278ae9034a51cc1848ef7026e158497b425198763e9455081e5157e299457180350f86140417587850cb6230c22d80210c062b2c7a189b5251223a437788b70d2211d44ad842721c507960f2855d04a20cdc558425183ca147403341ff9c5638220f2c61f14ca079400893ee83cb29341a98ab11542012451889bb13f22b8c01a850127de079456a82511a2a3f6c45988bb1c6630bc41388570fca24d40ff90e11afe4c9c81382bf09b6414230fca65154229340248a31137627e42ac861f0aa645dc07885ab038a0d4c274881f1046208461a88b711f631140088ae90b42168c92c8e6d084e03340db8a7b07620c9c975909a988b3204571461f94ca2a845268049089e4964213873901e211e445d882709d307141a98120893f039429741ab8356006a188c6910d2a13a424f404587220f741ed8014806b31345588c550c3e2934188804515422b8c53285010092093c56e8ae90d3a34d449a8e3308fa109c5588add15c62ba434e803524b22afa022cadd15c62ba434e86530db60112188cc4d18aa2ba42c783111595187e1278ae3189a31545748add0d3a187c532924b14f5187e6268c5515d22ac456e85f915c61a745508035188a2afc499861f17f62b5262acab118aa2b742fc80eb049e31a4639c55f066d315656e85f901d62ac4571824f149a31cc5328c55154131ce17c8c6995422afc5a78f431bc9317607a80f315f131568138c3f127531367db859d001e03ac5744c41952a35ac5204c3f86a601240e2850118522e34091915b1fb530ee1af8b54986355ec78c4c0da2323572522d1ef170e384a476c3d303764d52127d4b7181a30c43dc88ed02023e9461880eb0de2093c06848ed98621ee44768a331489307e54d8ac5183e2ae2522c6ef161e0f7c3dc842491db30c43778b0f07be02e472187b91caa17641e480eb214629143178a9b158a2ae44da940711d9291661c86f114ba2b0c55b8881148903260648acc9863305c61893eb001e1bc478c4c398de22a62618cc17296e1c945714c1f8a2208ca60bcae10de22b6a606d3eb15c5301e1848ef71c3e4414493815f02c6161c8dd8015257638c25fbc55917d7011c23b4be1885a186a59bcb37122a2ec62c1858709ce005259bc15d166d2ebe1db8e0322f92e762e387fd243245725bfcd190e89000e39280b915c60d74001436981be001c1b44b7d996200ca36fc4410c71022e03a86df01152dc6118889f12ae3d5a405c6fd10152d5e9258a5696172c6472a80148dc7290406c8aa48cc73ddc8208a97173a) (ReplayFast.packedGroup 6 0x69c0eec22d0009069e0d381dd17e224fc35683a921023b2c43e888c834f0d943c28bf100061cac49f86990d5a2b1c9b781a715a106365f888c3000621a44d98053155a063442c88290b4e2b9c37583a9127e21f461a82ff1c460f54192852101aa0844450811b06e921a63758bf100a624fc356908107523b2c43e81dd10d22ac4711888d87aa05bc94c899d03a248c442e43d580522fc449f86ad075212e48408ecb118621f417f87d90ff22664417884110c22284103899d01760f52434c1dd00522fc449f86ad075212e48408ecb118621f461a82ff0b4e06343fc882910b221044ce821106420d3c103800707ab0744a9f421197e2169c49f887d05fe148406a88a10292065410841dd97e20ea4029893f0972420476588c310fa30d417f8e4b064a0d4401381790fb21fe43fa882f102621841b4852101aa2284108811b13f2444208dc3d507ae077408d4211a9c6504c10881dc8dd72fc41d4800300a624fc25c90811d96230c43e8c3505fe15a42ca8599111a2ac44cd89d90fb21fe43fa881310c2388c3758e4b064a0d441b446eb97e2166449f84b9118621f417f86eb10d1281e8a894e2933b0ea417f837525320aec8a848699332228241bc94123ed1c062f88ab48def27c44d98af88623180ca5441258b5615ea029c053001e000c4618c3517e20ea43c282ff127e12e43268f3d0b1e268c2d1812503e21aac408883f19be0d2c5bb8321128206de066851d22aa02cc213852f01be2a5408a8cd30aca255429b88b7106e002c0db8206824b003c2c785a300063cf402989f70f0a193456186f70696180c4d18bf1075224fc25c8699118621f461a82ff16ee0c8459d82930166110c2208cdf062220a409246f780a6003c5f883a913ee163c56186030b46268c0018f3d0f0a193428e893f0972230c43e8c3505fe22841a58b7706422cec5d78999084e1fe43fa91f7152a2184408876d0a022e8c1b446eb8ae6404c0e8929880a7003c00188c310fa30d45f883a905fe163c56389a32a2e168c49f91711a1e12e42ce8b210ff21fd4434886110220d2c19083690eda30849b5400380a6000c5f8893f05521bdc43e87010d32261c37586ad13ed2666149934d110d261e3de88df0e261ec41e481b329c60964349857709ce496458840538dee014c797470188ee1bde0018053001e2b5461a8c2f07520bfc02385f10dee14ac6ca87008def000c0298ad517e21bdca7c8ae28def157c526826d0151000e02980030dee003c05480470abe29344c3826d0069261e00780470152194c23689858c061e0c31946f780a61e14271800317e20ea43c286f7127e3b2c34c864d1e32157c3018783167618cc32983fa8f07110419846f78dd6193c3de90570efe3dc41a286e3986a2ddc0f9899507520bfc1908b8f0006230c5f887850b1e29644f08a4115861b8c49f85a309724bac2ac909d11a24c62001c0530a8e02a400780030c9e1bac5f883a900a6151c0548785001e193484a8ecb166a3c62001c0530a8e02a40078c3517e20ea41b287831c820d14001893f16ee3b2c34c81f320e23c6211cc45b0e65084603f814880a721f417f83cf28261bdc2ce8053008e17c44cc8aa480a71bdc61a89850f2e0d9413a83cf10fa2fc457d86f700a60bfc11c9413027a46ec2b4821102de12e40cf88c3185e261c2be81890be2319c4508cdf017602d2380c7830a5e0d1475f405390fa0f3c37b94130e02183c61a82ff133a014a380c2110e02261e32a8be88e03084432a82ff17e22bec43e83cf0dee504c0b784b9033e1e5c4618c2f0f0a3d0c98c8f1712e625e44738d8d0fca30ec710845b22be17c419685432242319c4f08a4101ea2c1237bcbf115f60bfc43e83cf033e12e4461941302de30d437b8b8f0ff22ddca71884103a2388c10346f784220d141a3859d0dee29541fd8a5b0abe281a37bcbf115f608442ce8349068a1cac43e83cf282605bc25c94e305fe067c46183a90f0a195437b8b55173d1bde8fe89c5147a290c4c385471252337c85686bb04c2452c3348d2710c908465f8887d079e504c0b78afb0972538c17f819f118630d41d486f7004e02c43fc87f519be21044308811105208445948afd0e02392c1a480df0b2a14840a4807f03ba2282380c1d10e02081a594caab198a18ba380c16f079e0d9411695332af63efc8a8888f00fe1c045d981490ade32fa108cbf115f612e443e83cf282605bc17f819f11860ea461a94e30dee009c3fa88110ff2210466f80b1019a147473680df06922ddc0e88e23040e221c35689ed04222ae237bc321064a0d1c1a4802903a218bc3fc8afd0ded230e61a8bf107520bfc04f80a10b3a28444618a2917562bec1e78b290d321004512888f15fa55ec5d98a1d14422cf430180cd06420c941a381f3165e28025d5c58f11112ca62ce8a11118628a4050809f186a0ea43c282ff0f2e0f3c200888f17662ca45008b3d019a0c841a489fd16eb157c36e4b3d9cda314450a4b29879e01f403d807900b2027c02a8057075226141a38a1d16ee07cc4ca88991651230e61a83a905fe230c0669074933b17c44ccc5731141230e2ce8a110a66109c461852f06a227f42ad8a0d1942436a461c76f12aa22dc84f48878c22453a206c40d20d11f260af83968cef52447eb85868a831644079897c874f0e9ca9c44c59756)) (q (ReplayFast.packedGroup 6 0x6364f08511161a43c20a7c6070c0a14c2053c58b1545028e1f18393029e4052050c27904e205640a7849300ed027e5628011158d01ee42f8abc80ab00d40128037160900d601a8a1500f63e5c47d8e33267500d602a8a29006a28041ae8055145200d4500809f05f2156451683d71011027e02a83611451027634d918e80f3023403b4055940a01e401a8a010142027404f876f00aa255c4ac807b18521f9450a90d5080609b41cd839d079228b4504830907264bb468c89fd0246036450885330f26288c3b3407d81762f5203dc5ad0b6e222203cc34b1409015604f80a300a9016634e8d2080af029c0a940559b2617b201ac05514520d5402a8a29006a015c516876d12b21f941368a04806b00d402a8a29144a1be48c6902480af08b404f805712aa256442987e5071e1b54823405780aa429201ac05514520d543b6805514520d545188035144a015c516822d12aa256442987e5071e1b541a88d5a80af0154514876b140a25643f2805514520d3c13640359462015451480a10146015c5168a05069e01f4128803504ca1db450e8219141228844aa860307be0c24700873b0e7a0d0c37786990d221a3c99b827709ce0bc202bc785140a0154514835500f201ec02b80590142027c0518cbb12aa25640c68e010fca080439d8e3d21aa100c378839d0d7e0f64445892a80ab01541b0ca11008e162c50c434d82221ce202aca0d00aa28b40088a25069a286444480eb0df20f542e98a1d1412437c301885526210d3650284e313fa0d341b044e3941a138c50a86e52675138e506809d0146138c88e847a89c7027c05188b711fa17b4262c5ab1fc10d865068055145a0044512809d013e27f44408a150ab214ac1b08739117603c43d643d580aa28b40088a250df2409449a8851045a183c5028347071d01561ea8a1500aa2894506887117550f561ea8e3300aa289404e80a307ae28c437c902512622ecc506879b0b1e11ec2d58a19089e45dc02343d78f2e2eaa1eac055144a028405189350e761be45d54361a00a427a136c3b121a901f605080a304021ab460a91830e790156502822d068e0ec486a889310a20e3c02a8a2107620d1c86a889310a226540f9907e80ab0ec41a390d5112638cc428807900f601f402a805906c21a645e0907f03e609b457642658142028c34e826486c30ec41a38d2d21a90d461cd90d484db109c84f418d831a1db2132c4c50ed90946050809d069e450a0c6cba120fd046e5628ecd157102a697b80ca806b02ec59240218dfe063401a80210152046c56a865307da180c31a86330416083c220844300ee039c297411b84ca1bfc0c68035004202a4116860f0be209b4550811b0a56401c2bf85872ad63bf40ab8b6504a2057a08dcabf08b62b8c28089f914622b2c5a78f43023626d46f181bf038a23a437e86fb1c3909b60c68ae315d21ab42f88265157e1bfc010852b084e185c4868b8d20e5099637f818d006a2b8c01080a90db60be43298ae915aa2a8435685f104ca14ac3a68d950dde43ca132c0a90dfe0be4271418d80224fbc00880a9004206341b08808831b02a4526826d14f5008637f8aa10abe293428e8bd70ab202a40e28a7b06ba09b457180350236301c547802115d21f0c1328a3315a9008605486ff0abe293453d826d006a156428e8bd71542071408d8c07151e008456a818d032b16aca2c8c1c831b17c41ce8ae30692071422d89bb1462311447d89031c6e21cc71988e71b1a44e43f2848b19d245b427e903f0df641344be411b95963d0c4da8dd1188902ee0298005031a08b408d8029118621f45f883a905fe163c49f829309721f644cc882f1142065405d800703a2396a108c65918b50636029818d00062b9c61a950f1d9d065608d887d29c6504c0e88573017506365f8893f0972046c1498029031a230c43e82ff079e538ca0981d102de1fe44948195114215cc71180ba832b0a4c30886690d7502ee08d8bf1127e0a4c1d484b9118600a43fc88610fea20fc3ec882f10fa0bfc1038d0f2a7202ec0a4807f032a281a0d3c0290fb21fd44cc882f0fa2228428b814882370bfc0d388c3031a2fc41d4893f097230d419280270236183c0bc8837186a339417f887d17e2067c029800328d5069e08d8c3505fe0ea41928bf102f224fc7258003118621f41b285210166069c3558289033e0de40ca8573029220b440880df06a22b645568ac70c061a1c19841a7816614840bc84b9004e1f6440981dc823730d417f83a9064a05e40138e4b0236148405981a703bb0d2406f41a797e20ea449f84b900a6230c43e82ff101a204c41487d922e20a240cf8ad506f20f5c2b98148823730d417f83a9064a2fc40bc893f0972009c72580031186228408d8351019e27c4568905f2b35046e17f88a117e224fc1548661186a0ea419281790972009c0c68053118621f40d389e515aa47dc144819f06f202c42fe85fb0faa1f5c417881310c2046c2ca80de834f2fc41d48179127e12e401388c310fa0bfc8b88d390fb21fe4417881310c20da4a9c85950421063600188c310fa30d45f883a905fe24fc76590810972063428e81a70ad216640ee8e4b064a009c3ec87f9102621841b483511e7907760d3887d17e20ea40298ecb210224fc25c88c30b3200a43fc8861133a15cc42082ff1142077444341a780a6) (q (ReplayFast.packedGroup 6 0x15b20bfc69b02fd25264a487b9002227f47918b1891bb2374757456d8a0215b24dfc0970e3226fa506ce17204d010e1ef804318a528266758b02940f04e455c4a05947e35ac5494a01888213724fec57d002a442c3d9441781720f3c88b841693f316ac2d8857f158d1d3e2a591450e9e141236bc4430dad07061f281c093eb0a7c31c49f1926a23ec64089ed1a6527be9468a7a93db06fc42b40f787ae03dc31449c58bf21be4615879b12e625c46c687ff0c8613444b142b38bf21be4159897521a244b415d89c528650ace37c8e01167e1cdc1598d2e8cef057c33b408f849e023a4f2c30913ca005236bc6d70c7527a64dd8703135505464f4912302a127a60a8801f02ba024c18489e587ba103a250cbb5197505460ae8583094213740d981b102a243da250c4dd012a4e640d990f7094201cc0ae83990d9a079c0ae93a10a5614cc0d881b313fe04c41a0408f811e2b624f0cae51a1e2b420a8c15d0726464424a8cd702a201da4eed3cb0d0a1b324ecc33f067a08647e542db82120b6c97249d58dfa3f3a4e8c10d0195273635586a9035d272655d945b0b5a003c56349c5aafa24ca4cec57b0fb6164412440b5816a06ba4ccc3af24212656536851114dd25f63c285f1127d25be31481ae927f2b3c0088ad2911710cc5b986170526222a108c3d7035d00d62f8926e806700cc01a8210834f00cc01a81a68def00d437b491b806a2662486c03523ed150601a854091fb00cc01a8c5c904f00d441348e1806600d45ce480b806600d440546b5806a1ad205fc035006602fa1c6c033006a0e32215c035006610aa465c035006628d233dc035006619ea461c035006627ba2e4c03500661722254c033006a12a2145c035051522d6019803511691cc601a87308b0300d42c048bb806a00cc84d45e5806600d42f24659806600d432c47fb806a00cc3fd4673806a19ca446c033006a470a135c035006609aa445c0352a3d056e019815a89b300cc26c4133806a00cc09941f1806a07c20bec033006a05f2444c035006632220c3c035030d221e0198d2690e300cc01a8bc2889b00cc01a844c90d300d4019926090bf00d480b4439806a10e242bc033006a37c242ac03500664752420c033006a3fca370c0350dc120de01988ca901300cc01a8d74900300d401994ae8ffb00cc01a8fa28ff300d40198f308fef00cc01a9218827f00d4019813e877700d41dd47f5806a00cc97347f3806600d47ba47db8066404a3ecc0350066472a3ebc033241907de019803503ed1f5601a8bc68fa300d46f047cd806a45d23dfc03321191eb601990208eaf00d481147538066423a3a6c035006625ba37fc035006632ca375c033006a4142372c0331e690036019800c8db700cc3ea46bb80661f32343c033006a3f92334c0330fa118a60198b1a8b3300cc01a8af689c700cc01a880087af00d401987fc87ab00cc01a87da871f00cc01a87f6810b00cc01a808486c300d43ec4251806a1fe2031c03500c5092601a87f4847b00d459041af806a337a0c6c0351b9d00f60198ef0807700d401987f28073363c6f74037867e06bc19d40338066277411e818d007600f401b85ef0bf217c44f489e508da00e432586ef023e27e437c89ed0c9e26543a9877f049212fa08fc7b10f5e50a42ec4037807600dca63891b10ae00e44f289cd04a2531c01c89e512322e3411e835d13aa00cc4ee823d031a00dc01e8bed2122276201cc9cd12362464614836113b208f40c6803313ba00dc01c8f7b146627144e480d9023d0d8642b823d031a00cc4ee803b006e403c5f6864f0ca60d144f68d7f13910d5673185d8847b27c411e834b139908f64f8803313ba08f44fc818d0eda255459f94c70bf2289c4f4423d847a27540c6803b006e00f43b58955116e2cfc23d8f99184a316c32584f313da27a44f286ef0d8619443a8423d847a2722132c35b11c108f61aa818d007600dc01e877112aa214c45b8b3f047a0d846128c5b0c960b744f689e913ca1bbc361875713aa13cc23d418d939a09944fc818d13e200ec01e834b16ce1db44f2894f12aa2cfca63864b0bde17e437789e90ece30d4184815313a2014c1ce811915e214921b0c03b007a55921a8c44102a509963cb818d0f8a00f401d89f106962d9c4f287c10daa1dbc4a78955186a2cfc61289e90c0609940028e1f13a10996328863503e6387c67289d0831b00cc4ee803b006e00f413289e5031a27e44e6835113da0fac62b89f51232246c5c688572756272417c89d91bfa27521a8c9cd031a09944f2801113ea00cc4ee803b006e00f462d891b10ae4eac5fb86dd13910bc66c68c5a84db13ac314846884cb09944fc818d801e1ee40c689e084cb09941368797000a02e401989dd13ea2fdc2ce89d924b242549e5874a84db273413289c9007600dc01e801113da1be41a3864b16a635fa132c03313ba1ba44ec819b0b3a27d2019c26513c200cc0c6c58f13e900ce0c689f104ca2784288803b007200f4019826d13d217e48d34033802227b413289e10a2214dc01c803d0f7227e47a187bf006509b613289e10a2200ec01c803d1f9227942f891a6831b0634132c039007a003c4fc826513e216dc73e4265801e27e401d803d0b6e099447488e7167e25cc61289e91e2e301c05c4265801e27e42db8039007a150a128d3ab1391) (ReplayFast.packedGroup 6 0xfd448f404b9016381a001c09f07da2b243dc879104722b140258a5905d6027c1f68ac90f72000c560839b08da1a645378201068e46044498935130511b604f83ed1a0e2b221f6c04b14b2000c5608239158a13ec5374239809629640018ac100222b24537823900962964537800315820044564809f0f7a1c4c3d883ed07be02e21f6c3471386357c43784770d3221ec4c343eb8f7a0d9449c8620874706040b1409f8096027c0f241ff8b7616f40bec5a10b46084204fc76903fe027c56480031582012c52c8a6f02fa08e63bb8d5e82fb1da40ff809f004205f455283091dee012c52c8a6f068e000c56082011592268c54a8d5f0d721adc70f860b04722acc2ac874b0a5508e61d885b716f617220ffc003009605f45528a59158229bc10081ff1482187c54a41ff8e5605f4552804b0006196c61d417d82fa29bc54a851d009629640018ac103fe019c520417d80062b04010876915662a540be90c7013d05f628e864c826b1e7c64a83d307ad012e3b4817d013e000c56085f1026a2a9411689a3152a10cc280859f0b3608e43dc80210df24a0434c86b10e621e4c4348249073638dc4398e331b1a1fb45b98dfd08fa315c0e784550096222c9758628847305f43b48003158204d45528433013e17c428088a915861e84537878d0f2202e417f869907364eb49218ab3121e477c43c8cc5148105f63268135847229044418655158a2a540018ac1026a008486383eb15660be45644135847229044418655158a000c56085f1152a0d9c3dc8ac90d5a04d43e78d35156624d44849258826b08e452088830caa2b140018ac106ce1ee456486ad0b46168454a85010abe08b44d186ef049e1bf437d813505e22acc22d817d0b720f5c42b87e91a66012c4e742f1a4b239b439c873f13a654520bec50108b617b40be847b037e090e02587ed09c504d60018ac10d5a17c447d8e37026908e60018ac10be2090c54a8a6f06ba39e45f68ac5156608e401082f11b621f3c0018ac10d321ab43c68ac885e3116c2808003158217c408a83c903820f7c26480b90692445444988971c6e21cc7198d8d11fe122ca0a8ce908f60cb462085b900a9090e53782431566000c56089a305e22b1411c80210f722b2435681c5152a22245f88afc85e3090c5598003158217c44d180110f7a2b240108f4307623f4c1ae83c907a21a2c54a87ef08b6448410c82f10cf5090e17c855924b22b242138243158a1ef436e424380062b043568d9b248508e60018ac1218e2a52001c00314dd0556301865307da18cc2208136800708e401083a30f72000c559864d047200840188a4107461ef456287b9159215642a38a591b32225c61f8a94806315742a38c7300cd000e0018a95084e0e8c11c80210f7a2b143dc8ac91bfe22cc5f88053186202ac05c400388da2a9429b83a3047200843de8003148205540188a9482ab1bbc127860307160fb470f824280630e8c11c80210f7a2b1428087b915920ec474686990d3a2b0c30186330062194c52c4003874608e401087bd158a1ee45648bfb14b22a54a518ac30c060e2c0aa80ab0c7202e450780030d2224cc3ac446d874608e401087b9099908e623687970472001405c80ab15861c0c2fc8a9508ae3aac5594239847211b6552846d099b16745644239952a194c2368ac90f2e2fec520835d17de29bc5598f4307623f4c3458309187a08e4561446d87461da404f8a6f08da066c52c84cd152a409c49e87e5224a02e49e58e1f0c0a28740878779274d13363b486f9013d11b63b4862b013d0e8e1d18021146629643b4846d1592027c54a86f9099a174c05c44cd88da4c2c564446d946629641d1802108da2b1453794a30c4e12fe0558ac288db28cc3278f71148229bc327877f068a29641d18021134616745528a95201e2acc7a1846d15f61a6425f85ef0c061334561446d876207142d185a112ca257c4b4887311ce2ecc47f916d207e3254954921f0fea16621d1c46d0022193c1d18ab3201e19321d1c46d00222b2433986210746283452081c50c9e1dfc1a289a31466296453786e3103e224447c8a95190e2574826852d243e035c172879587ae16840d7462181721e5431087ae941b416c236c46d049e2b1433987b307922bb45208a9514662964506932695db11b4561824f158a4bcc52c8a95204e24d46c68f7b1dea2aca339c5ab08da2b0c5198a590ce602e449c8ac5018a2b24a518a6e92730f7c3d884ef161256a40d881ad1c7519ce5198a59134624e4008864f15923dc453783fb0746014c520881f112223e40e2904d0a5a257487a85ed152a19cc27b8598927328cc52c846d158a093c49c8f7b152a29042809027038a3b2249cca3314b22b14175846d049e2bb4559446d8c0611b45198a2714b22acc18585ab12721bbc3898ac505d62bb66aa8a9486172f2c46f830a92731ec449c868e86173d443d7830b0f6528d67268cc89463025c049857c945b49e42714a29a8124f72512c1c506a613a49a28122817f097c12d80be827304e460f45858b5616147a143e9926a24c46c68bb305450c2e1f4871d038100de185803694430e64167840e943b054c087802c943339b492c80cd2a621ce2261c7bd16b6130c270934e917b22f40d74a158dde1be4587802087d33bfc1f44a1184a224a435f4937956642b45498d35126e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcac73d80150bb226a2327c76d12b21f944aa8b3f129e30d418f917d06023dcc11086448c471cbc405818f87fa063c20245d3a19a191412481cf246100960128029047d14c638f85d889d314cc066862289871f2c91c890688e32dfc29743e98606051a13cc27916863bac42742f1970e3b32177ce6d1fc2455c5b641bb83760f4c44c42558cd22302129c2e908e108ee2198f06846706ac1cb42158e1a01ea0e5c149105616620c1c183039504ee07889d880f7171c64a859880d301ec034864c80f7011c034c069157a156417886dd14c601ec5258a9f009204ec2d5917716da03c42748823116e113c54f8a630ab201ec525900521f504ee03d8a4b00d22af42ac82f10dba298c1a983f115d208546b2879f02762b6a10ac9731042286209dc55905e22ba4a6183090ac214ac77b874a80d301a45698a9f05e22ba42db85f1224214dc85c807b00a204ec52589b703ee298c32a8215043208ca10ac35d0a6e00dc12a821504a508ce0348ad3153e0bc457485b70a6e17c49e982ef04662cfc28889751592314460394c283ef07142db835300921f6447b884d103a22c487a8673024634a407980f502f206340fb823a854730dc1eb9548827701a4178813b0ab20a8c32d8dbe8547156436e407b80f60bc45ba40d39f062bbc2d5844f1c2101ee1af80d3061201ec70f81c702122af461d855f05e22ba485c8b0727ca1ccc56d8ef7220a14c2069c2f1282d01ee1af855f00f63e0c57781091fda13ac19f809f8366034a03dc2f1013e01a45698ae9157a01ec2888b61153d01a60348abd153e0bc457493e505460c2461e8adb21fa1f7a151c06905e20a8c52593e515d202e4a618f1712f21f944f1434d811a032a151c2a318762e7a151c06905e2193c09dc94715c101a6034864f2252292c09d8457008d04ee034864f153e04ec53182f115d2027c32692590e7229e40788c0d0ce62a34411881d12fe2cfc5d982a315b504ee034864f06ba2fbc5cf4069973e15645708a9f05e22ba43e1877d0ca6577453185d3204e2a3449883e917662b6c3a386030d0a01a409d890a85e30bc482b86c9153e0d3455e800f000614443da82f129b223a459f8b0909861bbc3898e688d930d3455e800f000614443da82f10f7a19543278a6315a617c485c8de30dde2d6c49c80b91ebe29e2339c04909d10d3617887bd069a1c6438d85d920850d3617887bd06562c2a178ca9f0d922634007800307e20bc455e85110d9d0bc600786c90ce619341f88ae1153e292c4c680030dc60bc439a893312761ffc47f85ed0ada16ac4ed925922ee441420c874a85e350b4178871d0e3e00541a6925885e30bc4a1646e3849e1bbc17846cf8f6a28d455e46c9801e193400780030d922b6c12785f90d9e1ed455e90b90a22378a367c6c9153e26340188adb0bf2093c570942d0e6a24d471b95b31a011b2636486cf0dc639b4304860b01c91b8e92c873f069a0b2a367c0310d93157c54f8ae1001e000c55e89b511d222dc8028dfe8ce719cc5318a4b07e20d4c54f8ae1131a003c00188810c9a2af450c92591046109ca38467b801e1932339c00f0c9a003c00186e9157a14443da8a9f0ca6220ca6c88e711f628cc00780030f7a1b3c570462795ca2b6456f85f90de22d7220dc605083618ca310c85b0b3110560c08b1481db03b400185ad01da4c12186c8570809041e06a80db12dd03b618680b901da003c00240ed808e0d740838785001e1f0c32a8021061a02e41e785ab1106014407684150c42180ca2c865511063072310d1050172003c01085ab0ece0cc45ee849d13e604f479086ef0a3d105600780210ce6400c4b880bb13e50c360838785001e1f0c023830d0c4227cc20a867a8c43011c70f81510b5619544418ef90b06004c8c281eb21ca057a186c1510b56489c4bd85610d9209c4ad2869302be126c0b18014820f16ac083830d0ce6237c7a18627017218840234627861a19cc08385ab11be3d1a186c30d0cf619844f98627082b003c0108415001e16ac00280b906121d9c9e586b58c0a240220ad3e10552357a186ce79020f041c1868e770cf50c36186800f082a1e142ee94a313e519ee3158a56861b1054330824f0cf602e4186926500411056339862b0cf61e1435a8f430342105235ac6730b560c2a0d0c069034119ee18681070b5619ec35a86730ac2249a35ac67b001e0084023877d0efe0d149ef86f30c5642b40e2835d14da295c17589d68cf716ac5e58f428ce718ac55b430d8d32041c2d58a070d3a1ab43158ab7156a0c3430186350c6606847a187af25a21c7485f462b8b6e16b4010800f00050c362d58ab7156a0c347a187b30f5e0f8c38e89fc820f16ac3158f43004216dc3398a070cf61a6434e86ad156e4f84083830d861a30f233dca07004216dc3c284150df2281c01085b70ca62d5c4f946738c5600842db8f430b5619543278107008e295c55a8621176e357c4f9462b801e189e2c780028a5b0124296846d144918860a892270ac225ec36482712b4a0c3434987c924fe402207bc76b12aa333c95684b5086e03dc451461f998e34d452945c9873607ec18f43ed88ca3a5a1a7c34f07d9151e1e7926e89f7094443644cd957a10542c7880288db206427143ed84022f421d9c01d01810a863788963207a1ad4599425584a60a8412a42398766) (ReplayFast.packedGroup 6 0x59c80a422f9596000c56380531506056c5648ac306fe2b14011834b0eda255470089d512b21f944d19311094a08bc37782cb0e6a1cdc0c484f910ae1c6c4cc422f80062b1c0298a831df60efc1cd8acb06fe2b141a5876d12aa38044ea89590fca255c6148b3f129e30bc11785ef0c06182456080ad0c2e18644a9842707b22a948aa85330632039452081c51dda04741f0c1990e350f662cf8854845f014c5418c83164d008e0ad8023152907a60018ac700a62a0c6498277069607a2051c05315060b2c18480a283d307a434785ef1ac61edc2ec8ab283d3014c5418b4300f2314a011c02307361a643c98ac880472b0c5648acb004612e4117402380062b1c1a5876f12b21f944ab88ff12aa2cfc4d1899903860f2420282b500462b1464081e9033a05e45cc875f06020c0c25540238e26008a117c003158e2b0c564805315062b2c4d183d9045e2b141bfc7130f760dfc3d8422f86961dbc4ac87e512aa380428085ff045e28421ecc003158e0d2c3b789590fca25547008ac31592014c5418acb13461e843dd8ac50a0207c4117c7cb05d254ec0c786fd0df61c6a0f8c0632059056e0018ac706962b2c4d183b102b62a543b7891f129e25544ac85a30b422fc47008b3f0fca07c48408cdb0a02092411e8b9b0c46381c327891b0ba507c60018ac706962a543b7894d1952255459f894f186a0ec448f86990b42168c561878500a62a0c5628713045e07c404b827707c2324c34986911dd6238a117cac3158a1c4c0299337150507c60018ac70696268c2d585d91566177c81f845b0eba1d8428a8649063e491c149896e836f0c0c334415b82b6000c563894f17e216844d185a315f61aac128886d03e220444e6888508ee0ec4abd89590fca255c47f8c2912aa2cfc61a851d0696014c0db831f064e0c0c06f81c51dda488496183d9010206740cc8673106d06de4d18003158e253c5f885a315f607c441f88110b421aac11e89cd12b21f944aa8b3f129a0ec41f985f9069606dc1808303040e18a49618a9508aa190c6388705045e063c2cc41b788ee0ec40018ac706961f9c0db8b9887e70fcc687468b8cea16ec2cc4675929e25345f88bb300761e6a308cac30bf22b2c2dd8ac30e061e742568679196a502415f8411091222fc3ea45fb8c8a192c2fd84628bff10cc2f8876b0a0234dc66789550402080c45b847d116a1d5c9c745a989fe414a290c52b0c9913d6517933704ee1762050c2c30141026604c863489a7060400d44ab8cb2190a20ac0e506c50fce5f9815a866f0cdc0724045861201141b4c41507310af628a88a0856301cc221853317023464061839284e30b640d984ef0029072e3ce80a18576072a03cc27704e2028400a848f24ba01e20e5c6710cea17fc25584d3034f22f4244415b82b60c3a0c5c6b7047905c62f889c71185056e0018ac7069629ba0a4c39107320efc58a410586120b4c16b8163072210541a1409d882a0e42029c2ff073a014c1b2809d0d162b2c1e583cd0792000c563834b0e66253c61a832119ca255c47f80bb020a0bac17481490b561edc3778fdf00062b1c8c789a3097205e448d8361114223c429085a8820b0e7439989590fca000c563834b080a179c082414987e60ba40a441058e66253c0c5809d07960f340018ac7186a33941a582ff073a0c844ac87e512aa380443e8053134610140b881c5020a296469186e50e7638f417f8d2306960e7419086f10c461bec407885b10820da2082c40502e2183c4d1822d020a0a4c142873706f2056c40541058dca1cec39e8623105620f4082418b813a0f2c1e68003158e0d2c17f839d0e66253c61a832119ca255c47f89551c0221f402989a3158240ec0fd8203029205c41f986e50e7a1cc4357861110b2228434d95390166069a0a4c9a3016305e4367409d873a000c563834b0e6625643f283ff05fe253c61a832102e2014c7df83fd2476339443e89a306e636240e8818b01620ac45bc8149105a20bc41f8361071e081c27a86f50139014e1ce82ff06ca000c563834b00a62b2c34584a11bea3c5c5dd819707fe0ff425388cb101a1ccc4a78c3510fa0c843a68d89038607144644197873a0bfc449889110e621f419083731b120af40cb80b102d6072a029cac506ca1c7c2d580528e3f1c7c5624733800632ec563471f80062b1c1a5876d129e02ec2a18ac887c7219c176415b81624322029c003158e0d2c3b68a83129e253405d8bb315923c5c5658a830f76000c5638e630a861764559815b0f621c4c5618a6f1976014c22d8a9482b729bc2a181c10792000c56387bb1cc617645598a8313460bfc1a5839d197648dc4a7894d12b230bc61a87e519ca48ec1fe82dd07c61a6436a86c515822b0c0ad8f070e3b12d40d7454386722d1c0e04053929e30d40018ac706960bfc1ce832112b21f94826894d195221f455980532176150c38e87b10792070477683730992097c0c3471d8dde43aa029c003158e1eec5648cbb00a6253a342c3df06121c644d685cf035a1a12187c0030eda2b1a0b4c30f02d1189e9f486268e3702149c643898ece1edc34883890d221a3c9e481ed03be110406385568dd3280429246e38be2316c1968a2c8d9f1b942f646c98caa220a1f1cc11168d0dfe1f183e1002a1c643628b4709ce1a4c1bf878e8d0b4dfc72b83428657)) (q (ReplayFast.packedGroup 6 0x245c29940c580221ee4062411b82761a643c9839b0ed2311c243856907663d0c08d86f909721e6c4b98d8d0b220b0454b899714d22a4c39885f10a221d244329173060618a2160c51d0f3625d470085010e7654ec4bc87e512e63634439913914da267c55a8701204e0b8c0d7836123ce448442183d7102608841e98007060207ec77681f781be0c9209dcc470bbe1da4243856903560ecc08d8f4302763724549413b86121be43cd89751c021cd4280861f152e04a41ae813a82371da424380110ad22b3c26d89af14ea2a6c317897d22420bbc55c811b183e14446f281f711ca0b0469c8a4514590ece1848ef724b215843a542ef889e4f5c8bb8ab883571da424380110ad2093c0d58acf09b62a6c3178ad70f3607144b989771c6e239c47f8f070bda109c2379259023506ae2b4801103561e4c1df83b305de18421d9c793262200441278769090e25cc4b889750ba636343ff8e0105f2508439a8f4309e63ddc9fd866f226611fc21384c68357004412783090ed2121c2b48e870bfe3d0c308897312e225d46c687ff1c0250840d593fb2266109c25b41ab8bfe3d0c3c580111d0e093c1848769090e157c7bb93fb0ce246ac899825907ba109c1cb853503560eca308c5691e861da4ac784868bff496470f927d087a234a2efc0110f421e345f28e8706123e9425bc4b70a65174e4ba8e010c3d12de4ff8b811a9912ae05c8a8a890f00845734481890e12044b743ed8bce15ea1a7c76f00521cac10181fb040225347c089590fca25345d9894f186a142c3ed85170a3221ac35d86db10260d3c547839d24420c840e281c301bd0d3e2d88215842a1e6a19bc3370a5d0c3e1a591d084cf217c35e8999038624a41e983d1216602120c7d0f5035e05e467c4177840235641a7831f02ee1cc2029d109282a06ba025c2eb1ee610140c781c30dca012a011c50101b9002e37d92b28007000c5638a6f0696002c56482671586014c56080231346168c2d0830f129e25346118bf117661fe495592a907a206bc40083d70e1a30ca133ca6f00162b240018ac70046268c045c3b106961dbc48f85a30b42253461186ab17661fe411e92a907a21a2a029c05301562a0a019c6c30c061a44347927f2735002e0018ac714de0d2c0298a8300461ccc4a78955129a30bc61a8b3f17664aa470a8de70b32216c04585f107da19840058b9518ae1bbc56286c5082600cc18081fb100a4bc413344138c16342a019c02300062b1c5378733129a002c4d18bb32552379c04585f106962d9c0298a8306120fb470a859912aa2cfc20987e7060600cc54a44139346104c35d8ef701590af63e883030579002e1f6866100062b1c045802314de1ccc4a68bb32552379c70a84e3103232a44a78c35185e1e144d1800b0f3e1e6c6e08641096e12ac5168ab3097f1f6486144b78be20d2c180802f03f6490497881790d0212dc42f400b80062b1c045802314de1ccc4a68bb32552379c70a8599129e0d2c2db84bf000e002c69c816d107112fe01187971e86000c563808b14de1ccc4a68bb32552379c70a84e3173616644ac87e512aa2cfc4a78c35185e0d2c4d183f3095626643ce86ff044112ae10c8a6f0e6625345d980030046379c70a92a900a62a0c1e48309145a0d0c19d822d249d0fce2f8834b25e2130c10183030f321a0435d840918bd0fb6045802314de1ccc4a68bb32552379c70a859910b6255459f894f0ffe30bc0298797158635946b08d2f23161842045c003004629bc399894d17664aa46f38e1509c62e6c2cc88bf12aa2cfc4a787ff00a62a0c3cb8ac101163d0c1f6879d07920c240558ac30bf20fcc1fb84559a5e103611081d7001633f21fbc22d06c653021f9c10920c60d0a1f6c0231582014c5418703097d022e5378733129a2ecc0298a8300062b1c011879f0f3635946e083c90dde2b0c562830919e61b143018691239a01e41c99311097a3b94328808a872b34943ab80fd075a4baa029c05314dd0dfe1e787d707ee20ac11e828321ad0ce61e78bd3242e3c5a011c02314dd09560818b2c82b71d7430988d8816712d421b40a38f260e6c8aa402382b62b240018ac700a62a0c1a58acb0046198405180b3158a1db434d895515822cfc58f821904a90cae30286de84ab0f7c184834322021d9c0a486052a32043c117d191081e39ac0f4ca312b2d069e12a84888167014c0d38a82814719840018ac700a62a0c1a589a301660c0c0518ac5034f0f7c3dd833906561a143d840b380062b1c0298a830696268c9818ac50eda456437880dd0146253c4aa84ff09f2002405987ff1c022e644b1844b075e069a051c5f90eda1bc406e894f12aa13fc27c87ff167e258c3388dbb163e104424481d704a9008e0298a8315960f7c5658003158e014c541815b15922b0c011834b0eda253c61789a3045e2d0c05181e9075a0ebc3f886cb0da21b4c56085f10c2e18642138315114210341bf85150a1e02b45598aa50c120fb459c8a1b0a6609dc391839486ff17c430c81fb0c2e18a438e41e98146000c563805315060dfc562834b0eda255470089d512b21f944a68ca9134607a43b0830106064cdc27a85ab156614f429f87d1037e06641ff41e98146000c563834b0eda253c6178b9907e6115455280d510aa2b0436581e888ab000c563834b21be455463b8ac087e7) (ReplayFast.packedGroup 6 0x2a5a09dc01100d2004c1e280b91a7e2efc13a82130f7a289a09cc1e30535046e3108262810f21848c5406d89ba367c09b403795e214aa016d0bf0a65006e5349027149d004e00d8c07003601b418480eb006e0d7c0168b7f273a006c075830900da1d9c01b835f005a2dfc736815700260d0c0f5811a805b00dc00d80eb00d2021c1af802d061201b43b3800f004205441e483db002a46ec0ab8d191cda03b4297813b0a661de43bd8427088e288c03a84c10a9640e4773408780360c24036876702a2181c302845702be021c302860702be103c51886b4810f0f6c5d840378612006c0368767006e2fbc5839258806f006c1848767005a00dc3038605038e544433b853300d900de016801b01d601a4184806d0ece05440e3803707921fbc0f5860d257e30ec0d28086806f006c0758069001e198c07682a9061201b43b385ef00421c9c75a89050736185c2138533024e346459b402d80da0d7400d802d17de0c240a88ef9187600dc3b3918503d646ec0ab811b8276057a01bc013237500b63298655010d006e184802d07be006c1ae8fe91e060cf401b8043881e2c54020c0710302123201bc03700d200b41f583df0612006c1ae833d00da3c0c77b81552a324bdc02095110732314c02882cb12960e6c3d885330a5e109c3ba825703e61c944fb86ad041900de0cd802c803700b41ef819b003600dc5a18cd70302406413c403780da00b4184801b1dee066c1ef8767006e30f45bf8e6d0a660e2c93e822b1dd6010a00dc02d07be01b4184801b0ece046c09c810f083a496209cc1392a32004c20e8126827308bc1cc411b805a01b4184876703360f7c19e835f16fe11c473685330ef210745e587b10d9a26b200dc02d07d60f7c184811b068608a475d8e3b03020a9400d411b805a066c1f583df00da0c240778dcd06be2dfc08d8e6d0225046e9cb81b1266d03be0f383691d7500de2af849e805b01b40628069061200dc09c81491dee1d9c01690150f26039c5118532805b01b408d8559018a01a401b81390612052477b846b0f421dd43bc855f00a2176c7a1801100424c440b4802d01e2004c020951101de058c00a85330dde123c26084f082d300447f483bc829301b418487670022183409d83bf2b3d046e0628069006e04e4036800302920b442ed811a829301b4184876726e2183209cc0c500d20044184806d187a008422b8f430272563c1ae8fe917f6194c4b9897700a2363447f933f20c638d209cc0c500d20c240088c3d049e000c0108f432b1e25cc4ba8d8d1c0228a410c81490a2204e20a4ca571526409c55c403786122d2401b413980d20044127941900220084ac789731b1a25e43f289751c0246f4514813916460d7c813834705d6087419d8a99132e1cec1e4831d09b104e630f8b230d32409c175879314760e6c4ae4037827201b406280690022000c010814905f20d747a185db006e0e5c7d2810112e6363408d806900220084036824f035605fc9fd41498042000c2d88139018a01a4010800300220e5c0a4845302d211244b88c2f12ea38043ff806d0a3a0bc45278a5f14b6262c37c848b14ba1a6c46e82a1226505a63058168829325d470089710ffe1e4c0a486d30c16085c0b4444986120efc1c08b1506850e5e679958e85e304e4178860b11e6114c0b442f1818a01a400880210612563c4b8897512f21ffc70087e502920e6c34683990792135c77683471fde18ba119c1ef0ecd05267bb80110f263a1c119413986125642094c3091dee1584087410589e20052077c003119e04a455a8a571526345455c40c58b1e000a036cb9f00da03bc008824f05d2031455180471eaa00843cd9295152103be03680ab220a04140088047000603bc1e483df05e20084053823b0df24f5a077c01101de011c0018309161e00847a180a7029204e43f7835f0df243fa09cc0ef008e0c2410c822b04ee30b42f786f90271052600180a702521e6c0788973067a0d0c473835f04324fb45be90fe820b011c036910501de0c24377810504560bc41a181490d121d9a178c0470a72000c1e483df00423d0c3d1897311ce162ca93410587b6041211dc2f1235901b603680ef1c3e4f2c302810f143a4e9c3bc930a80db0044077839700da196c11d439781de00440238003049e162c5a6406d9c3e03bc168806d089108ee34c839704761e843bc82d08477004412780ef008e000c0cd80210b62563c4b985d31c6e2b3c5558ad704762a6a1cbce1f002203bc02383090efe1e2c0e384491d0e2c541cb891526bd11262b083dd8c1228721dec3bd20f24a6a077cb9f033603bc174c04705dd0b4670f85610c12043caa988f483371ee43d080c481df2e7c535801115560d740238309004203bc5d486f90f421e6c4b9897512f2363470087e503363bcc5538a9123ce276469a8def04321a6455187ef0f2604241e4839b18b1066e5d4801115561be43cd897711fe1dd40cd82d10892209451e419b9752004455586f90f3625cc47385392a4d03be18480030042004412782e903363d0c1778aa9154604a407880ef18d50ba6008824f000600842d882ef154e266c5558aa9002e359446e8c05226625c44ba82e907671ffc70082a085df162c00142c1837e0f4c1ff42338022093c07583090f261a6411982590ce25082119c233072104ee3b3841d0a56))) (q (q (ReplayFast.packedGroup 6 0x60405a86d9017101ce075933701da0054270830907be010c72e8ed90171010e1ef8309001e010c00880f101d64cdc2d580ed15ca0f7c184800f012e011416782691b9a0d1408089452a322c5403984a302762af495f8d73025a4254557413b801e000c2a68a2b0c61040600783df012e011413483c701d6003c04b933700e6128c0078a31021e1534515864c81d70f7c184810101d604ec90e840e8277003c58a8071030239ac517410181da0f7c184800f020204e61c884d30731040600880ed05a6005438c84ef044503d600887c681e70c0c24040ed87be003c04a809301da06c40d48045266e410c4f2813903de4e5c3a087430c6903b61ef8309068603ac99b937f035a395a075c01106120f7c19e8345068608645728adb0dde3002069c0110dde2b9419e8343068a40ba03cc69100f21a3a05cc011067a0d0c11586ed048a1d543e340b5802254a2053c71107aa24ba033c27707b60d62028ce1f061200c4065815f02b217848d94049949a011e2ad8fe11b5a042470f84eb0842127c018c30903d6323c1a140218eda121a009c4910023004428e82e88023008402880110092003c0aa80028023008400782f7009201440108031001e0d74008801314661934106842480630d74084855d15de3e0c1368780804301441ae80490022004c05c802103362aac53580470df2000c6068a3d006215740698aa680a3004c05c80050092004403381491555012600880130172012402882ff008e14e4053810101d62a8c7aa8a91008e1da422d8c1b1b0a19346f58aa91d8a282c24340a78092014405a8bfd0092011c00180a7002602e4028839d0092011c001853905fe004431580eb1556266c51e8ec5154e07141a4826f0ec6218c43288790fca2cc459f88fb06423dcc24580b081d7012417440b5808e000c2c58047000600442ea83fb154628f40798a5480a30124535805100d3003c177405193e6012453580130172008478b897311ce24b2024c011009201445368a7513e629a42808069004241ac3234069802229d42808a6d13e6003c00189950b1e28d403481c50f720d9c51b4051809208b4008801301721da4028862f278e2a6c55c8a0727ae071405a8487001e000c2ee826f0a2226d43dc8a3511ca23a451984f7167e2b3c58086e2816b0f3c7e94051802602e417f8049002201441b38bfb016a00843e186e700063d1478b897312ea38dc4738d8d1c02323407589b52aba00d454b40eb8df22a4c3808ab50a3e262481e814302820e3205ac04900a203b41b34051802602e417f804906ba004402880b5001e000c0768a3301d603d451f899f140a2a4c3808ab506920e740e288fb120621cc6c687e525d60c7c2669115209a10140f981fb07920f2c16e824d142a196415640f585fe144409d8a3b132e2a5c07a834904de16441ce81610be21abc3588731028a22846c2823d0c52244c230821f0b3104ee2888501136a28d444f83290be20f9a07ac51105fe28ec4cb8a97069207141378591073a17c489888651b0a12d44498461061903ae024835d14661e0400780110b5618ac7c9830b265206f205ac0490022004c01080b501ea000c07581a1027606540f1413b802602e451d8a932aba3fe207ac0130172008400885b103c6303451d404980923e940f280ed801e05a40014049802603b4024927281db03b431580490022004c05c80211e2e3f4420b40f38a22004c05c839d0c5607147f3826f18921644449889710a2239c47f85bf134243d422f853f01e622ec0c6867c81db004400980b90ed229b452b8ab90a76012424340118022085c09d821d0d9202d6010801300d20f1405c86dd0ab203b4117898f146e29a453689ef079e32b422d89710b1e1d8428a8d5117e221f407a85a3033e0dd42d080b4845f004c0bf80b8843b04ec0f2c01303c904ee10b87bd027615642af8e79009104ee3de82171c82195409d8fa50091085e0088b9e82ab0be40aa401980322a6a0dec24f15262ad455b8ab9126e06f469a4213801e000a106c781144e158a0f1c6f9059225cc4bb913911fe28120d5c1c313d906962c6899c817f19c405f866e83370be414b417f9e2e02ec4b8415184b621c2024c00f002602e40248a5714da2a4c51f839d02a22ae498c82eb1fce1ee444a87e10f190546007801126310126007800302a2066c024817f0c5d01260078003136a23a459f88b708b6144400980b90b1e01a400887b914be29d47af8049127e11ec7e48f6d049e32620cdca9b02ff00440aa4151801e000c0aa872b001e000c288801301721ee40a88a53132e28ec5958fc9049e252454c84c914d217e40e285ad073a3f9c1378893112a225c4738d8d1c0223fc3a4844b046243d42a041518e5616b428889b50a0223a451a8e01038a1e3434c8f1a82931564295873901e204ec03380130172297c3178a9b14ea19cc40f80bb00d21ee40a44067801e000c033815102d31ee40aac58f00d1019e007813b0c9a1ee4513824f0f1a1a641b78e1700cd054609d814880cf003c0018067256a003c001801301720e742c5952e8293403c22b865a827700440348beb0276004c05c85590a26001209dc01100d22fac0088069002604ec93980c5801e031209dc013017204ec5f687bd000904ee00980b9002201a405d881f06be4964213873901e204ec52d8a430ce6) (ReplayFast.packedGroup 6 0x28dc007950f23d208cc5d68a6c846704243b58955129a2cfc5d98ec3196908be53c834b01d908a62768e290e520b641a142258aae137c234422382120d6c19f421d8c0a181c087421795c23704076420d838a0d5c2f689bd0809004600883f683d7004485a41e7802210520f2c0111391078e00889f883c3004416d41bd80221bda0d8c0112235068600888d4833f004420f412b802204aa0cdc0110cad065600887a8831b0044abb416980224fa20b0c011287905660088f6482ab0044a2e414d802225b20a4c0112649051600893c482770044419413980220d8a096c01114c1044e00889b2822300443e2410d80222b62080c01115bd03be00887c081db004457240eb80222a72071c0110ac9034e0088aba818300442b340b980222ab205ac01114ed02660088a4880e7004432f407180222b42022c0110cb901060089442807f32540c3402d8022003c2838071001e000c283802d018a42e404c402d808a00fc016850700821cac330822d001e000c06289b7151a2b4c53c82ff073a17c41a58b990eda253c4ac8c2f186a21f445088eb0fca4bc4672850b0a3207ec3ed862910ba21ac4069539244207148a04045805a1c4c99b80670bb100b602285070e26003c03980970126517c05a82770d221a4c3b2860924560304016864c816b004400780030082141c2c78ae5151a2b4c5318fa914f101ce38985d90f6e01cc0e08011008a010438984e509be19743498755053226fa039c5d90e261edc2ab832f066a1d9c30583dc808b004400780030a0e01140398070813b03e422f86db103501ce2c78abd0f6a1dac2889252808b309c2838073008a003c084876702a619342ad80e91e7d011600880450d32141c05a80c515ca2a34525809d1a7902d60228507001e000c4fd80110e260f243db85d9055e16ac02085070d32309c0b3800f00060f3406289b715ca2b4c1f88a4b0be20d5c3b589070b1a25544ab8959167e23fc3f285ed0fc606bc84b83d6813b253c4ac8bf10fca482ca5d40738a0e309c3b2860b0c12027400780730bae043c5118551016a14cc32640b58022039c0718566813b003c086814d0196039c32640738d0617bc34c850700821c4c00a80c500222b941f2835913bd0116022871300e6309a022c0450a0e003c001809d0b1e141c85c409d8b1e026655e8b0d134101ce99b84f507461762022c0110a0e01ca020c7130c061b0c347809924fe0114020939b0f7602743b5894d1952003c00193190a2210ba04ec00f0006163c3da40439672104c13b80150bb2010a04cc71301321edc1ef871301321edc75186c30c061a3c0208a0f0c720e24a4240998d861c4c301811f0d1e010400785d90bae0b1c85f927f0eaa19444e540458c061c4c361868f24fe01d402086c30e261eec9cd404389321394081855680831b0c188403f8022003c51387bb00e1007601f83df0612003c020809300860d0c11482cf07220e646a681810039010e020809707be003c02282d304e64cdc021810f1c3e152420e852080870104007809707be011416980ee80830c2400783df0082010c11980b8812b0044ac04043881e03ac04e4041807e0f7c184800f0686010c112840f012a0a946a680410039025618483df007e0cf41a18225016a0914376809926fe176434280950af902d68d48ed92115026618483df007e003c00193370b1e034c5694075802201ce00780719e7a2b92021c01106120f7c19e83450686086401f800f04563ddc0f38ebb02720e641cd81ad266e1bbc0218ad91d122782021cf7717fd00fe008807306120f7c1a1803f1d7628bc1678ed904fa01d4038829901da0964629833d068a086402182a5016a189c00a86ef09de13b42ab876f01324a4c4aa40ed86120f7c1a1822b0dda068c30289dd002a1c6499b809589c21d5201fc30907be01cc1a1803f03ce0b3c1c3840e807f025418483df07320e6c039833d068a0d0c10c8043007e0bec15280b5002a1bbc27784ed0aae0266008809915b22aec56f8dcb153902663b78955167e28a201fc09500e60c241ef83990686003c15281392ac6004418483df007d025618483df0732060403983430086003c36c80ed0132040411585d9003e04e404a91b28203010c03980ed03020c241ef833d001e025c049801d08d2004400783631b5a11da04cc30907be0d0c04c822b05ae03be518933681330c241ef83990686003c30381e1027206b404c40ed8022060436c830907be0cf41a182fb0dda0d6c120863b01da03bc2b2847081df003c23b40ed8bb24cdc2ab871918f101ce1ef8309001e01cc1b4839080e701cc1ef8309001e03ac16993371462178c08740eb881e09f40388b1480e70f7c184800f017209cc03940b9a75e04e2039c011008601cc99b8bcb0172044413d80148173010c184800f07be03bc6e6834501721dbc4a68ca9263203c40078231000502e6008800f1e7901ce0088309001e0f7c0778dcd068a03c42d585d91e7a003c001876f129a32a47a79318808700441ef8309001e000c57280ed01d64cdc021813904e6079c2ec83431b9a2af408980f106b62dc2021c3df0612010c1a18a2106120f7c021834301d64cdc076800f00e60b3c1c88181003a0c2417d8097146211a4008830907be0cf433d8dad06c501ce18483df008603ac72e933701da005427080730722)) (q (ReplayFast.packedGroup 6 0x8140dc8487079e183c0ca810d0d3221f4141866b0aea1e4c1cd8376850706e424383cf0b62044c08686a50d4e0ba43d189730ffe226c43e85f30cf209842c881a506e20db414180ea85d3226c43e85b10e121c2c33386650b2208f42cc81430af61d841bd42838d4a1a9c124823d0be60dcc1ba866b04be09840a187fd0fb616642148451106108164b88d5c8373183c0dc8d050329074e0e28a4683730434080869b00e106ae00b8aaa824b043434e81008087140488489f10dea34d200dc58d0355003e5348125001e00b453a801b14e202d4021876d12b21f944ab88ff12aa22dc70093ff131e084c06386ef0df61bf408f85ab0b661edc40583d7079220f426181b905d61cbc1028d6c837305cc0e9411f8a02320408f9109037e0a0a029c6fd0df6202c1eb88a50166490c358872d00a50496007802d14ea006c05a80430eda255c47f894f27fe084c450850b0a2229ac53682e9089e04940dc8a6885df0bbc23141b98a2229b40dc81c5021228da177c8ab115e1aec10f83d485d3084c007802d14ea006c53880b500861db44ab88ff12aa2cfc45b8e0127fe263c62f832d0df629a40dc84fd037e070c42b828387ae074e3988d32837315ac6404141838a061a092c557165a16ac5348d6b146d003e10985930426006c0218283001e14440dc400f801e02d400d8a7100861db44a68ca9129e226c61782830f7629cc9ff894105d21bbc38287070b32138c0928f070c32074c0a08e5d14cd05064c78213060e19a40c88409134229b2092c213131e1a943538665047a4c0c5338141024a150a174c0b5003629c4021876d129e29cc1098941001e255459f87ff185e0a0c9ff898f172a317c0ec82e90d4a1a9c177930314cd0bbe4aa8b3f131e084c183819114da16443a4896e85d307647838619059a19c420482b9050a166442d86bb060e098a007c0b50036010c3b6894f0ffe0a0c981800e850702d453893ff14ea428c58e876d172a35b44a78955039e30bc70092ad00b6331c95741b994da06463dd83550a8502464da82128087024405a400f94ce0f34109814314e602d44c7876d129e25344ac887d11361f94021839f0742003c3b0851906f6098424085b30349003e53383a1073e226c00d8a71001e084c53993ff131e2504182830706d6120433c857b0dde428c2d58b4480870f340a1837706ea0ff41ff828304c21d8418381b9032212042bd400f94e602d453c800f078a47b200dc04300350b4e2fc9245274503062fc8705174d010e8d785930425006e05a8a75131e084c1278a690a021dcc4aa894d12ae380445b8ca911fe26d4536801b018e1bbc85182d3008616ac2f6858b038a29ac2ad8a368087180c348868f07121edc060948500864f22063c5010e6a1cec0638459023e16cc16dc4b90357164442b40c78a021cec171953b1c0e11ec23a860127220b6a00dc0b514ea093c534877312ae23fc4aa88b71c021404109801b045a06ac23d8475018e54ec39d860127220b8c16dcc810b6616bc2c88054818f084c05a8a75049e1dcc4aa8b3f035636ec53982d30c061bbc24b80c68357084c53480b514ea093c3b9894d195226d4536895711fe2554700844f08b206ac85182d3018d06ae280898f0e76047c2d5854e823f14042f6858d0355031e00d821314d202d41278773129a32a44da8a6d0dde428c301855305b618e41058767018e00dc95a401b842629a405a8a75049e1dcc4a68ca9136a29b44aa88b71c021404527811f00364e2c21386ef21461a6423a8603089e0b6e578868f097a0f0c3b342d38b1e046208fca4f14ea38f470386990dde428c3018691023e256c87180f481ff03fc00a42d18e6e12cc39d405b80ba016a000c301000101e62098078856715a42f041658ad20592156c5690bb5000e2c380028537160c0014299a9f6000a0afc15f00050a5e41a800282af055c001415d82ba000a145c5d100050a1e24d800284fb1734001427b893a000a0bec4950005016634e872b0de2140439a89330ffe163c1098013056624c45d9879b0b7a385449a8e33100e165c02c828702f909ae17f826a80b7016c1454025804a10e2000c0010b0109e6900842a84eb0d244764273869627aa0d1c6510345041e013810684e3054c4d2426f917223f2136c02b111909a63b580ec84cb543c243409fa5da027c111425b8afe000a127c34b012329a40488a6d049e096a048c357146e3d3408480910432089c13286ef04d24bb4645830902a62cfc533864b089e09b499c83cf2a1d09967a68091044e0d5c51b826f25da054c1328a7b1e761eda132cf4d06ae28dc132809104de322c59f92ed0612299c1138219079e34bc136805714e509be10c8357146e0f24199826d089e1dac4aa8b3f18c509b67a682270212155c9c38c090ed6543c5a0800281230d147a68357146e042411183410612054c134826d0aae02442d5876b129a2ecc4f783e526b909b61e4815306121d947a68357146e0994227846503be0704a878edf14e6434c790426987920d5c51b81090dde09c42ab84ed0ed607044a68bdf2a1d096e1a2853713e614dc3b58e7f129a03c45d98ca9068233241e4899518a2279a127c53713e60864534845b0ed625544a68b3f0fa509362c4800284671dac22d894d195243ac861870d0e1e11b2007c00f0b26000a007ca7306ae) (q (ReplayFast.packedGroup 6 0x2d406c82950972083a14ac293052a31b41fa420f85621cac2ce8113041d0ac62ce80ed0d320512107c59f037107a62ce80ec81f307a407c820b8b3a02e207cc00700e207a409280f900ea1e14077822d090e00fc04c81c50ec20bf40868699016a05a4180830306920904105820f05ae0f1c03b889907920ac216bc6a90d561a7404c81c50226059c4e682510c5221b4203922101ce023444980cb11ce03c408780d303ca14fa120c651021a0cac31a86d70c0e451444c82f505e60f2403b808d081d07a603a803f000e01c434c80ed03d203ce07c84872616044404c80b50692194408687932622110c274886f17663abc07941e9800e03b403a803f0132071403881130d3202e405a82ff0692036425581e903e605143c9872b07364c4419384a5186a22442cf83f5037107a605c81e9262508ae0af80ca83d3162c0a286510c7618d421f84bd0c0e057c00141c19c3e4cdca5584ed19a101d603a803f05fa001c0388699029e02d417f84ab003a387c1ef821d067a0d0c09c8241048e4c5431d414f842604762c580b880eb034c0f280750ec2043407c930302024194075403f800e01c401f80b9023a053c0e041e38b1e03b20e0c2fd01f20f7c3b386050c0e4bdc19e834306b608ac16b81e8829f0bf42ad8dad1fc2042427580b50bb2070417f834309560b3c00e8a2f1c3e4c44221814e823b00fc05c82fd023a156c08493a70ecd04760698115007e02e4243813b0ec204347e180ea81f3078c255403f8ebe0bf40038071021a044c34c803f00d2121c2ce80ed0972162c2cf87930f1a04440f5872b037203e41e483cf25da12ac0848e1f22020d0c302822b059e057c1cc40f985120e6c801897112f221f43ff87e50cf21f2c23f8345000604f41bb84ab07023fb204ec25926220e4201fc1150b3a02d400380ed03ca034c3b0810d02260bfc2cf84ab01f2231c492811d0202088c24384b90d8200fc147897312f2236c47387e50a7a132c281846f0a4e17ac18983f4807f0c0c17f84ab0446121c01f81e501a61c8404e88e712e60a3e0f5879a813b0c0c1808761022614f404e853e807f034c3b088fb11ee239c5d98c0b177a00fa08ec6a10d3e06ba07cc2ff09560794069859f060603b43b08007021a04741d6828f0d42040407c848704471eec2a186851cb903e6111888f01f20f4c0df840081f3205407c87f71e923a12111cbb3181604d208ec0ed02261a642c58213023a077625c81b980c624ac360411d8e56051201fc76101a6079401f853e81b7346429984412796057a035c47f04b5001e08e876100d6001c08681b9090e1a9c35285f30226077405a83010606400c4b9897112f2236c6c687ff0fca088c18b831301b6041c16083fd07fe09440d787f710c22dac33c8483082208449228c248447167c136852683bb121c08680b502260c0418183d307a21bac38485bb0f3625c43ff859f04a206bc430862904c6120c5ac411d80d612ac003810d0372121c35386a50be6044c0f583050a1e142406981dd07920f441e983090446026405a81c505ee0d2406c881f12e2047470a846d01f9088e08492ed1fda0d0c09680b5068a08641008be323cd077600383050a1a143c08685f30372121c03581eb16261a9c089900312e625c446d88731b1a1ffc0ee812d1d6e479c62f866910ba23048c58b5909a233f20eec06b09560c240dc848703d60774003810d0d4e1a940898099044602d2182c1b9090e01ac003810d0d4e17cc43289732006121c08681eb170a16ec2de85f31142244c432892116260f442cc885b05f2098c0eb8d2e85f3166445f85f316b233f42088cb485ef2f1461a822381b20d247de8d91005e06bc30a87ad0a4d01ae003810d03721a9c352822300d50bc60898599037a08f40fd8db68447121c2dd85bd0b62078c08685f302260f3c0f5900312e625c4432905910fa1ffc287822304be09840de422386e633f41d088bc832b0a2c13e801480d7183c0ca810d0d4e06e400386990d4a078c2438113170a3594287850d12e221f41e7859f035e1e4c035862883c70bfc05a40078c1e065405c81b90d32001c3c981e3044614cc803825b000606b40c0920519ee48a46a64223890e12ac1e7810d200625e43f2828304ba14ac111855b0132445c05a42238446121a141c25b29a2000a12ecfd71cc2550c14d41e38f260e6c243931103c60264102822381a603ac01cc10d03d600e468942058c1e156c295900704b609f463c8dac83c7121c08a81e307a60f44079820512e503ce08680f31ac9081605a834910e63634975811301d607ac8f38c5f248e19620f1c0b5069207140868899090d03ce2d581e3053612f43364007821a06e435386a5040a0a0c079800683bb03ac6f780d323ce086411140f3890e16c41e887a312e21ffc44d8973021a044c2c88361049202d441785910be607742b8917301e621920eec07f0cf209743ed81a507d22192003c2830c1e065410281b9090e16c408686a70d4a17cc089869905e212143cd897312e221cc3ff86790b221e4c1b08251073602d4409886104c6001c18081d1063e077419242f18372121c2d8860f032a043435386a50d361a646b289790fca0ba2108c1c3037e0842174c1130b221e4c128823d073602d4436859907a606fc1608401068e0bb2141c1b903d6121a102c1b9090e) (ReplayFast.packedGroup 6 0x2534295812702621c9c1e483410432061411dc76f129a2ecc3d58c3323de08cc8e94185a7c21e648f3418181c634641b3852a8293055c1b385330a5603a407141338292044400984250f221e3434c8b0302ce0e2c0c281810a66401c2c2838d022603ac08080d309560f3c78b823b12ea25dc70088ff0b1a04ca1c6c013049e0e320a4c11100261e841d981110f42004c127876f129a2ecc2a281110f420aac2d58148876703ac0808071021a07946e343a38a6611043128330874329b453385c11ed10e7e3b7894d176653242e08a811f6237d21cbca7314d2250c5364391890e02d406984ab03620bfc2a3438d8eda25345d982c882930524a5b958f186625cc6c6834b28150e2e0c281810a66401c001437ba00e49f434a4377a01a096a1bac18503020d9c29940f981f22d8a1b8caa1136a2afa1b7c3cf06db50eca64436b89ee16bc2f6436988762b8a12ec25d0a5d0d9e0018fd70535098e1318b690f250c1e183801284bb0a0c12e852a86c716b42d88abe86bf2a5c4da8ab486bb16c4a6443599b522a021abc2d929910d564fa853286a7040407585011d9234d219fc97b25dd0cd6071852e86671e9c8cc432f8be21bec5d34325833a46fa18ec5b11865099e54c8797135604443958266862f18e40f98d44862316cc2cc430d9eee084c3b9894f185e0c441868ad7159e291c3d293c104261dcc4a68ad7159e1a9c0e286a512b21f944d7800f040207ec2c88313849209443ed886d0fce0c549104311952e0064921430d8ee6255445b850108ea11f44ab8c29215225643f288ff1c023ddc063845901921bf408f8681248616cc25c85910bd20152185c101021a001c04c80eb0de234d4499893b0ffe23fc2b68962860f2f9c3cb811118f60aae3c687910556096c14d8b512a550c16143825a85f7055c17b8f0b02bd0bde13d86090d1d0b662d5825a85af036c08d81c08577055c14d42b182fa096a14fd1710b46230a14ac6290e610a263b58e3f199e253c4aa8203076509d60ab800284c704443c8425f8692026212cc01d151907a6076822f1865079e9888392839b1d1406541c182be0a6a092cd8f192d01d664a88e0800f001c075403f82a6079cab4400783d20494076800700e201d4243816f021a040437885f9042600fc34c81c1126a24cc49d893d11ce1ffc47f87e5136a034c0e681b903c201cc06d41cd8a021a7c35081130d3202640e2856d0bda164433c85b30b5e1e4c0d782db07360f5c15d84008383084c08685f902021bc41079027025a14040e09101084e1104120844f108e36ea0e0c10d02021bc4813812d0a02084c0f0823522020264302821d274e0714120844f08ce33446dd81c109da244c48c84ab0f6e21f447f81cd079217b42b783748483054c08782fb0bb2155a11ac6391c3e1e4c14f853283c307847f0420f81a6144444e889f136a03aa0f4c075090e001c1098071235e078a0dccdad2a9e3f820b7c075029e121a09fd46d088901d603a80b9007e001c038810d0d3207ac0b781b9027e05140f482078bf21e5c98581110ca2046c0ee85ab032a359417989710ffe081c3c98003262211fc20d84bb0cf213743aa825905b20e62103c15f0f2618147f5931083bb194408d829b02be06ee20d825a827f12ac003803f00ea05bc0dc822d021a17e40f580b9022637d41e7897312e225e482c886510fa1f9428781e90f0a07341b983750376097c14482610d3e1aec334813f108a16ec110932a839b0e7405a41bb8a1e0dcc1ba825f051209843d6866910ce249441682ed0d82100402f8ce28373043458980b882df01d405c810d007e001c0388dfb0956051458983091c3e4f2c302821d02be0a6c13e8195031a4dd20a2c0d303ca3f6208dc60716dd030e0618e1e81f30aec08d40db8c0a110431940c3843a0d0a03ac007021a00fc06d80c303d601d44bb88ff12e221f44b98d8d0bf2026407680710d3204ec07c84ab01d61e4c98884431fee325c06940f9879e03b43cb81130d321e4c3c6839b02220dd41b9872b051203e4259816f037103e688481dc813b129404e84ac8187036c07687970d320514003803f01b602d41a484b9038a03b403881130d321cac14a80c303720a4c99783f4818702d41a481c5022a04340b3816f0f2603e498884430a6634645c0915713fe030c44c83c90732103c1679369029903e605a84ab222e0f3c448887d02b1036e0038071007e04340898699024a1a7435586a90f0e163c2d18249035e0944408883f10da03e405a8115038a1e5c3c280ef021a0d240dd80cd0a66110422180eb039a0c7c0f9889907920f3c255815301b60904a9191910e9d07360e28877186a23fc44890b304ea3bb41e883d683770d240e2810d064221d443b8c35167e30a444881232442101411a8d2e81f314740868071013202d42fc807512e625c44398865017612ac8778325064207cc1a383090656081c0e680e502be02a203ac13b1ac900fe0038071041e03e40968075090e00fc04c81c50ebe04340898699016a00141808303095612e411b81bb0b5616c406d829a846f0e6c1d8879301d906ee1a987031aca22640dd897312e225e41e8882110e61ffc3f283f5080a08dc06b8249035e19a442c83d704c6120c33c4237824608dc1934295875a0ebc0dc420f807e026407c812d06a601d40e280070172))))) (q (q (q (ReplayFast.packedGroup 6 0x3844b9897712f238dc6c688ff0fca16342f684f3046e3bb420283c907a20b741a1833d05d2086409c8247040616d2070c309038a16c43628c950f3e1e6c2e384e307921bbc40c879306860cf407e93110272091c122875509e613042f6853311f60334258409780621e8408886c5006a093c04b855b098a30cc3778413066d025e12780310f420444362805106ca00d43b7894f129a255c61a889b176630a447f90a901fe32543cf879b19e60f24377879307364c44252818309ba02b40948343067a04e412382450eaa164427984c10bda14cc19484a7019a424c0178d4504060d840d7882f07ae051c26a81a480cb16440e290b3026a01ec0d7875304060fd46b7403180a200d403280970ab6387c7f08aef021213ac21082b300620634366409780a201942d881b1021a001c03880b501d602641a481c5012e1cac70f80e112e625dc4bc8e37104223fc3f2858d0bda42cc0748123019a14cc2138a230c3a08dc1018eed07a20ba2070ceaf0219025e003808f06a5019601a804701fe093c028876f129a255c5d988ff0f3e1e6c1e48e1f020a025c68c81ad0566132407080652081038654c8a3b00ea35c40e288c70b1a49c2032c24f0ede255c614894d176625643f288ff129e30bc28e858d01c2387c184824f0ede255c61490a900c9025e184839903de4dfc2078097056503862c690a914e628dc03a8591038a20340d780e10bda0fd40744105806a014407f824f0ede25345d9879b0f3e0f2470f830912ae30a485491e90b1a0394032c24f0ede25345d9879b1eba563c2f7879f079225643f2895711fe253c44d8c2f0f0a01942998427083a1a0430b860d03f6080c133866503de389c0d240e586123464072839903de103a07fc5b100a103961848d19012e245466883bf22ae155a028c365006a14743c280890b560a2c0ca82af01ca014456e8a7b090e26ec132804915aa2a8466981c5129e255c4ac8c2f185223fc3f28d610bda038c27b8cff07c22662028c03501120a2c0ca80e50b561e14028811301d602d40388007021a06c4147897312ee38dc41088ff040a026428e8349038a17b40748123019a05e429980e3084e080c30e40e988e63c1a072c7a104ee044419f86c502fa4c4a071d0f503e1014601a808904fa038c29785330a92401c5f2827502222da4943805081c700d40718ff701d2098c988843d0371038e04485ab049e1dbc4a68bb30f3e0f240ca827d1a320d9c001852b0a920c2470f93690062108c01f408986ee0a6c12d855b1a320eaa01ac13301fe038c01a8a7b090e09940858a8f15aa32ec1ce894f069e022201ac0e301fe039405a80d300e212ac17f83cf0069039609980e50d8a038c07f824f07421dbc4a7894d186a2ecc65492a317ce5574a628799020a0d3c50941058ec233246ce40e581fe038c1c8824f073d038e07f80e3020a29ec24389bb04ca042c5478add15aa2afc65d839d0be647ec4a791551efe2e646178c3510fa2344213851519ca185c0fd86a502f209aa071c0ff02664a5c3628793073632bc1c583c11ce20a74153837b0a6614ac066828301c609ec097813101ca182c593874304ae00148bd84ab14ce093c6a24105820a03fc12e80e30266093c3b7894d1766049c299900706ad049e127825d0a5203a45b494c913e650ec17f80a2820b052407540ff8266049c362879307364c441df818501fe03ac24380b501a601c408280cd0a66109c4da85f1041e239418c8bcc820b034c28881e5016a03ac4da8cad0be22f6c4c8820f11ca0f4c1e881d9145a30d41a38d8281ff0614156824f0ede25346548371049e1dbc4a68bb3030a2f9c95183c90dde3bec0c184dd020a14bc29980e3200e13042bb8277070e11ac06584f101fd041677d80e50209060e30484930d1d041607181831a322e048ab852b036a401c260857704ee11ac082418582fa000c0c0c2fb02ba25ea093c12701d6121c0a4c0d3007201c2093c24f0ede253c4aa894d185e30d459f8ca9024e29ec4dd8add15aa2a8455f85f31ac205241b1858d046214448fc903f016e34e43348249075e05e40c04149824e2b7453d824f0ede253c6178ad5154235842f98abf137625346548955167e30d428e814904c60e6c98884a503020334297853301c6401c08a825b000216ac81f8179217625ba0c0cad5005e0c846c187611992116c5c485b90dc5049e127876f129a32a45d9894f185e04cc032878503024a8c5f38799024e14cc213823b0f264c4425281848477109c34c82d506bd049e127876f129a2ecc0c08be725461e6409980650f0a0b0c07482632622129409384270309049e08a824f0ede25345d98be707924a8c3cc852b024e04c41a0821904750b0e066824f0ede25345d9818117ce0f249518799058625643f2895711fe32a44a7889b186a30bc099806506ca1e140718d190a56109c184839307364c441df84a5087a27fc056835f1eee0e5c70a861b0c2e080c13383210cca1d843f94181826605245b4826326220604297853301c6401c1b392870982096c1c0838502ba057c51889ad071a3e140228754871b0d6c5e741818292098c98884a5026601943c28181084e401c12d85ab030b3ddc127876f12b21f944ab88ff129a2ecc4aa8b3f129e30bc9fd861b1866185c14991e91aca099a0c0c181022a093c3b78955167e) (ReplayFast.packedGroup 6 0x1d9c0a9800d25d6290c2ad81091e7d00360ea803d001a1aec175892b10161cdc16886be819307544d38ab50b5a268485d803d0fa20f2c7df40b1a09a0e7417f89a71f1e3dcc28c80b10fb6012c2718293001502c60e8857306f1012e35d8629009620ea02bc021001e02cc00c8a85073a0bfc4d3824f042614747bb8acd00ae14dc0c88acf01921db45cc9321129e25544ab82c50a32145c06f8e01116e2cfc47f83cd0896031c6dd844f05de36b42d783290161037e17f887d114215cc6c440d785fe1f6c3fe885d074e0922059c24f00421db44a78c2f191a02cc2f880d6816700840078019049e02cc016876d129e30bc646895711fe255459f88b71c0230d4544827301bd010e2f8804281bf17c40168a89042629f4021c0c70dfa010a059c00f1eee1db44a78c35172202cc06bc00f073a40ec17f82130a3a30d4450830f19ca0c8428c851703f61f6c36d8813014e1db4435839d12ae256447f87e5209a48841ff83cb09c616bc05840b39eee084c28e8a870eda253c4aa8c2f0ffe38046b080d71142144454081910165035e543876d129e30bc6b089590fca25346548955167e38043ff889b042614743b08301060602cc3dd81910a861e4454085ab07362684118859105a612047d982bc81672a1c54481550d361bc469a82a080871404032832f0085029e0e18a02812f145c28c8e3f06fa47d434d81fb203a1f6c31484e3114616cc08f80b280af1dbc4a78c35172225643f2895711fe25346548ab5150a2b342d685910a220bfc672839d0a46234419081d5217618a440680df038a1f8c0c740518b5a015a00cc02100a200642b080970ab628247fb809b18f210642eb81030aa1026e2ad82550a9e14c45784043842217b42c88042812f00840288097003300640758021260604040388051001e084c08685c3025a011e0f0830a808708f4188401980320084981824f0eda253c6178c8d12ae23fc4aa88b71c0201441098a97159e031c0648043012d006602880470031010e2ad8561066d00660109303049e1db44a78c2f191a014400782130a3a025c00c80212606093c0288097061a026c2188042812f0f7c70f83090ac204a477b8fad068604e411382410bb20e9499b40438eda253c6178c8d12ae23fc4aa8e011846084c28080430b5616cc2d78097266d026e01083df00a2387c184824f013615840948ef71f5a0d0c09c8219095e090204dc0212606291c0e9824f0eda255c47f8c2900a20c34213809b0b5617b4239927b0a65026e1ef8e1f01ca14ca00cca9b1532006414440439c6a1a6c02140978dde1a5c16d873a812707ec34040898ede25643f2895711fe253c61786810c2e0c546d740538ede2534654853d08be25643f2895711fe253c6178053064a06fc6214075875e1cc2028c0212606003c1098051022603ac03880d3020207942888501136a116c2f88a3511ca378c2c68c2f0dfa1bec245821080cb1abc6954051804201440328a9700ae2ad2032c0212606093c3b6894f00a2255c47f8955167e22dc7008c35185e003c1098c8d06121d9c2f7806515262ae42c68c8104e60cbc06386fd042101963b6894d1952253c109851d0a22268411885911a7222849eb830300ae16fc22f829501ed015e666821280a3093c01093030eda255c47f8955116e380410985ab140e16b44cf8a932b4e031a024c5ab13e650ec14d83cf0411002600484110fe501163d08111006b1b143c98185262100c60af8a31081d008601a8031008a29ec243826502162a3c56a8013073a00844a78957173230d447f8ce5061e0d3c4dd8a7b0a3a1e140248089149a16ac0e280d701c501160188035008a014405a80710956015c1a283490132156c57781091f06113c27582b31aba17c40d9897319ce0d0202bc0eb095616c41e780b505fe14746098c0d1aba02644b989790ab62bbc4398d8d0fca113c91d858d209a17c489080010dc501460188045049e01447a58a7c80a300d40188045049e16c43b7894f129a30bc5d98d5d13de1e6c2c68993150a1bbc0288a8700ca28e42ad8aef1f0613ac66882b30126441402b876680cb1dbc4a68bb31aba264c4ab88ff0b1a25643f2894f186a071403289510606026c1a78a8880a301d46b08591035d011601880350a3a1e1404485ab0092011404c8113016a01c42558349038a0e7488b8893112e21cc47f8ce91c96080c0714045806a00c4024824f0ede25643f280451c4229f2022c24f006a00c43b789590fca255c47f894d17660224a6785ab0516012478b8045147101265758ff7200e0a0a022d105038a2544544897b0d8a0bdc3c98153021e0e6c1ff820d07921bb40224031806a0d94028803114f6121c132804900262a8408a8cd3038a1cac4aa895712b22cfc47f87e506d6025c56e86c50612387c09485ef014e1e4c1cd8eed080a0f2415a8fad06861c6c09c8247031225ec10640a78b5616cc2ab844f0c860cb405340978062121c01a804900a22a840e28a7b19a6255c47f836b12b21f946148955167e253c617894d00261cac56a8265137617cc6b085910b1a094411e886d012e1a643c9839b1dda0b4c9108599033219ca04bcd591ade07ec189403180a200d4018809700e2038470f8609037103862d880b501d61e8408886c50e5614dc04c8349038a0c2470f81290bde182430580ad2242)) (q (ReplayFast.packedGroup 6 0x2c01091af0202084c05a8007021a008c25585f90de234d4499887d0ffe02c42c8803c804700841098019021a001c075800b235e0404125830b01a6156c31b40218046002c01086030d96437c3c183548047002c05580218032121c05a8007021a008425582ff079e07ac6fa85f90a3e26c44b98865027a11fc2bc800280430064243810d000e03ac005930b02221b540f585f90042008c757897312e236343ff866f08fe00dc2fc800b0c86113c1848dad14562d2409c8a1c806f0064243800b261604440f58007021a17e407586d500463abc4b887ff0cde16c4010865101b606e407985711709008e005801903d6008408682070f264c441df84430a663fdc8ab8139038e387a010c10d0bf2034c0928d128037054c22082348033008400c800f049e002c01186cb0c0600dc3b6894f186a2f6400d8767008e0e741a88524808f180c3b3876d129e30d45c8895711fe255445b8e010d96084c53e80c70dde1a44347838903da077c2d58c81038a028c04d8a3880371db44a78c35172225643f2894d195221f4016821316960e7467280b1001a2e640f9907b21c601cc213822d0036011c549401b8eda25643f28955116e084c280847d08ea116400d8242806f002c01186030d9600640168021001e093c54482ff073a1dbc4a78c35063e07cc19583308047008400c800f0426093c00580370e561db44a7895512ae30d470088b711fe2e44011804905fe0e746728b9903e60334109910107460cac0a9810f01960a94a248164809329f454386f1018d008e3b6894f186a2e444ac87e5129a32a443e872b0426068417f839d016200345cc8023008f16b428889a1217622842fe87d080472a4c3b6895711fe255445b8e010426008c98680c6806f0064010800f0426093c005851d235e26bc5448ad715361dac17f839d0bf22e644a7895512b223ac45080df186a2cfc3f28519079a0f2c67280c10b32021440786bb10da029c0fc81f52441008e02882128043002c00c800f049e00dc005824f0032003c010876f129e30d4981879307364c4437484430a6613a40668073062e181430383df2a2500869818365001e008c34c899715362a6465d8c390bf203744a7895509fe1ffc7008b3f0896008458f4023a6161e2c34c93030ede253465480910046011c2998ff707dd011e2208625026d008e55c8023156d00de30186cb0f260e6c98884430a66033418b40218d322fd43388167231621640d74019806e008400580190daa1cac127851d008e01244dd8aa1151e51cc085839d045a194408d876b1732036c056894f12aa256461a887d11d62cfc3f28ce5016207cc83d8add12820b4c06084e3010a2044334886d014e07e48c94049849e2e4c00586d5049e2ecc1ae8c3d05fa054c22080a2808f00dc010800b00321b54127860f0f260e6c657876d129e25544ac8047186a21f459f87e515422a3ca39810b19ca41341168651014607cc83d837506ce2b7403b813d05a60304140837909c607449184047804200dc00580190daa1e4c1cd8047195e1e344a68bb3009216ac145819504fa53244bd8ea30a0a517c301869105ee0b1c16787550ca20532024c29b05c2096a023c24f0ede253c4aa894d12b230d443e8b3f176632a43f2804905823c5c53e8a81192a39fc22d8cc921da40fc3ae85150e1a19240c3924704dd011618081b6806f008400580190daa093c3c9839b2622110c29980cd1a8a0c5c0f986050c0e1b5c328803e8043093c53d802114ce3d2c010800b00321b543c9839b14f6299c1e7824f0ee63e844a68a37176627bc2d589f30536096c2ad8aeb281e06a40ef85548043002c127802114f616c43b9894d17661e6c05591e88043002c127804523d229cc53485f914f61dcc4aa894d167e2ecc64c86430f3629b422785ab2956387a00cc24f0016004c0888fc9261600641e7824f17a60c1a00cca8715121bcc18e8c330b560aaa005c0210426003c00c800b022601c425582ff0be200dc0168191000e043406985111aa62284432886316d2239443f89211662059c2df80b1017e1c1c2cc91311ac212d411e4037801601c42f88021001e0064255839d05fe084c0898101006e0d1c1a4812d013207840698511114221944318913126621fc59885910162122c02383cb065a1bf410f815908be40f43fe40478be214444508913008d00f60898007021a1bc405f403780160404010800f003212ac1ce8071042600f402b8065112223e482680b30ab63f840dc8a090a6200da059c099038a044c075836b0037071400d840480cb008401e800f001601c400c84ab02020e7417f8c35063e07ec03240b18286146a032c00f185e122c43e86610be20bfc109811311d6228406b806501d5015e2f8839d05fe044c06985111142218c44889131662413400685910916011e37280470d5e1cc411e83d71016118462f40478be22284499891312a6006c39e403d8016040403885f10042003c00c84ab0426001c0868d410de204b402382ff0226034c288894110ca2244490904d0b2202fa006c3cb227d002e00c8021001e084c28e8785049e02cc54282ff073a015c330802d159e1db45cc894f12aa25344ac8c3510fa23ac7008b3f19521f94672904d0162003491c87e305260a141e581c500160de41c78813228100362f78ce5019a0e744d382130192) (q (ReplayFast.packedGroup 6 0x1c0c8018de70792067404e804d14ae16ec2cf859909c608f465a8eb70fda00ba026cd6306020af465a404986de400a01ec6d503b900be1d68d2303fa0b94181823f12ba1964026402b80162ac400d824f00921dbc4a68bb31aca16ac70f91010c0a070200dc01b001602e42c5801b090e07ac038810d001605bc05c802b0ec21434284850f028a02d4017809900a216ac6b289731c6e0f62017c113038a0d2406c803d005e3594625897312e238dc41088730bca048c07486e0805f16ec2de802e807b0d240e283d1200622644b983af1c6e2152017c0d906920e3c0de881b005e03f45fc402b8036121c0f5807103620434005816f017200ac29b80b5007a026402885ab04fa35945c2897305fa38dc04f8da3025901460848557089e48fc075403d8226036402d803d1aca25cc4b8882110e601d42f2805080b7036445087e7103e241446b886f1b46149c028c4330dc100f62de85bb0b5600f41e8806b136100f6180830309c606f440c842d01fa01d4ae2402b8226034c0f281451f76344c5ed80b712e625c447387ff0b3643a42cb866f08be076c0d3401b8ed6253c005801b15622b5456e89bb0b3e093c53d8c2f007a35845e285f302da1eb4450830304da149c18c93c080371dac015801b0016359c2c58aa880571dac00d894d176600ac6b28acc8057016c29b894d1766006c0058f7700a2359c64a89ab0b3e3c5c4aa8b3f12b2253c95489c7071e138c2cc824f14e620bc40d802b02da052c07d86eb017a080c334842d0d01016e4a68bb30036002c00b872b1eee01446b38c9512ae23fc654894f156e2444284827f1d3e166c02ad2a911420a8c05b81410bd901466ef8aa88057255c614894f186a0e5200dc5b11eee006c2de85bb0b56093c3b7894f12aa25343ff8b3f176600ac56690410f3a379c1e494c5010a0f541848849118a00466f49409089e103400885568057002c12785bb0b7a01543b789590fca25345d98955167e253c7bb802b00a226ac04d8a7280a31dbc4a68bb31bea255459f894f0ffe30bc3ce83d1010a0f544248861118a01445ca402b849e1dbc4ac87e513d200aa02ac24f15522a9c7d3804914d62e541b2876d129e25546278c2f0ffe2cfc1e88d61010a021c17c4051881a0be47b7918a807b345c028401b8b7a16ec2db8ab7156a419c381876b1bd2253c4aa894d185e1ffc59f8bb32812400c6f38df50faa021417c885b117e21248c58f6f0819005e08880171f92015400d8071007a002c05c81010026016c25583cf1bea4b5c4b9897512ee38dc7198e0111fe327c075405b802e04443d04055803601c401e800b0172040400b80130b5616c42dd85bd016a015425582b105764c4400b81111db901562f883cf1bea0bfc1ce897312e225d44328e3710e6363443e8e010a1a143c2458c5706e640f415c82f0807b006c08086f90025006e08880171f92004c005824f0eda253c6178c8d011e029c02a801b14e230cc3b685bd0b76167c4ac87e5129a2ecc4aa8e011bce166c58b88572a760eb4661401b8f0a002c009824f011e029c02a876d129e30bc646894d176625547008c23207a006c3b6894f185e32344a68bb3014616f42dd876d12aa38044a68bb31bea253c6178c8d12b21f9459f93ff172a016c01e86ea80ab093c3b6894f185e32344ac87e512ae30a44a68bb312aa2cfc7008c35154e29ac8cb903d04e631842278c330b5616ec2de855701e2042451e81c519fe048442b805507a2100a053c76d129e30bc64689590fca25345d98955167e2aac5678a751866026e2f88de9186a30bc0b6879d1bce1f541f9859f0b361f32047c0130df2004c0058ec7002e093c3b6894f185e32344ac87e5129a2ecc0888acf00563c5c3d08a8880571c3c38685bd0f32130c37540298d961a44347895b290a438a00dc7a31792167c1e983d109f2006a013c02b004e00a4935898e8043300c4cf40178222004c00b8101000e0434047809b014e14dc056897312e225d46c687ff1c02165c4b18cc71a6a271458f89d51b76075c2088020815b37d498584aa814f043400380d3049603aa04dc00b0026005c08080b9021a023c038925501d5005e3b58957185225345d98955167e005c00994b70222002c6fa809b26160b240538a870b5636ec227855701e20424316409ba6162a2200bc76b002652dc005894f185e3234056894d176637d400b809b159a028c539409b929a2ecc4aa8e010896026a00bc0130016005a056d4b7129a2ecc6fa894f185e32344ac87e512aa2cfc3ff8c351eee2aac56b8acf06d235943ce82bf0b16271c954859905f2216c0eb8a7507e6462a053c01329aa029c6a18358814f281c78b8a88814730bc61a827301372704954920f0dd5005e00b8aaa8123080c42f4075985e2f144508cb90c39019617f839d22a63392004c4e30b32226c61a8c2f1a720c3c1f986e30012011202bc30304da32e430d401182120042028cd61035d01265358fa70942524a023c403051a0ffa01ec3d105c63dcc0b982d1077500de0ec822080471db44a78c35185e0f5c0bb8a2d248201d4923402188c6088442588ae802f005c554401b87ae006642b87310e6d005e00b8aa714d617cc1a5876d1ada253c4aa894d040607ec3ff8e01176635c486886f31b66067407c400b80160064365860300361d9a00cc01901d6) (ReplayFast.packedGroup 6 0x8202bd17100ae54b4026803480af1dbc4a7875f0ec2015a026c5f70bea1694026406b80020fe202bcc2f178a2fc40b688a122e2169c02b40638b9642140cc8e7e80b70ee483b405180c606bc4538629086e024a025c001045d00f60ab8c27030100d63b8894f02da1dac4a78bf122e230bc2d38435035e1eb47bf830304da3b5c340402b80022abc1d8819a805316ec3848c328037145c28c86bb0d0e120401581a4802f0654004400b84f60932004c3050536057400a40018016006c0048017235e0002004c0010426162c0058001001e0d2c3b7894f186a00a4a9689590fca255c47f8955167e22dc700801704262aac01a86cb007a0c7c0f990e3009604fc57886ef0011012e0558016807b005c1cd90de806b002c5558c350002003c1a5952d002e183c109879701a22aa474a86450896250480082190eb6146401a8a7f073a3394923804a806b000400b830907be030a014c001001e0d2c3b7895711fe255445b8e010426162c17e801700162aac74c80010016266c10986f10011005e01480170016093c3b7895711fe30a44aa8b3f116e38044a7887d186a30bc000800f04261e5c4cd8aa7006a1d843ad85190a2e0c3c0c88aab012e010c55480510b2200f2028c99b042606242d981bf01620b2c0c78a7f09ea1724314403d80160004109899b001e1e5c3ad81911556025c5548c350ec20c3c28b887d007a29fc67281fb0b1a035a01ec00b00020644555899b00a208f401e403580163b14127876f129a00040078035005a0644111852314fd00d600082130b22002c000800f049e00d43b74051894a40f498886ef09e900f61ef83090fd6202c8f382191b9a0d0c0788109147a04e40e28121045a013a01ac94f12aa380459f894d1952255c47f8aab154e084c61788b7133630d41398043006a2a8c0288ec512b21f9444d8d39007a22847c7830300b6062403f80810b6606fc165808921ea13d40d7839b0c520ffc20587f280b7253c69c858d12b21f944aa8b3f129e226c0d7823d105218a4405814723ce317c22e841110ae0f5c1f682bf080500d661a8c2f154e09cc762899b042616b44d0859100a6117c81e8249008a00d2028caab154e266c55481ab05110136083815b064500f67628f8f14fd00d676288a0805716bc18840298016006e05c801780d20002004c0c7152100060058035023a00d4005803d0016093c3b7894d176600d400b801b0d8a000430185b117ce1e6c1e486ef001200a42c5802a80530c2403c81e68013180c772865100510006127876f129a2ecc2c58aa714d6266c2d8895711fe253c44d8c350b22163400487610ae615c418781a5047a00044dc807a801316342c8876f129a2ecc6ae858b154e29ac4cd85c70b6232545f389590fca255459f894f186a3b142e282151efe203c11e830318fe0eb400482e52acd0126138857c806b005c00d8049187a00d430186c502a60bdc13d87170d2a4b4450f907b0e862e2a024c01b0cc2005c395800b0f0a01240898487017201c401a84ab079e02d4026879f0be225cc71b812b0b36167c30d80910c2d01360248487002e006c01a84ab079e002c05c80b50c7e02642d581e50212155c0ef825a8093005c00d80350cc21cac0058785009226ec5588ad5151e1dac4a78c2f186a093c0858a7b061e3ef41ce832101aa21542cd885e8093005c00d8035001601241e794c507a20f4c4c98a7f049e299c010c5f10ede25345d98955167e253c61789c70042138c375804504062f82024c017003600d43958049049e1dac4a6895917661f9402680051e2e3b4c4778bbb045a0f5c43385e7008d01363b58a8512b21f942618993129a2ecc5dd92a91bce1baa024c017003600d40058a7f0cc21dac4a7894d210a30d443e8bb30b7616f46f3808510c20194535402f87362452010c5f10ede25345d9894f1c2a05b47bf87bf0b31006e010800b0172162c010810d090e002c05c81130036183c01784ab079e02d417f839d200625cc4b8887320b221f41b9859f0b3609840a8402f80420434243800b02de02e4089801b016a07ac01785f901a607940a28d130a1225cc4b88bdb11ce1ffc29e866f08be0114460859b091100ae4c08a7e804300ac010800b007b162c558402b8042162c010800b1f4e37e2010c02115ba00ac54394bf007a53543cf85ab0092001201ec4a114e500ae00d802f0042002c5548add156e16dc127900b172d00862fc802b0036005c010803d005e2a3c1278a7b021651cc024876f073a19440ca894f24260bcc1138c35149a33941ad8ea6807b00840158abf009a00840158abf002e006c1278a7b0ede2534654803d1d3e2a8201ec76f129a32a413f894f12aa2cfc1b289bb0b5616e401e8a6525861c6c6b1830106060af437591ff075a3e840c3404d8216093c6b140218056006c010824f0ede253c4aa894d167e2ecc01794c90b5601240028a5103922bfc4c985bd0f3a0f2475b8de700231ffc2cc84e3117e2e6c3df94310021012600b801b0daa194402481bb02a5012600b801b0daa0a6c328802f22021d9c302821d2956089414b829904521d547388792805f44041848e1f0c0a08740af81c1032a0f6c9ba40218056006c00b824f0ede25345d9804906121dbc4a68bb31aca1dbc4a78bc5004225643f2894d1766255459f88530ffe30d42d589f3007a)))) (q (q (ReplayFast.packedGroup 6 0xf6c9b4401b8032194402f807d00920c2461e801b0886110403786d90b1e00ba037c3090ca2046c8a2810f05ea01dc073834c80371944184876f129e2fc4037811b01b618ec0f9858f003501261e28993123e022c34c8985150d00be0ab83668037057c29982d7019a06540178d448033005402e80c5002a00640434009861201e401e80a3232201dc004800304f60a1c0244019802a01740b48487016a01c4089801903ca034c2f880bd12e625c44bc8d8d17e21f94ac3801b058216641e8870f248a4b6205ec72b1c2a325405e81351abe2bec40b886712d6080c17687e5080a1684108409580ba02ec1e78f171122445409d4019802a01740b48487016a01c4010851d00320d9405f8007021a07ac04a8afb102e2bd45af92fd12ca257c0fd8d8d1766376c2548d64817f01742c78074817b1adc35c8e15026a168c0d7401ba2e216842d1823c803302d402e84ab00321a8c00d4001800207a205bc00103c502ce000821680830004020401d8002007204ac001012902b60008b7e8153000485c40a78002305a052c00107e1028e000874481430004a4e409d80024fba04dc00113c5025e00095dc8127000481b409180024f92047c001282d022600090fc810f00040b040818002530a03fc001014901ee00089b680c3000456d405f800203ba02ec00101d9014e0008a7880a3000407a404d8002292a022c001155d010e0008ae0806f0004574402b80022a7a014c0011579009e0008a6280470004546401b8be20bfc05d83a91cce244c4b88817138e34bc6ed8ed303f628b200cc0010be202d4076811309560bfc05d83a9122625c44e38ddb1da6138c04285991022218400d80190f12067c40b896512be4544432887b253205ac87740198b46006200dc00101da02d425583a90226168c00c8789033e205c4b280cf040638dc13c40198d72062a00ac001002a2b4c062801514e200645678ad52bb600045dc8ad30eda25345d9879b033a253c5f8908112aa2cfc70089a71c2a19fc2d185a9162e092489682bf115a00aa00cc001002a29c45698019005a0aa4a1a401980020054569858f00020054569943915aa1cac53889a700322ad43b5808b123e168c33f894f12b2006c2d083390d32243414986ef186a1f9454283f5064e104c17b803d09ba0ca406680a880332b5400c833900ea2a1200dc00115aa2b4c4a68bb31c2a253c5f885a30ffe269c8208acd05521e6c3ce85a1193a16f40508b16803300045698ad520822b341548c330b7a00a200ac001002a003c10980210a3a17c400c876d129e25544a68957185e380445b8b3f195223fc646801b15c2122c01180f50086289c2668591134214442d6845f1142014c181903d00a1008e000876d129e30bc570848b191a255470087ff285a305ca088adb0d2e0a8200dc0c5002900660008015005a1cac2f8800f04261db44a7895512b230bc61a8b3f0fca32342c78adb00ae35843b08019075e070c169831f080a08040fd806105d9006600082130eda17c40168057129e30bc56d8d6112b21f944aa8b3f0ffe226c61a8259073a339416981fb00361f6c16686a50491005600080150eda253c6178c8d12b21f944a68bb312aa2cfc7008b83002600842f889c71bb64aa41eb84e31736009caee8ae1186640f432280190b564f9401183af1fc200dc7f384ce804f2fc414f4015800200843b6894f185e2fc4646802715d229ec05d8333151e163c01e8003053609ec14384dd008a065400a85cf0366335c0e640458002253c57480bb02c62a3a013c0010eda25345d98955167e253c5f88c2f0be2009c53c80652552168c0b840278e56009c026876d129a2ecc4aa8b3f1bb617c44e392a907ae219c2cc88cd09c625643f2894f186a30bc02e805f075e070c91082011b462e9418f86bd008a102465a404d8eda25345d98955167e376c2f889c72552166440789590fca253c61a8c2f0a3a01341d6820325e231fc66c83031f3e0fd2026c76d129a2ecc4aa8b3f1bb617c44e392a90b32253c61794150479011e00094c320060132013c72b00f61db44a78c35008e0804013407b8eda253c5f885f1185e01944a68bb312aa2cfc611817107a61fea03cc6c7030901d600b803d02c501ae00089c709c62e6c1ea88c515b643f4034ceaf08a9011e3b6894d1766255459f8ddb129e53b42f88c2f17e201944ac87e500d2129c1e994f109f6011a034c5f1138e376c0b88085076a05d2032c6b90f120a4430c40618fb621aa02bc001129a148c12c404d80022a34a61806480771d4493f868e806b00044db8a8d29860bfc1ce84a11bea3c5c5dd8197194e0b7c1ff82b71196219c176805d00c248ec860837e80530004569876d129e2fc43c483b7129a2ecc3ff85a30b42269c01486750076072c58b402782f205ec193402180020084013814f02c1009e0008021004e2abc0628192804f0004013956c8057433c2fd40278056093c013806a80570004010806b04d2253c4a68bb300022b844db858b0426028c00940218002008402040278ede253c61a8bf122e200ac6178027006900ae3af804c8043093c0008021155e2a9c535899b0ede00ac4a7894d184600b45f88bb3156245c42d085a3047a4aa43fd83d1100231bc2cc4021800255b4034876f129e30d45f8806b00ae00043b7894d176626dc5748de72552) (ReplayFast.packedGroup 6 0x11402692a913823854651859f07ae166c3f4844d009d00669dc824f0ede255c61490a900362ee46e0819d0ede253c5f8894d17660072002c001049e00540018013000a010c04b804d1a7a2ee44a78955129a0c7404083d307a21ffc59f8bb3009200fa002c24f002a000c009800514d229d40238059015629ca002c003049e00043b7894d1766004c03e80050f3a30cc0ce824f0ede255c61490a9129a2ecc4a78bf1003200764e0801c8033093c001876f12ae30a485489590fca25345d981d31bce08e40ff400592b21f944a78bf1049e005400194b701560ec457d8383151100060008004800f000c0038012800b045400c4001805a045412780030026007c002807b00a6010c04b8045004e1dbc5dc800112aa166c1e883d30b763804429859907ae167c8138020800b0424127876d129e0014184876d129a2ecc4aa8b3f004a1e7461983c90b560c6c1a1402580063ee200fc0151fc236b4275855b021206e49d38c79003e0092016c115005a0062019c24f00061dbc4a68bb3002e3ee4686401b80064f3200bc003002e2ae200cc24f00061dbc4a68bb30026006c00c8031a0d6343453640198032093c3b7894d1766324400bc24f0ede253c5f89081129a2ecc4cf85a313824aa400b40198006281c54d8019157100b6127800300261db44a7894d176600b4017830925da0f243ce8fb9012d00be0018093000b093c002402d80063f846d685ab09d60b24184809e804b000c0398ff080430094173823c803b42042d18017a41e1e52004c0ab0039001e04880b28007000c003802d003a003c109824f00960d1c255812d069202ec04c88e501d626d406981e10b2a02e2003c003000e02d412f8017000e07940698487016a0174004817f005e12aa004c115002e001c0f280d3090e02d4089805d00060084038851d0be203ac22d85a100723aac377834702d204b42c7817f0b4612ac033800912e625c471b887311ce36345f880651992316c1b081af0ec2145444381cf102607da004c79f19e60f24004401b812200a4015801980c608ca00bc003000e02d412f800700ba082c7f08dad09d6156c63c852a800f093c001c003042602dc001800f005a084c003876f0b1e0046109802900c214442fc8056800f000c007802d0e56001c00880a5009a1dbc03089590fca255c6148955167e253c61a8537003a008c04d839d209a33941e584050fc600ac06083d70a5a0f8a008c0c50005001e0848003005a007400782130ede253c61a80c500c2008c2fc839d05fe0c8457980cd008a156c79f81b8800b011c2ce80048007000c0208003013a1cac00c860f0006001c00d876f129e25544a68957167e2ecc65488ff0b3a01ec04780271c2a162c6f392a9006201d403080890bf2400c6b28eb7079216ac008400780060104001809d0e5600640018007045a183c3b7894f12aa25343ff8b3f1766006c2ce8de7255200ec395876f129e25345d98ca912ae23fc6f380310b1600f400b40319c2a00a404880a100fe43a474f879b0b3618f402a40178b16058c00b401b8ede25643f2894d1766253c61a8bf114d601144cd8afb0b4638541d8808b1bce4aa42d083d7121a203411c8293038a285a003c22d0ede253c02380050b16167401a4005808a02ec53f40038032000c02e80b5090e006c00284ab00be00c4069800700ba00cc38a8717031a163c01e8cd7001100c6035805c8037121c02e800b0956006c069802f8156001e08680070fba344a00dc05f090e017400d810d000e07ac2fc8afb0b1e259c4af8923176619bc6b2847f05b1006e32886c30106036c221802e8017017405d89710129000e00c8003001600dc4dd8a7b14ca51cc796894f12aa25342d1858f0b422fc461a8b3f19522bec01f8abf00362b7496189cd1542116c0608c7107ae086c2dc88871991006e01b8afb1376017c307872b0cc200cc48686ef175e325c550400b8006001400c803100da1dbc4a68bb3001601a4954801b1c2a379c1c7881b00de32a44d58a99156e116c2db84be80df344c536899f0115002e02f800a80db000c002803100321db402f894d1766002c03580611d5e00fa035c58f007f0c2470f93cb0c0a087401f822a801700cc377879b0f3a16ac2d883c9007a002c03640318032183c3958a6700460f144c98a511e5a253c4aa894d0b46168461a8961167e2ecc6f38827150e24343018bd91a45006e52e8d1314ad000e00c805f0036000c53d8a6d0cfe1bbc01991b08007006c3b7894f186a2fc400c8651006200dc05d83b115f62a3c2c7869905ae046c06d86e902be000c273857d0b9e06cc05180ca8063006c3b7894d19522ecc11680190e5600c4054802900d2268405580348063006c3b7894d1766253c5f8805f003202ec0358651061202ac39383c915f6163c34c82d70236036c018406ba3820db4377803280d302446b280608037006400d8a7b0ed6253c4aa894d0ffe2cfc5d98e151bce4aa404283d5109223140238e15045a0c2461e8a73236217e4034404780a6299c1e283388037006400d80370ed6253c4aa894d186a21f43ff8b3f176638546f392a9010a21840238049845a0c2461e803b80c217e4035402f89ba194430186c30076068c08d897b011a039c4e8401b8032194403e876f129e2fc400d8a8f06122bec2c7869905ae046c06d8195021e)) (q (ReplayFast.packedGroup 3 0x5c019800300260014127876f129a2ecc0008017800600c2000c003000a004c0038001002e093c001876f129a2ecca1583c90b6e0b2418480ad06690016000824f0006004c002876f12aa25344ab89591c022ecc61487e52152006400d80a50086025c02292a91382381c663859f07ea1b9200dc22d049e000c3b7894f129a2ecc017830912ae30a4854801b14ea29ac2d08e1504a620245dc401b8272093c3b78957185242a44a68bb312aa2cfc4a78bf100362bec84086f91772370435983c906760864322864b0ebe016c4e087cc8033093c001876f12ae30a4854894d1766255470080130032014c0528043012e) (q (ReplayFast.packedGroup 2 0x32a43f28603023245f4058800d03e618e4213802b0152247423c85bf015e045c0c34007800a00ac000800f0006010c65d895711fe255445b8e0100f6084c0288a27014e031a002c0c50003000c0098001010e010405a8003001612ac080805d015603ac02c810c8003093c0018013000a1dbc003894d1766) (ReplayFast.packedGroup 1 0x2084c05b8001001e0d2c00a82130006002400380050086008c0148cbb073a0bfc2888b99129e25544a689590022228461a887d116e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305664 : (runProg 6 (evenMask 217) (s2305664,get4 s2305664 0) p2305664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h90 h91 h100 h105 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305664 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z860,Z3981,Z860,Z860⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z296 7),Z3596,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4080,Z1057,Z1057⟩,Z1860,Z2732⟩,⟨⟨(R u91 Z503 91),Z3763,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 Z1225 57),(R u48 Z2028 48),Z2815⟩,⟨⟨(R u70 Z667 70),Z3900,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,(R (R Z2324 u105 105) u110 110),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3434,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z919 u27 27),Z4005,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u65 Z1682 65),Z2568⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3629,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4112 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1901 u69 69),Z2757⟩,⟨⟨(R Z552 u44 44),Z3805,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1292 u58 58),(R u46 Z2124 46),(R Z2853 u115 115)⟩,⟨⟨(R u71 Z714 71),Z3920,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1484 32),(R u48 (R u46 Z2343 46) 48),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3495,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z4023,Z979,Z979⟩,Z1727,(R u51 Z2613 51)⟩,⟨⟨(R u65 Z399 65),Z3665,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4133,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1944 70),Z2779⟩,⟨⟨Z590,Z3835,Z590,Z590⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2194 u44 44) u59 59),Z2887⟩,⟨⟨(R u32 Z751 32),Z3941,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1528 u90 90) u96 96),Z2394,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3524,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4045,Z1022,Z1022⟩,(R u51 Z1763 51),Z2700⟩,⟨⟨Z446,Z3715,Z446,Z446⟩,⟨Z1170,Z4163,Z1170,Z1170⟩,(R u71 Z1993 71),Z2797⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R (R Z2270 u100 100) u112 112),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z821 65),Z3961,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,(R Z2432 u112 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3408,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3987,Z872,Z872⟩,(R u1 Z1644 1),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z302 71),Z3611,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z4086,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1874 u5 5),Z2739⟩,⟨⟨(R u91 Z510 91),Z3778,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u57 Z2067 57),Z2820⟩,⟨⟨Z686,Z3904,Z686,Z686⟩,Z1465,(R (R Z2328 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3441,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z935 91),Z4009,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1696,Z2577⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3642,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4118,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1912 6),Z2761⟩,⟨⟨Z560,Z3816,Z560,Z560⟩,(R u91 Z1349 91),Z2158,(R Z2858 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3926,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R u46 Z2354 46),Z3246⟩⟩,⟨⟨⟨Z161,Z3505,Z161,Z161⟩,⟨Z988,Z4029,Z988,Z988⟩,(R Z1743 u100 100),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z411 65),Z3690,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z4138,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1958,Z2783⟩,⟨⟨(R Z602 u5 5),Z3841,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1387 32),Z2203,Z2896⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3945,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1534,Z2399,Z3317⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3546,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,(R (R Z4051 u90 90) u100 100),Z1032,Z1032⟩,(R (R Z1795 u100 100) u115 115),Z2707⟩,⟨⟨Z460,Z3721,Z460,Z460⟩,⟨(R u32 Z1178 32),Z4167,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z2000 71),Z2803⟩,⟨⟨(R u6 Z635 6),Z3878,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,Z2276,Z3052⟩,⟨⟨(R u65 Z832 65),Z3969,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1584 u96 96),(R u48 Z2444 48),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z892 u90 90),Z3993,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u1 Z1653 1),Z2548⟩,⟨⟨(R u71 Z310 71),Z3615,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),(R Z4102 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1883,(R Z2748 u125 125)⟩,⟨⟨(R u91 Z519 91),Z3784,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 Z1261 121),(R u57 Z2076 57),Z2830⟩,⟨⟨(R u7 Z695 7),(R Z3908 u90 90),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),(R u48 (R u46 Z2333 46) 48),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3462,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z953,Z4013,Z953,Z953⟩,Z1705,Z2586⟩,⟨⟨(R u1 Z373 1),Z3652,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4122,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u46 (R u6 Z1920 6) 46),Z2766⟩,⟨⟨Z569,Z3826,Z569,Z569⟩,(R u91 Z1356 91),(R (R Z2167 u105 105) u122 122),Z2869⟩,⟨⟨(R u71 Z730 71),Z3932,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1494 32),(R u48 Z2385 48),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3510,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1000,Z4034,Z1000,Z1000⟩,Z1747,Z2686⟩,⟨⟨Z427,Z3701,Z427,Z427⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1971 7),Z2787⟩,⟨⟨Z610,Z3860,Z610,Z610⟩,Z1391,(R (R Z2219 u105 105) u123 123),Z2906⟩,⟨⟨(R u1 Z798 1),Z3951,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1543 32),Z2421,Z3321⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3564,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,(R Z4056 u90 90),Z1039,Z1039⟩,Z1803,(R Z2722 u61 61)⟩,⟨⟨Z474,Z3746,Z474,Z474⟩,Z1193,Z2005,(R u51 Z2807 51)⟩,⟨⟨(R u6 Z644 6),Z3882,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1445,(R u46 Z2281 46),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z840,Z3973,Z840,Z840⟩,(R u32 Z1593 32),(R u57 (R u51 Z2490 51) 57),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3425,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3997,Z898,Z898⟩,(R u65 Z1670 65),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3619,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),(R Z4108 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1890,Z2753⟩,⟨⟨Z535,Z3791,Z535,Z535⟩,Z1277,(R u57 Z2083 57),Z2840⟩,⟨⟨(R u7 Z703 7),(R Z3916 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),(R u46 Z2339 46),Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3486,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u52 52),Z4018,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1716,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z383 1),Z3658,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1122 7),Z4128,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u46 (R u6 Z1925 6) 46),Z2771⟩,⟨⟨Z578,Z3830,Z578,Z578⟩,(R u91 Z1365 91),Z2181,(R Z2883 u64 64)⟩,⟨⟨(R u32 Z742 32),Z3936,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1500,(R u48 Z2389 48),Z3291⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3517,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4039,Z1004,Z1004⟩,(R u51 Z1752 51),(R Z2695 u115 115)⟩,⟨⟨Z437,Z3708,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4159,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1977 7),Z2792⟩,⟨⟨Z618,Z3864,Z618,Z618⟩,Z1395,Z2252,Z2910⟩,⟨⟨(R u1 Z806 1),Z3957,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1560 u27 27),Z2427,Z3327⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3570,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,(R Z4061 u90 90),Z1048,Z1048⟩,(R (R Z1823 u44 44) u52 52),(R Z2726 u61 61)⟩,⟨⟨(R Z495 u27 27),Z3759,(R Z495 u27 27),(R Z495 u27 27)⟩,(R Z1213 u96 96),(R u48 Z2019 48),(R u51 Z2811 51)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3886,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1453 u61 61),Z2294,Z3097⟩,⟨⟨Z850,Z3977,Z850,Z850⟩,(R u32 Z1604 32),(R u57 (R u51 Z2499 51) 57),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z863,Z3982,Z863,Z863⟩,(R (R u32 Z1612 32) u64 64),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z297 7),Z3602,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4081,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1864,Z2733⟩,⟨⟨Z504,Z3764,Z504,Z504⟩,(R u57 Z1226 57),Z2034,(R u51 Z2817 51)⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z35,Z3436,Z35,Z35⟩,⟨Z925,Z4006,Z925,Z925⟩,(R u65 Z1685 65),Z2570⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3632,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4113,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1902 u69 69),Z2758⟩,⟨⟨(R Z553 u44 44),Z3806,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1293 u58 58),Z2126,(R Z2854 u115 115)⟩,⟨⟨(R u71 Z717 71),Z3921,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),(R u48 (R u46 Z2345 46) 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3498,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z4025,Z981,Z981⟩,Z1736,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z402 65),Z3668,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),Z4135,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1947 70),Z2780⟩,⟨⟨Z596,Z3837,Z596,Z596⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2195 u44 44) u59 59),Z2890⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3942,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R (R Z1529 u90 90) u96 96),Z2395,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3531,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4046,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1768,Z2701⟩,⟨⟨Z448,Z3716,Z448,Z448⟩,⟨(R u32 Z1172 32),Z4164,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u71 Z1994 71),Z2800⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1427 u90 90) u96 96),(R (R Z2271 u100 100) u112 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,(R Z2433 u112 112),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3410,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3988,Z875,Z875⟩,(R u1 Z1647 1),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z303 71),Z3612,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4087,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1876 u5 5),Z2742⟩,⟨⟨(R u91 Z512 91),Z3780,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 (R u91 Z1257 91) 121),(R u57 Z2070 57),Z2821⟩,⟨⟨(R u7 Z688 7),Z3905,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1466,(R u48 (R u46 Z2330 46) 48),Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3443,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z947 u115 115),Z4010,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1699,Z2579⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3644,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4119,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u46 (R u6 Z1914 6) 46),Z2762⟩,⟨⟨Z562,Z3817,Z562,Z562⟩,(R u91 Z1350 91),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2859⟩,⟨⟨(R u71 Z726 71),Z3929,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2382,Z3247⟩⟩,⟨⟨⟨Z162,Z3506,Z162,Z162⟩,⟨Z992,Z4030,Z992,Z992⟩,Z1744,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R Z417 u105 105),Z3696,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1144 71),Z4139,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1965 7),Z2784⟩,⟨⟨(R Z604 u5 5),Z3854,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1388 32),Z2205,Z2900⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3946,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1536 32),Z2401,Z3318⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3547,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,(R Z4052 u90 90),Z1034,Z1034⟩,(R (R Z1796 u100 100) u115 115),Z2710⟩,⟨⟨(R Z468 u90 90),Z3722,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u32 Z1181 32),(R u71 Z2002 71),Z2804⟩,⟨⟨(R u6 Z638 6),Z3879,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1433,(R u46 Z2277 46),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z834 65),Z3970,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1589 32),(R u48 (R u46 Z2450 46) 48),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z895 u90 90),Z3994,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u1 Z1655 1),Z2551⟩,⟨⟨(R u71 Z311 71),Z3616,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),(R Z4103 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1884,(R Z2750 u125 125)⟩,⟨⟨Z522,Z3786,Z522,Z522⟩,Z1272,(R u57 Z2078 57),Z2834⟩,⟨⟨(R u7 Z697 7),Z3911,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),(R u46 Z2334 46),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3467,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z954,Z4014,Z954,Z954⟩,Z1707,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z377 1),Z3653,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1116 7),Z4123,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1921 6),Z2767⟩,⟨⟨Z574,Z3827,Z574,Z574⟩,(R u91 Z1359 91),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2875⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1496 32),(R u48 Z2386 48),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3512,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1001,(R Z4036 u100 100),Z1001,Z1001⟩,Z1748,Z2688⟩,⟨⟨Z428,Z3703,Z428,Z428⟩,⟨(R u71 Z1152 71),Z4151,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1973 7),Z2788⟩,⟨⟨Z612,Z3861,Z612,Z612⟩,(R u32 Z1392 32),(R (R Z2220 u105 105) u123 123),Z2907⟩,⟨⟨(R u1 Z800 1),Z3952,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1544 32),Z2422,Z3322⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3566,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,(R Z4058 u90 90),Z1041,Z1041⟩,Z1812,Z2723⟩,⟨⟨Z478,Z3749,Z478,Z478⟩,Z1196,Z2011,Z2808⟩,⟨⟨(R u6 Z647 6),Z3883,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1450 u61 61),(R u46 Z2283 46),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z845,Z3974,Z845,Z845⟩,(R u32 Z1595 32),(R u57 Z2493 57),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 Z902 51),Z3998,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u65 Z1673 65),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z315,Z3620,Z315,Z315⟩,⟨(R u70 Z1089 70),(R Z4109 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1892,Z2754⟩,⟨⟨(R Z549 u44 44),Z3792,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1280,Z2086,Z2841⟩,⟨⟨(R u7 Z704 7),Z3917,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R u48 (R u46 Z2340 46) 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3488,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z975 u52 52),(R Z4020 u100 100),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1718,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z386 1),Z3660,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),Z4129,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1935 70),Z2776⟩,⟨⟨Z579,Z3831,Z579,Z579⟩,(R (R u91 Z1370 91) u123 123),Z2188,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u32 Z745 32),Z3937,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1506,(R u48 Z2390 48),Z3292⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3519,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1013,Z4041,Z1013,Z1013⟩,(R u51 Z1754 51),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z440,Z3710,Z440,Z440⟩,⟨Z1158,Z4160,Z1158,Z1158⟩,(R u7 Z1978 7),Z2793⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,(R u91 Z1409 91),Z2253,Z2911⟩,⟨⟨(R u1 Z809 1),Z3958,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1571 91),(R Z2429 u112 112),Z3328⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3589,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),(R Z4062 u90 90),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2727⟩,⟨⟨(R Z499 u27 27),Z3760,(R Z499 u27 27),(R Z499 u27 27)⟩,(R Z1215 u96 96),(R u48 Z2022 48),(R u51 Z2812 51)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3896,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1454 u61 61),(R Z2302 u61 61),Z3098⟩,⟨⟨Z854,Z3978,Z854,Z854⟩,(R u32 Z1608 32),(R u57 (R u51 Z2502 51) 57),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3388,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,(R Z3983 u90 90),Z866,Z866⟩,(R (R u32 Z1613 32) u64 64),(R u121 Z2522 121)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3606,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4083,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1866,Z2736⟩,⟨⟨(R u91 Z506 91),Z3775,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1234 57),(R (R Z2059 u100 100) u112 112),(R u51 Z2818 51)⟩,⟨⟨(R u70 Z676 70),Z3902,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,(R (R Z2326 u110 110) u125 125),Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3437,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z926 91),Z4007,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1687 u105 105),Z2573⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3633,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4114,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1905,Z2759⟩,⟨⟨Z556,Z3810,Z556,Z556⟩,(R Z1294 u58 58),(R u46 Z2135 46),(R Z2855 u115 115)⟩,⟨⟨(R u71 Z720 71),Z3922,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,(R u46 Z2346 46),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,Z4027,Z982,Z982⟩,(R Z1741 u100 100),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1132,Z4136,Z1132,Z1132⟩,(R u70 Z1950 70),Z2781⟩,⟨⟨Z599,Z3839,Z599,Z599⟩,Z1375,(R Z2196 u59 59),Z2891⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3943,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R Z1530 u90 90) u96 96),Z2396,(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3539,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4047,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1783,Z2703⟩,⟨⟨Z451,Z3718,Z451,Z451⟩,⟨(R u32 Z1174 32),Z4165,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u71 Z1997 71),Z2801⟩,⟨⟨(R Z630 u69 69),Z3876,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,(R (R Z2274 u100 100) u112 112),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z826 65),Z3965,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u91 Z1578 91),(R u48 (R u46 Z2437 46) 48),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3412,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,(R Z3991 u100 100),Z878,Z878⟩,(R u1 Z1649 1),(R Z2537 u115 115)⟩,⟨⟨(R u71 Z308 71),Z3613,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4088,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1880,Z2745⟩,⟨⟨Z513,Z3782,Z513,Z513⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2072 57),(R u51 Z2823 51)⟩,⟨⟨(R u7 Z691 7),Z3906,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R u48 (R u46 Z2331 46) 48),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3445,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4011,Z951,Z951⟩,Z1701,Z2580⟩,⟨⟨Z368,Z3645,Z368,Z368⟩,⟨Z1105,Z4120,Z1105,Z1105⟩,(R u6 Z1915 6),Z2764⟩,⟨⟨Z563,Z3823,Z563,Z563⟩,(R u91 Z1351 91),(R (R Z2165 u105 105) u110 110),Z2862⟩,⟨⟨(R u71 Z727 71),Z3930,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1492 32),(R u48 Z2383 48),Z3257⟩⟩,⟨⟨⟨Z163,Z3508,Z163,Z163⟩,⟨Z998,Z4031,Z998,Z998⟩,(R Z1745 u100 100),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z421,Z3697,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1967 7),Z2785⟩,⟨⟨Z607,Z3858,Z607,Z607⟩,Z1389,Z2214,Z2902⟩,⟨⟨Z792,(R Z3947 u90 90),Z792,Z792⟩,(R u32 Z1537 32),Z2419,Z3319⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3550,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,(R Z4053 u90 90),Z1035,Z1035⟩,(R (R Z1797 u100 100) u115 115),Z2713⟩,⟨⟨(R Z472 u90 90),Z3724,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1186,(R u71 Z2003 71),Z2805⟩,⟨⟨(R u6 Z641 6),Z3880,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1436,(R u46 Z2278 46),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z835 65),Z3971,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1590 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3422,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z896 u90 90),Z3995,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u1 Z1656 1),Z2560⟩,⟨⟨(R u71 Z312 71),Z3617,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),(R Z4104 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1886,(R Z2751 u125 125)⟩,⟨⟨Z527,Z3787,Z527,Z527⟩,Z1274,(R u57 Z2080 57),Z2835⟩,⟨⟨(R u7 Z700 7),Z3912,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),(R u46 Z2335 46),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨Z88,Z3477,Z88,Z88⟩,⟨Z957,Z4015,Z957,Z957⟩,Z1710,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z379 1),Z3654,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1118 7),Z4125,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u46 (R u6 Z1923 6) 46),Z2768⟩,⟨⟨Z575,Z3828,Z575,Z575⟩,(R u91 Z1360 91),(R (R Z2169 u110 110) u122 122),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,(R u32 Z1497 32),(R u48 Z2387 48),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3514,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z4037,Z1002,Z1002⟩,(R u51 Z1749 51),Z2691⟩,⟨⟨Z431,Z3706,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4152,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1974 7),Z2790⟩,⟨⟨Z613,Z3862,Z613,Z613⟩,(R u32 Z1393 32),(R Z2221 u123 123),Z2908⟩,⟨⟨(R u1 Z802 1),(R Z3955 u100 100),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1549,Z2424,Z3323⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3568,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,(R Z4059 u90 90),Z1043,Z1043⟩,(R (R Z1820 u44 44) u52 52),(R Z2724 u61 61)⟩,⟨⟨Z481,Z3756,Z481,Z481⟩,Z1202,Z2014,Z2809⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3884,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1451 u61 61),(R u46 Z2285 46),Z3095⟩,⟨⟨Z847,Z3975,Z847,Z847⟩,(R u32 Z1598 32),(R u57 Z2496 57),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z905 51),Z4001,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u65 Z1676 65),(R Z2566 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3623,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),(R Z4110 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1895,Z2755⟩,⟨⟨(R Z550 u44 44),Z3801,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1283,Z2117,Z2846⟩,⟨⟨(R u7 Z706 7),Z3918,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1482 32),(R u48 (R u46 Z2341 46) 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3489,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z976 u52 52),Z4021,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1724,(R u51 Z2606 51)⟩,⟨⟨Z391,Z3661,Z391,Z391⟩,⟨(R u7 Z1126 7),Z4130,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1938 70),Z2777⟩,⟨⟨Z580,Z3832,Z580,Z580⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2191 u44 44) u59 59),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3938,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1516,(R u48 Z2392 48),Z3295⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3521,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1017,Z4043,Z1017,Z1017⟩,(R u51 Z1758 51),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z442,Z3712,Z442,Z442⟩,⟨Z1163,Z4161,Z1163,Z1163⟩,(R u71 Z1988 71),Z2794⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,(R u91 Z1410 91),Z2259,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z811 1),Z3959,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u91 Z1572 91),(R Z2430 u112 112),Z3331⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3591,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),(R Z4078 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1825 u44 44) u52 52),Z2729⟩,⟨⟨(R Z500 u27 27),Z3761,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1216,Z2023,(R u51 Z2813 51)⟩,⟨⟨(R u70 Z661 70),Z3897,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,Z2317,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z856,Z3979,Z856,Z856⟩,(R (R u32 Z1609 32) u64 64),(R u57 (R u51 Z2503 51) 57),Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,(R Z3984 u90 90),Z868,Z868⟩,Z1640,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z301 71),Z3610,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z4085,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1869,Z2738⟩,⟨⟨Z507,Z3776,Z507,Z507⟩,(R u57 Z1235 57),(R (R Z2062 u100 100) u112 112),(R u51 Z2819 51)⟩,⟨⟨(R Z682 u110 110),Z3903,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1462,(R (R (R Z2327 u105 105) u110 110) u125 125),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3439,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z929 91),Z4008,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1693,Z2574⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3641,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4116,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1909 6),Z2760⟩,⟨⟨Z557,Z3811,Z557,Z557⟩,(R Z1295 u58 58),(R (R Z2141 u44 44) u58 58),(R Z2857 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3925,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R u46 Z2348 46),Z3245⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨Z986,Z4028,Z986,Z986⟩,(R Z1742 u100 100),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u65 Z408 65),Z3689,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),Z4137,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1952 u110 110),Z2782⟩,⟨⟨(R Z601 u5 5),Z3840,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1386 32),Z2201,Z2892⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3944,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R Z1533 u90 90) u96 96),Z2398,(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3545,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1028 u5 5),(R Z4049 u90 90),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1794 u100 100),Z2704⟩,⟨⟨Z454,Z3719,Z454,Z454⟩,⟨Z1176,Z4166,Z1176,Z1176⟩,(R u71 Z1999 71),Z2802⟩,⟨⟨Z633,Z3877,Z633,Z633⟩,Z1429,(R (R Z2275 u100 100) u112 112),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3966,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u91 Z1579 91),(R u48 (R u46 Z2439 46) 48),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R Z3992 u100 100),Z884,Z884⟩,(R u1 Z1650 1),Z2541⟩,⟨⟨(R u71 Z309 71),Z3614,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1881,(R Z2747 u125 125)⟩,⟨⟨(R u91 Z516 91),Z3783,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 Z1260 121),(R u57 Z2074 57),(R u51 Z2824 51)⟩,⟨⟨(R u7 Z694 7),(R Z3907 u90 90),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1471,(R u48 (R u46 Z2332 46) 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3446,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4012,Z952,Z952⟩,Z1704,Z2583⟩,⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4121,Z1110,Z1110⟩,(R u6 Z1918 6),Z2765⟩,⟨⟨Z568,Z3825,Z568,Z568⟩,(R u91 Z1354 91),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2863⟩,⟨⟨(R u71 Z729 71),Z3931,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1493 32),(R u48 Z2384 48),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z164,Z3509,Z164,Z164⟩,⟨Z999,(R Z4032 u90 90),Z999,Z999⟩,Z1746,Z2684⟩,⟨⟨Z424,Z3699,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1968 7),Z2786⟩,⟨⟨Z609,Z3859,Z609,Z609⟩,Z1390,(R (R Z2217 u105 105) u123 123),Z2903⟩,⟨⟨(R u1 Z795 1),(R Z3948 u90 90),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1538 32),Z2420,Z3320⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3563,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,(R Z4054 u90 90),Z1037,Z1037⟩,Z1800,(R Z2721 u61 61)⟩,⟨⟨(R Z473 u90 90),Z3735,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1190,(R u71 Z2004 71),Z2806⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3881,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1440,(R u46 Z2280 46),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z837 65),Z3972,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1592 32),Z2488,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z897 u90 90),Z3996,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1661,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z313 71),Z3618,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1079,(R Z4106 u100 100),Z1079,Z1079⟩,Z1889,(R Z2752 u125 125)⟩,⟨⟨Z529,Z3789,Z529,Z529⟩,Z1275,(R u57 Z2081 57),Z2836⟩,⟨⟨(R u7 Z701 7),(R Z3915 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1479 u125 125),(R u46 Z2337 46),Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3483,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z963,(R Z4016 u90 90),Z963,Z963⟩,Z1715,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z382 1),Z3656,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1120 7),Z4127,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1924 6),Z2770⟩,⟨⟨Z577,Z3829,Z577,Z577⟩,(R u91 Z1362 91),Z2170,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z739,Z3935,Z739,Z739⟩,Z1499,(R u48 Z2388 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3515,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z4038,Z1003,Z1003⟩,Z1751,(R (R Z2694 u100 100) u115 115)⟩,⟨⟨Z433,Z3707,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4158,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1976 7),Z2791⟩,⟨⟨Z616,Z3863,Z616,Z616⟩,(R u32 Z1394 32),(R (R Z2222 u105 105) u123 123),Z2909⟩,⟨⟨(R u1 Z804 1),(R Z3956 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2425,Z3325⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3569,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,(R Z4060 u90 90),Z1045,Z1045⟩,(R Z1821 u44 44),(R Z2725 u61 61)⟩,⟨⟨Z487,Z3758,Z487,Z487⟩,(R Z1210 u96 96),(R u48 Z2016 48),Z2810⟩,⟨⟨(R u6 Z650 6),Z3885,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),Z2287,Z3096⟩,⟨⟨Z849,Z3976,Z849,Z849⟩,(R u32 Z1601 32),(R u57 Z2497 57),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3433,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z911 51),Z4002,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u65 Z1679 65),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3625,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),(R Z4111 u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1900 u69 69),Z2756⟩,⟨⟨(R Z551 u44 44),Z3803,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1291 u58 58),(R u46 Z2122 46),Z2847⟩,⟨⟨Z709,Z3919,Z709,Z709⟩,(R u32 Z1483 32),(R u48 (R u46 Z2342 46) 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3491,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u52 52),Z4022,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1725,(R u51 Z2607 51)⟩,⟨⟨(R u65 Z396 65),Z3663,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4131,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1941 70),Z2778⟩,⟨⟨Z583,Z3833,Z583,Z583⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2193 u44 44) u59 59),Z2886⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3940,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1517,Z2393,Z3301⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3522,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z4044,Z1019,Z1019⟩,(R u51 Z1760 51),(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z443,Z3713,Z443,Z443⟩,⟨(R u32 Z1168 32),Z4162,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u71 Z1991 71),Z2796⟩,⟨⟨Z625,Z3873,Z625,Z625⟩,(R u91 Z1411 91),Z2265,(R u57 Z2927 57)⟩,⟨⟨Z814,Z3960,Z814,Z814⟩,(R u91 Z1573 91),(R Z2431 u112 112),Z3333⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3593,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1055 u69 69),Z4079,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1852,Z2730⟩,⟨⟨Z501,Z3762,Z501,Z501⟩,(R u57 Z1223 57),(R u48 Z2025 48),Z2814⟩,⟨⟨(R u70 Z664 70),Z3898,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,(R (R (R Z2323 u105 105) u110 110) u125 125),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z858,Z3980,Z858,Z858⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2505 57),Z3384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305664 ok2305664)
