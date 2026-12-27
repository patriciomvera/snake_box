import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2445069 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 15704342533) (lf 548883) (lf 548883)) (lf 129204361732267) (lf 1477224663142154248) (lf 9445818464107210014928)) (node (node (lf 139273) (lf 98966247473176) (lf 139273) (lf 139273)) (lf 797232803100295312) (lf 119311307530389) (lf 3350935)) (node (node (lf 119309428007063) (lf 136354743648356) (lf 119309428007063) (lf 119309428007063)) (lf 12416622761) (lf 130307766132963) (lf 3506485)) (node (lf 15235113123) (lf 12819325087) (lf 62129722662957) (lf 3359083))) (node (node (node (lf 565253) (lf 12080021511) (lf 565253) (lf 565253)) (lf 7315267629) (lf 5167996997) (lf 25233924152)) (node (node (lf 10134659219) (lf 125355600674856) (lf 10134659219) (lf 10134659219)) (lf 1466515) (lf 14564360344) (lf 3162383)) (node (lf 102815008776339) (lf 11584825526706189451290) (lf 196819964149830) (lf 3391811)) (node (lf 125905692565667) (lf 1441184869865881632) (lf 139104127639725) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 16643981319) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 16040730831) (lf 208915598770236)) (node (node (lf 46732801187861) (lf 12482838586) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447589) (lf 139103053766813) (lf 3522841)) (node (lf 12684861589) (lf 1548349) (lf 13355938164705535475786) (lf 3342673)) (node (lf 11342766243) (lf 1613893) (lf 62129856929839) (lf 3539321))) (node (node (node (lf 1417373) (lf 14228267092) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 5704933395) (lf 141304359002361)) (node (node (lf 1237015) (lf 2080840) (lf 1237015) (lf 1237015)) (lf 104465954128038) (lf 811075) (lf 3424553)) (node (lf 88521290481808) (lf 103916399665325) (lf 1071986469458690218) (lf 3473761)) (node (lf 128105521160357) (lf 954875284410613892) (lf 1974385) (lf 1187973)))) (node (node (node (node (lf 1597573) (lf 16643981317) (lf 1597573) (lf 1597573)) (lf 102816082649251) (lf 181426532745291) (lf 9445818464106941382832)) (node (node (lf 1187977) (lf 14630977560) (lf 1187977) (lf 1187977)) (lf 3959857203) (lf 121510599237781) (lf 3514795)) (node (node (lf 7969714099905612644488) (lf 136355146301546) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711622825) (lf 125909316706469) (lf 3440955)) (node (lf 55528088969251) (lf 17114325167) (lf 68726792429613) (lf 3178861))) (node (node (node (lf 1613957) (lf 589831) (lf 1613957) (lf 1613957)) (lf 90673421238059478307651620) (lf 7315497029) (lf 141303956185305)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 33538661834789) (lf 121510733439131) (lf 3293455)) (node (lf 837756402579759250) (lf 103916399648939) (lf 1612349146315407398) (lf 3375433)) (node (lf 125906229469349) (lf 5570601027) (lf 139104396091597) (lf 3391859))) (node (node (node (lf 756683911430455428) (lf 2080775) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449485359) (lf 1712209) (lf 141304224522429)) (node (node (lf 99516071190675) (lf 128655343566906) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571348) (lf 995415378645057692) (lf 3277083)) (node (lf 10805829787) (lf 8389107771) (lf 13355938164155175485482) (lf 3473749)) (node (lf 1384489) (lf 55530505150531) (lf 140203907735787) (lf 3391869))) (node (node (node (lf 148437156888582) (lf 15302008932) (lf 148437156888582) (lf 148437156888582)) (lf 16040583343) (lf 14295916739) (lf 141304291885304)) (node (node (lf 10671562903) (lf 131955623329876) (lf 10671562903) (lf 10671562903)) (lf 104465551376534) (lf 15369789635) (lf 3244331)) (node (lf 6644080675) (lf 139100906021021) (lf 1941613) (lf 3375461)) (node (lf 8560118009301034123428) (lf 1026937276964839556) (lf 1657386792662171728) (lf 12080021509)))) (node (node (node (node (lf 1335443) (lf 2080773) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 129207314784459) (lf 679987)) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 972894631594852500) (lf 3211529)) (node (node (lf 7969822190145161560200) (lf 138554572243056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 130307497435301) (lf 3309887)) (node (lf 55528894308389) (lf 4094107681) (lf 132507057873125) (lf 3162479))) (node (node (node (lf 319495) (lf 1785863) (lf 319495) (lf 319495)) (lf 15906218155) (lf 14027432133) (lf 140754200363224)) (node (node (lf 7748434236364146507923) (lf 116560312827956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363464596172608782356) (lf 120960977617050) (lf 3195157)) (node (lf 2214830101) (lf 105015911276699) (lf 136905372803241) (lf 3490121)) (node (lf 8412526037914533249156) (lf 13624713411) (lf 9298240007368016167116) (lf 3539315))) (node (node (node (lf 630829) (lf 11275477032) (lf 630829) (lf 630829)) (lf 4228243495) (lf 7583965257) (lf 140754468700348)) (node (node (lf 99516339658901) (lf 17047175226) (lf 99516339658901) (lf 99516339658901)) (lf 12819308723) (lf 663585) (lf 3227941)) (node (lf 12819095707) (lf 4094074925) (lf 130307900334283) (lf 3408215)) (node (lf 26940786647049) (lf 55531042054213) (lf 140203907735727) (lf 3506557))) (node (node (node (lf 1302663) (lf 16107315312) (lf 1302663) (lf 1302663)) (lf 7583703087) (lf 981901281160872082) (lf 3162371)) (node (node (lf 13745439023113) (lf 15302606948) (lf 13745439023113) (lf 13745439023113)) (lf 8120639541) (lf 1053967672365564066) (lf 3178801)) (node (lf 11208532131) (lf 1135011022429913260) (lf 62129722712109) (lf 3506533)) (node (lf 8560118009301034107016) (lf 598087) (lf 132507192107241) (lf 589829)))) (node (node (node (node (lf 1089541) (lf 1187975) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 981897982156300482) (lf 1728691)) (node (node (lf 5570207763) (lf 102265856147496) (lf 5570207763) (lf 5570207763)) (lf 12148170915) (lf 581655) (lf 3244301)) (node (node (lf 102815008792731) (lf 17047715964) (lf 102815008792731) (lf 102815008792731)) (lf 33539064487979) (lf 1062975421309026468) (lf 3473729)) (node (lf 95119098552483) (lf 1441185969646010416) (lf 139104127639781) (lf 3375473))) (node (node (node (lf 1368199) (lf 15704342535) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 15906480325) (lf 2072701)) (node (node (lf 46732801122323) (lf 131953475846196) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447603) (lf 121510733455565) (lf 3277079)) (node (lf 14832345243) (lf 855787295844221082) (lf 136355080077480) (lf 3244363)) (node (lf 3154452519) (lf 15235342531) (lf 9298226494919463764140) (lf 3424633))) (node (node (node (lf 1679505) (lf 12483436602) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 131955422757008) (lf 140754603065534)) (node (node (lf 6641530511650192507012) (lf 15704342600) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819259559) (lf 7181475939) (lf 3227943)) (node (lf 2214830105) (lf 8389107741) (lf 131407411962027) (lf 3318163)) (node (lf 10920724719606218129416) (lf 117111747289283) (lf 1144046262788374702) (lf 1089543))) (node (node (node (lf 1695903) (lf 16912621692) (lf 1695903) (lf 1695903)) (lf 91882494582086001678942224) (lf 186922681647124) (lf 3227907)) (node (node (lf 10330428900450345582600) (lf 16913219708) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3825541145) (lf 1603340847750594628) (lf 3375413)) (node (lf 11476983971) (lf 1564735) (lf 68726792478797) (lf 3424615)) (node (lf 58827831861283) (lf 40136939708425) (lf 141303419347153) (lf 1785861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15704563818) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 1477224663142137864) (lf 9445818464107210014896)) (node (node (lf 270353) (lf 102264782405656) (lf 270353) (lf 270353)) (lf 1080961229026328720) (lf 121510330785941) (lf 3416479)) (node (node (lf 119307280490633) (lf 138553766936676) (lf 119307280490633) (lf 119307280490633)) (lf 12416622745) (lf 128108474425541) (lf 3522869)) (node (lf 8338730055520019054755) (lf 17114325179) (lf 68727060930637) (lf 3391851))) (node (node (node (lf 1122437) (lf 12080701492) (lf 1122437) (lf 1122437)) (lf 4094009381) (lf 7315497035) (lf 25233924152)) (node (node (lf 10403094675) (lf 128654135607336) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 136354006204568) (lf 3211535)) (node (lf 120407194820755) (lf 11584834533905444192282) (lf 196819964149798) (lf 3490115)) (node (lf 125906229436579) (lf 1597507) (lf 139104396091621) (lf 3506545))) (node (node (node (lf 79791760533807327459983364) (lf 16644104312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719403) (lf 16040714443) (lf 208915598770236)) (node (node (lf 83417800140907063963435012) (lf 116560715481146) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103916265447573) (lf 139103053717709) (lf 3162395)) (node (lf 14832345237) (lf 4094124085) (lf 13355938164705535475754) (lf 3375445)) (node (lf 11745435815) (lf 46734143692867) (lf 7584210991) (lf 3187075))) (node (node (node (lf 1679517) (lf 1785873) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 680003) (lf 141304359002353)) (node (node (lf 1677910035) (lf 14631469140) (lf 1677910035) (lf 1677910035)) (lf 104465954128022) (lf 811043) (lf 3457321)) (node (lf 1335331) (lf 103916399665309) (lf 1071986469458493610) (lf 3490145)) (node (lf 128104447385737) (lf 1026932878448541828) (lf 62129856946257) (lf 10201636888)))) (node (node (node (node (lf 1204359) (lf 16644087928) (lf 1204359) (lf 1204359)) (lf 129204361715875) (lf 113813212455107) (lf 9445818463007429755056)) (node (node (lf 1319057) (lf 125354526933016) (lf 1319057) (lf 1319057)) (lf 3557187619) (lf 121510330671253) (lf 3547567)) (node (node (lf 7969822190145161576596) (lf 138554169589866) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 16711622809) (lf 130307766132933) (lf 3522875)) (node (lf 55528894275619) (lf 17114325151) (lf 110016382146554406048989228) (lf 3195245))) (node (node (node (lf 1105927) (lf 1105992) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 13758980293) (lf 141303956185273)) (node (node (lf 14161207443) (lf 17047027752) (lf 14161207443) (lf 14161207443)) (lf 29140480991253) (lf 121510733373595) (lf 3326223)) (node (lf 981871590655615122) (lf 103916399648923) (lf 136905372803301) (lf 3408201)) (node (lf 125906229502117) (lf 6644342851) (lf 139104396091565) (lf 3424627))) (node (node (node (lf 630801) (lf 2080903) (lf 630801) (lf 630801)) (lf 3154468903) (lf 5436448841) (lf 139104127525053)) (node (node (lf 117108257235091) (lf 131953878499386) (lf 117108257235091) (lf 117108257235091)) (lf 828761849185206420) (lf 1135028616763703452) (lf 3359011)) (node (lf 10805829783) (lf 33539064504365) (lf 131407546245347) (lf 3490133)) (node (lf 26940786663461) (lf 55531042021443) (lf 132507192090831) (lf 3416479))) (node (node (node (lf 1302673) (lf 15704342545) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 14295916691) (lf 141304291885296)) (node (node (lf 10671546515) (lf 136353669906516) (lf 10671546515) (lf 10671546515)) (lf 1515577) (lf 15369789603) (lf 3309867)) (node (lf 2886000675) (lf 139100905971885) (lf 62129722712165) (lf 3391845)) (node (lf 8560081976655523119240) (lf 1630279) (lf 1657386792662171696) (lf 12080685108)))) (node (node (node (node (lf 1597587) (lf 2080901) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 120410416439491) (lf 203416228479026)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (lf 11289668610479358230546) (lf 990909030104334484) (lf 3227913)) (node (node (lf 1269787) (lf 17047617648) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 1062977070778040516) (lf 3350935)) (node (lf 55528894341157) (lf 4094042145) (lf 139104396091627) (lf 3285391))) (node (node (node (lf 581639) (lf 1785991) (lf 581639) (lf 581639)) (lf 11879686309) (lf 14832771277) (lf 140754200363192)) (node (node (lf 1220629) (lf 14631206964) (lf 1220629) (lf 1220629)) (lf 11363446580124630417428) (lf 120960977551514) (lf 3227925)) (node (lf 4093878293) (lf 105015911211163) (lf 136355549880548) (lf 3539273)) (node (lf 8412526040113556504708) (lf 14161584323) (lf 9298240007368016167084) (lf 3252619))) (node (node (node (lf 9887797121271134814212) (lf 12080021521) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 12396716465226405969936) (lf 139104060407996)) (node (node (lf 117108525703317) (lf 14227767368) (lf 117108525703317) (lf 117108525703317)) (lf 12819308711) (lf 23622975520) (lf 3326245)) (node (lf 12819095703) (lf 4094074909) (lf 130307900334251) (lf 3424599)) (node (lf 10920724719606218145828) (lf 55531042086981) (lf 140203773485263) (lf 3539325))) (node (node (node (lf 1433735) (lf 16643981329) (lf 1433735) (lf 1433735)) (lf 3288703017) (lf 1744981) (lf 3187075)) (node (node (lf 18143619768329) (lf 15705260138) (lf 18143619768329) (lf 18143619768329)) (lf 31339638497305) (lf 1876069) (lf 3211569)) (node (lf 11476967587) (lf 1135011022429913244) (lf 68726792478821) (lf 3539301)) (node (lf 1400875) (lf 581699) (lf 141303419363565) (lf 1089608)))) (node (node (node (node (lf 73733) (lf 10201653272) (lf 73733) (lf 73733)) (lf 3020251173) (lf 1053955576194228418) (lf 15168323762)) (node (node (lf 3422740499) (lf 11274879016) (lf 3422740499) (lf 3422740499)) (lf 12148170899) (lf 188021991850006) (lf 3260685)) (node (lf 120407194837147) (lf 94902964506261946789871642) (lf 1062977070777794724) (lf 3506497)) (node (lf 99517145063587) (lf 1441185969646010400) (lf 130307900350669) (lf 3408241))) (node (node (node (lf 1630343) (lf 15704580202) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 15906611405) (lf 25502392428)) (node (node (lf 29139004497941) (lf 136351522422836) (lf 29139004497941) (lf 29139004497941)) (lf 103915996995749) (lf 139103053766869) (lf 3408153)) (node (lf 10805813397) (lf 855787295844155546) (lf 136355549880488) (lf 3342667)) (node (lf 3154436131) (lf 14161633475) (lf 9298240007367613317292) (lf 3449251))) (node (node (node (lf 1286277) (lf 589841) (lf 1286277) (lf 1286277)) (lf 12819243183) (lf 1728595) (lf 17181958334)) (node (node (lf 7822122132367603810436) (lf 16107044936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819259543) (lf 6778806339) (lf 3309863)) (node (lf 270365) (lf 68723570810925) (lf 131407411765419) (lf 3375457)) (node (lf 128104447402149) (lf 125907840311491) (lf 1080995317913600174) (lf 1106053))) (node (node (node (lf 1695919) (lf 2080785) (lf 1695919) (lf 1695919)) (lf 132503030849709) (lf 1531270608053633044) (lf 3260675)) (node (node (lf 101715094462613) (lf 2080986) (lf 101715094462613) (lf 101715094462613)) (lf 8120639529) (lf 1603340847750594596) (lf 3391797)) (node (lf 12013854883) (lf 4228341807) (lf 68726792478765) (lf 3457383)) (node (lf 10994520702001000833058) (lf 44535120453641) (lf 141303419347121) (lf 1785989))))) (node (node (node (node (node (lf 1204357) (lf 16107044869) (lf 1204357) (lf 1204357)) (lf 129204227498147) (lf 1663051) (lf 8892402629997261095088)) (node (node (lf 401425) (lf 10201137176) (lf 401425) (lf 401425)) (lf 1080961229026295952) (lf 117112149942421) (lf 3449251)) (node (node (lf 119309428007061) (lf 17047519332) (lf 119309428007061) (lf 119309428007061)) (lf 16711622837) (lf 128108474425509) (lf 3359035)) (node (lf 1351717) (lf 140200551866543) (lf 68727060930605) (lf 3441003))) (node (node (node (lf 1220741) (lf 12482723847) (lf 1220741) (lf 1220741)) (lf 7315234853) (lf 5436448837) (lf 25233924152)) (node (node (lf 12013707411) (lf 131952670539816) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 16644776088) (lf 3244303)) (node (lf 120409073901723) (lf 105016045559987) (lf 196819158614054) (lf 3178821)) (node (lf 99517413531813) (lf 4765294659) (lf 132507057823949) (lf 3539313))) (node (node (node (lf 79791760605864921497911300) (lf 16912449543) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 16040714439) (lf 141304224653533)) (node (node (lf 83418980732527781374738436) (lf 14631256122) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 103915996881045) (lf 139103053717661) (lf 3195163)) (node (lf 14832607389) (lf 4094124077) (lf 109411845445267746617638954) (lf 3391829)) (node (lf 11745419427) (lf 55530236715075) (lf 7449960495) (lf 3219847))) (node (node (node (lf 1679533) (lf 1786001) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 679955) (lf 141304358969585)) (node (node (lf 1252013892092182534) (lf 125358553464916) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 101167016493206) (lf 7181459523) (lf 3506473)) (node (lf 2617548835) (lf 139100906021045) (lf 1062978719843958954) (lf 3514795)) (node (lf 128105521225897) (lf 1026937276495052932) (lf 62129856946225) (lf 11274616837)))) (node (node (node (node (lf 1335431) (lf 16912449541) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 120410416455883) (lf 811091)) (node (node (lf 1450129) (lf 128653061865496) (lf 1450129) (lf 1450129)) (lf 3557187603) (lf 990910679573217476) (lf 3383707)) (node (node (lf 7969822186296669536392) (lf 17047568490) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 130307766132901) (lf 3277117)) (node (lf 29140078370853) (lf 1144019321196232862) (lf 110016824881924623630434348) (lf 3309933))) (node (node (node (lf 73735) (lf 14227767303) (lf 73735) (lf 73735)) (lf 11611234469) (lf 14832738507) (lf 141303956054201)) (node (node (lf 12013756563) (lf 102266661453876) (lf 12013756563) (lf 12013756563)) (lf 31339638464533) (lf 120410684874907) (lf 3522835)) (node (lf 1286173) (lf 103916399583387) (lf 132506789388457) (lf 3424585)) (node (lf 6641602578041397330052) (lf 5033746499) (lf 139104127590605) (lf 3473779))) (node (node (node (lf 368669) (lf 10200743953) (lf 368669) (lf 368669)) (lf 4228243499) (lf 62127843418185) (lf 140754468831452)) (node (node (lf 117108525670547) (lf 136351925076026) (lf 117108525670547) (lf 117108525670547)) (lf 846776247694688404) (lf 1135028616763637916) (lf 3178789)) (node (lf 12819112095) (lf 33539064504349) (lf 131407546245323) (lf 3539285)) (node (lf 22542605918217) (lf 46734412161093) (lf 132507192090799) (lf 3441021))) (node (node (node (lf 1433745) (lf 15704662122) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 14698569923) (lf 141304291852528)) (node (node (lf 711652314142883974) (lf 138552693194836) (lf 711652314142883974) (lf 711652314142883974)) (lf 3825639465) (lf 15772442819) (lf 3457325)) (node (lf 3422871587) (lf 139100905971869) (lf 68727060930667) (lf 3424613)) (node (lf 8560118005452542083208) (lf 4899528771) (lf 1657386792661942320) (lf 12482723845)))) (node (node (node (node (lf 1597603) (lf 1187847) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 129207314800843) (lf 1859795)) (node (node (lf 1812111379) (lf 17046896664) (lf 1812111379) (lf 1812111379)) (lf 1482931) (lf 990910679573102740) (lf 3178765)) (node (node (lf 155033018785810) (lf 138555109113976) (lf 155033018785810) (lf 155033018785810)) (lf 1116994424494424216) (lf 1062977070778040484) (lf 3408193)) (node (lf 88253503491431971867082756) (lf 3825606689) (lf 132507057873101) (lf 3309935))) (node (node (node (lf 1122439) (lf 15301640199) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 15906513101) (lf 140754200232120)) (node (node (lf 29138736029715) (lf 125356405981236) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 990912328639266970) (lf 3211543)) (node (lf 10537361557) (lf 102816351084699) (lf 1117024664621449384) (lf 3162443)) (node (lf 1368103) (lf 15235326147) (lf 8855504637150434525356) (lf 3375481))) (node (node (node (lf 1286289) (lf 12080783412) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 132505178595533) (lf 141304358887615)) (node (node (lf 117110136316053) (lf 1785928) (lf 117110136316053) (lf 117110136316053)) (lf 12819308695) (lf 1859683) (lf 3162407)) (node (lf 855771900802187414) (lf 8389107765) (lf 130307900137643) (lf 3473751)) (node (lf 10920724715757726105608) (lf 97926090784102505085681668) (lf 140203773485231) (lf 3383707))) (node (node (node (lf 1695879) (lf 16644186232) (lf 1695879) (lf 1695879)) (lf 7583703085) (lf 46734814781461) (lf 3195139)) (node (node (lf 10330428900450345598996) (lf 16107913328) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279119913) (lf 59930162520101) (lf 3309873)) (node (lf 12013838499) (lf 1135011022429847708) (lf 59930565189709) (lf 3359079)) (node (lf 58827831877675) (lf 13356253318) (lf 141303419363561) (lf 14227767301)))) (node (node (node (node (lf 172037) (lf 11274616839) (lf 172037) (lf 172037)) (lf 4094009387) (lf 1679437) (lf 2039929)) (node (node (lf 5570256915) (lf 116559507521576) (lf 5570256915) (lf 5570256915)) (lf 1532083) (lf 136903762026649) (lf 3293453)) (node (lf 120407060603027) (lf 11584834534455804051498) (lf 7449894951) (lf 3522881)) (node (lf 125905424130211) (lf 1441185969645944864) (lf 130307900350637) (lf 3441009))) (node (node (node (lf 1122313) (lf 16107044871) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 8707854109071898132676) (lf 208915598770236)) (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (lf 103915996995733) (lf 121510733455517) (lf 3424537)) (node (lf 12684894365) (lf 846779546229620890) (lf 1925227) (lf 3178833)) (node (lf 10846892702916925472774) (lf 15235375299) (lf 1957999) (lf 3473785))) (node (node (node (lf 1417349) (lf 1187912) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 696403) (lf 140754603065534)) (node (node (lf 7822230220957683957892) (lf 16643981384) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12013854871) (lf 6778806307) (lf 3326247)) (node (lf 270361) (lf 68723570810909) (lf 129207851638955) (lf 3408225)) (node (lf 128105521160359) (lf 125908377182403) (lf 1144046262788145326) (lf 1187845))) (node (node (node (lf 927837191354318982) (lf 2080913) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 186922681532436) (lf 3293443)) (node (node (lf 119307280507029) (lf 128658162139236) (lf 119307280507029) (lf 119307280507029)) (lf 8120639513) (lf 1603336999258325028) (lf 3424565)) (node (lf 15235080355) (lf 174826577149998) (lf 68727060930661) (lf 3506535)) (node (lf 10994736874783114616866) (lf 1477224663142154308) (lf 141303419314385) (lf 15301640197))))) (node (node (node (node (node (lf 1335429) (lf 16107217008) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 181424519471170) (lf 9445818464107209818288)) (node (node (lf 663569) (lf 116558433779736) (lf 663569) (lf 663569)) (lf 1466419) (lf 121510599237829) (lf 3482023)) (node (node (lf 6789122479188201341064) (lf 131957099724906) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416524441) (lf 130307497681093) (lf 3391803)) (node (lf 29139809902627) (lf 140200551866527) (lf 68726792429645) (lf 3457387))) (node (node (node (lf 1351813) (lf 12483354682) (lf 1351813) (lf 1351813)) (lf 7315365933) (lf 7315529805) (lf 25233924152)) (node (node (lf 14161191059) (lf 136350717116456) (lf 14161191059) (lf 14161191059)) (lf 1482805) (lf 121510733439179) (lf 3260687)) (node (lf 120409073868947) (lf 105016045559963) (lf 196819963920422) (lf 3342661)) (node (lf 125905692598437) (lf 5033730115) (lf 132507057823917) (lf 3359091))) (node (node (node (lf 684626317392527492) (lf 16912539772) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228259887) (lf 1071971074416656582) (lf 141304224653501)) (node (node (lf 83418980840616371454885892) (lf 125356808634426) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 846777897163571364) (lf 1135028616763703500) (lf 3244315)) (node (lf 8117414157133615939732) (lf 4094124061) (lf 13355929156955920744490) (lf 3424597)) (node (lf 783718705347707014) (lf 46734412128323) (lf 1648379043718709294) (lf 3375485))) (node (node (node (lf 918828892453732484) (lf 15301640209) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 14698586323) (lf 141304224751857)) (node (node (lf 10268893331) (lf 128657088397396) (lf 10268893331) (lf 10268893331)) (lf 104465954029718) (lf 15772459235) (lf 3195179)) (node (lf 2885984291) (lf 139100906021037) (lf 1071985919098699946) (lf 3539297)) (node (lf 6789194545579406164104) (lf 8412670172895966150788) (lf 62129722499121) (lf 11275378728)))) (node (node (node (node (lf 1597575) (lf 16912523388) (lf 1597575) (lf 1597575)) (lf 129205167022243) (lf 120410282221763) (lf 811059)) (node (node (lf 1712273) (lf 131951596797976) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 990910679573217428) (lf 3178761)) (node (node (lf 7969822190145161576584) (lf 136355548954736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280873) (lf 128108474179749) (lf 3277119)) (node (lf 55528357437477) (lf 4228259873) (lf 110016824868412175078228012) (lf 3342701))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (lf 12684992683) (lf 15906480331) (lf 136904835801273)) (node (node (lf 14161240211) (lf 12080185396) (lf 14161240211) (lf 14161240211)) (lf 11363464596172608782372) (lf 120960977617098) (lf 3178773)) (node (lf 1946378261) (lf 105015911276715) (lf 136904835899561) (lf 3457353)) (node (lf 8412490009117514285188) (lf 97322144410151951708749891) (lf 139104127590573) (lf 3506547))) (node (node (node (lf 630813) (lf 10201735192) (lf 630813) (lf 630813)) (lf 7449468971) (lf 7583965261) (lf 140754468831420)) (node (node (lf 117110136283283) (lf 138550948364346) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163456660) (lf 1135028616360984732) (lf 3195173)) (node (lf 10671579287) (lf 68723570860085) (lf 131407546245291) (lf 3359063)) (node (lf 26940786663433) (lf 55530505183301) (lf 140203907735759) (lf 3473789))) (node (node (node (lf 1695889) (lf 16107044881) (lf 1695889) (lf 1695889)) (lf 3288719401) (lf 14698569875) (lf 141304157634800)) (node (node (lf 1253401) (lf 17047388244) (lf 1253401) (lf 1253401)) (lf 3825639449) (lf 15772442787) (lf 3522861)) (node (lf 87650737709102135901454371) (lf 851282596235411612) (lf 62129722712141) (lf 3457381)) (node (lf 8560118009301034123400) (lf 4899528771) (lf 1657386792527724592) (lf 12483338298)))) (node (node (node (node (lf 873787397950718084) (lf 1105937) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 129207314768067) (lf 1859763)) (node (node (lf 3422724115) (lf 98967321215016) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 680007) (lf 3195149)) (node (node (lf 155035032059931) (lf 17047683192) (lf 155035032059931) (lf 155035032059931)) (lf 1531963) (lf 1044961022799544484) (lf 3440961)) (node (lf 88255274378863047984037892) (lf 11806195463340117327904) (lf 132507057873069) (lf 3342703))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (lf 15906250925) (lf 14832738501) (lf 136904768684216)) (node (node (lf 29139004465171) (lf 128654940913716) (lf 29139004465171) (lf 29139004465171)) (lf 11363464596172608667668) (lf 120410617757850) (lf 3227927)) (node (lf 12684861595) (lf 855787295844221098) (lf 131957033566376) (lf 3195211)) (node (lf 2751782947) (lf 14161600707) (lf 9298240007368015970476) (lf 3408249))) (node (node (node (lf 1417361) (lf 12482723857) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 114912791199888) (lf 17181958382)) (node (node (lf 117110136348821) (lf 15301640264) (lf 117110136348821) (lf 117110136348821)) (lf 12416508055) (lf 827491) (lf 3211559)) (node (lf 1318945) (lf 8389107757) (lf 131407411962059) (lf 3490135)) (node (lf 10920724719606218145800) (lf 97926681079912863791333380) (lf 1144046262788374734) (lf 1105925))) (node (node (node (lf 1433759) (lf 16912449553) (lf 1433759) (lf 1433759)) (lf 7583703081) (lf 186922681647172) (lf 3219847)) (node (node (lf 10330428900450345598984) (lf 16644784248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279119897) (lf 59930162274341) (lf 3277107)) (node (lf 15235063971) (lf 1135011022027194524) (lf 59930565189677) (lf 3408231)) (node (lf 58827831894059) (lf 13826056326) (lf 141303419347177) (lf 14228168788)))) (node (node (node (node (lf 303109) (lf 11275395112) (lf 303109) (lf 303109)) (lf 3288703013) (lf 5436448843) (lf 3080313)) (node (node (lf 82814444134824463330082835) (lf 14631108648) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466531) (lf 16644776148) (lf 3326221)) (node (lf 120409073885339) (lf 11584834534455804051482) (lf 7449665575) (lf 3547567)) (node (lf 99517413499043) (lf 1441185969377509408) (lf 139104127639757) (lf 3457393))) (node (node (node (lf 40134926082057) (lf 16107233392) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 14027448523) (lf 25502392380)) (node (node (lf 46732801155093) (lf 17047126068) (lf 46732801155093) (lf 46732801155093)) (lf 99517816152213) (lf 139103053766861) (lf 3490073)) (node (lf 14832378013) (lf 855786745484361882) (lf 61030211084331) (lf 3211601)) (node (lf 96218610196643) (lf 8338874188302428700867) (lf 7584211051) (lf 3506553))) (node (node (node (lf 1679493) (lf 14227767313) (lf 1679493) (lf 1679493)) (lf 11745452199) (lf 5704933443) (lf 17114710206)) (node (node (lf 7822230220957885309060) (lf 16912449608) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819161239) (lf 876643) (lf 3408169)) (node (lf 88521290514576) (lf 95509714816837451367415836) (lf 1071986469458690250) (lf 3440993)) (node (lf 101716705222821) (lf 125908377247941) (lf 1144045712696787118) (lf 1089553))) (node (node (node (lf 1187857) (lf 92369177608216) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 119311307530437) (lf 3326211)) (node (node (lf 119307817394327) (lf 131956697071716) (lf 119307817394327) (lf 119307817394327)) (lf 66524279021593) (lf 1603340847750348836) (lf 3473717)) (node (lf 12013887651) (lf 12819325103) (lf 62129722662989) (lf 3539303)) (node (lf 102816082665643) (lf 1477220814650114056) (lf 141303419314353) (lf 15301910628))))))
set_option maxRecDepth 524288 in
private def p2445069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x268c23d80b305952aa643684d90c5a18bc27c8a69811e02342b4856b14d12a9e2b9863c8903120442e4aa3860a0b2a240c4f707820b64428819110aa1f243d4818507a221845518871060a13cc037806b00b2015c02a848108b62a9c43285b90976199c328849306ca0af40678129096a106c1de861a8903127443684d900da01ac40c89a30596120406780ed05ca186c0be81c6954f219431d887909762a96333864c95470b6442883d110c213dc0c888550f920614279805900ae17842da849d00d62064182829505960b1c24480cf068203b44e98aa10c7a21e2550c06d00d60d941c686610c992a7e3268878953b13642b584f89537000c36b86758f8a19d24a8c95100d12a56111821f07410b6643684d905b221c42b585bf15292a6650783fc952b217449bc3f108a217a449b879885b321b454a82d8952f15242a18423080d2a563e4887d0cc62a4e5358878951f0c3c0f842d9830a21b426c808f011a022416c85690c0e182c2de853110ea2a3c0f381b512792a3e43a885d09b20bac31289390f6919de05d82b085b31dac0c2886d09b2023404484f910ba0f444308a8f10ea19dc17581e7036a0b6449ec523123b24f43ba42d98b7a21f4175865905b20bc417e8855123a213a33bc86d09b2061442e8a8f10ea023404486250f6a1a343ba867703ce06d437d467790da13640c2885d151e21d431287b50d1a1dd41e28a130cee1bee1f885248cef21f42e285bd02ca072438386fb102a1f7418081bd0cb2215436b8379070619dc42c867505120d0c18f8003012a0ac2548c15d01ed2a3e04680890a620c240f84a8d8b7a2a2e0da852295130bc41448343055d2a1e0c2856913152a162ef86068d2b1a540294a8385d61892540c1eb10a129fe1aa82f1139929f61a08a7b94ae18fa53cc9cb0c4529de49487b894eb187c43a4a7394da2172538c45d14df02fc23c4a6d87a213e24dcc2f70c45252e4dc84f88ce719cc4a54a6b8ae618ea533ca670f7d29a6305887094cf26ec23c4a6594b221d2531c0bf056129861e88a5f89f22976494876c94b715b452cc63b14af28ec3e44a5587a213e44dbc9b708ed294e4d784fa8e6b1f0c39a4373876210ac1f3437186e601841b842d782e20b5c1654a5188ce12c2527c6510c9e13144f54a4d886a10c42894a4b92e61062524c43707c1291e21b83e6948b0bcc01f80f892b713044ad4a2394461bea521c2f10c4529064b5861e947f0de41714a3d88f61d1451dc68314731edc30f4a3793ce187a397c7a10e5d28d60d28a33852a0b2a518c5690a2528be31189d9145b26c43db4a2b8472019a514c3110c65289e2e4897a944b1f3431d4a238f961b7a510c3550c7d287e3dd87528e9f1f543a74a1d84ee076250dc9910ed12866298866a8e1f1a9c3c9870e942f06a42968514942b137c509c3f10a411aae273861a8d0301a434086aa94230d3c18f4a0f8eea1f543944a0d824e12da500ca010ff9282e182863694131a0c3a2847c940f057407c4a058b4a019a370c7bb0dc1280e4dc898c9403008400f89a693d716a44f549ff924e1bf24fec9270e8d27ee26b852093f3135c29249f7853a0e0c19c49f584ca01f24f9c3050c6927c638a89ef8f961bea4f6c7cb0ed527ae2d5806693d31d9435f49e78d0a1ee2361c7c30d8527963dc87bb0e2d278e38b86850f7218824f0c29706711b163e286c493bf15f44c549dd86ca0ce24edc29d05c52766010801d13a9275e1ef806693ab117423d49d3852a0c1417149d1869218fa371c6870dc5273e2d78066939b189431f89cb8f6e27263e587c8938f1a0c3e4863e938b1a0c3bb49c3882e12da381c68b0e0527063a28683137f1edc31149bd852a0c0417249bb8d121d2a4dcc47b136f1dbc3d08748936b1d9438049b38e5626c63e58744935f258437f49ab89ae26aa4d6c9910f6926ae010801f09fa25ac31249a98f721eec3ce49a789ae13f24d2c2a1053e005a36cc7b30db11c16346870493470a1c30949a18d1a1ed4312499f8f7e0ffc4cec6890e61266e2cc864e9333137c30949978c4a25a64b486fa932b0a5418282e493270a241a782ae93231f543ba498f886e019a4c6c3d109f9262e26b84fa92e710b44b94989874e108420383d70e6a1f0c39249878a2e145421c85a700cd261628b851508720f824c1c20f0acd260626c856b0a8525fe26c85730a8125f63e387818faa1e024bdc6650cad25e626c854892ef10bc118806692eb06d40c14973885e1932195c619065612c24b8c4eb0c3525be2e7896d8cc6195a4b5c76b12d31f2c3db49678f421dea4b2c0b308f1258e09384b092c31a1c3b7495f88ee1a343a1495d8a32144c29781ac926f1a3449b49418006064c4a0495b897e019a4acc3691269255e15182a5002d25562b08567047a10bc03349538cc2196a4a8c6a3129f014c33b8696929b16fc291494b8ce2000a4a4c4ed082e15924a3c4ed09de005a4a2c0c11287000c4a0c0530ce21f0c34a493f8cc2196249ec68d12771ed430f49398d1a0fc449bc7750a4124d62d0859f00cd24ce20a84ae926315f4497c3550c7924b600180690cea1f14351492b8d4601a2494c63b124f1a143e649258c2618843d387d50f69248e1da83b10abd0afe0d1829b057e005c1ee84909243066c165491f81aa124248ec0d50595246e094800500cd) (ReplayFast.packedGroup 6 0x1a0e037806d10321f844a385da8ab3015402c8649099e133423388790682197c30d85bd0ab221d431f87c70f921a3434187750f6e2a0c26a8a8b05c11566037806d10321f8433289d30bb615644a380a9067d2d062ac8212967f0bb41584b2581160224188849d16492cf60c284fa9677116c30d4b39869e18fa59bc7b7166b1a0c3e48a209667035457d82c896631dd434687c70c752cbe43685c90c0d2cb62e484df10d92cae2b48b2294ef18842be8a76965326443e34b278faa1e62592c0d502212c8e53b862096430d2442c4b1f93921d7258ec30b021d1dae3b5898a963716fc26f8520930713bc4c14b19853a0cda344c6890ec52c561bc8b150bd52c5e3308ad70bd92c562de86589627033c1664b1195fe186a587c19113152c362b484f8938b27143d44b0b8f761de2584c191055e26bc4c64a6794ce1892583c05900aa133a582c343063d1a2635f86890f4505d602b87e102ea06b2581c29510a92bbe158829d15dd2c06082810101611e9e34687a70c252bfe008801309e12bf605989c095f70d0431f4af983220ada57bc27703ad2bd6185884e95e71d3c3da4af18c4a21d2577c34310b127064e08ad295db01ac02a80af02552bae0358819015603b2574c10905aa0442573c0550fc2029c06e4ae587060dba2dcc08f011a17242c98606894721b426c81cb0b72128c27d87690d1a1dd443e808f011a199430485bd15c7148456ec3f110b9128e2b584a310e11a1e13b85ea8b7321f442e86870c5221b426c81cb10f215cc27d87690d1a1dd43b586830f3616e2343c1cb10da136434384fb0ad621c442e898d15ba2182343c7690d1a1a1c56d885c8edf117423b46878c52015c27980590b6a19343438aad10c11a1e3b786870e921174570c47715bf0f4442e4add90fa072c4368adb0d1a1da44c585690ae621e45568ace95b70fc4332886d09b21dd42908ad78b7a195a534c30905c9128e2b98a690cce21e206fc1cb10da136405980df109e128c430885d08ba0f44501468594822632251c0b3094621e426c849d091221d430f87b70d061dac27d85690ad621c4567887c894713642b984a310c212741cb8874894718ec3e686850e8e2b4a06fc4a301be2b5a56cc30f0c652b5e43684d9039621e452e84fa8b7321b42dc8871154b11442df85e88b73016402b84f30b7221b426c808f011a181c2de8a12872f290427d40df89460e5c07781cb10da1364279887d01be2a9443a49258c4e25ac27d471d88ba249206fc0550fc21984328848901be036c0088013014e0a6c38e4a8589b213ea251c39701de21b42b485730ad621e44388a850cce194c24484a295ab106c25b4a85872e15a4436857310f215ac4388aaf011e0234037806d15092abe331864e872f02cc436839710ea2abc2b485730ad621e44388aa10f6e1a0c3a2887d159e12244308ad388ba11e2568c15d07352b3e331864c9597265c15b4aaf872e21d40e5886d09b22a9627d876b0d061edc550c2fd0c490e5e1a080ef09e621b402a87e1072e2a842b4856b10e22a9424480df01b60af40088013014e1c76278861a8d171a2c38e4aa186820e5c4d181cb10da136427d87690d1a1dd442e83f10a422a4e2de865710f9268e330887c872f072c43684d910f215cc55387cd0d0a1db427d42d988ba268c23c41cb90da13640c281cb0d061aec38a8777090221d45578a9310a2064442a82d9052e0b2c16380b306820d9443c85731542213c17c8ac101c20e5a550c49d10c2217422e83d108f6268e4fe864085b313640c28a9310a2064442a808f011a015c02a8acb01662b3c427849d01fa218442e845d07a211ec3a187490d1a1a1c3d3876f134613e416385690ad626541718375154221c40da864905b12b3e4288acb0166061417c8ac1052a03841638341072f0b8c1bc815d05f203e40e88396959b057401f82f901f12b2e0c28a32955f120443a8aaf15930c1442a4ac5924e2a9a557c19115530c244284a93811a02240f381f1036a14c44a68870924f249c3b64a3b860a2aba3dcc4510bd11afe22885ee890328ec0e542d9958a181a0e5c86d0f920b64428848110ea2aa435f8a93109e0d0417586250f721a1438b87b50d1a1dd426c8aa710f205741cd83a106f209dc0e5887d10e2198c32c8ac58b7a148a549c1910606215235fc2d910a22aa40c888550d7e0c0c42746bf85b221440c88855030a2aec240887515520bac31287bf0d121afc0598a93140d2b0e1e784f8957b0fb41ff4a9385b22144554886d090221d455e82eb0c4a1efc34486bf01662b0c24487b90d0a1c5c3e484f303a203cc1cf8ac515252b1e2318672958b0de402c805710fa196c32986630b692b0e1758ac182ba03d2554c2d910a2064442a8185155e061416c88510322215455e8abf109e12045548874957f03545194abd89020b64428819110aa1ea43a2886d09b2218422e89a3030a128c23c80b306060b2a55dc29505992ae61e08492956f15a43294ab590ba29b44304ab388be11844a14aa995522ac60598a32955f0a541634aa986822aa2555c2990536005a2bac4d90aea0f4c27c4aa985fe057431387b90f7e1a1434487170d7e0e840e880f889030b64428819110aa1ea43b58745030a1204554886d1556218443684d909f215a42b9856b10f221c45528aad89762192555c4d908ba)) (q (ReplayFast.packedGroup 6 0x2f7649a864e97b7081c19b46a18d4201a25ecc23104252f5e1f88bb697ab10dc28c4bd386ba18fa5e8c0bb06ba0ac234ec0530eb21a725e7c60d09f12f362b6863c8e5b1eec396840097672ecc2f4470f8e1e01a233ac67500052f2e051813501b905ee0bd8179066d2f2630b84e709d6084c19b47c986821f2c3e4863c978f16f432f4bc5841e0cda5e1c297066d2f061368bbf836a079a5dbcbb70a412ef62978632977715f45da4b278bd21dd659387749773137c4734bb78c1a126a5dac5eb176718f45d8c9c90f352c4619f8337026e2552502c0690d421a3a2d9c5a7140916c62d880650b6502be0578b10975f018c03085b4975b119c25d865114a225ce257823d026e25cc0334bab84c6084a5d4c4c50986019a5d3c06300ca0dba5d2c4510b7e15b42f449ad8c4226b42924ba385960b1c0a080da97430d244644985930a00a428b4a5589ae295256cc53115b12e7e3d4861297370f4446a4b99833a14524fac03913e92e3e2e883850cb12e262988b6f861218ca5afc5d116af0e2432c4b31804a00a42484b1d8a56146a58bc3830cb126be0c889af161d2c1e25884b30776106a4e2c3f10c26271429046a18f861a824d7c9af055d2b861d8841a9437148450d84f895b700940a089ea95270094014849292bf19bc32b47918f861e4235cc06901ca1a9c3c986b88ed71f2c3b5477990ca12ec079877910e9255e1bc865e928f0a24157477990d21d4e430845d15be28b23a2c38305d10afe1e883fd136611da079c0f310fa1984432865b06f20afc43884bb10c2251c22e87530eee1de43e587bb0e8a255c57088688ea70afc43880f310fa198432d83791526251c4af87bb0ea5257e4ab886909ae2b8a4abc79d0e2e19842cc864f06822dbc319852f10ba21442288277162d1d4e43280f30976218415f894710fa1984549885d0ea6198432d845d00ae01541f88b570936149c43480e1036a16643278383132a0dba4a3c06d00de176c494c87d0f47198432b42bf81e6199c43e85b910ca03cc25d886116b221a422e885d07a2257c56d40f381e621c415f885d0f4614ac43484a3144e21f23d1c87d10f2023c046866512f6182c2b489290ef22d3a15fc0f310e20afc295887d0f3f199431842bf90f221a426b885d07e20afc29087770f961f2443e897b0b921dee535886c8e6315a431d42bf8b7a25ec43e40f390ca2c1c233887900da015c3f0881900b2178407982bf0b7a16fc549886d10fa156432f885906f20d2439887cd0f9e1f243dd87a10f961cb43bc879f0e2a2dbc31b877b10d216ec26b895716be185c4a3849101420b9456e81b50a491dee233806d00ae1f8440c84e70a5e21744ab885108a215a43adc2770bdd1cc643c82bf15262dd443e42bf960e03cc43c886508ce1f8440c885d08a20fc43bd88690e621ddc3ba87cb0faa1f243cc8729168217a45af886d0ad2139c15f85128e6321741f8877b10d221e4583886501e6119c3f088190a4213543ad87cb0f9218ec3988b9b0ad20afe297861b0a320afc0ba475b8ea21d6a3bdc8790afa135c59885208eb7022c04485210c1a21742288b990936213c0708b1c8e6318fc5af885d0e621cb422887650f761e8c3af85ed0726134a079c879160e121c24e884f10ba11441f880f30c1a1dec54985210eea1f543ad8b468ef70234044862d0c521dec3e687bb0e5a1de42008525007e06d45c7477b8c762d042b4857d171221b2079cb0710ba0fc44328451093a213c244848710f2119c02b805517321f2c3e480f30ef618b443e855906ea288442a8b9d852a0b225cdc4d509ae18ec51888688ef70fc45498b9b0a4103ce3ba877b0faa1e843ad87290eaa03ca5cdc4d509ae21a431d85690a32144c297861b052a05d25ccc72b0ea21d74079c401093603cc2694b97894e186a5cac57d07a22e4e31d8b9193fa11da3a3c7bb0e8d2e3e0f788508edb1eec3b646bd8f761af25c6c55d096d2e2e3dd872c971321a4273851292af186c2af8561082e05fc4ab4b87802602a456a4b7593a22dd25c2c06b00aa2df25c1c5bf0a412e0630d89a58fc220644d24b7f80d6015414e8b7d854204a25bdc4d70afa29b25bcc29d0c352dde2b485bd0ac12aae3f088191556186a5bac55910b12dce4b38754934326843ba4b7196c21c625b7c2eb07360e640ae8277109e0c4c4284b6d8afa296253cca7913a12dae1bc82e096d30a5c3554b678a0a186a5b2c3c114592d8e13b85ec96c31e843cf4b5f878221745aec3f108a20ff25adc2970c35255e4ab82108d4701b403786a2945b187c516847696b3168c047808d0cce26d6295860a8e971d2c4da82b08d47139c2ed469780d21a8c3e282750d2e014a5abc65716ab16f45a9c3f113f52d462b58a8488e3004400a8470890321b42b5848115091a963528068969f16f45968a12969b03840834b4b8b462aba5a4c451168f05742694b45852a186a3b1c7650ec515661c18558968315b431d46838026049c56a45598ab2016402a86830cc61334267846716822d0e2e4865e96832c640368057042606040bf861a951715ac27d497d92fa150a341c55900da01ac02b80550cbe0a7419b83390d0604ac57680111682186a341c4a9024e1a0c30d49cb9396190a541ca791441156602b80550c92156414b83768ab3192402b80550ab20dda346c57d09f1) (ReplayFast.packedGroup 6 0x13fa640c30b0a5618ca4f8c0bf17da27c41584c7f89de08142b04c7d88ba1ab263dc289069a31e606082b098ef003c00580388847150c211854898eb1b1437381fd0642025408a4c7389ce167428c4c71807e100a637c57f089e17a2636c191132e251a635c19109fd31a647d891910fa2eb447749738ca219344b984b0975b12ec326846715262eb2633c4df0f4d31961e0887b109220440c281870a3219cc33c85690b32168c34a86a5121a244c21285c10bd1318e17a834b85120d2a630c2b308eb183423a84fc98bf11445b14c5d88be11843394c5b8b1a014c3c74c598f8a315e185889498ab16fc3434c53837206dc4964c518a2e144c11d81ac989f293422b4c4d84ee0e621a5c34b189706341574c4984ee1f12525c59914962ea43264c4788a22352622c90708a22362525c5af09ce193c11c822f0a3215842b283dd0886292a621c1450991310613b82ed073130fe28a85690b46244c47082770d7d30f63838a389877137c47e4c3985ea188261bc7db12d2290a34fc18f068a09cc0fa869e986b127461446b58cea1ad40724c338d661a62618c865001e002c0068736985f1e9c616c7b5148530ae1eb80030e4d30a618586348d3f15dc34f4c27861618ca612c5770f75308e14f81c6984315a43264c1f89ae1ab226dc289136227bc38382b3128e136c26e80c101720d2c3398695183b0f4c23b4c1b982e188260cc6c51255305e17d82f1112d1f6e1a187da982b08042b14b11841e2c42609c44f12a130461ef8518981f098c1338182981b083c5ef856098172f7c2af4c098ace1f2c1084c07911e2e944424bfd97fa301648685731209300e2df854097fb24345fe89049803037c4344bff89ae15cc27c4bfd89b213e2425c84b120e15cc47f4bfb88a200fc2004bf980ee17725fbc027004a0b2a5fac4ef17e70a6430d4bef8bea17dc2af4be188d213b430d4b9f8532186c0bb82c694930224023484b8ada15f447e48478922050c2464843853620fe235861a90770ec41ec8822902f004414d8816906f2ce431d857d116920ce1a7857d103620be4ff863c905700dc01c82e6904f018c09448238abe1f2c2dd47c382e61f0a40fc30b1101206e0c8899290330c2c4454817819e203e16582c9047206ba3fdc3e309191f6e14482ed03220aba3ebc29f05421e823eac417077d1f2e2af82310acd1f160ae82f907411f0e11681ac8f77063c4c54017900e005a3d9c7f70f651ec640787b08f5f202c3d747ad90261eb23d5c8030f551e863f987a08f271fac3c9478b8fc61e2a3b2c7ff0ec91d663f387588eaf1fbc3ab47378ff61cda03ec7e100f91c8e3f087228e431f7c3904035804600d2015c7d900551c4e00c87128093095c524404780460122022c023008d006e040801a80830204020402d8102011200dc02d003501060168040808b00b4022407d8fb601f2007c00f00f90036006807c8017002c03e4017907e005a3d9c82f002d1ec642380168f5f210c00b47ad9096005a3d5c83b002d1e8641580168f27208c00b478b9036005a3b2c837002d1d6640f80168eaf209c00b47379066005a391c819002d1c8640b801680e701cc00b407180e2005a01cc039002d00d601a8016805700ac00b47138fae005a03ac075002d00de01b801680a71c4c02940038e26000a369c7130da51b7638986dc80d31d64034467d8eb219f234dc7930d3519fe3c9867e8cf71e4c33d46798f6619e2368c7b30da11ade3d986b68d671ecc35946938f661a4a38fc7c50f151c2e3e287368dcf1f1437346cf8f8a1b3a358c7c50d611b563e186d48d5b1eec35647078f962e7a1d7c7cb075d1bde3e5870682df1f540b742298e3e08a204fc71f013d1bbe38f870a8d831c7c36046a78eca1a9a376c7650ead1a7e3d0869e8c271ec430946cb8f5e184a356c7ab0c251aa63d68612875f1c841d746a78e460eba149c6f7052508a637782288d3f1bb4114416f8d9605ba04fc6ad013d01a635480688d371a9c03440538d3e014a34cc69900a519fe34d8052800719fc001467d8cfa000a33dc67b000519e633c80029437135c50d40af815a02ba5c3c46f170d1a0e23786828ce3007c33849ad89ae26b24eec4e717c10b5e14f82d6931316fc50a4279852e2772062c08504f1007600e80c4818f00740634195803e06520cbc01f032d039601780e4837b00c40de43d780420f5a1eac0211311010e01083d48037006c021404180360102229c08708a5011600d8044818700740614a49811a2fba2dcc6630b71291e0148a4887eb00a4523403b80760fd21fbc03b07ed0f9601483e4809300d40244459811e116222bc08f08ad036601280d881b7009406d40dd804a0372140c08d05010a16046828482c3022c0b04047806a011a076c03701d90f8601483e085070234141415f8116057a0e3c039038d0f9e01483e687c700a41f143e980520fa20d9c027036506be01381ae8363009c0d841ad804e06b25e5c02517952b862158ae086e700a41b94bf18a5e18da338c4d709c2138c00181970ce21f0c3664bef84560a0a5f6c15d05de0e6a5f5c145099e2fa60328376933310542b247a98f961ea44cc4be7882a157a301c6030882182a5f2c415088d1e1e3d087869397272c3114be38aaa12d237ec7bb0df91e0e3e5878297c3166c2af842b0a252f7e2ca859700cd))) (q (q (ReplayFast.packedGroup 6 0xf341fe470189ce166401380290a311bfe019802f09351b1e1e9857f18d51ade1a18c4c8a3b1f6c478401d803a22fa26dc2f902ba0e7a1fcc4e3036e148a1a5c3b108560f8a0e8c4b1008f3364249401d8a3a22ac00e82ed1156011c48280e59992206a023ccc9008e23bc59c87cd069e22ac22e874705120ac405c8c7b10f6212440884770d5a0eac6548cae808f22ac65b8917069e0a24470863910f62124408866b0a56011c24e889517a20574072844b16722c7c26940e599e232b4495837b19ad011e67e8993069e0a2415880b311c222ac43d88491022124459c83c10f9a1f4c5c5868b008e09bc0e88403089624ac6788c570c6d007628e8919003a22ac333891304ee0bb41a1887b109220441a586ff0df21c044f78b610e9e26ec38a87c5074231641cc889502ae056c1bd8a4911c21afc47d892b0d4a1adc26d88ef194e11743b780e5079a126c4a783f91445136e18b84db093a12ec52880cb01a6043c0a78128869722ac1768343128e061c14482b101660d2c333891309b623bc63d80b918da1c5c38a87470dee204443d88490d8e045463a4c8796ba2382642c3f107f931d618f837b18d131b6455827710f6212440883a1073213441bd88e1125631a44a786750e920f341f68cbc89b722ac67e84db097623ea349c6930d31319e1bd892c808f22ac43e87c50742316444a8157008e0442631c44f06f6254261cccf907f9136e13b8493091e127444a87c50e2e2e2c67343af8512319a00ec8ab10f62124408891705ea00744778c390f6e0ebc26d8904875f24644558917003a30e43db89ef136223bc3da82891a06168c5448185075e2f5622e88ee816f139c5ea80b6987f113c21485e88d63061464243af990e1e9a05bc4e70a3214542fa892307c10076455891705ea246428e8d03068631b448286210f6e1ef44f78b6119aa33f41a1828905ea27bc15880b31512061c0c28c630dee168c239887d10f62124408881311f612ec25784b10926194c202842b022604dc1e088e100ce08bc358890d063e00741bd80b7125619d41f6846309ca0eba358c87d1026139c4aa85f5187d00760898317063e0dec49586b118ea007429e809115c201e40944cd5851222ac48b82f5062e03bc47d84a519a9340e336851c99cf0f0467388e09a03119c25d848e99ff0f8428c49ff93fe0ac267ec46711f533ee04285ec9827021c6094cf98e9e1ca24f8c2ef13e133de07582e299eb11442f64cf38c8a12ba678c2f3069a0d2c4a74c4186863102677c5910a2533b60608ad299d713542914ce988de0a8430d4ce788a231c2672c34317d9338e226856f0bd1338614f8cdf89de186a66ec29f12e12ade1a08ab699b700fc1ff4cd9826a028c06c4cd785120d0c5f6831f0dee1c5266ac46709762a4c246848f14a212bc0598135014604a41d8842b056201e40358341083624d43294cd38b32194a33bc5990a310d36144834d0ced27c614489f099a3073c2934ccf83e6158228ec51d117d33361a48ad099972154005800f001a1e4a663c18f0b12262a65cc7b7196b27244e84cab956611da28eccab115623bc28e82f505e6331c48b451d9956147465c8cb499931c0c3e98b38996b32d448b834f16721f4c3458bed11de331e61a8894997332ac47788ab051214741a78cb5122e2ce43e687c717161c1461a8895198e32e414486fd0562225405a88ab128e061c1a5887b10922044656869d195e0c84375824d03fa139423186ac998f238401f844b198b0fc42004a23831a0d2c1108a2303b1330e4cb82b0998300343ac4cbf8dfe32f639783fc997700343d74cb997a627fc5e84c339866007265bc2f5196b18843db8cb393922ce2658c4df0d5932be4a3834b030e250a656c28906960ac433f80950d920452655c51d11560bb459c87cd0dfa1d1c43d884910220a241a7894718f60d2c1588187017211743b786ad075619cc34a8ca9879a2382653c461017211e2652c9670d51307e60f87cc8a3b147445f4ca3817a03e2650c6510c9e16bc4ad451d8a3a246264fca6f193b117c230867499330f0428b4c9789ce1452634c6a10d4a19e41e3869498cb05e4108451d8a3a31a20eac0c101721a5434c86730d2606dc00d81d48a3b22ac1768289193a147444a89f1868627c228ecc9d1156325c48b845d06860a24185863311c214740c8818d120a14ac489827708a20fc41cc8c990e2e1c6426a84e10dfa2e2c5b08c7b05620ff405c8c64993b0a2464e8895017e0d0c64d4c9d9156325c48b845d10f62124408828906860dec185863311c214740c88187120a14ac48984510d4a0fc464c84e10cf202e464dc74b15a53266383872b0eee10040e685248a3b0d0c14489470dfe1be4380896116c21b8c3d389bb0a3a3244482451d8a56244c13b845103a614742f64c9790f62124408828905ea188c3db89b113de1bdc63d834b06862a24158818701721b1c64b8115063d325e17a86230f6e27bc43d884910222a240c3834b18f60dec64546c78d8e1b2433c83c70cfd325614f82a10f59324e20a856699230f4423b860d1319323e124825303a5322e31187b71362322a646c6a10d2a0f4c23e4c8b8d421a9434a83c7191219e226dc9ef13da0a240c88c6109b5322623080b914cd0f1e22f83c708ed321e23b84d5190b0f0428c49af85120d0c4d74c8387a2) (ReplayFast.packedGroup 6 0x1b3c0b5842312a11b3e0e486cf0dae06f26c6c2db00ba001c120821319f6204a367c7df00321b9c4a78d1108450d3631187c10d161ef44b387b713de00240028007039213cc3ec80290032009c1a685690a32352c26a84e7002e200c3f98d850ae216fc3d885210a460fbc6ca87571b1a1e4c0b68d97037a1b5c3678675032e0a341574d9784a236720b6c16d02ca0aba6cac7c10d161edc0e48d951b36365c1bd8d9d848a0e626cdc1b50dee27bc16d828f02ca0c7454483790fd6366618082e09b2f1f7c3ec841e9b2b1f7c3ec81f90496107e0de80690db50d3631187bd12ce2d843db878313de0024002800703921f7c0118019004e365400b89cb0f621c0440185bf09be34542f585410a86148c136827104ea05ac0da81bd03ce1b6420f830706021ba434c878b0f260d34688467789ce19da6cac009000e00146a585a313961ec26c9c4d709f136460ae8d8f88a6134a6c2c009000e00146c24d318012001c00286431ad62d046984d8d85b600940138d8b86ca0b326c4c679079611da6c3c8070cca196a6c2c56d0afa34c669887ab09ce1ffa625c3511895360e1c283369b030d441578d7f843e0e6204fc0b9013d013602683530742356406249e586a6056c4f24d7d8b9219ba6bdca210f6135e6106833e8d271a4c0204d778da2065a6bac25f0ac135ce1068385067d31e61a98c7893cb188c4f2839a9ae30d5405f8d6e8e9702fc3a58a709843135c1e88c2109f135be15886fd1adb1f345104d6b8afa190a6b4c7250d1e006c05f80429acf097c1094d518c462bce579849a9a9700a4013852d0a3532ae014802518c712ec386c467092519fe33f870c9527161c31d491b874e101a3f0cbf70fd50b6e0048007000a246c00b86170052009c6a587bd16c20b6c3f087ff0a3215a43dc87f28fc3002400380051a960b6c3de8b611236005c3f085e908a21e823f0c007000a002414a87930fc21ebc6a587b713de0a743f78a8903262a4c0c582db0f7a2d8448d801718de1efc3b189b10fbe1f6400c84f70bce354426987f702b632aa549c007000a002414a8793053a1fbc1a18a9305b6352c3e0868b0f7a2d8448d80170fbe1f6400c83a10bda0e640ad8c6285b7204c0048007000a352c14e87ef052a1e4c1a185bd0f821a2c6b387e30cbe0b4416d4d6792ae2fb216dc05b004a008c1c582db1a5525a617b89689acb10943b74d639ac20e6c0988ad29ac304cc5694d519aa2186401480250012001c00284931abf12ec39b4d5d8f7e1d8c3de8b610bda0e3c2694c9d831632726a8c0050012001c6a84d5b869218f26acc45109a5355e52b863c9a6300a40138d309aab064c1a882ae9237246c4094a938012001c00287e10f5e0bc45494d53841a158248dc91b000a001c00486631aa31ec43f087af052a29fc3c9491b9026196c1c5891b1a9f173c32b4d4d8c7a1ec26a5c009000e00143f0861f0f5d35260c889249a8f05741cd871713ce2a8203ec5d10b9e01f26a2cc5d0d9a06526a1c99d0e35350618586369a7f0174011802703da07c412c82829a7b0c4c31a4d2d84ee074a598c2ef0f1520be41782b082970444086814b02bd2a4e14a87ea8fc30014003800915261f843d8491b871201f23f0c6190012001c00288130e6e19843d1865b04d21f841c38331166201f23f0c7a30cc2196c13486190fc2017402d805f071601f448d8b31888612da549ca930c32016c004800700be001431c84cd099e2cc424e87f30f1634b43ff88131a7a005c2be84510c761f443b18b469a7b199469e4b1f86aa134c58f86429a7b1864004805f12f6289c32d85d10b9e106c03e8d3382a212da696c617005200240038005004e145c28c852f0a5618a42b48759002e0fc401f845108022e2c3ce85e90b7a195c4094a938c320024003800515261fdc22e8d2d1a661ec269dc57d002d34ce14e87ef000e001400487f713a21f343e7874716c211dc69987ff07a21e82699c6170052009c28b8d330a56201a69ccca70326062c69bc0c11a6b0f4c1e589429a67185c0148009000e017c002802719fe145c2b4852f0fe61afc13b87589a6315a42be85190ffd34be3d387c69a5b204c02e805b0cc2194414a829d06dd34ae0af81069a5316241ab8642950b064c5424d278b3a166c0334d2581aa0b22691c34105992dce24d8b730a49348650784009a3f0fcc4964d1d86d60db4033498f8c9e19341b5836d131d28ae327864d0a2a05145154d1b8f9a18f268cc45d017e1d2c23d4d17867208bc19f4d158bd2344e4d486209a23092c0b581fa97b3278419e826117b1343e0d485149a1b0d5417681911a09342e3438d0993da1e6a683c35902b20e82682c76d0dfa340e27d860f055d33ee1c183369283062c4a04cf98a4a06d417082e519e30e2c0764b6b836a2daa1adc35b0b1218f2673c4dd05161c1a66bc30505c13356019895087db118c1f6849a816b02d414682b0997b0d5417786fd0eda0adc15780bb016a183c14584fb09fa161c2c483c51285275e2478491028a275a4a6c4df1299302630b8c08996f00340078036937f118c33a47a98f5226fa656c0b3198525a605f89b912d20ac210dc167043607f262bcc570f9d32a637787d298eb26ec3654a6385de298a636c45d113931ae0c88b5098b30fc44694c5796c217a2511c08719f5273e2d689ce9037)) (q (ReplayFast.packedGroup 6 0x1aec52287a080bb1f8c21483cb00fa0fb402e47e380521ffc0c889ed13de2c3c4d382b70566089c1a987e28fd70d6431f47e380521ffc3ef801908520f2c1f686948e03071c1338d7487db1f6400c828d051619ca1e3c5d103ab0dfc32f40ff836a07b2011c2db004a009c011870080b7071c1704023813a0024003800500461ebc31387bd0e5e1b8c3db89ef136227b401487ff07da1fdc3ec801900b61fcc1e884d709f22634112818b141202e405f80c101fe109c1e384030ce61a3c02040ff8fbe1f6400c894f0d2a1a4433980411579016e01487ff0fbe1f6400c819100b62c3c4d383d307960174146828b0ce619e403e82b706a20d4c34c407d80521ffc1e583d303221f7c3ec8019017e35a40ea822103b1017601487ff03221f7c3ec80190566312c05f81d480b700a43ff81911921008e003800500121fac3c980290ffe0fb43fb80250046204c3f787e314de03fc3f9810707a203a402d87b106aa1dbc3a387cd1ad62ce440387570cca01f458b405b8fee11743f580290ffe017402d866117ee0dbc3278d2b8ad229525fbc66113e30e0c32d47ef9026001c00280090fd61e4c1f687f7013a0b6c07780bf02ba1fbc17180e101ea1aec4d88a3f0f62198425086348fdf0de41c189f10fdd2cc61a08bec94df016c0128023029528fe6b8861114dd0fb61f688128fc3038451f43ed8012001400383ed0fc21e2c3f58793166226b64d687b0966300a43ff8009000e00141aa87f3166234c459c8aa7100e1d5c3d586650b922c5a598c15d0fa21f4c3b1868b17da134c1bc84511b0d1f9e26b852287db002400280070f5e0fb43c587e7000e001400487eb0f260b6c171837916621ec41aa8bed146e1c5a598c009000e00144d6ccab0e6d1f9e3f583ed0fcd200e331865a8fcf001c00280090f26027416d805d00b6188c07687b702a6053c4e4873719561ec41bb833916721fba07fc2db00b603fc0af814d05c50fb602d80250046052c01487ff0c3e1ed43a787bd12ce1edc4f784d7000e001400487eb0f2602743ef87d9004a008c00c87f307e226b429081b504a61f9c08380e107da126c23287370d4a32ac33c87b106aa05b23f3c05b01fe057c0a682e6813b0024003800505d602743d987e70f5e1fac17887928fcf0bac0048007000a1fac3c98b310fc3016c0128023093a052a04ec813000e001400482eb0fc2202c3f5879305da0bbc3f387e3013a200c3d0409d80b60094011838b013a0b7c695409d80ba008c01381e703da14c404e480380521ffc26b82db05c60b8407081b508ba0fc45b947eb85b62fda3f0c2eb05b6009401382f10e030b2c3f544238ba6197a04ec25b0505017e32f85f50cb500a60148027013a202c02f8423100e168c58e442380120014003805f0e02200c01480270bc216fc3f0851b0ad2363469f84229b1b009c01487e10a3615a402f8701100600240028007013a202c2df830908471d6413b84230bd53616345874c8fc3001c04e880b0a5e1fcc00480050eb2017c38088030b7e114413b85ed0847001c0028009013a202c211879305da1f841bc87a50d161adc3ab838310252a4613281c68fc3178402f8701100602744058029004e16fc6c2851b0ad22a443f083091a7d1f8600387e1038d2a46003800500120b6c17082e905d60c2c18480e10f161d6413b85eb0f3a1af40048007000a2a4401f87a09b0b017c38088030012001400384df013a202c16d852f0eb21fcc6c281c705c20c2c3c5803f07e211446908b829b0b001416d80770fc2353617082e9061603b23f0c2670fc2196440947e18cc2204a02fc05f10251f2626a8523066e1f243bb405f813a202c02f88070cca196c1c5807d12f5017e02f83790fc1017e04e880b0bc2017a568c5bf154709dc1aa8bb488470b6c01280271545017e02f842305b62b44170862b0cb52b4600381c704ce197a02fc05d0052017c013851b0a2e139c2db47e1800a001c00487b11b0a178404e880b05b6017402d8025004e0e0c1ba87ef059a1e4c49787d30d1631043f38423861214bc69f434d93921c5204ec34d0c3a00a4013809d084615a429d851a884700240038005069a1d643f086210f7a2d843db89c9013a005c13b84230bd616fc3d587011a99108e0048007000a0d343ac809d002e09dc3f082db004a009c1a082cd0f260d5431087b10f7a1c045b08422813b00240038005069a1d643f082db00520094013809d0a3215a42d187b10c421edc4e4863d125e0d0416687ea813b00240038005069a1d643f082db004a009c31387b70f822724345809d0fd60b2c16683030f16204c1a08009000e00143ac87e115a2363432d4ad186820de4568409d8012001c002834d0eb21f8431387c10d161edc37b89ef139213543ef87d90032204c6ca837907061fbc1a18a8905120c7c18e8399030e1c1c04e82431b37118c4964d958012001c002865b0cc636341aa87b09b1b002400380050cc618fc3d847e185b60bac17a87e09a9717ac5a6ca370f391b3e5a6849a8847200c2df85ea869b001c002800908461e4c178834c88470b6c012802706020b2a1a6c009000a001c16d8025004e188c3db87bd0f06259c1a68341059a1e4c1aa835106a60d0c3d887011006137c36780170b7e108c29146cf8b46352a211c009000a001c40184df0eae1f7c3ec80191b1a) (q (ReplayFast.packedGroup 6 0x13e41e88861093a124c66c8da7896a30c24ddc85d00b203cc27989bb1b1a21843b8899d1b4b0f445ae4d8d8c2a27566b4849293771dc44ce89bb0ed2264415384f31552135402b8c0109de06cc42e89d5093a213c1f884510a4a10040da803f174621424eac85d016621841e889d49553016430a80f31552218424683b51b1a0f8a6d1c34d07352aa65548da31b1a21a45548da710ba13545308da49b4f36344348aa90afa36964d188789b1b2aa46c68da390e23686332887c9b3f049c25a4d8d89ce21b46c689a31551367613b84510bda36563ce8b0b1311363642e8d8790f235ee5d2879b13922d026bac45107a217a468484f895532aa443e4d6187e2286a554c63101e6185402c8aa910e214ac434885d1ad212344308d6110f235b632685f10cad358626a8a61165f023c04685690ae62cba6a3c5c910d92aa62f08aa90d46195a554c635159221a46a388790c6a35845544d69876a0f8a6b0c57d09aa064427d89611abf1f3c4974d478c6a0c1407986510c9a015c2f080590c6214042da854b15ca196269fc3b5100d0a4e33d82929a7312bc6184d3181aa123a693c59b07b6157c22283be97870d945e14d1d8ad61502012c02505c93326107856489cb0b2c163814109c91e3e14b82c70b170d841b1806689eb0a6427582cb058e145428b81410872139611e806682d3089415580530d2a1c1c3c784f502d2162c2728672935309dc31089a90bd532de2758518995710ec0a2806699430a5c6924c9f86ce193a647c6510c9a0da44ad4ac3923a0db432844ff8b0e2b0a010c021003e13fa63bc62112d62a72619c0cf01ae04aa606c84f001a003c005878a9817186417082e517ef054c0764bdf8b7e22da5eec1b50a5e21a442e853110e22f74298805700b214bc3d185ba95cb015c02a8ae497bb15a426b85bd0a462ea6585879d0f712e8e046808903d618bc0f34b8380da01ac037849881eb0f04036806b00de03d405984930933119c61840f58c4e1efc4f4815d093203d24c7c5690bca194c1a083a0800b00144c74b11800a347256dc005196d273e00289ce957b00146934aa5800a2f72515c0051455275e00289d692e700144b94a6f800a3282527c00518ed292e0028a4a941300146064a07800a2c42039c00500e527ae0028c0a80e300140384037800a00da415c005105501d600280748073001401c49ad800a2ea22d9c0050b65261e0028bde92ef00145d1495d800a293a4adc00513d52566002895a92ab00144bb4943800a261a4a0c00512b9019e0028066926b00144aa491d800a24d2405c00512b100b605f815d005203e464f869100591fde30c84b68e6f34e4569432b9abe202c328832b0f5e19843d6432b800a357c40586510c320cac39b8807092600e43fb87650ad201cc01a861f0f6e27b44c58185123a018406b8793161e1d640f585fb05052476002861f0f7a2d843d0832b0ad21c8c4f58935002e2a943d5480b800a18646af832b0e6e201c24987a110161c8c4a08141057a005c49a80d90f5612743d78813923a26223fbc80b0e6e357c19586191026127431488070fee1942409cd5f1026194439b832b0e46250429947f7892605043fb49418c3216a456d83e30925204e39b832b0bee14ca405c7371abe0cac30c848d100f10e41f14737800a357c195861900ea16642d6841b095e1cda3ffc3c109be0fc454c8b828fef0af406c432b9abe0cac39b47f3846a0a0a195c00500e20cac32947ef85fa351a195c61909620cac3f1c13702511f7e11682108fb30f4451647bb8b56193a353c139025510260028039006e26521f6c2c9059a0c3c0d742db87a60f2c4a0418f87e61024353409d89ae063c04e82b305b502764c587bb01390b6e629892b03a608844a742b38372323c291418f831e02760c4894280fb117423d819100520f2c15982b70c1e0a346b084fb0cf2089c34c405d800a00e401b828705121d143ab402983160a2c159402595220b8a011ccc9132500663318658801309cc3e24007829e03b2002c0050012001c011802506021e4c18487af060e1e2c02e87f700521ffc04e81c90c3e1edc4d887bf13d227bc05f807d05b631e450480290ffe1f7c00c83d307a2253c348802d140d0b6e05f80290ffe1f7c00c861108f60f4c1e883cb07da1a3c34a802d02b203e203ec35103260ada02ec0050012001c39b8009000e0014011802506121ebc30f87b713920c043c98cab1af500960048007000a1d6401487ff004a1f8c03e87af0c3e1edc3de89ed0e5e01743c587ef0f4101f60128009000e00143ac8023013a0c14185879300fa1e2a012c0290ffe002400380050eb2008c3d98025060a1e4c0c887f3135a0024002800700460c2c3c583050f2600a43ff87df0fb20064013ccbd1ad900960028009000e1ecc3ac8023013a00a43ff87df00321ebc30f87b70f8227b44e489ef0d161cdc65587b1004a03bc181879303222c3c1aa85870b120adc1578bd3051a30ca012c009000e00143ac8023013a0b6c3ef87d9004a009c3c5831502ba0b344e883410f8a0e6c137870f8e1e0df23f1c023013a002400380050dbe1b8c3de862710160c1418587930f1602fc3f1405d80521ffc0048007000a1d6426b8023013a0c2c18187af0f26187c6a481910f6e269c4c689ef00b91fbe1f883d119b501f60ae80bf0fc6) (ReplayFast.packedGroup 6 0x6141e080f50a4a2e0c0da8493016603e40e68533150107ae30f87c10d1613cc3bc806d00d601bc66583a503d605744c741eb80de01b40358ccb156a187c3de896709e61de42f084d7161e262c27c8851030a07ac07a852483d71874279808d011206d429981ea874b2ad4239861f0f7a259c5b084d70fce14846378dbf161e13e42f485eb09ba0e94228824500861c9436a81bc9b7f187c3de896709ae14843f387c10d161edc4f784f30ef2205403f87dd0ad2194c1a080b502da365c68f4ab58c3e1f0434587bf0ec613cc3bc8ab50ad2194c1a0815d0742179c2694ab589ae2ad25e7cbcf08ed30062468c01092536566ca8a5089bb13740b284fa9b7b01b4035806f052a0a7466587db10b12a6e54d81bc9b7713642b583969b7306143b5c61f0ed61eda6dbc495091e11a41f147fb802611ac3fd4db587a628b26d9c221044e0e826a6c42709a52bb605986bb01f128fe1778a3e8e470a74035846708d611a45768723067e05e46a64db1852a335a6d7c57309b22a9c27d8341030a0b1a6d6c46f08da1c8a6d5c7cd125d365603580551b2a004410781289b2b01b402b8723024e08426c6c0df08fe0f745c04d5184a624aa69cc06f00b2119c23584690832260c391483b87ba20ea695c3cd08ed1a5e138869696430de45904c2385c6308c17349db8706276a5e5c45d14592e16236861a96430e641c18b2092c711bc4b14b7583460b3250ec03f05f2287258ac63b14630f045184753882e1d4a571c0df0962186c14b8b8495bb0a8c3914aa9852e0b32549c417095d2a2e13b8a5f962a0e624eac27707410ae616082b90a2e26144ddc3b30c3521962ee85608ef7137c2a1475382c61c8a2efc3950d7d0d7616580a112ed037e2ef886906ba21d406f87528d0708841cc45e58ad2179432983410731037e2ef80591ad2037a0eec2e903ba0b8a0b4c61f12d613f206fc16910f2177c3bc8615092621a424680df09de13b439180cb06ba12922efc16910f2139c34185df10e20d7443a886d0c3e1ef44b3877a8bbf023c046806d00de168c302860b0cc6177a341c35d10ea05a443c84d5011e0234280861f0f7a259c341887110ba0fc429085bd10fa198c303477b93122172341c4d506ba21d430f87bd12ce139c43685bf15c505a6432835d10ea01bc02c816910d2139c27484eb0e461a0c42c82f79972187a0b4c35d10ea187c43e87b7139205a431d41cb824e0cf20b4c1690afa21c45ba8b2e82d3016430a816905ee21842468d690c2a12341ae88750c3e1ef44b381ca85ef1854036806b00de01644ea835d10ea0bdc2398869146e1f3430a806d00d601bc31d8c310ae612c44368d2b17950bde0b4835d10ea185c30a84d5091e297c427877b05d60bdc17f885510a20b241658341030a06a4434863f1a561f34436876d0ae613ea3bdca5f109e05a430a848f10c20d7443a806d00d601bc02c845d0c46299c3db80bf1362272442a84770ef62a2c54984e713752a4e4308aa9151713a456f886894bf022c0b48615091e2184044811102120bac0708a5e8ef713ac277877b10d1297e1ae887508ba2b746a841698c2a01b4035806f00b205a44eac4e709d226ee20d8d388397139c43684d510ba0fc44c4852110e216f44dd416986ba21d4036806b00de21a40e584ef09da1c8c30f80910f6e27244ea8ccb14be2184549835d10ea187c3db89b115a6030422e881500fe1f740b482db151505a606089ed09aa205403f87dd09f213f42be816894bf01bc036806b039613bc52f84ed0e46185424980a314a230c26c3c67317a61a5252fc0591ad127560e584ed09de1c8c30a805914be2754695c4ed09de2aa63918869155221825c9c57d10e12aa61ae88750c3e1edc52f89c90c2e2a2c0c28afb05992a2e1ae88750c3e1edc4f684d5131a217252fc61500da01ac03780a3096230c20e5c86906ba21d426a886d039615cc1cb49bb811e023402c8d690a06141c30249298e7e114a351c57d14bd0d761ae885c8a9715b45c9435d86ba21a4273886d0a9621c4351887d0f46361a2f9cd950bd1152e1ae88690a56023c046854b1b4218222a5c35d10d20fc4273852b0a96141c2b48b5910f213ac2748723155203cc26a806d00d601bc2de85f31252332c49787cd16161482494c6151452128406784928a97023c046806d00de181430586650bbd0d7655480f30c2e0164279835d10e2152c6c68c0109de13b439180a1137624a43178531004926ee037806d00d6152c02c80f3155213cc6c68c0109de13b439180a30c2a15446d34929811e02344dd86048a97218442e835d10e22aa4251835d10e224a4554862909aa023c0468a8b0a96181a545c35d137621c2494c35d10e22aa4251845d125226ee2e4887c9253023c0468d2b0c09152e2b4859314c221e21aec4f3155203cc30a805906ba21546b4854b10c2124c60080cf09de13b4391454b8a9621e42be885d09aa29822a5c5e109e603cc02b8059134619342da854b12510d7655484d513760d745454da98c5a18a40f84a8b90da072c545435d93760a9c2798aa909aa205403f80570fba016427784ed03661c8c048885d1ad20fc46d48dab10f215f427f89df09f22c3c0c9818b078a214433c8ba30d3206d41ae85251652190a6d5c0f3134619326d4c2a7155203cc30a84d500da01ac03785690aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x213c06f808b011201b4035806f093204442408c310566186c4d28b7f082e1fda159c06b00da01bc43a887d039a1c8c30f8c310566332c3db89b10cc621c440a807f0fba116c2338dad10c2058c3a980c101721cdc2bf85811b121a6239bc06f00da01ac1598ccb10ea187c3db89b113da205403f87dd0daa135c39b84fa8ea721d430f806b00da01bc618846710c21edc4d88ad2893321d4037806d00d60acc66582f10c3e1edc4f780df01661d4c30d849915cd1d4e1438aee856701f443a861f0f6e26c407a884f01be0a5430d845b05660b2c05980d510c22b7c23d46c798ca1582159c2b301be0a5430d80f5109e01f4045808900da01ac03782c5022230c433fc467093d0ace391829510ea01f430f87b713da13cc3bc8653150e0b1a080c173035d03ee1b2865280fb21d430f87b713de01f442c80f5109e01b4035806f06060c1c66587db10a101f6175887510fa0734391861f0f6a1d3c3de89670dc61edc4f789b113da198c43880f5109e205403f806d00d61f740378303060e0a741c18ccb10a2064413b81d3036a0ba407080fb020230c468088610d8e117403e849b0172135c15981b71a3d0d7e33f835e8e4b28140204723839a1c8c2f0866e8e4721d439182fb10a2215451c472390ea1c9443888790c4e1edc42a81cd14ca16242c3857310da037c3918bef10ea189c3db8753139217d42fb856109e6015c31f89d1068221641078297035e0b323a9c9c9136203d4427881500fe01b403587dd00de02cc06a80c910c21fac23c869518ba1d4c6184855939226c44f680f5109e1c9443c830d10ba135c31f89d1068221646508861131a0f440c2847d01660b3a3b9c0d509251c9643c806d00d601bc665887505e20d544e688748e47299443e808f011a15a42b98d470c09073643a81cd10f207ac52c470386aa343468d41cd839a217236ac9b113da2f3a1e2c1c105c1073643a81cd10e213cc3bc84510c9a15a41e2885105f6344c3ad43c589e61de443a81cd0c9a15a407a884f011a0224036806b00de0f1466582f10c4e1edc4f685331316061418381f0878b0f1443084f30ef219342b480f5109e0c346dc8abe878b290427987791841073642e887d0b72187c3db89ed10da136427987790c9a15a427c8a6d078229cc43040f5878a073443c81eb14ba03d20f5c87d0afa2cbc43841cd90fa13cc3bc83c501ea25843de87730d16187c43a864d0ca20d040e6815d07360de432c86d503d621c42f886f3860a18ca36ac3c510fa03d44b087bd0c3e21d43b9868b02ba13cc3bc864d0ca207341a0839b06f21c0c036806b00ae01540378ccb06de1bcc0c886d510a11bce06f82af056e0a1c05f861b0e46218236ac3c50e4a21f21e2c0f512c21ef443e83c50cc229d21e2c0f512c21f3c3de887d10f2187c43a866510e215f431d40f589ae21f406f806d00ae03d443883c50daa21e43798a810cca21d430f83970f6e15a42b989c910da17245c18561160621545ad8bf504212d6e1e2887d0daa1bcc26b80f510e22a0433288750c3e1edc4e480df160621545c18b5a9607288443c4a8190f221f459784fa8de721f407a8871078a1b5443c8a81170605742e480df00da01ac03786f30c360a5466582ef06aa24bc3e9868b15d7255c1cd46f381ea21c443e8a810b920f1406f806d00ae01bc02c85690ac2157c379885515d6106400a8be1052e0842575c0df08ce105c55546f381ea21c443e86d510f22cbc33288750c3e1f0434587b713920bf42c3858902ba01fc3ee819106aa2f4c3794ab587360e8412380c48de70e6c1d0894f048e1bcc0624a818daa21e44368a810ae603cc5324a818daa21e4436857309e60f1426b84f9078229ce5c18c008ff7272453546d5878a03d443884d710fa13cc036806b00de1de42dc86630c9a15a427c83c1093230021e2c4f3078a1de442e886101ea21c443e83c509ae29b42b48ace878b218407a887109ae21f443c83c50cca2cbc53943c590c203d403f87dd10ea187c3db87bf136227243b18a590b12161c3f5894f0e7e36441e8876e81eb135c07a88790afa13e41e089df030a178406f83c50cde03cc3fd861b1502214455a848d0da92ad604680891b512a060c88b028ff703d443c857d09ae13e442e83d11706218236ac86114c221721e2c3c510ea03d443c82fd10ba15f443e845115ae34521e2c4d701ea21e42be84f913be0614077806d00d601bc07987fb19962c3c0c9818b10a21b540da885d09fe0f141f885250eee27244f7881500fe1f741778355016a361a3fdc0f510f215f44ef81850ff60c142f0898f89e614dc31947fb90fa135c0468089061e079c0da885d07e2149456b8ba881eb21f4279877901ea21d4330864d03d615a443e806d00d601bc6658b0f13162144392c18506120e9236ac4f300aa01645d1885d07a221846db87fb01b10e9604680890c662f740f341eb90fa13cc3bc86610c9a178443e80ef09e6037c14a83050c3618cc575899517ba14da0e6c66101de037c175863305de0be442a885117ba265414a8aeb0c3503d617e861f0f821a2c3de896709e61de426b8ab503d605740e687e70a4206d407a85690ca60d041d0839b04ee0de442882951b3103d626b80f509f1073655a861f0f821a2c3df89e90f7a259c30e84f30ef2178426b808d011205744c7898b09f2) (ReplayFast.packedGroup 6 0x1ffc03f405590e2038c02d805700b216dc4d180f300ae016402d85b700fa21a403f850b01be015443e86310c66194415c83dd08fe186c555860906dd0ae603f807d10d2142c06f805700aa01641f082b907660dbc30d83250cb50ace03e8869011e02344da41db8c3e1ef43978c8482eb114468a40e390ea114402d886d0ad216fc5a685e8811700fc17c81d880ff01fc03e886901be144c2b481cd00b621c4436808988a216fc2f9407f80fa21a406f81db10ea03cc295852f10a201fc0448519034601b4035806f186236b4571408990e211442b4805b10da262458582b280ff076c43a807d10d214ac43e80f301be01b402b806f00b201fc28c805b0b6e176c330865915ca194203fc07d10d214ac438852f10a20fc406f881500fe015c3ee850d02ea1f0c0d6817105ba02244c8874f1312126c43680e10ac216f4290852709c2314c0718af505c9022603e886907e214ac438852f10a201bc036806b02ea0b742868057035a00443e1845101be022c04480550e52100401f884f0c4a1df4376849b01c230c430d846701ba041c31781088c4b0fc4228872908021e6406f898910da15842de8cd10bd90b7606f8b3a83b701f443480df05ba21c40ed893b13222624436851900b701f443485690b32016a0edc2dd00de01b4035807d10d2187429d81a91996187c3db89ef03c2076c0c2887d0b722a2442c45b9853a0e0c17042dd839a01f4434852d01be01b4035806f05ba21f42dc8ccb0c4a1edc4e489ef0a3206140ba87c30c8221e43318aaf15ca196a320c99310b22bec67d45b980fa21a40e680df00da01ac0378519034630c406f8dad16890b7617d8850839b01f443485690b46016a053c29512ee0d74008802480b721e402d863b0f9a279c578863b0fa61a2c3e887630f9a1d1c32082dd039a01f443480df00da01ac03780a70346186c6d68c30814f16e4428886101be205403f87dd014e0d0430d845b0d9e0b2c188884f02ba1f1423c847709a609bc13980bd084a2542367c45b12ca2182053c0df00aa0b1c166831101b6029c30d405b8c820b740e688610c7218ec3e689e714ea1f343a382eb00fa21a4036805700aa16e456980b305960b240d1837510fa0e0c02d4641839a2184045808900da01ac0378ccb0c820bac49782ef0f9a213c3a38a1f08ba2b4c42e80b307e21b3a320c6410e8e2892320c64110b22c8c43a806f00da01ac66582dd039a218406f8a71109e1de430d863900ae01546d6830b10fa0e0c1bb817b05c11de6036806b00de30c2320cb2310ea01bc036806b19960b740e6886101be0d3c32087cd0e8e1bf459d8289069e0ac405c8993030a31ec03e886901be205403f87dd08ee0f0428b852f10ba214469583c3195d0b7653282a1052a01bc036806b199624bc3e687470dfa073416e885110c201bc036806b1996205403f87dd134a0a741d1885908ba2b4c42e834f194e030469582ed195d0b760e680550b720374037806d00d616e4665807d10d214bc14381cd10c20d5449787cd0dfa0b7417583131ae2213a16ec287011a022c04481f103de061415a80bf109e0b7408341cd80fa21a452c887501e607345c184931b1a123a0e6ca5910ea07343bc807d10d2120629784808ef301bc036806b039a296443a85b91996015406c8013134a1de22dcc07d10d214bc04680890b711de606f8055054e20fc06c475381aa1cde18682ca8e470c0416346c781aa1292304c2a515b916e60d48a8e89330d3c31e4481893a0c4c31b41cd94ca214442e81cd109e00fc1f8849910e211443968480893301f4434852b10ba0fc4047808d10fa199431986090b7a2cb42908777139224bc564448188a20ace3ce875a839b01f4434849d039a21c42958d40839b01bc036806b164a332c42e81b388a21d6c07ac79b139224ba03ec06d00d601bc43e80f5109e01f40e681b30cc221e42dc8b2519960acc3e6849905661f3c5b087cd0eda01f42dc887d0366198443c866510e21204279805700b216ec0e680f301ea213c06f808d011201b4189885d08a2135c4c584f9174a17a40c283c110da16f40f3848d1a721b1a159c06f00da01ac07a884f00fa16e45928ccb10fa0acc0d945b990fa01f40d9866110f20734430885d0947135c53044999a1a21420d9c4d70366217443c81cd09322984430449980fa03d461a884e890301f407a884f093a218442e83a588ba2e520f5c45d14a906ce03e887d036616e407a884f094630a20d9c06f00da01ac43881eb199601f443e80f30ca20d040e681b310a206441d282eb1a0a1c5c3ce8a8a874b21c40f581b3131e01f20d9c87d00fa03cc32681b30ca203d442783130c662f7457282e083d706cc03e80df0c36116c0e680f5109e0c44592886110ba0f440f582cb030a26dc64141eb80fa03d4427887d10ba1144592886107a203cc18881b301be186c22d864d0ca2073405982c508f60e943a4885116c21d6a0e6c07d01e615a40e681eb153d073603e887d0cc219945c98878836701f407980f5109e13cc046808900da01ac02b805500de0c2c14a829d053e0a84665885906de06cc0e682dd03ce21446de86fd0f9a12043288b3910f1120603e887d056719843328879126221c20e6c07d01ea213c045808900aa043c083849d01b901f643e807d10ea0734391861f0f6e27b4331887101ea)) (q (ReplayFast.packedGroup 6 0x12cc19386529b8300541f0842b086236fe01d84469b7b119c1f24db986d2019a6d6c43107c136a621d855e93d7019c20889ea9b4f0a5c2b08595130e26962c589a49b43054c0a7833e8d970fc422e83fd133a1b2a6ccc11117e229224d0c9a10fcd365645f81c111560bd45414a9388da2a4a6c8c1b91b1b17142914ca3801a328a3ffc4df0ffd362e1e889ed136215d440ac98d194e11f440a84768f770dac3dd4d89852e362a656ccad0925361e25d8a6f0c9a273c6bfc13714a135c62e585cd107d358603b80790bb535262968a849a8f0a443d34d418c2e0b2a518cb610e5e17a451883fc8d27056c0ae86929a7f1c441be4d3985f631325cac6631729349e2b68aa29a1703a418a4c6b98d615ac6854bfb91262fec4884d1f80720ba268ec29f00e1346e1a78bcc9a270e241c5800e908f124442380d899f70e2c07582e899a30e2c07482e699930d541cd4cc1860e29240844ca38016003c3d6415982b2328a65dc6d10d3132ae20b8a38994b0d242b68c8f84ee2ed2641c34718253196337865a93c7278c5bf4c53938e1c52141c1ef03da08cc1414c4b852a0c043fb4c3991ae237c55388d8985f25dc06d8061035d30a60d182ca984305142494c118356139428c4c018706197a13ec5cd04fa18125fcc29b05321eb240dcd6510352bce22e8af30c3d2f7e1b280fb059203444ad4bdd8bfe17dc11f4bdb88ce2944257811f0822019a5e7c53714512eb61b38bda97530bf44464ba39816070401c4b9592ba2d3c5c9c64f0c9a130c56d4b8383060b1c5c0c22f04292dfe13b84da96b7066c1634b598ca219345a7c5a915b5082e105800c969b08c4327499785e2265c5444b3b89be2ab2578c1c10a75120e241836b06da2bc2241c619059a2c9424189cf0ca52cbe19e815102552cb61bf800c964b186406b82cc9643176c32f4b118ca62c0e1b4836700cd2bd6328864d06d2273a578c61500ce273c6084aef80f22fe2573c6630d062574572c36713592b8e0a782e88d07198c56e4227844e1a0a111c2231afd2b7e19989f480ab015465544e580aa13923c7c0550f1d2b7602a8c8e89eb015427a400580aa001256dc05516212b2602a8ada939f01544e74abd80aa2af2552c055154928ae02a8a2a93af01544eb497380aa25ca537c05514dd2b0e02a8bac949701545254a0980aa2822503c055140d27ae02a89ea801b0154006400b80aa002a007c055001d26b602a89ac8b6701542d9498780aa261a4aec05512b9256e02a895a92b301544ac495580aa25524a1c0551285011602a804480cf0154033493580aa24d248ec0551239202e02a880a8d4f0cf419b81510d4d2afe0c9898b044e0aba09fc055097a12e4033413d81aa04f409f8d250c32123a556c289185d2a0618180d5150102d617780b4955713a427587ae953f0154588864f151f08ec1664a8b80aa003c65d4a878cea253c14581da950b01540d48d0f0a2e10e4272458b80aa162a540cd25059608e453ac14506e929ce11e823b059d299602a891d0ac1298602a846d00ce256420784ae94bb01540078cc094ab04e44284a4f870a0cdc131865e948330e424d4a398aca157c1318210944b0154006800b001e1d5a502c55f140a158a50dc0550b9227ac2b18659140b13bc4fac261042126de02a84bf09822c4455249b580aa2b0c32649af82860b22428c14f10a1269608f833c93470544258498f87160e24665498189be1502226c44d079e0ff24a2c7cd0e8e1dba49dc153016121f61e88a1a90f329ac3e78787130225fc5b087cd0eda15cc26c86a30aea17ac1e5824312561c2c203487587a23582438c42d083521b622e88699a5e18ea430c8c70322226242ec4b7095e04e4094485980c2133a42ac8cb0afa231a428c0a90251213e45c88b116f622ba41fc05500162b6a41dcbdf1171205622f818b12891ffe6528b1a8fef070c17047df817e0bbc56047dd86120cfc0bc81c68ef30e242ea86588e9b09a42ed46cf80aa0034007800b0f6119066bd88fc8c4b06144ef460984ce01be02a806e8bb300e401b82e8881713b420545778aee2a122ebc055026a019a265c5d700f61762263c4c700c6132a16dc01f05b517ce0198d1e816f164405b45598062314a205c40b1a4d141e17a8d48866b0ed441d42dd89b2347215cc2ed135d0ace1778d7083b70bb462541cf810e24aa0e6c033125503ce2778cc881c70a7467d40df84be3192047c5071a7d02360b987de80ff0bb441940078152001a03ec05513e901be0068a4e80ab015442e406d84ee27bc38a87c480d71b043a6405b8782146a02cc011034625da02ac055039a016443a8da10565016643e861f0f7a259c07983f100b6038c02c852480b7016c43c861f0f7a259c3e0868b00fa21a402a808d039a023c07986050a5a214417d872f00fe0f041f883ff039e2c8432f405980aa073403f80df00da01ac037805909be21b44918561186236541f040f3969e0152071c05b10f201540e6808f011a187c3db87bd1392259c4e888590ab22d3c303405b80aa073403f83c100fa21a45ac887510fa2b3c5568bcb10c1015e151861a80ab015403f80df00da01ac02b806f00b2016c43680e310ea03cc0ed83e1002a0ecc1d8861b0aca084419a8da683b72e0c03e886900fe0f7406f8b8081c721c4228807f0782076a02dc87108a2) (ReplayFast.packedGroup 6 0x10542ee4e5592b20d9c629c66d14dd2b464ac836714dd209e1c1853e865f15b45684325865e0c9411f453f815a10dc41385030a1e14fc6298e3719fe32562338c950c3539162438a469c4b00d40f34c538a7e209c2818df30a1e02b421b8e371c4a14ac2978cff08ce12ec30d837907162d1471e829f0542289436783490f26005c3ac8c53188139064668b3911753896056853f1c6e209c2818e4f08ce12f42458487027e38946f983790716057c4cc861b1c7a0a84168898f1516289401a811106861fbc6064e25815a14fc71b8e4f104e119c7124e3788da38da71cc61b17ea0a6c0384e378026105c71b4e279c72389c31d453f815a14fc009846d1c8138e659c8d1b91722d0445b4c7591d6233448488bb08ba1dbc26f828918e92c4e0a18145059914fe41380ad1c9e121c25d8e390a7e2c4c7228de6962712ec245850f0a76394c5898d1a9ca70c04519453f9c7202b472788270a1e14ac25d848b06f2245c29f84bb06f20a5454082cd068238ea71cc0ad1c9e209c23385031c71346e484891511ba243c68d8bb1174937866f088b89ca3242c46f8989122138e61c48e389c9f291c0564e4d9186373451649e385fa278a725c303146538e671c8e3d0c352666102800d09de2662724c34f167232a418e4e4793a2231a721c4371c860fa2722c66b13e5390e233834b07c6004c71b4827904e119c0568e3f002639061d88e369c7f02b421b83e29c7b0a7c15080749c77187c3db89c90c7e1fbc4494e399bda2b840058e37843a12da6f6c07902a22b8425b4827815a0cc621b83e8849723b45e58914843b04e40a88128815b02b410e8ded0496119c52883310d55092e056821d1c56092a191c58b059909962af85630c2a0ccc25a424b895e12cc30a83330ac9087671b8df7015a209c281826507820f742338df314a238d408981290eae04b4030813713ea194c2b087b1071a16f471a87a100561c8438983790b92005c30d83f1050e11441fe872b0e522e2c37b89910f3a0c8c18f85270bd2092c10e86a10b061a5271bc0ad104e140c1328a93182938d623789330015382e0a8807108de12c260ace2b1c160f82413c265015a384c1b98def182a38241b98827001e12d41f386151c17019451c4c1584d2305450240ad9bda02b42818e3508ce382c5284e3584ca37b405685031c56367c1c1829d0c3611b43d64e1b92c6386a719c29d1709367e2378d9e9a3723344848915121e346c45d4b13921a2384409891293730a6c589499f922e238445588bf112a0fc44dc803f133d14fe48b861f0f6e1ef44e486f712ce2344486891911c222fc144834f0c7a137c1f885210a7e0c72718c90d123223846bd89129c43242471089149c5f246448689171c5b296c4894e2b88560ec41f04e29819e03341b8823f00cd388646e8d7b121d02b671080ad071a01ec57082651c0212ba713c8c90ada232a6e1c90d0ada244a056cded0a0609946e18467015938962818b449c471ecc51687ae9c4301e45708dee960b0a245824e1f91de234448688bf122e0a2417884df0e39387645c88af1af622da6e1cded0a0609941c580ad08da11bc70c8dc2815b186c25884af015a386270dc4af1c332b841d880749a132464684891290c321844564a1185121c145084e17815203b270ac30d059137b66f68e1388ce38461a584ae9c1f002c00b4e0d806e00926f6cded06e60f9423683b5096a382e198861a9bdb09946f683731bde0dcc7048827096538262578e0788da11bc03a4827801e002c41383e69c0b24144868a9d122537b61328dec9bd3028c6f44ded9c0201dc1b98ded0969380e3e78d5a9c0311b423780729bff24646028bfd124e356a6fec90511de238448c8c0509452ff65fe89189bdb0f941f48013104d3656031806506e909966f68d9504ca37dc5964df186aa22d26f6cd9504ca37dc006826100fa37b4275850f1be137ee46f890b102624426fbc15114a137d64258df7120537b603b8265002a0044528812900c60f8a132cd95002a37b46fa84eb0a1e0994006812509662b8420883e084cb0a8c1328209030537e61c28387001937d66f68d9506e637d26fbc90b0ad624426fac4b3024a2cb26f6cd951bd937ce13482610ac137c614f81829bdb00541f283e109d6143c031842b1bda37be0a884b29bdb0044006807d0252098425a8619030537ae1c58389001937a609a81289bcf14bc6f1c01d11a11bee37d88e09b2b365423384af081a378a6f2c90312222a744854de388ce005466e83e29bc322dc4c488ae9b2b00546ca840d07c104ee086810f027603726efc4df0a45377622e88e89b9b11744614dcb842a060a6cacd9500f200540088dc3896604a403183e09b2b0a8c6ca846712e2370a6e4c467095d370e6e58d959b9a00546ca852b07c9370648b8a2d11dd36566e68dc91b8200541f0842b00c6143c27582a30022370c2598333064e060c6ec89171b2a24626e0c5cf1b81376616382cd0606036a6e6c2a31b9a119c4b88dd896b70c3c5ad4ddb861e0b1a684c8e1121a2ff46848ba49bb337346e5c467002a372c2574dd7850a08fa6eac52707e223626e9c3f111b530ee26b8c3a9ba32bc40c14dcf8ede23ba6e6c383002a0f846e0842b01e6132a6e5c40d07c5372600a83e49b8f19b43264dc5858e0b3418680da9b87370c2068b109b87))) (q (q (ReplayFast.packedGroup 6 0x111c7664a9988ce38ac55d80f30ca6186430a80ad0782371c7488183036a197c2de8a990c3e1ef439789671bbe3a5a766c1251d99275648389d511453b46107833e86e70dcc2338abb0a7e0a5c73e4bff87be0c8a1b9ca4706e52b1600b88130f550dce1b983e48baf2b145ff4373957602b41b98d9f052e140c28785d70a5633fc0318ea901f60a5c1e0861b08b63b447694e91865a3a42769c9d3060a038416580b31da6244476a88de9da73b4c47488d31dab11441f88a409da711ec3a187490e9e1cbc24d8dd30a963a5a768c565065a12ca594cb2917993b3e2df8c8e8baf0f042eb8e859d0a3702766c00d041207140c149eb8b9227aa2ebcabb01f6140c05683731b3e175c7178ecb81e601d4741c55f1cea17722ebcabb015a0dcc6cf80fb0a76143c14b83e100c637141a084310a060f0401d85d71c42187c3db87bd13921cbc31f8eb68baf396c73a80f30f6601c422e8e8286e70a5c21583730b16143c19b89e10646049c2eb820704063862764ce9501d92aee55d80a51d8932fe73b8024957702941f240df9b2a0b1a052cabb0a06037c65f84670976361c30d8629091e029414f832a997f037c55d850f0a0602b467f8a471c56018c032865306de274c42884b2992b119c2578a5115c2305603c8de881bf0fd42818c9501bd0fd660a8abb0cc22b0c326864f086e0fd44ac82390a0633fa60acc15197e3b12763c5570c353b16233853e9d730a541828a330c36375e0bb880e997f2aec60a84670a06186c297852b0a1e02b45a28371197e12f409f8dd71d71271e1f8845106aa0ff44e3872a9d73267c5be84b69baf197c73785d50ab6375a65fcabb182a119c281852b0a5e186c0568b4507823b141438467091e02cc75c88c11132233c46588ad07e211441aa8cbe9d73029475c829f0f613ae60528eb9053e005a762c6290cb53ae61a480a501660a1c14f87d70eb21e4c1f88451197f0bb465f82b0982b037c1f2407f913a01fc45840df878202b455d852b0a06291c715850f19fe305430d846f1d723b0c22d806501bd3b0e46088c31366232a06fcec308ee037a761c7490e8e1cbc3e68eb51d6d037e46988e911620fc422882890ffe290447380e101be159275cc0631b2a3aa616682c70622036a60ac619095d2aee60a8abb0976291a5fec36b1d512aee75c8c1517fa143c523848b1576245a760c9c91d692aee30f87b71392246475a8afb15753afe30f87b713923ad448c4ebd85ee393275cc0ad182a2ff452384670a060f0475c805f11ba0fc448a890f08a20ff439589c9168a390275ccc1517fa291c23385031d713aee46f8a1512153ae675c861b053e0a843d84eb98c3e1edc4e48b451d693ade4888b5d11bd3ad631f834906aa22b2759ceaf1ca13ac64a289d09d5f18fc31d8ba10ada27444654ea9852a2d142378dd8982b305448b8c1517fa3aa432686531d5e0f7c56d866d0a5a378a757c3c11d5b2f2c4774eab8ab21492754cc151d4f245c46882f712313a8e2598ea302513a963b788e69d4711bc2574ea180de20fc1734e9f868202cc1664e9d815200da74dc917121a187c26f87bd12ce1bea6e0cbd51b813a6646488c11312232a74ac14f09653a4e17888be8e470a543914e81826e2df260acbfd0a0602b47408653159e30547498e891d293a5e46c8c4519093a5630d829f054238643f184b49d2730544998bfd1d02194c28184b1095e04dc215806704023a2c1f34e7b96ba22ba60ace810ca602b42378e7b182a1f8c748c65f1cde12ca60ac46717fa140c0568423182939ee5fe8e8108ce18645678503015a39ec74442218bda08842f44e8f910e312444e424d86420c7c12681fc9cf738ac73d85649d1b156c10284b30236019a4d9c45107e21dbc4d983fc95332374487845107e22a642934e8b933e186a744c07700f22c82743c00b023a08040334e85815a017a543ca8712553a060568e809d072a2c0068a2d0f653a0632d805f0cdd303e30c8c0f1c0139fe030811d00e6084260ace2b182a39d40064e7d8a06186a73dce65096532ee65d81949cf303840ee4e77814200da73ac55f04c61592346c90509ae1a320ccc1990305385e4658b39117108062ea82010ac134760918070933f0a8468e41c3933e070c17082e9060e385a739c65f1cde12ba738c1a5058d39be2218ae09cdb08bc1664e6b869e0c82734c4ef04161582733c4ef040a159272fc11b0246397c0334e65829e048c174817900e1398e4b589a681bf037c1744e5f98fe01c271fcde905992ff66de853e95930b8c1708037038a20fa4cfc00b159201bc1744827920a243448c8bfd124e29aa29fc34b07c610dc25743e7801604a2192ce470c7e29ac5d040ad8a7e267c413853f015a10dc72f83e71c7e140c287852f19fe119c09f83251cb10f9e05684370a7e0f9c281850f19fe39862338b78864b0e1414283250c350f9e0568437104e397c29f83c107ce12ec1c18d089cbf14ac1f14e5d84c2096c11f4e4f896e04e42674e45840e1592413c53f104e267e1da8e32904f14fc05684371c9e12ec09f8827133e2ba471f85031cb238ba346c90512261a3448c4ae98a5a0f8a4cfc0ad1c9e10dc29f848b1c7e143c1918827097a39141e08a490702057c574899e9ae320fc6b884150ac5396e2e98be486470a5c1914e599be6081c72bc5610aca) (ReplayFast.packedGroup 6 0x243426f81ad034205c44ac864d0ca617f42fa85ff06d2019c21e840d1b8209aa0d6c09b122e14b401a8519163222fc60d87bd12ce3a4c45587c3035a08e43298a6f039612ec2fe85f50f5a23bc64483a3088a37061c0837f19450e8e1d1881110f6104c22383eb1d5509ae151833f04d6049400641cb854a072a58cc0fb035625622eec29d067911160d682390f862c6204dc0350136370427385dd077e1eb42378444877f11b41df45dd89ce0a8c079820f1baa104420a85610342019c2ee811f1be63662363c37903b9111615281271a32258c25b8e591be6104420a80670d8e002a1dfc417077e157c2228e829bab03cc1078183082a158413385dc9b83026c7174d53827e124a68fc46d096212bc08f840f00cd346609389631a2e0ce425b813f028a33fe21684ce957702dc68f40dd806a146204dc0350a5a026c27381870a06328c55d84e7030e140c65181250702366428c87c301ba06b255dc2970a32068c55d46c782a61b1a545c00b15152aee355846d08de01c2363c1430161140e2e68d52830f10542e5855e813700d404d8467122e246430f87b71392288445f8187036e04fc0d5851909d213ac3d641b7891a1b1c2494187852e119c008812712c6033c28184b903560c8a0b7c187051606dc0b749f3882601d24a9c413001d21660328858813714b418b8953054e204442488ef121a245c4558e9b11c2370426f82fb036e0fc438e83c315e6026c14949539232245c287ca7f117d140e25b842d0b160fa64f0833d04c2084a198c6790dd10526555861b0a3211b40d187ae81bb08e419d40b789d213ac01b40ad88da003c09284b6814b238467a8912806b037405283310069029605680b70292254c01a814901ba27cc052846d016e13041d884b710a210dc1f4852f002604a403b8285002a01e44ac850f0a0602b41e08e83042e08fc1a08adb117e39f4611828705d60c2c00e88ef1a32220a0a4c9f3014a0ec40a449b39d0a071a05bc9f3014a0ec423680130a06037401a80ad078233fc26084b7022604a403c8077016e017c32f8e7d0bb60a1c55d894903e62d146ea88eb136623726eace4d0c3e1edc3de86f70e5e39ec1a18320816f27cc0528013006a33fc26083b108da12dc09480790a06037405b8e830cda001470f40b781ba00d467f89f3014a143c4ac846d1baa02dc4a4822f0c9d37562818b451c3d342656d8dd899ff27cc06e83c104963af4654c8eb1d6223325e2c0730bb52aee711890e941f114446949f38a1e140c06e8035086e38cc67f48278b160a5c75443f592122f2c47341e79bbe37520a4c0dd006a10dc2368e4e81bb00d405683c108ce121c25e848b027e12ec06e88270cb6017c32f862b0b7a2f144f983f500260ec41da84b70c3614dc089885102520a1c03c80770292176c0858949008a07cc117822b045a0b3c0f381b51576237c4818b53141e3ada55dcabb0fce3b043bb4abb916a231c7238ca91cd527ce01a8437178a119c6b48b78904f00d45e289f3097612f423383c1104e2aec00983b1076a12dc09480791d063422413c035178a27cc25d80ad0782342409f8827040e2522574c4cb0076111c65149f381ba00d421b852b1ad212ec23383c113e62de46ff4a5b86460a5c1168e6293e70374295834b006a10dc2988d69027e121c7228bef13e6378a1b9c5c91245037606e8035015a0dcc25d8c6486e702b402f80dd86e603742994827827e0ca430b84ef1a2e049c3d640dd86e600d425d813f08ce02b41e085030a1e0f7455d832901ba3a9409380170f56388452d8a2e8653391410384ab082a3a5c68b832906750dce01a84bb178a04fc24583c106e614e441383b507622524722822d1ca62ba25e6c63f06922342574cebf122d0dce01a84bb178a10dc05683c115760dcc5748bcd104d3a9625b8e971a2e0a9470c4bcd827e081c752861709de345c0938bcc978b119c5e24ea5827e15942558ea487d314ac1f44ed5845e1592769c8a5122223fc46588b9111e06441798022978b0f745e28aba9d0b097c7424ed1852a3762766ca571d693a9614e8d169d2f0a8c101833e806b00d423683b1095d3a463f18e3e9bff37fc46846d98db206f2742c259047d398e2c583369c472f2c4744035806a2aec5e2853e971f19945c74dbd85661eca5e2c50316f121961518bc486530a94194807310c936661518ed0979b1ebc3c987650eb2306c0c88e62837f06fc1354af183820b840f081829533242448a85d7120126fe25784b10856047c03340dd85462bc406e45d98f56204c3d043e586ce194a0bdc92b08ca26fa06ec203030500d66de846708de186455d80ad1c5600d407985d8806b185401a84670a1e33fc0318e2b08de18641b980ad02f61934314862b01ba0f9474a82e287cb057c6cc837781da0b8a0bdc615006a119c2878cff00ca018c2958abb06e602b41f28e310cb618ac1bb817b0b7125f62b6897d179928be75b8a0f1ca10f9623786190bb100d6233803507c919fe51787f4806b19fc01a4a3d86aa2f3201ac46f08ce116c1e08e2308ce00d47158abb078203cc7428e210c3e1edc4d88ea5179610c647481099026234a01ac46706e611bc1f0806301ba116c1e084310f5e00d43d98793006e01c451e80bf02be04243c5443188ce2aec32683e1086238ac2878a990bea00ec30c86150966)) (q (ReplayFast.packedGroup 6 0x27bc5868abf0e1a25a2161c09b120a135c1cb8133037e0c9c56d836b06da16a4530803517f228342338a510e1a21446f482c313460b8a506c09b120a245c47788e107a23ab2193c917097612fc4ac8adb043225a20dfc133072e026c506839702660da41b38a6112b2258c3d68b030136119c52884af12e60cb419381250a7210342fa85ff037e328a506cb030b520da41b38a6112b2258c3d68d19122e0d947498aa882670e5c0998a0d1d4e1942506c09b120a135c48b84bb12b20864506896991de187c3de872f0f6e27bc4d888d11092204443d88bf1d260d0c1448ca70fb62a2463d896905b6062c4708c9d198a2aca506cedd0a7104ce1cb8917013628340998dc51d262aa44ae8ea78bee194a554c8ef122e243431087b713da241445f857709ae2124408887b1551371607d85f715b904ce486809b120a135c48b8849102221ec25d84bf12b2130447782190c3e1edc09988bf1553362c470413391de026c48289170c3e1edc4f685750f821a2c4d88219062e18e4153829702662aa44f0833d06f208b43c782eb0736057418188949553026c14b81271b8a14e2099c81110f60d7c099847d146f0f444704a0d8b262aa44ac8eeb0bea193a1cbca370f9a0e5c57d8918872f3a9c04d890509ae28dc3e683971552026c5064aa992c62a4c3d6820f0546219419e8151023e261c76d43979232241448b8a0d13a20e5c4684a37946e245a506c919122e301452c4397923228342b489870286187c3db8b35072e22fc0c28aa8941b3aac7788edb1dde1eb420a8e0714193bc60928ef1077e081c0e5833d05461eb2778c1251232187c3db8b35117e0a5c4f0833d02a6083c3d6846f016212dc0a18cfe9ddf3b6c65187ad041a072a776c2a306793bae1038eab18fe072c3d6426184c20ce2774c2890f4d3b9e01a843c9dcb10142594ee383fe0cda6bfc4bb12ba19346bf895a98c327b44f78c610e0d3b2e57f82a50c35331622586911d950e761a18b05073a056c08a4c9d93da1c1c64e84fc924f0d0c1788398810f021c04184d2878b0a7c1e24081810e0204662435b8aee249c1ad481587a227b44d88814956711f423b80c115653a6e2cb8e9a9dc3119c2464edf86c2069414b82c69dbb06943914dc5834a371276dc4ef030e3b6c00641e182862c4c0f082c8995700542768caa9db717347344ed99392391a76bc0cf1ca53b2e02084029d831d5c59c87929d7f27444604e578536395a75ec9d10ead346620880f292770a9468c893b00153ade4d284110ac93aae2768417030e140c05649a5852e26940334e9b86c209fc74d4ea5806e00e44de4e9b840e069411f4a0789de0a8c5034e97854a34625edc13f17b53a1610c80669d070a442f94e7d810602141cf4a5d801629726dcce4f175a36e273dcadb0ca5395e05182cc9c9f0ce419b811f1c9910963df87630f6e27b40ae8d4d09a610946c947d589da1f52726c20700cd38ce3db89c90fd5371e01980310a4936be208843c961b0f045868034820308b40804d4b87a6161c27c4c5382b6134a608c7fb0f6d27ce4f689c91b5d05d60328c1082b30bec17e887e8137245c4f9850b02b2139c2cc809b0a3223440c289b3132e22fa0acc15913e605d46e389cf06da314a1f7c0cf0e1905d66a588e10392243426f8159122616fc48b8849102222fc7498a430f6e1ef43e089ef12ce1a2c58d894d07de05d44688a89155a0a241a181651986365c04c8a9a82eb245c04d856902e9352e0ac8913121a16fc48b88ab04ee38cc72685691a9539360ac8e4c9c67056448988ab04ee245c48685bf117e290c3de8b610bd615a404d8de282b3245c4f9850b0a5a168c04d8de31c6605624d9ce4f1cad056629688ab05f6238431387c10d161efc4f487bd12ce378c2d1881110f6142c48684df1b2226cc32686530bfa2b6c21e841d081e05646ec86fb03460b143d6870d012223bc7568e63878615620acc3411092204443d830305862254386803f0f8a23bc0ac827312a126ce14a85a30a5a12fc4ac84c109762b6c0d587bb1a122f7416680110026085c73b89b304c20ba272bc1ab12b2334a72ac5f30a41393e11c859909ce068c56d8411147139364f98dc798a62b6c25f8dc693031edc3de878316c22604722c907188a17a24f3c9e71616290c6f04e3389ce14640d581a312b228e4669841115b538be2df8c8e9c4703845eb4e1f896e04e455e4c8f8692323a6ffc0e7006d376614a8519059613a42758cbe9b8314342cd84e498371384290491f88ce247a0e2c7011836071472b4047877e04fc0234d9f88ce035c6a94c89823a12c260dc1790e012cb61a78289063927ce4f98ea695a30f0c755450b8a1600d24f9c09b0ad2245c4f2ca5912310efe09f8a508747018468b8361024e3762194c9f31c1105be20984b6813700d404d816f09ce146458c83a3088a0efc194895919a60da403384111b3e3b2a194c4e7047239641948cd2888b139c29685f50f8615821d1cad10c9905be0b7809b1caa371a135c381165906b669c88a282df026c29681ad09aa185c27484eb0a0a245c45582fb02de03ec6c484bb016623bc5ea8a6682df22ac486891705f6189c3de89671b221ed43d688bf024e0bec424881110f6258c4ac84bb04320d9c68b88ef03960de40f9816f13ca322a0d6c09b0a5a00d428c8b190f86) (q (ReplayFast.packedGroup 6 0x36bc2fb85f51552295c6674daf94a21c340a88de8999f17dc09f8eb50c7e06ac1a0851917ba32d627582169553139c6f9898d8ac2023428c445f92b216ac64f417b81361f540bd41fd882a2aa20bdc09b00be05ec04d81fd0cc6107a1cbce431c2507f60bd8901013607f402f891511d623341a48873108220241bc88dd025f135c31f87cd0eda352c3e387050e8e0f444c684a308ee11f42c4861108be0c7c18e812f02ce0e5a50dc41f00bd14e62e88658883f0e2c1c48d4f151507f60fe817b122a24044668349154e1f343b68b0b0a7224542b988dd07e228544fc85c509ba07244398841083d07f60bd809b121207f450d43318692272437b8d5b063a15a466741fd8136017c0bd8915121217dc04d8901196a1ddc01a85fd0b920cc429c89091c6e04fc63f87af006a119c26b88dd07e22d4c4fc825303fa069414d80cf0e6e27d6252849086632a4c6d789f483fb233445d828906f224244208809027e38dc7208e49043231fc3d787cd02d6024435681fd08c60cc265ac8cd196a24524fac9f514a10206040885a9caf0034007876482f7026c3ea817a9b17234c457824b88ba3ba20bfc5bd0ba20034005800f0f422d4c3b2417b8136092c0bd8d7f0c3e1edc0bf8c3b1ada256410c87bb1cae362a76bca1311ad39fe5a988d29caf35b44ac87bb0f6a353c32b805f0ba2395c22d87a70512263a72bc4c1097e2b561c583e787ce003c56a4d8b918e1fb441288ad10ae23244608d8b1185382e6a7865700be17444dec38b0d9d05ee0bf8c3b137a026c125861f0f7a259c46f8ad7142505b64f7828905e20d0c383816d02f526f60bf861f0f6e20564e48324849705fc04d86630496187c3db89c9064a23b422e89030fb2237a125c24b102a026c2fb80351b3e29441f78e570251092e0bf809b0cc626f430f87b713920c9448188ed04960f4446f49bd82fe026c33188150c3e1edc3de8967027e30ec02f838b139214e475f81a507e214940da8295137a394c54080a101d9205604d86630bee00d42ff817f1876187c3db89ed1392382c73f8325101a211443b8903117a242c4768575102a237a755c34305e20a246564e7f94a21c346f48e5782a2017a705c6f713de27244f68371064a203442288771206233c45e890b06862a241448577030a3afc6c588ed027e08fc0f9831d06f2017a5cbc385140e01ca0bfc17f1cae026a5a1c7b71392356c3db89c9125e22b2255ce130773119c2588de9092505fe04d8a1b095617f40bf8467006a026c2e483b9152612c46d789f4877312ac04d86630bfa05fc2e4813f18fe2d0c5cb861f0f6e27246b88e5b030e0ee401d4d718016003c75e4b4381360e245a149f59cbe37a438644ab813607861c18b4282ff026c50d809b00be026c0bf838b1db505fe04d81e10cc605fc30f87b713920e24705417f8c3e1edc4e485c910b205fc71b8ebd140a27d42378411095615840338617028635c20f0c09b03c22e363318a1a83c3078404d861f0f6e017c1c38edb1d562e344b18e7e971b2fac73f846f054a2e3430d4e7f9cfe1ec25c6c615024e2e340e54e7f966a1e4a5cbc38b00bd05fe27785610abe05fc5cb4d718162054c1c48d709c6b158430b833e9c172a4c02f8ebd1c1638d256fc09b0fab0e0c02f41e1813617240f0846715be17dc4c385970b2a12f46cf8ba3011e0d2c1f18567002a1f5256fc1e1006a14e430f8adf1b3f01846cf4adf88ce026c56f8411097212ba56fc067034a3a6c2e48c7f0f6e272456f8edd045e252476b8ebc83c3026c2e481e10bee195a72bc5f71437172432b47d593ea1962132c46d0fa907860f0809b0b92099450d80611956395c2b085391dea39fc008829903360c044bb4ef580c232ac0688e7f0532066c39b4e7f80c2084473f8e010961395e1328a1b00c232ac0f0809b15be1854277861f0f6e27246448ebc943709940f080350136395c03384111b5e17f450d4e5781362b7c30f87b7139209940f085c918fe395c30a84ed1266017c30f8ef50f6d395e2e48c7f15be395a77ace0b13923af41c4800a9caf15842af822f045a105c72b8ebd9d7a1ec272bc46f1cae12c2779c7b105ee1d5a132c09b04ca0d8c08f89f684cb078404d8265040e0d840714265806a172403384111b5e09942fe865883c3026c0f08adf8cc626da4f5c3871bf2003c00587b283c3216404d85c90a722b7c65589eb028a3bcc2b08ef50532078275fcebf11bd3bd60a2821100e60a6c0f04ef3828a185c0f049eb90b217244f584cf09de104450285631896084256fc29715be05140f04adf90b217244f584cf0c2a13bc208856300be2b7c25b4ef192ce2d842e187e7048a17aa0c7c18f0ce53bbe2e1892a956702e416d457f8afe2aca775c4bb08ce19443268adb085e12ba75bc61118f13a9e26b8ea69d5b2474260880b0ca13a9e4c582db09f1371666c848e9a8f081c0e54d19897e2c0c3274cc5824e01d264ec4bf0c992f8e48e86529747047c5f189a4936f26dc4da4aa98f962f6a530c3410e452836539813e93473b7c09f413388da11bc5d1409b8266026c299496991062744449481593da26340c988148b53118406143978d2a0c9e62e8d470ce50b0e2ca8d18837f06bc0bb81731d6d04ce04d890509ae0e5c09981bf064e23441a08917058622fc74982890c42330c3db80b313da) (ReplayFast.packedGroup 6 0x79460b8dd11d0215a44b889810496315435b4971919623242df89709d03194c1a08eff130234e41254dd188de11b430a89590c8a14640c281a11c0e38040388ef483cb08a404d816f042e3bcc30f87bd12ce1edc4f7865f06f2186430a85330a1607944f38e791bc20c7c0898a8900c60184583818500f6381c10a8dd0980725c412586871303377448383af117125c64658687113121466f484b6845305bc114853a8d8f2a2445b46b7920e1adc45b424b9146137c44e824b112d08a604d821702de3bcc1148d610b7a1b1c4b984b1095e195420284430386187c74086530ad22602363c16f042e3bcc299850b045235844ac84bf098216bc0d385190c2e13a43f184b71bd2394c36347e38886106a363c11310a21b1c4f3431f939e194c28c823906dd08a66018217045212c4089809b02de3bcc29984af0a163bdc77c865f1d4a254c1bc8b7d12e2186c28086530fc602a40058025081a0bac56d86270f6e1ed43e086f70d160c7a5becb7d1c7a018c20d431f89aa140432983411dfe3bec18f82891a72225a77fc8cb1a722262601c09b045212c40b78ef3180614ca72ec15d1119300e0898ef70cbe37a41bc89e716cf06a472949e78c3e279c3de8e790e12259c5828de0845305bc10b8ef3013614cc28581e512b216bc26084bf1dee3be432b83e7050a192420982291c7a2d9a0f2c9590b5e142c0d385190cae197c32483791cba08a413681e51806187c4f387bd1cf21c5c4b389271bc13a9625d83b8978b11bc2368e0717892e0e77c8ea50602186430a819b03822e0a77ecd9702d93bee6ee8ee9117137364618dcd08f13be61c4865e9def0e2c32f441380f2004c2098129096d3bce0b78ef30a75334e66984b1047204dc0334ef599962a245124ef3842e14cc285859909ce34cc28c8959195606140d4819d19a6187c1b787b7026e27bc258846f0eae2a243c94e8d8ba63a3448e854d0966046c09b81c30caa1942746c5d50ba619343298655174e077441f80371d1a2bc2299c16f0a653b7626b88b49d830a3438e4ebf918e230c26b871c9d6725643248edc9d3f0d0c45c4e97860603b2743c46f0c32110c70384b303463a42508ca110f8d39e646588c110262322721c4b71cce34725f3c5d317cd38fe4e48e26970f02a45c384b7085a12c2632c74d18c9085e10b816f0c3e38a63db87bd1392259c7594e1f871631926f9c4e70c36267c69dca9310b234ea6f2c00b1de536a62338d3b0b3a31cc1168948842f026c10b850b02de14ec30f87b50e9e1ef44b389350baa174c2de83f704ca36a436788df17ae0e2c4cf8e789b53142c0b7853b0c3e1edc4e484e70e6214640d48eb49a77105c5498e1f195534ce0d38c72996b1384271892c9807185c28282c697bb39a47438072965b00340058ec095bf139c03d84150a6a159c2af82110b360054568c4590fab00ec72d47cb89be300a29ac4150f9508a66398519196a08fa10bc21702de14d40e4809b0faa2444481861f0f6e1ef44f6878316c2257c2de8c6f137a240c26b89670b7a1f9c48885d31bea242c6f28ef109ba15040de8229123526f632d8269137924d60b7895f0135205620a88228fab085c0b7809b0cb6195c134861f0f6e272440a85d31a260e2c3ea422f926a08bc1ba4aab829a054c0874aa98afa356a50dc63b0c7e0d2442a47d58c761b76005800d1a761d922fec4111b5108a636e873a842f05bc337417b91da29c445e416f81361f54114809b02de25bc10b416f8452026c50d82290136085c114817b0bee061c48484df02de026c48a88cd11d627443e68b0b11ba14b4453887310822024285805f06f217f445d8295029232a404885ff87e22b422fec9d10fa61a2c3e387050f9a1bf43a38b2d0512329c1768c791b0207dc0fc8c6882df026c0b784458cc635fa0b7c229013605bc10bc21700be0e2c54542178712017a0b7c09b1a9e026c114817b0a1601ec03c844508ce017c6d784bd027e12e410b861b1c7a2df40b742178bfe17dc27585051556085c5ee8e2906e2124472584a4888b119c27385c90b2217f428c865d15521112114cadf045133fe1c380710c0f11bc74b418789ce061a114c17b0a16026c11485a30cc62e345678aaf12de256425f84c1046a08e422b85190c0e185427485d100be0f9c20d8d328453026c114805e955306ac09f81b68453026c0bd82291551333e09b83749553142c30f87bd12ce17f41c583891a9e195c005800d001e16f43d58a150f41206e665834f144917f62e48591155108a61bc817b0a5a142c2fb85f5199e187c3db87bd0f8226c44e4872f12ce1a2c75f8aa90bfa20344228877119e242c47688a909be0bec6c883f11ac6206c495894f04e607d41138223068a08a22fec5fd013605ec2fb8ecd0c3e1edc4e4850b0c7e0d041c582951be618542828e3f096117f604d8ecd071205ec04d8ccf0c3e1edc4e485f50bfa17dc285838b052a33fc6f9c61b0a3211b423781a31d7933fe27484eb0a0a00ec6b88b1319fe111a667c5f50bee0de40bd852d0a162aa46d7813f199e20344228877119e242c45488df09be0bec31387b70f7a1efc3e0896713d21a2c6c88df311260fc42928a8102da22f2540c295150137ce672815d007e22f41cd80f903560a5474f4ccf82f6142c6d7813f0bee333c76681ab14fa3972667c17b0a16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fca539c1ab1a8229cc28c4ad580e201d403983e68a0b099420983f689f716fc486417589f6119c0a48305052a2b54285852f1b3e14040ba813f00ce0fbc246849d06ea0b1c0d18025006e103c76445018a0a14046ec4ad5852a052418284fb08ce0ae4607861b15aa16c457f80351b3e3274278817d02ee265466b8a33071603540764c9d852a186c20983bd1a2607944e94ad5852a119c5fa8be10a7e2b543148491019e39dc01c899495ab2b5432d4c0f981e24d648c8c3b120a243448988e10b7e24d2607c295060a119c5fa878117c214fc3d68a3587de033c51a813e89f7052415c84fb0a1614bc60788ed11be2f04728845d07e21df4376849b01c2037e1828295004a068c65b80df09c92f0629783051781324e4738d7b11a5303e0a484fb0a5e0ae41828bc1174329246078ba118af16fc2b68d7b1182323c44d4ba191b2239c5d0845d07e218fc62287cd0fa21d1c50f876315a6126c26980b301c2055c0838e5c981f232c483880510de23a46ee88a511b6374c26f8eaf0f9a1d1c58586ad18071dbc29282911cc52f0614a850b09ce37045a28dd908de11b45ddc1a31c192e0e6908520838b139c297850b060a0a545a28dc108de11b428c81c5034600dc4ca4b4d9cee203a56ac6570baa174c1c58609107e26523ccc9d301c21e62566cc570c7513ee15c84fb1593240c476882588ba244446f82bf87e2114415f4815852a0c146f589d319ae2b240b880e9014d13ee15c881509f6215c46588c91186209446385bf10f113ee40a82b909f6235c32088fe89f7052427d830f05722b5227dc2b9102a37d427d88ff11fa38bc45044fb8572052440a8df518760c943e6876d09f60614182829514660b1c0598341169a2b344738e2f11392d3616c88e8902b0ae40a4881501e2230c46088c707a23b0a078c30f169a235c47f88e507e211742288e470f9a1f443a38b8b143e1d8c23c84010936134c059803d01c203c40ab810711152e060058e56969b0c3c56ac85514372b344a2c8db07a2251450d485591d2234c228857d07e2356c3e687cf0eda2e2c5858b6113be10044fc86bf030a00f45e048158572052440a88cb11a2215456a4af18ba6289256ac8c711320c143c0861508de11b43ab8ad50eda1d1c4ef8a551b992b5614a879d0f9a1a1c6b585bd0682197c1638deb02e6324a40ac2b90292205448288e515630c1414a87810c2a11bc2368e470eca1f343a38ad3016628cc1648171033e365466b85bb17ce37aa40ac14905722ac418282178f02085c236846f102a2b3650d87cd0eda1d1c4ef8a5515a5205614a84d7100a20f443788a5002e286c0b187cd0f8e1db43a38cc71a961dbc56983cb01660c9c51982c90d2a067c6ca812d00cd085e236846f0c2a23a444e87b30afa323c2de865f042e0e2c6f58415102a018c7514ab1922623bc5ea857d0c761f343b68747060a277c23c8a55830a2ac2501c781060a2f3c237846d014e302c0b887ac85730ae40a48a270a6214ac50184670f02378a501c1490572289c48c852b11a2238450187cd13a1280e477890507a21d1c6e7497181663ae243ec3d105920b1c0598185140521460b880388f030c145fa82951d72186c01284ed1ced0ae63c0891910fa17dc01a81490c521e04295853110a2119c24880b3115623844688905121a301453582b90f9a22fc35e891f159a225243ec781123221443c081490a5630ec2988905121a23444558de3186a0c1414a889513e61c543bb86fb05f221f4666493594261fec3bb487d836a0de466b4851829214ac3c08dfc8f332dcc24d81b50ea20b8414387068f030524332865b1a9e195c2e885f1006a1e042338daf097212f456a47818292199432b85d10b7a353c32d852b1c160e2c6f58d1300161e843b287ab0f660fc42b9887c8e6316b464e453390a212420f2c4af14aa12da0a4c1e502de052448785330ddf237422881c9121216fc4398809142a0fc43be8b0b133a1d8c3ce840119c614ee110869309a514ce0b7853a829314cc28581e502de052429d84e70b321464699819d12b232ac3d78a3908de104466941498a66139c285816f03ca026c48a86ef0c3211b423787af0e6224d42de85d30baa2a2c45388cd121e323c1c585690a3205240b882e11a160ba2398c1e50dde11b423787af0c32245429984e70a16067446e851907e224d42de854f03061cc40da87cd1616149a377c09b03ca14cc2858915126a174c2ea8a8b0dde139c6d48e8a8ddf23ac22e88cd069218fc3e68a1f0e8e139c420880911ba32a41f883c309362b4c3698b4511751b4e049845d069218fc3e687470f8e0a2453887a70d6f138c35a4199838206645c08b4c8c27256425385a11ccd17f65498d1d0961143614486130d521bbc3c38b050f96044c772431f88f2030455941958da60652114c7810f31085e30a84a70bfa208a10ac2710b862eea0f2c16f042e3bcc299850b045218540f28d61178a092c4ac82151d0e068c60785da842b085c04d816f1de614cc28582290c2a07945e2824b12b216f4233846d0c32187c3de87b516c20c7c03187e3096604dc53786530caa15a42868c0f042a2bc4601424b8b5e068428c41e58452026c0b78ef303ca14ec237846d1705079604d82290cbe0de432b846702de085c77985330a16187c3db87bd0f6a1f044f78b610d16) (ReplayFast.packedGroup 6 0x8e46398cb70a321d345e284d50c2e110c0f2802505d60c2c3f2881d072e207c144845d0e962714442481f913223041f38882872f234c44e8a0f110e0fc41cb481d912e22bc40f83e787e211441cbc03f170506661cb82e703320f9a2f8c45d057d06660a48531027619843d1819912e6193432886150c3211bc2368ba7047a3a342da419982920c2409d86610cb60e2c29887a304d212fc4ac881d0e9a17c4221821d096e185430c8199178920764ac84c104d2174c71b891d154a2664037800b0fe608e471247ff9c8618542b243e787ce14da3f2c8a5119622e474f82ed0512303a2f8c0af0d950f9e1cb813b02920b9c3d186610cb609a45c685f112de35b455784bf09820d041f346cb802611bc3f184b687cf30ec4c7838b1a2637ac1f3883f144a002c3d98619004a0a243b287a10eb20bac584439785ce04ec0a486610cb61e8c15c89b70e9a110c1cb84bf0a022b6c391813b02920b9c33082b9136e1e8c32d874d08860e5c2808bcf060a029a1cbc6610cb619345d783968a0312fc4ac8adb0476193a173c13b02920b9c29780591bc505d6537873115b50166297850b060a0a540ba846f08da383414a81a300b230a46ec80d1139d0b9e482850105ce135c46888bf11c223bc14483d108a21b2a280c1490a0214c448945019bc60b9e28082e709f630ec482890d0ad623846ba88ee85cf14041738905027605244db8eb3061e135c14a88e117aa23bc1e883f108a2290443e80e115b60db44e98411072d14060a4813b0572244a1cbcdef1d450b9e0a4813b0a6e0ae633387bb12b22d62127cb4f0ca105d629783050a022d1209dc149049e142c09d8467057214bc0ba82e7119e244446f88a9117a11441f8834304ee12ac24e848d092204fc06583971ca2242c58585bf0f3a17b21cbcda918e606843d842e78292093c285813b05720b9c29781750a760e5c3f288cb11320cbc46447e582920e5c1a787e50ffe226c4518b2913111ffe1a782890292119c3ff83790cb618a424880b31d6a1f3437e8b3e8fff38fc38a8c408fcb0d3c1448467114a236c48382ed0fca18a424880b313fe3ad23f2c6570b7a38fc3bb8a14872f22e441d83968a77119c2738da90c360a7c150899f0eb21d5c3c983b905da04fc011818518e50e5e4568897194a22da09dc17505720e5c467891111da237c45e828908ba0fc409d85338ffe242a09dc2b90292093c173839711be14bc45483f102ea22f44678343095604ec1fb44ab922209dc4498bfb089b350c3e243f78cae174c4de4397857205241738175049e14bc083839707ee230c44c88c11af609dc1aa88c9089a04ec4418a3f1b0a1f12226c65b0cae1de41c58af087ef0ae40ba8149049e14bc0838397051211341fb87e5103a2274636889b07e22dec59c444d85120d3c6498ba118ae0bac185874b11190fde0a482b902ea093c29782e7020e0a241cb850b089a04ec31584ab0b7a175432a85d318463a841fb8df301d60994605803702e232dc2b48aa28957197c56f83890716344c6f58c0d001636f209dc1490c5214bc185813b0baa19542e98c2301d23a8209dc149061614bc524865f15be0e241c5883f001604ea226c65b0cae1de41bc838b0ba63104689834d16590e5e4658805107a21bc4748ddd114a236c74f8e1705120bb43e686ad19361d1c37e84e1017203046958cae820f292445688b9112e22c4457834908a20fc422e827713a21f343e887d30e8e287c3b1868b15a6126c26987c5016603840ab8881103e041a173c1750292379c127c24f11be0ae4488845107e2240c26b8877101a14dc0e482e716a62e0c3be8b0b133a1d8c3ce844d0a750b9e15c824f122232a468585bd0b7e197c4858389071612ac36784b91c6e105422c8dbe849f32a468582b9049e0e5c46b814907e214dc23383090a662a6c509852709aa30ec0da861b053e0a843b28a93082e38dc0f282e695373b643bb45338b7a16fc32f88fd07120e2c25584b91c6e116401d8be519c512ae6fb84aa872f093c0a48ca91a160ae429b8175061215f401088c108a20e5c5938b52872f119c2de85bf0cae197c464862907120e2c5128397082a14ca010c57d09ae07246ad87cd0f9e1db45858ef10042277c6e38a9b0512062c356846308ca19e433a86d7037a14941f8885b0d492a6e3e6876d13be06143e78b6116162e2c2be84d7115e114435f83f1080209b4292803d177d093e68582b911fe05d445c8dd311b620f440288cb029232a429b81c9049e2d4c3bb89c91c2d093e1a7828909ae119c2de86570cbe18a41bc8397092202cc75a8e490f9a093c37e8b0b0d5a0ad4292846308ca062c54d4d0b923224140a48ca9057223440ba84d7069219ac61a89130afa356c408884910f622fc47088950f9a0a2410a8cbd0dfa1ab40c580b51b3532a60a48175057232a2671cdeb19af002c3b24cb598820dec65a4cc79616135c6e3845d0d5a0a44144828f10a624b203fc8e900fe230a654c53706122b244a2c9450ffa20d447288c711ae22d4723845d07e20a245bdc7cd0e8e287c3568ad309361384369494590aa25142be8b7b094623025bdc57d09ae356c3e687c70eda2dec6c5485590aa230a0f5c8e911fe07ac46d484f909e22d20bdc17b112516ee21d85ba874b2b2448988ef120a0e944704c0f91d21d2c4474bf389d6)) (q (ReplayFast.packedGroup 6 0xc1414a87990c360b2457f80da8c070e54011864512b212fc1d7813b0cf6180c6f1467b875e0f3415fc8ef057e244a325c3af049b23444778895049a22fa301c1a707c3145428d84e907c1177e2748a46857f24145ea82bf11c114ce2b58d74842f199c53785a3042e19342748959047208d458e8dad0c150f3601186670276309c1e644f5846a1386305860308ad0f3633382e6875f008c33083958276309c173c4a10c61085e39885a31455058647788bf123223443258894825f2bec3a6410783521c8a06fc465158d01fe0d184f48047008c48c802300fe0584097813b060a041c30a84e709d213ac10b8a2f0f62028c05483c11a8206a406f42b3830a0b3a0b0c0231232008c46788bd051223b422e8877108a203403f812f1222237c1f885330276139c228824d06860a2404087090e2e1d7c3ce84d302c20de41c7865f0b7a17b20b0c15b08a20d0c1448b05063a07cc0b083950bbe2ddc2f6416199360e6405c816081031d1c04087fd0edd09361a18289017e0bbc64d4161822a09c460c412f92f619942e789bc804704ec097802302c207d633586f282c3008c468813b00fe04bc0fa8023060a0a5431b84a111de04ec126861509d213ac15582b30c7e058475e42b38f9a0acc3a3874d0ede2b4c6ca8137078202cc5398066849b2a14408887b11c2243445589d107e2137c3e682b30e8e2c2c60141f589ce164428985151c5606ac0d18a3882c30d0406482c8825f008c09d88d1003a0b9c01188d100fe04ec4778eb50f8e04bc26a8bd51dd222fa097ceb50f8e1f343a3845d0ede0f042898591121a0ebc45f412d8a26145471581a7033a28e2011c07f027621540118305052a18dc25081070c2a139c0b082ab1bd2392c16481ab199d041e14a8b45150a11bc2368bbb1309008e09d807f10aa04bc01187ed10ae22b446088cb07e211446bd8ec311920f041e684e70a2615a449787cd0f9e1f445c58b610ec6100435f824d09a502061f8845d0dfa287c35682b50936138427180b90d6901461f8845d1d6a1d2c3e683c30e8e287c56986d30935008e09d807f10aa04bc75a87cd004603bc02884d509ce387422e82890d59014675a87d10ec61f3450f8b8b0e8e1f1c3e783490276041c29e89d916c213cc22e876f0dfe0f042898569157a04b40fa808100a109363ad869280a3276438288af1b160a2465384e109c619ec001867d0d921c9c37583d700a2045412641f588ba1bfc3b789d91172236c6e98289194e0f0c24d86b710d9041e75a87cd143e1f1c70e845d05121ab437f898109be21ac46c8c450e59008e09d807f10aa04bc25081f50c6e185422d82eb0612008c08348558f3e199461384a081030fc42288d2b08021d6c2f784d301021a4e13a8692909f145c1e0876e825f01fc09d812f0de619944748c9309ce2d14237846d0f66068c4c2412f80fe04ec0978c270cca23a464984e711a6283c07788b1118620b442f872c906f38ac41ace75011a159240fc11d01611cb61f88eb50f9a1f3c3e98b8b14621a2c20085bd0b86197c35083790d1e3104020412f91a60fc44618349027604bc44384a111d218dc5078309113a3a3c01f872d0e2d0aae15584b085cf19ac5b742b38f9a2f54658890c83eb07d42738d3b0c360a1c14f82a10f260acc3c541f5869238fc31f875d0f9a1d1c37e82e711721fa44108881116e20ec0ae8ad309be25f40fb81f509a602f460942e786920a24531888d09be0b9a40cc4e71689008e011874b0ffb061464c474b97223ad210bc4b1096e216421684cf14ea16dc0a182c90c2e0a6c70c851282c301e46b0865f02a237b425884b710b210b42db841b029b13a42894147828e05340b0412f8cca196c4bd85cf0ba204ec3798deb1a260e2c4c78c0d00160a246de40ff89ee0ad2078cb0b197a27e40c280fe80ff01fc48188ed103e209203fc07f060a01fc40f812f042e23fc46388e51c8e1f3458588d7131223f40788ab0842f01fc40f8a1b00fe04bc40f88c311d2324c42a8216855712dc42c842d14ea26bc267407f903e0aac03f82eb0ffa231c45a834905121d2c40c47fd80fe0c2c26b87fd11721fa4456883706921f3410a86a30796331a3fec3550c7e1f343a38a3f11060a24173407f91ca0c2403f42ab903e21f475a87cd0fa61d1c34582ab09ae3b743fe883511fe219c4638ca7128a32d445042ab903e21f475a87cd0e8e1db41738611109e232c46388ad13be0aac23c484f8512213a43ec8e5128a01fa40fc12f0cca353c4bd89bd025e199409d8633060a04bc332865b1a9e25ec2e8813b0c6616f45138c3b064a0de43e68747103e0c2c1c5898f147e303240fc7c70e0a1f3c3c388c31162207c5828ee9080a044c22d84b6903f23944bf88e6825f04bc18283091bc504be48c812f11a224145ea88bf0512307c510412f825e24623ccc29508de11b4605885112ed04be4778811109221ec468890517aa23841a484d707e204bc1bc8798903b284459c47e5814604d406d474d850e18444b282c88c970a2415942e79d6a31f43e64149887610cc305413b829204ec0cc8467158612ec314848f14a2123409a8035123a32520ccc13b02920b9c0cc864b0cc21cc453787a312e619342368599139e1f8c09b84b28c9705240cc852b05ce04ec3308a6f068205d4297850b0cb61e8c2de89590c96) (ReplayFast.packedGroup 6 0x17430e8023063e020c47f845d0b7623f4155854a8b770ccc2dd42ab91fe23f451e87cf16c21e1c15545bb8b761a345c083e787ce0a940938d728d1b04946cc86428b770e146fc8387001e335a041c05d063e187401185bb0afa020c6d5464380ee02b467f4083943e1d1c3b6845d08f2107c65386ff010516ee1aa85bb0f9a29ac32189070ad20ccc346874b0dba175410683e7024e38d23a5c077024a181c6cc8017015b105c056468d870a0e1c36e45bb8e8e1dbc22fc3d111b50c7e30e802311ca0c7c47443e78baa08343a584ed082e159a199c423082a174c4c18e071c1212dc42c85bb0666158a1eac38513d50ebe26b8a130a4231bc1f98042863f15f449887cd1616343444e83090b7206d462c89f8855b23bc424887b17aa241448983550afa190c3e6876d0e8e1a3418f89de855723fc47e884b174a0f543e5408386aa15f46b589df1d4e1f4c156868b0105017630e802300ba199c22f8adc83330a7417187dd05d1017602e88bf00ba246402e8198842b13b45c24199920a23bc51087cd0e8e28dc6e7405d8c3a008c3328d4f0cca2e3c32d838719961b3c3328b8f0cb6289c6fc83871876002c3d9800f00ba1d943d5845d0ae621a206ec52f1a1d01464d889c9162a1dba011c023122e008c02888bb119a23ac10a84d509ae137c480890901ba24546748b4513a211b43e681990f5e1d1c0d1884e81bb16644d980dd0c05085601180511176085448a824f121e0aac1d788a70332180c48485bf13fe0c0c44883e711b927fe14a807f004a27fc07380b7170a1eba4ffc0a70f32001c0d585ff92b212c21d7c17503520c04759819907c10aae01180511176085448a824f121e008c48088eb0be22372127c6630f7625641278ace842b014401188eb119a117445d884110e6202431c89d10f9a06643a38b0b18fa1dbc5698291051e0f040598215120217fc03f82ab10320c9c7038e1f075d17fe439880911d60c0445385ff11b90c9e2738cee85570a1c3a6807f14e636541ba8a75026e0aac7038b06842b27443e887630f9a1d1c3e38349183a0f441e583270cea1abc39e892b042a114c269815d02b6030a097c9b1139204bc38345398a7220fc0378994938b312c3c049bd920a1664486488b94c6222a4d7c5990d2626a6046856093332ce44854539871214e23d9c00b001e1eca29cc6650a7114ce2df85329317002c007800d0f4120964128902930b0c4c5de47b3801a1eca4bfc667171125ee3328b88842f14ac10b43af92be175454542b58d2a1a6433986d101720ac415a82ed032d014601183af09be242426b88cd108220244758199054e2374028897a92fb30741eb894f083f030423c43d78b02064c4c543af804623ac22e88cd07ae008c46682a711ba23ac0cc8915075e243c20f85f112f724540968900875f008c1d7891692ef0a54684497585f626a243ec99f10f91ff64cf87fc813f0a3404f4973854233ea4b2cd87149505b6018816c805b0bbc016404d82b601323e4c6170f91255e0308bfc928b01e4743493b9746019a48dc12712751ffe4a487fe91070a247244881803e35121f4c29707d121f60a88e6490bf0a5c5ef483780ca2a7a416c29717b11b7600786dc8ffb0a745be47f580ca296a3f6c48b19291da626f8d9082173304085409f88c2027a3a5c5d5172d1cb61448e6a8e1338dc54946f985322d6a369c4ef1411092e275824a8d6f12ec77046b5853230a22f7c4211235015611e80548a53253c34a892b0a5219ca1ebc2891a5e2ce2112cc3f07ad087e268839e810b087c1128a9509a217ba041c083010a0e82354c51b0a2e273c30a84e909d6130464487aa8d27166464b467b94861f0434587bd12ce1edc1788343105a217c3fa88e717723bf44a6464b878a07041c482828a53170c0dd85228a1b170c6cb8522883f008c47588bb08ba242426f8ee90e861434676841e8a1b008c48b88bb0a520bb445382eb051223ac48484df18fa1e1422e890f0c9615a44e787cb0982101428684af06f2255c1e28bc48c97192c0ce81a712b2194c5d3836f026e2c1c70384b0883f117426f8ee90e861da4653841e8a53008c475845d11760a2448484df0d52259c77486f90ed231f43c2890f0b7e0d0c48b887310120ac463d89470172061420f864b0ad2273c3e58543098210140f981f703f2143425785f312ae185430c852912ea2f12325c0230276146c1e08c74883f243c4398841120215ac753418f8172117460e8abf03162acc02986950e76063a1e6c96f131e200a1d7c023057f198c20f8802830f16440c3424d9a5e3ad2096c4e70b32144c41b851480470ebc12683cd004604ec09682bf0c07139c2cc89b30a2904b61d78023049a04ec6f1867b09ce1664096424d849a03bc1e683af01490e5630c846f08da0e54428819d006e0b92052c84910f6243448988e10b7e137c1f8898908a22e0c585879d014a09dc138872487c30e542578e2b0a2e146c30b85ad09c90e5630a846d130909361d783e1072a04ec1268305052a1e6403f861b096213a43f287ad146602a605481a900490f863258395060a0a543cc84b1095e186c3f283bd09e205dc165439580460e5409d860307c20c4432489591d660a5431b82c70592067c07e802487c3180c1ca80230c8a256425f813b0d2606ac1f046938c060e5401186490982))) (q (q (ReplayFast.packedGroup 6 0x139c1828bc100fe0c7a02cc02d01ea066402c43ab80c206ac4a143958b16019c08f83e8833314ac30e8023060a18dc250852b060a01fc18f8615052e0e540d4819900490e5610b85a50a560c1403f8b1d086e386a18fc305052e076c5bc8ce9004a11b401b405981ea1874011802d00b238c207ac61d004600b402c829701e9085e18881c483b714bc1878a84838b0a5c2c5878f059206ac068806681eb139c182881919d208543cc80f50a56164403f8d0f1c1903d633581c51451016607a8365052e0c1402c807f058e2c644e7811f105903d627385991632012e28c80350a2900b630e8023009616f4600802c814b01bc41f829d0e8900b607a861d004600b402580a503b6085c45f891310f6212422e81330f9a1d1c50f876f147e329c1e086bd11c224341f885c50d72126a10bc61d004600b402580a51231076e2f085c30cd6246445f81db0e8e1bf451f8895194e1dbc22e841f10f6212440888e11a560f0c4c28a871155076e3e68132814b085c3a589130e9616f427985bf09f626f4273855f0ac238ac103820f1281020668b821280971874011802d03b61d2c052804b0f9a1e7404088970e1622f42f086871a3615a427383e717ce0c7a040c61d004600b40ed874b014a012c3e6879d010228844548c5f122214ac42a41db917e00b4052804b0f9a1e7447081330fba11442f6827711550296025879d0ebe00b430e8023014a214c41087e9115e22fc3a5870b117a11442f484d30b06056c04140a5805a03d402587cd01020294250817b86122fc2052c61d00460c4c052845d07e2076c3be86ed093603844ed408388a2020a052c31301de14bc30e8023053a0e5435580a5042e04ce510891881031874011802d00961f3404088e081071a5c2f640818e96288446f404b826622fc58580f5010204cc50f802d0c3a008c0bd8545112a012c1f88bd70a4e03840da80828097151402541d787e6306a0c6c68f0d2a006c0c681d880972c2c44d83f904ee0bb422e8a1f0dfe1d1c4ec86e108ee329c1d5860f0ce6012c347801b0ab2075a2a2c74714e105ee5858a1f0c3a008c0bd83f117ae1514293417b91c204ce04080f5005a187401181330e8e1dbc56987e910a62c2c50f83ab02f6225c45783f117ae149c049855882f71d1c3a588bd0ede0f042f0852f115e387422884e70a2615a456641338c3a008c016874b026605ec5858a1f053a0e0c18582e31c46237a0bdc74702f504ce040802d026603d20edc3f10a4e06d42dc41338e8e329c22e8a1f0dfe1dbc51f89d9083e18740118b0b09e604cc3a183ab03b6183c1f88527036a0c2c2dc460f89e630ac1fc889a83b72c2c1d586fd10fe21341fc867318561a54509860f03b50eae1f983ab0a4104ce30e80230a5e04cc189829d07060e541718b790333039c05b413396160c242dc8133036a33aa040c0f5010200b43a3876f0782066448986bd8a560c9a0cccb0b0f09020630e80230e161874011802d010203d40cc8b0b143e1d1c3b783c10d7a0a741c1830b05c6374c0708bb68d7b14ac3cf86651a9e18cc35e84d50c2a185c27484eb14261e840938b008d7b145c2898c510f8616cc6fc82a3023e0cfa0ccc61d004600b4040874701ea27643a586bd0f4624444498b8f0cca1f7c6a780e10d9e0e0c09281988f472c2c3a38a3f0ede329c447884d10fe0f0429583f9064e223426f87691ca90206040802d0f4603d23eec21712251e8e2978b0b0e8e1dbc1e08785064e244a3c2c8e1142a2432040c0f5005a1874011874b01021c2e45c8b8f0cca353c66583d5870e196a040c52f1616287c3a3845d07aa03bc4c2866513b21bfc4888dd311b60d5429084d50c1e02021eac3d512f624421eac747147e25ec44740f58c3a008c016870b11621e1430e802311de1d2c1ea88ed0f46227413b88d301ea1afa3d1c61d004614bc2df88e709ce04cc189839516f11e16016861d004623bc38588b10e9623b41ea8785154622723c2c52f1926234c50784e707e228c46af413396f20c2409943d591da15a42b688e709ce0f9c5f383d50d1a1eca3a5c6610e6329bc3988b028e87160c22780f50bd11c2e474803191de19946a783d50cb500b601688bf005a00c44824083853a0c2c172405d98a6253a018c08300ba00b426b845d0062204443d88e11b4a1cac39489ed136226444be86fb1aa22d4a2a2c0e1036a117e14e8a6880bb00b402e8912810723bc016c08300ba187401186610a9615a4756802d11fa23fc04488d6805b020c30e80230cc2152c756856900ba00b441d88b110ea22ba016c0830c3a008c330854b1d5a15a402e802c81832bfc674402d8a8a0c5c01687850f3a030422f46e78eb617a42df88a28b7709c42f54031806600bc0188b72818317c43f8882910b623642df85eb0bd209d413880c088bf236c43a85bd0f4500b661d876d0e8e1af437e8a1f1616117c22e89d9161e13e437f83d111b2226c016894d110a06d418985b888bf1db422f84f88a8b23a447385bf0a8a1e7450785e88a97346432645459616239c156c98911a5020e02e861d0046020c45888b5117a22fc15683e706660c7e1558cca855b22e44108853116e20ec43c408380ba020c1568918810701740418ac8818316fc26b845d1256304c373870b0182107c4a585ef0e8615144c88d1112990aae1c3868c8107) (ReplayFast.packedGroup 6 0x3b2c6b08376815f00ac330866504ce38746fa80af080a24bc3e787871392037c094c7cb11b239741ad40af8056199423384af096e12f4057821d1d1204a206fc3551196223c14482ef01bd06fe6fa81bf125e1f343e78d0d16c2229444d8ba51145099e2338295060a186c57f853902fa00e41de8267076a367c64e89a3095d099e0e382671522197a29cc305052a265467882e0879f119c1f3843d079e1b3c0fec46703f906fe6f881be83fb174c20a81fd096e13b466243cf80f2190a1adc4510eba134a06fcc3b10de20f4402888f11b623fc483835b0bae2a9c41783cf0f9a02ec68286ad0d2a062c06f429388ce0efc09f8dc484d3197c09d82690846110c25b80af10b909a61fc8609052502d624e84671a6203541888a0d093a0c4448f80350c6d00ae0158779016a0f541c18423014902d6233802b0cb61de41c586570276174c319800b05a23b1c42e402b8cb60e0c0154059893a34f2015c02b1586353c2338657088612dc089865b0b7a0de409d86f30c660c243078059122222a446f8e510eea317a02cc81d1c3900ae134802b0bb6195a015cc351afe09a45c480590cb60de41c58d131bd6002c60686cf144a14e452e82f90f561c4c0158721199a05741a48ccb09be1c5c38a871b05121bf435689c90ec6356c05a8bd108c6353465746bd811e00d2134c26916ad18be1ee8c510c5e211a134c2690cb51a3649b8aa3113519065938a128c1f232c44c88c9119e349c456460b985e203a300c46d082e2172209c4b7095e04e4209433b824a0e1c03b807919fe02042368297096216c442c833a895722a425588de8103020419f45b197d62c1c281c06317d1080e25982a3097e2564581820306790cce62688aa84c3098448d407d866620fc03e433386120cca22fc4e909d601d2104c59109ce140a0ffc963041207fc68f807280fb0a74184845f00fa0b8a2a5c5330a2610bc033405780ae0a745bc84e9157514ce28b823b0a2502b605681250c0e366403840ad80ee01e4056450183560b32278c31317e106fe6fa81bf11fd132e489857d1209015e275805684c3098419e425d8c16180412e8280887b0a8c66f44358d9a065a1fcc06f05050cee109833a874b0c245de43a3896e21c425841998ad614cc0cc434d9cba31142694333853a0dfc3fb42d989f631aa16bc653087a2c0a15cc4c112b2273c0d38514852709740f740a79d5a152a01bc03700720b92018c1a91bb500b630e8023014e00c4053861d004600b4097cb8f0cca03d66a7805987aa0292016c02d014e0ae407a82d700b218740118297062e0c14482845d18760a9c161891910da18ec09787cd0ea21d1c37f89d90ede2b4c1e580b3012e203c0b1829285af00b405382d905ae23ba16cc66515b10b5e016805901ea029c15c830f1712199416189051876246431d87cd0eda1d1c56980b3167a28ca161cc05123107ae1a687c4839739744ea41bf9142240c76788fc814f07ac07a80590c3a008c01681bf039616c414b8305070616e44e982c3002200540bc817102fa0b5c40a861b067e1e3c053840d095203f4600863708823b9a161c02d0c3a008c0df83050b7207ac0e38267180107ae0df802d0c3a008c18782c303d60e0c1e242c3805a03d402c861d004606fc0e583f883d700b407a8059037e187401182970706312c0f58213045a0e8a0f5c61d00460c3c2dc81b50706274c0e58df5052e0cfc6d081c31c0e30045bc85bd03d60b0c43a87c911bd0b0e481864111ad072e14b83650cc2193c3288baf12b2140411881cb1d5106fe02c83a5037e00b430e802306ca03d42658297060a2e7c163845b033e05cc0b88959134a2f0c4ca80fb085e09ac0708435088e0fac24d875512ce244c58d890c837f01641d2805901ea0b0c30e8023005a0a5c0df8aff06ca0b6408f8ea911de061430a8eb90166244c569874912c224145a8890c858703d402c81bf09e21874011802d06ca0a5c6ed81a512b2347a0dfc61d004600b407a8059037e0b0a16cc29707d20cf403280610202209a161c297060a2de4012846d169906fe30e802306ca0a5c6ed81a512b20e541f480fb085e10d4257861d004604942368e0115d103d630e8023005a06fc1618a2701e90b0e14b84ef041e0b646d385cb001a049419e82c30b1503d607a802d00b213b430a861d00461eb4199837f13890cce199800b024e185420a84b686670e0407589d285b317341068da6837f016430e8023005a06fc1f382d90666102620485458c860292204c3e7001a37e434642d98cc226da0dfc0590c3a008c01681bf0c2a13b427783a506ca0b646a3840885b3256407d859f127506fe02c861d004600b414b80f5037e19ac2a28dd5140623bc2b4861d00460a5c6ed830f06820b2c05982d91049151630e8023005a016407a81bf0cd6066c50141bf841e004414b836517861be419e811f123a3aa472c81be81eb1874011802d052e33a410a840880b300b402c80f5078714ac33286f2863f244446f8089121503d630e8023005a016407a8297060a0e0c2dc89d3063e13a427580b71cee049c3fa8d67067d0c7e016861d004601641c189d301c20c142dc81b501ea0a5c0ed8b7919d20c7c22d846d10a201fc2858c011bb216f42b483c287f323a464988ec8787079c3be8b0b0dda1e7424d8dd307e20666343889a81eb)) (q (ReplayFast.packedGroup 6 0x317c1e08271036e318c66c80ef0e49036608280df0276036425d816d02fe295c0d041bf84fe06940f841a1897204fc25e8467064a18fc1d581ab09d613a41a089b915a905fe06c813f0976037c082821911be242c26f88cf108a21dc406861f0f6e1ef43df89c912ce1d8c50985bd0b8a1a84540865f12d20de40ae8e3b09a60d1c225869482db37ec7578e290f9e1f443118b610ec62a0417e8c070699016e0d5805a820b036425d80df1d9a203443b88df121622f446784df14860fc43db87bd12ce285429285c502d9037e06c813f01be03ae1c1829d1802345c2e885cf024a029206fc02b01b212ec33789f081b303640158467095e04143f6834b091e129406f8b450a12392a06fc02b01b2041423384af06962b8421f842b076239bc06f844502de12c40898e7306f21ff466e861b0652023c08e860500ce09fc60b86230f6e272437b8eb501d622f2082c0d91b5e00ac06f8467036e05bc06c823709620ee4386848d19b2041461d8cd10cbe06d42de893c81b300ac06f816f08ce12c4257811f01b2119c1a58e1b137e16cc094c4eb0342145206cc467095e0364258812512a6047c4b1802b01be05bc0db81290b661c34246854b0a3633640828617016e2144172412981be111423384af01b212c4092895312c630042e7817f001a2e0436787770ff61eaa06fc467095e00ac06f81291cde257a094c1bf0276037c0158467095e10140db82370252257a0dfc0df0056036423384af0962258c092895303960034221895e81bf00ac23384b1022612bc06f813b037e08dc7378ae1076210ac32f83791c7a186c0478e7b13cd099e4e780670ca608e428a41bf869606fa06fc0d908ce12c42578963023e04944a980df04ce0e0c4a98337160610344c5800d1589099e19689550ca504a62de812881b3036423384af00f62b8403b83c7077108fe13d80ae81b300ac06c866f08ce12bc03d8ae100ee0ee41c2865a81b301ec23384af15c201dc2588c630d6e0ee409a80a3070a07fc5e180d9020a01dc03d8c010c1216e211bc467036e1c3424684af094a034c065854b09d213ac3ab8eab0f2508765a1861e8437304430f41e7861a2a120e5c7ab002e1e846bd87b0837f06dc0d8861f1cf21ef44b38eab1bc106c6484890f120215ac46e89090112243a0cbca81019e27d2094cdf50252187c46e890f122a233445d8451069e2eca094c7b70f7a1e0c5b08e450a82136447f87b911ad03ae58288ce81bf0a8c19540af88ae181202bc909120215cc48a403d82b60e6a01cc9c906b500de00382e8805700ac3308467007200f41e78ce1006e139c67487b107ba36a201bc0390056198401e83cf119e237c1f8866508ce04a402b8309006d015e3c084ab068622f201ec02b0cc200e4332891111be11441f8890b1ca20c7c51785bf09be2c2c6fa83c117061e7406f803d18be33d4454826d0a5e0c240f881a9039500e601586650cc2119c02b80af19c203ac40c84e701be186c6748039061218ac168862f18a2108c039899f0fae005c3ac878b0782206c2288277089a31c201cc0eb01be011402b84e719d2119c40c8ce1007200ac332846709ce186c1438ce91032338433080af0a760f041ee882b0fae005c3ac878b0eae0de432a845118e20cc439540398056199429781cb07ba01cc01c828281d7015c075802b0cc20c142338ce1061206c4332862d05d604a40578293037e0f0429f834b00262f8419a84b70c020a1c2de81131da6065c76e86a31169065e10c853d06aa18fc3e687c70eda1bf438282af10c22c14396837b03e6059c10d87ff0dd215a43688aa31b26065a0dfc29308ce00ac33080af06e21994248884719b233a425b85570aa2157432f823f07120a12075c02b0cca119c3308057015e04a409d863719c2079c01b8781008e019403084590a0a00ec72d81bf054233a401281e501d6155c77c883e837f005c3ac87650f161e4c3ab82f9106500de01584670cc202bc09d863703ce33840df8295146a2f8401b41e788ce14fc2438a92837f00ac33284670cc202bc094813b008a192c023806500c21164282803b1cb606fc134899f19ee01c20dfc38b07120fe2094c46700561984057849d061604ec31b40af87060f9c21e84230a89015e015866108ce02bc02b8cdd02520a541828b4509d200dc0678a33059206ac2848d9f06e904a601586651c3a0d5423380af19ba015c06f8045027606fc31681e7008e072c03285330c2e13a40128037000e079436584050cbe389c1bc87d10fa61d8c345834d02522fb444741298ada04a20f3c02b0cca02bc06f8057037e387423383c1090e39cc2578379080a079c465888f1c7e1c5467241e79c3a04a42b688d9188a38fc1f8872b07f9072e02381a703e208dc28d404788ce011a094c92f0f9e27243c38128837f04ec70e835508ce337431b82eb061206fc67484d503ce0f0471387cd0fa62e2c34581cb04ce15b410e426791b6374c4478cdb114908762df868c83cf12440598e271ade1f341448b0b1d3106fe149806100ca119c42383dd15a9015e015866108ce0e0c303805681bf119c24e830b0c6e142c24880cb0276015e1c18056815f00ac33286611bea02bc24e80b5061618dc70e892f0f9a2c2c09d8c010b7216f40da81e6815f00ac332866108ce099c70e81bf061202bc6008383053a) (q (ReplayFast.packedGroup 6 0xf9c18b824100ee01ec511824d00d21c4414e80e306fa0cfc1a081c30359093630f87bd16c2288c4b381d708ba1ed43a786ff09e6090450a82258d021c9c1128bca8333037c1c283e708ba090403b807b1876187c3db87bd0f6a27b44d88b6112ce1d3c4ec86ff1df216f41318bc30a42091414e833f0386374c0cc8ed6848b1174435890711fa22dc4be892a81bf037c11fc5d112d9037e06f816f0712003c47488eb00ee01ec4738bb903fa16fc77c8295189618241708303072d07e62df861f0f6e1ef43c189671636075c24b8a970e0e07e474140df801e08fc47540a98152037c4ac423f801e0f9c47383850862174400c42379ac639f434b894f068a0e62119c02f0d7108ae46182f711d900ae3db87b5139200ac4648999116d00ae26f8eb50055086e47388ed043623920ffc8eb118623944588c371139065630f87bd12ce2d843db89ed11ce23a4472856b1b762a742df894d075e1a1c2f584dd0e4e09d40ca41fd916219ec461418f831e330a0f0c2ad11d107462b48d928397174477c41b795fe210a0bfc1ab0a3505be2ea8ef882db015454741058b7a357207fc079082a2172075cd6103a1037e1c28ee2815307fc6c1402b919e3ba445e400f8152037c2e480eb0276003c2738591030e313c2b085150c0a095c046400f8056003c05480df171a24542e480eb119a04ec233890101fe01e40fe822b097a04fc25c88bb1c82261c22b87cd0c0a1bf413f87db114d03fe015800f0152037c5c689150b9203ac466813b01fe12f409f84b9130e041420a82450ac622ec0f9842306f2220a082c23f151503fe05480eb03c1037e015800f01d604ec054846701be01dc07f84e7020a12f409f8abd025214cc28a83dd034e1ebc0e38972820b2a4c25784b10822046c0918067157a04a43d740ff8056003c46e890f08a2240407f84bb122a15f411b8acc81ff00ac007890109ae037c46e890f08a203ac46680a908ce2a4c257853f036e0fc445d8289020a16f42a6893716a615f43bb877d122a27bc4ce8c630ca60ff4059834101fd0416054800f152600ac23384b102461ebc27784af0822046c033820502a21974532866e81bf03ac0b6802b001e03ac09d80a91516175406f40eb801e02a40158bdb07ce072c08282ab151502be4608b53118d003e054802b001e17240b780eb02fe08ac05784e70b22061c19383ab13ba14542b08373077e2f74046422b88ce01e40fe84bd027e12e44c38c7f08ae18141158235046625244dc8070815f05fc00780eb015217240f084bd027e261c057824598fe119c03d8415082601d42b18c09019e023473641fd952612bc25884110236261c72f417f82fe003c0758ecc815f003c30f87b7139203ac015816f01522e342e481e1097a04fc4c38c7f1ae202a42e480af0cbd07862338a930a7e0ee2057c4670e12096c29f8daf097a12e44c380ae82ff00ac054800f171a03ac0b785c911be0fc430f87bd12ce05fc03b81e109ce16444d4851483c302a40078b8d120627e40f081b50152172423384b7077e105c2cb8c7f12e601c20f0c00f015217240e8c1510cbd05fe01580a9001e2e3430f87bd12ce05bc2e4817f1206139c2c88187189e14542b086cf04fa1f0a0bfcb8d11be0fc442288770bc214f45a989f904a6171c034879481d7078405440d9835631ca007c0d9005602a40e8813b03fa03ac0b6817f001e02a4015846712be0a546708be11c7201c42ab8123096d003e09d898b0016003400783f1002e114430f87b70f7a272439783fd07820ee409f863b0dba139c299417f805602a406c81d1027607f430f87bd02fe08de2de895e83fb119c25d8603152614fc0db41d181b203ac0548bdb06c2019414b8e4f070e02940e5c5d3082a260c0fe41a188ce07420cbc451044233d44d08c6f048a25420bfc96711be24441f88a1316a6114426a8a31120505b605484671266105420984b915a103660b6861f0f6e272475a816d01b200ac33783f70151036609d80a908ce12ec06c8ce10bf905b60548bdb020a03ac0b685d3081105b601580a917b604143378b16820b12ec2d083e481d700ac05483e70276175403b80df92be036623384bb1d4a2a4c29f83df19a61a4a062c30305c502a601580d901be38840b788dd07e2245448484df08ce03ac46680c5015212f409f81050b660eac0d5851b0c2e0f043f682cb05d605b438b8a811ca622444538ccd007e0de41ff865f0e5216f449c416d87e22e2c5408e531122336c4534105922a23341a488dd07e2242426f890100ae0c9470187d31532259c34583c11502065c14a8b53112233e42de815d05d62baa054c02b08ce12bc25881b70fda0d2c24784a517e638641818e4b052a02a2062c02b01b203ac46680df1c421784484891509be23744398841101222ec1448105027e390412682190f9a1f1c3e9846308ca2c2c382868b07e2137c50985250b7a17142ac865f00d21a6c1bc86f50d9203141ce41058056036407580df122a242426f84670962044c46688bb051221cc42088091c8209343e3846308ca1c1439681f703f224b2075c0d90056037c710810501d604fa082c0d90056037c7108467096204941e38a8b0b9e300206fc0d90056119c25d8ac30cc612c446e890f121216fc22884bb09be21cc420846707e226245c1877d161626743ce83fd19ea) (ReplayFast.packedGroup 6 0x2d9c0bf82c90c2a117c16a885901620a0408e860508aa133a08bc9c9064a01ec028861509d213ac1d18ebd024635c2061c61f00b6042406088cf022e05e42e7865f06f2242c26f845d0f6e1ef43da87c1005626c43c1870712ce3ba43458291051e030a0bfc1950c2a117c25884af023a10342d9817f00cd06565a285170346381a061c845101a21dc569876f016606544818b6711520bec3b48d630d4a31a435983450fde030a0cac3cb000619d439d892b0bde07dc2e2897882f3016c03d86cf071605e45508a43112600cc45e417980f6016c367838b0cbe16f43de89671d75045e48584df08ba211440688771222187c2df87b70f7a1ed43e0878312ce1a2c6ef81d70379042602d80c1001e08aa060c00f00b601ec6008383053a16f432d866f0bea173c052833b024a020c00a833f07460d042d8836302e605e40c0845b128616e461d821b05d6188c3db87bd136227244b38c3908ee0f4476b409f8352146a041c125070e0ce202dc05b001e01ec0118c01057e0e0c08b84410886243c14e88eb08ba06c41008615178a080c08f84a9139e0b5c1e0850b0a2a05c446e82e907e211440708a4080b701ec041805b120e200c4b7838b1bd6344c00587aa80b7020c007807b09be06544b78199119606b408483790276003c04f80c100b6070c008846f1c1212c4206811d139e39ea0e1c295001e117c19481a300fe255c1698dca8183003c04f861f0f7a259c4b788cb0276201441e886f11fe03040f388a503c2195c2de81c283cf187c3db845d09be1c1c14782910f821a2c3de896713620bec34f8d630ed231a20f0c3011d660ca40cd81c10e461fcc0f441ad91722604616410992de197c04188cb00f2003c30f87bd0f6a259c4c08109018206b20ccc083032a25bc03c800f00f630041c185bd043e22e452187bd12ce070a0cac4df001e01ec04f845d032a066412783cd10060e2c5568a2483330314590419598020e0c40185da813f23a4401896f07161eca041c00f010601ec09d8199032a187c3e0868b0f7a2d8401781e110d623240fe8295046e016c084865f06f2079c04f822511461a1c55b8d38844b0c0411241e785d60bec5d4807f1146079c19481a90192350204fc5c30c3e1f0434587bd16c2027c2f2841d089e1b9c56d8106846f020c0ca81e10c3e1ef439788fd1b4a23620d6c65f151a06b20fec61f0f6e26c44ec87c10d161ef44b389ef13da00bc45b86c705e20d0c0c281fd0d520f041fa41fd8bc230ec286824483c3187c3db89b113b21f0434587bd12ce2d843c187b5005e11742f084df0b7e253451181d71cf206f63d38291051e319c0de4195801e020c09d85e111ce07f4153819502ea078417582fb113a3acc112c1a907c1078600785e10c4e1ef44b381e0837b0a44147867500061b5c39d8a9703ee0c640de410982ea0a54007810912b2130425f8649035625dc16680a30d9506f669c81bc833317842ed865f071637ac689800b0bb1016e0ba89590c8a016c5e5410988862514257409f8f821a2c3db89b10331020e007807b070617846008d61043e16f430f87bd12ce075c5b08a230f6e26c42ed8443053a027c4738801107222dc1788ced03aa15a40848201178a080c25486531606107404188d88213187c3db89b119da117441c88010f7a259c4f68c3b11fa0f5c60e8ec10a51027e007807b070617846008d61043e16f430f87bd12ce0a7418b894d036a16e417482eb01c219fc0848de10c3e1ef44b384df1b8e2d840fc81d714461edc4d887c119da07542b785290d2a1b0c04f4109801e0422100c61b040212da10fc365178609e408f8127035a3b440bc822d04250806093845e839706a418682c6822f176c0e58a8a813f33b408b809e83f309d42b885ea83ab288c4ec85eb0bd2359434b41cb870e197a062c38b1bd6344c7074033852a03a4062402f806600bc579418d8166362203dc00f005a01ea054c55119e501ee0e5816f015201ec6328ef881bf250c0d38066815308fc00780a90276008c0c681f901be232c30f807700f6003c3da81d5130107e603b807b0baa139c2cc89dd1cd208046558bdd1c0217fa06fc00f01be02a4011818d09e604ec120861f0f6e1ef44f78b6103f2087c11281850d8e06a44518ef904ee16f467a88d8844b037c35483c11795087e22e861f0f6a1d3c37f87bd12ce2d842df881303ae288c11241f9801e39e401141d59df20e2414a8609035a0ba42378b86831b05bc0c6419993b208dc495418d801e02a4011861f0f6a01dc03d818d119607544c0418d801e037c054802300ee01ec0c6819903ab3be40608609071206b614a82e11d2e0ba20ccc45d0c3e1ed43a786ff0f6e26c44ec89ed048209120c6c0df08ba003c05480230c3e1ef44b38c3b0f6a1d3c37f87b7136227645b089ed048216fc4a68a2300d21a0436d873b03f2231c2b584dd12ea06f2054c0df00ee01ec0cc890f03aa182413180a911760f9c48485bf10e6210418b824100d21a8438886ef114e09dc176818d0e2a1e6c2f6837d043d063645d88a705da09dc2df887310120c5c22e89b1083e0df42dc80e3062a0d0458180ef0732107438b86e1161628540c640a9852e0d9405441998332075413185bd01be0f9c30f87bd12ce06b448381c3942a236a0d6c45d0c3e1ed43a786ff0f821a2c3de8b61070a))))) (q (q (q (ReplayFast.packedGroup 6 0x1242b480750cce198403987e5067a07cc489890d115613ec3bd822918a905361b2829700c30c141644049802e03ec03a83650092273c2d680d7010e3624316851109290126030801701f60534024807501f6199c0b985b508721adc0e881e10c56282a0b9c91d0b3e035c6db404980ea199c0248073052e0d943168629058e021c02281730202167c109825f03dd053600b80fb052e0d945e1833d02a20c141648087186610bc6e44061802e03ec1b28065060a021a00bc07500e60a5c1b2864503fa1a9c00b89ad045a0c141634017802e05cc1168071029a050c03082c909d218ac0f4c9bb0a25053603880db00ce0b241f684370c56053203ac3650ca207a403a81fd897600b20f4c3650c9e194421d81c3052e00440308aa500ce20b4051883680c301840a183ec80eb0d9432786510876070c14b86a7046226b40338017028605cc1f64073852e0d941888ca1058e0b2401680d101920754116806703d2193c21d865080e301d40398071036107a63308365062232840f3c02d11f5075614b836503a9079656988e283c30a5c1b282c70592205c08080d703ab2cbc5e141d1852e0d9418786f91ce20b2404380cf01ae167c416812b00ee05441098bc283870a5c1b2864f0ca2266c4e785af02722c4c0d183e88117022c3588c70837b16f462f41b19946002c61841ad8c6a286431b4199852a2a120cac9fd1441063e05e8478830310dc1668b13091613220bcc055028a13b40bc417f80aa0514276851902f310dc1d88ed500cd055e23483dd0926015428c415590c6002c43d413d84ee114401f815d09a61d7c3b086e117162d8457b84010a3e33d2091c0610999046e40780a10c15045e5ea800b0215044647888f90ae623ca085c45d11c501ae03580f88213074432640ff832215f468240e180aa2e4a062ca5508f5030e21d84c88137002c04d40c1833607040f640af84de0dec26d40a9860a23ec14a8d9f0a16035c165851100c202a418286170c2a035c6a082c90a123082054c8e107e2144c687851507820f7c1ee88ab1492068c0338bf90f5a035c23580a5112a057417c803f07fe1ccc36080f711f6038440f40a581ae0c4424e813d0221021e14b82c90f1e035c11d8066810b002c4624083918a1264459407b89ce2af428c81ab034628e4216806680f323bc51b890480df06ac28a405b8dd607ea028c5bf1a2900be0d1804a80570614045400f8f9a2c2c58d400b801e00b4005401796263aa2006c5a70c09002e007805100460144015800b001a174c21186570e1219bc00b861517ce17e43ea4017882a174c00780ff126612dc42c811d130e2812006c07b0056002c02880570e1237ac1c58de4801700ac005800d09ce16645f3400d80f600ac028800b002e174c32f800f02760034007802f00f6005c5c6805b0c3e1edc4d889d913de27b43df807b002e2e3429e806f10de23fc45c8e9f09ae0bc41448ced031e2a22037c5d30cbe0de400b861f0f6e26c43e0868b13b21ef439786f713de01bc45a8da5115d01be178828919da0d0c54489271b0239f466182710172322c49581670d8a045418d405b8c3e1edc4d889d908ba1ef44b389ed005e215c46588c7115a307417883d719da1a5475f8ce7051a322c33985c303ad005e2e984150cbe195c3848e3d00f2005c30a80a9126612dc2b186491bd202341664017882a174c03c85350ace33a44ac808d1d2212ca006c8c30c3e1f0434587b713de0de445881ff001a005c17882890686249c0c2830705620e6c13681e90166055c16f849f0215005e4588ce5110d002e0158051001e04ec096800a801b230c4cb88b0801700ac028805b0b7a01ec5c6861f0f6e1ef43e089b116c21a2c052845d005e27640058379018a19541c58a23136e28945c0898f183a33b434b8926801700ac5c6861f0f6e26c405289d9005e1ef44b3872f13de014402d85bd0cb6020c005800d118e045c4338b8d11fe187c3de89670b7a075c3db89b113b21f0434587bf0ec62d844f7801708221534061816319c2129c2568e7b0ca622d41a082f1051233b4544888b03aa021407482b502aa055c6a64017818212dc259846f0c2601c2006c99f0b7a2d4c3f381b512e60ba403884ef015e0034208855b0a9a060c0c28a89115e042471c400d83ca184c74a400b80f620fc005806f001a2e0417480171b4a1f5a041c61f0f6a1d3c3de896703ae11743df87630f6e27bc4d8846d152613b4041895907d62b4c0438219168a126c29085270126135c76e8559118e19c454441178c2a13bc2ab80a90bfa390c4ac4109894e39ea061cce900e1030608d887d123a1592052c00f0056187c3de896700a2016c2de8e7f11c9016e03d813b171a003c32f8709018a37ac1c5861f0f7a1cbc02d800b0f661d946d2898a81072d94132405b89ce26ba028c02b00f601441c18423015a029202bc65f1afa196a028c02b00f60e0c14e8423175a36e4052895908220494259402b80b601ec007802b004630041c1829d0cb619bc2e78a8b00a204942d8808280a30a5c48a8909001e01ec545833b024a0e1c041833f06820d8c0f98173030218fc3e783d50cbe1e1c33785f50b7a1dec4a180568057187c084845d0186030409d805b0f6e00ac08b800f13920c9414a89b100f63abc569876f0c7e18ec2e780b307820d042b480510cbe) (ReplayFast.packedGroup 6 0x339a042c08511a107d60c082cc83b7120c0d180f6838302f453341b38b020d440c98d0282fb18343088c60828b01c4249406b80d611e2095c12b02f9011e14c804681a30a54068413d853a087a095c61303c103de234812a819f0a7c07b4071819e01c2090c12100e1032e0658070819303240384127824e01c2095c46b00e1028e051807081ef0a8403840ab815601c2048c09100e1004e009812a8023004409540c785f234b2041c2f9027900e60768481018e139c5bc8075004616642c8856911ea23e446a88890106057401c40c781da14bc273846b08d2031c03840ed8b32008c03a85910ad223e40a0889f116606cc46a40d397621afa03ac29500e901de4218be100e101d627380750c36076c2ce859b060a3704272807f00ee009405580ed00e2085c1dd816f042206c42e9856680eb0a542cc8591060a37040fa40238b3a008c06980750059034e2cc800b123215a452c80d280eb139c233807510860702069c00b122d008e0058599028a008c48c85690439008e0058abd0046034c016891681a7002c23380d3093a245a011c0f7028a008a07bc5990b2205142ce8569027e002c4688919117e126407b87cc83832fcc038407588ce105c03a4145957a047c0e08d9903fe0514259841504d5070655e811f040206542ce859901fa07040388055028611bc13041c181fa381c20a84b70272049c033840b00e106de2458501027d065615181c081a7034c25e848e82fb11a426189ad0b42399c10282250831057e06a8e4a8283244c00588f4823b043c1b3880b135a1932087c651098a2a92086c2e3021e043455580d302bd02d60ca876e806b00b405a800b112a238431b8635000e24644868467052a06b4335815d115614ac2fb82f9007e241401a89f315da124207cc00b02ba22ac17c800712322434482802d08ce0a5418289f30d76238401f897101f1023e0058905187600b4003811d093a243448c8141061e0a544f98777011e1bea0a0c02d0112002c08e849d112a04a607888be823b0c2404485310c6d023e0da81b7049902260058935000f001c0164047861e2482003c4bb000e1adc631849d011e194c04489cf0b5e035c02340898976001c63186b7093a02240a484bb011e194c23384af085e16d411d8a3a811f001c35b849d0976119c63184af1586191c04783ef1cf60af4207861b00e205f4126408f8976022666c8a50802f050411c82c506dd001e00b8ac309761fb45288d01093a18a43168007008a02241ef808f0c8e2b6c09b836f04ce08e411a81290c2e07c4012408f897629441ee84670ca6023c4e7861b023a337419540898976384a00bc0170016243200bc0170292002c4894017802e12ec233800b117e02242468d0114a2047c66c8257120a084c16c88aa84270524109408980161274470800b002e12ec04485690ad6194c4828b0306ce0f7c023425787be273c588424f95ea26b42d78c9e81ff0bb4498835501fe1f320a9c5d30baa06c2045c45104ee317c3ce86e11716022a0a4c1530292199c5af805f12de01ca0a9c8fb0cce35fc01641498cce18cc185866705ce25fc333824f0c66054c6bf82eb0b2615a40a488f11afe30ec44f8d7f16b222cc6bf865106822b740c888c514a6251a058c0b100e1093e33386310c66054c2d589ad061612820efc8d1051222fa0eac30f0591054e333864d0c9e05140a984f500cd054e333814500ca130c219825d02a62b641b741498cce14ac2d181490c6619343278145046a019c21b8433163a077c12e41498b4614ac333864d0292138209ac29706ca362419e80a3026a0752126cdb117ee2652122c37b068a320a120c6891691030e32880c30c9d080e1b68202847f22cc00588be83d319ac31940e787b6146205bc02501ce02dc0f48070846f1934621864e83030a6414d807081a3034418182c880f706043294005838616644da899b000a051403d406f8b5e01ba0e0c2a500e103c629882ef0bc203bc0e4887b109220444bf830912322384022835502ba070448283f101e21c5c3e68bed074234a412386a10de22ad20e0cb8912fe14c4184863701de0114177823703e207b42fd827f03822c7424383df07ba019c03888fb023a294211bc91906aa069c31f87cd0dfa23ec09f818508ce264c15b88d101662de4115c509092503de470891308a20a9c5c583f107fa0f040d040c7833a145c23f817a812703dc07c8093018d08a62e585cd0361089630a85610886159210fc37f1af1086e0698145091d084e0f388e112261144189849d0c6e13c4482821309ae0fc41e083fd0e5627b458688fa84271adc47d4153805a131c0a9866111f5080e5d7864e82a727c40f340cd819a01c207eca9312c601c2076c30500fe06a403b829501da009203bc295060a009403b8153038e36c2050c07f052a28cc01280fd014239dc1ae80b707ba145a100c46d138507fe1078eec83fb145428981ab07be019a0f7c63b12310786237846d00e1074647888f31b7623d20b9c4a50929053603c8dce81b70c0476f89ad01f501d609f84ae80e70e2c0d840498a3a227a018c0750cc223ec00bc01703fa258a00bc0750cce01cc14b8365002e03ec0248031060a0b1c16480db0fca018c5d7833d13c2154c2a7820f0aaa0404038838100fa2de41db8459088d00c60a6801701f616641b282970062)) (q (ReplayFast.packedGroup 6 0x15605089cf0a35012e005804b117e015417580a7122e2fc4016849d05de2252053c00b00963a4a02ac01d11560bd448b404b85d6002c05486b5009606a400e88ab122e0bfc04d80a7112a015415d80b6809735041678055009502a600580a9122e007412f8489005902a60a1800b0c3a03a40d181ab0352019c455843b086e0bfc04d88950152144a074c14305d6002c07482c70c2e012c01189cf0b662434716891881d3002c02a804b09d213ac06480bf85fa2252053c2eb1739028605084bb0bbd0286285895900160ae4037801d115622fc48b82f50c461edc4d8800b097623bc1e0811708ed00be005802d0006028445f8919139218ec2b482c3014e13ac01740a7805a026c005866903c2029c2748127096221641f440a7942e0eac12e8a4d072902860058919005a29fc48b400391c2000c48c89171226028448280a70ad2370c27380bf117e03a402588fa81d3187c3de8b61035222ac62f89190b0a160c30f87bf0ec621ec408884900b902fe48b861f0f6e272409940a989d20322053c91700062792050c9170006244c5b68918800719b448b8003014213cc30f87b713da029c03c8e05136e23ea053c66d00063bac47d40a1920a05d447d405b83b608ac3b9404d81ae273a001c003122e22fc749866d1bc6077c02688ef19fa19b400188bf1bc6245c74981df009a23bc46886210f6e27bc02d8965120a043c5d38343056202cc4f680a701420f042438108814f123c248817907c5016e48680030cda22fc6f189171d26077c02688ef11a20d0c489805b120a31dc66183c10166028663188fa80b7361c47d404d839223441a189171226204442484730c461edc3de89ef16c2259c54482b1030a02e4026890500b6028448684fb167607e462e8434814316644cd86770c9a05fc523405b920a06142718165129a148c48689bd0b7a19dc3268923148d013646889170c461edc4f78c7b151227b4489887b102221240d9818b05b6010e4d8857f0da9000e3368003121a029c47d40038cda245c00189050e6223ea001c53d122613cc00188bf052e0d94101864f0ca210ec033823b02da08c43c7813517860cf41758eeb06f2188463b87e50f82010c186868b0665000e26c856b10f6204442482f10c4231dc49287b70f7a1f043c18b610d16016c00140438682093c02188ee80070bc431087b713de1ed426c831710f6204442487a70006026423082b111f623bc1a0804389761942001c2f118ee136431087b50f4e0ea43e0868b0f7e1d8c3de8b610f6e1e0c4f7856b124a062c0c985070cfa000c37586f50e4e0284054835318f2056c02183a104e20132050cc3f0842028202dc18b032613642b58317051a0aa405f80a9187e0f2421085c10cfa016c2a340bf862e056c1cd83a104e21c3a054c4d90d3a1a643758679074e0b74050c5470b8207ea035c26311a100d600a84ef04cd00ae0ca861a804f12e456685bd1045007600e88bf004e23ec182802d08ce02a440c8007006a14ac2d980a103fa06ac28482171aa5009e00e88bf03ce03a444a88fb08ce1e0407c401d915623840748895007e0bcc00e88ef022e02fc0ae806a803b03a444a8027000e052448c802b046a0072015c027000e05240748895021a00ac2b4801d923222ac17982a710f621240ae8355125e1f4c345801c821b009c00381491232243445580e9112a0bcc43d881110921b7c37189c90e3205741aa892f17a633243e285790af6091c4a8402b804e22ac074889511c204343bf8733000e14ac486803f07e2285420083ff0b7a11241e08605163a09b4015410d804e001c0a48919115603a444a82f3054e21ec424868b02ba0d5400eccc90f8a091c00e810c804f009c27382a71bc6398447d402791c222ac0748895120a06441268027123109360a48913143a096c3724027915624140c880e9112a238443d88111092009a086c3550e1e2fb2074c1e70616292424e8c3504ae004c13481490a5617dc48c824d1bc60a745f0810d1bfe03a42778edb044909a612b8c350cd614dc10088fa82af03540ab4263967222fa112cb79053a2f8407b820f04ce089413142678ac21594221841884c7140c131426591f2227c2be8aa284c70cdc1c0837f0361098618289f284bf0c3c5f840079c62001c47d40d38ada034a12dc7631691095e1858212818b27b44d880c509f9034e0698b4080270c440094141828213ec00585bf11e503f62338ce101f9093e0058a36801f003c5a0415782ae06ac4eb849105920f740c041578596055c1674061852a01820abc61702ae0602115c9ad06d608aa10bc4eb042d08ae26289ad139e06ac11582cd0c2e06041ee8518845726b40d584c5139e122c12b407b849e0a5c11589ad097619140d5807b059a095e28c824b042d08ae14b81db01f6273c2d680d7064608ac30d4253911202fc471424d893a0c2c61a86370cca14c45248013117e08d44828703115508d660286390016044210fc52504a614820a5c3031a4902966d1863e8027035424e80a502950046009814f0021004e74e814f002501762f1805d1ddd01061e8860d02d229b40c88193031631743478695084e11f420180bf008108765698477194e34da0cccbf500e101fe0cc8b6700fe085e274807081c3043c07089b48427127431b4201800e12ec2338a93019e1aaa0bec18b02fa) (q (ReplayFast.packedGroup 6 0x1c33288f5007222cc02e8157015e222202ec039116601b4003866511ea198402e889f00ea020c444407580da001c33288f50cc200e4459805d113e09dc47c80d311e6139c18880ed00ea38ac28c80d903461c0404585610b7205bc108408b8caa36c203ac06d000e198433280391166017447a889f04ee23e406988f301da139c73a855f0caa174c01981b080bb14bc18781a904be03d402281030e6e3504167818101ba145c11e83db00ea16da01cc03911aa0f0403680070cca23d433089c711f100e602e88e3054e01b400386650cc2023444480390116235201cc5bd0282139c0b78039044a2632045c06d000e199447a84510cc223e41aa8bb30ad215b447984e70a26022c297889e811b0a9c03680070cca23d433088f90902227c46a832f11e6139c0b780ed033e14640468b350ac21e6c0de405d80da001c33088f90cca23d43fc845d14421f343e787d10e8e2d843b1841f11aa34ac08d8cf50d7e161402e419f89ce03b411240f5835214bc18781ed03e209643f98a3a8177262446a406d80da001a057c083113d01b60cf814911f203d41a481ad1112057403688f30ff20e941e1889f116632cc35d871511aa29143e280af017609cc053807d02aa112c58f40f5810a2e3c07a41ad9902067e036814111ea196c1bc81ad111223541d2889f033e2dfa0d6c06d11e6050447a8985113e367446a406d93e2289c0d640498686227c0368048835b1de432b81ad0cb506fe5e483ec836f1b6405441ad835a174c0394157893a0c440ab41b38e6a01f20d6caef0719069e047878d0b1d068607b849282470194091419f96e2317a0cbc19b1ca5065614a814a806f0e0c01b89f682af03540ab86b501ed061e30c802282f70f7c0bd4073871201ca00bc0170a3105fe27484eb019105ee2d2851a82f308d431d4175922e2684482416d8b8616ea0b2c0cf033e06941818dff004905562bd857900f9012e0258916807b0d4c01e406b814e01f2021c15500d6010a020c06b02aa010202ec15500d601720b0c15500d608720a7c06b02aa3bba09fc06b048904ee03581551a6904d60aa806b032d04ce0aa8cba82530554119412182aa316a08dc06b02aa1a5a08cc15500d63a9a086c06b110104260aa835e813b0554035809c81fb01ac0e740f982aa0732078c1550be503a60aa8cd4819b01ac62e40c180d6055464540b782aa01ac64640b180d6055463440ad80d619e2054c06b02aa1a92053c15500d61a82050c06b02aa1a0204dc06b02aa1a6a034c06b02aa01a2047c1550d39014e0aa80528113055434c407f82aa253a03ec1550d2901be0aa855880d720c4005884880ab0c1430c811b004900ee1c38337040e0ce408c8865024213b40a7800b123a015403589ad11c6219430d861f0f6e26c422d8479016600ec16482e906021c0201dc03b0c3e1edc4d8847904a622ca035c11917c501561c383390232247432786610097002c47b403b85d20b8c1838700806323d40a488f6805f08ac24983df07ba2b6c0fa4027842e124a011c753033603da010ca4900250076349806f0b32144c41a842b1c5626b473d400783ce00bc0038021003a009c482852f0072139c28a8513033a069c1ee83df01ee019c066848f004623ea013c1e7004213cc01888fb004e119c70886b6806323ec0178913123215f426b81e70042009c233848d078213e43b8899d190d00be0f38149003a00840178313035900be00e8895025200742988021141500b6297807e8043079c24e8895003a00b445f830901e2244c00388fb004e03f4468802f123219ac01083a5120900be0f3849d005a23ec0138467040238440d0402d91f6079c0168149000e03843148031004e119c3018bf5052a2f840388ec50e1900b60f388fb004e00b4003866b08ce0a543798ce1042a186c03886bd0e1900b60f3849d11f6119c013801d061e011429882950142030401680fd042a186c03881d50e1a36546b4402d811e0072013c00b003a0c240138531005a04fc12b8895008a03c40df88be804f002c01189051226022401688e1097624642be8451005e185c0678417004d00be00589130046241400e802f005a12ec48c857d09721164044846719c204fc26b88e117c2012c01d89370b7a04ec5f28207024e01f46d080b08097002c00e8309005a12ec24481ac805f00b4005801d061212ec0f440238016015404d802f003a05ec025800709ce008c28984870059012e005804b003a0c2405088bf00d6084c0f340a1861201fc016406b912a007415380f102c1012e005801d061200b414e846704ae01fc3558895117e03c4003402f815201540058917013624640258003014e00bc09f81a70a36122c72988bf139a0d041a780a111a100be00589190c461edc4e4802f00d618fc0d48a60805f272400589190c7e0d0401740a98016012c02a8919122e18843db89c9000618fc1a080a9016e00be0178209030e328c1c080ac816f2f3448c40a98016015448c804b122e029c31087b7139218fc1a0809b027e02846f18295016d028604d80a7027e002c02a891900960a7405b80a1117d029e02a800b122e24640258b2a81432a0c48b4055813602844ac824b0982002c02a80a90356069c11682390c2e13a46f181270679026e005809b014e007205bc1ab036e146a054c959014214ca053c52f0135) (ReplayFast.packedGroup 6 0xe0c016c02d11e200cc47c88fb0cbe172447a857d013500ce0198cfd19c100ce037805f040a26b401a88b3005a23c400788f70c3e1f0434587bd12ce011c33188f509ae058c211865f041616f42a787e70ca60d04019850d111231240db406f801e23dc17582fb078a227a02fc0351166017c462802d11e2003c47b861f0f7a259c14c84d709de1fe45fa865f08b616f461e81d70fce0a440da806f0146060a02fc20f178500d6023866311ea00b447884d7001e23dc27781630ff202341788a43118a1ef43da87c10546281c43289670d1616f41a089fb0c361434078845b0069011e08e80e101b900b6277800f11ee23ec02388c5011a22cc14c81a3005a23e4061805900ee23d402f8514805b166401640c3801e23dc47c805900ee188c28c87bd07821cbc5ae88d4808f23ec27780150546281c10788651b3217540a981371b422af406183df0a32067402382e8805b00b40d18e7b07be19da072cbf5011a22ca065c58b07be14640d182c5034100fe01f8092810f0d9400788f706021c8c04381850b3e0742038c0cb00e20c5206ec8b3011a2312069c4650e0d030e7268266816b06cc20340af80b2020a052c58700fd028e0cd889e80b3003c47b805905f6227a02cc0a3014a23c40d4800f00b223da052c00f11ee029447180a30ff2187c3db87bf13da26c44e487631a5229642be85870c7e0bac1a08359072202bc02983d10e82363a057c47708fa02cc1598474814b028c14a800f11ee0bac30f87b713920bf459988888147003c47b82f11165026e0078a5911ed025619b833f06d20042046c08d012a028c3df876301360e3c62384d281370d0c046809511f60de405187c10d16003c47b82f107421344082865e812b0d0c00788f705e2028c3e0868b07360a243db89ef056204c41cc86f7063a2c1404a8243022a026c364408d91f6023447a40a3801e290c47b408d801e23dc17886210f6e32cc03988f881171c744714085918a1edc65988f911f601ce401896f00e5020e007862111ed01a60348d3e80ef15a455e89cb01ae348a03ac4d713f2087c0db405b87be016a036cae50d0501861c3838512de06c202ec1a900b329f43914055844e088c3b54049815a1ce2012cb670049011e0b881c6808b13a41d8851280730a645ba4035851a1e9a018c0070016003a016c4c3135a12ec102803480430d5c6d989ca8027003c30f88f6801f008447c803111e6004c47a802d11e2003c44f8007028231ac45986610a6e1bca018c01311ea003c003802111f21984016803101c204744598085009230d44444031800e008447c8661006219440618143007201844594039804223e400386610062194406181390c9e15a400988f5001e227c13b802d11e206441768039068627dc0424031802623d4007889f04ee001c01088f90cc200b44788341006215a42cf8adb1166064417680399a0a1c5c3ce8a5e8063004c0078007004223e4330802d006222cc5e7878108e20152018c007004223e43308237054e27c45d34021802623d4007889f04ee00b4478857d0ff218ec3e787d316c21a2c343875b089e00c4010888880630be40238d0709b60d5c03f825501f90086007889f005a23c400988f501fe22cc14a801311ea00b4478857d004218ec3e6876d001e227c07f88b30622277c0c28747059602cc0f24021801e227c01688f1002623d407f88b30042003c44f802d11e2004c47a80ff116609dc018857d111200e42de80450d7e2352023c1eb0c79011613b857d0f361e944e4868b155218f426d808506820de414b8a07066e2f8403b8071040e08340df403984ee323c3438bb5010a1e941a082970d162f8426d837906720cdc43280a3040e0fb2018c01311ea00b4478857d001e227c4798141006222cc6478687010a1e6c14b82608063004c0a088f5005a23c431c800f04c9004e007889f005a23c40a488f9002622cc018800f113e004c459802d11e2052447c80070cca172432c80390706021201cc2ed01c9004e01688f1029223e40038665001e227c46a8039010a004c444815d05f20d244e880a50f9a0de45858b550cb9004e01c8085001e292446a814911f200b4478801311c60f447584039825e001a018c1110e05003e01888e3008a016444488d5008e003c459800711ea2d243b3868b0ebe2c2c01688f116a600e42de814111f224fc08783791661011e5c4804580ba011447c8661000d011647a802d11e215f400788b3125e1f344e4876d16160f5c46a88f5005a23c43fc84d706b613fc5a9815b00fe053a007c06d001e1994003400f91ea00c447188d508a201b4187802d11e21fe426b83f1000e198447c857d001e190447985bd029e011431b80751112004c06a81e3008e1cdc1678d4101ee0a5c10d822e80eb15f40ae824106b609d44f689c909fe35ac1ac807e808b00b4478806d0062238c46a80070cc223e42be830f093a18a4444804502ba09041ad826d13da18940f8406d8062238c46a802d11e22b6447a84d7007223e407088f3028215ac49b4039805a23c447a800709ae15f456b8936806300b4478803911aa00c44598ad90be223d2018c02d11e223541e88031016a23e201cc03911ea017633288fa807300c447c802d11e215f425188d48063235430e8031005a17c4478402d91aa00e4459805d00da0c3c016406d80da)))) (q (q (ReplayFast.packedGroup 6 0xce018804a805f00c4337402d8b8e02843cb401b88ee11e405e813a800700c4001400b80160002003c007122d00661788d548027124c01783df0a2239ea008c07f1251003e078828d01a5000600d88f9015e1edc4e489d1000222cc00988f1003623e447d80af0f6e272400788c50706004400c863f0682038c4fb8c0100ae1f943fa80391755006646288fb07060004459801311e2006c47c80af0f6e272414a8019168a085c3fa863f0682293c5e4401191f60004459801b11f202bc3db89c915f60042011c2170a122ffa00dc0011166004c4788023118a00d456d803311f600f42d6803b001e23dc012888902ba0bf400d8622804f185411583df004d0096275817f1bfe0c0c012401b801e23dc3e0868b0f7e1d8c3de89670f6e272447d80011166004c4788023118a00d401e803309d6024427388f315b610741a087f907420e6c1238379100623d413a802d1636006c0744033800222cc00988f10046231401a8adb0b5a00ec1a088fb001e23dc01f888905fa057404187c10d160e6c5a2837903b6200c47a8033113e06a4687830106ba077201fc8fb000222cc00988f10046231401a803d15b616b401d805b06062d1423880ab0192009201ecadb0b5a00ec1a0800f11ee13a41ed8519030a06a4160889f05f618843de87c10dc61a2c03988f504ee34e45b581d28077185c0c082bb01cd00d614a88fb006a222400788f70396227c17d814b0606238c01bcafd059100d65a588f50066041c44f4033801e23dc17e86270f821a2c3de8b61001e23dc3fc89e318920de409f8bc716c5008e00088b3002623c447d800f11ee0a5c1b281c300f6198c47a89f700221f94444861f16ce36243de889f030a1b8c06381b5006d004614b8303070603444fb801105c5006e3f5815b11f20e6c1d084d306f2179c40188f48027004c00788f711c6187c3db89b102162e6c23b40159922363c00d839303b1004e00788f709e600044598019002623e402c8015004618843db89ed0066035401a83410692231414b82cd030a06bc4d38123157100d600788f70032004c47c8059139900ce00788f70032004c47c888914f6006400988f9001e23dc02c8023113e000423987f906b218843e0868b02ba00843df876313d229dc21284d30112014c3598741007e114a011c019002623e402c8473001e23dc00088b30ff2135c05787b70f7a1efc4e4896713d21d8c01188c5052e29dc535863b0c7e34a42c3834106b2022403e80530d661e443a080331112057404984d31b1e0fec10f85c713f500ce06a8e14804732e4057401589e6006400980150222026c47c4019804603da009c4d7001e23dc00088b300320bec17e889f111200ec4b580128033003c47b84f311f600044598b9511ea18843db87bf0f8227b44f487630d160a545a28033118a00d4180803b1112057401e82c71ca60d0400c87e1073500f600788f709e606140bb81a509fa07444d683c117c2051201dc15f01aa06140d284fd135a2ae201ac295001e23dc3fc889f006a22240af80d50606375a01ac15d13c6312409f84d280670a545ca836501c627dc01981011b1230cc01d80ea8067021c06d4019816603545608888800300cc47c800f11ee023446282f111f6006429e84df000200d447a86210b7e15ac2b787b70f7a23c43c18967163625340da803d0f52116c1c1829d05d2337430d809509d23a7468b808117563be201ec08d118a1fe4143828b051a0e0c174809503e615241d68049080d00d604680351189000600788f7011a231417887f900020a3401688f5006b0e0c401400189be003c47b808d118a0bc43fc803511ea18843d485bf00a200b43db87bd089e000404c878316c2330c3e581f906a602d201ac00f11ee2b9c045402d89be18842df80510f6e1ef4227878312ce1f2c2a18b1b129a0eb4203816b0091006604688c511f60e0c47d803311f223cc00c802d011a3004462401991f6003c47b808d118a00cc47c88f3008623d400c82f10c421ef45b0816d0f821a2c3fc8b03083a00d42de85eb023601a401e40358cbe23ea00cc03300322352016c08d118a054c14e803a8033003c47b82f10c461ef439788f311f223ec00c802d089610a46424019801e23dc17886230f821a2c3df8763007a056c1bc80191ab223d200cc5c9003100b600788f711e623e404688c511f61fe401a802d11ea010e2e4866300c21962016c2f10c461f0434587bd16c211440168043034d00d600788f705e2188c3e0868b0f7a2d8447988f9011a231447d87f911c6047433188f508a200d4021c2270442170c03440358c461ef45b0808f00fe1e340a781350b1d00ce59b80ae805b0f4426b861f0d0a1edc0c9818b008500ae2bc8b228047003c47b802311f2016431187b71392005430a81790c7618fc5108569068222cc01c81a3090a1462011c8fb0026008c47a87bd12ce005405d88f28047004c5ca8663116625740368084802b003c47b80150046188c52180471165005627780150056039446240238f821a2c47d802d004622cc04683831189008e019812b001e23dc47d802d06f226d45ca88f5004622244f187ef113e0d040cd80350ca5008e30c800f11ee008c44f8d390682052a023c619001e23dc17d82fd113e008c4444035923a191c592403391f2016400788f7006629e4462403391f6) (ReplayFast.packedGroup 6 0xda00ac007004e01645b4400f800e010c012819500fe032a006c007061a0062002c0130bc200a4006861f0f6e27b44d889c90f7a1b8c3df876301de241445580a100090036014800701aa006c14b8303032a203c1a0802700590016006881111de001469489cd0fd6003c03e86910e7e005427b8189019a28b2013c0070012009a016c2351aad00a600d80290c3e1edc4d8814c8053001c06a8187032a065c2c5807f0926020c1ec8080804f083c0ff84ef0b16165404c401f80ba001a00dc00b0035007611a8a588033009400c401b8026187c3db89c9179900666a480078016001c2878012800b00140f74017800a00ba009c0051231003e2c480a4801b161c591400180fe1654000400980e6261c0144005801600240018013001a006c0028de3003614b4096400589ce164c002801d17de016c7158e7b01b2003a006c0070006002400d853d0bc2004c31c881111de2414468861f0f6e1ef44f689b113de1cbc006804703be22fc00c8c7906860ac405c81190242307402088e0801b004c47780090006005c006801b11a20dec15389050c3e1efc3b187bd12ce1edc4f684d70a7a178431c801f00ee01b40338219005a27ec07c80a700621c7c39e804f02b616345368d8e803f164c00f80390b7a06d401f4017920a135c01a861e801b23bc482861f0f821a2c02a801b11a2005c15387b7136220442c9853d0bc218e4013803f036a00e401881b90376003201cc5931cf600ec00f805b012608a2013c2950072187c3e0868b0b7a017c00f807700da1924033802704920e7c0ae8895060605941634027854e009a01dc2950b2639ec00f805b04522b8c024403180ee01b47428027814e1abc31187b7136200ec05b807d1b6a10942d4401f9cf6018c0228615004d006e2c98029003601b402d800101e6016200dc13d053a2c0c0ff8339067a01641c082070362019c030807700a5003e03b8066801b003460e800e802f056c1a3839a801f007c090876a801b135c066810d0f121dac0b483d30b190026003890d09be014400d80030026045c00688d10012003c03740099022028445586230e3a1edc3de87b50f820a4414789b10f06259c3a7868b0ed2019424d8129031e02c41a28008801f01342d18a17020e2d9c04d86150c92012a006c0510006006c00b8047117e188c3db89ef136200f43de8967062e204400688ab0ed201a438e828b051a003c0608af306a21fbc09440178006168c01880fb014201dc03689c1002e019a037c1df008e1c72025c089009500362d1800d0a5a023402c4051802623ba00dc0070036187a01ac7b7002623bc48282eb022e01e4062401b921a1edc4f6801311de24144d884d91022045c383801b006a011c11f817d0aee058201ac8d1002623bc3db89b1000618e4153804d006a028417e80511129006e26c87b70e0e1ef44b38783136227b4148828f00ca2bcc10f80750252309400d406587e603c405681f70b8a1ce454b40358f6e27b448285750f821a2c3de89671362204401a80551ac6042403e8085014d0146186808710bd01365ac87bb01150116036808e807b3adc20f4039936a01dc0368adb154900d60348255006900c61b28106804f247401380651cf5009e48e8090802f06ac0c640138016001c00580310072009c00185a30026011c279806f00ae194c1a08ba70c421edc3de87c113de1bdc4b3868b11a2378c0ef8a89039214b40c28693002e020c48680670226021410c83210152059c6bb40318072009c00185a30026011c03780570ca60d0458183df092602cc565809f030a13a4275817b0a5a00c201cc013047d009e0058057004d00d6128803e804f009c009806f117e001c02881df11a20d0c01a8cac804f01bc013400180b60004014c09500e208a2013c007002622fc02386230f6e23843de896713de009c01c8341005202cc01e4029920a00a457c83f100e9009e0398082802f015c09b80828027009c0098adb0986035400b8057007b124c01ac34b0095009e0098adb06ca00d42618057011e015c013848e807301144ad8652804f015c02580890919004e037800b0ca6004c32881950072009a009c04d0025009e01a803c802f2b6c1b281db0b5a0f7c0138017092500f601e848f0766201a051cbe103320b32050c2fb115500e606b895b0071027e28c81851595026e296809e8133016c2b2409580e6017c369808081270544024405f80be13b42af40918abe016c033408f80b6012a029c0730001011601c865080870c0c0e24031819e00c465f400d8a5a02340068073010213a4022851300a610dc025400d8a5a020c021807700da011420d87e300ce10fc13f800c811b13ac5cc40238a5a06a450b80230a35022e03b806d00cd02265708c150105021e324874c810b137c6cb8d8c8027076c009402589d20092000c4b50001020e25880008103049c000407f8972000203dc4bd000101de260800080e7047c0004071824a0002037c4bb000101b625f800080c31054000405f882e000202dc411000101660f0800080af119c00040538a5a037a009c22b0025007e00f8132804b0604012401d89ce0072028ce93000d00ee4d5803a809712bc000404989660002023c2f1047d010e25b8000806300c4038403f806205d201ec03102e500ee0188808807300c4336403580621292008c011168d)) (q (ReplayFast.packedGroup 3 0x22ac48288951b9e27043f584d7084a1c741e580970139000600d8011001e015c0008009004a1774080802e8023002c008861f0f6e2724265863a8023008c002861f0f6e27b450085e111de1efc3b189c91362045c4828895017e07046948c1d0fb20042011ca59001608d426580570036001400780290002002401280670672006403d8146802f38cc0354005800a006c00b89f1000600160058004800f008c003402f8146001a016c107000d00a674d8006804f0c8c00340258b16001a00cc0d7000d003e14b8006801b06a400340058026001c00d8297000a003402185a5001e001c18180a100360a5c4778a7b0682) (q (ReplayFast.packedGroup 2 0x1da404288ab068200b2006c0a702aa2c8a003c8ef003600040038009000a204444a88ab121a18843de89670ed21f04345815d0056008400b4007801a14b4003817b0b66006401340098002005400d40018002002c0094001801600740018011000a056431087b713da28043de89670dc627244d8800111de) (ReplayFast.packedGroup 1 0x66002c0098003000a056400f80008007000c00480070c421edc4d889d90f821a2c3de89671392000448687eb001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2445069 : (runProg 6 (evenMask 217) (s2445069,get4 s2445069 0) p2445069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h43 h44 h46 h47 h48 h51 h52 h58 h59 h61 h64 h91 h100 h107 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u111 := (R u47 Z2382 47)
  have u45 := (R u48 (R u47 (R u43 Z2383 43) 47) 48)
  have u39 := (R u48 (R u47 (R u43 Z2387 43) 47) 48)
  have u63 := (R u48 (R u47 (R u43 Z2388 43) 47) 48)
  have u15 := (R u48 (R u47 (R u43 Z2389 43) 47) 48)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2445069 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3929,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1034,(R (R Z1824 u44 44) u52 52),Z2906⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4016,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1210 u96 96),Z2147,Z3328⟩,⟨⟨Z563,Z4150,Z563,Z563⟩,(R u91 Z1403 91),Z2568,Z3569⟩,⟨(R u65 Z837 65),(R u91 Z1572 91),Z2766,Z3801⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3947,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1073 6),(R u6 Z1912 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4041,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 (R u91 Z1258 91) 121),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3382⟩,⟨Z618,(R Z1453 u61 61),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3623⟩,⟨Z878,(R (R u32 Z1613 32) u64 64),Z2788,Z3830⟩⟩,⟨⟨⟨Z162,Z3973,Z162,Z162⟩,Z1110,(R u71 Z1994 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z440,(R Z4078 u100 100),Z440,Z440⟩,Z1306,Z2365,Z3439⟩,⟨(R u70 Z676 70),Z1481,(R Z2721 u61 61),Z3696⟩,⟨(R u91 Z926 91),Z1693,Z2810,Z3864⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3994,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R u57 Z2074 57),Z3291⟩,⟨⟨Z474,(R (R Z4112 u63 63) u100 100),Z474,Z474⟩,(R (R u91 Z1370 91) u123 123),(R u57 (R u51 Z2502 51) 57),Z3510⟩,⟨(R (R Z790 u96 96) u112 112),Z1512,(R Z2748 u125 125),Z3761⟩,⟨Z992,(R Z1741 u100 100),Z2859,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3933,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1041,(R (R (R Z1876 u5 5) u39 39) u45 45),Z2910⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4023 u45 45),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1223 57),Z2156,Z3337⟩,⟨⟨Z575,Z4159,Z575,Z575⟩,(R u91 Z1410 91),Z2577,Z3593⟩,⟨Z849,(R u91 Z1578 91),Z2771,Z3810⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3955 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1079,(R u6 Z1924 6),Z3095⟩,⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1274,Z2309,Z3388⟩,⟨(R Z627 u69 69),Z1459,(R (R u51 Z2620 51) u59 59),Z3652⟩,⟨Z886,(R u1 Z1649 1),Z2793,Z3835⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3977 u63 63),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1120 7),Z2011,Z3200⟩,⟨⟨Z450,Z4085,Z450,Z450⟩,(R Z1318 u122 122),(R Z2377 u112 112),Z3446⟩,⟨(R u71 Z714 71),(R u32 Z1485 32),(R Z2726 u61 61),Z3712⟩,⟨Z951,Z1699,Z2834,Z3874⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),Z4002,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39)⟩,(R u71 Z1156 71),(R u121 Z2098 121),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u91 Z506 91),Z4119,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u91 Z1374 91) u123 123),(R u121 Z2522 121),Z3521⟩,⟨(R u1 Z802 1),Z1517,Z2753,Z3775⟩,⟨Z999,(R Z1745 u100 100),(R (R Z2880 u52 52) u64 64),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3937 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z1886,(R u57 Z2928 57)⟩,⟨⟨Z368,Z4029,Z368,Z368⟩,(R u57 Z1235 57),(R Z2167 u122 122),Z3352⟩,⟨⟨Z579,Z4163,Z579,Z579⟩,Z1417,Z2586,Z3611⟩,⟨Z860,(R u32 Z1599 32),Z2780,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3961 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1093 70),(R u70 Z1944 70),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z417,Z4052,Z417,Z417⟩,(R Z1292 u58 58),(R (R Z2325 u111 111) u125 125),Z3413⟩,⟨(R u6 Z644 6),Z1466,Z2691,Z3658⟩,⟨Z895,(R u65 Z1673 65),Z2800,Z3841⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3982,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1127 7),(R u48 Z2028 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z459,(R Z4089 u63 63),Z459,Z459⟩,(R u91 Z1349 91),(R u48 (R u47 Z2444 47) 48),Z3491⟩,⟨(R u71 Z726 71),(R u32 Z1492 32),Z2732,Z3718⟩,⟨Z963,Z1707,Z2841,Z3878⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4008,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1172 32),(R Z2112 u107 107),Z3317⟩,⟨⟨Z529,(R Z4133 u45 45),Z529,Z529⟩,(R u32 Z1388 32),(R Z2537 u115 115),Z3545⟩,⟨(R u65 Z821 65),(R Z1529 u96 96),Z2757,Z3782⟩,⟨Z1003,(R u51 (R u43 Z1754 43) 51),Z2886,(R Z3915 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3942,Z35,Z35⟩,Z1057,(R Z1900 u69 69),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z377 1),Z4034,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u121 Z1251 121),(R u47 (R u43 Z2188 43) 47),Z3375⟩,⟨⟨Z609,(R Z4167 u63 63),Z609,Z609⟩,Z1433,(R Z2592 u122 122),Z3617⟩,⟨Z872,(R (R u32 Z1609 32) u64 64),Z2784,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),(R u70 Z1950 70),Z3158⟩,⟨⟨Z431,Z4059,Z431,Z431⟩,Z1296,Z2360,Z3427⟩,⟨(R u70 Z668 70),(R Z1477 u125 125),(R (R Z2697 u100 100) u115 115),Z3665⟩,⟨(R u51 Z905 51),(R u65 Z1682 65),Z2804,Z3860⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3988,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),(R (R Z2063 u100 100) u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z468,(R Z4108 u100 100),Z468,Z468⟩,(R u91 Z1359 91),(R u57 Z2493 57),Z3501⟩,⟨(R u32 Z751 32),(R u32 Z1497 32),Z2739,Z3756⟩,⟨(R Z977 u52 52),Z1724,(R Z2854 u115 115),Z3897⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4012,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1186,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3321⟩,⟨⟨(R Z553 u44 44),(R Z4138 u45 45),(R Z553 u44 44),(R Z553 u44 44)⟩,(R u32 Z1392 32),(R (R Z2562 u52 52) u58 58),Z3563⟩,⟨(R u65 Z830 65),Z1534,Z2761,Z3787⟩,⟨Z1022,Z1803,Z2899,(R Z3921 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1035,(R (R Z1825 u44 44) u52 52),Z2907⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4018,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1213 u96 96),Z2150,Z3331⟩,⟨⟨Z568,Z4151,Z568,Z568⟩,(R u91 Z1404 91),Z2570,Z3570⟩,⟨Z840,(R u91 Z1573 91),Z2767,Z3803⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3948,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1074 6),(R u6 Z1915 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4043,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1260 121),(R (R Z2272 u107 107) u112 112),Z3384⟩,⟨Z619,(R Z1454 u61 61),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3629⟩,⟨Z880,Z1640,Z2790,Z3831⟩⟩,⟨⟨⟨Z163,Z3974,Z163,Z163⟩,(R u7 Z1113 7),(R u71 Z2000 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z442,Z4079,Z442,Z442⟩,Z1307,Z2372,Z3441⟩,⟨(R u70 Z677 70),(R u32 Z1482 32),(R Z2722 u61 61),Z3707⟩,⟨(R u91 Z929 91),Z1695,(R u51 Z2813 51),Z3866⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3997 u45 45),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R u57 (R u43 Z2078 43) 57),Z3292⟩,⟨⟨(R u43 Z478 43),(R Z4114 u45 45),(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R u91 Z1371 91) u123 123),(R u57 (R u51 Z2503 51) 57),Z3512⟩,⟨Z792,Z1513,(R Z2750 u125 125),Z3762⟩,⟨Z993,(R Z1742 u100 100),Z2862,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,Z1879,Z2911⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4025,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1225 57),Z2161,Z3339⟩,⟨⟨Z576,Z4160,Z576,Z576⟩,(R u91 Z1411 91),Z2579,Z3596⟩,⟨Z854,(R u91 Z1579 91),Z2776,Z3811⟩⟩,⟨⟨⟨Z88,(R Z3956 u100 100),Z88,Z88⟩,(R u70 Z1086 70),(R u70 Z1938 70),Z3096⟩,⟨⟨(R u65 Z409 65),(R Z4047 u63 63),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1277,Z2311,Z3390⟩,⟨(R Z628 u69 69),Z1460,Z2684,Z3653⟩,⟨Z889,(R u1 Z1650 1),Z2794,Z3837⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3978 u63 63),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1122 7),(R u48 Z2022 48),Z3204⟩,⟨⟨Z451,Z4086,Z451,Z451⟩,(R Z1319 u122 122),(R Z2378 u112 112),Z3477⟩,⟨(R u71 Z717 71),Z1486,Z2727,Z3713⟩,⟨Z952,Z1701,Z2835,Z3875⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4005,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1158,(R u121 Z2100 121),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u91 Z512 91),Z4120,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1375,(R u121 Z2523 121),Z3524⟩,⟨(R u1 Z804 1),Z1525,Z2754,Z3776⟩,⟨Z1000,Z1746,(R (R Z2881 u52 52) u64 64),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3938 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),Z1889,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z370 1),Z4030,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1237 u27 27),(R Z2168 u122 122),Z3353⟩,⟨⟨Z580,(R Z4164 u63 63),Z580,Z580⟩,Z1421,(R Z2588 u122 122),Z3613⟩,⟨Z863,(R u32 Z1601 32),Z2781,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3962 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),(R u70 Z1946 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z421,(R Z4054 u45 45),Z421,Z421⟩,(R Z1293 u58 58),(R (R Z2326 u111 111) u125 125),Z3415⟩,⟨(R u6 Z650 6),Z1468,(R (R Z2694 u100 100) u115 115),Z3660⟩,⟨Z896,(R u65 Z1675 65),Z2801,Z3854⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3983,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),(R Z2034 u39 39),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z460,(R Z4102 u100 100),Z460,Z460⟩,(R u91 Z1353 91),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3496⟩,⟨(R u71 Z729 71),(R u32 Z1493 32),Z2733,Z3719⟩,⟨(R Z973 u52 52),Z1710,Z2846,Z3879⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4009,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1174 32),Z2117,Z3318⟩,⟨⟨Z532,(R Z4135 u45 45),Z532,Z532⟩,Z1389,Z2541,Z3546⟩,⟨(R u65 Z824 65),(R Z1530 u96 96),Z2758,Z3783⟩,⟨Z1004,(R u51 (R u43 Z1760 43) 51),Z2887,(R Z3916 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3944,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1063 6),(R Z1901 u69 69),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z382 1),(R Z4036 u100 100),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1252 121),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3376⟩,⟨Z610,Z1449,(R Z2593 u122 122),Z3618⟩,⟨Z873,(R (R u32 Z1610 32) u64 64),Z2785,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),(R u70 Z1951 70),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z433,Z4060,Z433,Z433⟩,Z1300,Z2361,Z3433⟩,⟨(R u70 Z670 70),(R Z1478 u125 125),(R (R Z2698 u100 100) u115 115),Z3670⟩,⟨(R u51 Z911 51),(R u65 Z1684 65),Z2805,Z3861⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3991 u100 100),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1144 71),Z2064,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z469,(R Z4109 u100 100),Z469,Z469⟩,(R u91 Z1360 91),(R u57 Z2496 57),Z3505⟩,⟨(R u48 (R u32 Z755 32) 48),Z1499,Z2742,Z3758⟩,⟨Z981,Z1725,(R Z2855 u115 115),Z3898⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4013 u63 63),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1193,(R (R Z2141 u44 44) u58 58),Z3323⟩,⟨⟨Z556,(R (R Z4139 u45 45) u63 63),Z556,Z556⟩,(R u32 Z1393 32),(R (R Z2563 u52 52) u58 58),Z3564⟩,⟨(R u65 Z832 65),(R u32 Z1536 32),Z2762,Z3789⟩,⟨(R Z1025 u5 5),Z1806,Z2900,(R Z3922 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,Z1852,Z2908⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4020 u100 100),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1214 u96 96),Z2152,Z3333⟩,⟨⟨Z569,(R Z4152 u63 63),Z569,Z569⟩,(R u91 Z1405 91),Z2571,Z3589⟩,⟨Z845,Z1575,Z2768,Z3805⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3951,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1076 6),(R u6 Z1918 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z402 65),Z4044,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1261 121),(R (R (R Z2274 u100 100) u107 107) u112 112),Z3385⟩,⟨Z622,Z1455,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3632⟩,⟨Z882,(R u1 Z1644 1),Z2791,Z3832⟩⟩,⟨⟨⟨Z164,Z3975,Z164,Z164⟩,(R u7 Z1116 7),(R u71 Z2003 71),Z3198⟩,⟨⟨Z443,(R Z4081 u45 45),Z443,Z443⟩,Z1312,Z2374,Z3443⟩,⟨(R u70 Z679 70),(R u32 Z1483 32),Z2723,Z3708⟩,⟨(R u91 Z935 91),Z1696,(R u51 Z2819 51),Z3868⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3998 u45 45),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R u57 (R u43 Z2080 43) 57),Z3295⟩,⟨⟨(R (R Z495 u15 15) u27 27),Z4116,(R (R Z495 u15 15) u27 27),(R (R Z495 u15 15) u27 27)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2505 57),Z3514⟩,⟨(R u1 Z795 1),Z1514,(R Z2751 u125 125),Z3763⟩,⟨Z995,(R Z1743 u100 100),Z2863,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1045,Z1880,(R u57 Z2926 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4027,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1226 57),(R Z2164 u122 122),Z3341⟩,⟨⟨Z577,(R Z4161 u63 63),Z577,Z577⟩,Z1415,Z2580,Z3602⟩,⟨Z856,(R Z1584 u96 96),Z2777,Z3816⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3957,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),(R u70 Z1940 70),Z3097⟩,⟨⟨(R u65 Z411 65),Z4049,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1283,Z2320,Z3410⟩,⟨Z633,Z1462,Z2686,Z3654⟩,⟨Z892,(R u1 Z1653 1),Z2796,Z3839⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3979,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1124 7),Z2023,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z454,Z4087,Z454,Z454⟩,(R Z1320 u122 122),(R Z2379 u112 112),Z3488⟩,⟨(R u71 Z720 71),Z1487,Z2729,Z3715⟩,⟨Z954,Z1704,Z2836,Z3876⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4006,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1163,(R u121 Z2107 121),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R Z522 u107 107),Z4121,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u32 Z1386 32),(R u121 Z2531 121),Z3531⟩,⟨(R u1 Z806 1),Z1526,Z2755,Z3778⟩,⟨Z1001,(R u43 Z1748 43),(R (R Z2884 u52 52) u64 64),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3940,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1054 u69 69),Z1892,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z373 1),(R Z4031 u63 63),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 (R u91 Z1246 91) 121),(R Z2169 u122 122),Z3372⟩,⟨⟨(R (R (R Z602 u5 5) u15 15) u45 45),Z4165,(R (R (R Z602 u5 5) u15 15) u45 45),(R (R (R Z602 u5 5) u15 15) u45 45)⟩,(R Z1427 u96 96),(R Z2589 u122 122),Z3615⟩,⟨Z866,(R u32 Z1604 32),Z2782,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),(R u70 Z1947 70),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z424,Z4056,Z424,Z424⟩,(R Z1294 u58 58),(R Z2327 u125 125),Z3424⟩,⟨(R u70 Z664 70),Z1471,(R Z2695 u115 115),Z3661⟩,⟨Z898,(R u65 Z1676 65),Z2802,Z3858⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3984,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),Z2040,Z3246⟩,⟨⟨Z463,(R (R Z4104 u45 45) u100 100),Z463,Z463⟩,(R u91 Z1354 91),Z2488,Z3498⟩,⟨(R Z735 u111 111),(R u32 Z1494 32),Z2736,Z3721⟩,⟨(R Z975 u52 52),Z1715,Z2847,Z3881⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4010,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1178 32),Z2126,Z3319⟩,⟨⟨(R Z550 u44 44),(R Z4136 u45 45),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1390,Z2548,Z3550⟩,⟨(R u65 Z826 65),(R Z1531 u96 96),Z2759,Z3784⟩,⟨Z1013,(R (R (R Z1796 u100 100) u107 107) u115 115),Z2890,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3945,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1065 6),Z1905,Z3052⟩,⟨⟨(R u1 Z386 1),Z4037,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 (R u91 Z1255 91) 121),Z2265,Z3378⟩,⟨Z613,(R Z1450 u61 61),(R u51 Z2607 51),Z3619⟩,⟨Z875,(R (R u32 Z1611 32) u64 64),Z2786,Z3828⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,(R u70 Z1103 70),Z1952,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z434,Z4061,Z434,Z434⟩,Z1301,Z2362,Z3434⟩,⟨(R u70 Z673 70),(R Z1479 u125 125),Z2700,Z3689⟩,⟨(R Z919 u27 27),(R u65 Z1685 65),Z2806,Z3862⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3992 u100 100),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),(R u57 (R u43 Z2067 43) 57),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z472,(R Z4110 u100 100),Z472,Z472⟩,(R u91 Z1362 91),(R u57 Z2497 57),Z3506⟩,⟨(R u48 (R u32 Z758 32) 48),Z1500,Z2745,Z3759⟩,⟨Z986,Z1727,(R Z2857 u115 115),Z3900⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4014 u63 63),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1196,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3325⟩,⟨⟨Z557,Z4148,Z557,Z557⟩,(R u32 Z1394 32),(R (R Z2565 u52 52) u58 58),Z3566⟩,⟨(R u65 Z834 65),(R (R (R Z1560 u15 15) u27 27) u63 63),Z2764,Z3791⟩,⟨(R Z1027 u5 5),(R (R Z1820 u44 44) u52 52),Z2902,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3932,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1039,(R (R (R Z1874 u5 5) u39 39) u45 45),Z2909⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4021,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1216,Z2154,Z3335⟩,⟨⟨Z574,Z4158,Z574,Z574⟩,(R u91 Z1409 91),Z2573,Z3591⟩,⟨Z847,Z1576,Z2770,Z3806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3952,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1077 6),(R u6 Z1921 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z403 65),Z4045,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1269,Z2307,Z3386⟩,⟨Z625,Z1457,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3641⟩,⟨Z884,(R u1 Z1647 1),Z2792,Z3833⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3976,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1118 7),(R Z2005 u111 111),Z3199⟩,⟨⟨Z446,Z4083,Z446,Z446⟩,(R Z1317 u122 122),(R Z2376 u112 112),Z3445⟩,⟨Z682,(R u32 Z1484 32),(R Z2725 u61 61),Z3710⟩,⟨(R Z947 u115 115),Z1698,(R (R Z2830 u39 39) u63 63),Z3873⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4001,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R u121 Z2096 121),Z3301⟩,⟨⟨(R u91 Z503 91),Z4118,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2519 121),Z3519⟩,⟨(R u1 Z798 1),Z1516,(R Z2752 u125 125),Z3764⟩,⟨Z998,Z1744,Z2875,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3936,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1048,Z1883,(R u57 Z2927 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4028,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),(R Z2166 u122 122),Z3351⟩,⟨⟨Z578,Z4162,Z578,Z578⟩,Z1416,Z2583,Z3610⟩,⟨Z858,(R u32 Z1595 32),Z2778,Z3817⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1091 70),(R u70 Z1941 70),Z3098⟩,⟨⟨(R u65 Z412 65),(R Z4051 u100 100),(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1291 u58 58),(R (R Z2323 u111 111) u125 125),Z3412⟩,⟨(R u6 Z638 6),Z1465,Z2688,Z3656⟩,⟨Z894,Z1661,Z2797,Z3840⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3980,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1126 7),(R u48 Z2025 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z457,Z4088,Z457,Z457⟩,(R Z1321 u122 122),(R Z2381 u112 112),Z3489⟩,⟨(R u71 Z723 71),Z1488,Z2730,Z3716⟩,⟨Z957,Z1705,Z2840,Z3877⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4007,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1168 32),(R u121 Z2109 121),(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z527,(R Z4122 u63 63),Z527,Z527⟩,(R u32 Z1387 32),(R u121 Z2532 121),Z3534⟩,⟨Z814,(R Z1528 u96 96),Z2756,Z3780⟩,⟨Z1002,(R u51 Z1749 51),(R (R Z2885 u52 52) u64 64),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1056 u69 69),Z1895,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z376 1),Z4032,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1249 121),(R u47 (R u43 Z2181 43) 47),Z3373⟩,⟨⟨(R (R (R Z604 u5 5) u15 15) u45 45),(R Z4166 u63 63),(R (R (R Z604 u5 5) u15 15) u45 45),(R (R (R Z604 u5 5) u15 15) u45 45)⟩,Z1428,(R Z2591 u122 122),Z3616⟩,⟨Z868,(R u32 Z1608 32),Z2783,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1099 70),(R u70 Z1949 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z427,Z4058,Z427,Z427⟩,(R Z1295 u58 58),(R (R Z2328 u111 111) u125 125),Z3425⟩,⟨(R u70 Z667 70),(R Z1476 u125 125),(R (R Z2696 u100 100) u115 115),Z3663⟩,⟨(R u51 Z902 51),(R u65 Z1681 65),Z2803,Z3859⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3987,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),(R (R Z2059 u100 100) u112 112),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z466,(R Z4106 u100 100),Z466,Z466⟩,(R u91 Z1356 91),(R u57 (R u51 Z2490 51) 57),Z3500⟩,⟨Z739,(R u32 Z1496 32),Z2738,Z3722⟩,⟨(R Z976 u52 52),Z1716,(R Z2853 u115 115),Z3896⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4011,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1181 32),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3320⟩,⟨⟨(R Z552 u44 44),(R Z4137 u45 45),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1391,Z2560,Z3559⟩,⟨(R u65 Z828 65),(R Z1533 u96 96),Z2760,Z3786⟩,⟨Z1019,(R (R (R Z1797 u100 100) u107 107) u115 115),Z2896,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3946,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),(R u6 Z1909 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z391,(R Z4039 u45 45),Z391,Z391⟩,(R u121 (R u91 Z1257 91) 121),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3380⟩,⟨Z616,(R Z1451 u61 61),(R u51 Z2613 51),Z3620⟩,⟨Z876,(R (R u32 Z1612 32) u64 64),Z2787,Z3829⟩⟩,⟨⟨⟨Z161,Z3972,Z161,Z161⟩,Z1105,(R u71 Z1988 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z437,(R Z4062 u63 63),Z437,Z437⟩,Z1303,Z2363,Z3437⟩,⟨(R u70 Z674 70),(R Z1480 u125 125),Z2704,Z3690⟩,⟨Z925,Z1687,(R u51 Z2807 51),Z3863⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3993,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1148 71),(R u57 Z2072 57),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z473,(R Z4111 u100 100),Z473,Z473⟩,(R u91 Z1365 91),(R u57 (R u51 Z2499 51) 57),Z3509⟩,⟨(R (R Z789 u96 96) u112 112),Z1506,(R Z2747 u125 125),Z3760⟩,⟨Z988,Z1736,(R Z2858 u115 115),Z3901⟩⟩,⟨⟨⟨Z315,Z4015,Z315,Z315⟩,Z1202,Z2145,Z3327⟩,⟨⟨Z560,Z4149,Z560,Z560⟩,Z1395,(R (R Z2567 u52 52) u58 58),Z3568⟩,⟨(R u65 Z835 65),(R u91 Z1571 91),Z2765,Z3792⟩,⟨Z1032,(R (R Z1823 u44 44) u52 52),Z2903,Z3926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2445069 ok2445069)
