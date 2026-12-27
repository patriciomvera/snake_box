import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178765) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 139648178307096) (lf 125906229469349) (lf 125906229469349)) (lf 13624713411) (lf 15369789603)) (node (node (lf 1695889) (lf 3440961) (lf 1695889) (lf 1695889)) (lf 129204361715875) (lf 119311039013061) (lf 66527500738601)) (node (node (lf 1253401) (lf 3342701) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 14966972615) (lf 69826438324327)) (node (node (lf 2080595991) (lf 16643981317) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 1794139) (lf 17114783975))) (node (node (node (lf 73733) (lf 3408153) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 126455917625396) (lf 96218610196643) (lf 96218610196643)) (lf 97926090784102505085681668) (lf 13134568226422340206628)) (node (node (lf 1712273) (lf 3539273) (lf 1712273) (lf 1712273)) (lf 4094009381) (lf 12175256455500821782594) (lf 15638241449)) (node (node (lf 101715631349897) (lf 3408249) (lf 101715631349897) (lf 101715631349897)) (lf 1387141674136125460) (lf 6107603027) (lf 17114718415)) (node (node (lf 8191210140627843104918) (lf 13422878792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 499741) (lf 745501) (lf 136904835801273))) (node (node (node (lf 1630343) (lf 3375401) (lf 1630343) (lf 1630343)) (node (lf 10920940892388331929636) (lf 128656283091016) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8412670172895966150788) (lf 1892455)) (node (node (lf 46732801122323) (lf 3473751) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 5167996997) (lf 13355929156955920744490)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 3422871575) (lf 5704933397) (lf 16040927409)) (node (node (lf 2886000675) (lf 10201735192) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 17114587343) (lf 141304358953151))) (node (node (node (lf 9887797121271134814212) (lf 3473717) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123428) (lf 136354743648356) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1035937878814244998) (lf 131407143297191)) (node (node (lf 6641530511650192507012) (lf 3506533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 5436465223) (lf 7315742821)) (node (node (lf 270365) (lf 12080021509) (lf 270365) (lf 270365)) (lf 94902964506261946789871642) (lf 188022797254726) (lf 1153052362329948336)) (node (node (lf 29140078338083) (lf 15704342545) (lf 29140078338083) (lf 29140078338083)) (lf 4228259873) (lf 140752388227232) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526037914533249156) (lf 116559507521576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14161600707) (lf 15772442819)) (node (node (lf 1433759) (lf 3359043) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 128106595131529) (lf 15638257893)) (node (node (lf 10330320810210796666888) (lf 3285391) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840803) (lf 1712209) (lf 69826438324271)) (node (node (lf 6375596055) (lf 139271) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 12765570287405265141786) (lf 25233924200))) (node (node (node (lf 1122437) (lf 3162395) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 109963645616186) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111478853827) (lf 128108474425541)) (node (node (lf 1812127763) (lf 3178833) (lf 1812127763) (lf 1812127763)) (lf 11611234469) (lf 129206509478091) (lf 16712016073)) (node (node (lf 7969822186296669536392) (lf 3506553) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973740197) (lf 680003) (lf 131407411994799)) (node (node (lf 2214830105) (lf 14630838362) (lf 2214830105) (lf 2214830105)) (lf 103916399665309) (lf 1826911) (lf 1121531562716496056))) (node (node (node (lf 79791760533807327459983364) (lf 3522857) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318121824421) (lf 125358553464916) (lf 97318121824421) (lf 97318121824421)) (lf 56629748359235) (lf 56631493189671)) (node (node (lf 83417800140907063963435012) (lf 3195229) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243499) (lf 663629) (lf 130307900137643)) (node (node (lf 102815008776339) (lf 57349) (lf 102815008776339) (lf 102815008776339)) (lf 170427658059798) (lf 119311307530389) (lf 15906709713)) (node (node (lf 11208532131) (lf 12080783412) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 1144036915530023070) (lf 140204310257855))) (node (node (node (lf 1417373) (lf 3408183) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 139653412798566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 40136939708425) (lf 8781695141208057757862)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 6375989323) (lf 7315693645)) (node (node (lf 10805813403) (lf 13422362629) (lf 10805813403) (lf 10805813403)) (lf 11584825526706189451290) (lf 1540282755110715414) (lf 811059)) (node (node (lf 55528894308389) (lf 17046683665) (lf 55528894308389) (lf 55528894308389)) (lf 175926021685280) (lf 6913040483) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 128654135607336) (lf 2751782947) (lf 2751782947)) (lf 1613893) (lf 59930430972003)) (node (node (lf 1187857) (lf 3195205) (lf 1187857) (lf 1187857)) (lf 1417261) (lf 8560226109437932765320) (lf 16712016103)) (node (node (lf 1261025489527685128) (lf 3359091) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148170899) (lf 14027448521) (lf 13503584176538449985582)) (node (node (lf 12819112095) (lf 10201653272) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 120410684874907) (lf 141303956300009))) (node (node (node (lf 1105927) (lf 3211553) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 126456320278586) (lf 1384489) (lf 1384489)) (lf 125908377182403) (lf 130307766132901)) (node (node (lf 14161191059) (lf 3391829) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 120410416439491) (lf 9150634525732254580904)) (node (node (lf 32437673631771) (lf 3375485) (lf 32437673631771) (lf 32437673631771)) (lf 103915996881045) (lf 14698586323) (lf 140203773452463)) (node (node (lf 10805829785) (lf 15436144742) (lf 10805829785) (lf 10805829785)) (lf 103915929829532) (lf 69825364451407) (lf 2089087))) (node (node (node (lf 7379382255801213173892) (lf 3309867) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 139652204838996) (lf 97318121824393) (lf 97318121824393)) (lf 6912794691) (lf 13208337187768711561254)) (node (node (lf 117108257235091) (lf 3244383) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 14027432139) (lf 129207851638955)) (node (node (lf 837756402579759250) (lf 139269) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 972894631594852500) (lf 15906513073)) (node (node (lf 11476983971) (lf 14227767313) (lf 11476983971) (lf 11476983971)) (lf 8523341855) (lf 17248805073) (lf 1153061708849987774))) (node (node (node (lf 253969) (lf 3522871) (lf 253969) (lf 253969)) (lf 10994520702001000833058) (lf 12101532526851584983048) (lf 1908841)) (node (node (lf 2080579607) (lf 3342697) (lf 2080579607) (lf 2080579607)) (lf 11879702701) (lf 7449862223) (lf 15906726093)) (node (node (lf 12684894365) (lf 14630469637) (lf 12684894365) (lf 12684894365)) (lf 103916399648939) (lf 136903762026697) (lf 2023635)) (node (node (lf 95119098552483) (lf 102264782405656) (lf 95119098552483) (lf 95119098552483)) (lf 1597507) (lf 7181492323) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 109963242962996) (lf 6912548903) (lf 6912548903)) (lf 46734412161093) (lf 59930430971941)) (node (node (lf 663569) (lf 3375433) (lf 663569) (lf 663569)) (lf 7315234859) (lf 1663051) (lf 136904835915945)) (node (node (lf 101715631349909) (lf 3506547) (lf 101715631349909) (lf 101715631349909)) (lf 1482805) (lf 1712333) (lf 16040943791)) (node (node (lf 14966579355) (lf 12080701492) (lf 14966579355) (lf 14966579355)) (lf 4094074925) (lf 120410617757850) (lf 136905775325369))) (node (node (node (lf 581639) (lf 3227941) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (lf 125908377247941) (lf 1062977070778040484)) (node (node (lf 7748434236364146507923) (lf 3539285) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 10404224882845128286226) (lf 3473789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 14698569875) (lf 16040960209)) (node (node (lf 2617548835) (lf 16644104312) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 12913288357382577569822) (lf 210015244501054))) (node (node (node (lf 630801) (lf 3309873) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 136354072559706) (lf 128104984289445) (lf 128104984289445)) (lf 127007083520195) (lf 135805726957799)) (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 4093878299) (lf 10200743941) (lf 4093878299) (lf 4093878299)) (lf 136351858458792) (lf 118761551593620) (lf 17248690353)) (node (node (lf 8338730055520019054755) (lf 15301640209) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139650796044462) (lf 17248755873) (lf 17249067257))) (node (node (node (lf 647199) (lf 3522875) (lf 647199) (lf 647199)) (lf 102815948431523) (lf 119310502125765) (lf 66527500755017)) (node (node (lf 87421443301523) (lf 3457387) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 16040730831) (lf 15906676941)) (node (node (lf 2214846491) (lf 15435874309) (lf 2214846491) (lf 2214846491)) (lf 105015911276699) (lf 14564270233) (lf 1728691)) (node (node (lf 125905692565667) (lf 125354526933016) (lf 125905692565667) (lf 125905692565667)) (lf 6644342851) (lf 7181459491) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 3195149) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 98967321215016) (lf 125906229502117) (lf 125906229502117)) (lf 14161584323) (lf 15772475619)) (node (node (lf 1302663) (lf 3473729) (lf 1302663) (lf 1302663)) (lf 129205167055019) (lf 128107132035269) (lf 57731139051561)) (node (node (lf 18143619768341) (lf 3162479) (lf 18143619768341) (lf 18143619768341)) (lf 483379) (lf 16040714439) (lf 61030076833871)) (node (node (lf 4228112411) (lf 16644087928) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 6376087627) (lf 139654621749478))) (node (node (node (lf 172037) (lf 3473689) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 128654940913716) (lf 127004935774371) (lf 127004935774371)) (lf 97926681079912863791333380) (lf 13134550210374361710628)) (node (node (lf 1204243) (lf 3162443) (lf 1204243) (lf 1204243)) (lf 7315234853) (lf 12175328513094859710530) (lf 136904835899593)) (node (node (lf 6789122479188201341064) (lf 3424633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387137825643986964) (lf 5704933443) (lf 17114718383)) (node (node (lf 1318945) (lf 14227767303) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 696397) (lf 1153058410315186392))) (node (node (node (lf 1122313) (lf 3408169) (lf 1122313) (lf 1122313)) (node (lf 10920940888539839889416) (lf 136352864600136) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 8412670172896167501956) (lf 61029942616103)) (node (node (lf 29139004497941) (lf 3490135) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 630859) (lf 13355938164155175485482)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 4228177943) (lf 46734814781461) (lf 17248936145)) (node (node (lf 3422871587) (lf 11274616849) (lf 3422871587) (lf 3422871587)) (lf 8523341855) (lf 17114587295) (lf 141304358887647))) (node (node (node (lf 1286277) (lf 3506485) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 139653278580836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1035941177416278150) (lf 135805189808295)) (node (node (lf 7822122132367603810436) (lf 3539301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452263) (lf 6376005711) (lf 59930565189677)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051498) (lf 188022797254678) (lf 1153052362061512880)) (node (node (lf 55528894275619) (lf 15704662122) (lf 55528894275619) (lf 55528894275619)) (lf 4094042145) (lf 1153043564894748832) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 119858042454056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14161633475) (lf 15772442787)) (node (node (lf 1695903) (lf 3391811) (lf 1695903) (lf 1695903)) (lf 1053944579064430763) (lf 128107668971721) (lf 136904835916005)) (node (node (lf 10330320810210796666888) (lf 3309935) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3959840787) (lf 1513254010252525584) (lf 69826438291535)) (node (node (lf 6375858207) (lf 1187847) (lf 6375858207) (lf 6375858207)) (lf 4094124085) (lf 122610245066955) (lf 3080313))) (node (node (node (lf 1220741) (lf 3195163) (lf 1220741) (lf 1220741)) (node (lf 1035920284480454790) (lf 116560715481146) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125907571876035) (lf 130307497681093)) (node (node (lf 3422740499) (lf 3211601) (lf 3422740499) (lf 3422740499)) (lf 12684992683) (lf 120410282221763) (lf 16712016041)) (node (node (lf 7969822190145161576584) (lf 3539321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447589) (lf 679955) (lf 140203773485263)) (node (node (lf 10625473221738958618640) (lf 15301640199) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916332548268) (lf 6376087631) (lf 1153058409375531192))) (node (node (node (lf 79791760605864921497911300) (lf 3162411) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 126458065109076) (lf 101716168335525) (lf 101716168335525)) (lf 5302198343) (lf 61029808136231)) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468971) (lf 630853) (lf 131407411962059)) (node (node (lf 120407194820755) (lf 1105925) (lf 120407194820755) (lf 120407194820755)) (lf 170428463366166) (lf 117112149942421) (lf 15906709681)) (node (node (lf 11476967587) (lf 12482723857) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 14967054545) (lf 140203773386943))) (node (node (node (lf 1679517) (lf 3424567) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 136355146301546) (lf 1400875) (lf 1400875)) (lf 12101532530700077023300) (lf 9076843046387410583718)) (node (node (lf 1677910035) (lf 3457383) (lf 1677910035) (lf 1677910035)) (lf 3288719401) (lf 7449731147) (lf 7315693613)) (node (node (lf 10537361557) (lf 13422862408) (lf 10537361557) (lf 10537361557)) (lf 11584834533905444192282) (lf 14564368585) (lf 679987)) (node (node (lf 55528894341157) (lf 17046839422) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969645944864) (lf 7181475939) (lf 3326211)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 136350717116456) (lf 56627600613411) (lf 56627600613411)) (lf 46734143692867) (lf 57731139264549)) (node (node (lf 139273) (lf 3227973) (lf 139273) (lf 139273)) (lf 3288703019) (lf 8560262138234951729288) (lf 15638257865)) (node (node (lf 1261025489527668744) (lf 3391859) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550824099) (lf 1712335) (lf 16040943847)) (node (node (lf 14966595743) (lf 11274616839) (lf 14966595743) (lf 14966595743)) (lf 4094124085) (lf 122060489244874) (lf 141303956299961))) (node (node (node (lf 73735) (lf 3244321) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 128655343566906) (lf 26940786663461) (lf 26940786663461)) (lf 117111747322053) (lf 128108474179749)) (node (node (lf 10403111059) (lf 3424597) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 129206509461699) (lf 1925227)) (node (node (lf 50031738724379) (lf 3391869) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 14295916739) (lf 9372022478413690945710)) (node (node (lf 10805813401) (lf 15704342535) (lf 10805813401) (lf 10805813401)) (lf 1564735) (lf 69825364451359) (lf 69826438225983))) (node (node (node (lf 7379454313395251101828) (lf 3178801) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335497) (lf 125358956118106) (lf 101716168335497) (lf 101716168335497)) (lf 6912860231) (lf 13208364209916567142438)) (node (node (lf 99516339626131) (lf 3318163) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 13758980293) (lf 1071986469458690250)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 118761551708308) (lf 17248886993)) (node (node (lf 12013854883) (lf 14228267092) (lf 12013854883) (lf 12013854883)) (lf 140200551866543) (lf 14966988961) (lf 1153061708313116862))) (node (node (node (lf 385041) (lf 3359035) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 12101532530700077023240) (lf 66527500755045)) (node (node (lf 204823) (lf 3359083) (lf 204823) (lf 204823)) (lf 11879702697) (lf 14027448523) (lf 15906726061)) (node (node (lf 12684861589) (lf 14630821978) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 119311307448473) (lf 2023603)) (node (node (lf 99517145063587) (lf 109961363914776) (lf 99517145063587) (lf 99517145063587)) (lf 4765294659) (lf 6913024067) (lf 3482023)))) (node (node (node (node (lf 1597603) (lf 3227925) (lf 1597603) (lf 1597603)) (node (lf 6912532515) (lf 116560312827956) (lf 6912532515) (lf 6912532515)) (lf 55530505183301) (lf 57731139018789)) (node (node (lf 1187977) (lf 3408201) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 58829979623499) (lf 128108608430249)) (node (node (lf 119307817394325) (lf 3539315) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834789) (lf 1712329) (lf 17114718439)) (node (node (lf 12819095703) (lf 12482723847) (lf 12819095703) (lf 12819095703)) (lf 4094074909) (lf 999919527894007962) (lf 141303956185305))) (node (node (node (lf 1122439) (lf 3309861) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 119860189937736) (lf 26940786647049) (lf 26940786647049)) (lf 7822338331541218279556) (lf 1044961022799544484)) (node (node (lf 1220629) (lf 3359063) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 10404368998033204142098) (lf 3539325) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 981901281160872082) (lf 16040960177)) (node (node (lf 2885984291) (lf 17046683655) (lf 2885984291) (lf 2885984291)) (lf 516143) (lf 14967070927) (lf 1720444884026638398))) (node (node (node (lf 368669) (lf 3375413) (lf 368669) (lf 368669)) (node (lf 101716705222793) (lf 139652607492186) (lf 101716705222793) (lf 101716705222793)) (lf 127007486189767) (lf 135805324288167)) (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 15906480325) (lf 1062978719843958954)) (node (node (lf 237595) (lf 10201636888) (lf 237595) (lf 237595)) (lf 136351858458776) (lf 6376022039) (lf 1153052362330144976)) (node (node (lf 1351717) (lf 15302008932) (lf 1351717) (lf 1351717)) (lf 139650796044446) (lf 140752388292816) (lf 2105599))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204227498147) (lf 128106595147973) (lf 66527500754985)) (node (node (lf 83573018345606) (lf 3178861) (lf 83573018345606) (lf 83573018345606)) (lf 434227) (lf 13893198023) (lf 15906676909)) (node (node (lf 2214846487) (lf 15436128358) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 16711884953) (lf 135255098540210)) (node (node (lf 125906229436579) (lf 126454038577176) (lf 125906229436579) (lf 125906229436579)) (lf 5033746499) (lf 15504023779) (lf 3178761))))) (node (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 102265856147496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15235326147) (lf 15504007363)) (node (node (lf 1433735) (lf 3522881) (lf 1433735) (lf 1433735)) (lf 129205167022243) (lf 128107668906181) (lf 66527500509225)) (node (node (lf 18143619768329) (lf 3211631) (lf 18143619768329) (lf 18143619768329)) (lf 417827) (lf 16040845519) (lf 61030076833839)) (node (node (lf 6375596059) (lf 17046683653) (lf 6375596059) (lf 6375596059)) (lf 846779546229620890) (lf 6107586587) (lf 2039929))) (node (node (node (lf 303109) (lf 3490073) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 136351522422836) (lf 127005338443943) (lf 127005338443943)) (lf 97926681115943859833552900) (lf 13134568224772871192612)) (node (node (lf 1543675923) (lf 3195211) (lf 1543675923) (lf 1543675923)) (lf 7315365933) (lf 12175328519692063703115) (lf 136904835899561)) (node (node (lf 7969714099905612644488) (lf 3449251) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11363464594523139899412) (lf 5704933395) (lf 140203773485287)) (node (node (lf 2214846493) (lf 14228185172) (lf 2214846493) (lf 2214846493)) (lf 4094074909) (lf 696349) (lf 1153058410315186360))) (node (node (node (lf 40134926082057) (lf 3424553) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940892388331929608) (lf 139651399532616) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1630279) (lf 57731273252903)) (node (node (lf 46732801155093) (lf 3539287) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 7315497035) (lf 131407546245323)) (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 170428463464486) (lf 5704818709) (lf 17248936113)) (node (node (lf 3422904355) (lf 11275477032) (lf 3422904355) (lf 3422904355)) (lf 4228341807) (lf 140202699612367) (lf 141304358756543))) (node (node (node (lf 1417349) (lf 3522869) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 128658296356966) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1035941177349128326) (lf 9076870068535266394310)) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040583343) (lf 7449747535) (lf 7315742797)) (node (node (lf 237589) (lf 12482723845) (lf 237589) (lf 237589)) (lf 11584834534455804051482) (lf 188021991850006) (lf 1153051262549885104)) (node (node (lf 29140078370853) (lf 16643981329) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969645944864) (lf 140751985574048) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 125355600674856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15235375299) (lf 8634112179769926238370)) (node (node (lf 1695919) (lf 3457347) (lf 1695919) (lf 1695919)) (lf 1053944578930204834) (lf 8560262142083443769540) (lf 128108608659657)) (node (node (lf 1261025489527685140) (lf 3342703) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550840499) (lf 14027448525) (lf 69826438291503)) (node (node (lf 10805829787) (lf 1105937) (lf 10805829787) (lf 10805829787)) (lf 499771) (lf 122610245066907) (lf 25233924200))) (node (node (node (lf 1351813) (lf 3277083) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 119859250413626) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 117111747289283) (lf 125909316706469)) (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (lf 15906218155) (lf 129206375243971) (lf 15638012073)) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447573) (lf 6107586627) (lf 140203773485231)) (node (node (lf 88521357631641) (lf 15301927012) (lf 88521357631641) (lf 88521357631641)) (lf 103916332548252) (lf 8523604059) (lf 892989))) (node (node (node (lf 110512261243017) (lf 3195179) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 128657088397396) (lf 128104447402149) (lf 128104447402149)) (lf 56630151028807) (lf 13208364209916567371846)) (node (node (lf 83418980840616371454885892) (lf 3342685) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243495) (lf 7315497029) (lf 131407411962027)) (node (node (lf 120409073901723) (lf 1089543) (lf 120409073901723) (lf 120409073901723)) (lf 1396149972701069334) (lf 119311307415701) (lf 17248919761)) (node (node (lf 12013838499) (lf 13422362641) (lf 12013838499) (lf 12013838499)) (lf 69823216705567) (lf 17248805081) (lf 1153061708850118878))) (node (node (node (lf 1679533) (lf 3473719) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 139653681234026) (lf 58827831894059) (lf 58827831894059)) (lf 12101424440460528091144) (lf 9076870068535266164902)) (node (node (lf 1677910035) (lf 3506535) (lf 1677910035) (lf 1677910035)) (lf 3288703017) (lf 6375989319) (lf 13429720636300764741676)) (node (node (lf 12684861595) (lf 14227767301) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 16711885013) (lf 203416228479026)) (node (node (lf 88253503491431971867082756) (lf 92369177608216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 175926021586976) (lf 6778806339) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 139649252048936) (lf 3154452519) (lf 3154452519)) (lf 55530236715075) (lf 59930162520101)) (node (node (lf 270353) (lf 3342661) (lf 270353) (lf 270353)) (lf 3020251173) (lf 8560262142083443769480) (lf 15638257833)) (node (node (lf 119307817394327) (lf 3424627) (lf 119307817394327) (lf 119307817394327)) (lf 12550824083) (lf 14027432137) (lf 17114718443)) (node (node (lf 10671579287) (lf 11275395112) (lf 10671579287) (lf 10671579287)) (lf 4094124077) (lf 122060489244826) (lf 136905775456473))) (node (node (node (lf 188423) (lf 3277089) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 136351925076026) (lf 22542605918217) (lf 22542605918217)) (lf 125907840344261) (lf 130307497435301)) (node (node (lf 12013756563) (lf 3473749) (lf 12013756563) (lf 12013756563)) (lf 12684992677) (lf 129207314800843) (lf 61030211084387)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 14295916691) (lf 16040960233)) (node (node (lf 725166411895472272) (lf 15704580202) (lf 725166411895472272) (lf 725166411895472272)) (lf 516155) (lf 8523604047) (lf 210015244632158))) (node (node (node (lf 237585) (lf 3211569) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 126458467762266) (lf 128105521160359) (lf 128105521160359)) (lf 98531217785703672605851654) (lf 13208364209366475784230)) (node (node (lf 117108525670547) (lf 3342687) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 15906480331) (lf 1071986469458690218)) (node (node (lf 1286173) (lf 1089553) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 972894631594852500) (lf 17248886961)) (node (node (lf 15235080355) (lf 14630469649) (lf 15235080355) (lf 15235080355)) (lf 140200551866527) (lf 17248755921) (lf 1148553160883421374))) (node (node (node (lf 647185) (lf 3391803) (lf 647185) (lf 647185)) (lf 102816082665643) (lf 12101532530700077006856) (lf 57731273498697)) (node (node (lf 188435) (lf 3391851) (lf 188435) (lf 188435)) (lf 11879686313) (lf 14027448519) (lf 130307900350669)) (node (node (lf 846764701413228692) (lf 15301640197) (lf 846764701413228692) (lf 846764701413228692)) (lf 103916399583387) (lf 136903762026649) (lf 1859795)) (node (node (lf 125905424130211) (lf 116558433779736) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 6913024035) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3277077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912598055) (lf 119858847760436) (lf 6912598055) (lf 6912598055)) (lf 55531042054213) (lf 59930162274341)) (node (node (lf 1319057) (lf 3457353) (lf 1319057) (lf 1319057)) (lf 4094042157) (lf 58829979639883) (lf 16712016101)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (lf 29140480991253) (lf 1728595) (lf 16040911055)) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (lf 499765) (lf 745557) (lf 141303956185273))) (node (node (node (lf 1237127) (lf 3162407) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 125357748158536) (lf 57727649128485) (lf 57727649128485)) (lf 8412634141899923931268) (lf 1062975421309026468)) (node (node (lf 29138736029715) (lf 3408215) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 1053962173398212802) (lf 13355938164705535475786)) (node (node (lf 87421711769747) (lf 3359103) (lf 87421711769747) (lf 87421711769747)) (lf 4228276263) (lf 1744981) (lf 17248936169)) (node (node (lf 3422855203) (lf 17046757502) (lf 3422855203) (lf 3422855203)) (lf 516127) (lf 17114587355) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3391797) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 126459138850916) (lf 128105521225897) (lf 128105521225897)) (lf 127007486173379) (lf 128108608413863)) (node (node (lf 117110136316053) (lf 3424613) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 1062963875027697860) (lf 1071985919098699946)) (node (node (lf 2214830101) (lf 11274616837) (lf 2214830101) (lf 2214830101)) (lf 136351858360472) (lf 5570617367) (lf 1153052362330144944)) (node (node (lf 29139809902627) (lf 15435874321) (lf 29139809902627) (lf 29139809902627)) (lf 139650795946142) (lf 122060287901856) (lf 2105593))) (node (node (node (lf 1302673) (lf 3375425) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 110514274869385) (lf 57731273269289)) (node (node (lf 86871620378758) (lf 3195245) (lf 86871620378758) (lf 86871620378758)) (lf 3959857203) (lf 14966972619) (lf 1067481769849749676)) (node (node (lf 4228128799) (lf 15704342533) (lf 4228128799) (lf 4228128799)) (lf 102816351084699) (lf 136903761928345) (lf 17114800375)) (node (node (lf 99517413531813) (lf 128653061865496) (lf 99517413531813) (lf 99517413531813)) (lf 97322144410151951708749891) (lf 15772459235) (lf 3211529))))) (node (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 109962437656616) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 15504007331)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (lf 837765199746654370) (lf 119310502109321) (lf 13282128667113555558440)) (node (node (lf 18143619751945) (lf 3244399) (lf 18143619751945) (lf 18143619751945)) (lf 417811) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 4228112407) (lf 17046741118) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 52232909905947) (lf 25233924200))) (node (node (node (lf 565253) (lf 3522841) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 139650057355316) (lf 127005338427555) (lf 127005338427555)) (lf 112713432342723) (lf 13134568226422339960868)) (node (node (lf 3422724115) (lf 3342667) (lf 3422724115) (lf 3422724115)) (lf 11879686315) (lf 120410416455883) (lf 128108474212521)) (node (node (lf 7969822190145161576596) (lf 3473785) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387141674136010772) (lf 745555) (lf 131407411994831)) (node (node (lf 2214846489) (lf 14630469639) (lf 2214846489) (lf 2214846489)) (lf 103916399665325) (lf 1567302153985949724) (lf 1153058410315055288))) (node (node (node (lf 79790579942186610048679940) (lf 3457321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940892388331913224) (lf 119860995244116) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 4899528771) (lf 61029808365607)) (node (node (lf 46732801187861) (lf 3391835) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 5436448837) (lf 131407546245291)) (node (node (lf 120409073885339) (lf 3539327) (lf 120409073885339) (lf 120409073885339)) (lf 170428463464470) (lf 1531270608053633044) (lf 17248919785)) (node (node (lf 6644129827) (lf 12080021521) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 140202699612319) (lf 140204310388927))) (node (node (node (lf 1679493) (lf 3359031) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 136354877866086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 5302214727) (lf 7315742765)) (node (node (lf 499741) (lf 12483338298) (lf 499741) (lf 499741)) (lf 11584834534455803985946) (lf 188022797156374) (lf 811091)) (node (node (lf 55528357437477) (lf 16644186232) (lf 55528357437477) (lf 55528357437477)) (lf 175926021685296) (lf 1859683) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 126455112319016) (lf 1368103) (lf 1368103)) (lf 8338874188302428700867) (lf 1876069)) (node (node (lf 927837191354318982) (lf 3490115) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064422562) (lf 7969930299079227113608) (lf 128108608659625)) (node (node (lf 1261021641035644936) (lf 3482023) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12148170915) (lf 14027448521) (lf 13503516619794991923246)) (node (node (lf 10805829783) (lf 10200743943) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 122610245001371) (lf 25233924200))) (node (node (node (lf 1613957) (lf 3178785) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 125356808634426) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125907840311491) (lf 130307766132933)) (node (node (lf 10403094675) (lf 3375445) (lf 10403094675) (lf 10403094675)) (lf 11879686309) (lf 129207314784459) (lf 136904835670185)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 6107586579) (lf 140203773452495)) (node (node (lf 10805829789) (lf 15435874311) (lf 10805829789) (lf 10805829789)) (lf 103916332482716) (lf 6376087583) (lf 25502253116))) (node (node (node (lf 6198790635083801870468) (lf 3260715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 136353669906516) (lf 101716705222823) (lf 101716705222823)) (lf 6912811079) (lf 13208364209916567371814)) (node (node (lf 99516071190675) (lf 3162463) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 893005) (lf 131407411765419)) (node (node (lf 120409073868947) (lf 1106053) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 118761551708356) (lf 17248919729)) (node (node (lf 15235063971) (lf 13422960712) (lf 15235063971) (lf 15235063971)) (lf 8523341871) (lf 14967054497) (lf 1153061708850118846))) (node (node (node (lf 918828892453732484) (lf 3506487) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 139654620758136) (lf 58827831861283) (lf 58827831861283)) (lf 99135754491495030974873608) (lf 9076870067985174806694)) (node (node (lf 2080579607) (lf 3539303) (lf 2080579607) (lf 2080579607)) (lf 11215841098488869093392) (lf 7449731143) (lf 15906726117)) (node (node (lf 10805813397) (lf 14228168788) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 14564368537) (lf 2023651)) (node (node (lf 88255274378863047984037892) (lf 98966247473176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 175925887369248) (lf 6778806307) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 102266661453876) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 55531981545509)) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (lf 4094009387) (lf 8560262142083443753096) (lf 136904835915977)) (node (node (lf 88520954912905) (lf 3473779) (lf 88520954912905) (lf 88520954912905)) (lf 837768498751226002) (lf 14027432137) (lf 16040943823)) (node (node (lf 12819095707) (lf 12080021511) (lf 12819095707) (lf 12819095707)) (lf 4094124061) (lf 122060489179290) (lf 136905775456441))) (node (node (node (lf 319495) (lf 3178789) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 139650460008506) (lf 57727112241189) (lf 57727112241189)) (lf 125908377215173) (lf 1062977070778040516)) (node (node (lf 14161240211) (lf 3490133) (lf 14161240211) (lf 14161240211)) (lf 15906218149) (lf 129207314768067) (lf 61030211084331)) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 14698569923) (lf 17248936173)) (node (node (lf 1335331) (lf 16643981319) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 8523603999) (lf 210015244632126))) (node (node (node (lf 368657) (lf 3244337) (lf 368657) (lf 368657)) (node (lf 101716705222821) (lf 128657491050586) (lf 101716705222821) (lf 101716705222821)) (lf 113812943986883) (lf 128108608643239)) (node (node (lf 117110136283283) (lf 3514795) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 14027432133) (lf 8781713157805590528170)) (node (node (lf 2214830107) (lf 1187973) (lf 2214830107) (lf 2214830107)) (lf 101716906541208) (lf 117112082825364) (lf 15638077617)) (node (node (lf 15235113123) (lf 14630920282) (lf 15235113123) (lf 15235113123)) (lf 105015844126878) (lf 14564335777) (lf 17249067257))) (node (node (node (lf 385055) (lf 3440955) (lf 385055) (lf 385055)) (lf 129204361732267) (lf 114912455614661) (lf 57731273498665)) (node (node (lf 253975) (lf 3441003) (lf 253975) (lf 253975)) (lf 797232803100295312) (lf 14966989007) (lf 130307900350637)) (node (node (lf 1302559) (lf 15301910628) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 16711885001) (lf 1859763)) (node (node (lf 99517413499043) (lf 119856968712216) (lf 99517413499043) (lf 99517413499043)) (lf 5570601027) (lf 7181459523) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3375385) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 125356405981236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 13134568226422340206660)) (node (node (lf 1450129) (lf 3490121) (lf 1450129) (lf 1450129)) (lf 7315267629) (lf 58829979607107) (lf 15638241481)) (node (node (lf 119309428007061) (lf 3375481) (lf 119309428007061) (lf 119309428007061)) (lf 1387141674136125476) (lf 696403) (lf 16040911023)) (node (node (lf 14966841503) (lf 13422362631) (lf 14966841503) (lf 14966841503)) (lf 499757) (lf 745549) (lf 141303956054201))) (node (node (node (lf 1368199) (lf 3309863) (lf 1368199) (lf 1368199)) (node (lf 10920688686960707141640) (lf 126457259802696) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412670170696942895236) (lf 1062977070777794724)) (node (node (lf 46730922074131) (lf 3424599) (lf 46730922074131) (lf 46730922074131)) (lf 3288719403) (lf 1679437) (lf 13355938164705535475754)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 4228276247) (lf 5704933445) (lf 16040927441)) (node (node (lf 6644080675) (lf 10200743953) (lf 6644080675) (lf 6644080675)) (lf 1040447) (lf 14967070879) (lf 141304358953183))) (node (node (node (lf 630829) (lf 3424565) (lf 630829) (lf 630829)) (node (lf 6789194545579406164104) (lf 128658162139236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 927851487757353094) (lf 135805726941383)) (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (lf 16040452267) (lf 1695823) (lf 1941613)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 6375923735) (lf 1071986469257216176)) (node (node (lf 55528088969251) (lf 15436226662) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196232862) (lf 140752388292768) (lf 3162371))) (node (node (node (lf 1433745) (lf 3408193) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 119310502125705) (lf 66527500738633)) (node (node (lf 86871553228934) (lf 3309933) (lf 86871553228934) (lf 86871553228934)) (lf 3557187619) (lf 16040714443) (lf 1957999)) (node (node (lf 6375612447) (lf 15704563818) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 1117012018828214424) (lf 16712130791)) (node (node (lf 125905692598437) (lf 136349643374616) (lf 125905692598437) (lf 125905692598437)) (lf 13356277955) (lf 15369789635) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a6380864c984f0ed41818a98984b0c0c1a34c238432193a53cca7911b930863398786983f19c43c34c1d8e02193a60dc6ff0c9d3066340878c8837106c30f4c17882a111c2384c158a521f82609c0f3021d30461da8346981f1b843d74c0d84321942433c867127e207a605c5eb18131b8430f4c0787121eba602c3030ed9300e1a28aeb10d530062b28469021d2ffe0d480c302191f8e49787e29007200c03d4bfd888a15925fdc0f30ac92fe6150829b07dd2fde079834897eb0bec1a344c58d861afc26284a097e71b8453f4adf8e022b42472cadf11c92fc63c68bef923e1fe44728b96968303145a04bed889e19425f5c38b07d12006400806097d316a42f04be78cfe107430f4be5883a2c2430f4be38fb627aa5f0c2cb04e12b7658f861e952719e456e89de8fc31f845494bdf889e1582491c9370fe31fc4491878a97bb03141904bdb80f61c3c40a88d312152f6658b8620914724b445143ad8802134c22043ab875a01a41d54b7d8a322df25ebc71f044e199a5eac71f0ec52f4e338802d005e25ac33e868317a325ec4bb8bcf8bf618ea5e6c04502252f2e5e48a3f0d06283a5e4c6750cee281a5e3c5790bc52f163498666978716a45d54bc18eca2efe16c875a977b24843c34bbb92862d5c3c3489d921e22725dccb150f0d2d2e4b68b4b16852ede21b8558976b25f4370897497670b141f64baf916224825a5c8b716631e243fa892895a30efc3db48df8bce083c33348b586a61e9a42ec3530f491fce58889308fdf26045d78ad112c203cc4ac802500462cc445a877f12f20bec191885d10c2218c3f787f30fea210c46f88b717661eac3388b0512ea1a8c35289691752257245ac0f312b22b444b08b31116a1e92598c02500460d544ae82fb0646217443187ef0fea210c45b8b4b17661e8c3bf877d12f2261410c83bf16612ece2ba8b7497631c545594b4b804a00843388b4a975f1f744c04bad970618925d5c3bf0f712ea60128021043219f41214ba795da15825d2c925117d2e8e49f88ba95a31f7456848b58f4e15d445a4ad181e625641a98ba30af61e9c56888b592da2d0c45a87f311be2e7a5d1c57b0f552d2e5a5824295a303745684ba195a623625cfc6710d221a745cec979160a25d25cdc76f173308043508638972f113c3264b958bfa1dea594c02500460bec5944b6b84021a842fe86ef0c71233e2718b6a902f24b446747ed80f61fb440b4b9387260d925c8c8e5127e22625c7c7770da92e363b5854697171c2c3da4b89829e0e1a5c3c6f900dd21263fb8848970b1bbc3af4845924a21125c1cb1111b12e0658f8ace960b009c0128b0496ff10dc31b4b7d8df21d925bdca7910bd2de653c88b296ef17a43284b75968625b25b9cb6510851cbe39787cc96e30b840474b6f8d221e8a5b6cb6910fd2dae27287b496d324d442e4b678cf21e325b2c93511b52106543884096c724a4412c8d710492bae57587b696ab2d543c44b618d521e8a5afc4370c752d76380865496b710cc2a74b5990ce24fc43e4b578fe2248a414c92d10512d56491892511012d4e3578b1896a3067c1ee4b4f8f7213c43db4b4d861a0e02415c92f10552d2e10c869112f12d263c58b130f712d1e2b084ef0f692d163fc893d0f712d0e01380231683147c2a34b3f90c2090c423c7f3108d2cf63b6885b127e244259dc42d0a9d2ce638d87ce966f248459ac93512652cce588885a9663009401182fb06460d14597ca8710b52c0e5818846965b2bec4334b2b8a621652432c7f710c92ca61918b2790ba2c963f78b2392421e2a590c7f5116d2c7e2a388df121e22d258ec8b71637235c43148b1926a22c258cc3510f512c5e54d8860962b1edc589c91f162324fc49e4b0f8c9a2c36569891e9617188c584caad0f192c1e226864c960b17a43114b03921e249a580c56d0f452bfe3db8afd927a2bee3fc8af9923e1e2a439c7f910e52bde17e8af5804a008c1914ae395c6211a579c68b0f45227e3fa889e95e315c43d14aef88a61584278864c95db22fc575c92512852ba62f8876c95cf149c2d584530ac12b9628e854695c71fcc570c9270f192b7e3fc891f0f192b7638d876295b71e34555caab10b92b663ee87a295af20b4427c909109d2b5617e8393063d2b4e49f88e495a31dc42a94acf883a188a566c5e90c412b2e3be87d90af61e9a564c5210ed92b1e17d893d12861fe43f8885b10fa21ac19083e902060d1a562c63b0c72136c37d806e958718ec31c84db08752ad62818ab495830a1436e4abf8e261b7255ec77f0ef52aee2f586e10d792ae62f586e114fe1af455bc93111e724fc4794ab585ca023a559c77d0fae1f32558c4d5055a01ba557c77906e61652556c8db155724d44904aa981ee03d45514aa7868a193c552c86d11d7243c4754aa38436087453eca7d00112a860ed863c953f0e040cf8594953b053c2ca4a9b8fe6237a54cc0f3068d2a5e10c8344952b1fbc42e8320901f1b5436e82b909aa01ba401c80f0fcb01843f2880295271f7c0044a918c1212dc36d4a8f818e2a3600480610fbe24b44004a8b868a2a2648f8a87927e219a542c80d125a22a2541c4b50b8a164a540c3c90f6d29fe1ce87ae94fb01ec3f1892f101d29ee407807a94f31fc449b4a77922224fc48f4a75880a10043694a73844619aa538c0dd0aa9) (q (ReplayFast.packedGroup 6 0x247440d47ff923a1ffa464c92f11f9231e49788c8914b24bc452484d925e2132425c92d109520f6496883c9117249444548c3926a334240ac9351029221e49a88c690eb24d443a480b927e202a43cc88710f1209e44388269027235c409488f91ae230a1fec90f07f91db648d876c911b24643b6488b922a1db2444c9170ed90ff644683fc902b222c1fe4813911e0ff2405c88907f901ee40a807a900f204c03d406190160182402c80500c11fae403806080131fac00447e98fd200223f3c7e700112b063058ac098a71a0c6294cbd8bd232f2554c03515512a8e01b8aa299c3010467040b7816a02da616c53918591f7e01287de961b17a45864b5d8be22d72685c3551a152ce63c08b3898c319dc6304bd78c0e2f5a55fc603157d0bbe04b82ee835702540d540cb8046032a066c023019907b601281ec83df00940f7421f806e087a22ac03908a9108e01384228843009c210404980420122023c021008d142e04c850a8097008402540c9804603225c2c68917091196020846488bf010422f446180821182231c04108c510fe017843e80a700ec02940e180560382072c02b01c9038e01580e281cf00ac07342f7813e0bda0dac09d0369013e01d804e80a300ec0284ab580822ad207ec03d01f903ee01e80fa845b00fc1164229807e08a207fc03d01fd10ee017843a841b00b4106422b807e08aa117c03f045d11060178440887b00bc21e4443805e110a105c02d0415081e0168206841300b41044205805a0812684c02b1a1132fe2698cbe875b00bc1d647df8bd217cc2fa800903de1f7c49688369a931da418281ed0c41351e03683b095d312d42c94913926a244c5744d45896a180c39386d29a87013424a48f9921e23e26a0cd2b0f1534fe4918c0e9a7b0f3c3db4d3b809a04b269cc6c90b3134de18f885f924a217a69ac527174d34ce2d68a4691eb24d447a4d318efa1f3a697c27505cd34b621a863e9a5724cc4904d2983320e02693c6f10de601ba406c80d00f5349625486d29a470ab41444cef889e33ba635c44f18d51096239847507e61092690c2d1059e0d1268fc1650641202603088d3101134762d68d1b8a4e158268cc7790701345e3ae84d90ec534563be87a49a270d0c3db4d118bd229223f1c7e300112e3e5c7837e912724744494d0f85860b041a24d0d81760c82448c92f1121342e357857d0f553426057816b01cd341e0e981d106fd3416144837e9a0703cc4fa4d01809a125a499c93512661eba67fc66b041e0d2267ec21b0bea193a67dc7010f692a16542807a99f30a141bf4cf783b60c7a67ac42b0c6d33be677864c99e71a943d24cf18a4e291a677c7670ac933b628d876299d7250c3da4ce9886a18da625c38706fe05b44074b878df62e1a05bc0b71895339e18183c906c90f6e6428bfa87b30f6c04483d899cb19e42278787188a159a671c3d10b6e1ee2575c65311d32bac4744ce188be13d4281875e99bf0b7c1444cdd8f162aac18f4b0d8ce61e24586865099b70cdc199817301c533661c68a3295872b0c66bc02f0c75335618183b50689334e3558c3299a3244c3b64aa78be22a9a667c1f50c712dc601f8b70999b1c8c1e987ce99970bcc3918762999300ac017855495931074564861f1536245a660c1e919823182663c9b9011d0c5e00c801b062d33162ca8597081612ea661c5e90bd62992406c92d1019330658b831e997f100425d4cbd8c9a2e8430f4c498eda31242b04cbb805600bc2ab4903925a240a65cc2fd063d32de17d8a98996b1df43eb87a2917724fc45d856499671c4c3324b858142027c3898b84916724944594cb18e4a1f3246ec92511b932be498893d927e24f45684ca7994e2512656c5f10e02308a655c93710d60d1a438c88710e132a61df8afe994f23ac3264ca58da20e1a651c0b502a1328637f86d498e71c6c6394c9f889e32762b0864d193723ac4604c9997761ee218bc3170ef5325e5dd87b496df1dfc5b74c9598ae1ed2649c2230ccd324637f87b6991f0c345ca4c8d8fba279a592cb250f1d322e188877a99131a7c5bf4b1b8bf60804347863a916f22dc58d8320990f03cc61b83bf190b313c1a34c83802e006c29d4c818bd6188263fc3430ca531f61a38aa906892046408807a952719c45494c7b81e631e62278564961f2c3c3c34c77966e1e1a45fc943124a22fc61b4c758d1218da639c7810f9931c63c589e6985b00640a78c2c956f2adc35f4c6f8a4e30da606c5e9181931b606e812c98d717c43264c6985f60c7a631c0bb18c5319e1ae833698cb0d6406e835c98c710442aa4c4b98961dea630c1e915991b36366838698bf2bf41df87ba98bb1b7c30f4c5b818a0c8a62cc94310d724944354c579286315649288e898a707a418f8b17159d314630186d2989f230c46b886e980b30141a28913126a21a2626c91f12230bec3fcc7f912221db2625c01700321832624c8bd126a244a61ccc39123d311e28f856315f72bec45d4c459746247a621c6850f19310661b87f5918603cc1da83030fea21bc1a34c3f8a3e30da598cb31118530f61908ba310b530ee37f87b498731fe445d8c3781e6158a61ac67f16122b3a619c3510f4930c63398a778eda29dc3c64c2f8f162c9648f87f9127a2eaa46dcb2511b530b625d859a98572c243104885928e0fa43fbc7f71109) (ReplayFast.packedGroup 6 0x2034752c7fb00913a8e06285469d4315ac2988cb89d3f113c74ec64d0ece158274dc77f0d221ea274cc2c5059e091274bc2a30f5d3a5637387ae842717d4109864e9cdf39bc36a4e9388023a46269843c9bf71dbc6fd4e8f9cba155a721c68d1c853a36227846a9d171ffc4024e899cfa11aa73fc4471cfd398616182449c5f39840d541c7838e38ba743c85f064138860f48e211c293a162be89569d072cd44344e818c7218f4351843a96f72dec1904ca78e1611346538b8a9cff14a42b04e7d9746226273dc527118539e628f85609cef39745954e7589f612ea731ce630b2539ce37786369ce3252c36d4e6f929618e2736ca6b0bd62982735c60b0ef539a613583629ccf01142384e65833202e2731c1990b31398640388349cbf12643694e5d82d602bc0704e5b82d6155a72cc87510fd395e10c87891512361a1c8c2fd0722347a72ac4cf0fc9394e22284729ca3011c2394e4f84d61b52726c3950f5e0a641b14e4b8dd624fa6dbc3031b6d39261b18367061604ea723c67b04322a2c3c44e45883211d24e4c9c90022005400989189c8717ec5bf4e418ce218e20c0c7eb105a0d1c054c181015204ea71fc44f1c7b08643294e3b8bd219dc3114e398b4e1fac4654b27964e0c8271bc013121138d6009892c9c6729e43d74e318e02299a717c6b904e5304e0118021182538b629885529c57218c412810e997310dc2a7438f99720e3c714c1dd1519389e218854e9c4b20b409d4e239a1a154a710c0c10649387e47588889c3b17a46294b478b6a2d1a70dc4ef0ac12e9e2da8ba7171538663bf866e9c2f17ac5114e158bde17b43f14e138a4614943f14e11882218ea707c1d1050d380e2be8e029c1b1fe446c8620848f024c04b82469c170d9409785949c130b14167824087f30fe44614e078182151a702c41d0c4d2b5e09d8ad704e5380e35187a29b4315f46d04e018a4617dc4454dff96da0c826fec60b1bf709ec36a4df98a3e158a6fbc0f313d937d628f888a9be70bf41c88df1818e0c826f7c015002200fa6e2c63b0c6e07246e24de98bf61bbc6f44ded808a11d26f5c5fb1bd31a2431c44cd83d217a4630870d0999379e0f486269bcb13f465f4de38796378638487b69bbf10442a3438f85fa0e3a2a1c3230ece150c3114823913a208a6eec5230a4a1f826edcdcf1186376629787e69baf0ee464c44cd8c4629ec26687e49bab27744d788029ba71a1451e4c6396ca2da43118c63064537463808a809b9f17dc6e6c52d1185372e10b821314f937263808c969b8f18ec31b8dc5856e08121c7c38f1b87079418f4dc1914620026dfc3c91b0d36f61148dbb803607245614c599aa60f2410c8c591b0d36e634e86389b6f0f241a34db58be21c0446189410f6936ce281845e9b6317ec345877f0cc936be59389a09b5b1a443d24da18efe36826d5cc37140136a64a183031115369e09b8a8c9b4b133c4004da392161c3a6d0c6970f45367e17d88c293af275c00a80110026235a6cec7f915f1366e42d89a08013108c00488949b330c0c4614d9785fa230a6cac78b14b1362e3be87d08273362c09c4d93882e1152275c4eb14f5364646189409b1f17a44614d8d8d022ef26c5c82b14f5362629385629b0f0c0c1a24d8584ee1b626c1c4f70a0212526c0c3b5071a0f9a6bfc285189535f65198d7b876a0d926bcc92d121e34fc48e4d77966e303a6bac0f30acd35ce0cc81529ae3298c3408a149adf2e1c03784390c7935b616f82e303b135ae113866e9ad30a1469386d49acf349c3694d65811a13f46b1c6dd129e0a1a6b0c6930cc9357e2808464983b17c460e4d599ab2357653686e114c5356e0cc81509ab329b46aa8a629813330c6044d57923a243c6aac5eb0c3d335e0168cd69aa70f243dc4c0d94c628546068a689aa3182c187877a9a9f1cf43a386d29a9b14cc304877a9a97067407f4d498c0a19920e7c30f0ef6073c199409b866a0cec187820680a7026c0294cd181e627da660c3110a6a1dea4dec2a70da9267600b8311133926e60358150936b00b4015833a9363010401f866e935b08644d4c8c30ca215762ae8348934b18f44a5c1cb129526860f48ad4933b035c4ccc337066a0ad410349958a6212dc257843d0a9d26461da83e6931b12dc20749738ae2255e35187a8929f1b4c15686dc92970aa4102493f83ce2b3249ac2fb1a9124be33b8cc0803b25bc00e492d930624b2492c987124924764bf891c923725ac48d491992c6246248bc95b122d24564bd8914921f25dc487490992be242247ec96711f9235e4b988d6811f255c04748d392aa234a01dc029007500c64a6803090f7007c43d40538052014a027c029009d014601480508093024c02440478126011a025c093009501260198048808f00cc023404b8066012a047c94f011d005600a808e8027004c04740118022023a00ec9a5003924b64dc801c924b26f400e491d936a007248dc9a1003924664cc801c922f264400e491593620072487c9ad003924264ca801c91fb267400e48d793520072469c98d00390216042801c8107020c00e40418082007201fc03f003900ee01d801c806300c400e487b92960072043c087003900f601e801c80c321ec030400990f6002203dc8d300f51fa646987e8900f242440347eb92121faa3f3c91d0fcd20e648e88389037))) (q (ReplayFast.packedGroup 6 0x14242d481a30f3717843cd85dc9e570034005800f0d2e2464797896f0ee60be42bd839d0fba3ca63d1869d1e5625da34bc6971e52256a34bcf2f12de1f7434b4f2f8ef215b4664469785f203cc18689671e6a0ed41a3886f111e21c4007800d00160d4448487730a3e1db42b284451e7a1e8c34b89770d461a2c4b583e112291a5e007800d00163cbc2f4891b0d2e25ea79ec00f001a002c48487730eee1e842bb8cd712d625dc1f085eb12f62474332866b0e5208a279ac77305f21e943d3856d0aee25bc4b58f351e5f147c79785e9089e3cee4468f39911e2fea79bc7dd0f4d3cd634e8976987b147c0628c3d186d2d862bb8b609e6702341eb4f318ca203c46e54f2f8d2225ea796c777005e00b434e863a9e57003c006800b0d221aac3548915121238744b54f2980ca018c1868353136b0ebc4da4f27883e105c5464f258ff224c2791c5f119393c8627e85989e3f065c1eb4f1d836a173c0c887d0990307ac64046f58dee1bd40374f1b843217cc1a480f50fcd3c661a98f0f81ba0cd273bc06b00d21bf2737c3890671326e2b28c9b0ca12e465c8847287c30864079844f0cfa01145fd88c1118a211c4138871048a04441f0834a97ff1aa424b4793889e01145fd8e7d08e5124e228845314f909061da8857068d04262b288c31179010e12087970f321dc43b7810914c6010c36f86390926280420882fb063227ac4c38357073a07d40ff88b714a210e4218806f124a03542a944938ede0424531879700861b7c31c81db05f60c643bf8a690ee60d5450a894b04320e7418f885b150e0d141d983b5146e0e1c1bf82b51e1d010e0848a630482104417d83190efe29a43cb87930f321dc43b78043148a113c5ff8355142a086433e8e6f11ce23b4249889f111e294428f846b0ac214242d485da9cdf194c32886ff0be229b43778e6e97ff0e7422782fb0632280407988b714a2124c45e85651aea149c2d48a5b1cee38b2249c39d16d2388a021c2410212298c21b8a510a3e10d420882fb06321dfc53487970f261e643b9876f13d6261c1ce88b714020d5450a8219092602ec0638f1903b6252c18f886110b62ffc4238a8705220bb41a4834500de08fc07483b3076a010c51b812502d20e1a78cc6390dde29b42f88f1191163a9e49b87ae9c5706cc2f24bff8a3e27a44dd898510b62a1c5d18349068a03dc1dd85a30fca29ec28d84530bb616a42b044938a3e124a45bc51f018a124e45b85468213090420882fb0efe29a43cb87990ee227a44dd85e909260d54500839d01e63c44190886110b62a6c54381090c3e19d45228e2b1e32010c3fd8efb09be3c5c424c51b092904263bf82410822124c1aa8a0101e60bec1ce87710f3229a40848f110642216c5438ee716d221fc4318825174607ac0f1823113d226ec4c286e910923c64522844f17f62ffc2958ea69e331dfc1208411092608c4233804b1c553c5e1ff84649c571dfc120841109260d5450080f305f60e7471583209e2b146c2f24f11817603142a98a509e07149c4454ea7911e17a4374880510021f9c29484510ad2204c2748efb10af230c434410981e60e741188a690bd2104417d89e91376261418f886110b6218c5b48a9b150e2e8c412887f0c4a188c1a48ee7068e1bac37486750c8a086c1de8849009604243f2880114f6043c05e87e10a520ff427485688213030c0d4810890930e743fe87ff0fca215c0d482ef07dd124e53485e90c1e0bec4f489bb142a08640f486771c7623644718ad3150e2124606864f0692090c22784531a4203dc0798ea684830bec18c877f14d21e5c3c987730ede124c1aa8a1504323c0c1ce831f10c2216c42388eb150e0d141d983b5146e3c4453185e9125e19dc36f82410c9e0ba4789c6ff0eb93c4631d8dc703f2252c1bf83871e1f05b41d84f0d81e62802781c1db03d23c0a54aca9510d13c0e31d8a6289271dc43cc8a011e0603cc3bf8a690f2e3c1c249854f14a13c2e1da8a369e131dcc1c0838705560ec2783c2fb073a0c82249c51f10b6218c5d188250aca043c222844f0086124c5224f0587020aac1c34f03817603142aa8a509e030b1c0e082709dff2d341c282dd1a453bf610086389df30e740f48ef899570efc17d8cab14fd3bee1a38ee7077a203277cc8dd10be188477bc769063d26562988e2d1cba26542cc4ef5832606d275aceb50c3d3bce2f782ff111532ce3018cb29de30e8c37587ae9ddf17bc17f88c29ddb00e43f28ee881d72a1c3fc8347068a17cc07580ef15453bae302860712393ba6276818b14f53b9e1a382cd06913b9629484470ac93b8e05e830106413b86318863309b9358e3bb8d629dbf004c00a803c9dbb16c45c54edb8e26199a76cc02b005e156276bc4110a9d3b5621c8c749da70264049847513993b462d887b49d9f03145934aab95560c82766c1bb052a09ca765c1bf03dd38867108a7a9d93056c71c4ec7974a1592762c185059629ea1c7c0c1071d3b0643b89431d813b0e01180210fde2bd471589589d830d8c35b87b6927721e449d4ebf8a3e282275ecebd14f5208e4118dec9d7b38543fc4af38efe2bca75dc40709f6117a75ccc55174a3a7a58ecb1d0a8d3ade05d85469d6b2a6c4444eb383d2090a758c24703d22762757c41908d53ab604e80a10bc93aae2f587f89d5300e401a85649d4f) (q (ReplayFast.packedGroup 6 0x249c475892116d2147c600895b05f60c644aa894d00ca018c0158029001e003400583b1073a0c8418f80c11f0604940d183e907de2fe41df83bb077a261c7c0878119ae24543ef8aef101a3e1642982ee9f070bec033800f001a002c07480ff032a0d1c0cd83b5070223f27c0cc0112b6019c0328063001e003400581a303620fa41d983b5077e23f44c3838106fe054c2de87d505be0a24574808e9eff30044ad856f1db132ee34c87a89803002c007800d05f630044968f7f003a03cc1ce8955129a007c3c58921123e2da45438ba31dc60c7c1a38ee7069206e465d851d1db2159461b856b1dd225ac77287e29eff0e747674f7b9ae6023c16f8386980303cc17d839d1ef615b42bb896f12d6218e062851f116e0c8442d8863174620946004f7d8d560d5a7bdc39d01e60bec017802b0ab225bc0628c3d064216a442d8863150e20941a3810d077e068c4c387d90bbd3ca617d8f289ef3043c43383489eef18ec3b787a2963b07a43418b1c96f72dec3d74f7583ca1f927b9c70710193dc63448bce9ea300bc01686710cf63d427b7c3d1068e06243dc4de78dd2132c6f34f6d8f163dae62285649ed300bc01686a10c7d186e446876d11862c8443289210a8e0c8c30d878c9ecf14c42ab4f45805e00a43388f4517a50fd61fa84a09ecb21c41a44c8581e6321461b4f399e7221ba7afc7710f993d5e07b85629ea32f3c4bd4cd7801e0034005876f0f02335c48a4ec58b8e164a755c5e71185376e32686530be62aa266bc02f005a19c4339863b12ed2a263fc891e82bf0fb40af83e6936b059c0b083e888ab0fcc22a47bb8dfe1eea4bfc3d114f5259e2de87d080cf1de4017802b001e00340058ddb12ce3d5c49587f7123e2a1c588892110ea2da459a8067130e003c006800b05f225544a6801f12fe23f41868919073a29fc1df8347068a0c7c1f481610b461edc5a7817b059e0a8c401497f92aa253400f83b9071a2a047268b4f06ca0d8c1f481610b461f9476249679eae247c58880671756261a34bc3cf058f34843db40678fb6019a075c2830da9019e7ab869712ee0b1c3b980eb130e1f3c3e6819f05f21ddc007800d00ce002c49085bd0b82235c04784b90a4e0b7436e88c30bd625fa34bc2c70ee603ac4c387cf0766003c006800b05f21ddc017802d0c761a843448909122a08641a28a891ead03ae163800f001a002c3bb8955005e007c0168f571242249c48f8b3511ea23ac5888a8719ae03ac4bb863b0c7a1a8434486df0dde242448a897f183a17c438086bd0f5e0e7c3da821718521edc1d084c31dd903ae4da82c7001e00340058f57123e2a1c66b8b11124e22744908b6505f21de44aa894d005e00ac7af83bf068e0d1434b830d12ce2eac5408b4f0312348453d87ed121a03ac6edc557003903ae5438d21068a2534007800d003e002c0758909043208443878e131d5503ae4aa894d001e003400f800b0d2a0d3c48a89170436384c0754697858e26d4007800d00161a5c1ac8f5104ba1ab434a896f12d6245420e85e90c3e1b7c3b0850908d6192c6ed4f5f801e002c0068773058e1ddc4da8f57123e2a1c7af8667122a24ac3fb82f9005200b41df8347068a08644af826305d20f9c7b2834f073a24627b2c00f001a002c7b04f63824a3d8607989169ebf0be47af4cd7801e00340058697125a1dcc17c87770ce2335c4bb867312f6199c7afc20f1ebb0efc1a242c79eae0b1c4c386ff127b24f448f4ddb950e2c4417c83bf068e157c3dd42c78dfe003c006800b0d2e24b43b982f90eee25544a6802f003e00b438d87230e421c5448a808f12fe17c40bb82c70c7a25dc33987891242249c48f88eb150e193c3268ddb0fa20ecc67e821d068e03d42494ddb801e003400585c71cf6235a163c7230e42023c0bb871512fe003c005800d0e36245434b892d0dfe1ddc36f873519ae25dc339878d12422d946ab800f001a002c34b892d0eee335c4bb86730be21e3449388eb0c9e24845b28acd0372193447a82f912aa253400f8f5d0d7e1af41fb82c709ce130453d8811114a376c2504f5d801e00340058697125a1ddc66b89770ce60be453b4f5b8a8a0c8a7acc51f0ff13d5e007800d00161a5c7aac78b12593d4e29387f8936b003c006800b136a00747a8c02f00561de42ab4adb95b60c7a7a7c71d0ccd3d1628d8496936b003c006800b136a24641ce8f449e9b1a040f48c2a9e97170c0474f45801a002c00789b512321a5c49682f91e8a3b3c48b4f45801a002c00789b512323d144c38f49001e00340058697125a1dcc17c802b00521e2c48f892b150e2e8c3fb8f4b024603a46fc85a90fa20ecc1a34f4b8ee6068c1f483b30b9e1f427a4c00b005600a40968f478252063c07f4f45801e00340058697125a0be4767895b001e00340058697125a0be40158029077e1e2c48f892b150e1fdc1a383e901d2068c09149b580ca018c18689b49e870fa43f8c7f111013d066ee883703d93cfe3328f358cd61c7c1144f2f8bda17bc3f04b1d883a2b3c191876716393cb61aa87a69e571d9c2a346978ee60be4007800d00163cbc4b7869712323cac48b8f2d12ee1f7479a87a30aee25ac20e8f3d873a22da79ac0c5001e003400586910d521aac48a896b121207a4191844f008a19c4062851f10c2216c431889d174620942398bdf179a) (ReplayFast.packedGroup 6 0x7b411d82eb08ea11c4270880c92b72554267801f00c6003c006800b0f3224b43c5892b0fee25ac1f3829f07d205843f288ab10aa19fc493889d0582256c177896f047210744c3c47512f711c4270850a92b7255400f895b0fca2154033802b005a01944b183370f321e4c16082ef046215bc1ae495b8f2606a42b7895a92d701944b18067005600b4737479f814a2a32047c41d1e562f9a031c06512c6019c015802d1cde002c006800f076a23f41df89870766019c031879f0ede25ac38a87db12f61f4c047839a92f71f6c71087d292d7003c006800b0f3224b4017802d1af218f4419c6df1a811e7e1df89870fb620ca3ccc799130e306c1df800f00160034032896300ce00ac016833706a6245c1a889090f261e843cf8955129a00bc00f80f30b6a16dc2b6857712de25ac5e9851f008a0f844bd8bcf12ee10745f4834b068e084410a830710221f9c60b8e7d1dc9306e007800b001a01944b18067005600b419b8353122e1e4c5d58943174a15b461f896e8f33003c005800d0f322454032896300ce00ac016833706a6245c1a889090f2615b42bb896f12d6260e28f83e08f33003c005800d00ca258c033802b005a0cdc1a9891706a224243c987a10f3e1e640178bcf0e3625dc07989830ada15dc4b7896b17a610745f4834b041e19b422f85c10f992fa6022886d10de2274412888f1bda04446fc850903462fa24c1c3b316711e4e032896300ce00ac016833907120cdc60d8987077e002c006800f1992335c4c1835106a61f745b78909122e24547a282190f2616a45d5894301e621ac1a54793801e002c00689170ed6176c284851b0f2625aa66bced912de168c2d28c1b130e0efc4aa894d003e1e2c490891f12562cd458887f70f5e1edc5a787b907d20f9c162817f053e200a60dc00b001a003c032896319920c0c47e876900c63b644b7859d11ae16f47aa83891ec224b43c58927125623ac3fb8f4b07660cf43ed8b3910661f4c48a8cd718353d863be87d9116a1f442ef83d503693d2e2de8f4a9eab01944b18067005600b419c4f4b87d2068c3ed85de9e53245c714c0f30695332666483bf130e1f6c007800d00163324714892d077e261c1d9802f005620cc3b8878119ae155448a896f0f1a147c4908f290fa6244c38a891c9e53003c006800b0b7a167446b4e29877e261c3be87d9106538862e08f4a999301944b180670056003c006800b005a38a4434886d10d621c45b288eb110224ac3c58983066e0ce41a883530712242448b83e907ce0bac17681a7035238843ee8f4516de245479489770bd219447aa8cc900393d564aa894d003e194432784ef14f61f9420fc41f1e93133c30f4f29805e00b434e8f769993003c005800d16de24546648771089e1e8c354891a9c53003c006800b1c5222045ab8f55068e01944b180670056003c006800b005a0cdc1a98f609c530d1c074806512c6019c0158029001e0034005802d06720e241f481a31ec53886032896300ce00ac007800d001600b419b8351121208644bd8dc38fba2dba1ccc3991b8535ce1cc831f05360f9a687c6950ccd3006276864c97a30b941ee483380ce018c007800d00160ecc1da87d10f9e23f42e085c30b7a3dea1cdc28307a60e1a047c5bd1ae501961ce808f00ca261c3ec877d1802256c2bd8f7f1e5225ba032c39b001e00340058c0112b6023c2bd8f4906aa24247bf896f0a3e0bec18c806500c60efc1d887df0f6e2d3c6718bd110660d125e8c955129a29ec464839d003e21a459a8b69118629fc18f86b51c420a8c2d186ec9067003c006800b1802256c7a48355121208641088955129a0efc3ef8b4f19c601ec4858a7b0f6e0e7417d802b0052007c1a38f8301ea04943f181a307d22204700870e8fbf0e741df82fb1286251c42f886b0fee0c7c1a2823303c10e6e007800d001630044ad808f0af63d241aa890905f60eec1758215068a21ac44081e1873a0f9a047cf7f12de30044ad82fb001e0034005892d011e15e44b58bd10f1a248448f892b16d22a1c3fb839b083207841dd8d0f07da06ac41888330ffe1f7a20cc2fb077a03dc1a341e185f63dfc4b7800f001a002c4968c0112b6023c2bc8bd10f1a24845b4839b123e2e8c493889d12d6147c4aa894d03c21ff453d844b0ac2159427180f508d611cc20c8413008e38a41ce831e9c5325544a6801f1be3079471441e185f63dfc4b7800f001a002c4968c0112b6023c2bc8bd10f1a24845b4839b123e2e8c493889d12d6147c4aa894d003e1f7c3fd87ff101a112c2b0856509c603d42358419082620143f1839903c20c7a1cdc39b1be11f7e1ce87de97a325ac017802d0ce219fc33c8bd08fbf1e34490892716d22274190831f018225544a6801f1eea1f8c0ee81e1008e1f7a7bac955003e104c223846b08e213247ba80469c8b16d42258560858f0efc17d82c68fbf1f942648e44811f3dfc007800d001624b4600895b05f600ac01487df0ee214ec0478987077e3e02047c31900ce0194031800f001a002c2de8f8707660ed43ea88fd07620e041bf814d011d3e1e600895b05f600ac0148f818f16247c4958a870fee0d1c074812503462fe61ce83e88fbf0c64600895b1e920d64007800d001624b411887de97d70ed45f5408f85be023c39582888fbf3dfc4b7878b12561fdc48f8ba3150e)))) (q (q (ReplayFast.packedGroup 6 0x1a444e789db138a277c4b18ffd889e3a7444c48bf8142027446a85e10b52147c45f89c091ab23546464ffb8a6e1dea4b5c0c5073a0bec54a8fea91ab168c2ce85a50a3e27044c5809112a61e2c490891f125224ac5888a87174620943fb80f3186e15946bc8ffb073e0184400880511aa3bec3b48f8d08a225ac03b83bb0b720d2c16787b692d702444c5895310023bec1828809107e1f947768a7b0696069c4b5821e9ff71e2c48f8ba301e635e461b8d410f1624ac3fb891f162202444a98ffb053e01843f288d51ffa16e40d383bd1e853ff64c58091077e3e441f44ffb931602441f383bb077e0ef47fcc7ed11aa16e27fbc0f10b6e158a70dc4f11c352d1e5d18b11168d2a7629c8a9c92ff262c04883c112fd3fd60fd83389fe70f0438687b69fe30e343d74fef873e0f9a7f6c1db15993fae1df8a989fd312dc2c94fe798721e325c6cecf018a2e327f2c29f07cd3f8e0a783849fc31b843104fdf85f627227eecb691fb70e940b283269fb317343b04e9f924e247c4758ba31d3d3f5e2b5854e9fab01fc03e80810b3a16f44eb4fd38b3a275a7e8c51f193d3f3e20284409f9b1f747564fcb829e16627e4c44f19793f1e5b288bc9f8b10147bf4fc38606387a7e0c8c310d22a627dfc5271b2201927decfb113d61f6c7564fbb8dbe3ee61ce8d409f6f14cc713466d8ede19b27dacce314f53ec67d88c2e815b04ac09680ad01fd3ece494878a9f6302742d480a10bb93ebe06e85529f5b188c3b483229f57125478b849697b31a0c0f48bd9134115763b5855c9d2329d47484fa9946e32b45194e598032038a4c8c3b50606264472c83629f4f0a1436d4f9f866e0ccc0b98f9e9f4b0c341998fa3874e0ea40374fa1861e180419b83330c7218ec0b984db1f3f0ae40374f3187a60a0c39687d50ede1b5258cc69916313a765698ba31d3a15842b3870b0ece14a42958f309d3b2b4c5d18e9c9f3b0d441a9804e9bb3180431e452d8a5a37627cdc16902a504e62c4818302b604e27ccc8dd10be3bdc3114f978a3615ac2ed4f958d2a3e4e112866688371ba420d4f918f6e2d3c01682c514f5358e18886030ee60c3c4d8830d1ac6101c332866f0d2a08a27c7c027004a189a7c6cc67060a1f9a480c06112021bb27c5c6151ded3e2606b80df02a53c862988f2116553e1e4e08013002a004448b4f8385f60d127c0c345068e086407989fa9dbf107456e40b1866e02c466d400b80163b7a37ac00b0de937be0058dee9adf002c6b74d69801635a26bfc00b1afd021600580849acf002c6b340838016020a01ec00b0079021e0058086807f002c01f4041801601024d8c00b13612e1e0058b869897002c6254d278016349a66dc00b19b52ac60058ab0958b002c562406f801601ba407c00b101d3dfe26d843c9ef716b43da4f778ae604927bac4d309713dc62f8888a9ed30aa41434f6385f62b6a7b0c6030f0219ba7aac33506720d441034c878a3e321a7a5c00b007e010433886731e953d460da85e09e9724547a2c6030e2619a2409caef08a212944094f2b8a361a4c2484d798aca13b42b1493f959a24fc6bc4f29842e38243274ed981e2158c73ec17f021938860d185e09bdb079c6bcc1df1519335e28f854703d2332420b8323064e1da418081670c421f9c15288049993078c17f8322983703cc0864baf975e151a467c0c5119d2f4e3558ad8963f180c39480ea963b16b46eb497b808a25ec6f649778e721782467c683083a2c7c467496f81e216bc6fc496b822208e41f649638cee113c20e8e6692bf0e2c17e892e92b716cc3dc49558e2a1f3a061c3a501860c9a4a6c5b517151876293861c919f07a458e8769159d1e6638087b68f2710542f686228c3b16b42b142c1919e142a033c3c3100501962d687b880c7147c2b2402f8b261414369402d82fa05fc3dc402b8faa1cf43e840298f5e007e59a887e801b0b34006400f838606e418f400d85820f9a005c0670056003c006800b005a01944b18799125a00a44bb83390712007c4af88331ed1007e007800b001a00bc48a806512c6019c015802d005225dc19c838900c61e644968955129a007c7a8878f124e247c49588eb150e1fdc1f383e905da0bac10c83450ed20d2c328864f02f6256c27781611af100be0148977005e00b47b844e1989e1592014c00f001a002c3cc892d00c601944b18029005a1e2c48f892b150e1fdc4b583e705d2138448d861d0d5a2f4c134820f069e3ca230ec063001e00340058799125a1e2c49587f712d60f9c60d829f12aa007c664861d099e201230ec00f001a002c3cc892d0f162484458891f150e2e8c031892b0fee25ac1f48c1b07ce0a7c270891b19ae2424175879312de3324710851f0d02249c4238065129a007c3ff881b009203242a3861d082e090c10887e69c43147c4aa894d003e03cc0d38c370aca13b46bcc80d1b49335e031830701ea0d1a664c00f001a002c3cc892d0f1624ac3fb80631369319e18385251185306e4b5895a8f271e643c9806512c6019c015802d0ae6319a5e9c029005a1ab413144e192d613844adc00f001a002c3cc8d4112591386007800d00161e64496867f00c61e2c49587f712d60fa41f3891f150e249c44e892116ca01944aa894d003e0a7c0b084cf100a200441c895b06960d140bd8769060e0c143f384150c46) (q (ReplayFast.packedGroup 6 0x2452858c3e7215f2db418f4ef58bca3bd42ed50ad8ae242ae3548cb48f3f0e7417d87b7128625044a3885f10d62cd43fb8345068e29fc6b98321001e0594267879e872f0dac1b3830906160e5c1ca8a8ca15307d431d50a78e02325460e4b3d934217a459e4db38cce36cc33550a583f618f2851c3b506c50a061408012a1431cc43e7509f8ea6177a84ec83503552d7e3538b5ea137126c4014fe58666319419c4ab78bd6303c3708ab697b71edc5a78bda854b0a947f25099860a08447ae509784f20dfa84ac7170e320042849d0930c12182c48450938da61b6c16f87171c6d3e767ce8a0d0cf629727cec6730d02283a03ec07d1f393e7e03e8f9e9f4b01f47d24fa180fa3e8237ac07d0de935be03e8d6e9ad301f46b44d7f80fa35fa6b3c07d1acd004e03e8012802301f4008401580fa00525c3c07d170d312e03e8c4a9a4f01f46934ab180fa2ac2562c07d1589013e03e804e80a301f40284ab580fa2ad2037c07d00dd203e03e880e9b3b147c6ce50918d261c7422d8668a11f01f46f78011002a004c0208668a11b17a4339861e8daf26cc4d586ef0dad422e06e81711e1e1de42a94131900a04c44084fe18bd63f82844c5ff0c0224b271ac07d002a38d2663c07d0b8a171c66350878eea136c2ab508580fa080477e863b09b63e7a841cad3150e41bc3b48348a1031dc465c507f95fa01927d1c07d1f45007e00f8ff092ef1cdc4bb4e3780fa005471b4d29833e34a283ec7730eee19ac6a482e304513a267448564a0f7154c2ab856b087941e636d86d305be0a1a83bc07d0026004400a88fca0e71b4c83986d8a0eb1dbc3e386d2a0e7182c838c2dd050d32ee3bf8cbaa0df086433e86509ccb1ddc3ba819d1cc941b627d8407097141ae00d84b3051141a603e84af00de05042ca50678efe1a643335065862a0c4c48c5027832a409a831c5df0e9a1772830c16f0369417e33f841d08d5232e2f58c0f0dc21c24310841b02ce0a843f587e5119629ec2d985a6a0bb1a34333505b828e0e1282cc673144120f63808a22906f20f441b50578432086c0f6505592561fdc4da50538b82414639087cca09f17ac53b504d8a3e0c0c544504b8dbe14243ad504980fa096c02740f981f2020a823c75d208b0a9c17b504395021fcc7f8504184460992816c41d205940fe15a837ea07b0714139503b9002212c13850398b6e1ee40c38568a06f113c3808cbca06b3fc43f98d52a0671c0405050318d221992817c41d089e40b633a8cbca0570c0c50b5029945e07a4502502781660542005c07d0022002a812c27f06fd408e1d685929f8b05cc1d84a95952a2a627d3c2e31bdf01f46f74c3d85f630f2604c6b3181132063718c808cdb01f40b5806e8cd319b43344f8d8ed23e326f6c0251bd9124e01c84929b9700dc6e54c9f8cf2327a6eac9791ba93b5637c8ed49acb14146b24c298be230a2725c6771c953e5638f8f949dd300e47744d6b8c0e35aa7b0c60b1f4d0a663928f6080871df402141c78532071a707c2db1c1d18ae3158fc49ed3072c7b44eeb8c063baa810c07d0026004400a8914a03f01f40088015002626c25b8c07d16e137be0098dee9173209c45c501d86060d2280dc303122540661ce8c68a02f1bfc56850158dfe32a2809c3130ef5404665f8592a01f1b9c3728802a01b0724335500b92960dfa804c40b09712cfe0228b3f18b5401e06e9005869e0cda801c97f067129ce22f8a72a0030e4c3d74fff871a35027f3c3bf1f053f3634486669f7b07241144fb19eca23ba756c0f302213a9e0e582069d3702ec19d4e51850a1b52695c0dd06713236695878698e30e7477c8ea698730ed46124be3869e15cc06e8d3a85870fa41f782c305dd2f1617d8348976703bc0884b85873e1eba549c5ef037218824f5c0bb1ecd279e3c0871b1789210638687b7059a2702121c3491082090a4f1c01901c1274e2ba8e9a939f0a7c15283ee853b0a7417749c18bd2193a4c5c6e10bd6303c31089538712076c19948bf8392081a050c3bf0bd219dc10c88e90c9d02064a18ba51bf101f603e8c8d117e274c04089cf0ad63ef204fc7f11b01020603e8be300fa32340408ca88123240c400408180fa1f6c4f587dd13ce22fc4e9898b01223ec42b789c10f16247c5888a8717460efc67180f3169e02041a582cf14f5027629385ad17bd02064c5895301e63b941a38305060e1f8a03fc6df180d01f6050809d0bc201f42de89eb117e274c756856d13ce16a4617407d917e274c756807d00fe02044eb8527014202742f085c90ada279c2b589cf0ade27042d48fe70142027c54949df8f72276e0c3856292ff0e246a048bf8b4a168c4ef892b0fee22fc28f8c3913d6247c5a38b111ca204044c5809112a63ffc4ed87eb0fca203441a897f03562ecc3db49df9f9a31c24edc39f13160244490891f166a2c445a387af101a1bac37383c113b6278c3db8b850e1a277a7ffc8bf1f9a279c72881010122254c41788011fab06ac1cf878b1a8224ac14f87f707dd394661c89eb07863f344f38e5116913f3645f857b1f99394661c85b713d530e63ed8c3891ab1fec72848bf917e27ac46a8c39814202747ea85e0938b1a2c3d248bf91aa3ab428f89c10142027c04e85e10b5222fc3da86ff0ec6271461c8c70938b19c44e0898b0122254c2bb869d0d56) (ReplayFast.packedGroup 6 0xeb48b284110ce2465400a8011087e247448786e11aae2a6c49387870d5238d28c8d18d075a073c1d982e507a60b5c8c385990b26053c1bc919101092fd64358bf4a32310148bf841122d716a433887610f2244f68b58d590f72250c5ab913c8f231e443bd518d839e46341d6916507be0eb48ca89b9232146562e28593232714dc29c8086a32316f42cb49b9802a00444dc8440a31b0eb40e79187231a164a8c7c0af22c1463616b82e522fe1d843e283d8a30f14dc29c8084a30310fc2218019137145fe24184d7088544ce26b87608cbb01ac03683ae88f711ec1ff843e839f19748999183002645fc8c39181039d461e300863322f9073e8bf865d2266460c00983d321e20dbc2988cbf0b2616a418982d705ca0ecc20891872246073c33886ab2311462e1ce8a1ea31324bc3dc9173128623748a6492f94c6289c50a8a691aba1e7617d839d125d073e00d81cf0d521d8426b843c839f1e743c881cea30f45fc89985310cba32fc2c985a92306004c1e983b3082219c48c3916d168b1e348b5891f168a35628c3d17f0cba44cc8c180130c0e45f41e98531197e164c20881db0b520ecc338869522ef45dc8c2ca6114de29ac3dc8b831fc145fe32e91332306004c16e82e50a6245fc30086d5197e164c2de83d8a307067c0cb8b2aa2ab2374311512fa23e44bc3dc9155128545fe8bf91818c1645c28bfc089226614c400d801721e205448b0806b22c7456c21e51338cba006c8b191330c0218cc8be8013029a067c2cb8cbf095e45628bec31305c245ee13f81d8a2f30f4c1ea8012a267458c32e801b08220eb421f847b22661a4c354819f00260f4c356867107663d848b685a922ef32648baca63228245a2899cf6106260ecc2cb8593029a0dec3ba877100262dc417283d303b235ac0ed86a9226545ce5068a5d14be1e6462b8caca2d3306450a51638cba458c34f9168a2e30b9416e86d4a2df28545348e4714dd45a632e91630906006c22083ad22ca01ac8b483d8a26719c488f916d161644ca8b6d14514dd44ce8998a62a2d7236454d8b11124e1ee43c48a6ea2d3005c0a885970026459e16b82e50f8a1d828b1c01b087e10ec300863300d6134c8b19165833e065c2cb5163802e004c5b8815105ba16643bc81d8a2c305ac0a8515f80d20a2a5f6ca6917da291232ec65d22bb023404583d6a2b712142a94b9385fa2e4a8acc69f08752ebe5d78786a2af17c43275151949a17c452551358a3e28aa85dc5c50b2d197604683130cba3c841bd90bb0c0218cc3508689224142ee00d90bb0d5210f426991349e333c648a99151223e455646e8c550c46452a8a9ca45142a29b45318a691402113c604821901e6420c46c515192861ee28a7c8dd18aa452c8a6d11f228d452e52f8a5d147a45262278c28a28f188c6048a2303d2284285dc5bb217544f63c38a6b1816298285dc65d1e420dbc89e814706f614c400d83b3082219c42c984a7096a13cc21e806f090a1a4c35685db2176076c0fb911f226644a28a2ca6b14c2299c3cc8b831811450e537878722832ab46ac5133a23e44cc89f8b0b1c6338c4535513f94be1c0452e513d8036171488984a709e610f424291378fb6176a32ec08d011644dc32e83dca2771e1c533513994de289c1ce8f428cbb1a7c2e287210cb944de00d83ad226b444c893512da25a289a899c7b7128623745ab86230f0e2982898c08d2241444e2e28721222544be5858a62a25b29bc50a8a63225707a4585512994de28545318d5d1e9a289a893c08d01160f72892c219214d448e3038abc9e471c047915121845a076288fccc314be17c452e511d8626446e3c1877aa2330ccc19c834f01c5445e2f58b0a8cb7196c3bd511585f6391a32ec6330c020c4c00d843b09a6135c2cb850706f6118432e81d88e5f1e0439751138b2614c4220843f09ae11ec28344818902444626b843aa21f132471c510d828e05cc1c2510b8ad6146c71690610bb944265518344a20f01bc2578d66a20b0c3436a86f11a4e416e7d1905a832b066c0ca8386a2070b841ee40b3832a02cc07f51018bd63ad287fc59d14a943f6227851f08d6227c44648e58ce623944e050fb862a0e1a7f4c5371fd143e61e283c714f543de1c98a36a1eb085c879c7050c9d434e00990d2a1e314c479090ef997e1662593c55701762c9a876c7610eb60b4c15386a105ed43ae3b78d671a4e3a42820c1f320812f1e28d8bc6a1d31a8484250e78ad632e2872c30b0ff1438e3bb8336a1c317ec34790df83ea2b0a86ec5fb0d1e199a6d3c1331b4d24ee49d8364a1b7216416150d98b9a153a59bcb371fe1343e38d8d0ea1ab434486a50d785ae1d8286ac19f0a0a0b94869c011002a2492868c505033e0b9400950cf8ec61d6c15982f6a19b20e440250cb896e41e2864c1710369431e03784390a9d4316022878f16c6043a861c4f508bd43062b78552a0d316fc83450bf8e32074e179875e839b074c0e68262a17b0c4418789249893147c6244f738e123dca757c4c91d5d327e38085f1193d3dae28f8f6b0f0d42ee03790b98eaa1d1c15d4e559caa165285bc531165639562c98147095e01ba41bc39d001a0f9c18f8d730466087c41b81ee8f3f0efc32385f30f3d07861ce8881126e250c0f083e914fe0a7c7c881611ca942d63ba86dd129e383a859c5370a72))) (q (ReplayFast.packedGroup 6 0x1ac03685990eaa171c2e281511946005c008828d05ce195c3bd511783d2445a8e8c6a90885473e2dd8506a3270c348c947cb8d3a1f2a8e6c2dd05ae0aea8e5c27d0db52e865d08caca3931a84356843ca38f299488a8a10a2df289c17d916ea3270c4c10451838db61b5425a86ff0f6e434a6b2c30d1ac9458e3c18b94a1af1dec6a88311010543565268a510f32292a740cb1318852c2607989f091b70b9486b47cb8d5210f23e3ccc7002a004c008891d121e1b845848d548c1b179c337911e8b170c0c75a43df860636720e7c3b30ce2073c30683df11b618a431991710b1610c48c187c70f9646fc04390d48f9742dc595827d06de1b543a0c74105751f1e29887c70f961f2436a83770ef51f1e29890b7165609f41bc86d50f8e2e522c5c60d11b618a48b883df039e0ecc338858b1d02067c8df91630d4610ac8e151639d02067c1ef860d11b618a48b8858b039e0ecc33891b320e2141400a90d58d3a41ca740c60d11b60f7c8ac87908b17236c31483df0c1a3a043e587c920e21b542c5837717293a061ef83d50c1a236c31491710c66073c1d984110ce23fa454e8791003a021c01f8041095e46cc14c8e810d4e408471a89090a3e391c5d782f905f602ec4e48d659f460ce246dd19322c6460c1ef88db1aca46fc30681cf076619c486a84290d52470a86ad183237e16a429883b31d2641c42cc86ff0a0a43541bd80150db6246c2f3860320421ef44a18c55172d464e2de88da9acb236c2d483df0c1a073c1d9841105ca0f4c16e91711aca41c42f38777029e12bc74983851f461aa433886ad232629bc5128a13238b1f7c5d551938f1a247c58887b92259236e8b191830a620f7c30681cf08223fa454e90b71656164c042890f010e09f41b78e93238a471c36a85e70d5238d47cb88db2325471e4928085010e0ecc33886ff0d522ee471a51c5839e18341ef8a9d1fd20214043918316560dbc02090b704fa00fc2988593082219c414c90210bd2459c3b786cb0f9a464c54d89270f1a2ec449651938ce2188c0ed90b8a2cf1c5436a516387be18340e783b3075a45947e587911aca41c43e58505002a16a4338843f0d524702838c6d30db21dd41bd85989acb0b9453a80848f23164c2cb877506f61b6a1efc7911aca460c306862922e241c41ef50738022470a838cd65230618343c88629039e16f48b88b2b20e6054403490710daa1c541ef4d658c1a1e443149171039e459c0cf8d65002a458a8b3c60d0f2218a40e78fe922c71a7c4dc50738a722ba40084fcf832e020c29c8594937346cc8b1843a8f231e440e7860d1372460c1ef81cf0c1a26e48c185bd1d2314c42c985951d26463c8ad4791839e18344dc91830a620b943c88e91090a120c2a9918f1656459c1ec49b9875a45943c889b92326164c6b285051f9e01b483949b9875a26e400a859908821dd48b1c06d20f11e461728d8520e518360e7860d0f2218a41d9867122c610c429890f12376053c1bc877b0f921a748e1c9250b52326449651638c1a1a748b151af98ae1e628b1c1cf0c1a18cc3c891af22c547064968c99124946ee54e919d0b25458e338860f0c6646ec8b183dca35f023416e82d7230e32fc7e58599010a0dbc0a3842f235d46fe00884fd1f9714e47e551bd924a007448e891b193e24528ddc5bd07a6458c1d98411153a46748ca85930b2e005471a851d0ef20dbc00e891d0f0e248448f892b175e2da454387f701760ce44e482fb073a3e0c48991b9801e20da8d6ca41142229948d689fca36f1e6451882fd07263b0480051b58d6e0d8a64fc51f193d3ea65188fa9140946ce2698401087546c62c9915989a610048ac47918f220f628d7c2bb00dd46b62278e66a35729bc5358a4314ce46a63cc844f18ae30a28d3cc1312b1469689a8a29146228148cfc3e113e11e462de8790a2ef44d461b89f0a2c7022c65f91649e673ccc89787891242247c5ab887516221edc41e8b9312ca266c4e581e0a25f293c51a8a6b14ce289417e851f1b2317c46c887989e67294451b8a6d14d2289c53782fd1e3317c46ce4af795ee259236bc0390dae30a44d74791839e1e4429b8539230e020c1eb47918b2a164c0cb8f33197d02d63bd85950b2602d48ce460d8f2214c48b181cf21e2053c8ce85930b520dbc1bc814706f6460c1d984110c1a0f745e8910305ae02141ff8429085a101403782bb225e38640ed86710d563c641045155a2aa250a897c1db0b5219c489785a90ce21a548bb512fa25e45b28bbc1db22ed183629885930ce20f4c8ca87c9002a247448785eb0dc2187c54d89270ef618343c38691198d467665f8401010d40a68148a16a33714c48cf8596907b20f451051638f22460c8b183df05ca466c16b919ca06f29845358a4314ce1b8481b51a394c629146ae8fc914d146867498592a33f463c2a9519d9fb243c48c78e2c9fb3172c7ec519b8f2214c40469010a32f0ffc22f4e8d91c22a6c44f89270f1a290c7468a66a2c716f48b15191869e0cd28b1c79121e2065c8c785310b26134c2009162a31b298c53685eb22591e460e7918d2322465c1d6916522fe1aa4355843f088614dc00a840500da16642c9850506f21e4417b8760a32f465c1d984110ce2466c2d4913ca3370eb42088671153a164c29b843f125a2474487869323331e1c5568c08a32f) (q (ReplayFast.packedGroup 6 0x1aa421f52298d3a02d2913c33906660d4c07149678efa1f644b351fb90d63a4610c8cd493730e341ce8a16816f372c32840b59d2202dc208867113721a7c34486a1016a14c48fa907323ea489c91191b78f1e2484493891f16ae2cd44758b111f5247ec5328a21079246da8fdd1fb1b5d489e8fa8787124e247c44e88eb150e46b47d491fb13f648960798db6a3f71e1c48f8b111ba147d65378a6d14d22854522828b8be2113c1454f33946a29ac5098a670e0232b462b8a809b5f28cc6d78a10851747ec3c640b58ce226e405b86890d423a4434f8bed051646cc05a8bed05161e3c49388eb1f5247941e48597025e3cca145ca3514d6284c5338a4f060632b42f8851f1c3d02d63388e91137202dc34f86890d422fb4145843b236618cc31486710cba479405a85970a7247d25f6ca3714da29a450a8e81060608642f88bed11112fc62f88bf097df1c045f752238ade3eba910c16107dd487e2cb921f02a13f465218a4f0e0217c47e851dd8f7247748ea521f8a72164a8eec701242d02d63c4891f16222eac2d4859723ba1dcc18780b4a3cb16a4592428b937202dc3198629011632fc34f86890d424794145521b94de29b453487870be2249c5f6c8eb17d90a2e0458cbf011210ec036828b045a486c041814b243b16fc2cb521b83b21de473152198ee2398a90bc3b9146147962988e62a0e728d41e491aa9d03147c52849b9a0e602dc31489b91d221a8434f86330ce23a02839c0b7137210e49094e818a6200bc74086d51ab6485c90c8b2b242a154c8f29077077241ca90ac5cd0b96485290cd1ef1ade09dc81152178a6200bc6ad86d521a624948f282d304ee154c7ec8d6f028a2caa740c6ff0e324254009907721a638dc71a891b1d022a0290ad0ed0da9484e2df8b2b09120634908c73d241f1cfc2f049b9816e1a7c31491b3087626e436986db1a9e135c38b8281241b16fc2cb818d0bc1482e037920981b64302017c4b5005d481e37f8c969b5f0c0c6d75205a0ee354c8695203a1820d72900c4b50b76164a1b4c5950b32171465f418386d20d8c0c1813a86c330dc4fd42c986060d82139c36906ca0b2413951b18d9e09ec2cb814100dd3a460e791b10a6216f47488592a1af00440a290d700dd3a462de87db1d2247fe38a87d2a3fb2bd44b051fb924e47e6475906ea3ef0d640914d7b90ea0c0c6bd51f1889e41ba8d8c1cf0b7a47c48d851f582a201ac0b4843b090a120c2ee51b18b7a46c405b51f394962f7c51c51f18ee200aa8f7c069028a02141434e91997e3a442e287d2a3db43340f64d6b82ca2eba4d8d01f1ad626c28f5c0f509252aae5558788a3cf0d744cc51e5a3c612bc6ad86d504ee47928f1c6d305be1b6a8f0ca81145d477e6a98a30a3b308840ec51d78642287a89bc1f103b1435e39682770da940ae0a58082a04f1f5474885929e8f147c75a4e9189fe32fa070c2ab067102de05b80e10eea14c4220843f075a01b436986db1a9e41e438b82810b7e47626ebc39306d136be1e48e469ab7182c14086d481c302dc07091c90d5a01ac03684d3087e46842cc8ba11cc6356c00b90950db20a1c2a982f31fb1328e73184af091231962df8b2a891305040a591e100dd038689b80b718a21a4c2448485194636bc73183ad0d96154c63285bf0b2a05ac0579027031a04ac3c190d701c136be65180b718a212146d7843323c6154a6d7c3ad1cc5328e05b8c510d26328c37f8719212a1c5c0098e37204238d4487821911c9328e05b8c510d2644dc24281cf0ce2328c21985531d222e842d484b51bae479c30586d1205636bc115806f05e20b9a651c41108820eb403585930b321b4c6ad85a9025e328c2f3860b0146477c7a3855d1756250c4a0888b23ae44d28f1c5bf23c547a65568e3aa3cf1b546eb828123ca09dc6d751e580de0a1c06a80849baf037c06b806f1bfa249447e8dd712592e862c98ba10b31314674986b10e2631426d7c0111c6e41dc71a89c91b5e243a8f1c5951d2219b405791e19bfa020a89bd1370cad477e22083ad00da19742cc820723bb463c19c502b80d611042a980df01aa157448a890911fa24b41da8e468caf16f48d0455d85f640aa05bc4110ce202dc32b85310a72110421f917f075a121434986ad00d647742d4855ca3bb165c0a8818d0bb93d1e4f489851376298c51b8a6f14d22854528830304321e344908927123e2d9446188eb150e188c2918c0d13820d140ef87e309de43e25d0c199231d15762ae8f4714c229ac5098a67174230227a3cf470abb447c5318a371ab235745348a150606236410c8eb515a62a1c2ae86508caf02dc32b85a9082219c48ee869522d947762d4867122ea2e0e8ee8a3514c229ac3708d53170635528eed13d0f1224845b28c0aa2eb45d4537516da2da450a8edc51f175d45b68b68f478f0e248448f8b6516221ee4605c3c918152676096899d1e8d476624284830bb5302e5178c0b1465475e43a838d19cd442e1dc8a2e851b3ebc2c9828d221547561dc8a32a2db28d41e4916c816f073c05b877123a716f401540b7816e44de24284831d891f1e2e285c70f8d408e00881509d8b16f489b4657a046164c748828d811632fa05bc1cf051a3a4c21e86b100d6135c2cc91131d8a164c0a880110e460bcc3b087bf016d0a3634987810e363a4c21e87cf0faa) (ReplayFast.packedGroup 6 0x1d840ea92449bb702d4189803d039e409c6e4876f04f240fc6ed511d94d6494c5305117890a18a43198c510d42376c05a803d2239376e05a803d0b7a0c4c2c98dc9197e09e48984dc98b261654269814700dd3146242803d016a19c48dd85a91bca3f2c4968915123a16f46e48924890b121434486930d2a314249ec5a9237e272486991c51c6d121601e8689016a1a4c8d08e931cc619c412f86951f96121421e806d041a0c4c2dd893c890329ac52f8a2309022842121c04501e6090a242c4110909353e189893d8c0e45ec1138012922f09e40ec403d8a6200f4915869d007916365348a15148a0f845004485925a24644878909222e247223dc24d05cd00f6298803d087e12141d6917f0a721dd405a8671127a11ec7b086d31a9e24b449286ff2486176a23dc1cf016a00f448b8531088201b412f843f0d5a0834242806b08f60eb48bf911f0b1a14c421f86ad0a721044338892d1232243c8958908927b14c421f848522fe3b1248bc531007a1a4c21f44e3921e12060f48f62807b1a24298803d090a46cc29c851d0eea097c2088671090224b448c891b10f6234c859844f0f1a2484493891f05f622744758ba3122611ac5ef8c79123a138c36986ff1bb5120605a825f0c6600f42428531090246cc230843b00da01ac0e78f610d4219c491e92410ef21dd41d88d0722f6473c37f91f524920d0e49e8786807b1a2431985390a6214743ba825f082219c434f843b236601ac07391ad125a00ec00e8919123600f4859844f0f1a0bec4908927123e22c448988eb17462d0448e8c79122e1b4c09286ff0346194c1ce83431e8546b605a8531236610ec26b806d00d6118412f81cf0b1b0ec492087790eea0e04683858d22f6176c39e91cea2e723d435f4ffd850a0e1a7dad25313c226cc5208a6512fa27f45088ffd23591b5e1df917284bf1b5c12f856d1c5a037c2989223016a3ed4354843d09ae1f7477a4fb5861a18a431984390ef61e5c7d247a1992e249212fc6d70a62097c24280b50a9a1e848d0843d09ae3a4c731830d082219c491191db0b7a1a54628917523ce16f42d486071f6a076c5a283bf23092d161df8b44a3b7073c36b8531016a097c242854d0f420c349118e931f9646842dd85a91cc6104433886b1247a1e0c3bd832d1ec2004c0ea81d722860bcc924920705cd0cb62d4832c8f4318cc32cc4391ac9097e36b85310aa6035c06f80bb1f5e02d40e786710f42097c34986951d2610f48d08e6309ae1964496891b122e24248dec0f3218919662dd86590eaa3bd212fc5310aa61e8406b8faf237a3a4c35880512342398c2d485bb04be0cb6496891b122e24540798ce484bf0c340f9801304fe0884179837f065a097a8dec5310aa6035c06f830d0ce2120c2198ec51f4601bc1bf827d04f224b448e91bb122a24942d48dc88f43035c06f8531061a19c421c8fa300de0dfc13e8279125a24748dd85a90b7a249464b87010d12245236bd1bd090a10fc34491bd090a10fc31980b5039e48ec7e5830d0dae1e842bd8cda8daf073c05a923b1f9646f4242843f087601ac31984bf00da18a43078481082219c435091db247a1b5c5f7c92d1236245448e8bef12491b5e186857f023e49047da86d6823f0ce408f833297df1e1c2f88bee9f6b16ec2e6924e8daf0e24920830d0b26165c28e837503b21b5c046822c8daf0764107921b00263e9c15e92490f0e2484493891f166a22744758b11150e2e8c3d78ed30dae495c9268c1d0dce008c0b28a3f0fca39147da5257948229945088f5d089e1da4837523d8b7a00ac3b88592a3b749047e5830d1ec248fc36d892d003a021c91e851f0b522ebc2cb80bb06ea0ce28ded1bd087e1aa48de843f0d26476a92ac1db0c4d196618686070026089c13f82e7070e19642c6877aa4a7302453c8c0ea4a3298489f8c96a49f004c8bd8d6d05aa1d82922c7bf0ef5476e8de8441097e02d48bf843f039e48ec7e584110ce249043568ec5248a476c8ba92470a3e447c8a292470f0e2484493891f161635ac5b288eb16222e8c5a380251812187c75489e114ca1bac67188411005491e5258a09206629328a2c3bf2289476e88f897513b2298452e8a49141a298c4878a5f23b644fc0db8787124e325c6ce88eb0b6e029c87a8493185149162c086b31ec2424c496801d122a243c018887b11a617a43c3851f161616944908927123e24a40f3880500c2230c4758ba3114e204c7c65241829a48728edca6123b629228dec69d0c6637ac8de517ba2f6004a91ec6d323c61bfc71a8c9721a546f605a830d039e48ec7e586330d3e10ec035924109ae01b435086290822491491e85a90b7616fc8de801304fe0e1c2c6911aa37b46f4496523d8ce2164c2ee851d0346491c05d923d23ea4924926c787175e249c5258a09249723ac6565247861a0ce41c491f5248e49261df91aaa48f0efc7a152459f9619c48838d4f23c63d8437f87170bb6483471a8925248716a464b52418d3e10ec26b8ec4a47f1c54883523d94d62ebc526523b861a134c1d68fa30c660dfc5a68d65029e19b413e8279233948b64a18c551f5148a62988ba10aa502d605a922d0ada38b491485310d5248e67498ba0a46f1f7c56852358a622e848788cbf0116463a919ca5d141e2684510523194f2187a917ca871d2148b605a92292457))))) (q (q (q (ReplayFast.packedGroup 6 0x3f445334741899e1eba319c781214102d62de80b48c531eb43708d7c89c70ed451740b5882200f405a8401080a00bc27186710c521a548ba85a9170518a62d484110ce245b2271c431085619c434486a10b522fb48398bbb08f747743da43ad943607a450443738e82290205ac5bd016908261ce8c5283ab3e8c1bf40b5807a1004202802f0a6e398c2cc81cf016a075410487550e7a100429b859906ea0dcc73184050b76138c00a420983aa1a5434986890eaa1cf43a98147080a14dc208867104120c348ba83bf22d508262d48411041212fc216918d075a26044db89e5144a29ac5308a43149e284c0f482fb0bd63f848c28c5311b20f441d183a5162220047b987b4875b47948c64209803608240378633057507560a381cf03aa0dd423d867108220e242d483ac88f71d5439e801b0d4216ec213c01504560b9a0eac1cf082219c431481d522860c341bf826b0c52447c2088671084e29ac5338a6118121b8438088d911e61afa213c30d06fe18a42d484110ce211ec213842d0f42466452e8a3d193e292223dc63300dd075631487550e7a073c208867103aa1ab42dd801508f601bc21691430b5240dc3d087c7192e0e7441e47c7992e494c89f47a194822cc43a0ca4d14ca196e28f8bde88f709d423d82ba83ab18a400d86b10412109c0ea463384ea16ec00a46298c6610bc0eac5bb00de005413a90b8816b00f42008405005e14dc2cc8e630b52104433880b503aa1a548ba83bf22790cb6169832c89c7196c17341d5807a100429b85991cc6101401780b5028e073c0ea830d09c6109c0378fa306fe09d415384830029138e18685a9039e104433886b10b760054179832d06fe0e247d1911d03ae135c9038760890713dc282876083ab00f420085370b32398c202802f016a051c2d4801b082219c42dd801503aa109c356806f0412463413a82f109060aea0eac03d0802101401785370b32051c0e784110ce21ac417981d5065a0dfc1c483ad83ae2d1488e432d84ea0b7c899806e83ab1ac417984110ce20dcc1be914303aa0aec03784d70ec21bfc64b903683ab19c412682e70dfe325c8a240b5828e14dc3198689085e01bc2dd801504ea0bc415d83730f060cb2017c5371cc600bc8f18014807b075401e80b5075912166118a0c865b18a43bd425f8efa1f5c66640b5865a02d412f803d03aa12146f28599028e351c3e54485865a075401e80b5039e12148dd8dc90626425a242c4111bca3f2c73184850b8a138c18990250025138e48e86710d3a1aa434887d7121e246c48a8d310dc2113c37f8cbc890b379473185a9090a0c4c3e344858d221aac7e58671123a249448a912512110cb60ea803d065a0eb62c984d30f950cb60e780b509c60eb40ea803d016a1a743548e930b320dd436c871506590eb60e780b519f2075419683698efa1f5c4aa432d83aa1a7405a86a91d263f2c355825f010e021401e91a11cc624f20eac1cf016a07541b484e30b5200f43388ddb065a47242698fcb0b3224b41ba86d90dfe1c543d0432d9bb6073c05a81d506d2138c1968485007a097c33883ac89c73d842c78b8e875b0e241d687411f9624b448c84e312111d063bb858f19490eb62088d6d075a1d046b6858f0b523ff41c382830d9e314465191be9bb70da42d481d5016a073c3388cf91bb647242698fcb125a1e2448f8b11175616f44924c3ba47e441c61d90d299f30c4c67c4ddb865a0da40ea80b504be073c20886711bb6179c3bb837f070234a4368814f212624b448c912b121d376e242832d06d2075405a825f039e19c42088ddb0e831d046284ddb8b521044889858f07020c54628432d8d4218cc314836903aa121401e80b5039e19c46ed869f065a0c4c1428d0703b10cb601790270b52444c269858f23660e041c1831504fa01bc904832ca2273f2c369892d240e2492813c5a90e2a171c3a08d5b125a2454484891b089e1e1c493891f11d62e8c837876717bd376e314836903aa00f405a81cf0ce21a7c2de8d6d09a6163c8d98b8f0b52376c7fec31506e224b449292070da9376e6b6858f070e09f4367806f02e648542a94d6d8b320dd436d4b8f86263ff23a0c5c7062a053c1cd91be86d300f42c984d323920da412f81d5016a00f472a827d0b2a05342c984b5090a073c20886711ada0dfc5c791930e8135b654e8aaf056a31443058d7f1ada004a628c92d1232243c48a89090f1e07a48f44369816a075401e8e5504fa18a436a86330e82075405a803d0b2612d42ca814d1caa09f431486d51f4e18cc54e8671155e245c496878f123e2c4404286290daa1c5449283bf2305075601e80b506d237947318c510626073c0ea87c786fe09fc2dd801283ab07548e4806d04be02d401e83691bca16640a383b083af298c9298a6c83ab075488b825f016a00f41b48de51cc612146288313039e19c43e3837f1a0e252c0eb85bb22f51f1e88f91290b521044241c38924a2120c9298a6a86d312140ea80b518a20c4c88b911f007a097c0e784110ce246846e486ad04f20dfc1c483692251120e3c7892116ca447c8a3925086d31b5c929848083ab314488b803d016a073c1b4814d03aa1ab4749911300261c8c13f822105e60b9a0eac0b5007a314488b848504be073c33886b10906376c1b48147062610443e3872304fe0dfc1d882f105ce) (q (ReplayFast.packedGroup 6 0xdfc88981990ee616a42418ccd0f9e408471a80150dfe1e3474f891aa24b1714828511786260e141bf814707a645e403782f70e4214343b05115a22a2722889c37f0ee600aa85cc53922354286067835ca13f086465682fb154a3d727f1c3151fc540e6231840e884f0814157894b187605342134ffda2e2067c5424eaf96ae307a71fc5370b2a164c0a384ab00dd35b67b18918977312642c94b3f84d60dfa245c5e10916177a160c3b3177102de01e86a1016e0b042fe875501d6434c6b685fd0eaa03ac869814d167e2e3c7574b3f876645ba160c0b70bfa03ac3aa86a1007a0b0459f8a85029a067c5c78ffd061a2d347828e3e9ffb067c757c63d1877252c7fe8204967f0b0405b85fd0d4200f43388b3f061a18f410181fb187634a471fc3a91f46441c257873f09b930ee2d485fd01d61d5400a801123860ecc3c3891f162230ec0a383a916992cfe2fe89a50daa1bfc92142c1816e17f407587550d3e1a8401e867105822a1459f8d6d861a18f40fd8e3e967f17f43aa80eb150a18f40a685fd03b6252c54886db1d5e12bc102806f06262e3c88690b7032a06446b68b3e9d5f0ad40fc8385062a24b2542c0111c690b0605b85fd0d3e1a8401e8671150a18f410181fb061a0b0471fd1630a6e14e404142c18bfa03ac3aa9021002a00444698909123600c42278787124e247c44e8b111746253472a851d0a6240e471f801d0dfe1c3475786d3220e1fb42c883a9115a0b0423980451f0e06cc06c8174a12f147c63c4a85816e17f407587550d3e1a8401e867115092c561d986ff16292a162fe8787150a18f2849c6ff1bf938fe49388eb1c792a1649388eb12962a4436a86ff162a0ecc5428e3f029a40fe3bc83869c7f2a1464ac14d0b292a1681080130022242471f891a81d71c64075493da07e08123aac4b50e2e1b4a05bc0b70d3e1a8484b40b7927a16a434f86a1007a19c43aa8c950b52424c05b8a0f147e14c49118a850aad424e2d485bb0b7e02dc5328a4b2276408428f8921123e0af45a38b3516222e8c2d187b91bf2061c2d28dd521131b9c5c24755927a16a434f86a10ce21d5464aca67148629ac3808c9518d51d5601e86710b521d5405b8a0f147e14c42a785570ade2a1605d91bd13f502de3c38927123e23ac5888ba30f6a1ee45c5870113c225f45208a111cfe113c67280b717bd1d563aa87871242247c59a8b1117462a143da87b906e6292c51082d10e0e37e42d181870b4a375474ac3a31d292a165888ba30f6a1c041b940b7830e1d9c29580b6927b24f4298869f0d4200f43388b2b153a164c2a785570ade02ec72e9089212627a44dd8a6914da28545228a010be2113c022878d124e24a444e88eb104a11cc238864d21ea043c27284c701e22a142855089a11218f410181fb0cda12ac4965093861a1a8433887830ef61e3c2ff8601124e245448e924b121132763808c9ca0e712c404350378962005266fccdf21d9403e8398a67142629ac5128701246d34be3c7891f16ae2c4481b4bef969a0e1416e8288967f299c5278a13148628944ff82fb04322cfa49eca9d0d3e1a8401e867117de24f418691f5007a34bc844877b0c7a14dc0fd892c9a5f19c4350869f077e34bc5328a4b2276147c2d2891f12562c945888b470fee16dc2d187b70e1237541cf82a51a8134be6978a411422113c6218e47124e1da48fc493d8ce2425c8498981136e27945338a4f148629ac51291ab0a3e0f0c1e0893d089e24dc5d385a5201e29fa84bc67123e9424e33890738f1e247c5888b57077e40da5f7ca9d0ede1dc43b9863d0b2616540a39073040607ec03784ab17dd41ce0ed894b204a0dfc1d991ab0f1231dc4908927123e2d5c423889d11d62c445d190d5206e27a44c289bb14d229b450a8a45144e3a0489c85f115de3f747948bdf14fe113c757817f0dce200a81bc7b7107a40dc3cc89dd135e25e40f0503793c226cc4be81e0a04f299c5098a6b144a1f7c3cc5025856a0ec27fec2b507053f465338c2914d53d6629b8015029a166a6edc7230fa537261ce8a249afb0f247854d6d80a647da697c7870e022c522c6ce810b1932f67d1830d244d329610c8a089947144c8e74c9f9aca0c3415481d498a3283c53483bf1f012e0e2f48b96968b17c43284955871a28da49ecc5516ae1e3c5338a6f14864524535492f8d3a4742479ca29140e3a4451f428ba45e247a05ac28b123500f601e8537080202d42c947cb8fba48323cac56d0f8d075e88f81d6880b16ec2df8014865b0c343bd41d791ba315430f914a839f250c5d540b5807a02d40e784010a6e16fc354869d03ae46042cc41d78ada48a20e7c03d0b7e16ec00a80b50fba100429b8599028e0cb40e78967080a478c348869d223e1aac35485a90036104433887950ba61f2c221806d036a23cc186835306fe26641c480bb03ae1b5c923851f0a8e22bc5888ba30ff21ee419f8df891e70ec41bf892f223e0be436b9147248e3d6446c47cb8fba1044216806f05e21d8437f81b52446468c8a78cea8f2b100429b8599028e259c34885bf0b7600543ee86ab0d521a742d48405082219c43e5917f0bca1e542bd877b061a454c1df91888f971f7434886ab003615b421685e500de08ac3ab873f1a5d02d601e84010a6e02d42c947c7a13e17723d0c2bb21721d5c2f0475594d6) (ReplayFast.packedGroup 6 0x2e124c6c609131938f6338878700be249c423911b1c793fbe10b870d138138f63388fef1c79446e04b80930ce2445e10c82449fdf24843388b651c96191c33885e9124e23ac48f8a8722353f5e13e806e9fab1bc47a64e3d9242384c48f8b11124e23ac4208b651c962c142f48e3d123e2c445a789d1124e23ac44885b714f641543f24e3d8bd2249c475912a9c272d9437484cb2119224601c80370ca1191e2f4892116ca107c48f8b11124e23ac4208b050f662704326803709da44a202fc0b70d62297450686710f0e247c5888671124e247c4758a8711223fcc2fa85f30ece191c02f84f11c79191e3b4818b03121edc323834c80bf29244d589d912ea119c40888071c26224c3f3883500b6017c2118baf017e3f52448c67108ce25d44ec89ab149222443db870d169e24ac3fb82ed1c253d3625784dc85db0bb47f74e13949226ac4ec89750b4644a2448c92711d624843d9818b0426193c32682171dd22244709849308a2230c0538f4d175d38f62768e3c858319c41608b249d4f14c47eb4c5d8ce2104462e803c87a30aa475340678b4a019a160c3d114ca02dc52f82c1223e1ac433887871242247c5888a110ce2445c2d4828d8a620a32895c7b31845445e5b28a4d083e249c47588411c9625f44d989e1222e2d3c894c5b714f616943f2511b8432446a88bca4d16ca392c2d29116a23719442af834aa22f29344be89e10f6619342d18eec87a302dc1e88a0f14ba445c1df87b912862d5c60c511794ba19c42c08787124225e44d789dd16ca2cd447a8fe11812303c15084cb02ce018440088a71b822aec2db8f729b8313a41fa44e78f6a250447a8b35128623747f08c09181e2aec26582a102ce139c6e083f4a22b2484493891f16ca2cd44758b111fc230246078c2910821e6415084cb02ce3bb24c5cb65166a262a146c56b051a153a7a6c5a308452ee60c684cd82d206d21e8c6710f1e247c5888ade858302dc33882c11422288c3c4892711d624845b28a5f223e3d343758a6512fa26cc4f08481238e0e9461183d10e161332160c78f236e24845b282c1141e288452e8b3f83d23f82160c78f124e23ac49088f5166a447c3808c97058216a42428c0f0dc2123c1c486bf0ef22cfa247c8f517722aea08bc5311656146c2b58f970f8e1d1c0c68169007a06d424781170aa142ee5108bf314b942e65188701146542ce06b8f669f532a045154f33811616fc6624e5791f225126d7d1fb128533be06c833a991717cc3264a718a6229c2550cb69166a400456a86df154131fe4908b3516ae0e4c8008adb8dbe32821e7c44f18fe33ba05bc0b70c5e36bc2fe86ef079e2b6c31e820303f641e425b90bd2172249256dca370dde17f43178a2705fa0e4c31e8a6f144e19c40ed8ada879f36bc37785fd016e18bc1e7863d040607ec83c84b719163ccc4964c8b8c5e0f3c6d786ef0bfa18f410180b703f61a8483c84b71f521e0c8598e57121214e46454e57879219c472b50b3a166322c48a50398a62409e06f8556a01f05142ca4fa991fa3cce29c831122350f3e05b8daf0dde17f434f86a10ce20f3c7998a4288e31fb445684709e6728d451282fd0726284c53382190792361c434886d10ea23ac1b1826b0daa1bfc2278652994321dc4a183630f6e09ac65043cf816e36bc37786a10c5e19c41e74ec187260bf41b14e61902226962fa8f1a898f085c73043cf8f1e247c58884c7079e28c2263c5fd134a2a021e7c55d0f1e24845b491fd123e2a1c49388eb0bfa266c4e58a05142e08647238349079e131c4d2c6ff134a1b52263cc970c9e084c3298ee90be61f8c0528aa1064511c62388473098e142a6d7c69f0d4219c46d791f4835306a44014daf816e1a843388dae9ba3488c4fd4daf9e661e1c4908927123e2d5c59a88eb16223ea46e88daf14ca0c0c1e4838d1d821eba6d7ccad1b5d18be317803c9ba3283c6e88a109adb0e143648fcb0b321de429b838507020a141d991c09a5f39542cb87790d920e12318c8f50d7902de05b86310dde1a8437c8b870ce235b46978d651f4a03641ae4d2f8b521b7c6978ee10f122c944908a271e332cd453f4ee1877e29ba6b6c7490e8e35b46b2816f0bc134be8b78d2f204d35b636f8671201e29bc7dc8a2699bf1dbc8e94cc7889e2f7c328851f194930ee54e80868f7f12ec7e544f3881e0212241c2fb1e31109e34f86a1016e00f4338863d084e07ec24183d307aa13cc8df8a9c89e741cc05a4483807a18f421381fb04060c3434f80b709063e8c61d875309ba13cc1c38289230e1dec3df859489e73e8c25381fb029e05341ba84f2987702dc61d83870512337c8c384d10b3130ee0a7814d06ea41cc279c69f0d4219c411580b50e46021417384ab0eae3b8205ac015204238d471b80b51239120e1868bef06fe053c0a3828920e601bc8c38085095640e2213c03d0c7a1a8405b894b084e081424187db09e51f0e17d8a1923e2280a279c205002e252c3e183d306de3a7c17b90bb0e4213cc3b047c386260e1c3e0c1472049120e189803d222e0dfc1c287530f82051c3bd806f0b221372213c6a11296076c34f80b70ce20abc15a81f91fc608ac8398e9f1876444c24181990f860b9c21389c9198e0e746b64e9f87660f4c1ea8e9ea0e741cc8ca4e9fa04238d488a8e368907252c7f186711876))) (q (ReplayFast.packedGroup 6 0x14c484a8b2a98ff139c05b8647145e19c45248787123e401450f82fd0a3e1fe42f38c7ea00b191c273824d219616a402f80b7200942562c984af00de05040a2905b121d401601e879d00de3894807890e9c4b1ab48024647849a00f42d490930c8d05663b585251e8206e40dd89c10f661c341b58363100e056471250938a622cac2c984af0cda3d9a323c6710f0e139c126805f0d5a44ac865803d0b521e74037900f02aa247c588892711d624843388647212a182c84982fd18ff0f2463f509396ca288450c8a1b138e25844cb9092a12b19c484a4647923e2c4449388eb12422cd45158a1712ca266c4e58a3111fa3bc4709884120b620043238177169e2032895c24d2256017a82dc60b0eaa416c0094e9b83b63a6a865c01b0c12432a895c03d0b521e74037912b201f14e4807512b8b523fa401e879d00de1ab43389095200b401439e873f2253176c2f081b30afd40163058755061e07cc3568d5b035e1f1c2bf80d92009425648f8b11124e23ac4908b65003a2454018891b11a621ec849c41d0bd2384c42085b5161642341519128a0b71c646ad424d89ce16a405b805f049a28bc4ec897505221acc338851714921e1c490891f166a2c4482d8a1f200216942d18900a0b728bc7f491391502424c487424d816e16a4273824d0a2f14c40368b2b1fd2484c8c7907a849b139c02f905b05ea01a42d485170a721654900814b2046425413b83ab0576093489545178b523fa417a867104620eac28b913b83e209ec15d505b8ce21e1c48f8b11124e23ac2d48fe90ce244e482d860b04f60c3c6fe91370dfe083c3db89c1242d44e60fe82f50a72165490080af0296004484a82770daa438c12a912b87b20b9a82dc2310a2f145c48a4fd58a3e286a58ad1290c8e2d3a273c5a90ce2139c3798d27028e1e1c4908b350dbe1ebc1c48d2e9233051c69781710bc1139e05b84e70b5200f433889190f0d2a3e2578f609233247c5888fd10f3a24640378a9d1caa051c58a890e92333f4413e8fd5153a1654900890f029a2a3a273c05f09ce14c429e85a91fa21ab433885811656480454e8e55029a0a4408b8a8f122a21ec48c891b11a631dc81ec5e914fe1ba43c48e39124e415447587b3172d3f563bc87750daa1b6c37f85910f6e0ecc1c34fd18c1212dc3aa80eb1eb135b6186905b00dd139e01e85a90ce21e7427387871ada01bc7f48a9d1caa051c48a8b158eea2c526b6c787123e2c4413e8a91153a245480b8dfc89cf00f43ce85a900be19c42f484e71ada01bc7f48a9d1caa051c3ba851d0f0e2484493891f16ca2cd44758b11160a224458a891911a600747788e1310822d1c8944b15850a2e3c58a86d49adb16a4118827d15222a7428b860b03e20c4c6fe81d90dfe239610788e4951f182c075801289cf00f4273879d8a323f52273c4e704b209747d24117874e0bd408b4517806221ec469912b0039139e18688531f46045c03781471fd20e1414282dd1f9e0f7208bc27d03fa0aea02fc5170e8e017c05b8a610d6219c42c0811709ce16a47cb9138822f017c3ce8a35016e145c36f8a6114ce1ac4693903502aa284c2d48117149e28d47f889310b462c4481e479d80be02dc5098a610ce23f4402f85170e8e1b7c50980b714c2299c35886f31a4e1bc45478b250f3a2892547c0b70d62299c5308a132276051c3388d6d144a07a47eb8dc9151d35b61868fa31ad944ee2d48147091605c4697451780be284c05b8a610ce2145c7e8d1390a62160427385a914ce29ac380848f11ce32b2273ca6714d61c044f2898109ce1ed462b8fd0a273293c05b8a61142619c44c089b713ca299c53586e10bd232b44738b6518ce302420f84170b4a24fa6d7ca7914fd35fe30583131afd145e28b80b700be36ba547ca4f13ca26dc4c0851f0b4617a4547894317163ff2547c85f1f323bcc4458327082e0c045474daf9426298451281e91b9236ba7fec1e100cf0f040334daf93ca26dc4c08ee118d2316642f81e08a2f02dc01e86b11d4e145a3c8c70b08a6193228bc05f016e298453386b11426145c3c88c5914691e4628d91311f46214c3c885bf0b762a147fe82830c1618247f1892c8a2f36bc28b9130a2673d840a7892c9b5f293c2d48791146a16942d18daf207b0e341dc86b313ca26dc4c08b4f0f6e1c3471a88691d213f5e7258a79223538d65b288751c9620243f2885114f606141b3903d06c91e467d18853061a2a747f48791125a12d4305828501d60e140a68e34964b14c481c80df22b5017e338805f16490b0681c806e80bf02dc35882c100be16a408b4e3d8866137271bc095012e0fb22a8cb2b1fd242cc7b3848922c1045e298856b16563e5c3e392011fd21d1c39e8169031a00f408b81b51ab61544068804080bf017c3388b249b27004471b48539f460c341c0837f028e3f5a0afc7b70e1a29ec40687e510a60bbc0af405f80be02dc35886711c7a283c6c98786a2631bc401e8fd49b27119c3388921166a446c52585a512561fdc48f8b11124e211c4bc89af13ba16d42db851f22621f948948831112e0bac1e083ed0f6e06ac1678245020e04145d78d931ed544c62d18a4a9c7b017c71e8a091386264c4ae867122571e2448f8b11124e23ac420892b0fee24847098b350b4a446c32388090fca2d3c42c8a7b05de05fc1f6511b8dd6) (q (ReplayFast.packedGroup 6 0xa3402f80050d5a29145348a6f0b5202dc53185e90ce233943c38921123e2d945d18c5d17be14743b58e810b1e289c1ce8b268b1f488c786428d80be163c51b80b70d62298c53485e914de19c47129169071a24dc4908927123e24a43d78b6511d62e8c3758c5d1d4e28dc53489bb130a27a42c08a511d020a322c7c0b70d62017c0028a6314d217a4537916912422d9462e8a6f14c645a448f8ba312423a9c2dd85bf21a628542d48a630bd219c45288e811bf21584228881302be20a47d1858e9053298c5b2841f16d222c450a89bb130a27a4513912d0a8a335a409ca630bd22d9420f89bb130a27a46ae85a5118602ac49f458f861a057c14183851ada163c0a389c08d9715cc7d7428d8bd2230c184830b16ca107c2d2880111460a343f08c09102515466ee90e50fc1145e3788a8e851b105c29f88c306160c243f041839d222852002c05f016e298c5378a691c4a24dc0c18389181e29b4146865d000a0eac3d785310dbe3fa42c9803d217a15447b390b30dfe1b3c3658331124a23940ec42978626245a146c389181e29b414687470e920ae448c8d26851b0e246078a6d1fd22a7449282850c162abc82d86d5029a1cf439f828b870e06442f041839c4a24dc02f80b7051a28dc7f886df1aba001401e85172125001605b805f14c6389449b8a371fe21bac374838d10ee29a42f48a6f137626144f486710b0229442d28801100a20a441c828b0d622914118841d186a1e1c490891f1162001414b81ec800b001418481bb03050a2e3568a15051645a2146c05f1cfa02dc02f8e25126e35743d78167073e29fc51388f714d20a345f244c9837640ea146c53d016e017c5318a690bd226144f486710b020a3471c8a4509961324746841a97cb0d7c53185e9130a27a4338858114a2168c400884b11462f945368a630bd229bc50a91691d5e249c47590f497cb29446ae8a6314de19c43568be514893abe2d18a6d1aba298c2f48a6f22d245d449084170a7e244c61581bd04e21afc3608703094139f654e8fe9124a0a141898cf9070a065c0a38d2720b5389602f8eaf14dd381e1898384962f188c58b8c689bfb0b741c04d8585fa1fe263fc2b71f3d2fc6438834a977709d41bf4b8d90d20d1258ac51b0916176c0c685790369270669387191b09150e5b28b690a86230a465c01701c5219628c876090170c745d7415985421eba02fc05f0d5a202c5218a67016e113c338815914c217a465389e5130221944a18ba518aa2ddc73f8aa90acd219677087b8909b14c42a78f6701be349c037855105ea3f62405c671177605645d544e9830e3392262c0990126113c239439792862e9432d4325869e27fa160c07b02c2436a14bc5a503c620046ee87f9036f0c742a3415f8a3244c20acc0b700be1ab4338815f14c2290c0ac8a6b036e293c53387011486232c4738c6a836f299c535870114c21b8420e8fc882b3057c05b8a6114ce17a40ac8a2513ca26dc4c082fb1dc207845fa855b111505660ac85310b52017c35680b7036e164c8d084af058106de02f85a902b206dc05b86f30a2d06de08b90b682b3057c05b8a6114ce17a402f86ad148619c4527841d09d2056451281b71de21bac91841b7946a0bf41c9841d0bd2168c0db862311b2238c3fc88650a820c920dbc9e50b4a2604400884b10520bf41c9841d0d6617a44db8581052e078c4578ddd111621dc13981851c0e04ea0acc05f0d5a16a4405815f00be13a42d48159219600f4262415982be13a41488319146a017c3568a43016e29845278a670bd227944db89810b5208c43388581036e24dc49888dd18aa21cc20d8acf02b2222c2d2830923d905667a08523037206ec4e087b309e20e5c0c28158836f0a4418c8a350d5a290c527841d13ca260411886711fd244e47f885a5125a1ba440481b71bfa20ec37f81ed22aa2a02274c15f00be1ab42d484e910171d1c3a491291a4d13a62748fd1007a1e740378e55153a051c3ba892d171e0a1482d819124221b52274cfd100be0bd42748fd1153a2abc4968dfd20b61cf439f814d0bc2064478241178de6045a274c27d1fc644ec49644c58f3a01bc712900f12590a5e20e85e90b4a078c4008ddd11461fe418087e10892202c27484a4849b44cc2cd415f816e017c35686710b02093488f815f13b2297489f8a3d14be1e1c4908927123e23d44758b11183a30a43cc82cd09da3ba4224884d114a13141e48f010dce0a5c6a0415f962a093405b805f183e447c4908b6518ba1ab43388921166a16044658a651482057c5118ef112fa27844908b350a7a40f20afc921166a08c47b380bb01ba446c0af48cb966a2d94298853d0b521b842478f8f0e021c1c4ee89af119628fa0afc92b0fee24a4412891f162224844f089b312fa29941df89fd1c262d3c0af81891cf92c5612680b700be1ab43388b1514ba44fc51e8bf114bd2c5612680b7223e017c3568671183e2e344908b65162a1b847c78be7139a445451f4b1592422d9420f891f1622249c47589e1136625f45328a41108230d45f382a316292e365258a4d13a225b488a464793a238e2273c6e10dd21eb44f0897d1482293420e85a5171a1f943fe88ab008e261a126c24d1a4e1d243a385a9016e017c35684e70a622cac2c9816b1d263d9a273c5a92251093627385a9016e0934865864718fe) (ReplayFast.packedGroup 6 0x1c543778f311fa21b5424582851c9e0044810878711a600c448d890910f600742278219124e247c28f8f6b11d62a1c5d18bdf031241bc32987690bea3c6c69084f11021393e54e80828eab001472787550d3e1a8433884270c02337c4268a9d07a60f5405a4e4f970e051c595484d8bfe180461d47558bfa1c5437786d504fa42da245c5fd0ea900ae00285bd000a122c015884d0fa61cfc3e987210e461dc4663c5950bc22fce0c68169204527ae5958f670bc218a60c6918e89170014048884d091618bc40983b30d3e1a843d886710b021e1c4908927123e21d444e88eb150e2e8c47987a113d63d7c2ca812f032e0f5c15e8629122f28c41c68f408c5318a42f8891718d6224466390970e0606247fc49eb8e7e1c8c2f0819107ad26a6253806e922f28ac6528d868c5318a450887691c8d204e38a86ef04a9122e048862f09032cac7b38197231d09562fe91710daa3da431e4091800a16f4048800514ce298412a87db09010956048800517e6299c53085e907a60f545428721109a44947af876f0ee60954527851f1506204c17d8a25153a16542c99073028e0dbc253848b00de1ac40fb9118902729ac37086711d6a10742458a4284ab00141e983d5150a204c4d482fb144a2a74595859320e6051c1b784a700de07dc1998fe504aa245a4d4c00507a60f545428671153a2cac2c99073028e0dbc1bd84a700de26a40fb9121122e095419949a994c229ac3708a251b9244745bd841113d5204e25a8812849b1d543ba84b51fa20932240c02b0ee217a43e989a90e2a12044734bf3812228d45338a610bd200142de87db1d5e293c28f89ad0fa626a4015871511ce1dc4240c48114d526b61c683b30606222c43b893706ca303c0978a6b0e2a3d7c2ca49a98ce21f4c37f8b970c9e290c10c86ad1425195e1c68b3510ea3fc41b186df1c9d18a65268787209a28ca2c7c91f150e249c475892104320c0c4d44481891e1bfc3e940918cae447c0028671109a18a40488787124e247c475848b1e390246002884d0cae024424586b08123024424083190cae447c338858104621ab43c38921124e22743d08b3516ca303c3708fe118123e3c2c747a193ba13144e6458f89960a840b38e390a7e163a048c005109a18a432b911f0f6219c452f8a6513c225f452687870a3e2484493891f16ca23ac5d1841f15de02442458a408123147c2278b83083a2f9c32882cf0e2235ac37580908c5312044268629000a14c42de8b2b1f2e488c2c9814d028e1ac40da85e10e921cfc26887d31f4601bc1bd81fd0f41191e07b849289cf157c32844c9802600544874481800a213432b848b0902195c88f86710b021ac411884c90f0e139c493891f11d63c72273c78712422cd42738bf31431139e3c38921166a2d9420d90bb1812303c7f08b05083a059c15086468993447c52f8a23149a29043c38c351242249c0f58b65116222742738be6890300142de867109921ab431486570901132600285310cae16f42c98e93135a132460f49ad94460e744d644c992422cd429886290cae447c85d84c9143e0e7453f86df007a26b617d8b26899324ac3fb892116ca00143388c09160a132c59a8c0f16ca19c47f082a102ce0e2437088f506be123c2c984990d8209ac0dd82cb04e2444c42883b31c6e2022240c4810f1e247c543892711d624841af911f0a62132452e8a0d143e0bec4d644c98b2612643c7892111ea2cd45b2911f228e42ec60786e11fc2123c5f980270996059c36082a10e0a271c264448194460e742404f1d9746297451e8a49089e147c84b8ee98ca20d043fc4d7b9472286428f8d84962b022c046872107ae1f4a314c84d0cae0014314848b8a3616f42458ec50af235ec3b8859502d22c526bdd1251e3a01ac0b48cc48c5319c47578005109a1e1c35885bd0cae447c3148d7b0b2a165c3b887790a6e3d7c89284bb0e7e197476285e10afe046c8c84d7b8cae3abc3388787124204bc88f8b651dd20e346bd4f4186060d92774ca2f146628a451586e117cd18a6490891f0c52165428e855d0ff118a659a8875025e157446191351fe20e341b2862909c53abe00285bd109a14c45958f970b263a4c2ab918f032e063490787d29d4f28347488a2e964b3a445064657964a1bcc69387490e8e001432b85bd12313a361e98d7f0109195e59286df0cae19c43c38cd792422cd47f88921166a29fc50b4be58a6216548c78556964b001438a884d0b7a057c5f2402f8c1212dc0174aaf8daa1ddc1c3484d8fb600123a9c5bd0b29195e0028cd70a621d4c6939039164a195a3a9ccd7007a3a3481c803d0a620014426806d095e1d4c557484d8e2a01bc08b884c9d1b335c358803d1d4d39f648f8a87069538963b983349a771dcc06c9190931b14dc4c64753807a1c5491f806f0ede12bc7a690710ea61f3a69cc3d522f20054008801c99af001438a85bd0fb6057c7af8cd70e92349c894848b02d2165266bc7db0e2a16f45f2c7cd0ede3d7c3e9907522e21b5425b859509120dec1eb4ba182f606aa557cba11ecd22164428798951f0ef463e49c19cba43c24a7c0db1c5924fe1dc838b05fa3282472c1471a7235b2414c579069e03640d98d3a9027253c85b458f966a1ebc2d288c3073e20140de883903d90a3614281d8816f05bc0b8833480bf44648868338800b)))) (q (q (ReplayFast.packedGroup 6 0x326c45e8a051af7083c5b2907504c93456181884c922f3a045228a01089e38d2426c5e913e6147c1edce1f1f310afe12187dd0f5615ec2bb858121260afc52e89f9147a0ed428f80f30606113c1ed42bf8b02090c3ee87ab0aee15ec849884d13f628fc1c683b50606147c54c841d10d221ac4588b3510ea230c44085a50a8e303c48b8e4d06c617bc05f82be909b1f743d5857b1a2a1e943b88773109a165268ac5e90fba1eac2bd85770f0a157468a8d7b144e27bc761c51f209535ee1c685e91d864254062832110c2216c4758f991af54256500898f137e27cc1e481e118aa3e6268ac7dd1a29424e525896d13a229244fa83b5147217a41c683030cea2a644348b65166a21d420d8ec99c9a3b241b2507583b62b3a839c30310ae3a42838c88b03c130460f0886b182141360628e879d0e0782825c303118621a47f5503d8a3e365e6a98d97128121367b28335066e1974426503b856a01ba816c51f1f8736a46a94f998a3e17a44448a9b083a19d45c190fd0c3e1bfc8254f65815e05ac0714f498cee3f8279dca2b149217a47a44f1d8cfa283275fce1f172d3ade008890e9d3747845314df38a62366e2b6854e97232e443264c63883a29123cac2af05620ce2314c06b00da12bc126921e899300442644243800a18a412180050f2a2ec463180050d3a29a43558c59944227744d789791462485c62c923298c7001434e824314ba1aa451f8a4b083a1e545d88a690d56283c51880530ce21f741e48aeb06a615ec45a87710b2a177c05981b1231e04a2575ca31060627ec0798be91f0126760798f648487001434e87951762090c51b86a9148a1aac2278a630bd2109c50a4243800a18a4121465781ba0d4c2ba899c871f318c4734243800a1e5434e86ab048625d44d589d9149228bc506851f0cae287c17e83932216078442f888b0b460c846f985f3071d195e34e8a490a3e1aa451e844f0d5628343ee867107920c0c10c8bf113f215ec45a876f1d222bac43486ff0cad2fc65fd80f3069b2fc44624243800a1aa43ca869d0d5619c41a6824312ca272c5028a2b226a266c5148a172052113c20e8fd7073a2e9c7cc85a31ff9090e2f486ab0d52090c5038d7b1b362862121c6ab12c617a43ee86b30ce210742ae824321fa15ec28485da92c725b44e889a31412286c4d083b918b10d3600285e90d521aac0298671069a28145159135145208641f0844f083a326c32889f101d2239c1a9857b025222c475b434d800a1aac3ca86a90bd219c41a68a3911e6147c6cc8868869b0f242f487dd089e3f0c81e86ff069a258c4f68e3586063cea4b1c44f0bd2109a1a6c3530af60d3445a876f005606cc2ef43ad91ce41ba121c5e90d5619c42278243083a147c5d38e9b0ff2258c4578b411405090e5048ca5075a090c4fa49638a3e10742f4867112c6226c44c8b651b2e2b4c5d18b9f0836187c4cb89c717063fbc5ef85a50f5a1ecc71a4e9b93de27b417e81e90ff22364567434d8bd2113c74d8ebf0a3e41c483788ef11d621c44a2834d1aa53a6e2f48e9b1e3a282274dc41d17020be43fc88d9115e2b3c74d85469703107419a83330176076c5c04fc38a3e3d2253cca791aa9314e1c58c52981728ac5268a4914a23d345f6c6e1208527ae20e914c92bf28ac5268a491412286c370895e8f2b27ac00286ab0d3a1aa4338862917da3cc2314c531165615b43ca86290aa52fb688f904d17da40b47e18b9711ce23ac5b28c0b20e2147c20e903b111141c61e48a2aa09b447c5f6902d207a3f0e5038a41147228a428f8fc3195940f64748b96a0770c0c517434d94563294181834d0ab62222816cf4d200a42e4380851f089e3c745085023a23e2e5c47388eb16ca25143db90d5083a3562807c83d144d4016520870114893f2689f8a629e9b29343808a5093d700143eb877d0f9a1cd401e89eb000a1f5c3be87cd1b161a7439f87230dfe1f5c88f86ab0d5219c41eb81910bc615ec7988f4d0ed60c0c502919f14513cc688f8a311e6229927a6cf4d0a3e3d2489a4f4d91121db44758871172e23ca7a4ca390eaa28227a3c44f0dc240b24f5c4810e7e27aa240c4810fa53cc652e8a4b147e1b8420e83031e8d3c761818e1f20dd24ee181838d1fe20ed449d4f1b840618f274fc4ff0975337e5328e9114212b5e54c89fc909b0ad40b6806e857f0f9c1f482bf02f22b5a3a3c4cb1e910ebe50f85e914410aae41881aa849b41a42c940b59ab6435c0424091871a28ba015c80f05560eba002c0050b7a00140488e9f00561a841268747016a17f438a86ef10991d1e048802b000a3a7c1268721224a3d7c3b78a831e35093600287470e7a093466f85fd109b3cc47e886d5150a0a14727424d8e8e09344264eaf8be21d5274fc02b146a024434f8a430d42284c5338005089e0c0c5338427185a0ed42f385f110d229ac38a8656985b3a445334755889e109e7488aa520dd00ae00285bd012200ac3aa80050d3e1a843388eaf1e3a337c05ac0b5084e1be45c38735185a051c3e987cd1d3e45e43b98fa31dfd02d666f80050d3e1a84338876f0bfe18046668e4f0169337e002869f0d4219c43a384270bfe180466f8e4f07a602d600880b49e3b19c400280910d421a7c01587551d5e1c8442691251ebe1dbc78dc427170e051c2ca484d8e8e21342134eaf8bfa) (q (ReplayFast.packedGroup 6 0x205288ec31917821b7c88e8a7ea29b45343d1515586ae1eaa78ac5771e29223649f85bd0b7616fc2d4888ca2a703cc4f9488d8b022234764514d80861eaa8a3cbdd1401223628f82fd111a1fe4461888f1262250432d8ff1240a1b7c8a38bc18fba1aa428d8bc0a28f354c52249ad85e626b2764c2fd13a225b4528838b077240d46a984cf12822cd443a8ec8a28b3da436a51439b3e22f289ec44f227544e60088015227144ee00880150026246a679c35519e544e6009801ca25f17f43779170a1971aa42be8cb4935b1aac3ae493f8412299c4d685f114d617a453085f50be6179c51a838b05fa293c4db89e51302090c3778255219629bc49f885f0b46169465050cb8dde082451a824304aa29bc49f885f149e27944c089b7057e27fc24582fd06320a441cc90cb1426119456d8d438af2146c6a14ca190021f84060832084ab1bbc3ed87150fa61d6c36982550a3646ca054c82d015126b61048a350716293c28f82fd0ff224c43d784cf0dbe1694445894314ce0c644d68a61227229bc1dc912f0bfa328289cc38b0a3e0bf43fc89310f5e133c2d2885b17ba27fc46188bd10fa27944c0904d1486113c32d8565031244e41518c68a2731f9441881ab17d5413628d85791d8926b64db89e513021b843758a6b0fca26b45378a811aa61c342db845314f526b638a87db135a1f4a70cc39d20990f3e33c83ce952b0bec54a4b838cea2e0a392c7250efa1f643e685bd0c0617043e7819f16e2386480f82dd0dba45c426a906ca2130d1c07b80f52211163e33d858e91cb2394037479f806e1e7a7c8c68118e12e9e04b8f908f871da43e1491980d22462229c453174d24d67c7893497df0c345f750c58d0a4312841c219210544ce33988409dff0c3477f4fef8cee3fba64fc06d193d3f3e0cf8fcea2630c4c8bd50e18036438287ac5f121e941f600d907ca25b15bc4a74e8d8e5a3a32895c14723dd375e17e8dd69a1f1e04687505d8bf641726e0c5310b3135a63058d689afb0d7c6be44c189823702894c50108bd41ae046906a87eb13041fa4ed58bf63b52832c30d20c93e6e0c68f9a9eeb10047ba5121812a025c1f74c318bd230c2382c705043a455a245c6ef0915447649b855d1115446688f88c2a22b1dd429b8ac2a227309c4fa510d946e280474090e58606215c61350db9bea250a86bc3211b0a216a7d0ca33146e28c485e8a05077e19f491687989d5f135431b4c158a563052742c1fb1f412a560628a9495b73a1448b46298af63e62104c2090c522b6c12187dd15d63cc479c8051217a4694628c051217a1634789886b1d5e0c0c62850bd84020d4485dcfa120f309a413282f3045d3abe7578f1310d6309a789c3b9071a220449b894307ce3fc43db82e90dbe3c4a757c9fd13e63abc4f64f398af60d4c3d54adb8efa259c3ec87cd05ca2b6c1eb4c11818a22cc42f8b4118220c9a738c959131e26fc0f0886b11161e7c7c144cd8bc213342cb46298c52082248bc5fd0dde18dc31c91b31ce118a61218f3915d61f742ae8629146225e44d789dd14962884534838d076a413428f81e1122e27ec445885f01d215ec2f383210f4602ec3b890ba9f330d543d54629a0f21dbc3b88629212a34240598f9921771f742bd87ab06aa014c09281b321672e1c31b91b30b2542563b88594a1271bec31b42bf87720afa314c7710ede1bbc74286290c6e18e421d894b152141e63ee87a50f4615ec1ab8e851f3315747cc9075945628dc50b896b13e13e661c68f99076a147c7b88c2710d22da44898bdd14453dc64f78a0112b2263c4df89fd1ee207827ccc96d13a2268c5288a1b076a27d407989169e731f74121877d12ce2acc65a87a50e4615dc2bd83d706ae065c2ca87750a7214dc86f80829e6317f437786370c7246cc10181fb20f13a162fe86ef0c6e18e48d981ff03ea41e271ad1b30c6d38460fd8ac29987478c7b486da98b30d4c7424c1183b6384256dc7d71b161df41218ab30e462ec4669822d15b61dd43bc85390a6e020c0fd8ac522be076256dc1970b290f6e28f85e907b5257e20e9252922f0c0c60848b786060e4c45b42bf871a0bf48264209857e257c48b8a31145e44d42f48adb0af60d4c1aa8963142e1574502820914512b6e51889f115b628a4575c57712c52b6e20e844f07c22fec50288bd06a222c45a08a16922f0afc4af87dd122e29741c683b50606147c5758adb153227ec1a9835512c631645e58a6917623cc256dc38d10d221ac59a88c30bce330c5d88a6915b61eba575c5770af628fc4fd841d116e28841a88bcb15d6283a48bc2bf12be245c4ba89ab13b20ed4181851f1a2a38d41a9835512c6287c5068a3d1d22113c435842703c2447c5d88a629c6b147c68a89f901e62a64437888f0aca113c4b18a3c9a2b15dc2bd8a3d13f2113c79c8a98922f0afc71a85e912be1f74121851f122e0d4c1aa855d118621a447389631f3223ca48bc5e90fba090c65a8963122e34524b1c7dd12c538d615f895f04861f742bb857b1a2a17a483a8917922e0f2471a507592ce0ecc71ac3031c3f147c2f48fc092bf292c5158e350fba257c70f89638a36176a4afca4914560d4c1aa896312be2ec45284e358aee15ec70fc58121250afe12182bf146228ac51791350fba1eac2bb8a290af627c40288675089e17a40798bfb07c2) (ReplayFast.packedGroup 6 0x19d4744484d909a25e44d789dd144238644fd484d8fba345470f884c81cb053404587dd0d5618a454e91bd01f61ccc0d081af1e121e8c2eb87cb1e6613543ad40818fba1a747e885bb0b7e020448b898301ca2efc5e882d705ba2df43ae86fb1ad92efe79181471eca2e1c64f806f0a322efc5be4f23861a2d341c38fa305a62df2072c5bf0d3a1f741ab91550f4a172c0728bd1158f0b5c3b1491781023f442df85bb0b521a743ee857b1e721e8c48b876f0ee23c8c0728bd105ae2df43ae8b87028e16648d984bb04ff006c6e340e58ee61dbc0728147158a409480540e58ee61dc43b7838704fe16648d98dc681033f442df85bb0d3a1f743148051217a46dc1798b7d23a2051c04083891bfa1dcc18a87a301ca173c0ba40819fa216a43ee869d0c52014485e85bf0b7646dc8598c3d158e1da43b5808112da27444d18f3b1435020617d89ef144202045114c3d94a2289c61e8a00958f3dc41df8ac717553dc628f83bf190e3dc44fd50b38dde17f40754fd18fba45947e8808d0a260f748e98d198bc22ee40da859502e234627e8d1651fa2474c85989830fba2a747a891a503f6080c8ed4275953a09fc13a91db9c7e02127a8cfa3075214647a84983a27644e48108f871306364a859d1d30d3a1f741ab90b30f49474e34e87dd0af61e8c859c76f0ee242540a390b29fa33f4434e87dd0c52014485e91b705e62df48e8814719894746179869d170e01bc4d681ff1f4e098a8dbd13921a63e1c4b589c89fa31f748ad86ef23663f4421d85190bb615ec26651658d3a46dc8ad91bd23664592791d13921a600540088013227640846c9891d0a3e113c33e8f2286e72e941b951c9952a28028e3c85b18d14716849863709aa01ba8e1ca69148a40bc53151c1873a289a8dfc02d07d146f67ac814d153a2e3c0414f598112022c7ac51b7829a49042ca8f3323661dd475751af9e9a292a8d6c97d1366278440151ab92ea26ac4ec8802a34b0c3491381471bf9404e30090129bfb37f41c251a38eca1d6c16c82f6a00b28f451f90050142281a8cfc7b718ae30728ccc6e11445465617982669cd70c4c7354ac793ea286c1ce8ac6a3270efc1a350bd8d4a42f28c8d1af1851463e15c83b0a31b136c22151898bd22e0633a8b80810303cc0408cfaa30f1df43eb8cd2a20b0c1c3f34517861a182c1429183220a1c5c009814d070a145c7d1518581ee37e28c1c719050644128c0c3d1040e0ad47f1517b8a723952674c6f919d145d62fe830d03f60a328b7c06904062b128b5c35322d545b63528351210945ae1868fa31f4a0cd410180d900dd458e31e803d0c714586782828899171144645515f948219f4508515b8d3a365a886c3bb09251e7e17d879f1e75171e2e390bb87aa1f42838c2fb17b9416e6528fe6a05b1df412f87d7224a34e489c85c71b153f1e7e38ace9d1b0bec1df91089c9f0f54727439b9d1a0c540a7839a9c9f05345c78e4e9d6f0f4c8bc83d5002a3ada727c0890b8e393c7acc4b71eb13a3639682831d1a182425b86dc9a730f4c69c502388a210827fdc5e91e753e863dc87b507661bfc6bf4f3b85f60efc8384f318c123fea789ca4b14923d3451c83bf0cea408a764c4b7050a020a739c5770d461eaa628c0f723d5223607b80f514f900be0178a17041216f462885bb0fba1a744468f3914523cc40288fa098a308242de8a2b0b7616a45188a2f0bd228dc4e5896513362234514865b0cea22f45d285a3194e2cd44a1911b1817019c3dc488d8d52255a017c88d181600ba624c6a51df9302e10485bd0b761f7434e8f3912ae3cc462849578fba15dc28d87ab00fa3eaa0c1c57712ad00be0c18a4b14ba08242de8a690a3e16fc2dd902113ba25e44d785a9206a168c2d286df0dc21bac4008a6520b600bc04280a31e5e31220c1c88d041216f460585a903061da42f485f114c627644ba90350772354c2d185a512822cd443a8e4d1201060e60582090b7a16a428f902d0fba44341818f3911861aac4348182981708242df85bb227216f452885a9181640d43ee87190dbe26b45e08f3a911b08242de85bb0b7e16a45108a1b139239cc2f485f1075e22345114e73841216f451385a9205a286a6d4c2012175365e2fe8e72989328c46d491de95b731044fc493f894a24fc2de8a35149e147c53385a915b617cc2fa8a6f07720e2c17e89b713ca260481a8d53099e16944a1894110be2cd443a8e4d19412b6e6cb8a6e894b24fc2d485bf0b7616f42528c49146241dc2f485f1145e28cc5158319111b223456d4c498ed216f42dd85bf0b5216047648c4912f227748108a69057a485c81a87b90b4616944a08b3510ea3934760880910a2071a624c5810b5216f476483190bd217c46248adb9e26456c34e8adb23aa4474520515ba21628f488ec3970f713c4e5318a6d0d3a2b6a624c5a90b7a16ec2df85f10bd2179c18c87dd0d523124789903d0dbe40d281ec5770fba1aa43d5851b17821d9431c8013055e095c1024f138bd21da44ec89751e2621ac3cfc79f1eb931268698a6314da22363778bc0894b24fc2de85a9094a292c518903d14d120563558f98894b24fc2de85bb0b7e16a4446913520ee28dc5158581057a272c4b2899b223a28a4227865b1892114c45e8ba505fe0c044a185a30f7233ec1e187ed14f6229c3f184a50826))) (q (q (ReplayFast.packedGroup 6 0x5ec119834a888719c4426808d08c61b7c3d7838923163f8c221900513d63c4a221c15f08861e72073c5a900a61f743b1875d0ba6172c36f91550f461dcc0738fe307121d5e3dc87f30f5d13ce13a85a90442023423180e500a602043ee84f30ba614642e58757011a45543d187730f36039c00c87be81cf352c0928d0901ce05cc6fe479b8ee61dbc1418c4a89e709d42d48221011a118c07280810fba13cc3abc671080a21348028f131756246c4a144058506057c2eb892f155e053c20244f38ec61d6c16982f10bae39dc37e918f09aa136c1bf8fe30eee1de418984f28baf1bc46938443028e43ec20242758442039404087dd0f3619c413a83b3109a175c8bf87490eae401478986d71236245444089430dd61b843748e37169e25f44d98ffd14451d5e04684630112356c4c68a9d0109175e42683b311b61b7c2eb90051e261f2c36b42758f3619c4110808d08c603940408a9d0f8e1d5c28c917f080a21348028f130dae246c4f5893711b22b4c88f808d04ea0b9c115801b1a0e12ec1c485930a3a1fe460787c314c9246e46e8c5513d6452a3e3c0890f8d1e6e110808d08c6039404087dd109a095c28c84430f360ecc16b82e10eba1b7c48d9005122a3c4a48dc6f322f61e7248ad11f122e2f2c3e5c41d229e250c49b8a7f201e1eda3cec089011a26343798085041a182c898479b84ae14643ee82751236051c03782f10eba0b9c8c78d07045510166bf898d0109095e04487dd0ec60b5c3e0422181ca02043ee82570442101439f8ab10e7e1e6c3ce4405810203942028257044219c448a85190a261d243e583dd00220054009913b2042434c42983bf2352247248ac7dd122a2ac61ee87c0935b0adc65e49158fba1e6c0a6830d122a2d341c3876107522ac492044058102039412b8221080a26b439f83dd0f3706443cd49ad880a0204072825704420f740c8879b01ca020412b8221080a0f7428c87490f95245e4ba89ab13b2245c50f4919933e27344b48a19122f147c79d47cb829a2a749208f330b2a3b243ba86d4880b0204072825704421f74202873f0f3a1f02202c08101ca095c11086710f9603940a6840505ee0ac41538382909b29a45288a4514c6289c50a839d05f638723e5c7cb0a12144c264913b227240844e485e9083a0bec87e47cb84ae1f1e3ee87c19a3215ec2ed465b9a462ac400d801308c2328a2ebc9191a4d1016072808104ae2a7411087dd029a46f4202835701f606840d78f090f4e175c3e5876109aa3cca202c57b03621f1a12bc5a90b7616fc20280111b26004c264913b227240848698fd70cee21ec01888d30bd2196c65385a3174a250c605422181ca02043ee822104ae0f74045814d0f821ccc7ac85171f9d1f0618690cf0a323e8c1c29047055a34bc37e42578fba088479c830d01ca020454e89150f821e7412b89828f830c3468b875d1f46214c37e8e77056e489a110c0e501021f7442683570b1a1e943b889170ee62a7448a82210dfe1e7412b87c0909b039404087dd0af61e8c3b8884d122f32541ee484d8ee6213448ac2f7054e0ac41bf484d953a088437f879d109a1f04869484d8a26176a3e0cd9309920284810479d811646f43994221a19e1d742899095029a051c6c980150026132481090d31392349c33b909f123903963ee86ab0c52014407285a90b7616fc11082f30f3a0d443d582670b960b8c3b1479d8fba1aac31480e50b5216ec2df822105e60144040879d07662f4488182dd135a1d8c68b82630dbe14242e582b70f4601bc3b98147070a0e2461e87c11436340c65547c18a3e245c28f8c8713f639c44f7479d85e616fc2dd86ab0fba1f043d185cb0ec61d947d3879d04c60c4c15b820a8f830bcc35587730f3a26b468b87c10ee63c241c382831ced088689d91392042434c1df911c81cb1f74355862900a20394179884d06a2099c134822103fa2a748ed484d81ca0bcc04487dd0d5618a40288081109a0ecc5e89103135a1d8c68b82630a12076c15b806f0dfa051c72a8d2f0a3a1dc41c487a3177e29a45288a4514c6289c20e86750bd22c5a426c0e505e61f74355862900a2020448a87a31236051c5dc884d1a4e463c4bb87630a1209d41bf82e70ef20be4107859309322e045258a4d1e9a2ae25c0d11f170229a45228a63083a19d487e4b81a23e147c46188691eb9213617987dd0d5618a402889ad0dfe1c643ce877905f2164c24c884d14a235748e1484d909a293455cca491572286a426c51f077e213248dc275207e165248ac2f30d561dcc3ce89ad1a2e42543e0c14700de463c5dd479d8112023416f8fa7070e0dfc3e0826281cb1f743558629010203941868cd306a21dc464a8a9d19b607f40f98e3f121e007448d89151ea217a428f8b8081cb1f74355862901ca0f748db82578a263462072c7dd029a03940c882570bc210fe28c8f3284af03940c883b3029a1f7435586290102095c3798d27049a24642ef8d2f0a3a142468a425781ca053484a82568087010c51342579eb21f74355862901021e8c3d2843f05ea095c127824d153a49047e787750ef23b240ec443f9eb210fc3ce83b3029a1f743ae87650a1216547e791b10a3a1de41c28d1587122efc52891c9144d2efe5df8a4b12da27444d18a491ff6286a5dfc84d122f0bec4f78a191442287c079844f083a) (ReplayFast.packedGroup 6 0x3a3a70ec5bd1c0938661de8aa29c0b2cac0a685310b261f6c6b685190a2612ec81b8ddb87a6376a6b6c7db16563b142f0856f17710c966168c27064a284a134c2f503fa09a26a5c90d0e21351e5208b8314bd34e630081f90c7134be3398d198cf228f2545c78b076a2a2a66bccd70f152ab66108aad211934561a790849a17052c2ca4cdb8fb61f42539ccc514e6020a662c6050c0e020a5c4cb890cd132de3c0871b0b7a329e3ed87cc994729ac3708a60992b462c8eb4c878cfe1a045034c3d844a437261dc4590919302e878854e977f08943344b898c0a117a5c0c77d0fae36b25a9c71b15652c8605d8552871f17a417d906f03d20e3a578c5e9152126b63eb89ac95d70ed483b4acb81a21552499c38d126621a2563c57116a52ae62ba8356956b3a4c31586d8935b26b42de8bb0955f0bec557462b9d2618ac36e49ad8efa44944d64ab18aea3cb2557c34716b22fe2548c9670ed60f824f5d233146126b62988df30b7a40422e2c5c50e5d26363518af09307259c227876717f5259e227821901e63ec483743738d220dca4b1c7291f25257e22f84a492332b0c6e3820500da10ea48ac7290db9110e017877f0442110c3eb85c688870884017877f0d221f5c12f912506e71c6c8474221805e0a2c48a86050c0e180c110814d033e2462110c02f0efe0a2c34887cb0fba16ec1b98443002208841698bd4888700bc3bf828b0d2224543e587dd06e61e8c2bd87a50b7617ec30386050b523bac4928085121e0efc8db86e10eae0d44221492f9cae1b0a48dc3dd119d24660448083062a233a48bcbd7002513ce74084f2922b0a2c017877f0d22238448a8bd70b7e004a48ac02f051616fc3bf869111c21efc48a85d70022123c11049158efe1a4447080150e3e21343ee87cb0ec5238628085050cc9233e8b08386909b0b6416a86668f97172c2e887a2891f0b6c16f8666851700bc14587dd0efe1a443d185770bf6181c302877518762a7422f8eeb007e249448786690dfe123c231c94115a10a2e017877f05161a443ee851304ea17842ed84630b2d174e50f8cb713f110fe5138cb714010c7646e8625063a222a145c02f0efe1a443ee87cb0ba6006c1898bd7002605343d18577087e117c33581d105151f2e3ee86910efe1c4c65987f31c7e1f2a3f9c27d0de61b523e5c7a30aee117a28bcfe10a2d110e1c484428f8f01ac6a347c18a6e14e42eb47bf894a2dc455a86668f3b1af472b87b68ba72a7401786910efe175c29b85d28baf00fc020866a8ba7164c2ca814d094a101c020458d861a2af228bce05148113e617d8a1e89e729445228a27142a28044678a62899b116483e44a58cd63e9c332427589fe13ec33242098b2e33142698eae805f00bc3be87d916c200bc2de82090efa1f643e686ff12ce0f541e98275205a44945d8913b22f20054264801120423d1c48e4275805e16f4104877d12ce1f6425291250d3a09d42bd8cb4894b00bc2de820912ce0f541e9877d0fb21f342028051217a260c27f84f9099910161a98aca84eb0f541e983b3139234e413a8f8684671f743558628810301b472a402f8f0a00bc04085770fba1aa428d84050466255c2dd8962880b0dcc2df825b8322178a119c233010215dc35487dd0f461dcc3b787ab0a36129457585bb0b7e3eac20286a91a16096c8db87630eca0b7c73b918f06fd12963ee8aeb0b7616fc81e8b87028e3c540b883808467020435487dd0a3608cc57585bf06e72f4456383dc846702042bb86a90fba1eac28d823315d616ec7d58373080b45540908f1486e71aa4685825b236e1c643b1436f8b7e395213ac39d1529095e2878457206e473a119c5bf2379088618a8b8881031e14040802f894a00ba0afcbcb04ea28f2073c26b05cd039651e8a5d23e22832040c7dd01020394110808901ce0c340af871905be0b941bf83891f4614643e085a9046619c41b942338fba3ce4119858c82bf1f7404080e501ce0c3411082bd04ae0ecc16b82dd080a19c40af836f0a321d247d18d6d052247340ed8517223e1b5c8028f13159e23644708b1117462c8444f87b9169e147c2db85a51d522d0c3d085a310050dbe11080e7010203943ee825705ba0b5c202815f0ce20c3446d86df06de16a41b984f30712145e5348a511d022914531858d06a64622279c6d7200a3c4c20e81cf83ae073a1b7c30d06de37f42ed85e108c715ec5dc436f9f460dbc26a859682bf460c28b815f0c123e8c7f18084880b345c3ae8fa31ada3f8c03489ac84af0234231844307123e8c28c87c70b52095c338840506e70dcc5288a4514c6257c53643738dae4014789841d1756494c1b9894284af110c7d18519061a1f7479c825688870c345a6837f028e053c1e8922684af163404684630fba095c3b1875b0b520b4c2eb837f071208ce8028f1304662f2c13acf1d14b908ce36b841d1f69039e11080e50102039c37f8719223e21348028f1304662f2c48b42339236250c56840e78442039404087dd04ea16a427983b305ae0b8416e884d01ce19c43dc8943128223744358b35173e110c7ec85d30466246c8024233857a02240468d5b0daa2a442f3876f010a1e9c7f183570712040411945d39496416c50d42338eae1ee426789470fee250c43588dd1232245c56785a50dd638dc1f383e90fca20c442a81ab05de)) (q (ReplayFast.packedGroup 6 0x14cc29a8924925b10c42ab47538ae24202096c0df06a615d4845812c8d631d9c548465b8b8e32ec01745c78b7a08847858351144e29441aa8a01146e17161c58a948b7b2944287c59d14b5103618683351f4a037c15b806e87370efc7f5832590d6078212ac20f0cd105ee0be817b068d093613886c0841329446318a62816b3e4c527405f816a017c01785bd16a5017e2de805f04121cac5748ca6841309342de805f0fb6095c05a839b04aa24fc5128a350606090c3b987710ede293c28f8a67076a08244348c2d064a284c8428a610bd21db443c8e0a87371f6c2de805f0e2a1f3212ac24d00be0e6c206424d80be16f43ed824d0e562ba43e6424d80be1f6c2de82570a1e090c05a87150f9a3d7c3e9876f0ee609542e2824d247e2dc41eb859505ba0b5c8b8812f028a1d8c36f8f470a36351c0ec8d2f0f0e076c4908b65159a35b22e2c6f3137a1d72287c5bd0e2a1f347af876f0fe63952159c2030c71095e3c08cb082f3143c68040798d1e3bf202fc5bd05661f6c39087d322ba1f6c2de82b300f21c843e983b3016a293c892851f0ee21dbc28985c514ce022c5358ddb1f1a2a3c02f822d1426433c358821904ae05e417d8a250b8e07dc8c0892c8b8f01b414b8d651f4a4284496417992262e3202fc0790fb60acc89287210a261dc47c68a8f14c2328c0348a6b016a293c28f87730b8a299c2f8808b1bb60bd43b187610ce21ab432d82b705723e4c02f8eb505f6289202fc0b51fc6017a0abc17902ae38ba159c0791bb62a143ed85c7146a0c0c05a8a4f0a3e29ac65b8a670be2222c43b891310d224fc51285bd04860ed47488c27142627fc0d88bc714860f6c5308201222a382a0c0c0f3069219142b24079856616f43ed8b1505661f6c0c08a33060602d452689e1136625f42de83b50f164154490891f166a21d41048a87174639347af85a300f21c6c532418185661f6c6ed8cb7030108262de8f58830302d42de8581030208243e887710b7a1e2c49088750ea63c8c28d8cc68ea716f451883b51ee1082605a8581030226a437f83b31e3e147c3c58921124e247c49588b111d62a1c5d187f716863aa471b908d0ea61dd410485f11f9e244a104c5bd048628c41818209223126a62de8f5f0fa63c7c2ca42b393521f6c6ed85c7123a17141594f8d8b7a3f624d4cddb0fb6411c2e38f8d056716f40028513224a1c843ad87630ee20acc2f085930b2a05a44d44f8d816a408489c80150022004c2f8851f11a621ec018878b1b3a248449388eb211a3e342288f6d01e60d047c386510cf2413489d508d8b4a41f46a0839f0b46201283ec6e50dce20127e7c51f1f1a3f3c22883411ed9247600a80110026247283bc1ab07d92a3e37d8a8f055e1d827ecc5931fb216522e3c5bd029a42542e350478b7a31ca46fc8c311be0d126edc5bd0fb61cc405a8ddb208e293c5358a67146a147c2f88303111621dc3918f5f0fa60ecc70550479bb616f43ed8731048641dc39187d319b20b5c82350778b0202d42de87db1bb61cc4121818120ee1c8c3e982d70ec6146c3c58f238a3e17c44908927123e244c4758ba3060628a433c844f1e46425a83bca310e461f4c16b905b871a411e419875c8e631e0439887cc9bb71f6c2de8dda951f1dbc8b140798a3e36742f985f51f6a01e4547503f880e117a0a8c5950b2600440a884ba89c328ac68184e1222540f637d875ea07317ec3448664a06f088c6874ae98ee22ba2816c1d1045140462f58fcc9f6b201440087e71f6a03d4773500b8c0e26627fdc2010c7d060651583b503013f660a389a89fa30aa414443df8be20f7a7e7c655068a11447c64fcd85f63672031c039006a018a7dac80d0fc203d46bc4fb1883a2eba7c9ca43083a29827b8c3031c153d6643a8e0b871a382a0c0c96d13a228ac526838d0f160c0c490891f20aa350443a8a870dca1b9c0c083649ea317ec7e64f479fd20212799ccbf23893cb656281ff00dd3c8e1a08650894b1a2c2fd84a492c7180c34c896298a3147c490891f11862e8c2fa8e7918a237e2483c7e7120d3c761078cd49e2734bc51f8f098cfe297257dcafb1cf134fe5278a4d1a7e292270cca35226a2bec2b04bbf8a561dac70c910881cf0ba4073469b8d362efa762c4450cd102d605a85bd1d631f6c7cb4eaf8e9e0b4c36a4e719f3a1e22192c32514692d8e5b1878a9caf0894727c04d04c538fe34980049c3f1c6c3498668992b13e464a4e1d938e3ac44e14dd9809a3eaa130c35b04c12f9635390a897771a342fd909282a301ac255808302a12cae0fd8dd895070f4c5dd49ad809e1242206ce4f150902d62de840d196e26b42988b2b15063fa42c984af0e2a1f6c00284890f9a1dbc70f8be50dde02d470e4e1f8fe642da070cf6901c112267f485930b2a12bc0a08d2709112f9629891a117c938768a286389c0b1dac1b24d6d927628ba6a3c93b14612fce17483ee890307f4131440d8a6216f42c98b2b025e26b420687db1ada38142898a35197e0e3418183b509020d94391887717e621ac2ef8c270ade27fa206c5310b7a164c24c8cb71c3a090c70f87db1ada14642898cbf097640e4240840d00de1bfc8b7911f0f16248449388f511d638fc55d8d4714c938fe52e8a3d0cf22e5a70fce1d0a6216f42c98b2b0fb635b42898cbf09021c8c5f985df0ade) (ReplayFast.packedGroup 6 0x7420e88af20420bec1ed48af8a42004c00a8011008237bc3bf866b19a6179c4e487a505f60d543fc8f87115e3a8a599c013002a004400e80411bde017c017822121a61dfc3348cb30cd623f45758cd30dfe1dd418189c90f4a05441c583550b523e1c3de8b3317b9314e00a801300223404487801d0082364c66388d700be00bc11080e30efe3cfc47e89c90aba179c6294cc7802600540088cc69afb00bc7e94d01802600540088041196e00bc4eb8cc78b3a00724c1c21905f603cc4c18c4f17892fc62bb8bf0997b0efc17d8a8e92e71d4c4b94bf18d5221225f4c0db03660492584c68d0cd12b7600a801300223d2a2fbc5290bee230a00fc01f1b012af63bf85fb1e6a36c24abc04f092d1a8e7d58d830bb501f63bf85770d46146c3ee89571ce6023403e90cf0a06125253cc8011df60eec17d8305069608548f6492d893a1c0c35e491b8a6624b245fc9d500be27a2317c62f1be5215e2b68e2c8b1b09b41b1453b9402309c51b446399661c4c83686d286530ecc5a642298eea14dc29c85d7044636ca07dc60507fe3cfa071c77f0d221f7461980e30036181479f840701f61c4c3338229091e1b7207dc77f0d221f7461980e3003618141948f3f08121e8c2b6857708f203ec2c6846286531f74348877f0e36199c11482e11a021f2c3e9428b9d02017c67840fb88f21a443bf87dd0f4615b479c828b088603ec89a838d0a3e293452491131d06303a07dc6910efe1f743d1856d1866038c00d86051e7e111414584431e72138423c85770a761174203801906521bfc38f8015243a04bc0a080fb07120e349138a2f13e228a45848a0505f23fac20e868317d10ca63d88f0b1e7e1114333820f045235f45f8884d126e0e343ae82d58dbe1eba145c77f0d221f743d884790f4615b429d8c3301c6006c3028f3f088a00642bb8f3919e20ca416a86ff0cce083c114884d1a02345c3ae85090dbe39dc65e84e1051637fc3d7432988f21f743488f390efe30cc3d1856d01c6006c3028f3f088a33c43d8853b00320ca437f8667041e08a44268d170eba1bf473b82b9197a489c78582f910ae0682194ccf10f620ca445f83bf15b922fe5fd8e790b5a27da29dc0e30efe1a443ee8c330036181479f8409157a1e92194c3bf17d90b563b483bf0f6e250c4358ad71fd617ac4fc428b871a28bc5148a05226a2c24341841d1d11038e348877f0fba1e8c2bb8c3303aa038c145860720190a2e3bf869108f21f7461987a30aee075407182d50e361bfc3d2832f06520cac1e88cb30ada3ce41038f3f00da1e5415b87751d3e1d943e585930a76162c1458bed071a1674516458b870a0dfc0cb8bd08a770ecc1bf8f0a85ab19943348607045222fc16a82b70eb9075622f90c3011a382a071c6910efe1f743d1856d0aee30cc79c84791966038c79f87750eee14ec221858b03aa1bfc38e871f14f2233c48d83b30336020c05c80bb17da16747918cc697db29446818a470c3a2b7657687b694f33d945dc8f0512ee06642e441d58cd208a416a82e105b6345c0ea458b8d221c6c12f82290cd114ee3bf86910fba14ec38d8ab30f9e19a42e182e107ad14ee3bf86910fba30cc0718f3f0eee179c65987a30ada15dc23c828b07120ce405d838d145e28a45158a05146644d43708adc851711e4348877f0fba1e8c2b68cb30aee30cc1458a2f145228ac5028a331e8e1b84341841d14f10a2e23c877f0d221f7461987a30aee15b465984631e720a2c0978f3f0eea179c29d858b0cd208a416a8bd50f961654678458b8dfe147c5268bed149114ee78583030eda222c43889430342083c80b866888c729141048a151d0229b451b8a631aba1a0c181910085173c2c7a0820f0cd219ac37f85e701f629141048a151d0228dc5318d5d0d06162a07dc463166a21d46738f4681c71a443bf8cb30fba1e8c2b68f3908f2005c187860701f61994335871b0e3a3e9c107853b0b7e0a2c1ec80e306720e2432e8a8d243a04bc7a08f0b877e3c2a7a0c1a110d22cd443a8f411e8f28bc6078a328343361c584834a81c73d94071816f034114ee348877f0fba1e8c2b68017061e14ea791ca530dc2295a78fcd030695331e6788a53148e282c52b8cc714753c1619c8d65074e3a1e28c91a29c5f3a045008c41146d331e2f58add883a1a0c56e453b8a76448a23cc6910efe17ec663801b03f637ac23c90390e6e1e8c2bb856d158511e63ee85fb0d22331c0fd863b061e45b43bf8bd700361e8c23c90c308be382e38e90ce9bff35f449b4cc78fba331a6a3cff1146d33c628f8cf0998f351c2fd86910efe30cc3d28cc707fe10245e78abd86522af26edc59d14a12fc64f8913517e135f64358ba51ada27c489a8bfa9adb35f46c34d478bf61a443bf85d7062245b43ee87a3198e15dc861845f1a0208a47a74d01909a2f52663c5fb1e6a40e265bc77f20721c742524c8185f63202658cf051f8a0e025facbab077e2fd44a14ca79e0e289a640c38b1bfe2faa565c5750a6a2b2a631c67f0f112f1e224844d14f92e3679785f70dd92ba62fc88c2951f0e747434a8d84ea12ea0d4c3e707d20bac0d4449188b210ac24849bd8eee1de420749a98bd230aa49fc01901fd0c8e18080bd06450c6e5b28fe103c6320459a85eb181e1d1c18d83a5118620142968e3882c7029c0b18a8c924b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11423843c586e62a1408b8d930cf6002c869878f123e2a1c588892711d608641df834b1eba1da42738baa84272e2c38584ed0ca500ee2b588488017045c6c98373150a19ec02f89d70f1a24842938373150a045c6c9867b15c20054009801106e62a14005890f0bd2230c5b287b1022e364c43d8031108e23ac01d8f491c7617a433d821918460c1c1828f2916ee13bc1f989070e2100ee00a801300220dcc542800b121e17a402f89d711860bec4e482f9022e364c59a867b03b6167400e8303184623f437f87db1fca0e241d38fa30f5e0bdc36f88648017004c00a801100162bac00e400b80761f6c005403b802a004400988fd06e62a143c5805f13ae045c6c988d310f600c448f8a870432361c1e283c706062e8c5738e610b1d002e01d800a830f247c5438219124e23ac33d864f0ed20d241a281870be6194c1098ba3108e0f3c07980f509261f8475284c6807717f402f80150dde1c5436a86d309721344876400b822e364c10c8373150a1e2c49388eb00be19ec48e85f10e0a455c32884ef09460e2408b8373002a004c008803b00160e744e490651fca080c5f78f9b1f120cd41ae8f772279128e1b98a850f16247c5d18921166a017c4eb801500260044469887b00621ebc2cf85a10dce1f9453d85270b5e3d5a08bc013002a00440208def022e434c53884c910a6128c81048538f022b72251c373150a1e2c48f8a8715e2214c7c1821d174624845b48b35022e434c00a80130022017c4eb88d300621064573880d09452bc6009801500222bc400e8a710992045c869805f13ae0dcc54289c904022cf43b787730f02401c8108f870a4e03cc4778b5f22752cf66f78013002a00440208a7109922b748108373150a1e2c350892b0fee247c5438a71099227241008013002a004442988d3007621ec6f7826504c60d3c1748f8707da069c0798cc7043a0d2a56ec68f0bf619aa538cadd022e434c53885e920412b7608b90d300be275c009801500220dcc542878b12422b74293887b1a820e7c429905511a6167c4028839167a2d9411880410076230c182893503da19cc33f8625204244ec2088f2a95bb214c1b98a850f16045c86990550022004c00a892b0fee249c47582310082234c43d8def0dd20a9437087e5123a215414c8add204217a43d683e705de0034162864e967b24ac3fb892116d22cd4469887b00620bec6b9839d14fe41542cf831f1f1620140f1852d11852bc608b90d315d7017c7e9485395d60dcc542878b1242045c869805f13ae149c1d983bb077a214c48e8af105f6244c3ed8b3920412bc600a80130022272483288cf02a601a41d48d0490a70dcc542811721a61e2c48f8ba300be275c009801500220104469887b006237bc14c902115ce2034429839f0742167c40048538022004c00a8373150a045c869805f13ae1e2c4908b3516d2128c4e488d310f635042d0859f0dbe200437584c90d4217f477e44a391a621ec17d839d14fe16842cf831f0546200208bc3bf022d055e29385ad027215841fd84a28103020442941178f620f745788c5320421c3459e891f16222d3c49587f7150e248443a801500260044469887b0062045c47e8303071a3dbc1f48365198e055a08bcb3d16ae0054009801111a621ec01881e113922bc448f8b110f7216a437f8c91123a045c03288d71caa214c3ba806b220d331e5d18a87153203cc3b58307060a124c2b24c91967a247c58883bf0f324084629cb3d123e2c440098015002201046f78695192219a259ec3730f162a12599c2a704c52bc61b98aff15092ac63c68a898be22a22552c51b0d5a1252538c7810bce004c00a8011008237bc14c866b123a1a3c2f5890e92130bec53b48ef98f231145b3488d8d2a3d121edc2fd16790e3e1a4834b060e0c14886437380260054008804100760dcc5f8913a86e700540098011154a3e1c1b9823312110dce1ed8aa51f0e15d40088013002a01041c784c9196e4084227869d06e6434c1df8219111a109c83788fd11da23bc4478871013a3e0c46b89c914e210e48b5488d843219f4227801500260044469887b0062179c3b387690bea17c42f98f5d123a21b443786ef108e23ac44786390ca6159472281db1c122232552c013002a0044020838f099232dc8108aa51b262a46548876707c10e3e1c78f87154a364c57890210efe00440098015071e3e1c5528d9315e2408434880f306e60104659891d21a6038c3708cab13912a96355837321a60f6c00a80130022234c43d80310fba15b43d58351139222be17d839a871f1f740088013002a0f6c2ba860f00762dbc81086750bd2113c4578771102a364c32b838f139122be1ed857516de4084227837321a60efc55888b51b26272410c906f154a3e0a1b9c3db06e6132434e856d19690dce02f89d706e640840088013002a0f6c3be844f0a4e1f5c30785e9115e242455891871f0e27248a18bfa915f0dcc8108011002600541ed844f00be275c293803b04622a448378f8711ce195c7ef88c287b7004c00a8011003a0f6c3488d7c87b71f74009801500220074680890f083a314c59989d7115e408466390d3230e272417d83db0039331e00a801300223404487801d083a314c59989d7115e40842f486750076331c4e4835120f2076c7e3809c998f314c59989d7002a004c0088d01121e) (q (ReplayFast.packedGroup 6 0x9de13b81af0446180c36e8287027e102213bc1410b31092638986030ebe1744289801104921f0424442498c06118a091c3290e26180c3b882490ba217543a685130daa1b4c09184891fd2356c2ca912b002209dc037412394b63dd409142498ee229bc194803f0d2a1c4c3af86df1a4e1bcc3c58921166a3fc451b8249027e06bc1b784098f16248459a8a5b1a8229fc1c48a270b3a05d406f8a5084930ca4537803f0e261a543af86df0ee21bcc3c58921166a3fc451b8b690c0609240088225111a0a0c48a906d080e239422f8a2704c2094617d839d19ed092604683dd1a4e1bbc36f87730ee21c4c301878b1242247c59a8ba31fe2480451b8a5b1896149c6a08a7f0d920e24513859d1a760e045288dab02d641ec2d4845d0a0d027e0b8816907023ffc51b403f8d2a1d643a782f505e600fc2ec809f00de06bc0d9817102d200441ee8a011a8a296c29380f30f163db448f8445150e32cc61c8773070228da04fc2f50e26180c035910714b6027c3b886d309a6048e2a78dda813f1a54389860310a6199412886d309a612b413a849708bd00fe17982f50e26180c04f806f007e3494008403f85ea1c4c301809f220e296c0378695011600fc44684450da6134c256852708be10247b6804d1e1900fe17a87130c06027c8838a5b00de0ba41078223049e0924128862b0da628dc256803f062a048a204c44508be149c24b85791e1a3db2091c20f0f16248448f8b69150e048c19b80d71bb5027e17a86950e26180c035809f0116102436a86d3050a247412782490cc632cc3b88fa520d2289c52d8f7505f60e745938dda923b1a543898603111a199c3b8890e88130bd41748a371e160c0c1c68d810c5621fc10788751cd2102204fc2e9123a027c51b491d85e600446a28a5b07ba01ac34a87130c0635fc23186d30ee21dcc83684b3111a00fc127824902863e946f58cb120f6376a194c6950e2629bc19482e905ea0bcc4d0806f123a00441ee85130eb61b7c00f8a370f1624844958b350fee26c42f08501111a29fc12782491f4a289a4d8c1a3036643245dc83ef169a470248ec32905ea1c4c34a89a100de29bc1748603123a223433387710ee6243c0d786d30dbe1d4400f8a370bc235041c48d2893431bc428c875a923b0ca417982f50d2a088c127824904a229bc174820f0e2618ac51b878b1242247c5b48a87174624746938751035e048c0d783a91ac634a42f04123944e329c5e280bb01d203cc0918a00923b2cd40bb808b0e26180c4f489bb130a1b4c3ad84d100de198c0aa8cb30ee23e946f59069144e298c52d84b90a4e0bec7788eef07e2167c7da462b9b022d646b643298d2a1c4c537875d1a2e1d8c36f86ef1a4e1bcc28485130a36298c4d08011065210241118a450dde298c33f86f31a4e1b7c38986030c561b743318cb30ee21dcc8348a5b0f0e248459a87af07121674528855701be05ac513838521ed198e331891c88131a543898603111a199c3b8890f0db90ca634a87130ec6144c3ae86df1a4e142428d86ef14c626840088a450de6102419490c311190ca60d7867f041e088c707803f027e1e34490891f16ca2cd4543832917ce294406a8c0702e9102638986950eba1b2469387630a261b7c284851b0dde298c4d08011148a19fc379860300360a1c09f878d1242249c48f8b65166a2da444e8a8717461024107832917ce187c3108a510822076c492840f2482111452d852714fe2fec4618a2714020be480343298ed229fc3d78345144e0e241944409911a111420483ff20be29442ab80bb01be329a4d0ca450cfe180c1128f95111a1dc4222845f232e101c3c38abf1242249c1418b35113a28dc82f900114a2409c513491d8c0641b43e0890fa0d241b2483c57b1b8523f6527859d14b1235e38f871d0021234e2f085df0a3615fa43dc45b1ac1219653d87ed0fca2434709870e90a7180c76d48498bd617a44fe872513f51a9e5188c2713f5098672782608cdb037c037464f8af20134552460d80ca2bb430e45d7836217722c7c34f009a1a9c1008d151d0a36a45e78773062210ac2eb45058b5a34d2276c035006e2f12273c7b505a21ee209bc13704e513263538b7e894716b464e43c58ee2488a08bca0b1342294a040c86b111617a4753403195b628ba00ed15d0f9e14143e840158a9e154c26d866c802736cc204866a80230dcc54281171b2637bc04090d3002600540088041078a408470f913b0d0a1e0438d9039121e1e344908b3516ca407c3bb877505321834334805f13ae2474469887b0062128c7f086e10836303c4e481670b3a076c0f381df1aae0e244008805003a105419c87e10a5a488c05d88c31f0e054605590c481031ec41e2902106e62a14009801500220104469887b00621e2c48f8b5716220efc56881e10f72054437f89c90b5216b446b84c9123a3bac4d883dd0ee20202264c373150a1e2c48f8b11002237bc0098015078a40841df87b915a21bfc2db80410cd219c408b8d9320aa24ac3fb82ed12422d94469887b00623dcc40086890d26243c89d85eb0835131e3408b3e894719c43448b3f121d054600a8011002623f41b98a850f16247c5438b11078a408402088d300621edc3dc86ff0b5216b42db88d7094626c43b881510d660c0c6908bda89470f14810801500261dd43018150879f) (ReplayFast.packedGroup 6 0x200a2a1c7670ed6150a3e8cabd0fa1330602f8a2d196a15b441fc59d1455087e41f821e8deb1bd4204458d86061f9c3f1881121f2163265dc56f0aa63edc0684bbf81ae1dea5c6c529177d000e0018b8c98db1ec480241638046058a234c68308d103ee00d80fa8e9b035c3a649c5803634d2496c5f11259196e02f865a85b30b647574535810a46ea0a9c30f1389035e29981528107035c04141438286020a09ec13d010505260a4808281a3034404140cf819e020a0a7c14f0105054e29a8082815f02bc04140a38146020a00cc01902a5005e00b815281ff005c07f4c3b93ea302e2ce89f6976f14dc8734b9581b62eda5c4c5af23092c9e18a8b9482e305c40b4862a959704fc5c74a9d86c2158c5ef915294e705c40b78338938b07ec0ec49c19982353404149a5a1fe292a0a2c1450105256674280d30669246628f8b46862b0c4c18a48e5885630ea467c7670a7e187a3dfc681209d195e3c684a3924e247c0c388eb150e2e8c841906f01ee1d9c3b489a51c36348440843978b5a0e5c03243ad889e149c188c5f112260eb20c7c44f0a4e17c4251412d81ba0d4c2ba8053025a31b4472818f0f7e03fc32b831108723c3c81d83368f7f23941a9857518da063c56580fe864b0c947c1474581121f02323c5e900ca3efc4a18305060e21ac62a834b0c8e2dda3a1c2fb03d20e6a398c2fb03d21fe48e346618efe2bcc679868b0bf6380c2ba885d123236ec13f45398aea1e9a22ec77f13890e6e0f0839d1a6d0c760cf87be862f1aac110856d0fba1eac110835506a20c720a5c2210ada052a114c8d70cd107361df8a26829708840a581cd0e3e1c7439841cd8296088434c877f163214c438e88d7039a08a422e866a845314c411481991815094e6ae8a7e8453088c11485310a72166c8ce854e8453053411441cd82961a643bf87a319761d0c0e682530cc212520e6c6990442052c3bf87a30e860b9c3a288d70cd60c5c298877b0a72020c2a7847d03990c5e110814b11ae06642988c0a8297088465d86990efe14c418b839b119e004439886670cca088c22c8083029616fc59348cf88b619a412988b78a221252398c8b700210e6e1108b191666023429888571be6397487743178d320c5c11086990efe14c41cd87310a9e3a4c7e59228916f1cc430387770a62052c29c819f198a233c91a854e873714c4333866504460e6c045845da32e153a1cdc01111c209d422e8083153a466a18ec857138237ca18bc08d044a2e2483342298452022c29c8731062e29ca110c2331ae6017c1108d930aba0c744b689d1134629444fa839b14350c7618e8a27142e27bc67b8ec2863b3c2c18e8a371402082445b431d8aba0c744b689d113460e6c4fa431d8aba25ac4c789bf12b227f44f989f903c22a3c2f586e1083a147c18e4d93805e35f62bb8dc29a17199c12787628a7314e46854d7381c600ba58cc77f16311cc6302860701051cbe6c5872f0e620f540084d63870a37f41444d5785c208b26a2c7dd0e5b1e8c7be87a68e571cac39680109a6b180486f449d893a426a698c5a91761349652985211491259e3b587670a4e28ec50589f712ce2952234c86d11d6211c4348b650bd2086483781e91d6611a471d43db947a28645148a0707b628fa68bc0310a4e294a68aca1d0a42286a399c08b01121cca682c3b9145934065089149140d02e605c8082998b39946624cf79c2e287a677c44504a933a63bf82fb1441331e2d68a548103157442f808113d5330e34f8ce8994f28443708a0c838717d446181c30ca132762d68d5299230d3c6774c75803618047084c5b885e01ba629c6a5186530162fd8c7497cb0bdc3af4bc5861e0c4404140d381a6020a59ec47722212af62e08b3c923317ec6e3877f0f4a0d5c6d08abd123211748cb4b5f876634c25acc5fd0dde36e259ec5c300210c5618a808296670d544e94b278a9e32fc2cb4af18036181c6d94aeb8ada2b863ee914c95bb1bbc2fe86370c72330c4a58f7509fe1b5256dc6a90f5109fe7a7866b1b66465c13f473d8e7e1cf42f281930bb52a9638b871900212a2e8348e62950b03cc3064a718efe36b24ebca1d1393167450d49b199a232aa48ec30d0709121e38c8717123a004223fc35504c6014423f8487137925de1818c04924b3c644a0491d8322067c4bb44d58daa1b7426a84b8921f1f343e78ccd033e0042472c57506a6037409447c1870a0dfc0cb83dc8eb30f541e980108e9b15b486385531c4e035606a80828e530bec62d46639a1232c2315c2851c0d122e2fe848b0dde42cc36986d500222a7476443cb8e1a0f2c3db45d98be637322eac7db0ee2414a29bc5350a66020c3ba843717c9118e0f88b33226d0b9e22c842909190a06008822705021ca417344098c7218dc101843900dd0dbe06f855286530adc10340b18ef202c204fc60309aa41b404f42879f1e25d213bc7730665092648f812396222e8c3dc83c922ed021629c85370107020c042408797462c440328cd10ac9021604380850021027e362866480830c0c545403f8d2a1c4c5378329007e010437885190ebd010653783290d2a180c0918853044601043e089250b79010634a8853041e00fc3018f950446092436f8287146e1bcc69387130cca09dc00883dd240211740208143062a027c2044277921e09da143c9331ad9))) (q (ReplayFast.packedGroup 6 0x21c429988dfa226309c60547cf860614ca3d4c7d904be1ea2319c7d90c661ea655e8d8a8a731f7469a44858a720b0665189451aba237c3e78e07090a1b844f089b3176a0efc1608e0b0e8608cc65342c18a72328c5af87cf1c0e0b04708857d0d520d4c3d487710d952d7e4a28d5d11be14e465187cf1c0e121437089e113660b04708857d0d52447c5da8e17005e3c8c2908f3b1c160d4c3ee87aa928b14e465182c11c221f3c8658e068f9f14e465187dd0a72328c1608e110202237c36f87658d52146c2bb87650f56158e82486a28a730b146ae805f1e4639543e788df16be39c448f8ba3128a0b146ae805f1e460b0470885391c9e146c3ed856b0bb62af415e8ae71c3e03c629385af01e2158a3e7c2c51aba017c79182c11c22381c2ce8e170ae6237c5af8e7112561fdc1628d5d0582384436f851b0fb61f3c705839d0bb6179455e81a30e4639e41f747cf858a35743ed82c11c22146c36f8faf0bb61dc455e872311b61f3a73cc2e90ec12d7e1608e110d5a0b146ae805f1e46146c3ed8ccb157a3e5c72a4945858a357402f85a11e450b06160846711be25146518b5f0a72447c6ffc787089e249c48f88eb17463ba463c4dcb8ca20b3c32644c5878646fa160c46711be25146518b5f0a72447c5da8787089e149c294852b1242249c48f8f23113a23ac588805f098a22445cb86511aba3f246ff8ce30dd6372c66283a10581367e03585191de900f601e8df2928b119c29c88df223e113c4a28f2300be35741df8d9f128631548378317194d367e02f8d5d11be00bc29887b90b5246846f949458a72113c46f911f0a4e1f746cf8ca720de2a4447388eb1c0e25147308d5d11861df417d8db31c15367e2938539089e237c88f82331c0e2fec45e8ba5128639846ae91871b3e382a730c3bf00c92a563738cfb0f323bb4614453991be14e24e9c52714ed237e46f8ca3152a14cc26b8e170886274a54ac8df194639846ae83c9152a241c7034a9591be328c0718e0b0726135c54a8e168e5f1f5c3bf872f09ee243a730c8df1946017c79184d71cab167470b48df858a357438d87811ce639541da82c51aba1c6c3c08e731caa0e34181805f1e463984440887f10d62d5c43a878d06ca19c42c288de9cc3017c79185a11ce639545da8e4f1c6e0a943f288311cc219c43c4891f150e1eb461c83e901e62e82739c7db1cd33334732cabd0f9939863ed86df0eba1d6c17485131b02243c72a42c5877e0b1482a878a858b2bf41df8e4f169e0b1403880731c3d0b161df878b058a24ac3fb82a4858b393c5da87e510620efc3db878b123e24ac54387f71cc201dc16782c506960fb407981aa9cc30efc5a78e4f19c6387a72aca330dc228ba727c6e90dca297a716c50109f6164a589c78b16263dea692c8d716e219a25afcd2f1e1114e652e86e114c912163c28233194e328c52e8e4f04320d4c2428e0b0a72432c6ae453993b225d44d583bf064912166518a5d14be121429c835506a6057c27c86d71226357402f85271e4514e66518539005e349471644859946393c473886914ba447c1aa835302be121470586ff1f923e0c3eb8b5e9c5b38442bd8a5d223e297c2278e2d11ce2d743288d5d0ce2057c3eb8f989c5b447c7168e170a720d4c72a4e2d8a7a38b272ac4f91185393e65185391c2e38b601789d38b3a3c8a29cc57513a614e43be8d5d0fba08cc3d586710dad14e64e985391b5a1f5c33886ab0dae3572574c30515d1389e46b875e9c3f386c52f86eb2359386e37386e12355277e2db89de9c2f29343708a489c2329043708a3c9c17466450f4e0793fa1b844fc4c01957a1f4a23bc54f08ee465a5c5cb8b0e163002160c91f1622249c475913312561fdc16089209b4b107433f876716162f9c0f581e31bba3692701c2fb1edd37fe3858b069a3f0bec1d28d1e9bdf0efc0f045b38b660f0c3dc4b178c2e3d6a4c1c639040607ec3a648239aa2020a299c983162e28ac26bc56d1b8510f620888230a6610f403584d71de9208e022836f0aa63bd405d85091046043a6e6c57513c536ee0e48204962f260c0718b169b7303b405f88b98a8e22e40874db38af622d258bc9830d222c5c2bd853d0b3a28b402f9074962f260c3bf8ad893372a5c3b48c229307260c6d9498d8d3a2b624c1cdb9140a2c5c518869d13361f5c8568cb5131a28a42ba8a17130627c24cdc99b142e1f744c6cb17146236e4502898d145204b454889f0933728c46dc8a050432266a4c6c7531319266e51b89651396266c78583249b7336e41a88a1706aa2c5c35289f112ca272c4cd88af15d536e63ee8b170d4a34d62b687aa998317fc0414b17962e34d43558cc0962f2c5c4f88d35140a36cc51890ad152228a258bcdb31a6a15b45188a2f140a19dc2f48405142e40a44dc8731162e147476b4d35946e36cc4b289cb133615b43ee8d350d5608cc3d589f106a222bc50b4d358fba36cc2b68a31146e281410c8db90d5234d43d58f0b12861f7c4358a1706a606826dcca31145e36cc2b68a370bd228a4227906f11da223c04e8a2d0a6238b491c8df29a6b1f746d98a371a6a2eaa6d9c02f107e28b26d6c5750f5119263b486490691150e0f185431ddd36a628d8da18d5a332a6c9c4f1058a20326b9c5a50b4620040338f730f6d34d62d48f9685830b04662ce132266) (q (ReplayFast.packedGroup 6 0x3442a946a38d6203cc227821917f6326c4628769133913fe18689c1050a203c31541218daa1b6c27f84b8823b0dfc2c587c105c2199a03ec6a90fba146c351807d00da136c8d1407d8d46047403e85770d521f743d5851b1e2a176c09081b10366360c5f8801107fe2f045c384408d471f7428d85770d521eac03e8bff0242179208ec07d0aee1aa43ee87ab0a362d843b886a30aaa04745ff46a38fba2d843b886a909ae01f42bb87ab0a361a8c5f8811d21811a8e78b808d0a06433a03ec51b0fba1aa42bb804f17e2125c1ff8d9f00fa110426b86a280fb1f743548577131a01f48aa4755811a465a3a4cec50ac91cc60668c1a8e4b17ec77e47238eee181c3028083201518ce6718aed1fed17de3028607010517161e181a717f116364d789dd12f20efc3a144f98e261b52275c0d30171138e2718dfd0b2a166427e801089c7053454f449d87463a5c77b448b8ef2153a234c67b156110162d9880d1ee63b421a6c43117890cde1a68336871f076c71d434d92362f12109c6011981060e5018183144a0d34510867b043227bc4e38961132e1e344908927123e24ac4758b11150e1fdc7488a17071e287402f8a27039a101465682131fe620f482a82ed06961bfc5d580ef0b5221942458a1e871f247c5d18a87144a08644e3896101e6149c7b680f1071d0d360c18a2513de280c1a684690f16247c5d180f30a4e3db463780f11af2187422285a9144e1e0424e83b319b5127661380f312561fdc49088f5138e25844cb8a99069641541768769041e085414c807b14f6288c42887e5093a3c0437286c089c32af485d801088d3060c5968a24869b060c5128a03143a2cb44f780f3144a017c51384050dfe07344e38961132e3fac84c834b0ed60c1c10782cf0f16247c5888ba3168e338c2b28a7b088a1f8c3348ee51c7e28620c1c357030627bc1a684d714350d36079877f0a7a147c5c08a27039a183450e84430a6630e4825886f10d6179c44789430aca1edc22286ff2061060e1ab89ef140628842708219005e287423484e3143203cc0c1877d144e07341a6861c89c728844f78a91140511a65018a2113de11a45108a03143e19dc1d784e1005e345410c804f13de03cc2758c9a89c3280c5108219009e0d5c4f784e1143e19dc271857115b61df40e680f3069621b44758b7709d711145f844e39406288423489ee89c328844f7897308d32a4450c44058f62073457f43db8cee08647f78646831305cc1c14081810206243be898c84b72a444fe4081810206243ec8cb507b6362c17287210e7e096c00843db81020da63918abc8103138c04087d90efa06243d38351080a39a41b4805f07b6038c299830300be29544fd8527184e21a46208d3122310f6e29983030bd20ed41ed8a0b073227b21edc5e90c82259c83943998a4e3f02040c189196a1aac02f839907b62954293877d0fb239a42998a2107160ed41b481890f4e32d41ab8a0f01021cc443b85e7223e3b0413586d50e9238ac69343db86d217a427187d90efa062465a8e690a660f6c50c86ab0eaa280a1edc189196a1aac1b484e30fb21df40c48cb509c20e64734805f07b6017c3be87d91cd214cc2938a3b141611a474843db8bd219c4299888b1112230c3fc83db10ee2a6c42388eb10d2216c2278ebf173e106c70e8891022e2b546e581e303d60ed420c8b930266369c3f2841509d60ff2271c189215513863be87d91cd215721ccc1891b850da63be83690f5239cc3908eb686d3138c2998369143e13e402f8a5312ea26ac4ec8189196a370c3558a5d141a2c944348b6910ea176480c83991d822e4c0dd859f1b4d0da63ec877d03121e9c1a88a0d080a27e46e18b6114ba0c465488a3c83130624071895f06d20ecc3d8856d05160c442f384e10aba3f02270c56d0af6017c61d4311862206244af853306d20ecc3d8856d051615ec3be871b0d22199c10784e113f221244bb44e186d21df40c486910e361994222831112be1574392853307661ec42b6828b0af613842e28cf701e618ca188c18912be0da42bb857b0fb211748ae83570bf61a2c38d8d0f1b62092c8cb8bce8313257c299856d0af6017c0c4886911bd062643a818912be14cc1b483b30f6215b414585770af61f643be83030f9e28fc52589fb11860c4453285f70bf216345078c530b8a28822c6c0f300be29544ee8979135e0c0c0228a9910de2094447810f12de35e405f838d0b190c462b6895f0a660c0c3d8828b1186179c0c483690dde0c423e7c95f0a661ec42b6828b0aee15ec4a28303118617c43e787f513f925160c483690dde17f4188d171157a2ec20c4c95f0a661ec42b6828b0aee15ec0c48a3d14ba27e422787f517f506262b6857b0aee257c2998945031217a43d8828b06062ed463d911883131ec41458869113622f44738a9d0b522ec43e78189184e27ca0c4cea9153a17a422786750aca372c3d08aef0312204423887ff089e0c0c1888bfb008d31ee5d885a915392ed645e895f0a661ec42b6828b1b31257e1b483d507a600443ec877d157a41421b4c7a906d1129613f89e1011a0224113895f094a2d7e1ff8dc693c336f413f47cf948231ec4fe46338eda0424438844519fd0da61b4856d00be18cc52b859d149918ce3e786330ada251602f89a48f9f15b42bd85f10f620a2c02f87cf0eda) (ReplayFast.packedGroup 6 0x1e2209bc097013e2794049868108ea30644938847048a083c42988df0f0227a204fc0e3041a027c6f489d8813f027c118860f026e1dfc4f2868118322c0c70e413788ea180c1188853091e40b204fc713138e11d4301807500e601c402c805500ae22e48d581e909c6027c1c4813709f2083c429877f13ca1a047b141378712025c04a8843108e04dc44189cb18960ecc1f244e380ae0164038807300ea015423a88b923561dcc6598853157e101c107831509f2272c1c88842813f015c02c807100e601d402a8475117246ac38989c70c06138c10784f91086221c09b89cb070a2afc09784990daa349c04f81470f0227544f485270b5a162204fcd27028e027a27cc1e9012e024c11f44e380ae0164038807300ea015423a88b923561c4c10689c70c06214c33481d90ee21dfc36a8abf13ca1bc4693906d080e1a040a2850f09c6272a106c6030462252c47d820d056e13e245cc6ef117123ee118894b08ea365c31a88b891d32c0c12348df812e02543c4892b0fee0efc1f6447588ea1a444f2447588ea19c404b8093183e249c423889d048a083c33886030126026438986930cde394c4e648638852155223ac6890ce21dc43bf89e508ea1a4c4e6447580ae0164038807300ea01548d58231012602643c689271252211c44e88251c3a11d4208841d13a2155c04a80bb01ba306c4df46a59ef6269a314d02b0b7e1652159c5fd0565143e1c88bbc88bb16842cf880884a315ac3b88b5a825b2d6c03740438086237c2bb825080871f7402188df14a204b422e850e825b010c09686a50c52280446f80f314a229141a88a2705f60e744314043825a010c46f820914a21f741198cd31402289c17d8f3c84a304b43ee8250808704b43558a630efe29a446f828b0086294409682330bd2291433a844f140201440798bfb193635ec45e48e18e9a18e246fc56d025a1f7435587a300861eaa3a6c1f503fe1d32466d209170d000e012880911fe20040ee8ddd0182230c0018df08b7b2a9436a43918b7a2cd41c99001099e04dc43a8b6905fa230c57a8391093a3e2c48086b9214516f659a83932002133c09b887516d20bf44668ad515ea0c841c882a30a8238e440289a30b79233629e8b352002133c09b8b6905fa2b5457a83910546149c71c48c59492167452944778b9611da427c9b7130229f232dc59d149118562fe91668b8f0ffc28345bd8b0a14b40dd8dd68afb149c4894489810212220e3c2a3219a071a244c14b022e04b43558aea8297052c08b80810b79094635585c70f55052e0df811716d20e4c02f812d04a21dfc34c814b118a196c52888530912088c042448980be04b40a5877f12c61a643898cb31c5a41c48698a011cc612242be84b7225109465b4839305fa00bc2988614837f094402f8117037e2da41c982fd0ada29442bd9146863b238418e4251822e06fc0408a5b0ada376a0dfc1170d3a2b8209dc2510c71045e43a8b3505fa29fc1dc86df1d822e4c135813b0c1e121442788b9022e292c01785e9037e291a08bc117118b0bf42988b69072618562b68e22822f0bf459a8a7f0dbe21d41dc8ec104d604ec307848511722e4c5b48393022e23143b787710daa1b6c38b8f751a1a155a08bc60f16d20bf418c835f022e18544f548c58d561f74580484f96d20e4c17e853d17ba1674427802f1173180c27c484f96d2045c1198c3a82772cd443a83b91726056c53f84cf0dbe0bf4726813716d20e4c57a8ad5064220240ed88ff0dda1acc2428deb027614f42a0802f1b22269209dcb3514fe0bf443a83b91c9a133c09b8b9302b62da457a880911fe1bb476086b900c2233459a887507722e4c0ad8a7f099e0bf446185850b4d04de09b89e5027620b604089e8827704ec4e8813713ca025c04a839307720fac43e8b11105a02ec640482d80ca215c4ea413796d20e4c17e8d0d026d18562f481bf8b0a230a09bcb35037e27545b4805900aa01cc03a805700e204dc8d582fd15aa39ec30a9000837f016402a807300ea015c0388137235604ec4e88b69166a14c480085531ece104456a878b0c32249c44e856b1da504de09d89d1026e275475089cd166a22fc80086df012601d4039807100b2015404c8057037e179c2fd85fd1baa46b433c844f0e022e4209bc527166a04dc80041bf827627445b48ad51542076c20884370c7219c43c48927113a3b4a09bc6df05fa230c307898900ea01cc038805912a2015402b887516d20e4c56a81db037e37ac6ea85d912261bb447d884b026e1f820e3c6151d9504ee59a859d117e4004039807100aa21d45b4839305fa0f241908ec1172603042a0813b118620b442781c6912310dc2b5855887f30fdc1fc4043825a0d44021488987fe3522184c5ef06121fe2432c14d18c921260688554907b006c30581208feb1b9454a47d9856a05cc03747cf9fde1c341e088e88a2b145421a84968f533da40468f748d470c543bd44cd899a2f120fcc1f900dd13ce2188b26825b285403e8a4509e6135c534867d0f5204b43518a008f5301f45228a1509e6135c534867d144e2bac34e8a6303d2113c60688e716d24062279c7dd09e62dbc528850f805e143a279c07d148a28542bd8a0109e62a4453444f3942a01f4522857b140201141458a510efe1a440718a2709e603142fd827f1b8a104407988b88d63)))) (q (q (ReplayFast.packedGroup 6 0x16b42b4888f12520014019c78b136d001601c846d134e149c01a85ad0ad22e944a186a5007200dc23689a70a4e00d42d68569118223ac5ae89b30066001432086ff0fba02644d586750cee267c4c985770a3608cc3d585630ec502663ee85fd0dde456c3ad85131eea1b4a019c46d134e149c0028037006600d401c8099136e0d542b488c1113a23ac5bb86510ca626ac2f385f10dfe26cc377863708221f743ad85090a3611bc4cf409988da269c293809888db11b44db80350072138c4cf84891346147c7b644e3806e00d401c86790f0e249c48f88eb174619443b38c78891311b44db803700723a8458689aa88db19040178857017614c42369223132e13b45978f0688db00bc42b80bb006e00cc01a8039131e3de4087876b1176207a1a4c7dd005e215c2b6851b1e2a05bc77a4005806e00e43388005136e0d244d585e916ee239c4768b65111e018c4d1846d134e31746f9446d800a26dc01c80370ce20d244d58b7711da223c01a85270ad20d562d6808100850d26002869d136d0cfe06e8be3039201341a781b1178a24fc09440058c821e1400289a70a4e19c404c410b8c0217fc42440998f1a31147544097860a441204ac7710ad609442a985e500de036c83040938d262f5416b8b3880eb00a45d18df901ea2c4448c87b909ce0cfc75e4073850a09f40a4813f095a01ba038ca810912250202cc63b07fe2b0a02bc0f306920d2c3b5818b186d008601480211d16012a02ac029004200cc40140298052270c04b89e509c61c844ea802f0ada01544e686af09f1015639089d5012e2794271802f1be6104442b80bb06aa01c4039805700ea015402c8dd50126025404c844f08da228441380f3021513e604b89e50052270c3ee85390f460d443b884f88e430d5404b89e5010227a4335c0f30a1f0efc3064355937e0d544e8809713ca138c017859d13a90d5604b89e50aea00a44e183550d5636b43b88faf09f3271c590839d22422db478344e3812e279427180e3138d138e271809713ca00a44e18095077e2fe4557887f10fa03cc08b8b11137e272c0328b330a1d138e4f4809701022792270c781099108fe06f8d6480271dd40094097847e1fc404b44c98fb639cc666872109c1025e04b809507da36041d983bf139627a43ed8ccd0fa1131e29b8cb888f3084c2ab424787222c8a11fc23f0fe238da11fcb63047e3eca122c14300dd08fe03a807300e2016402a8057113e223c1df89e9117e1e046ea823f137e091412389cd0cf21e82123c5270052270c03a807300e2016402a8057048e46ac33985e914ee0cfc3568bfd1a85091e3b78029138613242ce89d0848b149c3b780291386262403a807300e201644a8805500ae1b7c123876905f60c1419f8307138e159463c8451139a1fa42c7883b048a46aa123cc3113b201d4039807100b2015402b86ef235a2a243c542458052015c6108673124229dc5b28934841b1dc42b790c101b6431a0e4d223013f401c0f980d68053027c4f2807100e6015c03a805500b200a46ea867b012e024c10c8ae30489027e04f8e37077e20b204fc07100e6015c03a805500b200a46ea82311102027c422807100e6015c03a805500b200a46ea80970126445a04fc67d00fa2732014c07500e601c402c805500ae027c8d681c905f208344e3824713ca0e74014912109f222040ed8d36848f08344e3824708f237ac36f802888f308344e381c905f2076c1ce90af2241091e10689c700ae01d402c807300aa01c404f91ad048e46aa106c4e303920c344e58097012a08341da8b5507d911d6214854e847f024c04a8eac841b072411886710d0a13344e641c9839208344f2847503b6015c02c807100e601d402a88832355083604f805700b201c4039807500aa07248d68e1b01c600a44e341c98392279434585fb08f2271c48384d7137e27441ce8c11110244820e4c1c9139a1a1423a81db0419072623a81db0462025c04981c9098e2794335878113d21e2c493891f108e2c4411f820f16121bfc46b87b515023dec2d489cb13aa053484a466b846211d40e4868d0bf63584335871f1f79131e34685fb0efe32dc33580891f79072622c845b088a17ec04f8cc3097607243b8877f0f0227944f484c715f6439c4e844c78b5216b42c989d4839307246be89e48393131c7218b870bf610dc22c868d08ea08c442189e913ce07246e380d311bf035c2ab48438ad632e429880d713aa07247a886ff1625131e4e8851f088a17ec23a81db012e024c3c58927123e211c5888ba3047e15941078f5113ce1bfc68989e888eb015c03a805900e60154038809f235a11d44e3884313ca091c46f89d8848f07a434084c716e6091a46fc84313ca11d44e38fbb1bd5220e3408247108e249c60c484388ea027c4e3805700ea0164039805500e246b427c80288a1f110c4ea4029873a00a489044f980ea01cc038805900aa1b7c70d85fb0d1618e223ac47509c7038c4f2447580ae0164038807300ea015427c91ab09c63064494892b104a1fdc05d8093012a044c4df8e3701ba27442ce847489f3138c05d8093012a17ec344878b12522094562811301b226fa271c78b12561fdc737912088eb0efc45f41379aee1e1a04fc603013e279409b89d90dde37ac0ed820d0d0a273464489d10f16167449588bf0fee0efc71b420d91d2) (q (ReplayFast.packedGroup 6 0x57c03883bf118a17a407f8a1912d2200a07fc0ff143a0e5c50d40ff85f633c42f487f911b22c1440140718b1a297201bc053037e00543be877f0ede1a740388ac3158a2d6431c83f10dbe00dc78580fe806f06cc2bd81bf002a1df43b98195024a198c8319127006d065600d8773127e0224691819481ff275c17d80430a6626e40a5886912822d3c5bd8757004620146634071802a06fc3b9894b00e21b7c37c80ff0fb202ec68483850aba26e45bd89d680e31a743ee81bf0ede18dc03882af2346081428c801b087503fe2bd87dd00a62e1c37d81b3040a049407f819d0bbd01c63ee869d16fa252c0df877d0efe1dbc31b875d08761bfc00d8205056a01c20dfc7710ede15b4188869d037e233410686371a7210c435841bf8c8e1174188869d0ea61f742b680150efa010c3b987710ede01448aa88e1170e154c3a6817302de179483185130ea217241318d29041e14cc78581a110d221bc0df888f0caf287404e8a188c8f1174188860f0efa0054021877f198e33a45108979077e2eac4a1894710be21ac3fb8f5d073606e441b445d862215b43b8876f06de195a188c0150efa010c3bf845d078a0c4429cca550cd627ea188c45d06221aac1a88538862311741e280150efa010c1888a0b0cd627b2188c07d08ba0f14323831113f1191e10c877f00fa057c22e83c50efa00540218645147625a42b446458bd208644b3844f20de239c4768b65111e2c145fd89f70ad30efc3e7864688bb1dfc3be8043002a15b43b8854f0822154c05d8097812e16b44b888571439025e1df80970f722fd44a18941143a28844b083af143e23744358ba5166a149c88d8569005220ec1a5864520ae188a04bc0f30f0a1fbc1df87b91286315442b8a1d14420ebc4f78fbf046618ec3e14005800a025a03ac00500e900a6014845c800700140148002909f00a442741c78052071a47dc029120123a600280291b49230600280291bdd22fe014910e8feb00a43fa43db80520f6a202c0050052101245dc029000a364a457c029000a33123a1c029000a1d0a192c00500520c921cdc029000a0e6a251c0050052128a323c0290c8d228600280291ae5227e01480051be1220e0028029178d061e0028029030d058e002802902c5055e014800502ad21c6002802914f1218e00280291e4d215e0028029197921260028029151d06a6002802903510c6e014800506350f3e0028029079d21160148005115d210e0148c50905b00a48f6482780522e3240fc00500523ed2408c00500523fe2406c02920f920260028c14900f00140148ca080130014004480580523a32401c029000a3cea3cfc00500521e7a15fc00500520afa2a8c0050aa12006002802918f91fc600280291ff9019e002802900cd11c6014800508e11fb6014800517b51fae00280291b4d0786014800503c11fa60028f2e8fcf00140148f72826300a400281308273001401481388a5b001429647e58052001474e47e3800a2e9a3f0c005005237b2249c02909251f7e0148eec8fa300146ee47b5800a38523d0c0291c711e5e00287e88e7f00143f14733800a1f9a390c0050fc11abe002802914f51a960028029102119b60148005101918be00280290fd914d60028029100d01ee002802900f510a601487ea869300a440440618052018218bc0291009075e01487e4839f00a4400412b80522aa2090c029154500563bf802f0efa1dcc3b8876f10ae37cc2b6812121e248d40a6812b0dbe005415c82b7055a0dfc0e78fb7015e440c0ec41cf9be6104402183171aae0a5c0a78535085216a40af81ce82571dfc0178df3024243c4208856d10ae1df40218771007a04ac18b807d1d26057c2c985a91756250c24281d6825705ac3b88fb7218e34e405741218efe00bc2b68df30ede04ac377862f1f6e10e45ac88e11306252c090412b8efe00bc2b6812b04661aac29c834906a22652095c77f005e15b46f9866d129e18ec09590ea8cdb1dfc0178df30ee2480478b856d0ede013c5f889951d260dbc90c8aa51acd18a662b8b82856b1df43b982b50b1504863b8876f02421b5455286291a722a2a095c77f02562a9232bc69d170e102231dc23300f9178e33e8b9680e3010c2ae8f0b0a66178c0388a028bc7178c51087df1501178e10c8c02825715ec02987dd01021bfc39981b10c7604ac3cb85e30bbd1636510858d141d178e3c1857b00a606c402187730b5216fc0cf819d033204946588f0b0a661ef44a1885f10d631544798add13d62e0c592412b83621f742bd812b0bc61eaa31dc1b10fba15ec1a98f390256178e39f819d0bc5158e6438dd3141913e65308a670bd211ba276c579135911be2378a6689c719b483d448980520014227865688df28d48398a1288db0c0c51a43558d5a1232031ca6f146a299c53085e91f8500e636e84fd09a900d65e287790ae600d201bc19f0b9100d606e886280672f144ac4005800a00dc01a834b077e26ec02f8039134d0016438892b000a00ca01cc039000b00144d784d706aa2e8c03189a286ab00144d7808113760d5401483bf10fa24c401b803512923f9c5fa8a7f155e21bc2d68161054a133c44780631c710d560718996813318ec31f87770c0217fc5c380d30671001604c8005010226ea04cc46d134e00e62938ea9111e24a4019400588da269c29380350072) (ReplayFast.packedGroup 6 0x1840e787e9112a188c21082fb07f1131e26390e70eea3222263c437170e131c06d87aa898f1a7c21b856b0a36131c4ab415f850a33e404bc7c7107901c6072856d0102010c18c8815012e24fc038409781ca057c18c856d0296251440a8081008615b418c87cb004e008c04b49458ada00543ee87a3007a44b4693493f802a2f4a0afc0e50ada00545e9893f0102010c40a848514fe24dc62a88dd00fa057c8a58c611a0124fe40a848514fe24dc52e893f141e3be403e815e927f03942b683190466052a462c39d126e250c3d784a50b42198a40ac86f01c91f2e1df885708ba02ec28e855281cb0204021805912da292c0728ca50d170efc19240e58102010c18c805904660392252c5b31dba19b213ac275207d08864a18a80814b02941a3405980b214f4071822086af01b474342e38daa41143b0424b883a1a0c6aa405985c614f400a80590fba092c2ce80b1005e180c3488a710e2632cc1ab8d0b0f963fa4861424b8a7a241c110c02f1289016602c8081008608842bd824b143e1f7448388151442403c0508a02849708842bd8059090a0b8c29e808100861f744838815005e447c636815f118a02c417d8ac88443016429e80150b3a02c4017822106ae1a443ee87a4829700546a24059928a0b8c29e802f00b217ec34580150949016629e84430a6600bc171808100861f744838a7100b21bfc0a58a8080b317ec345801521ba36c412580588297250c4a0886b0296309c4f742e3802a24fa116c1e90e5108ae115822d1aae0b8c6bf49458b3a02c2473c8e70845219e1a38867021d24fe3ee8b60923706ac29a883491ff083c42942db85b640b2187c30f1fe9030606080c7072d161e7f8893b126e161c44547978f2e087a45bc70509251766490891f0bb22a1c400410b886e32243ba810a90bb1dd42a9476586922162355c45b116d1a761ce83271dee02ec31184110ab1191645d83ec87b70e7c4e78d4086231a4c38d8093219d05ae3cd8c0081630204058853300861a74505831114a625c4682816b143a07a417e839a82d71f7400a8db302d502c6021876501620d4c0b5c0430d3a282c1888a5301c60f6c42e8a550c8a28ea058c015016215b479b40b186221a74355830d002a02c447f899881630c4434e86ab02d60ea45058015066224fc4fb8e5901621a8c301891b14a924fe00a893d8fba36ca0b5c30d066a0ccc1e8891d0e8a3d940b580170032033a355c93d143a295c02186ab01c6295249ec3111e46295c34e8a0b14a621746d78b3e90bb1a74505831114a61a0c33b8a3b1afa29523b2ca1d0622294c34e8a0b12e20efc3a146ab8d3a282c188903314a51a7634e8a5501c62874119808110ba010a34ec0150102010c3ee86ab1866287411986410d3a28ec3b286df13611a763308a470a3e0204021831114a608cc4fb80150fba1aac6198a1d018a17a42d18971083a19d476f8b4108a61bac45987f08cc31f742b680150d561e8a1a8c94b12790c463ee831114aa19844fb80810086005434e87a510ba28741a88a0b12372a441ed8a3a90bb27dc4b88844862319844fb808100862bcc2b68a4701c60c42330c85d0cc2295242ec01519e6282c0408043077e25c410c8325143a1a7442e49018c5e352a47fcc831aa123b650989ff07c2290a2efc76b15a62e8c2ef4125836203e409248e780c2225237ac5fd0de923860418552813f1de404f433781ba0d3c1008336911f1dc441b80d68efb10e43be486f802a15b44c6483784462bc2402c069207a0abc56247ef81be084c78d806e8fb31dd485280d68f87036c0ba47ab8ae615623bfc5ff0c02033a3bec6f90c7d1d4e7d18dfc890319c424085628ea3132c3a6c1670f411bee51e80f321891aa6042814f0b3119ae23687f88cc71b9c37281ce8c8f00445b882dd02a518ee48f8ba3124e23ac2efcee90ac914e63b98b9b04022e1c53985e0837f29545ef8a3a81ff3444525403795a62a1c4cd4015802a06fc678877d008600dc07f853912da0efc22e83db143514e62ce877d008600541df897101fe00dc0df8cf108ba0f6c50e445d83c221ac3cf43db8aee1f74354807d06a21eaa1cbc721039d03fe01b877d00861dfc1df80ff0c7627ea07fc0150efe1df40218a8514a900de00a877d00861dfc01b8539006e00540df8cf10efa010c3bf83db01fe08641cb8a3b13e60efc2d68e29189e2a7207fc0150efa010c1df80fe872f06fc00a8cf1006e0f6c22e877d00860f844fb83bf072d117650489f507c228e21edc037002a06fc3be804307b60efc22e8a470b1b340c306445d8efa010c1df801508ba27dc1cb89f288bb1df402181bf12d603cc118801519e21df402187730cd625c45298a3b143a17a433a844f06a246248258bfb193614cc45e821b1f462d9425f85a5083a2b3c30f82a310590f6e3b7877322da00dc0df80150efa010c0728c0b06230efc079896b0c1a2872072c96d13ea211450d4037846615ec0df80150efe00dc1a987dd0f5603944d241958b3a292a072c77d00860efc3be8043002a03fc338869d032a1c2c386821919e21dfc072897114a628ec52385e91fae113c64d80f70b4a0ad62d182058cda073a072c69d00ca250c46e886b18aa2e7c54b83db0ed203920cac7b7128621ac62a899b01ff282c5038397141100de00a81bf19e21df4021877f006e))) (q (q (ReplayFast.packedGroup 6 0x28b427084c914aa1dbc22784a314161a84100877d047e2b12162c971071a0ed4162400b816229640348a5b0fb6021c51d809512e2183c33f878912422cd40058a2d071a3fc41628f23076647fa005c0b114b2021c51d867f0f12247c543892711d601a452d87db012a25c42708a550bd22e0c22786ff161a18ec3e9882707aa0f4c26f800a84ab3e8c21c863d03f60cc446f4069877e25c4034833f12ae2484493891f16ae41545b2889d16222a1c0f087b71756287437f830d04aa11d2272c339066a0c3c10080d7240509561cf8389148e021c51d89710f5a1d3445f84bf099601bc06f833903b61394313846b14a61114227855f14aa0d2c344825489cb02c452c867f1326294c1008a0a88eb0efc4b882c5924224ac1628b350fee0a943d7433f816229641df80871476291c4b88a2d12b20c0c1c68a1d067e1e2449082c5166a21d4726433f81622964338867f132619e45298a0b14aa20cc3924069867e0e340348a2c867f0a440588a59077e25c43c582c59242415459a87410f4101a614880b114b21ec40438a3b148e25c41c4839d0e9a2874186806914a619fc3c482c512421bcc13e8b650b161b542f3841a80d30c34034806d170e080c7f28d6504262e62043ca4712e2021c52a833f14b60efc4ab891f12562d5c58887f703c22b7c3db8a1d14ae1bfc04a851b0ad60b842ee81a307d20e3451681711ad10cfe04a8eb0858b02c452c8a530f1224845b28b35223602c452c8a5312e2295c1628c0f0ea23552043c693067e291c2b580950a360b9c23a80871d62296a23aca47086e294c18883d9062a11d436f894509090cfe0588a59148e10dc52986410ad625c419f8a0b132630644908927123e24ac5ab851b166a211c5888a870fee0b9c1888a5b077e230467187b7223641545a78a1d0dfe2f1423a86df0dd21b843af84290fda0ba441a8e091d320fb40d5810510e111d60588a59141630645ab897114b6230450e8921166a446c5b28a4713261ebc3a68389099649547f243118a361f6c188433f8a36021c52d87db0e36332c60040878ad625c41df8957123e2d5c5888a8711821edc50e86ff067e27dc6688feb06961dac1078ec5010d109e0588a5912e2147c2d282b485c3035c23a88e0812b025452d85a9016230bc52c4095816229643c58095143a25c44908b3516d20b8480c8f0714fe0da60b284cf05461e820dfc67b0f1902560588a59157a06fc1b480950257039c3c5409585c2291c0588a590b862af40df83690b5225c451684e109921e6c52a8a57012a28ec33c8ce516ce113c2f88927123e23ac5d18e7f18d61944381812a812b0c3426487db0a36094404a8fa315050b860588a59157a0af40df83690b5225c43c58afb188e03dc0738a2d09c22954421830512cd039e49587f7123e2a1c4908875076a039a11ac75d0ba21d7a073c303071a33546c08363041e039a0dfc995076602c452c89990f8a0f4c5168303037e28ec28d8da10126282c7238a54837f02c452c8369132a26643e282e114a60f4c516830305ae0af41d985a912e2119c33f878d1242249c48f8b65113a23ac5438ba319aa309c61c8e7f01ee03d411a842714161a5452a81bf1706113c400821b1012139446a442781622964516891f150e30e407a80f7184e33544b882110e4220bc1c6905503563d0a11ace7f0eba1d8c36f850912be1c8439987fb0d4a112c2b084730ece011c11a862085c302c452c83d3145a0b8416b8815225e295452b85f1133628ec227842714161a8482d499b8a361a7c3b149998162296452d85a907662d224cac19f157a0f721b4c99506d1265e1ce832505f646e24cac0b114b21bfc2d48c5e86d30da452d42458a361a7c3ad4073850609f40398011095241ac122499381622964342867b0d0228ec52a843714a5263e37481d6931310a441a498381ae2cec47049738bd22e2c457458f8402032c2c7496fa2de468a4b3c0f50925258e1de86ae92bf2a4c182834492b30d7c0588a590f1628b41c8892092af02c46ca4951882e185c00287f8929f29a402f8a54868f03dc1a3818b188d22462a38d6b01910ad63c5891f168e0ad23efc5a3039d0c4e17d878b123e2a1c588869712422da459a88c3093a16941a385a31eda1f7c623428d86260a3239cc0f310cd15263dc843e886f10dc873453791ae3d4221bc8910ee214dc21b8bbb0d1a2f3c4a78dbb20ba17ec5bf8549086e2e1c39c80db12ad253e21b80d703f62f3a4a4c7130ebd251628d86930e26180c2b582e70fe61b5414280d70a9e154c21980d500dd238606b88e091cf01341318e570446004445dc0d1024920f633c8c6a902b1e047a847b58e7e1ed420a861e821715cc0854001800e000447347cb843a0eec1a243ef87de167c2ce896d03ad0fbe4b88a470b46075a0bdc92b0fee247c54383bd02f60fa20bec3e702fa0fba0e3ca470b4a168c59a89711186071c3d7406792561fdc48f8b1100ce073c0eb87b7117620c483b477f8cf6086473e878887f30e8491042ab83ae0aaa065c77f21c5030e061807114cd030e1188f9d07f229742678c1912422da45b281e912f20e74375831f1dee0c9c17f83010c46059443183171496206c39980cb082a030c51f47c796d236321fccc7114b9030e2638a5d03d2119c29e89790f1224845b28b3516d23bc46f380c30646) (ReplayFast.packedGroup 6 0x5c01c91af0886005462c8bec812f0efc0a48941166a250c62a80590072005c04b813f0296110c523896d149a292c8a887af1f7e33f43ce85a1073e0c1c1ca414b802e0efc0a48941166a29fc04b894318aa00e400a886f0dae287c563914a827f01643d88039002e04fc8d7414980b21ec401c80170f6e435409fc86f1f91025e4a08b3500b20efc3d88039002e1ebc0b3839f012e110c8d78a4712da29348a8879d0b3e127c7df80e5800a0c5a04bc56d0ce2005456c403989ae016401c80150d221c6c5a987d704be243c39790cf17021d8c280824f0cd100e602183bf002e110c0018015012a038c4c68a1b090a0e746998756802f005c01c80e5012d02560408043077e016404a40e58bfa005438986ef0fba456c5b082c4812f00e4040804300b2005c22180151496025c6528d33077e2eac4a1886b1e3e15ec4c6409780721bbc2fe8059002e3124213403980b2005c00a8039012e03943ee8cd31435025e040804300b2005c01c83bf12da005434c8097143623fc192409780b2005c0408043077e110c0018b19012b15ec2c6403980b2005c22180951496180c00a87130fba1a444d086650072199a04ac059002e2824524896d0102010c2218003194a19dc2b4403985b641b436e40178072025c06b8b8f0a6233e40b68017031a02542b685dd027e3e8c26c84d11ec104fe5c78cf902da057a04bc097002a39ac0a5813f02922a9209fc14b002a3534304837d027e1b6c2008e5b029600546a6837d0c1204fc36d8401061a0fba09fcd27012e052c09f8aa4829700547358097007206b46a6830d02961b1c36283830572065c216843100de082c0b98abf0e321cdc39d87350aa608bc3d2847f1571065e2ab854f02e637320a5c0150072025c0d68d4d029609f42ab842d032e01ba13ec0150072025c0d6814b1a9a0c344f18575050609f459d806e8507182436d84010a9d052e00a8039012e06b46a6830d0506036c0a58d9a850715b42a941ad862a1b3435141978eee0c5420091ca831329d42a7409783120c5401c8d7f01ae025c53a8d9a812f062418a809707fe00e46bf80d71b35025e04b8283032e0dcc364818906fa0dc418a830d04fa26f4216806f08ea06b43e142d587fe155a0cbc19703120c3401c8d7f01ae00542b687dd21821cb20cbc0970d92062418a830d0eee359c06d816f032e26f40a5c54d0295065e28084f50a11062600a80391afe35340cb80d703120b5405c4189802a00e46bf80970312000c6a6847301d203f40ce87d50a1e010a16ac8231961065e00a80391afe2efc6a680af0ada21720c4c28304fa219485b801109fa3c84354837d1e61025e01c8d7f002a025c0c48d4d015e0e1a0c4c097007235fc06b8777061a0c5436e84010a9e15d44f18e5d0311025e01c8d7f01ae00542a985570ae213cc55a4039812e0dec00a83791a9a00e406b814f015e050c0cb85391a4e1b6416a8f750aad0b5689384fd156500e604b837b002a39ac29883791a9a182c0cb853909aa00e45d89126812f141416a832d050a18ac04b832d0a0a0a14305801b0102449c24384d4865b00541968d4d06ee182424586dd090e1b6a245c015065a3534200856d09150cb624d82d5802a0ecc196877501ae18ac1c48fa3075213fc37f90d10a7206441ea80430f6e250459a82d51ec21344284c56d0bb90cb600a830d1a9a39ac1968c8f104602e40cd85090a72150413e836d1ea9150648e86d9210e3e8a29cc72b17a11426368891d1f46134c2ab450580be21941ee850505ba24747d184af1b81141600a85311cd6166425b849b88e611d62b6814a82bf463c0af447381ae15d4358428d8c160a32206cfa30819109e0388a1a8827141403243278046009419343ef8a9e37342ab43e38a6628d21cbc04314dd0e5624f849b072d0aee17a82ba86d335fc1868c4b0dde0954369807316990cfe3058e50858b46cc36940a5814e029211fc3b90fc60f8c41581d7052639220e3c2130c5a19620e1c7670c2e2eba088c31710c6206c448410d8c0e40da077c6490ac902fe180873281631b9c1ca8d40812b33e45c7819902da005a034c6970fd9019e0d380ef0219012e4c48ba0801712147f840038006287402583bf01622964005878b12561fdc48f8a871622248459a853d12e216943db8bab169e01a41cf8ce30b46109c0338087859e38a2034c3e90f5e0f9c15283ef0fc5012e52d804b147601a428487db01622964005878b012a25c40438c7314a9021e28f891f1746249c475889d1242113c84b86790946070c5fd846b08e603d420980470e7e1ff2034c04b1476296c3ed80b114b2002c3c5892b0fee249c475891f012a25c40348a2d09c2132428f8a5511de113c33c84a31dd2282c2f4853914a5012e52d87db01622964005878b12561fdc04a851b0a3e01a451684e114aa119c0588a5900161e2c4948825123e2e8c543809512e2176c2f08579034627dc6688c1b187e02fc7b68d79022211443248d9d060a001439f88d10ffa16e4025821900ad01a61c683b51c420fa2001c39d05f602c452c800b0a7a1e2c6a089210b4a168c5b48f0718d215041518003038d002e0588a5912e2021c51d806914b6002c50e839d12b228b42708a550cf23d8c17d8d4106d22aaa005c0b114b21e2c523806914b6002c5298087147602c452c8971058a)) (q (ReplayFast.packedGroup 6 0x90600a8e6c84670054469422f802a098201fc015007d02d600a80b48417005469f41dd802a30b20e5c0151dc106d600a8dc8835b00547f241a9802a0d720cfc0151425065e00a898083270054535418d802a0d6a0c4c01506b105de00a8a4282e300542bf416f802a293a0b5c0151449057e00a89fe829700543c14149802a299a095c01514c103f65188b0d145d039e0f991d881c71144249812107760d2a025c4510096322a04bc01509f1020613a866480e317a402fc6731211012e6e587108063038c00a871501021f6c02580711672025c600805f000628d45308527076a17a40188da908dd038e38a80810fb6012c0388b39012e1acc3ed8c01057a017c00187b101c6248449380e716ca23ac4b28a2f0a4e17a433980fd0a36368450282191846392c58684ef0e2200a448540e39ce21e34179867119da34ba04bc0150fb63004533812b1461012e04b83b30fb6017c001804b099213843ac87710f9225e428980e302962484494905502922cd441282fb060e1ebc510839f134a16742cf9223085217844fd881d03461cc20a5c0150f16299a0a4c921123e2cd45438a7f153228846e889a481c7005402f8003012e1c543ed804b09c2149c264876f0fe61d642898a67010229744bc83d30dbe1bac374833f0daa1b4c3b082e30eb60db425984a904ba096433880a300de09dc3c68155144224840e782fb0fd2230a025c01500be000c04b87150fb64574071852714620c0c533808114ba25e41d9838d009600440bb878b1a82248448f90550dd61ba45438ba31186045e2f685ef103d012e04b87150fb645740718a31071a017c0018527060625e41d981170bce3aac3b687f900863f0443f8879126216842cf804a822f005404b8a67106645c2071c05f0c06095c0cf8abd16e20b7414c8915080e135204bc0150766020402f80030c82038c3ac80310a36025c2368a3514c2149c2f488c308de21a4613810313fd025e38a80810fb60ecc07187590062146c04b86710ce61d6c3b18a2f003f1b7c174801e812f0ecc071875902920204018805f0006167408b8a2b0ad6025a0a4c0810766038c3ac803100be000c08b80970ad61e3448f8a87023716748894097802a017c00185270a360ecc3ed85e50bb63bd40c990c90b522af40b78da111b60d7436f8d171842248404b8b651fda0cea08bc51b0fb615e42f285db03662af469388da822b1ab46ec41038d5a01342bc8faa80631acc00a805f000600c40808103130211b45218a3514c2149c33a838d0bd225dc02188c30ff2222c10e821b01ee03d443f88d910ee106c1b183650266045441781cf03560a4c1f2411590961c84766879280970e341f48e4d0095040e69781030a4e03f2081cd2f0ed217a44ba8787123e17645d18ae681fb37fc5148d99177900c6293801501fa00c468c8a608063005407e8a6112ea00c4517878d0b560c0c2ec40fd802a17a407e891f184211b47e089fe81fb2a1c5d187f903420c0c1a08c791451038e00a87150fb6020404585c10baa144c58a87cd0ee6176c2f080e301fa06d42bf906100d6155c83d8e930b8d03f638a87db0b821f343b9876f162a17540d98115023635a46938d6700e612cc05c40e3811615e407e81b5177241840b880b90966115c2834097923e2a1c490855d1b1e174a040c7db0bfa1c5437786d30102017c87685131eea025c897801107aa204a04bc0150fb61c54377808121da144c2fe86d300be146480484b9048a025c03887d30b52172c07181890ce21a8447e87b10516017c3c6891f150e2e8c4798bdf1349038e37785fd0c721ea46cb40978f0240e4344827481031bbc30a407d802a29ac55b8a6080e71b5403986d280e31f6c0b584c880b31f6c2f040438606090201ec05f000500be37486eb128625043d08ba510ea056c7028bde802f04d41b3401580b2020402180170a6600f41dc801500e2286c07180590102010c0178a4b000624fc2bb813f147101c600b85330102010c08b887f10d2005402c803d12da08cc4fa8db710ae040c5f5401580b200f400a8a1b00e201f448389f480fb016401e80170a66282400a8a1b0102010c08b887f00fa28e41dc838d07ce0bac1f48941117a0bf44b685c5169e0e6c42486a503ba02f40818ee50e65005601e8059141200f402c8081002e14cc0218015127a0c0c1c683b912da444c4fa886910d62cd443a888112863fc47268b4f19c6025a01ec0170102010c00a856d09ae1f7433087a30f4e00f41a98f0b029221ac4a18bab0b52090c2d680028293005c29983031f0237dc6db403d8ada00543ee8b610f46135c03880810086005c29989b914420ee401e8ff10eae24dc2d48ba50486195a01ec0170a66020402184d700e20ee451080150fba2d8450c856d0f461b7c01e8003027f113c2094097899e06a204ac39110d100e60e58fd0802f04fc00b84430006025449f4017827e025c01c80170102010c02c9246827f04fc04b860f0072005c00a80810ada01c43ee893f00fa010c5e48c6d077e113c8c88a23142222d412d413f8072025c3078017002a02042b680710fba24fc0218a2116c22f2c50783bf116a31b44fd80f30c1a000c21e8df2812f1e1404b8081072d025e00b8097090a0efc0a4894310d62e944378017090a01641df87b10072110c4b68a4b19e234cc3cf8a1b23e6) (ReplayFast.packedGroup 6 0xed41cb90db0f3102e6100819f03f6080c12783e300aa05bc0c980cd01f62f1405c859d010903361da814903ba17c4839886b0a42250c01e8799072d02e610081fb04060f8c127805502de064c2fd80fb019a05dc1888cc3072e01bc069851f02ba03a405c859d028903360c9805502de0f8c1278201040603ec1c686e50dce1b7c6028689033e07ec0cb8467019a10ec06783570fb60e5c1da851f02ba03a407b80b9025e339c43b887510d62e94700887f213226d440f40fb8dbe30140cf83b5032e0fc421780fb00de1e040aa851f072e198c0ae80f501ee1c843f382111805057661c804310d61ad411040cd88ce1b7c60284110402067c10183e300aa05bc0c9819702be011406683f1085e01bc0aa851f01e60e0c33180430bf21c82066c15f180a0f8c1da824f0876197421280bb0e7101560c981970dbe14f424781770582057418c80550bf63b543448deb00f20a4c20481fb033e2f14041815501ae028c12e90c1101a3e8c0af881b01e60f8c1278045019a0ed4433405582ba0b0424781770dbe052402a82f9049e0a3c0cf81b903f6035c9118a9102bd06e614781ad1f460e9c1d484391ade1f6423c4055832605242f8815d0dbe0b0437286e7091e05dc0cb81ff07c60e341da82570d420cdc10082930efa0aec0af80510372028c02a820f04c60bd403781550cc620247e04055876a17c466a886910da21d4475836506c61adc1368655089a112402a4257876a05240cf81dd0cfa08644348aa710ea46d20ffc14902ee0a3c0cf867d043207fc01e84c90ee2149c911825683ff05240c983970396005455341b9876a086c137836310ee21ac66a415d83261b7c16086e50dce183c2478177032e05ac0da82fb02ba0e5c01e87db03720f8c1d583b5072221a41d6901903b637ac0a481dd19aa067c10d86a103fe07bc3be806f107605541a443ad87c6065c42d887306ca0d8c09986b904de2034296825a837300f417d84e1099205243b78527075a17c43fc819f10b604ee350813a82bb0bec373860f032e1b7c1df868b10ae0e6c0f081db037221ac6f58149110a2a5c0ae84bd83de20e440641098be2113c08444b5997e0982247c4c70581109619a8339040206a207dc5fb0d1203ec31b41a5862a004448b848f03490ede34785fb0e3e089417986690ebe09dc31b43678d420aea1a0c21917ed0aee3008cce852717fc2188636851f1a841008b99038e18fa0eac33506663d9401c41a5829e0e1a09bc2fb02d504c624c8274807324746fe803880ab1ccc09840178d6e005c3f340418fb6300200fc055003e18143c0816b0992285c09b8d0f041e010209bc0550e36007c302801b0f0205ac501831114321a140d2868916be40e200fc0550f02132450b87db0e3604dc349851b0eb6007c3b141378fb601543c0871b02d6286409b8a030d0a069434481d52071069602a87810992285c018816b0f1e248459a800a826f286402a87810992285c018816b026e287c2428ff10cfe31da09bc7db0f021c6c61e8e6480ab00c40b58a2100aa287c339803d1446069450c81370f1224842ce8b6514361324604856b0ee23b5a0d2c03d02d6288402a8a1f0ce60ebc2938dfe82ff0edc09a836706ca0f9c1f4829304de1dac18581a502fe0e542c44137944605ac5108673137204da02aca2102d6258401e860f0062288c25a8a17137212dc50d84c7143219e43c48921124e247c495859f0b422cd444e88eb150e1fdc7f886e7101a075c449885511560aec4f782df0a1610941778045051e0152177c5f1001a43ca16fc5f10e062c1a15dc8551062040474882c3035601dc147c2ef02f907fe35082f51a721d7414781ff05750a3e16f828e82170d045c3810a897319e46ff44b78b3a00f225ac03d144205ac25a867b0cf2280c50c859d176e286a25ac03102d6288c2f8803d0b3a286c264877121ce149c6ff8a1889670e7c0eb44b181ea1cfa257c3e30482149c4bb44ab96e214da0f8c2fd21ad0346327845b009a146c17382f511ce0adc0f8875f01a2049446b44a98cfe3ec2253c1b30bb9045e3b3811686d317f41b444a38ed2177a24dc769162d124622784a280e70cfc039448d8b02172200cc5810031122e2c084b8890f160425e40038b32000a23fc595000511de8158002829f053c0014145828a000a23ac4b1000505060a08002828f051c001414d829a000a239c591000511be255800288db16fc00144618b76000a22ec4b5000511462538002888712dc001443d895e000a042c085000510b62988002822f1da408b4427877e117213fc5fb04fd106e5698ee883ab075423040fd81fa0f8a1f7c0f712cd0f4e27b8476870714946dc412d8ad604b21bec6a11e590de633989a88183008c060437789da12321b9c025113d0dc6013886286db009441641798af205e2004c02700110d768b4839686b71a4c35543598c02191a009c77100250d4e2fd8722868315cc5ca433b8d1a2392196c71d10f50c96346849085c715bc5f442dd869e163a162c71b10290ace37b82b282a718040a9403f806200fa03cc5fb00f10a665a58196850735c41cb427d9652065a13bc3ff167909d62c9800284c3165c001425f8b36000a00ac0151c61097600a84e484b700543354259802a479a12bc01511d9093e00a846c848b00544274063802a018a121c0151c31))))) (q (q (q (ReplayFast.packedGroup 6 0x247c5d18b1113be0ad203aca1f0aee08b43c58921123e2e8c5438b1112c20404513859d166a2d947ea85a513be168c2c9823100ea16a42c58a190cfe10742c886eb06ae1eba2c9ca030d02168c5138b111746277c2d28a8712c204042ce8b6500ea16a42c58a19083a164437581e70c4d16464588317022e206c63388908b17289c38986030d6619042bc851b094e0734693837b0f6e1fb42ae8d208aef15dc2c2c4851f7115de513878b1faa288c50f89611242247c59a8b11174624644ef911b114108b61168031003e12dc105449b8cfe28e2105c39d04150c4e24d81ce845b08b40b5816f02be25ac1cb422d8b1616142c5822d12ea0c4c531422d8b1615dc2c88a01007e08b450a45918b1609f43c58921123e2cd45438ba30b4a3bc42d18505022e3f322c5c57713de3f540798f6d0f16111448f8a8703060734446820f069515de2c585770b0b25b4528884513e915de2c28a6314da0a2c50085eb0aed16162428d4104fa0e8c1d285a3039e1614189c9f90a3e03cc1894585893640444fe449b8f1624845b488b1018a33243e88547093616122bbc2fb0aed163e2d283708b1b121453f458b8f1624a441291a7123e2c444908b35143e288c5138a1b13de3f5488d86330b13246445045858aee169417f830106e1160651b857f93e215ee079861c8aef031430d422d8f8e08b22bac707192d15ce7ce911f14ed00262b5849680030004004457188623a3a2b6c0fb03a110d621a847f029a00422b4ca2f14562f9c51443618a4e0d8221dcebb04e90d1629380f311dd07be0eb834908761abc41d8345042a07ba2b3c6791471070e30981c283ab0c340d481d48ac317c42b044f189e224022b0c9211186249c475891f0946319c57488b68abf17ac37181e70c41009e0138023004a3eb44b0427d84fa25822a6c1cb0f6d15067e48f7a8a7310744bd4537949228ac5048681163914ce23685bc8a632c4454385b300d114be82c8a1e8a4b29342f58a488a432ee423f450f829a11b423f450d8356273a14ec3ed053a0fa207ac86b049e222c8c985ef0bda03d2284cba107d904662d68118836f2d9445888c3036e2b3a03ac51f00e9141e23680108a0b16dc07b8c4682a702140a9438b87720e2c17e831f2162216c1748b110f761d7a27fc12f01d102fe17f80be89fb2f640bb44f9801a1e5a27bc1e3161513d600383fb027113ce03d8da289df1e2c276c91f16223c2c03244e5978609d226ec43d00061016202814d154913663c584d7923e2c4473044d59ef61ecc5d544d38d2a088c3344173839a01920b6c42d02e605b424a855689a3019450044bd948a19fc531445d8ef2117406b44b58ce6298a24ac0031bca11fa23ac3d50031095e23a8256891f298c5568a68889b03742264479930601ba22ec339066a07cc0d4444d88661eaa172c5b505c9112e00a8b830291062e0c589da88770eec4b1443588ba09d2035c01b1ad22b04035848a885f1a847fd4407887a1b6a137c8751b9e167c2978585062e1ccc137836a880b051c2008d69029d100622186090da50fc63038c92857717ec15d82c11c6a09d20fac1f504460a321d6d1e31ec20044042846d04e909c622e8f6104e10a9e3018727054d0e162d4827486f71b4c3f9843d00dd0aee21682930576054a1bacb111232338c35743578c3e189c2f782a106d90b96225856681eb03dc07a8244858b050423f42c1938a0212153c45d0da509e60408837010a09d2138c08504db117412bc46104e907460a38002831f10b48734153829e11fa09acb990a361a7c4b7411f85ae0b9411a411989ce1012063c4950a063eaa05cc1770cfa063a02ad1b32389003e05c8135007a072c0c9839700aa05bc0b582fb032e1b9c37281b503c21a2c42b885f1c02003c0638806817301540b7851f0232064c36f80b9026a1b9c160803d061a072c1cb835f00aa05bc0cb8fa30a3207440a98c051656137408f8149010a11bc6c8814f060a16941c3847f0cc62d44110c84b057a09c20a9c03d03960e5c0c9843509a610bc110814f03f6054c63a8deb041e19c40a48015233d0886186803d070e000c1308775010a2d440fd917c83a33e8c28c803d072e09ac1ba811f09a6000c1308775010a11b423081fb03a244c208fc193180a13740a48015093217c4497879882331b7c05c8135058200f40e58193072e01540b781970b4a2034110826b023e30145958149002a02142f88d910f3200144a083f111ea046436184990005047e0c9803d04420c340e58257023237f45a6912716a212d208cc30d06f6051c0a7814d0c0207ec18788cb1a0e09e48988333023e0464037850d08c2177212bc03d072e065c1f885ff080610041ff80051732000c6c882db029a0524344822884430c3401e81cb072e065c1bf8745070a449c1ac814f07e200146c881490d1230141ff8d2483ff051c0dccc5b029d057615382f10f8104d602a81338b3a05ba07dc4071ce903a62d4847e819b21dc4a180cc817302e40b583e3076a01540b781930582183c1c8887f1282034c01e8521072221a4373860f07160ed40cb8f83041e0b140a481dd0be2086c6c281f110b6031c25e901881a7065c1cb81e10f32217c4cb40b981720b02066c36506c604d409986b704da073c3de85b10cd902e61f1824f00aa05bc36f80b91bd612dc0c981490be2) (q (ReplayFast.packedGroup 6 0x17a1c5cb351de2338c457820b8cda3e141fc40c38186283a068c0231f3a0ebc0688a2081f71e2448f8b11094a16840e740d1944e1e2449388eb123e2c445c58a0312422d94725896119c622bc0e6905480e70c1c182849280bb073c1ca884b0499009e3c0871b09c2043434a80d716721f3400e8abd0b86332c1e98d248047008c01884e10715008e07d898514c6009c03980010a7a008c522867f0f1224845b28b3507220c6c7788a3714da082c01f86df142a01743d74023804e03ec011803f01a20e2e2428cd68047009c07d8a6300e628540118f9081f701cc3c5827d01f5099e785878b04fa2d5c0f040d1800210b428788d70d2a03442b5851b05b21184008822505e61a6c5ea818d04ce11f486c437985e608d216cc42d0a421772168c3c11bc101766f3874c8047000429e86df090a1bac374820b137215740ac85631556017401187a082b3180c38986d50d26146c0ac875f05b24112129c1750b9e11fa105c713054e100458f833f0a0e054a013c02709b2298a013c02700e6082c01f8a6d0bd60bec1298f03126d082e3c580731242247c59a8a7f0dc219040f2cba31622149c2d68f7b168e277c27384f2804f01cc0138a6303ca06de8c58d4083172e8c5888527036e062c03241e592ea1b7c24286b3041619c42b185ad0a36079426782d083cb2524506829103ca0bdc1c58b1f145d0b462d088fa841725d43c480fb96ae2302013c0730002009c50a828318e2285460c8921166a3bc44c28b651bce168418b8b6903d20e7434e8f8b063e188c05f84150ad62912013c0731f7201cc01386810c2225742938802804f1e244908b5716ca2da401388c080131a4c28d800880e7082c1188a27143e00041bc81cd00e619fc50c82d1085a1a5429e851b0ad60b9c07d878a81a315ac28d842d0d2a013406884970866482a07dc9611242247c82a8b351622446c7f88bab0f6e1e8450b85a90dfe12fc0a9827508fe134c0a38d6901f50b4600086df090a180c38986d3087a0a9c21686950a36252485f82f5002201bc23682c480e700042168a1f12c21e24490891f20aa2d9459a8b11150e446c5d587b7169e16a437f82d112be3fc450b847f028e01cc3a3836d0c410e8e35f86bd1e02127c0028f5c86f3289c57e81728417287c5018c19123e2c444908b3516ca1a045138961000214f4105842d039a446c5d587b7169e41542d486ff05a21ebc4dc847f028e07ac039c5e719ee349c03942d1800210b45438b110c82121437086e9039e240c38782bd0d2e10d42ae406987923dbc034420b943e280c60c891f162205cc51341b7962206dc3f38f7a83d7059c310874705421e820dbcba31622149c0328f7b13be391416884f282b3146c349875a826f090448840759c661892000c00102de12dc03a411591ba163c312407580ea000409581490bd205bc0b58115026e1bac1d181eb063e218442d8a9b0ff214fc3124137822a000403a812b02de05ac1cb81490bd2065c6fa851f08a6168c3f84115800204da07fcc29183a1e641668492818b19cc3c38927113a248453b8eef060201840e788ad0e42142c20a844908d503063398787124e23ac48f8b111716248459a8ef100be1dac060805d115d03062db84e9193100060008a4900ea292c07f8a1b01822944018820a818319cc4b687871242249c48f8b3511d62c445438ef11716017c3b5805d0189011e294852b008d01761d281651555011e03081cf112a1c8421084f6800312dc03a8159008e298c000805c80e3051c693840480bb3c4c3c3892116d22cd45ab8a5d12ea147c22985a31f9a12743f8400180ea0564023805d1f3a19c428d846714ba00042bc804d0c9e04543c5849709f6360c22b892108822cd41c8859d0b1a098426d8405145d00064fc878b0b4a24842d188b1166a2da45a08fcd0be617d4000405d88ce29744ba851f0f0e169449088b1166a2da47e685f30bea168c24e806101822254211854680031274000404780ea05640388f13008e1e1c2f48f1312422d945ce854306f1011e4bc8a3f083a1e1c02389210ece17bc2f68b350952168c77880c0808f1e1c61a8921124e07a40f18b65036e22743b588e90fa201743fd88a9130e059c7678046818b380c457407182b203142bc851b00ea01c43388f9d009a193c08a8497018e360c22b84410f16136c2ee892b0ebe0e740d187f717e501c620f8a69051601c220fc7891242247c5ab8b65166a2e7477885a3062724643f840c582b201d4189867313f629a44bc80c510ad0c4e3c4892116ca2e743c38921166a3bc42d2854306f217a42d1831313f50de63c38921166a3bc45b285a5083e073c3e88a7706020dc44058b0a82b301d450f8a270a5e28844b08fd50f0e114c4908927123e2cd44758b11174616944ef88af0dd605641bc407580ea05bc25b807502de147c1cb816b0256065c17d81cb10920784401839b1de617b40f585a3018108b61cb819703961d0a03ac22d00ea00f400f803109c20d1c2c88a3914921494515867f05fa274a2c8c4b700e90d1e3ed85790a36024c163cabd0bb501d603a8a5114361e2c5ab896d118101d603a834714c6168c7e685050f16248448f8b3516d22c4454389190b4a127416391aa868f01d413e878b1242247c59a8a8717463bc42d285a305f63f341a381168b170e2441945778f16) (ReplayFast.packedGroup 6 0xcec0fc81a50ee2330c402801d00de129c0e8822f88c212ea0d2c5fb065a06920fcc5790a361a24327804d08b6125c0088225076e0bcc31a822e834b1a242fd84ab0349073611f80010c1e099c4b08a1713720ee40e6853d0f16350449590550fee0a940f0c4cf0f4107361dc89611436168c3c58d41123e24ac82a87f7039a0a9447d40ff81fe1e2a0e6cba3162202c44b08a1b1faa16944ef8de30569036e76a842d0ade23342a98deb1976036c0fc417d88da175a07fc91f150e489206ac0d501fe065c0b58397029205bc28f8426826323d409886bc81ff05f406a800101fe29a45288985144e0e742d1878b1a8224ac2d287f7039a120c53641cd8dbe183c35985fd04e20eb407588fb087a110c0088291054a11b403783b31596054a07fc0d501fe258450d8a211faa1e2c48f892b16222e8c3fb85a513be3fcc15a839f1a82073415240ff81aa078407f897914ca292c1ce85a30f16350448f8b570dce0c4a07fc2a312da29343c5839d1242249c48f892b166a2da44758b110fee29fc74a894d1fe6338c267807b0f4221640b2816106420b0c17f83010cf603fa0f0c17d000217f4377807104e203ac00882bf12f21e2c5ab81e10a1e0ecc5c78084857f000406a860f0d660a8c4b6805b0f150a8e3c5892116ae22c45a188c08207146c081405b80b6248214fca41218a27f20bec17d048f0e5c11fca27048e28da0bec0d502fa05ac0a4816f07c60e444a0887f0726065c2d282bf07722a0426283e9169e1c3448d417d81aa26e40be89611436288450b8fd507721e2c82a8d41123e24ac58887f707960a942bb417d848e26e489a8a3112ca28ac2d1878b08a63504490891f12562d5c2d287f105460a7c5b48b110fee0f6c394817d1fe6246a116cbb90bb907a651881bf1409035600081e9072e06d406a823f001e005465787ae81ab00042638177029205ac0cb842d07c60eac17e83b907220e6c424889b1282076c05d8a810aa600542b7844f0bfa1bbc06a8e41045907a600084c70a7a07a45348985144e291433c878912422cd45b4839114fe28dc267823f14da1b9c1c541e9800207a43c5891f162210b40a58bab202616a465d847f0ae2054a188c67b0cf2281a11fc42d0a1e17f43778aa50296100435141e98002131c29e860f0f16248448f892b166a21d458887f703d2258450b89b90f5e338c1dc8f43099e415411f83e683d307a4359892116d22bdc1c8805b1461094e466836719750356350842d0bfa1bbc6cb8367052610e41be80d5028a094c2a9422d8dde17f40cf84c702ee10b40af8e670822155c31e8e5d129614cc23f41e99242249c1c888eb146228a485c883d146504de2cf81ce80472ba4258401d9172252c6f44001804604ac0b5822d00620904007800109c20f8c1c88869003a067c18884fc803b13841f187810e361f6c34a8cd5041e343c3348605003a117c613834702bd0006011822d0062003c120816b0fb604ac000814903d2067c09b867502ee07c628d856b03c736841634137804605240da822d0062003c120819302d60bec01e812b000207c41f184c90ee2149c09b8eb51226222c70688d910b6104443488f703c6153c3e58419125a0c6c35741f1804606d41168031001e09040b582fb007a04ac00083b50732149c0af8eb503e215bc20880bb0ab107a617d803d03d219dc2938e0c845b0e141168671004605ac00081b5032e0e5c0e582fb074a07840078241111632ac2ad8756870b008c0a4822d072e05ac095819705f6072c345839b0c86186449287b68637065c2b7856b02be05dc77187b4845b008c0da839702d604ac0cb80010a7a0e1432081cb045a0bec345885703c2067c1cd88dd10d61a540f180a5074a003c0c982410c3e0c6c401887f07ee13e21d2c19710ae02ec345820f10a61dc48608395908a057a1c2c023072e05ac0958197029217a40e582fb084e0784294886b18aa1e444004323813a05da18fc7e71a7a19b20dbccfb214e25047809172808f1bac4c74023808e008c0188485036d008e011804714ba287c0008a63063e3f2488f8a5f090a163449c893111f22c4435e854119f61264216838482af10b413a405b966a29fc2678391110e2da448f892b16ae2c445d187f703c225346718ff30d5e19b445288c7119220bc376805b139e0a8c2d381ab0646055a18fcb230d66011c50f8975166a2da453f84cf192a40640b282a311f503463c48c971242160c31840bf91862bbc02580be80bf1bc426e4047808e007c0188584808f011c01180010a7a034433985e90f1224845b28b3516d22e74061831f144e29fc374805f0717347c3d0431f84620a763398789123e2c4449388eb1082248470985e916ca2cd4061892b0fee082c01683c320aa1d9414e420b8ce617a45c58841041625ca068c02314d22c8c0118a2112f2000429e8b351de229fc37480d10f42059442b40d18046288459a839d181e1e2c062c1e5123d017e610891f0bd2017a061c6eb0f5e0a8431040c18792256a02fc5271221011e06880231f3a000429e8e711242247c5b28b3516d22e8c5ce8ef1008e29a450a85e903d2379c1ce869d063e3f6c2b5876b0f42291457380c4808f03440118e7112423e745b28b9d12561fdc48f8b11124e23ac00080c31c2617a45c58841166a3bc429e838b03d23f742f480c1008e))) (q (ReplayFast.packedGroup 6 0x62e185872082cb000448f8a87085a488c29d400d801a29743c5910b12ea059451741898f120596490891f1256044c59a8b110fee3fc43cc8161854a03f626788fa801b00344bc8a31242e0e343c58f431a82247c4958113008e2c443fb87e307cd00362f486730f122484493891f16ca2cd44758b11173a030c89980fd001a04ee89a8a2b0b4a338c15a40fd8ce61e2448f8b110bd2249c475892116ca2cd40618b9d01fa0036006897302270ee482a40fd800214f43398789123e2c442f4892711d62e2c899892116ca2cd40618b9d12561fdc49488251c2604ec67180fb0d4a25cc216889302ca0fe40b0922313e2044c5e6823b0472188c81180fc82430c0c079878d1242249c48f88c311d62a1c5d1852b0a522a6480e8ee7078e086c09084930c9a35d438184f0830700042b582e083031d343d74173800207f40f9847882d712d4534413b9462259451b829d145d034e18c8000817f167c2d081cf0fd6212c13940958b5204c2016ceb919d5008e0168bb2803b143c1368010801b16dc1e687b880030034000801d003f17ec3448052803b00740da800d0062003c0c9801f05f600f40a485f10a4e3c4200ec01d001a1f6c38d80010bf61a2401140538fb61c6c011c78116720c743e6401d801a007c018803d003a149c2ce878b22a2313200ec00d007a007c00084c7017e00c4011805309921dbc307878b04fa248448f8b3516d22a1c5d185a1073a29fc2cf86df0dce04ec00e83610a4e106417d8c690b562ba40f7405380a628c404a86a6817f003400f80bf09921dc42b7878b12422da42a980bb1e0d02fe000800d003e00c401e89b9098e350405f86df04a60d9c06b40bf8f1635044908927123e2da41c888eb1746168457b8a31146628a450280d50cc6113c5738d1b21ea16bc33640bd970e34b4037401d862200743c6405b94ca25f4520915f09122842029c55d0a4e244c43488bd12421e3433c818113e5008e5328a41068a27f200ec92105f615f2006c00d003a376c029835f003a016c320800d0266149c3c5827d0b5a248448f888716222e8c5a381e513be0194273861d1a3a13d401186ae80a700740068f0b048e41fc099401d8002016c34485fb001a3b5421b80d302e600740c48053017a05545c38ac500de409405f82930552022418a87c0817b060c0b58397148a28545008a6d0f160e7407982fb218a24842cf8dcf19ba02f41b940bf91ae10dc76a86890bf62e1c562806f052634e41578805062a33842898d2506a1014e21b8053017d05ce000805b086e3b5434485fb001a183c447837d02aa094c13e816b072e289c500803f0f160e7429380f305f629b4490891f0b3e3504574817b19ba2a1c5d186e71af207ba0b5c27d02e60e540b5417384fa1e2c48f8b57162223040b940d38002016c21b800d0316014c0c480d3017f06340d880be831b3b54344818c81a73c2c069418d8ade02b40d98b8700de34e406b8cba83173c2c000805b086e1a24006888f04a6034e06985ad031502fe2b78089086e1a2402980bf1f7a004c13f88cd041a0a4c69c88ba817f15bc34485fb158a02fc0ce82e28317062c48f878b072e2a140af418b96222a1c2a440d3944e10fc04a8a36817f418c6f5405b801a016c0a4819702d60e5c293842680b70034000860f031a034c05f859d032a016c52840d3944e034c51040bf8c1e062c5348985148a0e742938679089e2d9c6a08921124e247c495859f0b422cd45b488eb17461fdc5738bdf0b5e069435286af00f619b40eb890b0cc6127405f41a5873a0bbc6e5849d11f5062e1ce81a512f228fc3c58d41123e16840f2818b0cc5069629e860f00b71e2c48f892916ae0694588882518263fcc462805a834b0e74490891f12562cd45b48b110fee168453f83270b663fcc252859f105e14340e7418d801a000426389c9098e376c26381950b3a131c307896d0f162c4c380805a81b70f3c02282171d32194a069c0d31431035651886791451034e33c8b310139015685c8b12801b000406a8055032e05ac1cb800d01b60e52040c689087619a2006c05502d6000406a83e30722250443f886907260e5c320860f079236dc6df80f715a2034c5a7800d09e5015600080d5039a01540c680810a1d0636000811f829a11b434485fb0a1e09843b880850816330c54686ef03ea056202ac0db034a0154040c6890ee202142168bd7047d01560d2805111ae1a242fd8055002209c40c68267003a0a4408f814703a205b404087731bf90a4623f8275028e3cca133c2252329015634485fb0a26118402a847f1daa051c402806e834b1a242fd81a5045f1dc41968290834b146c46b86890bf60694027832519860074402806f028e0744117847e834b10dc46b81a500220edc34d86ef170e1be42b641a5a122118412b822302a5036e34480db034a0224133850f047f0b0411f4267836211b428d85790bb9069606d8689034a07e4133827105231dc448b808484e3235c2fd8689002207e402a811f028e07440408ebb0ee619a469282db070d047e34485fb170e08d408f884d05e20b4c3b983b106fd099e344808d08c208fc02a415d8562057211fc5fb0ee2278202ac5fb08fe09d40a3805483f31a2416081f9002208941db8229170e3aec0e841f988c21a2415d847f028e2e1a0d2c8d701b61a242fd851b0af2) (q (ReplayFast.packedGroup 6 0x48421b84850a361a4c2b582e7178a3c2c0c4804f0352002401d8353086605ec3af865f0ef6152c4bf845c82f7000428d86930ad60b9c5e2817b0002146c349856b05ce10dc0bf84e28313000428d86930ad60b9c5e2843703121d7c46b81b1032a00042b581830bba07dc2d4818f1a55065600081b10ad611342ee806f0b5206643e1818f87121ebc3ab893714c62d5c1ae41898002037428d86930ad60b9c5e28795218205fe17b81830ee22f5a0b9c0010a361a4c2b582e7178a10b41b781832446153c09681f703520b6421981ad1f3e11b41588e26824304840b9815882f70ac415781ac82e7000438986030a361a4c2b582e70de2349c1b7877110a60cb424590b4824300042b5842d06de349c0ac40ff8002003428d86930ad60b9c5e284371e16072407f811315fa134409086ff02c3000428d86930ad60b9c5e284370306181c11184d307e21dc4128854f09c611f42314121890a3c2c5688e9b146e29b418185eb0a4e161c642411b91ae074c00841138002146c349856b05ce2f140e4842d05b2154c1b7818308da17dc0b9812d0446235c0ec82f5055a08d207fc51b0d2615ac1738713030600043018bc5086e088c1f881f30ee209440ec827b09c503be2ce8a51193a28aa06ac78b124222c45ba891f166a3fc45888a2b145e338c88d8588819b167429b8a5080ab15ac28d8f971dea17940d7848c806f1e34490891f11862a1c5d180ee806b1f6c28d857903c500360068031007a00dc02a803501aa033459686a6819b19e44f98a410be2149c8724035801a015401a84c7007a1e2c48f8a87023620fa02ac001006e19c401a8055031a080407f40558002003401a8037006200f416e84c7032a19ec5048a0507be284201bc00d006200f43d880cd00aa1e344908927123e24a44958875110e23ac54388250fee469c3538113024217c401b82df071a0bbc058859f0b4205fc1024121984e27f2089ca330be20482060c44f15ce030202ac00d0062033401a803d098e1e3448f8a870d4e046c02a40cd806a00340188101019a058402d8113001a00f44bc8a31076a1e24058838d060641547a1859f02f60aaa089c00d007a17c43c6891f150e044c47941618002080435080ff869e032c5628efd0b16324206dd0e9000103360008035001a00c401e82dd098e0654006803d0a4e1e3402a8921123e2a1c80d8cde818303c406d4055924222c45ba852700a900d60068031090a00d40668031090a030201ac00d0062121401a8a31166e1e2201ac00d0062121401a800d007a1e344908b351fe220fa01ac78d000203fc01a81a91242247c543800d0062447c01e852711860be40c48cdf13162c9201ac78d001a00c488f8485007a248459a816100022484006803101fe447c01e80350a4e230c181818980022cd45b28485145e28cc5668c0f03b60e240d640ff8f1a00340188485223e00f44908b3501fe05867f881219452044e29384b881ff1f6c0f840cd8ce63ffc51840c19ffe28ba02ac91f174628cc5158b890ac100de09089f2801b000407f800d006e29a451b8f0b0606391c50a8b6b14da17c42ce8a51066e0e64500403781fe0034785803714620654181838d12f2131c51f805514ca1e2c6a080b116ae167c066405580021acc5b58531141e247c62140379e1603fc006803700aa044c0608789034a24c443e859d1fe225b452690d5054a1684181894104de3642089c0010c1e1acc5b58161037e16745044055831e00de78580ff001a00dc08980010c1e17f43778b6b191206343c48189124e25a44ae8847175100de07f80550002259478580ff001a17f43778b6b191207a4502818d1452247c723877f006e2c443b4876b060a0c1c20d870d0b66220a089c78b01830ee4490891f1256044c59a8b110fee3fc476e879901820f2c15284cf235905861dc89211256044c59a87f70b3a3fc44b68160831f20fc07fc001001a03fc0c78a69130a28dc5288f0b0606391c50a8b6b14da1e2c2f88303071a248448f9055166a21d44898a871fe20d8c2918d870cc607042a8418f81fe063c5188a4b03c22994654878b0b4614143838709022602c46ea418f83c206d40f080ff0532063a0f0c14b01fe003480a81cd80021bbc2fe84010da62f143bd808503f62cac8ac8638836b2be40d2cb11150e2b443218cd52171067629a909d07b5063e3c4891f1622249c475892111ea03fc006860f031e11ec4a687010be230743cc85b71f52322c166862f0b46169445387f509421af20c7d1d5146625f40c440ff800210b4911878b123e2a1c29d8001085a488c006818f0f16247c5438b110a7a06745b58f0b0d4e2b443cc90b901fe27f20cec78b125220948d3892b0fee248459a800d0c1e06340ce8a31242e283c7f8811305da07820cec78b125220948d3891f1622249c44e819d077206220ceca0513e228a46718ff3008a113c4a68470831b0c4451f8685141d05967b2847e82af0a7c508404b800210b40ab8443087a138c83d86f3104637ec041400d801a29a44c28a3714c617a4339838d0f122484493891f16ca2cd44758ba30e8e3fc460780c302ca0a2c52883090b4a2bbc02381cf120a012c2a84165801a298c53486730f1224845b285e9166a030c51b838d181e1d1c48f8ba3124e23ac4c281650052149c57385a11216230c184804b039e) (ReplayFast.packedGroup 6 0x1184228826080ff000434a8829024a349c0c4403b89d60002015c5a9094d007e230850680371a7c67a4017822605ca006c00d0036007c00b80e90002006c01d8017001a1a2463a8027010a00ac3c58d411242247c66c88b1166a2c445438b751a8e2b445d586ff0e1216a4040820f1ada0e7c09d402b8002006c01d8017001a1a2463a80270dbe30148d9878b1242247c43a8b11150e3c2c0158985146e29b452880b1071a1b941818c2506ca169421480a88057021427240178002006c0068689019e3b5403780df002e248c00087af07120c3c06b8557069a097200bc001001a006c76a8689019e01bc06f815500fe1b7c6f5829303f62f1406b8f0b0f16248448f892910ea2c445438ba3104a430412e853b0056469c2c083891ef61b9c00b813680ff0004216800d003600ec34480cf004e3b5403780df0aae10c43c58921166a05fc0fd830f00fe37aa053c51f0aed0246000842d0fde155a034ca390d0a2822020ca150d0a2912013c689019e1c4c45c8de91b2e383c7b487550cd1006e01d80270ac60244013803b0ac6006c242878912422cd47f880010036121401d85630f12248459a87af19b20e245b2828700d200f42cf85a1145228bc5028041073e35540ed81df062e105429687330f7e0be405380ab1a5643144f840278036121401d80b7004e024600d803b0f1202444904027801a01a43ed802680d3006c01d8069164602462428b65166a1ebc66c838d145e17ac2b440698036121401d80b700d2006c24287891242247c2d08b65166a2c4414387af19b23fc451b8119073e04da034c01b090a00ec3c58d41124233645b28069050e0244066c53d0bd607aa034c38d00d102de7ff8068813719fc8a08c62811b08246ac4069945219fc517404194663f84517401b8062006c359803b0082158c3c48921124e247c59a8875174601a44c28a3714c629141c68ff10a4e1bac184808d0bda10542238e7f0b060ff2046c5a10b3e073c0c580be80d300c401d801b0082158c2768788808300c400684ef007d00ae5d18a871622003432080410afd006e000803d0076003404685630f12248448f8b35150e033401586df1a4e1ebc1c4801b0ef2026c29d81a902e201a405b85a920c5026e0008779036603640ba833908e60f4455f401b800200f401d808d0ac61e2449080cd001a2cd401586df0f5e0f6478583890de6247c5438875003614ec0d48069013616a40b2401b8002349c136918d0c0606cc06c8175025e035400d844306522afc2078275067209ac22285a905f20dac12140d59a4e0504008871308be051411382810e9619a2015c00d011a00ec3898603054e1b4c36a8ebb07a20b6c3378771005611fc069803d1e1600343898401054e00ec04685630f12248445880cd16ea2cd449587f7123e2c442d4846d1756356c51b8a6314a238bc14580a320aa3fc415286e902020c24088402b800210045e286d3087a1b5406a806f005609ec057833881ab10040a08d5b02890336000803b011a158c3c4891f150e2c440068713007a10b402592230b522eac29d408d80020034389860300761a5401f808d0f16247c5888bab0b5209e43b880930dbe349c6a0838908fe34ec0b4817120c5024e38986950c0609e43b882a70da6100475d84d3111a0894008847708fd02360008713085a023469386f301be155c7bf8ab507fe383c446408d80021c4c30186d30daa100475d8bc509a62234041822501c2383a034c2490f19010618180688077003428d803b0e361f6c0498347157a01047cb83d7032208ca01dc51b001a048404686df01aa013c0d48d41071200ec66c817b00021a4c5c38325006500ee000808d0dbe003401d80d50f16247c5438d41071204840d48f0b0d261bbc06681a10a76083c09188530b521dc40b28e2481ab00ec06a80e98f16247c58880ee81ab000428d803b0242003434984cd011a15e407486df01aa2e1c19d81b301b235041c48175061e0512074c6ef019a000469380d903661bbc36f83d9001a129c23684610bca1d3c14083292005023601d878b123e2c440778001001a00ec046878b123e2a1c58881210352013c0ac851b0d26035429d85fb1986033c1928e85175601bc042814501d10236006812102b200ec349808d01aa033e00085fb22dd02360008579001a04840ac803b0a361a4c06a85fb198630146f5833b00de07ec0c780010366033c2ee808d05ee1d7c46b80f9027a049c1958174811b0234044848c831f02140bfc145092903562428d4119b203544aa41218076003434981210dbe05fc0c4878b1a82247c1c48cd916222a1c0bd80011e162c6c0d0853b01de10ac10787b9178a42442d48425197e3d9413041898002146c2bc82dd069e0134134849709b61bf20bfc00102423c2c00686410d6600fc693882915fa1e2c568891f150e06841678ce30fd90486000800d00f2048424281251a8233640bdc03b0f16247c54380d50a750496000851b0d2615e41a7804d0c9e41041ad84590236033c09241218a36003434986410d6600fc3c5891f16222eac2d481e501ff252417a87130c060a9c36a86d30236383c21e885300de1dc4162403b8002146c0068693086e15ac1738bc501fe048401d8e7702f6013c0d48009086631fc37e417b800205ec15b82b91a5505ee000844d00dd00ee000800d01fe)))) (q (q (ReplayFast.packedGroup 6 0x20a1c201000105060f9800082170d3c000403580921ec4006805b05161384018803d006a02067ce911f1ce22484493859d0b3e16845b288c311d628245248a4b149a32947f08c09060e2ddc1f987e0806b00040248031001a016c270803d069e00d47898001001a0c343c3859d124229244c58a4c80b700041e284c880930004006830d0092032c040805b130a010450a8a450f12042c2ce8a510922026c534410b8002016c0408049001a03e40858a690d12033c63a80d482170004006830d0092032c040805b00821e245228a15130a124202dc0010102003418680490196016c338818d019e026c63a878b123e2c4473080d581aa0214602800303fe125204dc001061a037476a8fa304b9016e04d805a81b3000418685fd045645d44e0405b80020204006804900b617ec344916f01aa37ac60281fb01f202148d98003092a07440dc40d580021bbc5c383a9028e03641878efe80b70004040800d061a0124065810101f21e1c490891f11622cd45888b75029602dc02d80d50f32435428280da816f02dc00040f781b6147c4ef40d58f0e24844588b75166a247c1e180d501b72c445258a650a3e2d1c84488a081ab0f0c1e08787124222c45ba892b0fee249c475891f01b6169406a40db94723d348a88b96816f02dc0428c8e819700041a782010196036a040c049021602046ed8001001a01242bc851b0282020408582dd027a03da0a0c0010d3e0b742fd80cf0676330c7d1806f01b20c3c0a181410e262fba0a0c0010bf6330c7d1869f019e03ac5f7413d8b3a0472075c0010dde17f407582b317c90476504867b149503de04d808180020034024810b05ba04440a58081051629a44c28a1514a219ec0df81870dfe07345368561077a03dc3bf40818002003402481110296146c2bc82dd0d3e042c186878b123e2c441df87b70f721bfc2d481cd094e02045c385ff0c021d7c0a7815d05ee0b5c1698386822317ec001808081ab24640ce80a68103000434f8cc322de3e8c037814701b20c3c5f740498102003406a85630f1224845b2811d009208245288d59011f16740014049823a020406a85630f1224ac3fb891f1622248459a8049020216742d0859f12da292488d85b30852073c1df8bab106a1edc0d586448093158c3c4891f12422cd45b2800d000612143d7828702ce00742d1804914be0e7c1a181d70e120dd2024c0d30ac61e244908b65001a000c2428b350f5e00742d18167050e247c54388b10202233c05985172236077c0888049011e0efc052411d8002020406a85630f12247c588892116ca003406e856f2446156408e80d708223a4c2018f7f1ec2356208ece6101f30004216922281ab020406a80f91bb616745048a4909ae306207cc08101aa15e4006811d1ce203e44908a63142a29a45b2800101ba11342ac8d6508220e3a08ec081001a1a4c00080dd0af20c34226922310ba3e8c6b2877107a20472097cf9d0b3a167c4b68a091492292c7eb87cf01f50356040800d01aa1e2c490812f0506285452885a5000604ee5318b65090a29b46ac88cf0bd6157c5748c6706e104be06a846700931e2c49088b116ea0494320891f1622249c42388f5166a2d940068003090a35040248121025e04a658886811422446c094404982ce1214588801d0b460124097ca5f073e04a6282858880932a1c588810122360c5c03087ff121a01241df80ef0f6e2d3c5088e990e1d049e48c8ce3114104967ce878b12422d945ce891f166a003400186d7090a447c92388cf0e8e30ac30f80c30b4a254418b41238dbe0564242412194121a0452440f99ce2247c58884d520fd03be2f58167001a0d7c7c78d550e8e030c0308349114e21441df8bab068613044af870904990356000842d0d9502060008081001a0c340e480d51bb60004006830d0392026c2ce80e081d3046409b40d58002003418681c9010203a406a8dda81d3000403f800d061a07242ce80b081ab0004006830d039201fc11887871242249c48f892b16ca2cd44758b110fee2e742ce8a49149616cc88d820a8137135c3c340818002003418681c90102000c06a820914c6026c52240d5800200340018485061a072406a878b1a82248448f83a1073e22c45888ba316ea03842d181cf01ca19fc5d58a5f0b6e147c722831e81cb2c445208ce312320c7a070c49b14910356000800d0006121418681c9046232343c38921123e2d945888ba3050e00740598a5f147a338c1cf851f1c8a2282059c0d30b4632340b38357119e145c20b854503860a840728a76803b0a1c524852503d5000e000830d00e202dc0428003003a10f43a9408180020034186834f009a1ab403f85790a3620a43278269092e01bc22283ff01aa040c6af808102a602cc0f9812904ca0ccc05d820f071203845318b0d129d038600084850d5a01342bc851b092e104403f800d061a072407080b10a3e151c5bc87ae81c301fc88f86ad009a15e428d84970822193c222878712422d9430f8a5d227e2c3a06ac0010d5a0d3c0268269105201bc03f80710102040a05bc00100e2035201dc001001a01c406a8001001a01c41868085016e24746fe8b4d16a20f7412f819b0d9e1b4422186c900760dea06ac2850c56182c7d186f1080d02de000800d1f46017c00640b1949619cc52440a9800232344a98c2a8103) (q (ReplayFast.packedGroup 6 0x740b38081016604ec50a40b3890a32341cf878712422cd42d1816716ca0a1c49587f7123e2c44493884711ea001c05980c1824e297a059c467191a0e7c0eb8897150e2c4432088cf01de2c4401a89fd1422029c48c83c105d61edc1f68e99020a041c7b58455175d02ae01a800d06be145c05485eb0d822aec0dd8be0815327f450885391481020601b8485004a32343c3892102ce2d941438231003a020404680b3073e297c09a8342810300dc0128787124212146468b65046200742d1816708ce0e7c010808114c629b42f580ca81031214646878712422cd40b38b65050e168c1cf83171072073c4948825123e2a1c58888f5006a0efc5a7808113f2297c011831e810300d4077893515ad009601b8485000e190401a80810f12248448f8b65166a0a1c3d78167004a167c054839f039e025450a8a63140229145368d590a4e3f8420a87bf03be1f840b181508153009401b803501021e24490891f16222d940278007001210447308d58804b00dc242803501021e244908b350f5e0e24003800d02fe06a40c380bb02e60092040c037090a001c3208035046202043c38921123e32345b28b35150e2e8c14385a10b3e0e7c0e7809514c628040de80f1022d0256588811903c9020600386950a7a00dc242800d085a044c3c3850f191a248448f88d716ca2c441cf82870e9a132c6ac8bab0b5209d423f8ebb09a619a402fc14f044a095c0084037800e1904359805f0f0e247c01b820880bf003400386030e261fcc01a805f0352030401a81a9001a05fc369833f03c6081c04184ad033501c6389856b03060d6c035405f8412001c3598641007e03143c640378b3a07945284025806a1e1c4908b65050e009406689f90df62832012c03513fa03cc0ab4007800e00f401b8031004a149c0404025800e00c42428037006a00347388921166a1ebc1c48b65173a24a4412892711d6211c47a803d0b42167c88f817f073e06a40d081d70152061c0ed89f9141a297452f80bb1e5224b403386ae800f00dc04a8071012a017c88f8485006e00d4006817f06be14f4068878d1a8230ac4908927123e167c2d08389073e076c0128b6511ea23ac58881cf062e062c30f88930176030c50a8a69140229b40ef90f50a5a01742b980070156431421040c381860464532409580be447c2428037006a02543c68c8d073e2484493891f1252059c5b288eb174620945ce80c714a228545348a01091e29b414585a321ea151457781d71db21aba063c037024a0256006805f223e121401b803502fe10b43c68921123e2c44063911f090a29745318a5f227e025467d40c7835202a202fc05f0412027601a87870b3a247c4fa8a51174615ea038c12f1bb5017e00686b3006a00dc0278e711242249c48f8b65166a211c44e88eb16222e8c5ce805f041a06a42cf809d00e2030637881b2813b03047f980fb2236027451e40c1806a285450080c11489030e2d9897280e315ac28d81f3067e2a9439e80c680bf05fc216805f00e206740da83d1034100de01b80c303d600f488f82310f1a248448f8b65166a12140de865a83d700c406140cb8516032c53140c38416447c242803704621e34490891f16ca2cd45888b9d0f5e038c0f58167119e168c06180cb9856032c53b41eb94a2292414e8a4a806f07ac01e8037046200d4109911f0f1a2484493891f0b3e16845b28b3511d62e8c3d781bd13f2297452f80f115ce0e7c38291aa837b16842cf86210186034c0de8f52842700c40f5c0370462082c88f853d0f1a248448f8b65166a2c445ce87af02ce038c3a380c30c42034c0de87f90a4e07aa071ca5d01c6298a105c6b3006e08c4104878d1242247c2cf85a116ca2cd4588820d173a1ebc730839f14c60c5c2f48527107224d4461419187120642068d11f14c6297c89f80d081c72b7c52f4037890a00c410584850d6600d43c48921123e2d945888a8717462e741068e61140231bc07985270b5616bc01b8f6d060a0c1c071420d83ca29a2105c4850413000c00641d582fe07dc0f841358e12029a065c1bd01a501260bf842d0ef500d6006817f006a032c02487db099213843b78135031a075209ac5790a3604d47158b8683ab01243d8800d00b60a2c270803102fe00d4065803d0f122484493891f116223ac5d18b750b3a28248a88a4d1496086487a846915d21944183849307de16bc6c4400183aa000201cc039000104d609a8000840b0a3c0004203885e0002100c4250001039e073800083ff238400041fd86d200020fdcb6b0001071e0e3800083ef095400041f585ba00020f9c2e1000107c612e800083df0cdc00041ed890200020f4c3590001078e12c800083c30c3c0004033806600020e4c1c90001026604c800083b30acc000409f813e00020e9c2130001074637a80008107020c00041c3978a00020e0c36f000106fe2048000837331d400041b5923a000203cc079000106ce206800081a7034c1b641b1931600020d7cbef000106b664f80008357488c00041a59aca00020d0c1ad000106767d1800083373e9400041999aa200020cacb4d0001037e06f800081bb03740004191866600020c7c0d303d9062e19c8000830f0cd4000417f861a0002064c0d3019105ee1d3800082eb0ea40004169866200020b2c32f00010576101800082ab07dc000414583f6) (ReplayFast.packedGroup 6 0xd47b2817503f6033c01190e1035d008e0068021003201e43c58921123e2a1c58888b102861be40d281fb011a08c402a859d0049008600c800d09c200e40108023090a1e2c6a0891f0b3a16841cf8b1112da29440748a4c804700fc010c0350072001c01d8485004203843c58d411252168c2d2839f104a469c0e784bd0f16247c588800701ca0efc33f87b700b2297a010c03b090a00d400c80390462190400384670f163504490891f1252059c5b28b11150e20948d380550b460e7c03081cf004223c4343802314da0a2c2f58ae918ce034c1b88624804700d45438b11077e1edc5a7805f0046021c336405f93fa016667187e680ab00d400c864113ea294452683bf05a2338c7f58f1f169e01ec182821e807300e400c8641000e00d42d0859f00aa00fc242878b1a82247c494839f104a469c0e780950979015600c80070ce200d4006803f0ad6146c0c1816105ce181c0a082230e3a121c14b80550e6e38f4040806e807f006426c803e807300d4006801904121214216853d000e00e4028878b1a8224a41c48167073e209401991a7029a051c3d084bf00de0bd40f6822300bd00e60898018806705fc6fe819516a211fa00cc033007a001c00c806702790066019803d0b3a00340198019011a00d40a1817f011e01cc0c58f651bfa06541ea875920c2144455e80588067019c0038089023a167401c401b800e19c401a800d0bfa07643778cc30036067403781a9006500e60448067001a001c08e818d003205fc001878b124222c401280990316078401c8147029e2e1c03640998a3600d402780070ce200340ce817b00e61be428a814500da468c2e68152804b00d40068003000e19c40bf80bb1eca027401280390a3a377c04c409d82d201ca047c0070ace292a044c019011207ec033859d14a246bc58940898032019c003867101120b040dc8143006a00340bf808f03163d94012408f801a07ec0a180070ce206740ba86f9158a080c2ff814f0929022600c8067001a07ec0a180070ce200d40bf80730316026405d8f650822019c3c58921123e22c458880a915ca1252039c0070ce200340bd8175017901b62ff801a80cf0064003800d011a131c0c6401d81be074c5c381be8033001c00c80b1096e001c00c80b1006a00743c5891f12522c445d18825234e015c2428d410a3e24644ef80670ce6297c1cf88a080cf1e2c48f8b11003a001c00c80b112422cd402b80350a3e2e8c4ef8929104a469c06d4057811e003200ec16b000d00660038f131f3a19c400c87db0a3615ac66582c68033001c7898035001a0064242851b0ad61e2c6a0891f07122c445d180e30ce627ec5348bab0af616a4216822d004900660038f131f3a00340bf814b1a9a146c2b581830c160a1407387c1033a05d440784330e2e11941aa4007801a00742708035001a00740338019007a001c0bf878d1242249c494892b166a23ac41287f7234e01b41008f650b3a065452589f5149a1d6438285a100ae137c336807280db00d400e8019001a001c0ce81750fb6132428c876f198605c477a401980ce003400e8007011a00640ce86f909921dbc0fb4019801a001c00e8035035201b401e817f0402068406f8145003200e423a80ae803300f40bf837f07020a2405780890031019e018801d803a02740334073826e198c5c2406780ce1e24490801d14a21694003828b00e629b401a8a01125220948d3892b0fee247c5d18a8711ea015c6d580f31ed635e440885b91dce0eec46888170ed200141a5866307f60b3c35e401d800e02cc00e4067803a001c03980b3000e00d43c48929104a469c320892b0fee247c5d18a8716221a2405b82d119c603042d2891900cd030601a89f5077e340c7f5834306961dac37f820f0e9102de01a89fd077e03cc02b87b706960b3c3f640b3806a00340bf8689011a02ae76a80cf0352067403780df030d01ce003801d001a01cc45c868903f61c4c16d8d9701d609dc3344073800e00742fd800d0d121bbc0e880df03a901262378274803b1e2449587f71252209449088b1000e00d400e853d168601cc0248a69140229b414580570ac101263c4892111622d0c29e891f17462c4459a804901ee1e2448f8a8716220efc7f580f30f6e128c325834a80e70074003800d0296167405b40678cda1abc3318d410b4612ca02bc035001a05fc0d383bd00ce0fa41c480bb0401012601a89fb15be27f200ec789123e2c4400e80a9003a1e2448f8ba3150e249c4758007006a00340468049130a29a45008a1514da43d410c8341168a015c039404982961e2448f8b11000e00345d585a90b5a10b402490130bfe054a036c06d02ba066a054ca51077e4352046c1430d4208143be8b870103037c0d2401d8f12247c5d18b111242221c003800d03f600742fe86ef006a00345258a5113ea3fcc4a68003001a0d7c589907f0c3a149c2d686ff01da397c09c4037885a052c02481c703a6155a00ec14b01b1001e00e800709c20032012c17f1bfa007c23f401d806e12140128787191a248448f8b6516220a1c0b3801d0b3e16741cf8a51149a04640e7401d806e12140128c8d0f0e24840b38b65050e247c5888927113a23d4040801d0b460e7c0eb81cf1156212c45180b3011a030401a80a9015635541fa84c10ae902ce01b8485004a1e1c4908b65191a))) (q (q (ReplayFast.packedGroup 6 0x426460b82e519c6029410a82448043001c00a8017085a143c46b8003001e008c010814109a6353c75d850104e9008600381cb085a0e5c010814f0065008e00a8695085a095c00882f3044a099c131822902ca0b52010c42d071206743ab85a90092054a00dc007001a0e5c00c815f025614f41f1838d0772309c434886b166a21d44a18ff12236339c03286e902b61e8200cc01900b6001c006801900620904007803d025600541f1838d068e05dc12783b50036067c34184af0a4e0844706888b1d6a079c43b84cb082a1fac1b2401b8ade005400c871b0f02037434a810d013e07fc44485548033001c006812b072e00840cf80f900320d7c0e58e61128625044358b3511ea426488d802910a2006c0c9800f04823efc2d0859f060e0c5c0e7805d074601dc3f3401b803203e400a871300710066003800d01f20e5c09583e3071a0ee412785ad1f7e398481a85eb0bda17bc4a086eb10ea02fa00ac007003205bc25b80148033001c00c84c702ee005401e8527029200c40c985f10036057c07983e10086067c04683e28037001c00c8015007a149c0a48031032617c402d81ef07c641cc0cf4019800e005401e8133001a001c00a81490062064c2f8803d0a4e00640af80f300860f8c26487710256003c2d0859f003605dc33a844f02122fec64d830709460c1445e833d043a236443e88f500ba3f846aa892d073e0a6c20a83e5034e091200dc0150fb6146c2b581c11de900660038015007a149c02d8021012d0056003801b0266001c00a801b00460e5c0a4808d033e00640038015004602340cf801b072e05242fe86ef191205dc33e85ad089e009437f802c804b07f41d98412803300940c94015800e006c099800707c60e5c00a8a81128621ac00c8007004607ec0ee819e804b131c05c4015800e0f8c00d8023072e052400a85fd0dde32240bb83b9027d006e00383970292006c012816f0a3e000c0c9800f002a001c00685f102de05fc1af8397039615346c889410b4616941828b3511ea1ebc35f8389073e09ac0e782210f8100be0ce8195028e3d940d6806e804b008c01b801b800e008c1cb83e3003207ec0cf80250dfe006c5404025800e0f8c0178025003100be003839707c60ee40118149005e2a044a1894118aa2cd443a8019000e00341c6860f0d6617f437781fb1912067c0bb85e30ed23fc4726836502b603f2017c007001a10b41cb83e307720e3401181490dfe00542fe86ef03f61b543698c89033e09ac21e8177012219f4227841101f2057c733889b113221d43f284ff05910096011814b0399008e00380250266001c0068397004a16b4293802306be052409585e90a7a00bc0c9800f002a33ec6da85a10b3e250c4a088dd18aa2cd447a844b223600a435f86bd00c220ec42881c5093e22540db84210cee063c312402f800e0e5c0958035033e0284003812b072e1bfc01780398356035c6bf912700d500d6003817f072e07240af802f1ef6250c4358c55170605dc0c18141051a072c1078e28805f00d488d870b0e1a00342d0859f03ae00ba01ac0070b5a24dc4988ba516223e840c18322805f001c0af85270c661aba012c00700460d7c0a4812b0bd20e5c01a816f0006064c0078015005e067c33b8fd70f9e168c00685a5007e0d244288025036d00be0038149072e04ac01a80230006064c007801502de147c0bf85e90072057c319845300761abc15e83c1005e007c3cc879d010a250424c8141166a09843d78f650712062a01dc00702de229401d803f801a168c2d281d68077001c0078193025617a488d839f127224c403e88f916220a5435e8cfb098201d2017c2bd0782007c0174039800e052401180350006003c095816f072e005481781770d5a146c0bf810b0206193c026857902f206240e5854d0116118428183ff0ebe251c056815305d21fdc0d1814103220faa01ac007001a14f40118149025617a41cb80030326003c00a81cb0a9a1e744a084c3166a446c0c0402f8f3204c44a040258b6e16d43574023800e0034011816f072e0f8c1dc838d029204ac2f4851f049e096c0318df5126216dc2da887712863fc42d2836315a2011c16586ae8047001c1cb80230a4e16b40314023800e0f8c00c8397029210b4011818302960662011c0070a7a04ac0bb80230b52012c37f86291501008e00683b9071a354c01790348043027c0d5401b928621ac0ee4019800e0e5c007801520850036003819680131bfc677400780320034270801b000e00840208035004a006400480570f1624a441291a712561fdc48f8a871622248459a80230c8200340008389016e16943d782d10dce029a012c023004201a4003401b8036002400c85fb198600340ce8023004200d4000401b8012008400d40238012008400c80070ce200d4006817f0155002600c800d09c2008400382830046121400481211a821e2c490891f02ce22c459a8b1116ea04a41cf8a5f05a2029a004c021000e158c01a804f003219c4006817f035215ac28d800905ce10cc0ce819b030e037c2a5808302aa04b2011c021000e008c02b8120804700840038563003200d4027800d00e20822010c019000e19c401a800d02fe00842fd80cf028601e404681fb158a1be40ba81a51eca008c0868d628047008400c85fb000e19c40a18ac5001a01e437c81a5011a) (ReplayFast.packedGroup 5 0xc00a8689019e17ec661806f0a360e5c2bc811103ea129c1f185a9206a1b7c0ac800e8007001c009816f0b3a001c095801302de00f4002815f0a3e072c079800d02ee02d40018193001e09047e085a30b4a0c1c182800b033e0074125400b800e004c0b7851f002a08c434a80090045000e0038177007a0e5c001800b002e067a006c007001a00140af80f3007a072c1cb8013002a05bc28f863302561a4c00d801f07c6000c0c982411f820c1c1828009002200843f3872112861e741fd8ec68013001c0e58397126e24c44358ba516220d2c2b280090a99008e003816f223600440698371175a008200fc9332449006e003851b002a1a4c36f800f02460a9c08d800308da03fa008c00d223616943ef4005800e00f41cb812b002605bc00a86410202147c00280b50396004435986030e26000c00583e3033e006c13586d50dbe24ec81a9043030a16d416584f28037001c1f1838d049e26441b182eb10ee21d407a8941169d0046003816f0a3e04ac0c982410b461694008911b126e24c4459888b1622151c183802110320322008c007001a05bc28f8317039e206c0108943128222cc63380c90a8d002e003803d072e005432086b300060f8c127838d00161b7c49d8ff1206a410c0c289310b6a13cc43982cb06c5002e00a87130d2a024c1bc801e800b001c009816f0a3e040409580150d26146c2bc807f0246006c0c98241001600143ba817d045d0016003819f0a360054349801302de147c01e85a30b4a008c2878411082e0ddc22d845900220af401280051286250459a8c6715d2446c08a4005800e00340e58397169e338c01086a5039e0014792911a804b076c3f08d4f0145008e003800d039605bc2d185a5003a187c312823703ce08f401f81cf106200844a1894710d61fdc284834a8043001c1cb80590a99007600381cb072e23644718b110fee15345a78ce305da1c2401f86ae8017001c12083e3049e3c94005401b800e005403f85790a3600f41cb800302b20f8c693802b2069005e003800d002605bc02283830d06147c1f1824f079248947e0886d0fd2227445485a312f5004e00a80170bf61a240298007002e0054344801b0a4e10dc00e83970b5a39844a1886b174a30dc0af90c10136004c78e83e28037005c00a8689019e3b54037801d085a006c2ab8431038605b40f8401b802a005c21b80198006009a00bc007002e00c41208015007a00640af84e107c6093c1da8398802f001c00c815f072e005c0e58a84802f001c00d817f072e00640af812b002a000c0c981cb01e6005c0bb80510042067c0d480450d0606c44108869113622f44a0810f0696)) (q (ReplayFast.packedGroup 2 0x24603400d800e002c00781930396004c0b7851f072e0f8c127838d1fe2410c49b8931111621cc35d83628017001400a8019000500160038003002a1a24067801302de147c2fd8cc300de00140af80f30016003c00487af1fe20e241f18147005e047c0d7912703d1002e00180150dde07ec0ac4005800e) (ReplayFast.packedGroup 1 0x2a000c2fd868900a6001c009816f0b3a001c009816f0a3e000c00a8689019e00140dc80850016003c00680d50a1e057c0fc80f30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h43 h44 h46 h56 h58 h59 h61 h62 h64 h91 h107 h112 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z886,Z4031,Z886,Z886⟩,(R u65 Z1673 65),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z303 71),Z3616,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1043,Z1836,Z2662⟩,⟨⟨Z527,Z3817,Z527,Z527⟩,(R u57 Z1226 57),(R u71 Z2002 71),Z2817⟩,⟨⟨(R u7 Z697 7),Z3933,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),Z2276,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3433,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z4057,Z925,Z925⟩,Z1715,(R Z2563 u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3660,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1074 6),(R Z1874 u5 5),(R u120 Z2686 120)⟩,⟨⟨Z570,Z3859,Z570,Z570⟩,(R (R Z1292 u28 28) u58 58),(R u57 Z2070 57),(R u120 Z2840 120)⟩,⟨⟨Z735,Z3956,Z735,Z735⟩,(R u62 (R u32 Z1497 32) 62),(R u62 (R u46 Z2339 46) 62),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3508,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z973 u28 28),Z4108,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1744,Z2594⟩,⟨⟨Z431,Z3721,Z431,Z431⟩,(R u7 Z1116 7),(R u6 Z1912 6),(R Z2725 u61 61)⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,(R u27 Z1336 27),(R u46 Z2124 46),(R u120 Z2892 120)⟩,⟨⟨(R u1 Z804 1),Z3980,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1543 32),(R u112 Z2416 112),Z3244⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3568,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z999,Z4150,Z999,Z999⟩,(R Z1796 u107 107),Z2639⟩,⟨⟨Z468,Z3782,Z468,Z468⟩,(R u71 Z1153 71),(R u7 Z1965 7),(R u62 Z2758 62)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3907,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1449,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u120 Z2909 120)⟩,⟨⟨Z850,Z4005,Z850,Z850⟩,(R u32 Z1595 32),(R u112 (R Z2485 u110 110) 112),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z895,Z4037,Z895,Z895⟩,(R u65 Z1681 65),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z311 71),Z3621,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1053 u69 69),Z1841,(R u120 Z2674 120)⟩,⟨⟨(R Z548 u28 28),Z3823,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u57 Z1234 57),Z2011,Z2821⟩,⟨⟨(R u7 Z704 7),Z3939,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,(R Z2302 u61 61),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3441,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z945 u91 91),Z4078,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1721,Z2570⟩,⟨⟨(R u1 Z379 1),Z3689,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1089 70),Z1881,(R u120 Z2690 120)⟩,⟨⟨Z577,Z3863,Z577,Z577⟩,Z1297,(R u57 (R u43 Z2078 43) 57),Z2845⟩,⟨⟨(R u32 Z751 32),Z3962,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1513,Z2382,(R Z3102 u122 122)⟩⟩,⟨⟨⟨Z163,Z3515,Z163,Z163⟩,⟨Z978,Z4116,Z978,Z978⟩,Z1749,Z2610⟩,⟨⟨Z442,Z3743,Z442,Z442⟩,(R u7 Z1124 7),(R u46 (R u6 Z1920 6) 46),Z2736⟩,⟨⟨Z618,Z3895,Z618,Z618⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2147,(R u120 Z2897 120)⟩,⟨⟨(R u65 Z821 65),Z3984,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1547 27),(R Z2434 u107 107),Z3256⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3574,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z4157,Z1003,Z1003⟩,Z1803,Z2643⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,Z1163,(R u7 Z1973 7),(R u62 Z2770 62)⟩,⟨⟨(R u70 Z661 70),Z3915,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u61 61),(R (R u43 Z2196 43) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z860,Z4013,Z860,Z860⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2490 57),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z900 27),Z4043,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1693,Z2542⟩,⟨⟨Z315,Z3633,Z315,Z315⟩,Z1057,Z1848,(R u120 Z2678 120)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3833,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u121 Z1252 121),(R u120 Z2043 120),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z720 71),Z3944,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,Z2320,Z3083⟩⟩,⟨⟨⟨Z88,Z3470,Z88,Z88⟩,⟨Z951,Z4084,Z951,Z951⟩,Z1727,Z2580⟩,⟨⟨(R u65 Z403 65),Z3708,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1097 70),Z1889,Z2697⟩,⟨⟨Z583,Z3873,Z583,Z583⟩,Z1312,(R u121 Z2096 121),Z2850⟩,⟨⟨(R u112 Z772 112),Z3968,(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1533 u96 96) u126 126),Z2396,Z3211⟩⟩,⟨⟨⟨Z189,Z3524,Z189,Z189⟩,⟨Z983,Z4122,Z983,Z983⟩,(R u43 Z1760 43),(R Z2618 u59 59)⟩,⟨⟨Z451,Z3753,Z451,Z451⟩,(R u7 Z1130 7),(R u70 Z1935 70),Z2745⟩,⟨⟨(R Z627 u69 69),Z3899,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,(R Z2165 u110 110),(R u120 Z2901 120)⟩,⟨⟨(R u65 Z830 65),Z3993,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1553 27),(R u112 Z2469 112),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3579,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1025 u5 5),(R Z1823 u44 44),Z2647⟩,⟨⟨(R u43 Z481 43),Z3800,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u120 Z1193 120),(R u7 Z1978 7),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z673 70),Z3921,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1459,Z2263,(R u121 Z2937 121)⟩,⟨⟨Z872,Z4018,Z872,Z872⟩,Z1640,(R u57 Z2499 57),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z907 27),Z4051,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1704,Z2554⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3652,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1067 6),Z1852,Z2682⟩,⟨⟨Z565,Z3840,Z565,Z565⟩,Z1269,(R u120 (R u112 Z2051 112) 120),(R u120 Z2836 120)⟩,⟨⟨(R u71 Z727 71),Z3948,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1492 32),(R (R Z2327 u110 110) u125 125),Z3088⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3491,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z957,Z4102,Z957,Z957⟩,Z1736,(R Z2589 u122 122)⟩,⟨⟨Z417,Z3715,Z417,Z417⟩,(R u70 Z1103 70),(R Z1900 u69 69),Z2707⟩,⟨⟨(R Z601 u5 5),Z3877,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u121 Z2109 121),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z795 1),Z3974,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1538 32),(R Z2406 u48 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3550,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,Z4137,Z990,Z990⟩,Z1775,Z2625⟩,⟨⟨Z459,Z3775,Z459,Z459⟩,(R u71 Z1146 71),(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3903,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2169 u110 110) u122 122),(R u120 Z2905 120)⟩,⟨⟨Z840,Z4001,Z840,Z840⟩,(R (R Z1582 u91 91) u96 96),(R u112 Z2480 112),(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3596,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1035,Z1827,Z2655⟩,⟨⟨Z501,Z3806,Z501,Z501⟩,Z1216,(R u71 Z1994 71),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z688 7),Z3927,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1466,(R u112 Z2267 112),(R u121 Z2944 121)⟩,⟨⟨Z878,Z4025,Z878,Z878⟩,(R u1 Z1650 1),(R u57 Z2506 57),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z889,Z4032,Z889,Z889⟩,(R u65 Z1675 65),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z308 71),Z3617,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1045,Z1837,Z2663⟩,⟨⟨Z528,Z3818,Z528,Z528⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2003 71),Z2818⟩,⟨⟨(R u7 Z700 7),Z3934,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),(R u46 Z2278 46),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3436,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4058,Z928,Z928⟩,Z1716,(R Z2565 u58 58)⟩,⟨⟨Z368,Z3661,Z368,Z368⟩,(R u6 Z1076 6),(R Z1875 u5 5),Z2687⟩,⟨⟨Z574,Z3860,Z574,Z574⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2072 57),(R u120 Z2841 120)⟩,⟨⟨Z739,Z3957,Z739,Z739⟩,(R u62 Z1499 62),(R u62 (R u46 Z2346 46) 62),(R Z3099 u122 122)⟩⟩,⟨⟨⟨Z141,Z3509,Z141,Z141⟩,⟨(R Z975 u28 28),Z4110,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1745,Z2601⟩,⟨⟨Z433,Z3722,Z433,Z433⟩,(R u7 Z1118 7),(R u46 (R u6 Z1914 6) 46),(R Z2726 u61 61)⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,(R u27 Z1339 27),Z2126,(R u120 Z2893 120)⟩,⟨⟨(R u1 Z806 1),Z3981,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1544 32),(R u112 Z2418 112),Z3245⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3569,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z4152,Z1000,Z1000⟩,(R Z1797 u107 107),Z2640⟩,⟨⟨Z469,Z3783,Z469,Z469⟩,(R u71 Z1155 71),(R u7 Z1967 7),Z2760⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1450 u61 61),(R (R (R u43 Z2193 43) u44 44) u59 59),(R u120 Z2910 120)⟩,⟨⟨Z854,Z4006,Z854,Z854⟩,(R u32 Z1601 32),(R u112 Z2486 112),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4039,Z896,Z896⟩,(R u65 Z1684 65),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z312 71),Z3623,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1054 u69 69),Z1842,Z2675⟩,⟨⟨(R Z549 u44 44),Z3824,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u57 Z1235 57),(R (R Z2035 u48 48) u56 56),Z2823⟩,⟨⟨(R u7 Z706 7),Z3940,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1482 32),Z2313,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3443,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z948 u91 91),Z4079,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1722,Z2573⟩,⟨⟨(R u1 Z382 1),Z3690,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1091 70),Z1883,(R u120 Z2691 120)⟩,⟨⟨Z578,Z3864,Z578,Z578⟩,Z1306,(R u57 (R u43 Z2080 43) 57),Z2846⟩,⟨⟨(R Z761 u48 48),Z3965,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1529 u96 96) u126 126),(R u43 Z2393 43),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z164,Z3517,Z164,Z164⟩,⟨Z979,Z4117,Z979,Z979⟩,(R u43 Z1751 43),Z2613⟩,⟨⟨Z443,Z3746,Z443,Z443⟩,(R u7 Z1126 7),(R u46 (R u6 Z1923 6) 46),Z2738⟩,⟨⟨Z619,Z3896,Z619,Z619⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2152,(R u120 Z2898 120)⟩,⟨⟨(R u65 Z824 65),Z3987,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,(R u112 Z2466 112),Z3257⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3575,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z4159,Z1004,Z1004⟩,(R Z1820 u44 44),Z2644⟩,⟨⟨(R u27 Z477 27),Z3789,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u32 Z1168 32),(R u7 Z1974 7),(R u62 Z2771 62)⟩,⟨⟨(R u70 Z664 70),Z3916,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1454 u61 61),(R u112 Z2260 112),(R u57 Z2928 57)⟩,⟨⟨Z863,Z4014,Z863,Z863⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2493 57),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z4045,Z902,Z902⟩,Z1695,Z2545⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3635,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1060 6),Z1849,(R u120 Z2679 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3835,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u121 Z1260 121),(R u120 (R u112 Z2045 112) 120),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z721 71),Z3945,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u62 Z1488 62),(R (R Z2323 u110 110) u125 125),Z3085⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3471,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4085,Z952,Z952⟩,Z1730,Z2583⟩,⟨⟨(R u65 Z405 65),Z3710,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1099 70),Z1890,Z2700⟩,⟨⟨Z590,Z3874,Z590,Z590⟩,(R Z1317 u122 122),(R u121 Z2098 121),Z2858⟩,⟨⟨(R u112 Z778 112),Z3969,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1534,Z2398,Z3231⟩⟩,⟨⟨⟨Z190,Z3545,Z190,Z190⟩,⟨Z985,Z4133,Z985,Z985⟩,(R u43 Z1763 43),(R Z2619 u59 59)⟩,⟨⟨Z453,Z3756,Z453,Z453⟩,(R u71 Z1139 71),(R u70 Z1938 70),(R Z2747 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,(R (R Z2166 u110 110) u122 122),(R u120 Z2902 120)⟩,⟨⟨(R u65 Z832 65),Z3994,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1575,(R u112 Z2470 112),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3589,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1027 u5 5),(R Z1824 u44 44),Z2649⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3801,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u120 Z1196 120),(R u71 Z1988 71),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z676 70),Z3922,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,Z2264,(R u121 Z2938 121)⟩,⟨⟨Z873,Z4020,Z873,Z873⟩,(R u1 Z1644 1),(R u57 Z2502 57),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z913 27),Z4052,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1705,Z2557⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3653,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),Z1860,Z2683⟩,⟨⟨Z566,Z3841,Z566,Z566⟩,Z1274,(R u120 (R u112 Z2054 112) 120),(R u120 Z2837 120)⟩,⟨⟨(R u71 Z729 71),Z3951,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1493 32),(R Z2328 u125 125),Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3495,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z963,Z4104,Z963,Z963⟩,Z1741,(R Z2591 u122 122)⟩,⟨⟨Z421,Z3716,Z421,Z421⟩,Z1105,(R Z1901 u69 69),Z2713⟩,⟨⟨(R Z602 u5 5),Z3879,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R Z2112 u107 107),(R u120 Z2889 120)⟩,⟨⟨(R u1 Z798 1),Z3977,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u27 Z1539 27) 32),(R u112 Z2410 112),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3563,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z994,Z4139,Z994,Z994⟩,Z1778,Z2629⟩,⟨⟨Z460,Z3776,Z460,Z460⟩,(R u71 Z1148 71),(R u70 Z1950 70),(R Z2751 u125 125)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3904,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R Z1424 u91 91) u96 96),(R u43 Z2183 43),(R u120 Z2906 120)⟩,⟨⟨Z845,Z4002,Z845,Z845⟩,(R (R Z1583 u91 91) u96 96),(R u112 (R Z2482 u110 110) 112),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3613,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1037,Z1828,Z2656⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3810,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1997 71),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z691 7),Z3928,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R u112 Z2268 112),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z880,Z4026,Z880,Z880⟩,(R u1 Z1653 1),(R u121 Z2516 121),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z4034,Z892,Z892⟩,(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z309 71),Z3619,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1048,Z1839,Z2667⟩,⟨⟨Z532,Z3820,Z532,Z532⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2004 71),Z2819⟩,⟨⟨(R u7 Z701 7),Z3937,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1479 u125 125),(R u46 Z2283 46),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3437,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z4060,Z931,Z931⟩,Z1718,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z370 1),Z3663,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1077 6),(R Z1876 u5 5),Z2688⟩,⟨⟨Z575,Z3861,Z575,Z575⟩,(R Z1294 u58 58),(R u57 Z2074 57),Z2843⟩,⟨⟨(R u32 Z742 32),Z3958,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u62 Z1500 62),(R u62 (R u46 Z2348 46) 62),(R Z3100 u122 122)⟩⟩,⟨⟨⟨Z161,Z3510,Z161,Z161⟩,⟨(R Z976 u28 28),Z4112,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1746,Z2604⟩,⟨⟨Z437,Z3724,Z437,Z437⟩,(R u7 Z1120 7),(R u6 Z1915 6),Z2729⟩,⟨⟨Z613,Z3884,Z613,Z613⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u46 Z2135 46),(R u120 Z2894 120)⟩,⟨⟨(R u1 Z809 1),Z3982,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1545 27),Z2422,Z3247⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3570,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z4153,Z1001,Z1001⟩,(R Z1798 u107 107),Z2641⟩,⟨⟨Z471,Z3784,Z471,Z471⟩,(R u71 Z1156 71),(R u7 Z1968 7),(R u62 Z2761 62)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3911,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1451 u61 61),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u120 Z2911 120)⟩,⟨⟨Z856,Z4009,Z856,Z856⟩,(R u32 (R Z1608 u28 28) 32),(R u112 (R Z2487 u110 110) 112),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4041,Z897,Z897⟩,(R u65 Z1685 65),Z2537⟩,⟨⟨(R u71 Z313 71),Z3627,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1055 u69 69),Z1846,Z2676⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3825,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u121 Z1249 121),(R u120 Z2040 120),Z2824⟩,⟨⟨(R u71 Z714 71),Z3941,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 (R u32 Z1485 32) 62),Z2315,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3446,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u91 91),Z4081,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1724,Z2577⟩,⟨⟨(R u65 Z396 65),Z3696,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1093 70),Z1884,(R u120 Z2692 120)⟩,⟨⟨Z579,Z3866,Z579,Z579⟩,Z1307,(R u57 Z2081 57),Z2847⟩,⟨⟨Z766,Z3966,Z766,Z766⟩,(R (R Z1530 u96 96) u126 126),(R u43 Z2394 43),(R u62 (R u46 Z3178 46) 62)⟩⟩,⟨⟨⟨Z187,Z3519,Z187,Z187⟩,⟨Z981,Z4118,Z981,Z981⟩,Z1752,(R Z2615 u59 59)⟩,⟨⟨Z446,Z3749,Z446,Z446⟩,(R u7 Z1127 7),(R u6 Z1924 6),Z2739⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,(R (R u27 Z1348 27) u59 59),Z2158,(R u120 Z2899 120)⟩,⟨⟨(R u65 Z826 65),Z3991,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1550,(R u112 Z2467 112),(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3577,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z4161,Z1019,Z1019⟩,(R Z1821 u44 44),Z2645⟩,⟨⟨(R u43 Z478 43),Z3791,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u32 Z1174 32),(R u7 Z1976 7),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3917,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R u112 Z2261 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z866,Z4015,Z866,Z866⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2496 57),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z903 27),Z4047,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1696,Z2548⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3641,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1063 6),Z1850,(R u120 Z2680 120)⟩,⟨⟨Z560,Z3837,Z560,Z560⟩,(R u121 Z1261 121),(R u112 Z2048 112),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z723 71),Z3946,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u62 Z1490 62),(R (R Z2325 u110 110) u125 125),Z3086⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3472,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,Z4087,Z954,Z954⟩,Z1731,Z2586⟩,⟨⟨(R u65 Z411 65),Z3712,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1100 70),Z1892,Z2701⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,(R Z1318 u122 122),(R u121 Z2100 121),(R u120 Z2886 120)⟩,⟨⟨(R Z786 u96 96),Z3970,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 (R u27 Z1535 27) 32),(R u43 Z2399 43),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3546,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4134,Z986,Z986⟩,Z1769,(R Z2620 u59 59)⟩,⟨⟨Z454,Z3757,Z454,Z454⟩,(R u71 Z1142 71),(R u70 Z1941 70),(R Z2748 u125 125)⟩,⟨⟨Z633,Z3901,Z633,Z633⟩,Z1421,(R Z2167 u122 122),(R u120 Z2903 120)⟩,⟨⟨(R u65 Z834 65),Z3997,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1576,(R u112 Z2478 112),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3591,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1032,(R Z1825 u44 44),Z2650⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3803,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u120 Z1202 120),(R u71 Z1991 71),Z2785⟩,⟨⟨(R Z682 u110 110),Z3925,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1462,Z2265,(R u121 Z2942 121)⟩,⟨⟨Z875,Z4021,Z875,Z875⟩,(R u1 Z1647 1),(R u57 Z2503 57),Z3337⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3417,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z916 27),Z4054,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1707,Z2560⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3656,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1071 6),Z1866,(R u120 Z2684 120)⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,Z1277,Z2064,(R u120 Z2838 120)⟩,⟨⟨(R u71 Z730 71),Z3952,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u62 (R u32 Z1494 32) 62),(R u62 (R u46 Z2335 46) 62),Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3498,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z964,Z4106,Z964,Z964⟩,Z1742,(R Z2592 u122 122)⟩,⟨⟨Z424,Z3718,Z424,Z424⟩,Z1110,(R Z1904 u69 69),(R Z2721 u61 61)⟩,⟨⟨Z607,Z3880,Z607,Z607⟩,(R u27 Z1333 27),Z2117,(R u120 Z2890 120)⟩,⟨⟨(R u1 Z800 1),Z3978,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 (R u27 Z1540 27) 32),(R u112 Z2411 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3564,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z4147,Z995,Z995⟩,Z1784,Z2630⟩,⟨⟨Z463,Z3778,Z463,Z463⟩,(R u71 Z1150 71),(R Z1952 u110 110),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3905,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1426 u91 91) u96 96),(R u43 Z2185 43),(R u120 Z2907 120)⟩,⟨⟨Z847,Z4003,Z847,Z847⟩,(R (R Z1585 u91 91) u96 96),(R u112 (R Z2483 u110 110) 112),(R u120 (R u112 Z3307 112) 120)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3614,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1039,Z1829,Z2657⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3811,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u57 Z1223 57),(R u71 Z1999 71),(R Z2804 u126 126)⟩,⟨⟨(R u7 Z694 7),Z3929,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1471,Z2269,(R u121 Z3026 121)⟩,⟨⟨Z882,Z4027,Z882,Z882⟩,Z1661,(R u121 Z2519 121),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4036,Z894,Z894⟩,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z310 71),Z3620,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1051 u69 69),Z1840,(R Z2670 u56 56)⟩,⟨⟨Z538,Z3821,Z538,Z538⟩,(R u57 (R u27 Z1232 27) 57),Z2005,Z2820⟩,⟨⟨(R u7 Z703 7),Z3938,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),Z2289,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3439,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z4062,Z937,Z937⟩,Z1720,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3670,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1086 70),Z1880,Z2689⟩,⟨⟨Z576,Z3862,Z576,Z576⟩,(R (R Z1295 u28 28) u58 58),(R u57 (R u43 Z2076 43) 57),Z2844⟩,⟨⟨(R u32 Z745 32),Z3961,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1512,(R (R u46 Z2351 46) u48 48),(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z162,Z3512,Z162,Z162⟩,⟨(R Z977 u28 28),Z4114,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u43 Z1748 43),Z2607⟩,⟨⟨Z440,Z3735,Z440,Z440⟩,(R u7 Z1122 7),(R u6 Z1918 6),Z2730⟩,⟨⟨Z616,Z3886,Z616,Z616⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2141 u44 44) u58 58),(R u120 Z2896 120)⟩,⟨⟨(R u1 Z811 1),Z3983,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1546 27),Z2424,Z3255⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3572,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z4155,Z1002,Z1002⟩,Z1799,Z2642⟩,⟨⟨Z472,Z3786,Z472,Z472⟩,Z1158,(R u7 Z1971 7),(R u62 Z2762 62)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3912,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1452 u61 61),(R (R (R u43 Z2195 43) u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z858,Z4010,Z858,Z858⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2488,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4042,Z898,Z898⟩,Z1687,Z2541⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3629,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1056 u69 69),Z1847,Z2677⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3830,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u121 Z1251 121),(R u112 Z2042 112),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z717 71),Z3943,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,Z2317,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3469,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z950 u91 91),Z4083,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1725,Z2579⟩,⟨⟨(R u65 Z399 65),Z3707,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1095 70),Z1886,Z2693⟩,⟨⟨Z580,Z3868,Z580,Z580⟩,Z1309,(R u57 Z2083 57),Z2849⟩,⟨⟨(R u112 Z769 112),Z3967,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1531 u96 96) u126 126),(R u43 Z2395 43),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨Z188,Z3522,Z188,Z188⟩,⟨Z982,Z4120,Z982,Z982⟩,(R u43 Z1754 43),(R Z2616 u59 59)⟩,⟨⟨Z450,Z3750,Z450,Z450⟩,(R u7 Z1129 7),(R u46 (R u6 Z1925 6) 46),Z2742⟩,⟨⟨Z625,Z3898,Z625,Z625⟩,Z1415,(R (R Z2164 u110 110) u122 122),(R u120 Z2900 120)⟩,⟨⟨(R u65 Z828 65),Z3992,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1552 27),(R u112 Z2468 112),(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3578,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z4166,Z1022,Z1022⟩,Z1822,Z2646⟩,⟨⟨(R u27 Z480 27),Z3792,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1186 u56 56),(R u7 Z1977 7),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z670 70),Z3918,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,(R u112 Z2262 112),(R u121 Z2936 121)⟩,⟨⟨Z868,Z4016,Z868,Z868⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2497 57),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z4049,Z905,Z905⟩,Z1701,Z2551⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3644,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1065 6),Z1851,Z2681⟩,⟨⟨Z564,Z3839,Z564,Z564⟩,(R Z1263 u91 91),(R u120 Z2049 120),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z726 71),Z3947,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u62 Z1491 62),(R (R Z2326 u110 110) u125 125),Z3087⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3488,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z955,Z4089,Z955,Z955⟩,Z1733,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z412 65),Z3713,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1102 70),Z1895,Z2704⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,(R Z1319 u122 122),(R u121 Z2107 121),(R u120 Z2887 120)⟩,⟨⟨Z792,Z3973,Z792,Z792⟩,(R u32 Z1537 32),(R u43 Z2401 43),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3547,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z988,Z4135,Z988,Z988⟩,Z1773,Z2624⟩,⟨⟨Z457,Z3763,Z457,Z457⟩,(R u71 Z1144 71),(R u70 Z1944 70),Z2749⟩,⟨⟨(R u6 Z635 6),Z3902,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2168 u110 110) u122 122),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z837 65),Z3998,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1581 u91 91) u96 96),(R u112 Z2479 112),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3593,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1034,Z1826,Z2651⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3805,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R Z1210 u96 96),(R u71 Z1993 71),Z2786⟩,⟨⟨Z686,Z3926,Z686,Z686⟩,Z1465,(R u112 Z2266 112),(R u121 Z2943 121)⟩,⟨⟨Z876,Z4023,Z876,Z876⟩,(R u1 Z1649 1),(R u57 Z2505 57),Z3339⟩⟩⟩,⟨⟨⟨⟨Z35,Z3432,Z35,Z35⟩,⟨Z921,Z4056,Z921,Z921⟩,Z1710,(R Z2562 u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3658,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1073 6),Z1869,(R u120 Z2685 120)⟩,⟨⟨Z569,Z3858,Z569,Z569⟩,(R (R Z1291 u28 28) u58 58),(R u57 (R u43 Z2067 43) 57),(R u120 Z2839 120)⟩,⟨⟨(R u71 Z732 71),Z3955,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u62 (R u32 Z1496 32) 62),(R u62 (R u46 Z2337 46) 62),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3505,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z972 u28 28),Z4107,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1743,(R Z2593 u122 122)⟩,⟨⟨Z425,Z3719,Z425,Z425⟩,(R u7 Z1113 7),Z1905,(R Z2722 u61 61)⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,(R u27 Z1334 27),(R u46 Z2122 46),(R u120 Z2891 120)⟩,⟨⟨(R u1 Z802 1),Z3979,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 (R u27 Z1541 27) 32),(R u112 Z2412 112),Z3243⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3566,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z998,Z4148,Z998,Z998⟩,(R Z1794 u107 107),Z2637⟩,⟨⟨Z466,Z3780,Z466,Z466⟩,(R u71 Z1152 71),Z1958,Z2753⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,(R u43 Z2188 43),(R u120 Z2908 120)⟩,⟨⟨Z849,Z4004,Z849,Z849⟩,(R Z1586 u91 91),(R u112 (R Z2484 u110 110) 112),Z3317⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3615,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1041,Z1834,Z2661⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3816,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u57 Z1225 57),(R u71 Z2000 71),Z2806⟩,⟨⟨(R u7 Z695 7),Z3930,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),(R Z2273 u107 107),(R u121 Z3027 121)⟩,⟨⟨Z884,Z4029,Z884,Z884⟩,(R u65 Z1670 65),(R u121 Z2522 121),Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
