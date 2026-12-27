import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375433) (lf 155653) (lf 155653)) (node (lf 25841275035683) (lf 125358687682646) (lf 25841275035683) (lf 25841275035683)) (lf 56629748359235) (lf 1612345298024710182)) (node (node (lf 647215) (lf 3473779) (lf 647215) (lf 647215)) (lf 7449600047) (lf 7315529805) (lf 140203773452463)) (node (node (lf 10671546515) (lf 16912449541) (lf 10671546515) (lf 10671546515)) (lf 136901614280857) (lf 14832836821) (lf 1720444884831944766)) (node (node (lf 1302559) (lf 10200875032) (lf 1302559) (lf 1302559)) (lf 12819325087) (lf 1826911) (lf 3162395))) (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89462576903014139050622984) (lf 139653278580836) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 127008023060679) (lf 128108541542600)) (node (node (lf 663569) (lf 3309947) (lf 663569) (lf 663569)) (lf 3959857203) (lf 5436465223) (lf 1007667)) (node (node (lf 119307817394327) (lf 13422362631) (lf 119307817394327) (lf 119307817394327)) (lf 105016045559963) (lf 14967054551) (lf 17249042680)) (node (node (lf 12819095703) (lf 14227767336) (lf 12819095703) (lf 12819095703)) (lf 1441185969646010400) (lf 69825364418591) (lf 3408169))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 119310502125765) (lf 8389501005)) (node (node (lf 1269907) (lf 57349) (lf 1269907) (lf 1269907)) (lf 103916265447589) (lf 14966972615) (lf 136904768684216)) (node (node (lf 10404368998033204142098) (lf 16912449543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860077) (lf 136903762026649) (lf 3383707)) (node (node (lf 2885984291) (lf 15704948788) (lf 2885984291) (lf 2885984291)) (lf 1630403) (lf 193520355377184) (lf 3424565))) (node (node (node (lf 630829) (lf 3539303) (lf 630829) (lf 630829)) (lf 11611234469) (lf 1486237360290627659) (lf 1135037413527748780)) (node (node (lf 117108525703317) (lf 13422362629) (lf 117108525703317) (lf 117108525703317)) (lf 104465954029718) (lf 1761493) (lf 141304224653533)) (node (node (lf 4093878299) (lf 14362001425) (lf 4093878299) (lf 4093878299)) (lf 139100905971869) (lf 14832853147) (lf 3178773)) (node (node (lf 55528894275619) (lf 119860189937736) (lf 55528894275619) (lf 55528894275619)) (lf 117111478853827) (lf 130307766132933) (lf 3440961)))) (node (node (node (node (lf 548883) (lf 3490121) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 138552827412566) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 47834057990211) (lf 128108608413863)) (node (node (lf 1695889) (lf 3375481) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 13758980293) (lf 1144045712696787118)) (node (node (lf 1253401) (lf 139271) (lf 1253401) (lf 1253401)) (lf 34638710399003) (lf 14832803989) (lf 141304358887647)) (node (node (lf 6375612447) (lf 116558433779736) (lf 6375612447) (lf 6375612447)) (lf 17114325167) (lf 6376087583) (lf 3391773))) (node (node (node (lf 303109) (lf 3424599) (lf 303109) (lf 303109)) (node (lf 10920724719606218145800) (lf 139653412798566) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 7896134315035445444742) (lf 131407546245291)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 6375989323) (lf 3080313)) (node (node (lf 7969714099905612644488) (lf 14362001415) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104466222637210) (lf 14967038103) (lf 3219847)) (node (node (lf 1318945) (lf 15435874344) (lf 1318945) (lf 1318945)) (lf 1597507) (lf 140202699612319) (lf 3522857))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 128107132035269) (lf 13429788191944442740780)) (node (node (lf 46731190509587) (lf 139269) (lf 46731190509587) (lf 46731190509587)) (lf 103366442524836) (lf 1712209) (lf 8389615675)) (node (node (lf 120409073885339) (lf 10200743953) (lf 120409073885339) (lf 120409073885339)) (lf 8389107765) (lf 1117012018962530456) (lf 3178765)) (node (node (lf 3422904355) (lf 109963645616186) (lf 3422904355) (lf 3422904355)) (lf 55530236715075) (lf 6778806307) (lf 3359035))) (node (node (node (lf 1679505) (lf 3309935) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 129207314784459) (lf 7449927727)) (node (node (lf 7822230218758660702340) (lf 14362001413) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3825639449) (lf 1794263) (lf 140754468831452)) (node (node (lf 10478020867438799962132) (lf 15301640209) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1135011022429847708) (lf 14698504347) (lf 3326229)) (node (node (lf 55528894341157) (lf 136352864600136) (lf 55528894341157) (lf 55528894341157)) (lf 125908377182403) (lf 129757943210180) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 15705260122) (lf 15503515811) (lf 15503515811)) (lf 98530627489893313900199942) (lf 127558852591782)) (node (node (lf 1433759) (lf 3473785) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 14832771277) (lf 7449747505)) (node (node (lf 18143619751945) (lf 10200743943) (lf 18143619751945) (lf 18143619751945)) (lf 32439015923739) (lf 990910679573102740) (lf 140754603065566)) (node (node (lf 4228112407) (lf 126454038577176) (lf 4228112407) (lf 4228112407)) (lf 4228358193) (lf 8523604047) (lf 3457315))) (node (node (node (lf 1351813) (lf 3359067) (lf 1351813) (lf 1351813)) (node (lf 32438613270563) (lf 138555109113976) (lf 32438613270563) (lf 32438613270563)) (lf 1646665) (lf 130857723322538)) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (lf 29140480991253) (lf 7449862223) (lf 25233924152)) (node (node (lf 7969822190145161560200) (lf 15301640199) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 119311441764553) (lf 3293443)) (node (node (lf 2214830105) (lf 17046683688) (lf 2214830105) (lf 2214830105)) (lf 5033746499) (lf 1004422578034032798) (lf 3260715))) (node (node (node (lf 684626317392527492) (lf 3457381) (lf 684626317392527492) (lf 684626317392527492)) (lf 3020251173) (lf 7969930299079227113608) (lf 139104127639757)) (node (node (lf 46732801155093) (lf 10200743941) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 5436448841) (lf 13946306041455445753914)) (node (node (lf 120409073868947) (lf 12080021521) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 1558297154224209946) (lf 3293453)) (node (node (lf 11476967587) (lf 125356808634426) (lf 11476967587) (lf 11476967587)) (lf 46734412161093) (lf 1876069) (lf 3178813))) (node (node (node (lf 1417373) (lf 3441009) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 981897982156300482) (lf 69826438291503)) (node (node (lf 47830836387863) (lf 15301640197) (lf 47830836387863) (lf 47830836387863)) (lf 66524279119897) (lf 1794195) (lf 1153060608667254972)) (node (node (lf 14832345243) (lf 1916945) (lf 14832345243) (lf 14832345243)) (lf 4228341791) (lf 139103053766813) (lf 3277079)) (node (node (lf 99517413499043) (lf 119860995244116) (lf 99517413499043) (lf 99517413499043)) (lf 125908377247941) (lf 1062977070777794724) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 126459138850916) (lf 31338833174565) (lf 31338833174565)) (lf 118210990497987) (lf 128108608659657)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 15906611405) (lf 1657385143260282928)) (node (node (lf 10330428900450345598984) (lf 12080021511) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 94905178124558541550600218) (lf 188022797295638) (lf 141304359002361)) (node (node (lf 12819112095) (lf 139648178307096) (lf 12819112095) (lf 12819112095)) (lf 4094107681) (lf 52232909938719) (lf 3211559))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 12101424440460528091144) (lf 1941613)) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608782356) (lf 16040730831) (lf 136904835801273)) (node (node (lf 50029859659795) (lf 1916935) (lf 50029859659795) (lf 50029859659795)) (lf 8389107771) (lf 119311441666201) (lf 3449251)) (node (node (lf 88521290481808) (lf 117659824472116) (lf 88521290481808) (lf 88521290481808)) (lf 13356277955) (lf 6376005665) (lf 3457327))) (node (node (node (lf 630801) (lf 3408231) (lf 630801) (lf 630801)) (lf 4094009381) (lf 8560262142083443753096) (lf 1135037413930598604)) (node (node (lf 99516071190675) (lf 12080021509) (lf 99516071190675) (lf 99516071190675)) (lf 12819161239) (lf 114912858317001) (lf 208915598884924)) (node (node (lf 981886983952621714) (lf 13422362641) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021045) (lf 14967087323) (lf 3244303)) (node (node (lf 29139809902627) (lf 138550948364346) (lf 29139809902627) (lf 29139809902627)) (lf 97926090784102505085681668) (lf 1603340847750594628) (lf 3309887))) (node (node (node (lf 253969) (lf 3539313) (lf 253969) (lf 253969)) (lf 4228243499) (lf 5436448843) (lf 131407411994799)) (node (node (lf 10256777031044682629126) (lf 1916933) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 66524279021593) (lf 22817710100) (lf 69827243532351)) (node (node (lf 12684861589) (lf 16912449553) (lf 12684861589) (lf 12684861589)) (lf 69823216705583) (lf 995415378645057692) (lf 3424537)) (node (node (lf 810742502000967812) (lf 136353669906516) (lf 810742502000967812) (lf 810742502000967812)) (lf 8412670172895966150788) (lf 61029808136231) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3408201) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 126458199326806) (lf 56627600613411) (lf 56627600613411)) (lf 47834058006599) (lf 1612349146650951718)) (node (node (lf 9961593105864873607174) (lf 3506547) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91277957943850287122169894) (lf 7315497029) (lf 1144045712696983758)) (node (node (lf 14429642899) (lf 16912523388) (lf 14429642899) (lf 14429642899)) (lf 136351858458776) (lf 14564368581) (lf 14093884496544365527102)) (node (node (lf 2214846491) (lf 98966247473176) (lf 2214846491) (lf 2214846491)) (lf 17114325179) (lf 6376087639) (lf 3195163))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145828) (lf 15705358438) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 127007486173379) (lf 136355080093896)) (node (node (lf 1187977) (lf 3342715) (lf 1187977) (lf 1187977)) (lf 3557187619) (lf 6376005711) (lf 811059)) (node (node (lf 119309428007063) (lf 13422878792) (lf 119309428007063) (lf 119309428007063)) (lf 103916399583387) (lf 14564384967) (lf 3162371)) (node (node (lf 14966579351) (lf 14362001448) (lf 14966579351) (lf 14966579351)) (lf 1441185969645944864) (lf 122610245099727) (lf 3424553))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 128106595147973) (lf 8389500973)) (node (node (lf 1220629) (lf 1105925) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 16040714439) (lf 1153058409375531192)) (node (node (lf 102815008792731) (lf 16912539772) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860061) (lf 136903761928345) (lf 3178761)) (node (node (lf 3422855203) (lf 136351522422836) (lf 3422855203) (lf 3422855203)) (lf 1663171) (lf 23622975520) (lf 3473717))) (node (node (node (lf 9887797121271134814212) (lf 3309933) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992683) (lf 120410416455883) (lf 1957999)) (node (node (lf 117110136316053) (lf 13422862408) (lf 117110136316053) (lf 117110136316053)) (lf 12752044182) (lf 1794261) (lf 141304224653501)) (node (node (lf 2214830101) (lf 14362484822) (lf 2214830101) (lf 2214830101)) (lf 851282596235411612) (lf 121510733373595) (lf 3195157)) (node (node (lf 29140078370853) (lf 125357748158536) (lf 29140078370853) (lf 29140078370853)) (lf 125907571876035) (lf 130307766132901) (lf 3473729)))) (node (node (node (node (lf 548899) (lf 3539273) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 139652339056726) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 56630151012419) (lf 131407143297191)) (node (node (lf 1302663) (lf 3408249) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 14832738507) (lf 1144045712428351662)) (node (node (lf 18143619768341) (lf 1187847) (lf 18143619768341) (lf 18143619768341)) (lf 33539064487963) (lf 14295802005) (lf 141304358887615)) (node (node (lf 2080595991) (lf 117657945423896) (lf 2080595991) (lf 2080595991)) (lf 17114325151) (lf 6376054863) (lf 3440925))) (node (node (node (lf 565253) (lf 3473751) (lf 565253) (lf 565253)) (node (lf 10920724719606218129416) (lf 16644915320) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 8486430125394151096454) (lf 130307900137643)) (node (node (lf 1543675923) (lf 3441021) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 7449731147) (lf 25233924152)) (node (node (lf 7969822190145161576596) (lf 14362402902) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 855787295844155546) (lf 14430036119) (lf 3227907)) (node (node (lf 2214846489) (lf 1916968) (lf 2214846489) (lf 2214846489)) (lf 4765294659) (lf 140202699579599) (lf 3162411))) (node (node (node (lf 79790579942186610048679940) (lf 3375461) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1053944579064430763) (lf 128107668906181) (lf 139104127639781)) (node (node (lf 46732801122323) (lf 1187845) (lf 46732801122323) (lf 46732801122323)) (lf 103366442524820) (lf 5436465229) (lf 8523833435)) (node (node (lf 102815008776339) (lf 10201735192) (lf 102815008776339) (lf 102815008776339)) (lf 8389107757) (lf 1117012018962432152) (lf 3195149)) (node (node (lf 6644129827) (lf 116560715481146) (lf 6644129827) (lf 6644129827)) (lf 46734412128323) (lf 6913024067) (lf 3391803))) (node (node (node (lf 1286277) (lf 3342703) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 129206509461699) (lf 8523735119)) (node (node (lf 7822230220957683957892) (lf 14362386518) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120639541) (lf 1761475) (lf 140754468831420)) (node (node (lf 10805813403) (lf 15302008932) (lf 10805813403) (lf 10805813403)) (lf 1135011022027194524) (lf 999920078253801626) (lf 3162391)) (node (node (lf 88253503491431971867082756) (lf 138551887888456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 117111747322053) (lf 129757943210148) (lf 3424579)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 136354072559706) (lf 15503581351) (lf 15503581351)) (lf 98531217785703672605851654) (lf 1071984270166769830)) (node (node (lf 1695903) (lf 3506553) (lf 1695903) (lf 1695903)) (lf 3288719401) (lf 15906513101) (lf 7315529777)) (node (node (lf 31338296188937) (lf 10201653272) (lf 31338296188937) (lf 31338296188937)) (lf 94902964506261946789871642) (lf 1761367) (lf 140754603065534)) (node (node (lf 6375596055) (lf 15704719384) (lf 6375596055) (lf 6375596055)) (lf 4228358177) (lf 8523603999) (lf 3178789))) (node (node (node (lf 1613957) (lf 3391835) (lf 1613957) (lf 1613957)) (node (lf 1342097980676988962) (lf 139654620758136) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 44535120453701) (lf 1071986469458493610)) (node (node (lf 3422740499) (lf 3359103) (lf 3422740499) (lf 3422740499)) (lf 31339638464533) (lf 14027448523) (lf 141303956185305)) (node (node (lf 1269787) (lf 15301927012) (lf 1269787) (lf 1269787)) (lf 4094124085) (lf 136903762043093) (lf 3326211)) (node (node (lf 270365) (lf 102266661453876) (lf 270365) (lf 270365)) (lf 6644359235) (lf 1144036915530088606) (lf 3309867))) (node (node (node (lf 900799099506311300) (lf 3506533) (lf 900799099506311300) (lf 900799099506311300)) (lf 3288703013) (lf 8560226109437932765320) (lf 139104127639725)) (node (node (lf 46732801187861) (lf 10201636888) (lf 46732801187861) (lf 46732801187861)) (lf 12819308711) (lf 5436448841) (lf 2072701)) (node (node (lf 837756402579759250) (lf 12080783412) (lf 837756402579759250) (lf 837756402579759250)) (lf 95509714816837451367415836) (lf 1558312547588464666) (lf 3326221)) (node (node (lf 11476983971) (lf 126456320278586) (lf 11476983971) (lf 11476983971)) (lf 55530505183301) (lf 59930162520133) (lf 3277117))) (node (node (node (lf 1679517) (lf 3457393) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 1053955576194228418) (lf 13503584176538181550126)) (node (node (lf 47830836371475) (lf 15301910628) (lf 47830836371475) (lf 47830836371475)) (lf 3825541145) (lf 981902380739608722) (lf 2089087)) (node (node (lf 10805813397) (lf 1917073) (lf 10805813397) (lf 10805813397)) (lf 8523341883) (lf 139103053717709) (lf 3326231)) (node (node (lf 125905692565667) (lf 125358553464916) (lf 125905692565667) (lf 125905692565667)) (lf 7822338331541218279556) (lf 1892455) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 15705342052) (lf 22542605918217) (lf 22542605918217)) (lf 127007083520195) (lf 136904835915977)) (node (node (lf 139273) (lf 3195259) (lf 139273) (lf 139273)) (lf 3288703017) (lf 8707854109071898132676) (lf 202317522141232)) (node (node (lf 10330428900450345582600) (lf 12080701492) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 94905178115550791936065562) (lf 188022327394326) (lf 141304291885304)) (node (node (lf 10671579287) (lf 12080021544) (lf 10671579287) (lf 10671579287)) (lf 3825606689) (lf 69825364451407) (lf 3227943))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 1477220814650114056) (lf 8389501029)) (node (node (lf 1220755) (lf 3473791) (lf 1220755) (lf 1220755)) (lf 11363446580124630417428) (lf 13893198023) (lf 140754200363224)) (node (node (lf 50031738740763) (lf 1917063) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504365) (lf 136903762043033) (lf 3482023)) (node (node (lf 88521156264080) (lf 119858847760436) (lf 88521156264080) (lf 88521156264080)) (lf 13624713411) (lf 23623090256) (lf 3522863))) (node (node (node (lf 237573) (lf 3424615) (lf 237573) (lf 237573)) (lf 7315234853) (lf 1663051) (lf 1135037413930598572)) (node (node (lf 99516339626131) (lf 12080685108) (lf 99516339626131) (lf 99516339626131)) (lf 12752191654) (lf 114912791199888) (lf 1711436586065690684)) (node (node (lf 1286173) (lf 13422960712) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 122610379350219) (lf 3260687)) (node (node (lf 55528088969251) (lf 139650460008506) (lf 55528088969251) (lf 55528088969251)) (lf 97926681079912863791333380) (lf 1603340847750594596) (lf 3350935))) (node (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (lf 7449468971) (lf 5167996997) (lf 140203773485263)) (node (node (lf 10268893331) (lf 1917061) (lf 10268893331) (lf 10268893331)) (lf 12416622745) (lf 186922681532436) (lf 69826438225983)) (node (node (lf 14832345237) (lf 16912621692) (lf 14832345237) (lf 14832345237)) (lf 69823216705567) (lf 1135028616763703452) (lf 3473689)) (node (node (lf 1026915284114751620) (lf 138552693194836) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 8412670172896167501956) (lf 1612349146651181126) (lf 3211591))))) (node (node (node (node (node (lf 286727) (lf 3424585) (lf 286727) (lf 286727)) (node (lf 56628003282983) (lf 15705227350) (lf 56628003282983) (lf 56628003282983)) (lf 56630151028807) (lf 131407277777095)) (node (node (lf 1302673) (lf 3539315) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 12249124497688531386436) (lf 1144045712696983726)) (node (node (lf 14429708439) (lf 17046683653) (lf 14429708439) (lf 14429708439)) (lf 1531963) (lf 14564368533) (lf 1720444884026638398)) (node (node (lf 2214846487) (lf 102264782405656) (lf 2214846487) (lf 2214846487)) (lf 140200551866543) (lf 6376087631) (lf 3244315))) (node (node (node (lf 73733) (lf 3359063) (lf 73733) (lf 73733)) (node (lf 10920688686960707141640) (lf 136354877866086) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127008023044291) (lf 136355080077512)) (node (node (lf 1319057) (lf 3375485) (lf 1319057) (lf 1319057)) (lf 3557187603) (lf 7449747535) (lf 203417839222834)) (node (node (lf 101715094446217) (lf 14227767303) (lf 101715094446217) (lf 101715094446217)) (lf 105015911211163) (lf 14564384919) (lf 3187075)) (node (node (lf 14966841503) (lf 14630469672) (lf 14966841503) (lf 14966841503)) (lf 1441185969377509408) (lf 140202699612375) (lf 3457321))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 128107668906183) (lf 68726792429645)) (node (node (lf 29138736029715) (lf 1089543) (lf 29138736029715) (lf 29138736029715)) (lf 101716973625493) (lf 16040845519) (lf 8523849851)) (node (node (lf 120407194837147) (lf 17046683655) (lf 120407194837147) (lf 120407194837147)) (lf 4094074925) (lf 1117012018962530504) (lf 3211529)) (node (node (lf 6644080675) (lf 138550545711156) (lf 6644080675) (lf 6644080675)) (lf 1613893) (lf 6913040483) (lf 3506485))) (node (node (node (lf 1286289) (lf 3342701) (lf 1286289) (lf 1286289)) (lf 15906218155) (lf 129206509478091) (lf 8523735143)) (node (node (lf 117110136348821) (lf 14227767301) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 1745091) (lf 141304224522429)) (node (node (lf 4093911069) (lf 14630469649) (lf 4093911069) (lf 4093911069)) (lf 1135011022429913260) (lf 14967070923) (lf 3227925)) (node (node (lf 55528357437477) (lf 126457259802696) (lf 55528357437477) (lf 55528357437477)) (lf 117111747289283) (lf 128108474179749) (lf 3506497)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745419427) (lf 125358956118106) (lf 11745419427) (lf 11745419427)) (lf 56630687883331) (lf 130857454854342)) (node (node (lf 1433735) (lf 3424633) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 15906480331) (lf 7449976913)) (node (node (lf 13745439023113) (lf 1105937) (lf 13745439023113) (lf 13745439023113)) (lf 67624059232283) (lf 121510599237829) (lf 141304358756543)) (node (node (lf 4228112411) (lf 119856968712216) (lf 4228112411) (lf 4228112411)) (lf 1144019321196232862) (lf 8523604055) (lf 3522845))) (node (node (node (lf 1122437) (lf 3490135) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 16913350780) (lf 1400875) (lf 1400875)) (lf 8486466154191170060422) (lf 131407411765419)) (node (node (lf 1812111379) (lf 3473789) (lf 1812111379) (lf 1812111379)) (lf 33538661834789) (lf 6375989319) (lf 25233924152)) (node (node (lf 7969822186296669536392) (lf 14630469639) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366643761306) (lf 122609976533143) (lf 3260675)) (node (node (lf 270367) (lf 16643981352) (lf 270367) (lf 270367)) (lf 5033730115) (lf 140202699579551) (lf 3195179))) (node (node (node (lf 79791760533807327459983364) (lf 3391845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1417261) (lf 128106595131529) (lf 130307900350669)) (node (node (lf 29139004497941) (lf 1089553) (lf 29139004497941) (lf 29139004497941)) (lf 101167217803412) (lf 5436465225) (lf 8523833403)) (node (node (lf 120407194820755) (lf 327697) (lf 120407194820755) (lf 120407194820755)) (lf 8389107741) (lf 1794139) (lf 3244301)) (node (node (lf 87650737709102135901454371) (lf 117660227125306) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55530505150531) (lf 6913024035) (lf 3440955))) (node (node (node (lf 1417349) (lf 3375473) (lf 1417349) (lf 1417349)) (lf 8707709976289488486564) (lf 129207314800843) (lf 8523735087)) (node (node (lf 1237015) (lf 14630469637) (lf 1237015) (lf 1237015)) (lf 31339638497305) (lf 1761427) (lf 140754468700348)) (node (node (lf 10537361557) (lf 15435874321) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 139103053766869) (lf 3211543)) (node (node (lf 88255274378863047984037892) (lf 139651399532616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907840344261) (lf 127558718357668) (lf 3490115)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 138553095848026) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 98531217821735768159698950) (lf 130857387475110)) (node (node (lf 1695919) (lf 3539321) (lf 1695919) (lf 1695919)) (lf 3288719401) (lf 14832738501) (lf 202317522370640)) (node (node (lf 10330428900450345598996) (lf 327687) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 94905178124558541550665770) (lf 52232641372183) (lf 140754602934462)) (node (node (lf 6375858207) (lf 136349643374616) (lf 6375858207) (lf 6375858207)) (lf 4228325409) (lf 52232909938767) (lf 3227941))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 1342104577880981547) (lf 139654889193596) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 40136939708425) (lf 129758144315562)) (node (node (lf 3422773267) (lf 3383707) (lf 3422773267) (lf 3422773267)) (lf 33538661720085) (lf 14027448519) (lf 141303956185273)) (node (node (lf 32437539397651) (lf 15435874311) (lf 32437539397651) (lf 32437539397651)) (lf 4094124077) (lf 119311441764505) (lf 3350935)) (node (node (lf 270361) (lf 109963242962996) (lf 270361) (lf 270361)) (lf 6644392003) (lf 1144036915530023070) (lf 3440941))) (node (node (node (lf 237585) (lf 3539301) (lf 237585) (lf 237585)) (lf 4094042157) (lf 8560262138234951729288) (lf 139104127590605)) (node (node (lf 83417800140907063963435012) (lf 327685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819308695) (lf 663629) (lf 208915598884972)) (node (node (lf 981871590655615122) (lf 12482723857) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665325) (lf 1558312547386998810) (lf 3162383)) (node (node (lf 93469629776035) (lf 15704997946) (lf 93469629776035) (lf 93469629776035)) (lf 55531042054213) (lf 55531981545509) (lf 3309885))) (node (node (node (lf 1679533) (lf 3482023) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 1053962173263995074) (lf 140203773485287)) (node (node (lf 10256524826167014998022) (lf 15435874309) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 8120639529) (lf 1744981) (lf 69827243663455)) (node (node (lf 12684894365) (lf 16643981329) (lf 12684894365) (lf 12684894365)) (lf 8523341871) (lf 139103053717661) (lf 3375385)) (node (node (lf 125906229436579) (lf 126458065109076) (lf 125906229436579) (lf 125906229436579)) (lf 8412634141899923931268) (lf 61029808365639) (lf 3293509)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 136354743648356) (lf 26940786663433) (lf 26940786663433)) (lf 118211393167559) (lf 136904835899593)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (lf 401453) (lf 1695823) (lf 202317387923504)) (node (node (lf 101715094462613) (lf 12482723847) (lf 101715094462613) (lf 101715094462613)) (lf 94905178124557991190806554) (lf 1540282755446259734) (lf 17249059068)) (node (node (lf 12819095707) (lf 12482723880) (lf 12819095707) (lf 12819095707)) (lf 11806195463340117327904) (lf 69825364451359) (lf 3309863))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 1477224663142154248) (lf 7315693645)) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (lf 11363464594523139899412) (lf 14966972619) (lf 140754200363192)) (node (node (lf 50031738707987) (lf 16643981319) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 136903762026697) (lf 3514795)) (node (node (lf 1335331) (lf 125356405981236) (lf 1335331) (lf 1335331)) (lf 1614019) (lf 23623090208) (lf 3375413))) (node (node (node (lf 368645) (lf 3457383) (lf 368645) (lf 368645)) (lf 7315365933) (lf 43435877294147) (lf 1067481769849749676)) (node (node (lf 117110136283283) (lf 12482723845) (lf 117110136283283) (lf 117110136283283)) (lf 12752191638) (lf 114912791167120) (lf 1711436586065690684)) (node (node (lf 2214830107) (lf 14227767313) (lf 2214830107) (lf 2214830107)) (lf 139100906021021) (lf 122610379350171) (lf 3293455)) (node (node (lf 29140078338083) (lf 116561655005256) (lf 29140078338083) (lf 29140078338083)) (lf 97926681115943859833552900) (lf 1603336999258325028) (lf 3375425))) (node (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (lf 4228243495) (lf 7315497035) (lf 140203773485231)) (node (node (lf 10671562903) (lf 16643981317) (lf 10671562903) (lf 10671562903)) (lf 16711622837) (lf 186922681532436) (lf 1720444884832075870)) (node (node (lf 14832607389) (lf 17046683665) (lf 14832607389) (lf 14832607389)) (lf 11732696719070832476190) (lf 1135028616763637916) (lf 3490073)) (node (node (lf 1026919682631049348) (lf 139652204838996) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1630279) (lf 1612349146651181094) (lf 3227975))))) (node (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 56628003266595) (lf 136353804124246) (lf 56628003266595) (lf 56628003266595)) (lf 56630687899719) (lf 131407277777063)) (node (node (lf 1433745) (lf 3252619) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 14027432139) (lf 1076488969238724782)) (node (node (lf 7895918115861830975622) (lf 17046741118) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638710399027) (lf 14832804037) (lf 14093884496544365527102)) (node (node (lf 4228128799) (lf 109961363914776) (lf 4228128799) (lf 4228128799)) (lf 140200551866527) (lf 8523604059) (lf 3277083))) (node (node (node (lf 172037) (lf 3408215) (lf 172037) (lf 172037)) (node (lf 10920724715757726105608) (lf 138553901154406) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 127008023109831) (lf 131407546245323)) (node (node (lf 1712273) (lf 3391869) (lf 1712273) (lf 1712273)) (lf 3959840803) (lf 5302214727) (lf 2039929)) (node (node (lf 6789122479188201341064) (lf 14228185172) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 104466222637226) (lf 122610110881991) (lf 3195139)) (node (node (lf 8191210140627843104918) (lf 15301640232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441184869865881632) (lf 140202699612367) (lf 3506473))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 128106595147913) (lf 68726792429613)) (node (node (lf 46730922074131) (lf 1106053) (lf 46730922074131) (lf 46730922074131)) (lf 103915996881045) (lf 8781650092566125297862) (lf 8389615707)) (node (node (lf 102814874558611) (lf 17046757502) (lf 102814874558611) (lf 102814874558611)) (lf 4094074909) (lf 977398781112287384) (lf 3227913)) (node (node (lf 3422871587) (lf 139650057355316) (lf 3422871587) (lf 3422871587)) (lf 46734143692867) (lf 6778806339) (lf 3522869))) (node (node (node (lf 1417361) (lf 3285391) (lf 1417361) (lf 1417361)) (lf 12684992677) (lf 129206375243971) (lf 7449927759)) (node (node (lf 7822122132367603810436) (lf 14228168788) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825639465) (lf 1745043) (lf 139104127525053)) (node (node (lf 4093878293) (lf 14630920282) (lf 4093878293) (lf 4093878293)) (lf 1135011022429913244) (lf 14967070875) (lf 3277077)) (node (node (lf 55528894308389) (lf 15705112648) (lf 55528894308389) (lf 55528894308389)) (lf 125907840311491) (lf 130307497435301) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 126458467762266) (lf 127005338427555) (lf 127005338427555)) (lf 56630687948871) (lf 130857454854310)) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (lf 16040452263) (lf 14027432133) (lf 7449976881)) (node (node (lf 31337759301653) (lf 1187975) (lf 31337759301653) (lf 31337759301653)) (lf 34638576115739) (lf 121510330671253) (lf 140203773386943)) (node (node (lf 6375596059) (lf 125354526933016) (lf 6375596059) (lf 6375596059)) (lf 4228358201) (lf 6376054815) (lf 3359011))) (node (node (node (lf 1220741) (lf 3539287) (lf 1220741) (lf 1220741)) (node (lf 32438747504683) (lf 17047568510) (lf 32438747504683) (lf 32438747504683)) (lf 8486466157489704943750) (lf 130857723322570)) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (lf 33538661834773) (lf 7449731143) (lf 25233924152)) (node (node (lf 7969822190145161576584) (lf 14630838362) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104466155389082) (lf 999917878962077846) (lf 3285391)) (node (node (lf 2214830105) (lf 16912449576) (lf 2214830105) (lf 2214830105)) (lf 6644342851) (lf 1144036915530088654) (lf 3244331))) (node (node (node (lf 79791760605864921497911300) (lf 3424613) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703019) (lf 8560262142083443769540) (lf 130307900350637)) (node (node (lf 46731190542357) (lf 1187973) (lf 46731190542357) (lf 46731190542357)) (lf 103366241058964) (lf 663631) (lf 8255135803)) (node (node (lf 120409073901723) (lf 1187880) (lf 120409073901723) (lf 120409073901723)) (lf 68723570810925) (lf 1558312547588464714) (lf 3260685)) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (lf 55531042021443) (lf 13060754226330580041762) (lf 3522875))) (node (node (node (lf 1679493) (lf 3408241) (lf 1679493) (lf 1679493)) (lf 1433647) (lf 129207314768067) (lf 69826438291535)) (node (node (lf 47830433718291) (lf 14630821978) (lf 47830433718291) (lf 47830433718291)) (lf 66524279119913) (lf 1794243) (lf 139104060407996)) (node (node (lf 12684861595) (lf 15436226662) (lf 12684861595) (lf 12684861595)) (lf 4228341807) (lf 139103053766861) (lf 3227927)) (node (node (lf 88255274414894044026257412) (lf 117661971955796) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 125908377215173) (lf 129757741613220) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 139652607492186) (lf 26940786663461) (lf 26940786663461)) (lf 113812943986883) (lf 136904835916005)) (node (node (lf 927837191354318982) (lf 3162491) (lf 927837191354318982) (lf 927837191354318982)) (lf 401455) (lf 15906480325) (lf 202317522370608)) (node (node (lf 10330428896601853558792) (lf 1105960) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 94905178124558541550665754) (lf 188022797295686) (lf 140203706269886)) (node (node (lf 10805829783) (lf 138548666662936) (lf 10805829783) (lf 10805829783)) (lf 4228259873) (lf 69825364451415) (lf 3326245))) (node (node (node (lf 73735) (lf 3490139) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 1477224663142154308) (lf 130857655943338)) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782372) (lf 14966989007) (lf 141303956054201)) (node (node (lf 50031738724379) (lf 15436144742) (lf 50031738724379) (lf 50031738724379)) (lf 4094124061) (lf 136903762043081) (lf 3416479)) (node (node (lf 88521290514576) (lf 116560312827956) (lf 88521290514576) (lf 88521290514576)) (lf 11880144576919061954627) (lf 1144036915261587614) (lf 3457325))) (node (node (node (lf 368657) (lf 3359079) (lf 368657) (lf 368657)) (lf 7315267629) (lf 8560262142083443769480) (lf 139104127590573)) (node (node (lf 83418980732527781374738436) (lf 1089576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12416508055) (lf 663625) (lf 1711436586065690684)) (node (node (lf 981886983818403986) (lf 12483436602) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665309) (lf 12765696389844702937114) (lf 3211535)) (node (node (lf 1351717) (lf 136351925076026) (lf 1351717) (lf 1351717)) (lf 55531042086981) (lf 59930162274341) (lf 3277119))) (node (node (node (lf 918828892453732484) (lf 3506545) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 1679437) (lf 131407411994831)) (node (node (lf 84023517438318590189256710) (lf 15436128358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8120639513) (lf 22817710148) (lf 69827243663423)) (node (node (lf 14832378013) (lf 16644186232) (lf 14832378013) (lf 14832378013)) (lf 8523341855) (lf 1135028616763703500) (lf 3408153)) (node (node (lf 125906229502117) (lf 15705210964) (lf 125906229502117) (lf 125906229502117)) (lf 8412670170696942895236) (lf 61029808365607) (lf 3342661)))) (node (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 31338833174537) (lf 138553766936676) (lf 31338833174537) (lf 31338833174537)) (lf 127007486189767) (lf 136355080093924)) (node (node (lf 401425) (lf 3277179) (lf 401425) (lf 401425)) (lf 401449) (lf 5436465227) (lf 1007715)) (node (node (lf 119307280507029) (lf 12483354682) (lf 119307280507029) (lf 119307280507029)) (lf 105016045559979) (lf 1540282755446259734) (lf 17249059064)) (node (node (lf 14966579355) (lf 13422362664) (lf 14966579355) (lf 14966579355)) (lf 1441185969646010416) (lf 69825364418639) (lf 3375401))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 1477224663142137864) (lf 7315693613)) (node (node (lf 1237139) (lf 3539327) (lf 1237139) (lf 1237139)) (lf 11363464596172608667668) (lf 16040714443) (lf 140754200232120)) (node (node (lf 10404224882845128286226) (lf 16644104312) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860085) (lf 119311307448473) (lf 3547567)) (node (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (lf 13624729795) (lf 193520355377184) (lf 3391797))) (node (node (node (lf 368669) (lf 3506535) (lf 368669) (lf 368669)) (lf 90673421238059478307651620) (lf 1486230763086635074) (lf 1135037413930401964)) (node (node (lf 99516339658901) (lf 12483338298) (lf 99516339658901) (lf 99516339658901)) (lf 12349390998) (lf 114912656949392) (lf 208915598770236)) (node (node (lf 1946378261) (lf 14228267092) (lf 1946378261) (lf 1946378261)) (lf 139100905971885) (lf 14832853195) (lf 3326223)) (node (node (lf 55528357404707) (lf 117661166649416) (lf 55528357404707) (lf 55528357404707)) (lf 112713432342723) (lf 1603340847750348836) (lf 3408193))) (node (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (lf 7449468967) (lf 5436448837) (lf 140203773452495)) (node (node (lf 14429659287) (lf 16644087928) (lf 14429659287) (lf 14429659287)) (lf 16711622809) (lf 186922681532436) (lf 1720444884832075838)) (node (node (lf 8117414157133615939732) (lf 17046839422) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325103) (lf 1135028616360984732) (lf 3522841)) (node (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (lf 47833655337027) (lf 13208364209366475784230) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ddc3bd87410e6e1cec418881b0f4a232446c8b5b07220cc448086ed09fe23942b688ed1753160c2a94809805600943cf87a70e821cf445988090e022b4628a843a87230d245ad4221836a0094013811b0ef61cec3d287790e7220fc3ba8741116600a446488d916b60d244808719120a163438085c10dfa0dd41c884cf0cca2b441104ba78e6e1ddc5c64ba591ea2e244784b8f970e2e3a5d1c2e50d7d2e861b68b1e96bf2d7c27f4b9f903622a441e4b9d8e761dec5c64b9b86da0b725ccc8e1172b135c21f4b8f971e2e544724b9785fa1b025cac02b004e00940da811b0eee2e4e39b8b91903613fa5c7c4e111d12e360da811a96e30d643774b3796e22e223d4c73f0f512b3633786fc8f47223c3d147d1834a0a341c64781857e1ca659986d880b72cdc3d1400181da009c012818b036a000402d872911f9016e56687810e4a1f445c3805a861b19942c6870480b704cc350805d00b600a4013802502361ddc3bc87370e721efc3f082bb11b22c7c1b683a106620c3446e835314fe1b144824b8b95ea2a8a3c1c5910e0900060da80010f0623f25c4c02b00522b525a3c3ef0bd11ca617b8b46800306d4076800106da2c7c39488d8966728f43e0472986da04cc1748b5b06620c2459940018e5206d40c580ed00022e1e17988d4970b28f440e4b838b0616f25c0c66516ff17142fd4b7d8b8a18025bdcb0b11c92de62c685bc96ef171433285fc96eb101c28b4001804e009408d877b0e761e9446488d916b600044828133066229fc46e833311b2232655681ff16490006012802702361dd43a088b30ef21ce43f08001074923062c687008003016c464800111821c0437f859f0b2e09dc3ab4b73805600a401286bb0c36187446a88f511e20a7c2e2822b0bba2dc65a487a08e5306d4394878385ee1e0a5b7c6ff16db22cc5b5c74111121aa25b4c5ab16cf19fc3884b21884218323c1c027004a2d1a394c05b0316000446080f90eda1ca43c1813f036a03b447e8b2106da0c2458f88d905d22d6a5b2c6fd16c32b8c41d4b5b8052009c012811b057e2d343bb4b2191fa016c0c58001118203e43b687290f06050409f88e9036a2c845ad8b6096c70a3404b4b618056009c17488d916ae14cc29b88e511c213fc26b8b5f903a170c5aec739107d2d6e015802716b6241438c890109c20ce447284ff10421b6439e88ae96b700ac01384e111ca161c38084ff14db29b44594b218056009c012811b0eee1de439b87390f7e206c3f0883f158e23645ad8b570a662c825adc3a10672240438c890516b3161c2de4b5785fa1afa5aacb4d0fbd2d4e39e88930d592d462c885c1169f129437e4b25805200945924b4d91521efa5a5caf90df92d26454884c968f1ab408d8893168b21143be4ae78d5619945734b4396721aaa5a0c8b50fb92cfe3558b3d8e72223259dc8990f012ce64468b37911e1f8259ac70109621bfa599c32911b91d5e04181410eae2cc644e8782959b016c0008acc965f18ec5504b2996521ef2572c6ad15ca1c02596c517095e1bf2595c66b0df92ca63a088b30e01088611088d4964f0d641944b25844e2352591ca850bf92c8627d88e4963f0bf416e4b1d86721b6258dc73b0f492c6632b8076962f1abc58ac6d91627222c588c8a9114d2c3e29986c0961b14cc35f4a8f951e22ca585c02b004e13ea584c5370d752c1e2c38700960b2ae41134ad395a61e92581ca87056d2c06199831495ff1cfc3e34afd90361cdc57dc88b0d592be657286ac95ef1cf44104af589f621464288875103d2bce15d8af190422bbe42287c495db200c575c8a910352ba653d87c295cf1bfc572c88915c722d44594ae18bf62b7e553888895bb2a243574adb911a223c4384ad98e5e050256bc4050bf52b562e285dc95a721d444847ab8e4a1eac1194ad19192000c4608acf8106082c3ac879b910e1e6a566c13f0d9e05023e4c7410f912b2e3a08ac991121aba563c2a1158b00a401382ba958708ac55ccab90f492b061f78458957f2aec3d34abd8c2e1aea55dc73d10112ae639d88910d5d2ade32586ea956b14f435d4ab3881e145c25885fa956320a444788b88ffb221c3fe4aaf8b2a103c28b4a878d5e1ec654387be8e5f1e1c39787b104652ab617e82de9557219c3d84aa985420cfc15b4aa7916a215a552c49500ed2a8e1ea85dc954317142ed4a9f81c60c0437282ca953b05f42be848b093218d2545c48b15152a6e2f685eb092e0fca54ac4c315292a6634084c3012d2a5e1228636952b0a4404b4a93847e0cba548c857151f22d43cf4a8d85c60b6c17f8106951712343744a89909a2a1e454888a950b21d442e4a83818613e2540c3870b5a1c5a53fc383065129f61e785d894f71cec4284a7987aa13da53bc51909f229d6536882494e712643174a7187061c5a537c0cb09f129b63a0881894d707e42f74a698f7a299e3a08a65904a145a526c00d03d22932531c4f109de0082530c56f00ed297e1ae8a4894bb18c431b826b091a01da52dc383064d29663ab8a5780c61ca43a54a558e4a032c529c723001929462378634949f0034526c0630e4622643a44a4b90ae17ea524c6530ca201da523c63b148b0d2436b4a43801a020c393889d0ead29063ab8082947f1b5451ec739115528ee35286ab10f622d44444a39877618ba51bc0e30599) (ReplayFast.packedGroup 6 0x79c15b8ae91545324e0688afc9923198c3178972991f030c27e4c8d85ee1ab2645c065119e03fc08180e69913101c643c4d70a2e1d064128741107616ea39ecc1f0e7a21da642c827115221f2641c40707aa320628b8a7594ea13da63fc0a501460b9417b812f129531f61728c7b81862bf263cc2f718ef06d43568c758b7a2d765ae888c98e70cc436c4c718092079c5c34c6f87fa029c051840712b61874228896b078a079c56a4c6d853e08a2635c3fd08a131a65ab895298cf20943a0883b0b79319617f894a98c7034427c881b0e6e318641e8c5f836a16f2626c0a5014602144878c4d020d317603480650ab215e262dca9f11112bf657e84f898b3030c06882cb12a5315e357897698ab02140328c5381820552628c085121e02fc0834c4f8a322d4e5a9882c989b0bec09842d582520b540984c4b80ca233c05d80ea98932d5c623c38306c531160448c4397ba18ba620c94f187f0a7c34b4c3d81da2c7a61dc4f102a530e61fe8452986f198c3884bc99792176a61aca890bb530ce1088614986308443084c2f836a0882616c373160d30ae1b981b507411cfe39f87e69853163437e4c2789f22e1436e4c25836a045251eca3d109d308e17e82c89843135c34a4c1f89ae1a7260ec4070c01306e2fe896e9833085c1cf4c1787a6176260ac6390ddd304e48588cb0132031c0678a4e98230cc41644c0f8e321ba2606c5370a66256c1ea895e98170db41714c09913a1c9a603c1b5074d30160d98a5994b2020a601c25904a60e9a525c40709ae1a5443688b51495300606884fa97ff198c5fec1ff0bf92fee1758bf985420ccc15b47498e92018a51fca3f11192fde2a1894b17eb034427c4bf385f2253a5f8c3d50bb12fbe152872494a72bd42ec47258e4a294a5f6c6a901a22fae4498be995ee13e25f3c0d105712f96229895a97c70f545f0c5d917bf214427b4bdd87862f542af86e88e070dcc3814bdb913220321b3c3bb09120fe21b2c36700e20d925ecc1cf05ae0b325ebc493091e17a25eaca8b08e12f4e24a83f297a312541fc4bcf85da012408d4a618ae229825e6c41f0c192ef65de87be97970bac3564bc995121aa25e3c83d0b792f0644586a88f031e045e08438978b2db43804bc3967a1aa2403c875100d2f0617a88d48f0310e43c088d4977718e42f44bb783fe18525d5c21105bd2e8e5c9888a973b2bac4454b9595fa2c2a561c26700ed20260ff860e8f0300a4012829f158510e600088d111fa10e4172878110112e4639e88528f0310e43c08bbb11b11e0647e843905ca000446880ed1196230c01187810d662e445ca8b1e972300a40128b9911aa213414f87370f422ab40ff8224887323f400088d108722e42568c2ff0d7d1e9618086be8e770c0435e443988721a8401480270e76236415d87a50f7d1cee47e873b15a21ad4359800111a203b446588c30056009c0118bab09f62394071805302592b4640d87a58e6e1e845ce88d48e771cec3c0c8fd0d8200ac013800111a223f42a088e509f6206c39b88030a7623a42a188e1004a2b443d2473b976e23f221cc8fd0e7610e400088d1174600ac0128780977f0b9435e44398e7610e45ddc2e711a92eb657188a496f714ec360443991b21cec47e82e508721acc00088d101da232c4618029004a008c55681ff11aa0a7c11287a10e6e206c4268b9900a604b40718b7a9733187430d8ba4972b014c097812d02e606640db443980022344360853b087223a239dc8fd0e7600044688b9185fe202601580250d7e1e062a1878111c2206c39b880317291e062a08b7a8e7723f45cc873b11b200044688029004e20242a0854311ca23845858b910f02208439b89010e7a20f438c87c5120a0afc26b8bad0b1a0e4c2e04809976e1cec46c86c117761c644048904964b1d0445988c0901303b4014802505ba0b7c1b681ff164a23544708809044d2ef645487a0973323f400088d101da23a429d8bb717312eee3c08900973313844728b910e6e200c01580250d822eec5cc4b918056009c5c8478186921e025ddcb25177307fc16f47818052009c3c04bb780020bfc4684bb586921b625d9c58d11822ec65588516975f223c4144b8f94ea145a54fc8b510491e962a0854311ca238458584d7103a2d742dd473b8002234418080ed153e1afc2a088e51616207c39d87a4953f2e3c00088d1060203b446588c3004610e43598a9f120a2c7c556838b03fe2c94029812f025a05cc0db4a9f971e10e40768ba10de61acc00088d1060203b446588c300462304459874110322c2c472871d01c62a7c0968511089a014a21cc00111a20c0401580250d8215042a188e511c22c2c26b881b0e6e200c41e84390a2a16ea5d6c54111ca2c2c53688c097572c945d3c1ff15592e760148025170d2e3e4748029004a13844728b0b10361cdc3d088d5170f0a7c1154b37954e212a592c61d0c362cdc5924b4f835204ba59bc8f5166e23c2464c75b10ce1f5a3bec4070bf5000600088fd05ee009c01286ad11261cf43be8b8c8ebf128c5a7473581061cd43af400181da000446488d905d2232446c86a10052009c0128b8e91932e1c0138025173a1e963d288c8971f0aec5d387be96b7073c5314391874a1a442e04001970e0002110c4d70b8100060768b8f000203c411081b50056009c012811b0eea)) (q (ReplayFast.packedGroup 6 0x32b62038c698a2e17ec624ca8510552b2e56588568227341c08985010aba32b4682897f0e221c54688866300ce0194634863918921baa634c96f12d6253c634888f10e230fa634c94f109e32d46344d7590e606d443a88410b8535be6a987e29a0b341c656850112ce161c68283311add35ce1728d71073d35be35f82e505fe252c4a781b5053e0e9c3f3c7e70fd2211c2de4d0592ce161c36586eb0c7234146b7896f0cca1c0445d887510e631026b8c29f129d35be35f86bb05ca186c4ad894f053e307c4368873116a21d445987e311820e944b181b519a2252a656ccad1a8532de5c08c990e0132b66b78d0712ce1c644bf85870d961b942808d711ae622e445b88b3111e22a445a882910661f742a98133195a326c4ad8d27014e0294051845108ae143c4a7829f074a1ad40988cb69ae7259c3658d05118135c62c386cb1ae535be68389670e3225fc2c386cb0dca044c28084e112c635bc6b8895b09ae16ec6b9c83d108622a44228833117a154c4608133195935c617280a7014a028c228850f0262253c179894a9adf25ac1fe8d6f12de19945c08c990df935be1728067119e243c04486c10c3610a44a7801f05e60b9c0fd894b146e254a6b6c94b1a1a254a6b5c63b147d357e6af88aa9ad303b4094894a8227019403481130af9359e66e8b1c9acb0db416d4d638c2e183a6b0c3fd1761357e44788290a2d357630e8ac0995b0db41b98cac9ab72d4c28b4d5981fe252a682c36d06e634144ab4ac1814e028c5604d5785ea1ac2693c3fd0a2d044e0898d2712e5355634d8d5390ea21ca6a8c4071a9f135c21b4d27811201a4325862f19770f0c23841138a0215740438065011201a40898977189a32ec5ee868b0c2e349c2f44bdd80ce019404487190dd61c545ab8363063e2f7431a4cbb810e022434486870e322af2626c08701121b843258abd0d0d044e331850112ce029c051808700ca02240348c4d0c72192c3438579022632ec4ad861908b132ee26b869510e221cc4478875111a21043588c9b1976160c4b14113814a028c1e283ef0a1e256c26b869510e221cc4478875100a2234420843f0d62170c08982e51a9b04c44a54d4b878a35163548b9d973a13da6a0c619168d3136280806900ca15e46a0896f12ce35142f4861912b613846264d4580d20194693c5070af131364b185831a4e1ac45e58c4d12a5350603280690af217cc28089671a8235126a4c5831911351e67b85169a8b256c65485831a8713844b14d41814e028c1f784510782243c04484e1085d34fe0448069003e0744238863499b3161c3658cd895df208457782b89a7b0f1427b4d3b86e61bfa69cc7110cc634444b78d37880e2dfa69ac665080e34ce5d886fc9a63006c00f84f29a5f1574388808700ce022406180d112a60bf416582cd0d7a1b9c0fa861717ba091c31a86869a5b33141cf47598eb2020a51fca3f0d5134ae203851a95c32b843544d2996261aa2406c899101a117a280c06500d214042bc4d27911a223c41f8c9a9a1f343c64d4d2581061d6c433877101e9348e26b8d21836a170a68fc88d111e20fc68ec58318bd346e68e888f107e346a68ec88d0d51346e2c38c5e9a3316f446083950d61345e41288b51076317a68acb610b79344e17886ac9a2319d44b94d0f96ba1ac2685c6a912ed34262e18d03908a210a67ac58318f133ce228895a8e731ce4194856118a9332e58986de98bb18ec2ec473980ca01a4372857f0e6f138c2be455d810a243c2c08c5d199633cc68189770aba0bf468687390e1a2c7c6858107107a037439b82cb114e342239cc55d1a0625dc62e850116ad15766798cf500d2019c032895306d61ce44ab8a7f0aba15f239cccf512f60d24681897718ba160458e82a1114e22ac39b8739107a1f0405280a30b7616f426b81b512b6252c29e82ff0262030c4a782e70571343605280a3060215046734d0b814a028c2dd85bd09ae06d44ad894b0a7a0c046734d098662317467a897b1a021b62666cccd0251340e68188a70e6e222c6848bcb12a5342668188a70e6e222c6658c5d0b0232a463c86ad12b6252c29f8c4c9a0f01a4032857c989b0bdc63f894b01f6038c6264d0399ea25ec6798c5d011201a458e89571a061b5436c8639066225cc2718d070c5e13942384d078e1e341662a83289a0733d44bd8c5d1a031b1c2718966963b1b2458e4cff8d922ed267ec0ed0a3133ee0eb8c2299f30e0c3894cf7953e20ea67acccb18ba0224042856d0b6133ce6658089010a16da678c6650df933be355863b147d33b655388a499d722cc674c8b510d9339e071813099cb2eb436c4ce38daa33865d686fc99bf28fc3554cdd967e22aa66dc66519b32db437e4cd78b7a1b6466acb111079334e38e86ba99a3029405180ff199f0bfc0974ccd8a1e1142665c4e118b933260998552998f1c645ab4cc58662330e31c86ea8e7b1cf44214cc186da32f434b4cbf8e321a7434d86390cc631144b94cbd8cc61c4a65dc0a501460b9417b894b01fe14d40974cb9872616f265bc1b5129532d60f38aa0996713a42bc4cb18a761e92657c6fd0e0a1b341b68cad8652255a655c6170d1532a664d8ca796ba1aa2652c0a70146328e210861b0a6e115a650c5370d81327e1808c5f1295327606882ba9937135c2dd4c999172325e447885a992b) (ReplayFast.packedGroup 6 0xe2c38a4c4d89221ba2621c38b0b5a1c52620c0d10f8f0ae43e387e9104613e25fbc1e7151a32d25eec93f012d2cde2b583c308e52ba62e28a228eab22643aa4a8d95d20ada446c3bb08e52176509853d13c1216e2fd8b370bb11efe3528c850a2d15764b787bf12fe1c9c3bc855d1af225ca40dc7210e211efe393897b0d8a1de44bb8d6b12d51c9e4b5885b0aba1de44bb811312de35fc2b6895f0a26029c05186a91a8a1c9c445888d11120f141ea894b0a9222a444788b512b6114422c881b0fc220941fe860509f2146c28b894f0216043c2c6897f0e2e1d2e1b68d848e4f25bc6bf81130ada257c3bc89770d523514445888d11120f5c1ea83cf1152223c45a881b0f7e20fc41284f90e4e163442e897e8e4f030c084890b014a028c04c88cb0a2e14642dd85bd01da02ac2508163024e104c17287fb129e22743a587630e4e018c06a800d03c60d1415182b690bb044c2ae89730cea1c44370855f0c5d216e6bf81130ada257c289877912ee25ac48580990b8a216c2a48109151a1aa44458891111222a443a88b51036217441284f90bf62acc300851b0a2e09fc055858f1a492dae5b58824951b35fc3bc81130ada144c4af897710b615141fe8d450146029c1e28a8d08a52e461b6871696b718fc14e869c951b17cc30f4a6585420ada531c4f710a2177242dc96b10b6257a459c0ed0a35216e2f98513014e028c48780891a8a0f141ea895b08a213bc217484f87060b8a410c8b519e629923bcca6312de213c4b585c50ef235fc0898d950ada157404388cf011201a44108953198e25fc345858d0cca31a467983f912e628e43708b56904325ac2e2895f014a028c4678069104225fc38c8b5b10b633cc2fd885910ba22a443a881b105613e428d80c301a235a242dc4ef07f120862e280a7014616343328c8312b631a41fe8cf308ae0f1427b894f10422e44637484f8ef235fc531896f0a26029c051890f01122a344ad8407109e25fc6c6858d1a8d213e3bc8d9514c6157404380891b421a1c6268bdc90870f54414c43715da13da3bccd9511661c64089855d0e2a0db4531896f16b615b44af89730ef2216442b885b115222d4447881b10da1f74621896b09ee0f54414481d83ae0b223bccd9511661c642ae871506da298c4b78b5b1afe25cc3bc881b103a22a444787df10de310c4b58d391053256c2a1894b17ee0cc4375863918811de60898d9511661c642ae871506da298c4b78b5b1afe15b44af897318b2223c42788290ef2145c203895b0a86252c0da85bd0706210c4ab88450fca2fdc19883330dd6254c31c864b05fa0b244b581d71541316605380a30fc2310c4b585c50bf613dc27c83fd080e0f144ad854308a6252c35c8bf706623162621c8710fc21c6432586eb066235cc35e861d12b6253c26b829f197d1de60898d950ada257c27b83c5022636542ae8d7f14c625bc2b6895f12e622cc38c8b5b1886256c2a1894b036a1de442780a70146327c1fe840d0a2a114c30e896b129e17141eb82f3184a17f408c82030436304c657c63f0bb5327e2ae811314c625bc6ca871916b61c542b6895f0bf6171427c896b070634ba621c8290e321c540338065080e34e428d860312d603b40ff864b0dd60e0c556836297ef06d41d08be585e6253a459cd7f14c63654089856d12be25cc04388cf011201a44bf868b0b1a2fdc37286e10d66310c45c88b317ca223c45a83c514720fcc40e8829107613fc2a185190b7a042c4a54c4394c625bc33281131afe163465785630c5d2fde6bf8d95022615b44af8c9f12a6310c45c88b3111e22d440e883b17ee36344ad4c4394c636544b98089010e1a2c621897f14c625bc33281131b2a35fc2c686e70ac232ba64fcd7f14c625bc6ca81130ada257c4bf858d0cca327c37e87050d9a0db44ab83590ac20ca264fc0a5014622e4459888f116a2074414883b09f214642de8c9f0186042c07681271295368638c871098531b146144d9f8d8a1b526c8c29f0d39213642688a910de30fa679c0a701460ff42038cf29b1f03445f488ae96b7198c332871112fd2a3630e845908ae0f8c2174a6392e615746ca8d8f12e6044c6ca88cf121e298c2af85611b26255c5ad856d00d213bc1fc84f11afe3644289808512fe16343668be50e020db41088a8c97cb029c05188b91166223c45a88291076145c64d83fd17c9364e12286350dce0cb25adc9731b22044c6bf88cf121e364c4bd856d0c96257c2f485eb078a13dc40c88b5104a367c33a897f0b1a145c1fe8b5b0c21367e5ad860e9b27044c03280690da6364a6aec53d1ab9367631d83d50daa366e5c284f69b33223c40e4d978d3e1b526c8cd911b2b01a408980651b27138c2bf4d918c36256c30b896b12e635fc089855d0ada257c1ea84f7103622a441e8d8d1b1f1c6468f4d8d92fe163464d4d8b90a2176251eca3d0bb53626447884e9b0f223c3bc4d7b9af622ea6c2c29f0749360e447881d09f133b6362863b170233b436a4805911e20126c0c1650b7935fe0898d7d89d2258a6bdca850bf535e63908d1e8e73157439c87149aef1a441d24d1f8cea1c42683c5c50c762fc2682c639199b198c318450187aa13fa089c06500d215e42808967014e0294051811312ee13844b1858319521aa468f895b1112252c45a88250a2e14641fe80ed1999))) (q (q (ReplayFast.packedGroup 6 0x24ae19f86c90c76243c59986d6924f01140218614924718bc4518660923f221c0e982da923718c448bc5ef113f074444f491385fe260a487c1e71551243617f898e92070374477c2cd0596099c0fd48cf8a7a231e30d86c091870a8417381e7056d22d629e88a98c3a1b02451c62f04ca18da450c1b505e60e9a44fc26103f1227651c83f108e218ba44dc1e5154122662df88730d3900864758020912f239c44b488f9206223a443c8ff110d22164838884910723ec441488191c6220243fc8db10fd21f6469887c90f723dc43d487591e621d2433c8d710cd212646f8848908b23bc4224097919e025a41cc8cf107120de4668836807f00b401f4035918a00d23edc0230fb5014e016805280a300b4028404d81360132025c09b0095013e04d804e809b00dc026404b806e012a027c037009d025e46380968033006404b4017802e025a00ac015012d00864958020912f249c010488f92860082443c93f004122164a38020910724ec01048819246008243fc91b004121f6489802090f724dc010487592660082433c9170041212648f8020908b24bc0104839921e008241bc90d0041023604680208117022c0104045808a0082021c043004100fe01f8020806b00d401047db91860082047c08f00410106020802080c71f6c031400d8fb600323cbc7db0f2d1dce3ed87728ed31f6c3b440839072020a398c8390e611d3e433874e8e67219c399472d90ce1cb2409c86710251cae443872a8f2b221c3ca476f910e1dba3b2c8870ec91d1e44387468fdb22743f6480f913a203a3d6c89d0f591d8e44e87628fd722643f5476b91321daa3dac88f0f690ede44783b6906722a443e4485915212120b4c8a902d120c645488328f9722a43e54791916a1e423aec8b50eb91fa645a88308f171fa43c5475b8fd21d6a3e7c7e90f9d1dfe3f4877e8f1b21143c6482d908a20da40bc84510590a0e43a828284bf21d412f41cd90ea0732368c89f0da11fb644d86d08fd7225c36847bb91461b423dcc8a10da11a9644286a48f6f220c35247b590fe1a923c8c87b0d491e3e44086a48b9f21242e74485902e12121dbc7eb076d1e363f683b685071ee4141478b8f760a0a12fc7b704bd1e263da825e839b1e440e6475d8f1e07320b4c78902d11d6e3c681688ea71e2c0b440838eba020a3a7c75b0105018e3a980628e9b1d3403147338e9e018a006c73300191cc6398800c8e5b1cb4006472b8e56003242dc5c510b51c8e01487229a5f171469747038d9a1c0a622c719188936560228d949b5718646d54a99808a2a6207bc03901ed035e01380d683df00a40f741eb805207aa0f6c02903d903e601c80f881eb00e407a420980760822105c03b0415104601e8410882b00f420a4413807a104a1edc02b07b50f6601583d887bb00ac1ee404d804a0132025c0250095013e012804e81ab009c06a4e1f8d8a291270ec6c50dfd386e30e8ca099a314ec6684bd380662f4a5e8c03317a1137605384dc885f01142174429808a10a2216c045085910ae022842a87ef00cc1fb4053807e014a26fc0a709bd136e05384da81d300bc07440e7805e039a075c02f01d506e605281b880a300fc02841bb814a06ea54ac0451529041e020810687e700cc1f941fd806207f20dbc0a5036d0856021821487f300cc1fc43f580660fd21fdc03307f507ee01881fa83f300c40fc488d891222321b3c03306cd1c8e2e285cb0b9a00340f6872311321e4a70cc1b505d20e8270bc17d0afe385603a836a9c27109c30a4e1188da18ba707c46d0cee18ba706c46d098d229e45386ac9c1707fc1fe86109c1318a42f54e0795f230a23e0c88f0f8138162cb89f09c07193431784890bd1229e453888a9c0305c41944dff833e0ca26feca490dd537ee11e83268eab1d540414df988ca18ba6fbc265049137d626485c09be706a42e14df184b60ada6f7c3510db137b62c987008ea3018c41c87509bd7165c28b4de98c7217ba439c87310ea21026f3c8070879379658888269b83370434a4de38d8a1b5a6f0c5c513e5232646480829813302400647f590721fd23f9c8870fe5373e0eb8dce8fe322743f84ddf83a60c9a6eec249064d376e33183fd0c1937666148ceb0d2d375e36386d4914f22a445386d69bab150c3604dd38cea1c5a412c8250d513746143832e9b9f18e42f84dcd848a0c9a6e2c3c507fa37126e5c1a90b81372656f86a89b8f0f146e2c4c908a133a631d8dc290af33a442b4825911222d441285189b871a5c6e0c6d71b7f2c444374dbd87da17a26ddc32f064e05bc52e4db98c721a7232dc64b0c61196632c80750cb51fe644c87f89b6f27d46dac67513ed36ce2ed85df0b8e0f626d8c21105c536be03980710cb936b62b685bd0b0626ea6d5c41f0c212d065a088249b531aa462d851c9b4f22ac41f8d810db136962d087009af71a843518d7b0dfd368e14f8373073d314e193832d0702314a6cac38115292c0e3508b029b1b15d42b980769b0b162c2e08d798942145a6b9c07300ea0d8a6a3c2ff01fe35cc09784471a8e1afa6b9c173036e35a60cc82dc9a8f14bc16e82df0e1a1f4269cc1a5071934be3558adf0c01331e16682c902f2039a65fc33913a92a6e54d80330bd92f8e2e28be290fb21f43524c9f886616ea5b1c04316c532161c4871298df272c53c89c898b3) (ReplayFast.packedGroup 6 0x1fa42a9854f027a11e4754cea90b9a39d2754ca190cea286a747c3b3094213e427b80cb086611fc7474e699cd226844db89fb054236843528db78b8a36da734ce69141226e46d082a11d3e20643c885c51cc93a7e27c84f701a20f544c58e5d13bd39a673489a5137628541508e9b9b421a942e28a0f1d3319d45084e699cd2236448c89c51b423aa474c8aeb106220cc27c84f70aa6153c15382a907aa0f5c1e781370e4a3a6c3b085171a2e035274cc91911b2209c41e85170a3216ec2de84a11d3e206457b87e90aa6153c09e83b108f23a643db4ea98b8a26fc33a89c09d3f13e427b810b07aa260c4da854312261afa734c6a70542399c4d78da11cfa1edc57b8e689cfb17144d48675135539a627c84f701a20f544c0899f1cbb150c5684e559c9639f47498e551cd21c0445c88b71b322ebc59e8e9f1d523aac28b85191d4e268472e89f89d4f20c458584f90a9e13dc05583b108f60f547534eab940e39744d14ea9943a39744d34ea7807a3a6a752c2a110653a7e4d28a131cbb39743564e7d9c96272c4ed88dd123a27444d989cf139a393c3808e9f11722bac4188baf18de13dc27c85530a9e10c41e780d301963a8a72ace4b1d2639544fe89f313422ca44db4e559d26392c72a8a011416268c4dc870103ce39f445b4e559d26395450b8a0d1d23269459489ba9cab39544788931137a28841508701117222dc45e8d99175e1ed44188d0309ee13e428b83b30a9e16ec23d843301963a4272ace55138e236448c8701117222dc6cc8baf106213dc27c85170a32153c1ea83d7079e02ac74d4e558d4e39543808e671361395615088b9116e36645d787b510622c2c28b854f094e3a025dfce550e2a392c5df89cb13b6237448e895513a226cc4e789cd1c9e3a7c575883118de13dc27c85530a9e10c41e780d301963a8c40b8a9f117a20ec38086fd0b7a061c25582811cc604fa751c5170a323a540c58833027e0a8c750c72b0f093a7e4e78e4f12aa2474413883d116e145c28c85bb0b7a1c0437e84a1030a0a0439a874f0ffe1e1c7508553106a36643328e9e9d430614058815d027d3a7e4e58c6f09ee10c41e784129d3b0bfc35e4bbf9d26392c5df89c7136e26f446c891912a226ec4dc8e8b15d620c427b85530a9e0f541eb83cf027604f474d8517102e22f438086fd06f20c3c2558a41106617246044e9b894e3a544198e99854e39d274bc81108bd3a562e285c91d053a4e36686cf142d2efe7258bbf13fa27cc59489a0977f0a847258bbf11e224c44b48a21140228347458aeb106220cc27b84f90aa6153c1d780d1019604ec23d8e8d0a2e39fc748c4a71d1f0f6c3f787f90e4a17342094e8d902e22f47284e7f8a2e146425384330b7620ec571870106f2349273dc76f0eb12efe1508e4b1cf639fc4d8894d11aa24547458aeb106613dc2e283d50baa26a44cf8e790c362efa745c8b71ca139fe72586a71cce39fa744c6390dd1399e7428827107a145c28c85bb08720b9c05084a1007a079c74385c70b923a0440c88230fd22bfc2a9854f14ca04dc09e84791ccd3a062e485c70b8a00f427b84f907aa032c7404e8785421a963528aff11853a165a688c29d0700f42538e81882600343ff4e7f9652282a73ec92912c223a41508aeb106639e427b85c505ca0f5450189df0c361af273dce4b142e2ca44d24e7985422bac5a68833057629942e385c901a6032c19d87250e9239de1eb84f69ceb117c39588109ce717144194b9585420bbc0f386ad172a3514445888911260f5c1e78aeb169a20cc54f8d0309f20adc2e485170b76034c065833b007a02845274e558e2a3952738c583139939be4dd8583137139b64f8858313dd39ae2e285831ccb281433a8a029cab392c7348e4f1caa26b450e89c31652275a72ace691c9e392c72a89cb123a25544d989cf139a1aa466c888b1112224c5758831153e2b8c68184f90aa6153c28c87010b76034c0658e649cab39a47278e4b1ca939a67258a33144224144a2897d1362276c4fe8a17138e079c35486cf05de0a844458d4515d62d34418883307ae0f3c27c82b70aa61724056815f1ccf0cec5274b2986e62ca44614e65831604fc24f82811cc72cc45204e61922a23544a6870106f60de43548e5f9116224c57588311066340c27c85530a9e171c2e485bb015a127c5214e5d85de26ec3548cd9111622244498aeb10622a7c5718d030aa61c0409d8379136e24644a889bb1372145c27c85bd0aa614642578163015a042c72dca410ec6035272cc80f08bd395672a8e5785ea0bac4cd4e558d5a394e4448ae31ca30dcc38048c38666230a727c6cd0d96273a725ce4b1c9b161c2c689fe9c97282c2c18a169c9308dc3194e478b5616b400c4e45896e130422b4e4386720e7a720c2451b7538fe26a84cf14b138f60cf81549c770be4024822a9c730fc42f74e3785160a3c0ea4e35841e1852719c095097a18dc45182469c631b244ea4e2f896e1372716c6c7142138ae4d58993036a0bcc1d04e2989ae012421e4e27898a1a2c712c0910b6d16ce018802f059916be2d980930b5d388e047808b0b6d388636486c513b5251e0d181069287028c029493f8c76286a49dcc5f130924de36a89338d8e1b244e743e587760f9449149038036240a497c6c919fe1b5431d89bc888b183c30a84450c49)) (q (ReplayFast.packedGroup 6 0x340c75347af8c2e27d476b896d126a326c41f883d1b322ebc41884f909ee154c2a780d1019604ec73f45cf8d4a392c74985cf0f5e27145048a351dce1aec2a083730666265c775c8c11c323ba639f88be9dcf185c30e8a271dcb34d44f547af9c961ebc505897f120e3b8c517864b0bd61ba437582671b193b8e30b861d1dc328a464489ec9dbf2a7c41d8c9a8f5f392c74987af13720dcc46088b9117a2ebc68185171db61aec2a08edd98be260a76dc6170c3a26fc20389b49db30a7c173839e9daf185c30e89e48f5f392c74987af1346394476ac8bf0e7e3b4e1b98ed185ce3b3e1998e9e8f5f0a8427a8e930f5e26941b982e706662304766c8b9116e22fc3e087cb0e7e3b2e15c83171c320e840ae80ad0306050406b8ec98eca1e123d7c2a10f5e235448a83730666230445c88b7117e2ebc3da87cb0e7e145c28c8315062e38641d981cb027604f464f4ec790663b0645b86fc8f5f0a8427a837305ce0ccc46088b9116e22fc3e08baf0f6a1f2c39f8a650572145c28c83171c3200a40ec80ab007a0ecc09b87ae9d7f130c2144e6b8c2e18322e7c6a51c963a4c2e789c5146226bc6d68a348b9f3a4c2e789c713863afc4dc45cf8ba2392c74982a11cd628cc48289451362282c17786ad111622245a68833153e145c28c83b306662fec15c81d703b202ac3988a2f0b9e192c20385ef07de27b275bc9ed053e307a735ce4b1d2639ac4d68b6d1ca13a2e29f844e9cd7392c7498bc111722cf47358ec5142539ae45f873f1d161f2c5a682a109ea0dcc17383331c320ae418b831514ca0e7c09b813d0382078c14987ab81ae1eac3b04e5381c214425e0ce931ca124ee4198bc08d4b392c2d78e93060a24ec35289bd1442394c50e8e51117e1cfc1b983331c32263c2a0890d0d7d394e4d38dad9ca63b12352c5af060a24ec7258e930d4a39ac7258e931d6e392c7498ec1138e266c46c891912a2270c4dd8dad0d5233644458889106220cc54f8ae3054e0aa428b85190e0212bc0c88379061e1d642ab83b10e553b1617786ac9d83392c7498ec1146626c4761c8c30f622f2a760cb29135a3afe72b86ad06e62c9659288888d4b392c74986a51d6f282c4d18b2913713a4608585bc8d4b3a4c3528e91142d1ebe06b872d0ecd1a9674986a50f5e39ae4e28e6b135d1ebe1b687af138e266c46c8919118236b445c88b7117a2ebc3da88311a06145c15382a91d6e1cac408854f0b76129c23cc47908bd3ade20683ff137e31bc4da47af86da0a843d7879110661ef445b8701118626c23d7c7af1d6e26c23d7c5c90b8e0a841b68b29120a251446182e706661ef45a687c90fbe0c5c18a839f027a0a4c14c872b0f5e08ca75ec54115a11a9674986a5138e0dcc46088b9117a2ebc681851901da0b7462f89129d7303b416e4dad92a224644a988d911b61a8c2e385c906e6230445c88b7117622f45d787cb1062354c68185171d7236b46c6854f0b76154c0d9824d08f23aee09e8a4e9d73254448c88d90dda1ba41988639062e0c5409d813d187e1cac257827b0eb11a9674982a10d4a26c475b88331d153ade48a88d5054213d42e385c906e60ccc46088b9116e22fc3e087cb0e7e0c5c70c8137027a260439285410ec21afc06b82e505711a9635288c305ce3ad61998eb3969a1f7c74fc29f073d327e604876d01e91a961508e93193e1a92742c7650e9939ae5948a34993f3a1464f4e5589ae10f264fc5c90b8e1a9c7498827107a145c28c803d087206445ca85bb0942230c1b787bd14821fa460480b10aa531be29e8bbf8c361aea5cac0a1013a170249dcbbf06da39545ca89cb11ba24744aa899d13a226cc4e789cd13b2079c2c1893b13ae0bbc3568d4517da222c448888911260f541eb83cf16922bac58d8a9f1a0613e428b85bb01a6032c2508e810bb631bc581825d0e9a1d1c3fe872b009a104c101822698df20c42a98ea30a9d24ee4e5893b15d631bc27c80d11cba261249dcda11cce273c4e685831396079c413883d0a2e24ec17f86bf0a86272464f8a6290271e1c409845e9ccf17144e9867513a92e565ca8e6d1cde3a6c7358e670d9e269450981e71d69399e7378ea90b06281c4d188e912c224a47334e6b9cd61b3c50a8eb314213a6e5008583141939ae73782a11d3628244ff8da11cd61e4440c8e9e9d370a842c189a51d3628525cacb950d9e28344d289bb142a28440f38eb314263ad6177833316053ace6d08e69852219ec1c5896792ce006400a801710892e567348b9513e6287447889a7126226f45008eaf85de0a84356888b1112224c5758833153e3aae68185171d4f3a3c2dd4b95972a26844db89f905420bbc356888b106636dc3884b95972a281c4d188e912c224a473389b8972b2e544e189bb0d52222c4448aeb153e145c7538518972b2e54754c8ed125a25944d28a131ccf079c17786ad1cf2222a5cac2a1172a26b47338e7d8f2222245e54e67972a39f43884b95972a399a734ce6913e6287c4788931137a28045068da105423aac5758831106613e427b854f076a032c23d8eaf0a2e2a7c41d85bb093e3aa2758c3db001a1fda757c4f708f613e406583b5126223c42538ea89d570a84413883d0a2e16ec2508eab0f221edc40c882d09ee153c1d5843308fe3ab61ed880d0fdd3aae2dd84a1126223c41d98e8f1032) (ReplayFast.packedGroup 6 0x15347a74f5589d228127a9c61d0d752fe63e08bf89ea334ec22e8373117e1cfc7674f4f917222dc3e588bf0e7e3d227a6c543177d3d2e29b84589e931f0419e82a106e60ccc1cf8a6505720c5c18a8293053207640658ad888bb11742c68f2b89d2268a242c0d11c322d5415c445d922a23544a682a108ba0dcc1998701117222dc45f8baf0f961cfc18b83151c3209ec4c0827105ca3d2c35f853b13461ed428b8519039612bc1d98f2a84e322fc39f88b70f9622e43e0833306e6245446a894d0a9a29947a0848504e1117637e88b9175e22dc3e5845d06f63d247a5c2e505420ccc17483171302062c35f853b0a32268a7a4c45d06f61bf47a3c8bf0e7e3d0619981ad0741117637e88bb1aa622dc3e588d7129e0a847a0824d06762984374845d0c72093c34b448586760a84128845d86e60c52138c8b90f820cf445b87cb05420dcc1998271062e0c5453282b9015a07040a087850f0e1e54395873303da0f3c22e863d09aa12127a0c6fd117a340c7a08f45836616f27a0cf410dfa15347a282e5117a340c45b87cb11721f0446a894d05420dcc19982e9062e0af44c080ad02821afc3c385430e663c4c4cf4f459e821bf445c8d99056613e27a0c6fd11721f0446b894f067a3d0453283310dda1bac2b88a4913550cf6150833d1e87034c15c4f41916e1f2c45c87c1122a2534150854d06e60ccc13882b9062e0c540408f3f8196070456c4271917e1cfc45b87cb11721f04150837306660c5c18a82b9073e02b40a082711cc5173e12f85cf0d9a36b279ec019002a010a79dc2b902be0c5a79cc04904513c3e2f685e9039e3c3a79bcb310f5a08cc18d80ad02813cd632785ee9e63012421f4f258c7a135434a4f2383ce171465a86711e453c0e3568ef7911622545a687cb0e7e057615083730666057277ac1e71d9b2a1c5324ecb83ce177a2e7c5cf04bd398617f89969cbf22fc39f88b70f9622e43e082a106e60ccc76545cf8b9e36b627189fc8b9f138c4d085cf0b1a13a44f7475784f61d5a0aec2b9062e0e7c70c83a1015a057414980d70eca1d622e7c2a10a9a0dcc19982e71d9a1c0212fce931e06173c4e389b71336236448c8951138a26ec12f89c31b5a26f435489bb0b0e22245718e609b5b161c354888b111220c457185530e0204ec1bc830f1cbd097e4db89bb0b0e097c4de8ef5117a340c2de8dad1e4a1af277ac9bb0b0e398677b86fc9b5b1874188cc9b1369097e2c38951123223646d68e5105520a9c45c88b71176366441884f70aa60f3c1eb8311026e0c2c392874903ca18fc14d825e9b5b161c48c88d91ca22f0645c88b7117a36643da88311a0613dc2e385c90aa6153c2dd83d7027a127c73a45cf9e06173c7498bc1120a25144be89b1146a27f46d68a3305de1ab44458aeb169a13dc7308a211d5229941988ab7145d3aa61e281d70bde39e63258a2e9cc3079c73c4dad93fa26c41508f271e6226625e0c2a11e06173c7498e6117820bbc6d685870b2616444f888ed125a259450a8ea9141a1ab4445888915d62d345718ef50eb220cc27b84f9075e032c39581c517f53cce1778f0b85423c2a754c6a71d5136b66d68e6097830a8476a8bc10b0e27c45098f27131a3cc61768f2f81a22fd44118aff1e5b0ccc15c4ef586f23bd437f4f2b948202c46044af381a22bcc5fa4f2989ae3aba779cc9b13b9398615089af134226942c38f29135a2db437e86631cc2269c77989aa9cc3161c7304f29934a161c1b983330e0222fc39f8e1913023c9e29d8ad09e4b06d44894ae586e60bd45724f238bba29042418a569e43395c3554f1f8a661aea78ec96d126a296278dc8a105fe266278cc5c50f213c5e102820314853c560eb8bfa9e2713442dd4f118bda17a4787c26903f13c3607f82dc9e170cec784c1e3056d3c1e1158229037e082a782c7f90fdd3c0e27085ce9e030a7c45046a58c961a946c686e89dff135c45d8efd9aa63abe14f869a8f5f135c4f346a58cae1bac13382630bde18c431a83e9097e2f522e7ce931c961a942e885cf0f5e27ec4e289411202282451a82a11d573944753c8b9117a36645d78eab0f691ebe2e88e4b1d261ebc7538a33120a25144d88a0b13fa3abc4e34ea78f5e392c7498ea7140e268c6d689b89d4f3a4c72587af1d4d3bee5cf84f69df3340c2dd4ea79d4e270c4dd8cd91def27043318ef29deb198c7798a109d4f0a842e88e51117222f46cc8baf167a1ed468185170a321aa401e84391d4e27e2779c64b190f18bc37486eb15163bc23d7ce4b0f5e282c7718ef3145d1ebe7258e930f5e321c7798a04990f185c30e8a0313be2d963328b6519351ebe7258e930f5e3bcc64389c09d1b0f6c06a87690fed38ae1e281d70bd9321e7798e4b1d26321c74689e70d76150c1b9833311823ba47154ef38c961ba437585e9092a3bc60be85789d1b101c7468516990f392c7498e8d0ba2321c35e82e505421a9c28b8519007a0ff421c8e6b0cc61bf445c88bf0f821ed439f83b306e60ccc1d08a65057238640d681c50156327a777c72d0ee1321e47a8e51190e2ec273fc6bd05fe151a643c03d054227d473f8e508f5f18743d78edb190e26d23d7c61d0c2e1ebc4f08eed9a6a283a773cab10df91ebe150861d0d4e17443d78e8d0a2e146421c803d080e277433286fd1cff22e445e8d990f6a)))) (q (q (q (ReplayFast.packedGroup 6 0x28ca397c72f1f2236b27d5c18b016205027d4cebd13313e9e66e8cfe9f4b06440c381189f4706542c58a4084f309e41194fa183c63c2c12b8bbd04553e7e54382b89f231cbc10d83731f22138c4d04f9d8a821afa7cdc01710cd3e6640384369f230c1471082e71f213e5e00b88869f231534150833f1e763e4467f4f9589c225827c9c4e112513cee150833f1e753e4645588a50f821f245718a651e160ae418b83150dfe1c040ec80ad04f6164c56c4f3b9bde22ac45287c10f923cea3abc5910b260a8419f8cff115622943e087c915c60ae418b83150dfe03143ab4e859d0a035a7c7c88b1f1b2c4467f4f8b915e3e2668185bc9f0f1dac07a4f858b1a3e0e27089a29f0302ac28c4b8d804e00945c64f7f81fe04b279bcf3714813df621f89589ef7299478581d9149d3de605885188e5f086c39789b1121f0b9c67f88ab167a1f046cc897d128a2414150833f060a38843568a65067a3c2c15c890f1466075c0ec80cb144213dc3da83c5075e17b4392861d0e923db61e889ec8e5f086c1828e2106e633fc4528ae30e0216442c986ff067e0a843e4831504f60c5c4558d990a9a29bc397894d122a1d3c3c381411db7034c27c472f85ce1c042c986ff04f61f042a68a651e1634b40ec872e9a5b0a8419e82b901960502361c5430c361b0a596c59f16591d7e257851684bf16443af421b84be086c4e38d2d09c626da696c9c50d9a266c7b689c306e63b6c4de8d2d05ca0bcc4c18f270d7e26e42a188c1136a22e47b4c3d51dbb366427b4d2d8d9a3da438088bd1a0634b44dc8f271db934b63668f690e0222e445d8d53117e1cfc45e8d03175e1e8c4a8891911b2145c1fe8d2d1ef2079414f866d073e0e9419b81ad1c7e16ea7bcc663053e19941118bb7137d3dde1eb8a589a5b0a7c6968c3e9eeb19944df4f73819e046a76dc6cd12a6236c7b783311db63da438088bf1ee31cfc74f4f698b1a3da276dc2f313063a7479389b90b1a230476d8bb09edf1bb4375865714c13db636683730d5222247b5cae311823da627489b89ecf06d44c14f538eaa290457e84f707ae0f3c3a480c918110f2e3aa8a4115fa033c0638749079630222e7c5c90b8e302218ec58d0a31086e150825f0b9e086c4d78a35063a265c17683730bed3d263aa87590e560f2c3a4440983a6091a18ec9af05ce1b344d7854d063a28c41b98f271412230445c88b7117e1f2c39f8f411e910c76366897912821ab44458b4d06e609c618e8bfa8437173c150825f04361b344d88a2f04e2266417680d1081232563e28af717e9102615c82bb0662079c55b8a2084e31b3451789b10d3e09c451982e7120e25fc199810912fa251448282a1060a10242188543177e28a464a8a2103ce230c5fb87c30f8a18e453d8b1b15ee1ba42ee8a6107ae0f3c12684f91ddf034c06587490e9a1c94771c747040601341134c95956e192c30e86e90bd6099c5304409920e25fc27a89ed192a288455b864b1ae61ba4530826304ce29441f985ee84e31b3451789b105de1ab44458b4d11862fec51081d70c96352c2f7421b84e226c417382a1043610244cc85f786661212204c21b136210242fb8a329d53150c7a945f79e4e282c19982ff0d7a1afc2a189ed0bee079c510861714520a7c26b8407073e1f844028ea9086d086e150821b1e5e266210dc9b1081228cc7778a0b12fa251448282a106660dbc1b882ff0d7e1af42a189ed0bee079c0ec8a211dc6185c2c58a2909ae1d64203821b0b961cac06587c6843720cc4018859087a086c30045f786660a8453287c30f7a1f146a98b1b0f222bdc2fb8a79144117de30b8a29053e135c11185f70d353bbe15083331e4e266406882b908bb2d343ef8f00881325f44a289050542153417786ad111622545758b4d0f961cfc19e8f0b06662fec15c81d9019611742048f4102820c5a204c2ef0d5a222c5a682a112fa25144828333057203440658bfb03b23c2c19e8889153e0dbc1b884e91eb6282c2c585190a2e03d42048eee88bb1e143c3872b07961cca138c45d04e23d9c72b89ac9ecf0b9c1384f6588da18da7b1c09b013e08aa7b0c27704fe088a7adc6ad11162bac7ad431d8d5a222457187010b22164c37f888b169a0cf43e58aeb03b200a41508f3f063a13dc1d78832863b1cb439587870eb2050413d831c9ebf1d543a483d709fd3d6e3aa87590e920f2c3958f3f81962bf21e5c3cb09ed2fe659e87cc84e30ccc22e82711e7e16345fc8f5b14c92fe62a6845d04e23cfc2c9858d06e62fe437f81e31ebe3d6e57f88951eb53d7e0ec833306e60a842a6833d0572032c7ae87cd062e0c540a0827b0e5d3d7659e8f5b8d5a3d662748a069eaf0f142f74f3f8a9a2fe4728475f8ebe16ea5fcc8b90f823c2c19e82a1117e1cfc45b87cb06e60ccc7a0839f062e0c5453282b905263cfa138c2a10a9a253448a89ad06e60ccc13886ad0dfe1c0444585930b222d343e5833d05720c5c18a80cb0ead117622e82e717f13d4641e8c9a9d67252c668896297f311747a88eb31eae1bec5fc87e11d9d3d5e22e8eb317f222e47284f5587aa177a7a7c537177d3ace7a381e71ca216342c98eb31e9e192c7aa4eb38dd60cc437d8eb30dd60cc40f181d90542153419e82b901960a7c336839f0fbe1f2c18b8ad906293d3e2748a009e8f3d3c1bd8f469e9f) (ReplayFast.packedGroup 6 0x2a7c57b87df11420e9c78d839f133206a40d9818906de2f044a189ed1f7e307c505858b1f461d643b78fcb13fa29bc27b80f507a2146c52b84351f410ffe4d882e7066629940ec81d705420ae40618f0b1b963f2c4fe833d1f9a032c4cc83ff0fc220147cc8a2f0c9617ac35a861d128603fc29d812c9f33282c517864b0bd617bc30e8617078a27b46a88a2887ff26c414f897d128a24141d3839f00a606242dc836f0a8614ec4f68a0b0b163e8c7a48a571812207c1e883ff1f31372e4d8829f05ce0ccc6e58a2103ce230c3e18b4d16361f7c1118f1b073e35960ff8d649f871d1c3a64dcb93620a7c17383331b961f0c3de8b4d1aa62a7c3ef88a1074e3c6c4cc81a91782250c4f684d70d36198c7df8a0b0a2e0ff42038e6b1451372e4d882e7066629940eb82a10572030c7e189fd1f9a266414f8a2f0c9617ac35986b50c3a014c4a189ed0fca04c426b8d031b95014e4d8897f11420e9c78d8999035204c45e080529f8726c414f82e706663f7c3de8b4d153e1f7c45083a71e3626640d4854117821b044a189ed0c2e04bc51480ed01fe3f0c5054fdf93620b9c1998a6503ae39e47ef4fe5874e3f8e39f88469fc31cfc4504fdf89c2282c2f585ef0c3a185c1e289ed1452135c7eec4070a2e3f6e79584369fb316ec0c485c29faf135424186949eaf075c7ab4fd587fe145a07bc0ab01ed3f4e2e28a289f5b138c50b4bc18a8622a256cc6410d290016366800515b233fc4528ae306e63eb44608bc09fa3349c3064fcf8bd617bc30e83f29f9b0bb45f34b3396660ae27e5c4e11f93138c7254fc78536190c34b4fc5813e1a6a7e1c4070a393e165d7851e9f0733fc66a85ba9e6f028471f4f2b953e2002739c6170d81062e28e882b100e3952002cad9135e00144d0818b0b0e16345e0cf2b134908ce174823283170ccc1b9891511aa1b341508701116e1f2c4188315045a062c4d2854f08b626ac31a864b1782269a0c5c6cd06e61c0445f873f1f660a8419988b70f960c5418b88b9122a23540c58f2a969f04b40978173036d062e5d782a10a2e3de428c87b50766062c0e58c9e800b2b647c28ad9000a0dcc36682a10e0222e445b88bd117e2ebc681873f1f6626042a082ff1ce6250c4cf84d7169e3e0a739c54105fe231c45489a91ce6269a76ac61b16412b6636682a115b20dcc19982e7053e0e7c3f087df0fba1f043e58ae30572299478583170e021bfc59a815f03b2063c2c3866d125a259479b4ad99daa2b627e0c7fb08213efe07f853b025d231e2a188c6999f03fc29d8cce9f7b150c30d8fbb85fe1b027dbc3b308252b662a686cd054239442c9837306660b9c14f86ff073e19b43f087df0f821f2c78582b914ca0c5c18a80ad02be076456c4e518d9a39427d7c4d70d352d3e28c85c101da2d3a38dc4b509b5020656a8a1e800b086c00286d30e3500160028b6d135a0b9c0404e5f8bde2ca644f863484e3227c2f54081810200145b689f9146226b445b8831117236643668e5f04e2284c2a7845b165228ac50e864b0c6a227c7a3cd3d0bdd397e002808116da26b44fc86cd1e8d1eae26a85ba82bb135c7984081800a397c7d789ad14263edc17386cd12ea24f427a88bf0e7e22dc3e588b90f820a84785837306663d040ae8317062a299415c8081026e04f40ec87aa9f731c7c10d4fb7917e1cfc7d94fb589aa1a6a7d9c3731f630ccc70c4faf96da001272fc00516da13d42a689ad0d9a0b9c72f4c15866230527d4c1370aa5001636680051ca13e56209851e9f2703d428f4f5d9062155a7acc04908753cb610986149e07083416d4ef78c1a2862696c4af086d001600285871a5a138c5094e55807a00dc72a89209a5b00142c68f851f2a16347c982ef1d8a16442c984f50d9a3bda5aec6191641001636680051ca209c62c3892d12ca26944f88a1306e609c2555c64b0ddd24de199831684e30bbc762888b169a1b34138472f85e2344c068888b169a3cb22fbc64b0bdd08ce15085f6843b087430140058d9a00144d689a11ca2245446a894d0d9a0a842c9859106e61bfc72b83331e7e1ab44458aeb169a1f2c5fd833d062a0704128827b1e9100163668e510d9a164c2c8800512ba24944fc82ef1e0500161b98005014202744ba85c316ba3b12002c0050b1a0b9c7ae40058b1a00143978f58800b1f843e685910b26153436682a106660b9c1cf8315062e0a4c14c8005127a290459881411a5a2bc453740058a9a3cfc0a0878715561d3c00282328e5f0bbc35687b10679086e397821b060a388449b89c69ed70dec1bc8a40985b191c44d493792a223641828f6b1376161c61688b9116e22f458888311a0624dc36c85530a9e097423e83430616018c3da8815076a117c24f85ba985b30b44dd490f921e22da7b5c373163a3dac4524f8f92a6005400c801710fd36b6445890f96222c723abcf170bf91cbe10d872f0eae26c448789fd1b5a26c448789fd19fe22bc68188ab167a1ab45198f8f1d7a317c4cc4f8f89c2392a3abc72f060a086c7108f8f05ce1d5a7c7c9a506e63eb23abc72f060a086c71083731f5a3e3c356875714253cee57f88b119fd1d5e7d68965125a3cec7d7898d0eae3ea27d7cfad19fe229457188c11e4e27fa7d6c5871f5333fc5d687009f2319944fa490988be20540318909001936b617782ed1f52)) (q (ReplayFast.packedGroup 6 0x1f7c866cb111769432e1438630a193090c1c2832ea18f0d241cf50c584920cb27a1c3471e85430e3568b39074143062cf84030a2d42fe1a48c40a17b0a2c1974f7d8c761b7a39bc06b00de1cdc7be50bb8fde1d0c02680d107b142e6056813e9f330d3c7cc4c5b98b6146a85bc5870d961c042a990b586da42ce09983288fa71ccc3e950b198e60ca27dfc6c91f7d406e068901aa15f16cc46d50ad86da42ae2c087169e830dc47a0508781da03fc84347b185e21ec23c1c66b0f0542a61d28165073d429e23f84f6a14b428c1d0816309f1428e0b384f8a143224c68188911aa61a6c1cb85c2a13f19ac2c886fca13b198c3824d338b3e34ca84dc583193542663408096a12f0cfc4535053806600c4829509583d20d1415b5093848618c269dc6cd1a75424658886d50ba72bac41985d309ed423e3568886a11b1b145da508b884223da844c1e7186b30d435550878a3223aa842c1b507421f8459e8c8ca1072aec3f250818b8e17243924af183ce0f5457882baa0ff0a7c111507d853e41ee36286651b8541e64379077962241d61a486de9eff00bc0168f7ea0e7079c14f902b0fc20e7a838c131025a41be0cb81b6a0db00cc016806f20d7115438d8458a0d30f54833c1e714c5419604b867d11f5418e30786150c3610a2830c38b012d417e4578d031a41417666a86dea0b7340c62f50598b021c5282bca6f03d20784069905587ae0f3c52750538c7218ec2f788f2a0a31e44452504f8c9e193403b504d8602412e07182caa0930cc41674c498a36312430050478782411625a842ea08710342078a42a0830d7c1b08076954b1bac374835f06c22a92561c6eb0dd217ac0be8ac2a07f0344577caef09f540f61dc842ea07721642fe50398652098c19750378d2a40d656d86aaa0670ca419682891bed40c61a482e703ce40aa817cb4910dd40b61a681af074d40ae6c487c12053176c812c6a3056d3fc67f885d8a047172415187b4949b07845265021869e191c36b4ced8b920a8c419485799da1b1431d902110ad407e17e82daa03b00f480e48578d8a199480f86fd095a408c01e86ff10ae06542e2863b1f8a1cd43ff9025204f176453d88ad0da9409625683ab0b1a104280fc6c50c76407c45b50238cca18ec61086c50c764086437901f96221b5280eca57202d215e332863b04fa09d45bb88570d2d406e19f87c6a03316ac33f8716a02f12b480ac1951481404e06282a50571404600b80190081403e2cd8acc9deb0bbc77a4f7d805e00cc2884d138142026c7be47b181a2344c3d882b89a6719ac2018d32a01b34a436b500b81da313a804c77f105d401e31d869ca00b172c3da5003914a1fa42a747cf8f9e22c2800c13d026e035a7ffcaf70f6d3ff614b839e97cf0ba45f34ffb84d60d8a7fcc62f1fef0efc25d842895e32bc427d4ff58dfa3fce3328a2297f30c545fc86aa991f0f146474ff194f61e3a7e2c0a11f890de636683791fdf19b437f4b198caa2c627f6cf6303ce25a27f5c64b006200cc2f74fe9807a00e428d4fe78eaa3f7e3a1804c94ab29543a44cb787ae18f4765413591862832029c053138e04d465b890f86e61b3448787009f7f0d041a1c3430e923ee632086d486870d0c36c43dd87ba1fcc3a6434186823e6632186d69e172ebc6cc8519021613e271fc27704fe08a209ac053138e27147dc8135196f161c2c68f988433260c4898bc0826b266c14f83730d9a254448c8701117222dc45d88bd117e2ebc3e58d531a061cfc7d089831e160b9409a843109ae250c60f869b0c72198c336866b138218c411685bf035206b41cc8fbf0eb20c544dc876f055203d428c413585ca0dcc14f86cd0e0222fc39f8fa1130622ec6a988b70f9622e464b8d8912a2246446c89b5118e2f044df89bd0cca3c6c65b85c51e4a2ddc61f869b043218fc56a83ab026a06b41d183370e921c9415487b4826b133c1028e3f1e2e0cdc09a82a9062d3c2e1b986cd0e0222fc39f88bb1aa6266c14f8951123223641cf83a5066e0cd40d68f0b09ae307c34d86390cc619b4332866b138226fc520863114ae227c31e89bd1f9b185c2f54f0b86e61b3438088bf0e7e266c14f83a5035a0e7c19a83371f42260c45d8d5311721e8c4a8891911b226d4785869b09aa38fc52b8745009a08a410289bf1226231a785c95112322364336866b1e16290479b89bd14ae18f434e4fa185e606d41d24f99937213a44dd4f6d8c7e1a5a1e5c1db07953c6e2e682030bf93c2e3318665138226fc6e5c64b0c3209c4318421b877612241fa4053800a26c410d82e71362014c4958a2080a73cec02943ff836a2f3a029c9b107fe28cc02989fd19fe22ac19f89b11552075c1828e211b320a8415c80cb067a25f44a2890509ee1ed41e283af0bda3dec30e8f6c80a73f2c4d883ff14662aa40eb833f05420ae46e589ed1e16014c2a08999036a13467c58cfe80a7030c19f89b112fa25144828cff1f0622bc45884d1099a340c39f8f450b7a014c52b81ad052629026e5c61d07de17b21ffc2ef1f4d086e00289b112fa2514482821b146a3ee419982e7053e372c1ff8a2103ce230c3e18b4d1aa62c6c3ef822b044622841d38f1b073e011c13e8999035206cc2dc8fbf0d3a282c31e863f14ae3e8a1ffcdcb13620a7c173833312fa251448283ff0f861ef43e28b4d1aa6) (ReplayFast.packedGroup 6 0x4c008800f0242221c2ac886722061ac44488d53112a1cfc4448a9f0b66241c84588eb00da0ff428d8bb901da23dc16e841f20c101b60098011001e0a7c019802d00de114c264869d1d5e18e4331888309b601b40088095096e12cc38b86330706091a845c0130022003c14f8033005a01bc845845308aa132429c8eaf09b621f43318fa1096e2e42845c7d711e6004c008800f07fa1074210906110f60b6c0ff8d2e8b67004c008800f0242221c2ac886722061f5c47986b11122354c542911307fa16cc5c0908b0041444e019802d08a6132475786630cca183447b45b3802600440078121110e440c3eb88f30d6222445428889153e0ff45c0851b11ee03b420f82dd14ea16ca884c4c908a516ce46f8011001e004c2d9887f0666048444387d711e63bd446b4a7587020dfc04b4737802600440078121110e1cdc47391030d62222c5758a74a1ff0dfc38b4bb9a2061f5c479851b1a5e03b45dc50f78b2e14622acc02f0062156487b4eef8fae23cc1e783d703ce2334462802301a242ec7778257045542663eb88f303ce2334462802305763c240688eee94eb1f5c53c88f28ab3440c0098011001e048444386b111122a7c4488b1b11162d343eb88f310ce187c0f3829f1186088c441884903fe0b6c1c0837f012e19dc87f41218022003c00985b310fe1f5c479873711ce00bc0168a75120e444c46991090a860484471812707aa03f42ac888f069213dc832cd9911563df22acc8e70b661f5c479806d00d601bc38c906506c61bac37686390af22f8c47b90990ab21c42832c71907064192889ca75120e004400780130b6621fc39b88e7220603440da90e905ba03b408a877715d62fd2874c36d070608cc46f4f7f835a296253ac7d711e61cdc473802f005a3dfc47590e911a644242a1812111c6049c1ea80ed14ea0c72883caeb09ed43a67bf88eb0b1a1cdc47380130022003c2d98c6310fd3dfe0098011001e16cc43f873711ce440c7bf887d01a206d4874883f108e361c39f811501da0b741b683a5053e235a874c013001e00447bf887d036a004c008800f0b7a161c67ac4e910891cde0098011001e33d439b8907220e21f427088eb036a163427188450b7a20fc41d8baf15c614648868b9b81da2e6a39bc013001e004467a910710fa138447585b310fe440c0da8737111e1c6427186bf108a14f42c188e321d220fc2de50e98fae23cc0098011001e1e8c63888668e6f1b4c1a487370a7a238c87481b5115e340c26b85c2a2230dd4887c37714b1443636585970e0133d6009800f0022221c886887d09c223ac2718cf510894436008800f002616cc43f802f005a442429a88eb1796222454f8121024e03b46b4910b89c621126b4c5830a31048603581211ad206da884c06b005e00b4838510780d600bc016854120e13dfe29d8f7ea2070044007801305ca16cc43f82e710cd43fe16f861501da0ff421390fea1ef0b3446d50f18cf6169c38b50ef830e06243805061871241823ebd0ef0fad42be39f8822a0a70a3410a47d78022003c00987d711fe440c43f888f215e241c87890f720a6185c433887b2203199488250afa2020db485751018fae23fc0198031220217ba882c29f0692370a881c02f00620bf41665101a1ee185c036806f001e197c88082db05c60bfc35a87150a52251a880c013002201bc10a8095051e0a1c38b91030c6d43de01980310bd942be00780110026223c829806d00d600bc018838306d2237c16786c910fe2914458873f1da2235a3ebc03300260044007803110ce42bc2f7863921ee1f5c1b690ef111e4404483838311be0a7c364905d873e1b5c7f5cb110fbd1f5e01980310fae23dc2f786390bda186447180130022003c4338feb0cc642bc35888911aa630827f5c03300621f5c47b85ef0bda18640368013002201bc0078feb20ba43bc123888f0cbe440431b89070e2e38cc881c56508e143fe28d88eaa0bb004c04a82130c2a0b8c29584289fd743fc01980310fae23dc2f785ed0c321a9c0368013002201bc19783291fd6197c1248359012a0a1c30a90f908513fae87b803300621f5c47b85ef0c7217b430c88e3002600440078feb111e440448387170b02417464d5101a1ee00cc01885ef0c72004c008800f10ce42bc87888a6a1ff43dc01980310bde18e40098011001e219c8578de90e2e241c87886ab11162c4447d8feb0dae223a6f4c06b001e159c71e47d7806600c46f480130022003c43390af0d56225439f88911aa6222c588829f119a231487b8697074e0e7c33286670cd2061c441874f1fd61f5c447837d0d921b5a87bc0130022003c017803121ed43f61528832a1f708541714c198556225439f888b169a004c008800f10ce1a9c0ff90f906da306287cc2db05c603fc1814c198706237c1998c1917f542be17282ef215d43c60098011001e1b1487850f786620b3c43f834921e143ce13e90f2a1eb071c0df82b6a1e709cc1cf50f1911e43be7f588faa1db236c875c02f00624122874d0530dbd439e2e190e58d260e9a871c02f006243861ac82cea1bf1cac1e784f6a1bb1b1c36c50658e261c54262906500da01ac008806f012216a40cf8579065e1ba431482489e130d1478450db868a0adc86cc253073d435e1988328a1ab090c19750d39f86012a868c4ad0bf5426633f9098a19f))) (q (q (ReplayFast.packedGroup 6 0x44422851d120e0cc42c387d711e6004c008800f00da00bc46982ff110e0bec43f851d120e219c88181e70d62222c5a682b70d46422431c88450d96222457188310dfa198c47fc62f11b7116c2a7406f801e004c00887d711e601b401788d305f621fc43381e705fe221c88186b111162d345fd88490a3a241c4448ae300d601bc2c088db108a38f436583290dfa0cc433182b70d46422431c862f097a11c246dc58100260044007806d005e234c17f88870fae23cc17d887f10ce079c88186b111162d345fd884911122a7c4488b1b1692236c19882bf056e138c35188e72112177484380d321160b8c46fc1ff21ad236e6f483288a3b003c00980110fae23cc036802f11a60bec43f886703ce0bfc44391030d62222c5a68bfb10920e0c4448a9f11222c6c01688f7053e088c44181ff183219d430a82e311d61c5c1fe80ed0b021472017c1b5005d235e33a8712805f01b446b88db005e438c46f90b12206004c008800f05fa221c43386b1112a1cfc018c29f074d00be46b88db005e00c482480130022003c447806d11ae236c88182fd110e1ac44458b110dbe004c008800f111e1f5c47988ff0bae3bbc63888969ddf004c008800f00da235c46d82fd1beb35144434c7180260044007806d11ae236c88182fd110e1ac44458b1109c6437442248ff80260044007888f00da235c46d910305fa221c3eb88f30d62222c5888b490c761b5c34f85da869f40841a78b0291af003c009801111ae00b447b910311fe1e8c59e908f001e004c00888970fae23cc4338c71110214f430d906c9be70db470c48ff91ae20fc47f4af58336041a47fc00f0026004444b84e111d6138c68e884491af03443eb88f32206004c008800f11ae0d143ad8b4d0fbe219c14c88a091af03443eb88f32206233401188d703ce2fd440f882314f62bfc15d82bf0d460d1c47f87d70bba23ca25bc3d515ea12da68bc663101123fe1eb90608eb70d140f482be8a2b101c090c5830a2d00b600780130022048444b84e3108a1f5c479886700da00b417e887f03ce0bfc43e875b11d6440c46688c5004606d42c18515155e35a428b8b7501de03c420688811e2e43b441f87a320fd145600780130022048444b84e3108a1d6c475858300da00b417f8d1710f90486009800f002201b401682ff10fa0bf443f875b11d61f5c47988670b8a440c06888ff0eee200c413883d10b23bbc0da8881022a43b428a85810b1a17ec483866321d21c5a019c0ed05c500b63eb88f30026004400788670b8a1d6c47588870d5222445428889153e2acc44a873f11262d1458d888b15d62d240369103005e00c401685830b1e211427188e7024221f418181b521320b3c28a8331022a22840678f76805b004c008800f0eb623ac44386a911122a7c4498d03006600bc016851716ea14641fe888101da37d444b911311a614fc2288129099237ca889c0130022003c63c88869beb004c0078011110e1aa44448a9f0eb623ac5ba88810a2e0ff44498d0311222c6c4458b49006600b427a812110fa15240da8df508a143b60368033005a145c2e083fd0992114435c8452919323241be50eb81e2166428c41218fae23cc0098011001e219c2e2806d22060bfc17d888710fe1aa484481e711162b545518b4d0241435e14c81e504453dde3eb88f3119a2314011829905263ddc27b50998eb623ac3eb88f30026004400788670b8a1aa44488a8511122a7c559888b1692224c88188cd118a008c28d8d2f01e203bc1028f1714820f3c3c6880f0bb211f42304eef880e0f547ac412191fe120c1e78eef0242426247fc7d711e6079c5a48b4d196a2b5415f82bb04ba0d1c845475b89d223fc46f875b21630ccc876475b802600440078867108a23fc46f90b10fae23cc2e2806d21ae236c17e82fb0eb6221c43e82570d523f8444a475b802600440078867108a23fc3ad806d05fa221c2708d4511cd1d6e46f86cf0fae23cc2e2806d0026004400790d711b60bf43ad8887054e24ea86bc6cf0fae3a1c479475b8eb6237a858c7d711e617140369103002600440078dd111b60bf444386a911162d24550889b0bb2076c875875b8fae23cc0098011001e01b417e88870d52225444482fb10fa17143ad84e1112d1d6e36787d711e62334462802307ae0f3c3c882a90e561d3409b81af019e1d6a6e8c33305422fda47fc00f0026004442288ff06da0e0c53a8907093a3744008800f002621fc365806d21620bfc270887d11ce034486588b7160d432e57584f8a163004400780130d96221c354888915c62c1a6e8c6cb00da1f5c47988cd118a004c0088023001e0bf48718887111e1aa4445888916222b8c38086ff0b3a19c43aa8a3f0c8e19143a48bb9869a1b6247fc00f00d617cc5dc8155002600440369103216221fc6e887c5169a2bdc44586b111fe0bfc270887d17ea239a858c00f00260044422806d05fa438c443888f0d521b1c4458b11216137460098011001e219c03691030fae23cc15581e71ba20bfc270887d11ce034486b82bea1171f5c47988cd0046120c830c3cf02421d226e8c5f3002243e46e8821497730044048810521f52bc608282e291c709bc10a47378de6014a2d9cbaf0639156610a828f219512de0f38af10d462a8a1e4c3c90b8e1772090c8c500460a94151872480db01b439b88e280db) (ReplayFast.packedGroup 6 0x4646044806909c6139c2728471152e20e21f2c3e907c9463e38081910a3146361e884f6a31702940518065026204bc05b80eaa313185c7dd518796da38728c2c90b0132232c8c1c297210946066888614a2ff190c14e8696a2fb0e0c16e51498b0245228bdc54f0daa116c8bcc6390c5d45de30b86bca2931c541c19148a2eb2ebc61e8518a2e70d2c32188a6a2e303c42d085188ebf12c43af4b2d953e2b8c596516f89e213bc073883922db07d41674b8780920bcc5c3516b917222dc6cc8d279622349c27b4bbb878a2eea6acc6fd0cc625cc318846f1ab145a60eb8226a2cf1b2419c86d6a2cb0d2c1cf44a3894612c434a51638cda29028b0c2470c6d457e14f8cc199820e7a8aec3c308e213c441c515b89d2259a6acc245107131fe63f82f71ab145661cd8c1ea1cb43942e05157859a02dc66351558d1e0e8a8a9c257073d454631c868f0dde0cc41cf514f8d522a242ee41138ada044a8a6c1510659452e58186d8a2932c744ab50278c76409a8a3c58119594516374897aa28706d468a4ac189ae0f5434a902f0bb11d5e64c86fe87c30f843ab895a852b13945604201852a080411450c1953e430289dc087010a022436584e312cd3cee3318fd09a9b0f142f44d27878a20865dd86d48eaf163465443e18b1a1aa44448a9f0a321d5c41086a911122a7c571888b15d603b44b7858d014e028c6938451078a0f8427b895e87c30f842218d4d0e0a0db46d88ac09a9b198c30a82111583139c41c48219042163405380a300d2115c22c83fd07720fe46ad80a50146021c042808905ca2fcc4a5813101c63e3c177894e90431d5c4b780a7014a028c30c8ac108ae11644af83fd078a2084413881715d6224c27d86ad01860b945f98d4c9043163428b475792160264465858d0d52222c448888915d62a145718a9f1e7644ec4ad882112be146428b840d081e33cc1e284fb129e3e0433286fd0e0a1a7c0c88756a2772a7c5ba482187de208279dc58d0d52222454f913b129644fc05280a318ee2dd428c8cf312b603b42858f3aa2831cac0c88758a2771aa44448a9f227644fe034851719e644f61de83f8a2771aa44448a9f15c6242c04c8087010a232c04484e709c6139463b85191072259c07880ef037a443466c8281208544e62ee86a3057544de21783bf0c5d44d61ac8326a0a70b7c82982dca26700740735131848a18d2894c2cd059205e4894512f859244b61aa835700ed44ae16682c90bd617b40bc8497225309ac03b51278e6a21aa7f7c58d0dfa145c257841284eb09d47f7512586020142891c2a5149d448641688bca23f0a7c3558adb0d2d447624c817d00ed446e41886cb0a9e154c38084ab031a02b40af82810e9e1d6452087870e56173c09f82a7106544661ad86eaa22f29241b086eca22b00ac01485dea227183c306841b04220112881c0dd01ca0552876c0d31e8a2e7c27c50e9817e251a43ec94b002e006400a887ca1c7135447350b185b60b7c0d08106a08f11648238454a13302ec074508f88962f4a845c6cf1065311e0338065188d421e16680bb198d421614e8a58869f07a41a7506d8756145a63bc087010a022427185170b06259a552c087010a022427189670b0631da007c00f154941060079040a023003c8084b19801e2c62827c00f209d37f60078dfc9587003c5614f6f801e3dba79ec00f1e791a9600786a49c83003c720408d801e0232711c00f1c45022e007808a8083003c020408f801e023a021c00f008501160078044924f003c4934d8d801e36326ddc00f1b75331e0078cc694c3003c5304a6b801e29aa03bc00f00ed29760078a5c9493003c5244a5f801e297a830c17d02e20caa82bd05709f1405624b83f49eef1b2c2cb86fc9e7714fc0944eef891211c26f4c2f7210931c60b781529833198c30a4b7984c2091a47dc00f11f529d61ea8d4494ab05c40aa4a4d89464052483c00f11ee221c41c8a4906c2241c35588950e7e003c021804105c60b7c433836d05f60a7c7d0887c920f0b9417b82cb01be21f247dc6630cca249c43d48f7801e010c0208aac91e707ec16748eb8b420ddc38248e78b1a16ea469c3d7079e2932466cab3081a11843c6451d8b8a01b403580970a391f5e28d84ad0a3101ae550889b00d5147678b8a410446095c52b4097840a3d842fe406f81e214640c4811480db0794035c1db149d00be27d81e700460f3c15d82bf0d460a9485185db0e5609743a6402d801e010c02082a1109e2122011c1e105460aea009c0d1096d004679d8aa8801f23ec007801300221f5c479806d005e234c17d887f10ce079c17f888722061ac44458b4d17f6212401688f700460b4c53a86770c2a183c20f86248047003c00980110fae23cc036802f11a60bec43f886703ce0bfc44391030d62222c5a68bfb10922d2401688f700de01ac01186391c1e231428e8096918b19e4849451d805e234c009800f0022440c03682ff110e1f5c47988670d62222c5a682fb10fe13a4475851d120e079c5fd88491126340c07e814f034e06a45bc40238fae23cc0f388cd118a008c2ed85df0d4617242e384e31e120adc15d88e7068e0f5c52a406b801e004c00887d711e601b401788d305f621fc43381e705fe221c88186b111162d345fd884911222c6c0358c190652055407e82e303fe41fa60cc00f0026)) (q (ReplayFast.packedGroup 6 0x18245f951ad814e028c30a8451235a15228d7c1cf198d46b6108913d89da13ac41c4d118ba201a489e46058c0e18148c04c458e96469c1e9895b079225fc08485d11a2246b23a5c3c912fe34441e9895b0e96254c30d860f0ba2084488982fd017623ba3a5c94f079225fc4b98675235e25dc62291a712be1d2c17681e715e61a8c2ed88550f5241fa8d7d1a717da257a8d6c0a7014601a43068b21083615241fc8458a34f25cc27283c912fe19d41e9895b011201a427184e708e220e431b81d317e5468e1ea902687a71d2c4a781b509ae026446582f300920a7c6f282290f4e2c6c3d18b4515761f8c438811b1e6210f44508fa10d3a1a6c0b383d304ba0a0480e519589c231dc4b151278b9206fc2ed4d71a24e19ca622c3c912fe18e431d8c4512f51d2e1e4897f1a2235c44ad874b12ee253c02483c912fe07fc30a83fd09ae379421e8581100a3684438897b0c7636423a5cd7112b6253c02482f703fe06d43588893112a2d1439f811901da1d2c171519186da0e0c7d889569eff030c19882ca9ae307fc5f9cf7f12ee2fcc7bf89770d56222444a8a9f0e7e46048c880ed05c60db40da8d71074946061e4918112fd46461fe84210a36258a7bfc3c912fe186c688860e9a5b19c470e827d227d31fe05d80e687eb144427283f48f333264382455d85da3aca1e4c79912c6253c270855d12be31fc1e487991d66258c2ae86631daa256c1ea815d07921e644038841234d1e662c68799129634b44ad8de5129d3d4e35b82dc9bcb012417981b5053e135c2e0883f10821e8c4028d5304563cc42eb8c1e9a5b1e644a581b50aba0f243318c7f0b1a186c30683fd18ce145a60dd19912cd1e662ae83c90cc61bcc60d896f12e637944af879912f61b1431d8d2d1b3a0ff44ad861b0c191e66379855d0cc60f2460d896f05fe25cc6f2894f053e19b42c685d1010e0214463895b0f323d4c28c80ed163e0e341ac91a29ea7157426b894f053e19b4335858d12160264465882b175e354c41f8c1f0b823d14871863f1efd1e664af83d5121602940518087010a232c0448f8f18960b9c0f38127096e03b40658519104e20ac5a48b1b0bba088c2e485cf0f32082a6f2cd0d00a646444ab4d2d8b1a145c6f28d9e98ff19944b743c9879225bc60dc6650ab914d61eb8d448a63095c12e83a68a0312042e143c98aba19b460d896312ee1aa44448ae3010e021404483c9233e1c041e5c58722b50f2660d896312ee0f2463f919506ee157437d86f70cc61aa44498d031122201c58d8d531116242c04c88cb1e8a0f2c280895b07aa3c4c29887550e92096c1298c1e8a63133469645018aba198c35488911636222c575890b0132232c210861503fe253c33590d703b63d4a1e5c3cb12b6108430a81ff20fe253a1e5cb4915463d5435185d28793306c4b189770aba1aa44498d0311222c6c043808501120f2c4ad8531129603fc29a895f235a0f241b686fb05ba0b8c17282fb03fe3e3c4a781e70b7a0e5c11143c98d52222c575850107aa1aa44448ae311162d2448580a501460264043808511960224061812705f63e3c4a781e70196453c1e4869f0b921c0459a872b0b261d628d6c66d0ab92d6617d82c88a6325dc60d89630d52224c6818b588797157433186a9112a1cfc4488b1b11162bac48580991196108429885390c2a257c4a581ff129e19ac33682f7053e3e8486b822306ee0f2a60dc9770aba198c3548889153e17442c68c1b18f216342ae86630d52224c6818889153e224458d809911963d14871851707fa18540ff894f05ea0a7c86b822914ae46a63a2804c983710c428b83fd0c4a18322aec55d06da46a44bb86a911222a144448ae3183544fe2e285fc9837021c0428089227e021c04280890b1a209437e8cd901da1a7c4b382e3233207fc6d88c1aa35315741b9895706da17440438085011235b44af91ad117222f45d78d03234e163418e80ed163e0b747c782ff235146b60438085011246b489fc963233e13a489f51ad8de6021c04280670112163461486fd12f61b2c4b389732332091419791350ad22a5c3458211235707f40ea51a792c63acc5acc1b516b135b62708d6ca27f259c6bec5870df935b604284e309ce139462a8839065e074c16d82e305fe041a2aec55d12de17146be8977234e258c2c68705117222fc6c48baf192e1cfc5ba85fb0bfa0ff40ff895b12c625bc2e280a7014644fc4af853d08a20f144a785dd053e079c7d08d6ca27f256c2c685d1010e021404484f5063a03b489f8aad0a863e3c8d4cc631295469e6be89770a263acc0da91a7117a340c5acc087010a02242748b5912cd467e04380850112467a8d3c087010a022437f919f8d96456a6bec087010a02246be455d8aba253a6bec6a911122b8c6be455da33e22dc588855d12f6469631d8d9ea347019c03282c903f6073c12282df18a603b4274831d12c520762ed8331103946860e781fa8abb17448cf88b9167a355c4bb88bf0e7e22ec6a985f30aba021c04280892342255c8d1833106b23b647c751a38dde18e461f51a1810a021c3798305071a014c8cf88b9117e1cfc5d78b1f01da0a7c7d0831d1d65467e0438085011235f637f87050d9616346be8966a33b18fc3a4519b86620ce46e68956a33313c42778838a32f0efc215519589c2257a8c9c27f1481) (q (ReplayFast.packedGroup 6 0x425a5efc089010e02147c78bf30d592a962c88acc8a5714ac4bb8d01147d14ae1e4896b1aba256c4a7852b1296135c0da8d91103b342443b452b8112021c0428d0d1f1e0f244b58d5d12b60f4e26b90791b210f26043808501120f244bf83d312962a945f58bdf0e3225ec2958d0d1f1e207462588aa903b0224043808507a6252c552852b1a1a3e3c1e4897f17be1c644bd8beb20e914ae4a783d312962a946b68301079225fc5ef871912f6174403380690cc22fac0438085011214ac53d8b49115a21bc36a8f7d187e1b1c19889730cc6259c164863103a24662295caa51ada0f244bf8bdf0e3225ec1e9894b06022fac295886f16221b547be869f103914ae55283c912fe2f7c14f871912f6350c1e9894b06021b0405280a3025e174403380690cc22fac0538089183e30fc4ad86630c3625bc2e285d912e60f14228852b226d35b61e4897f154a2f7c38c897b1a862fac1e9894b010e02140448d6d1f1d312e818894e97bf2a941e9894b1d7a312c4bd8d430112021c0428bdf1f1e2fac1e9894b1adb462c172894f069241d40f3902b1155350e5f58aa507a6252c2a0854312be256c1ea8d9d09ee1a7c6c54c4b8112021c0428bdf1f1e2a941e4897f0ef21bb41988beb129e079c62582e520561f84438915e98972f7c03383c912fe2a943bc86e900d2174432e86ed07a6252c35f86bd0a86188462388d697bf2a945f583d312960c0468687a512be150c4ad83d518960b340eb8bdf1ea9312e55283d312961e942a1895b09ae34344af83d517d6030c27d881f129e31166a98d9097d72a943bc863917d618ec8a24beb954a0f244bf87190c7625ea552c085010e02241e9894b188a02940518c4b12ee1aa44448a9f024e03b407f89631ad2259c5528f8f11162bac48580991196138c8cc895f037a2fac06980cb1a8618f431f90df0e99350e0448087010a2a947c783d31296311405280a3024e03fc4b180ed12ee1aa44448a9f0a361f5c4458aeb1692242c04c88cb220e3a0482b85da97d70f4c4a580a5188a028c625812701fe258c4bb86a911122a7c0768085010e02246b4896709c62fac4af4c4b92ee02240438085154a31143548889153e0f4c4a580a50146312c6a184e309c204bc4b3896301da35a26a1c50518952a9662289770d52222c57583d31296350c55282cc98d7029c05180ed023e31ac28d4d439a860f4c4a58977188a1aa44448a9f0ba2029c05280a3010e02140448069058e049c09880ed01fe258c6b4851b12ce0ff4271919909de15140e783f908a6460430f4d4387a6252c4bb8c450d52222c57582cb20962f92688c1d103f531164bb86a911162d34622895707a6252c043808501120bec7c788c3129d31161728977079225fc3548889153e22445428b1b11162d345758b4907a6252c4858099010e0214465808905f60e0c7c7894f03ce0a7c111897303fe0b8c07680ff12c635a44b384e312be32dc28c802f0a3616042c780cb0e2e19d44b785c5012e080c82147d38fa60d4a205c40b0bf52a9606180e3154930b61758349162d3036122863097e741dc4454be581862a9627c895e8e4f2fac35443d38e4e25ec31d83d314f622b455286d506621c9c4bd85d1010e0214033808900d21b1c364897312ce255c3309199048a44c42b4832c954b1c9c4bd863b07a629ec45686de8e4f0f4c53d88910d5225dc552872692a70bf435e472792a60f4c53d88910d5225dc42a873f036a174439386ed17ca0cc41d0836d15fe021c042806700ca02247c7836317e6079c4a74bf3857e03446b6895e92a70f4c53d8891079225fc4a987191a15254e1e98a7b115a0f244bf85d100ce01a44bd86610c76459c4ab8087010a022436a86df12e61b1c4b39199048a466c38586308e9710bc22843d387a625bc3a5897b0c762cbc2e285d9185a1c844a98963078a075c043808501122fcc4a781b502120a7c17982fd05920b3419880bb074e331c3f08505175e33cc8ca4953878a075c1e9896f0212029c0518c0d09c2257c5f1895b08b21ad44a781e712a613b46634c2d985a25dc3a5897b0d52222c58883c912fe452463c4c2d87a625bc3a5897b0c76021c042808917e60f4c4b785c50e9625ec31d85d9165e075c4a78c2d03b60bf46224c518e7e3e82622c3d30ba21af435f86210a7a257c16483d7079e0cc4609906509f11d2e1e4897f0ba21c9c3a589770e321ba4552863907a625bc043808501122fce7c78cb5129d2a961e4897f0e320f4c08485d105fa2d5c35e8aa5155a1884829853d17e3006c8d74aa58a4a31423a5c2f70e962a946a1474b810e0214044895f188a1aa43a58663112a1cfc4498d030ba21c9c1558bf10c721bbc19881b521cd2fc61e9896f0d52224454285c50bf60ff489f895f1aa61a9c08480a701462a845f885d90d2a1a5c893895b078a0f3c2678253042e07ac22887930a921fe428984108e97257c1e9896f0d4e17442e280a701461d2c5f991790bb20f1468851798d4e17441e980a7014618e44b9862f06ce344630f845297e71aa4448880712b6135c1ea8f31129d1d2e4af83d30d4e25cc302874b17e531165f68f8e97e725bc2e2808912b6465c8bc8bf08e97174405380a300d2106430f83f90a461162302c089078210ba1e9c10907a6256c8d3874b188a18145f98d1123592fce1e9895b188a) (ReplayFast.packedGroup 6 0x257c63f874a904b1a7c37e45f1878a17c23a5c06912b60f245a3896a8a570cf4614863912e6258c318824522790f861e4896b00d2256c10e83e112e6112c295891a852b01a44ad83c912d6029c051808907de138429f874a843b0a5410e8be512ed0ffe0768824852b0ffc1e4896b00d2256c1f78c7f052a17ba1ffc21d12ee257c1e4896b18ca1ac44a7888b112a0a7c575873f18fe0ffc6358c77191e17ba635c963043a25dc35888950e7e222454f83c912d601a44ad861912de253c14f80870bca07d410a8cd105f6414c6358c9099a3258c4a585491f4233cc1b680330a35324616582db06620db41cf43ff843a25dc4a783c912d62bf406183ff18ef0b3416782fb066222844a54c65843a25dc4af83cb879225ac356888b15d613dc1e283ca843b0f244b5806912b6357430e82fd12be1af44a78e1b1782258c4a581b5113a087441f88471b322ebc39f8c6512f61c644bf829f063a2e6c7d04c65879225ac19e86391a9a13da44ec01b03ea331a10ec21d0b7920e627183f287d30ef427083f28227340c64d4069879225ac6688c6518fe10c403481130dd21c7c63b86170bd6138441c40998b1a3f72034c97b12e6319438e83c912d6026466883e918fe021c04480691a1211c444e8c910d1634044bb8503157934262718cd09a0331944bf84d70d5242848c34c6598fe25cc6328c7792de135c04c83c519a234044b18407086e200454f8c769a031384668c099086201a4645c3bd07e5319604c8431011201a433a8a390c5e0fcc2718470980b06b46024c5798fe17aa62ac5870b75306e06282ba92170bac1a4914a91970124179822a9073022427384e5085220e40e78610813302641e4896b079731fc2f44099879225ac1e5896318aa25dc30b896f080e026463f85ef03ea087428b8edf043b021c04280890b06306a04ccc5512ee0f2c4b183c912d6315c1e4896b129e185c4b784071216026403388cb0bc6227c0fc81cf043a2a9c54f85170a3625cc2c5858f01da18c433185fb0c06172c78b80ef18ca0b7a10ec3c912d6185c4b78407129e022404380850bc6019c0fc801b113e135c05280a300ca200421e80491296087442f88170a2e146c2c180ed12ce138c07581270d7204a210ec40709ae200421e886d12e618c4331821d0d3531561e5896308620f244b58087010a019c04486a718aa253c64585e312e633444bf858d07c2151414a8f8f03f23b14002801b1112255c57191311a7e44ec6ac4295879225ac0fa829499a3022403486750c6218bc0e8915c99170f2462b896a98ff14ac4b94c5792e617bc295c3c912d618e4325852a98ab1a9c218862298270e0c16d4be585ea253a2aec0ff05f60b7a1ffc1f522790f2e1e4896b079625dc30b84e112de257c5f287e110e2304c289894f0112021c0428f8f0aba135c75983ff00921dec58d8807087a0a7c34d85f90451304e270894f079225ac0438c1305fa334462381f5042a414c16d8c8b06da0b2c1988e9e97cb0f2c4bb8be51827253c28982f31d652f961e58977079225ac30b851309c22f9440287a31b0e257c4b7894f09ae3acc17e8cd100923cc41e883c7188e075c0fa822b044e414c14d820301da304c08b4c47998e455c00d905297cb361c4af851307ff253c0448087010a3e3c75980d107fd0f2e5e183ca8a570cf44bd43cb8d4e135c2898d7f0a5618e45f2897f0e3e1ba44bd86410c860f2a5f2c52b0c72144c6bf83c912d6019c0328be50dde17bc274913d18aa07d40e88363188e0cba5f2c4d70a5621c441f86a712f61c843208c9b010e021404485810e22198c34d915b0b0a16242e181b323090f2e043808501120f2c45c86c5213e20fc48580991196369c2e086fd14ae43bc8b1452b90e2135c19e869512f60f244b5866312e6192c31885ef03a244f219ecd011a1222ac59e8c571a1222c439f88af1a0622943f488ab1b32340419e82ab0a56257c36983c912d6021c042806700ca02245f281f505fa44f44b184f901860b2c1b483052332259c36385831e8a16f42a981b5035a02b406a8ec9027d2f964a7895f121602644658c7f06622f941668301129606d445084f909ee170c2de83a105260a64067847f14ae293263fc06505920b3c1808c7e9a13340419e852b12be01941e4896b010e02140448dd70dbe259c1988d0b1a1225dc180916e9a130cc41e4896b15fa030c68482ce9a170f24685896a9a030cf4295895f079225ac043808501120b946808dd70dbe259c1988d0b859234260fa91989a0322ac59e8d0b115e340c4558d9905ca0f244b58087010a02244a782f312963acc27c80c317820b344ad81f52332426c4b3433d810e02140448f8f067a2f7e173894e867b0cf40448087010a3e3c6cc86dc867b022404380851f1e0cf436ec8ab20e90cf619e895717be25dc0448087010a3e3c295895f175e1b745fa84f909ee252c06183c51a02258c36980a50146019c032919905fe049c076831d12fe0e0c1b58ddf05b534064b183c912d602940518087010a02244b38d6901da049c09486b91a623c4236ec089010e02147c7852b12be2fd42898bdf1d6625da19ecbdf12ee022404380851f1e14ac4af86c9067e1b744558d990f820a8419f82b901962aa40eb833d079225ac4858099119613dc1e285ed0c3a256c4a78c4ba31a0f1c7bd4beb8d92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45be1749012a2c7019482086eb22bf09a41674f9780ca00647cb4bdd80ca169c2d48bdca2bb302452b82a30c09456e389897f05c5455e0328d8d0cbd44b6032912ca297099c8a4c17d06d14516135826905a144f6032861b08a6113c2a18050a27701945248630a26f01941ae835b064201dc53084690ad53e6e03280191f352de603282df0c222de430751179b7e1a526ffc1a51bfd133620284cd08793f6e7ed851a8f3319943cc8b76a1cf437c27884ef111e1b1444250dfa11228d43638a16a1131b143658a149cd3019480d90890c961b9c524865302e205ec734832d217f0b3c12281faa12f1a7c61a4e6980ca39a480d90431c9e276c8448a490aea05ec3738499217e007c1678d3103a231dc23886370cfa415c1c59096a17f019480d90891492192c0bd86530dce23ca844c06520361bac1af904106b2122c84490b98c6a18bc1458246a11301948448e690dd60d6480d90431c9e276c820848b06be363431a862f051619ec82b90978e2a16b4698508980ca39a437583592036410c72789db2082122c317829120e719ec1c590569edb0a747b6505780ca005c00a8019109139a6032901b20860aac74986cf20ae0d7c82086e71b1a122c4f8907314264224734862ea1133a4c38986cf1d2619f433d89670d52222c444889315d62a7c68184f90e2a06042c085ad18f23d144ff85190ec73e0407a80d50ec61db2839c0652036410c74986cf20ae0d7c3739041091641cc38a8713098a19f44b381a3163d41ce03283050c6a18bc14590650cf60e2c00b50658512091a82bc0650d9e406c8218dfd0dd605ec55b8a0d0c721a7c16782cb03ae0bf45e48a12a08701942b78571208237f280dc065222e1ba280bc85f102e40462c68b74a01f163469a4fdd89760efc2384fa9803e11ac1244f7b82060b8a79ec01d020d3c7634087169a1b066c6864f178c32183a784c14906590c2e18585529dbf133c34a4ec987160e247c74ec5853a0e7a760c5550a9e063c85c4ce38d8a338a75ac05313653ace78585bc9d47057c4844e95835a3cda741c2130c1d38ce41988b70e0d37468b38bad1ca135fe58891669adb11bc214485b87aa101c42d4d5d8b0616ea6acd0510da9353e4e881e71339350e038857e9a7f18ec4e84d0d817a054a685c3d51a9d34264db89bf1a0e26d2680c065002a4042679cca513e933462e285d8994b26fc5fa8990992b12cc24384da984b03441748c24991f0cbc0e9821498ff3ad44614c6b871231aa63bc5ab0cf61c42635c67d0e253196148868698af19ec5164bdf80ca005c00c8015111d2f3622a8457091e0fe25c9c6390c5e24fa5bcc1a115292d8e33d8a0495eb079c5794a4d9402268c1a4863b05ce2fda4bfc28f00d125ee39c898a80d30194034497780ca16b47238017002a25ce021804105c525be81889a88d0b3fa44b7400585560012341c06502da01da2bdc683012a1a122bbc57700e615ea4b7cf791d4525ae173907280db00a403648d38052234a4b1c03d2085257e1558052800b1bcc002495b80763c5a4abc2a12035253e1779088929723d478e491b85ce374239cc2e9217d18161738f0886831b241a0452b8d9e3ea2204c3b11d050f861da8e948797131471943c98142293219ec6cb201d0a5601e9016843b19d430a4123850e1022053c1d116f102960328017002a006443d40a3979a021a044c0bd15e9021e03280150032005c493408580ca2d8a034c0171e79019e51a831d141101961e5897f079225ac034895b067a18744bb894f053e02240438085043a3e3c72b86ab18fe225439f8065129622848c8833106920ccc4bd89570e721bba032c3c912d601a44ad833d0c32087463f806700ca257c1f782950bde007c0fc4065879225ac034895b067a18744bb806512c60f2c4bf8089010e021410e8f8f1cae1aac63f8889153e222c5a680670146112c2f781d703f22fec0e789570706048c17140a380ca258c1e4896b00d2256c19e861d12ee087472b861912de1aac4448a9f11162bac05280a3014e030c09480ed0a3634f467940a7879225ac034895b0c3a25dc10e8e570c321aac4458aeb014e028c27d83c50c0a1142032c3c912d601a44ad833d0c3a25dc10e8e570d5631fc44580a50146019c03284e101fe14e44af8129018603ac5c9801b078a29aa1e5c3c912d601a44ad833d0c3a25dc30c896f0112021c10e8e570d5631fc4448ae30de6014c332871f0d16255c295897b0dd20f846bf433d8112021c042821d1f1e2f7c0448087010a08747c7806912b60f244b580a701460f2c4bb8d5d18ca257c4a580d1067a25fc48d89630a6e3294274919f08b225bc4b383c50cca161c3bccb931d810cf61e58977067a25ec38c877892370f244b5833d12f60f2c4bb8089010e021410e8f8f00d2256c6ae895f18ca252c3bc871912fe16346314779879225ac19e897b079625dc0448087010a08747c7806912b635744af8c65129603443bc89730dda0cc44a7845d057d0f2e1e5891a8247021c042808901da048c18e8d6912fe259c60981cf23312e765ce86ac92e70f244b581d718ad1d2e3bf8822867b0cf431c874b12be0f244b585eb03ae25cc4a58089010e021410e8f8f18ca25dc1758cdd12153196034895b079225ac5f2c2ff178125ce0448087010a08747c7834905d2034464a82be9237) (ReplayFast.packedGroup 6 0x4814904520f92fe1842906cd030b81482e2128614a41306942628291240f005400c8884a40b13140d28291002d3dce0d78f72a40713b42758884a40319e433b8d00a3ff1e543a651fd820a0e2c6d884eb09da022a8fdc46f217147e633a8882a3ef0a7c6e151f58422005c33f8e12a3e7006400a8017004147c605580f8a3df0cdc79b51ed8e421c528f5cb431c7147a6680838912fe1c5a8f3c67b0e2d479666380e723c701c40fd51e19622375a582c2f900922c128efc4b5085147760fa82cca3b7084c8ecc38905b5346633f86811a01316e62d86a88733037c165438f8b1a1b1468c86d9071e1ab4444889315c6340c65c88c0871f16341c783991a2a230268cc6c50b1a22ac45288af167a2b8c6818d18a3af1b144558bb4a3ab18dc4518122a3a713bc278887aa3a31cec3d285430c412d561cf8b55056d473e17f80509bf70d6c6fd51cd85ee264a8e5c331066629fc4e951c98dd61ba42b99040a38f0f5477d8d5ca38b098c12551c3983e36fc8b351b187123c728ccc0fd034d3bd632686171cd6183c7ee81d30c6d3afe588911c9c730a7c7d04c918c1e3afc3084bd58c7230821bdcc9b13bd0de60fa85ee86871b3c445888916222b8c1bc8bd5068619ac2cd86fc86870dec1a086cf06852f564448ae306f2222c58883410d9e1c0459a859d06871d541a14b9b80a2114206bc4e12332035c5048bd5139a0ce427189ff19ba4472572c389002d21a61208016858f099437542c3800a26e206bc2c709c2035c5008bd5139a1fd44dc82c309c238e2161c4e117aa273406b8a01058e1fd44dc86ab112622545a2873f15ca0cc4161886905990b0e2708bd5139a035c50087f513720cc406180e30586262c0da83a117360452572cbd509c20b1c4e680d714021fd44dc8e3d059e14243778a49140921a617d89a31e02262a3fac3331de90b1e2708bd5139a075c16389b9094b0bac5438bfa858f138427384e50042268c0f88d8d039e075c06b8a0117aa273427189ff12c224a447484f505ea2b94355829f03ae222c44888951692354c58d873f058e1bbc31c85db187e1a742ef8aa10b8e3d8425284d708fe19cc1ec87f510d10b1e14f82c1058e3242572c2f5053e1b3c1b986ab15ca222c4488889112a16742cd8b491aa62b8c39f83790dfe0e7c854875522a20cd43a4869d08fe177a77acef513453b360f8835f059d38e617282f7059a038c4c54bf9967a2f2a06bc4e117aa273427384e50042035c0fa89b913460bbc0eb81f31b1a46c437783311d99035e27080d723622fe2200c1d30802092a5fcc6ef0a0e17ba200c0951c6e0a5630a860f0c3210a206bc4e12362035a088c6810e25035e2708bd5139a46fc4dc8e3905d601c40ad83310542138c4ff86cf09ce139401081bd12c224a447484f50bde17ac1e283ef13be470c0ea822d17f2282c26b86b1111622444498b4d0f96201c68182b9062a0c6c21f843706de04f41fe80d70802280c10e86150d02092a06bc72518121d8414a80d7022217025fcc37317f138e627084e709ca008458c8e390bde17ac13183ef03aa470e35391c18422188a8dfd1bf06be0d8471c51bf859e38f42848b190ddd46f60e782e2a34f0cb40ce8154a33f0dfc00b4e3d81ca0b3a5eac4e117aa28048cf888b1622139c272802109c627fc71e91a714121b1c8de86390dae0cc48df91c10c9a28128e0c65f048a296a8dfc07104720c9c196838702a946f627184e709c21394010919f11162c445ea8a011c7a469c50491bd0bde0fc450282450c6244c433d8470a37b27fc0fa89b923671b1c5da51a789c22f54500919f112a1cfc8cc84e709ca008427191a72366073c0f989a31b1a0a7c8d886ef06620d741cf88a106da262c19782e301fa05528d9d1b3237146ee30c80a2a37317bc1f88507236f1bbc8dac35d06b601da8d9c4e12363192c50251ad8dda1ba41ae8b189c7301dc58c8e389ccb12343304bd597aa38f68cf888915c6138450584e313fe1b2c27384e50042392c58386fd06da198c7208a0497ab13848d68a09234e467c4488a8509ce139401084e31c7a18e450286312262198c33e867b1cca2f5400b913f0e1607fc8d7c32f03360b8a71ec4e1234e46b4504919f1122354c59e84e3125223a42738383064e0cbc89a833106ba0d6c09989b900ee38f40aa8d8d0e2e060433186950d2e135c14e829713be3cdc1f581b30ea6030c06685110a7e262a8d6d1a7233e222c58884e109c627fc363863b0dae0cc452d51a789c2139c2728021048a28128cfd1990d59466e33f8717098218528ccc4e105ea268a8a9c25d22a5436612c90d8a32f055403b819d06b608e4193511d8a9a24cc36c406580ca4472892c065224944a60329128a25f0194897512b80ca44aa007c065001d410603290409633019458c504f80ca413a6fec0651bf92b0e0328ac29edf01947b746a580ca1a92720c0651c81005e0328016802b019400a401980ca0062723c0651c8d351e0328d469b1b01946c64d9580ca36526ddc0651b7529860328a609533019454c405180ca014254ac065152901de032807694bb019452e4a4980ca292252fc06514bd29561968327033a29528cac1e91542097415b5191883e184a8c5c06500d2005400c8017008a184a13dc29704f61a628c2c175209539f61508e7ca3030cbc8bcc16f02a9)) (q (ReplayFast.packedGroup 6 0x4b3430e92b0a5a32ce491552cda5824b341f952cb8b464a9c27192caa59f28745198a3110ae2892965c36725164b2c952836700320fe4966c07521714b2e148862ea58f22142c092c6a593221c5e28884a58f1c045b68886a56f279c4d58a23140a4adc4c952c589be131a961c689010d4ae695c89d8a58312241dd83f2a57f19944e952bd93ae28cc00289c2a577275c4e182a1062d4ae600289c485870b0c4e652b7880e3d625c6cb8d11a14ad62788882a56713bc958c4f11beb37d444b4937854224da942d28513814abe02989da8e5f0a843974ac7958e2372956c88d0776023a955cd4f1365110e22183b9877210a2224ccbf08914aa60209052a54f168c27884ef11054a9627784f1011d4a8e00a8882a54328bc36689d4a4ef02e493b529f9c6228b294ec0bd020e49dc098529b89de13c40464449927e1b5a1fdc449091e0fea94cc07300ea0da2926c44307720fda721c3491379149e29384288b47138c2d1801f1c8649342f292892532005c0a781a50ad62234234824507e618c430c868aa5330a34948c23f03a94a261c28387002d493672185a3003e0d9c1fb844325124932946c93f14594a260d2919ea49b44c4926856b029e005c14883851c6a49c65178a1b145a215c511526fa4ae49c2721c5a3251a110c22583c52522179430c861d251222349498017034a4a4c00b81a10a5e2b94345863103a606841b682df0e3e0b94374926f252e4a5445c88bf167a1cfc35889ad13ae28c414f8e42a52f388436689d8a52b1c0437f86651dc14a4e14882890c614a462d1801f07f20d9c94580730036054c2b58ae509d216da938d27114694a3e39f8e38a51b007c1fb83f30bca1224944d289251706940ce856aa513005c042928785120752572c38b15c94a1600289d4a50349d402989db13a2215c4e9527782da054a93ac05313b1168e27185a2983b282c5148c1d13d9168e2d180950126007c93a85e524ee118c23684bf097a3f3c1f9844b089a4a041c64ba397461aa2940c01b06da206c3779041238a075416c82d325064a044fc927da4fa3c82941c12d025e05cc0755281a4fa3c844eb899524ff08cc4e1527d912a1cfc4e089ab1da2275293dc9d3137e3ec44c85253a4a627da93bc5a3012a024c93b838ca4f3014c4ea5277a4ea17942d180950126007c00d836d0b4e49cc099815300e601c40b6816f02d61bbc7e783f3059e112c22684430892186426386630cf6092c0ea81ff05b20b4c0979277146226bc4cb8e5723d549de5158f2111161f2c718888b11222bac5428cf30bfa1a8c65f831713a949d62d180950126007c00d83f906ce01cc0a9838d24e7169c2b552718d8a28b2937ca3324db35144fe526b8d522892934ca27144a0e3c501524f85920b3c17d80e68b47138c2d1524b946a163450452498b1a2802770c58d1405168e9278383003e0db4924861d0bca185c1f9924b091216042d191311dc21bbc18f81d503fe288c51786650e0a22e464b860313ce499e2038a04a4c73ba471c4ee18b0228b450292570c2e18741b68ee10e0222e445e8baf1a06145c9319265880e279a931cc9b1dad49269278383003e0db41e283f906ce0fdc03a848f2262110c30d857b24ba16049248a2d16e21bbc0fe8331063e07540ff926314361e6451152639362288491b896b138d492692a8581249149565748a1aa493495c49f836d24aa497c38088b91b12492292bc6c5145d493e271838306da0f1492785a3097a44c492d9260a49f495c1c1836d078a493c274924b0886112430c925d08da49865168a0514561aa4445888915d62b8c92f86c51181497e27b89fca4bb44c42bd84c6a49713a42f28383003e0fcc9258489226215ac2bd83250c0e075292bc4e324ad49662c68a06a4af0e0c1e28367226249642c0925724b71c7c3745257945a27dc1b69256a4b30f141c1836709d244c49278a2d06da281492c858d145d49664fb925789ee495640c8ae3145e1b1438052539a8a28aa928c73f10a9493e9268463236d49362b583210ddd492e2f2801f07e61224247856b098e0c94216860903a949262ec8a1aa48f0d7403b524585ca0b7a921c85710e93c268968f08a48306840cd832ea47f250c098523d83ce0b9c1134acb959644fa91dc1ab0b7a064c08c5207802e481a91cc63b179148de31c83670c5e28ba66ec2eb19ba291a91ac2a90f2148ce09e8408a4630bd414f922c9777354c4038695177610da869c1b3036a434a917c7d906f93a5674a83a4a45b40d460f4ebb826e3aea915c2f51d3d48a61b38452a44f16b42d58068a44b03ec181522380c62194324522189e2022a90fc9df09ae1ac456d8eae9ef7067c1978dff04c60922723ce29132d2d0e5a185ab1c8e3b3e386870912ee14b610982e31ef614b471a4e47968616ac2d68e47020600541c4915a9c8f2d0c2d585ad1c8e1c4c1c480869c8f2d0c2d686810cea391c8fa8882968713b45a18ecf0e2e482c6d884eb00860b8a767c38907161c2c8fa808709d6023a5a1cb690e2a486c72b836d07060e241c58ec920ae47d400a886716863b3a90ec347074d1e263e08788a4370e241c58018a4330e2c08082e2a32319fc8c85217871603f4170520b820a34627bdcaf105c63dec68c920b00812bc61c58af0a42b0d241d05213928604a2908c4271b2a0dfc1c08086a413) (ReplayFast.packedGroup 6 0x6c99e80930d1520e60a99299244a186441c5225a53210040a98839078a0fbc274856513ae28c45128a330d920dcc33292ed18e51596354888b15d6497c354888915c64a5c2b2929505ea0dcc4ce4a6d8aca275c4fc8e5114da13da2b2d2970d622224571929506e627641c789cc8887288c4f387af24ce10da200c15325961ba437782d509d213c4200856518e23b742c085a70e12110c9a1862307da41045158f2111122a7c912533f85c601a49a48042a44b281444185192696005a76ec717265215aa2b2c4e302a6179416a90f115ba0fb48208edd0c5e159438b4edda68225fc00b92248803054c96584e309e20b542d4840101161c5c99f84e30dde0cc416a83c507da41049aa86350ad24d6c4eb89ad13f2270c14f82e7054240fc4ca80fd034e06a41d38edd0fc14d6e9ad80fd034e06a479088950e7e395c6a2803113414d6e79088950e7e35149ac42578d36095c34a535993123c044d052cb85aa4b2c2d491eca6af00c44d44279863609e418b53558c5a08ec2b5814500ed4cfe960933f0c6920a626b840710514d4e4038d50a6a313dc4db44018b52024404985e509c613a4278871701161a1c30c860707e6075403a8400a69f2b1446c534da2ba2902965c4e305aa0f14278932f21e24b2c33e932325354b2e7cb801725954d2e0769349841a0b8a9a3c9f513de2dd44ee53419c6e4a6a56ed2c1259a4cec00b415395ba4bec374871f02a62b742718367268e18d497d82d5268147fe8ff81eaa68f2b7497d84f109c6054c045925b0122024c1b382d50b5215ac38b819b1b621a1a9a2c29f134d054e56e92fb0dd21c7c56e84e306ce4bec27883f900e6054c2b586e9249a169c384861f2687021c71a8926a66702dc0204add85aa0f1499984e309e22f441fc836700e601d43178635267642e40e9933d01262b7434593418b524cfa56ec4e90cea2b7498c933f829a15aa99ec15310d213142b5532d93e64cb44fd533b8c5e0a2c31a5243802a490a62eca211fa63172921cbdf014a005c92192069c9319f4724533993f627146008996a66f024434553358dbe1b643648d3e846f19f411b863095bb49d402992bd13a2267495589b31a7e177c1778adca6670f142719252a66313dc4fb532f878a494a996c85713e94cae3908712a65312fc446532791164c963e58312a64721a43185321847618d20a6c19b029a0b8c0e9808aa44b0b8c16d922500814c7e09182e2a63b49dc167531b9412289c5ba89eaa6330b8c16d82fb21d14c5e51586a911122b8c98aca0526122302989c2dd05b601041068d00a6233ba4615530f881a145a383cc990e0d4c369848700a6170dcc4ec530986e62752983c1e713894bee2b68bd08b4727644e28fb1132d0b5627785a3092a0b5498385e525f54c1e2d18495258f138c1fc50c586fe4312930c23d0c690b5627782d498bb288462e8a3485ab138c16a4e0d8b4e19ec70642d58b460b545e88bd30c324b1c93053058472220a981d293047a4c06318863508da1a2a930cbd1078a13a4278855f24c24a4c898862f011e1a2a930c36d24c14bfe530835b25e71c7c7b752618e3e4984978ca6106b63dba963c38305ab168c24a92c70bca13bc97d92f305aa4b1c2f285a3092a0f1427192f0a11f0b0c505450d8a1a423a97ecc2913994bc697492e50e3e4bc2979d2c70bca168c24a84ef25e64bee2718fce8f9f1b2419c87cf19fd4be67f586d8a5ef156c387862ea5eb275c67f89c2a5e713bc27192f2962b2c5435452f385aa4a4c2d183c509e2157c317867b07162b944bf8d011f2e49145ce8896a5e3410c2bf52ef93fa271c631899885ab13bc16a4aef93f2275c4d689951386034417682a115dd4bb645588a5167a2b8c35486ff14654bae6a289faa5cb05ec0be82ce85ab138c16a527f938233fc4ea42d5a58e17942d1849506da2f4c8478fcf089a186416a927f09d24b92974d2bd00a64b9e6a289caa5cb4a8438f800f145e4a5445c88bf167a1cfc79089d7135a3b444e1527f89d20db41e292609bd3272c4fe8005136d0b5624a8fcf1bd215c45308495078a0e2c0db84f105aa03ac073904116b10b561b682d525ca27e44eb8887132a3b3493f52e59a8a26844c491eb85ee47aa6f4c4951f9e37a2971c2fb059937a624a83c50afe05ec0bb8a2b253e0db416a8d451bd2272c19c89faa5c31b2481347cf8f9e0c5296fc6c90b8a409a96dcb1d13a14b5e38e8b56a5ab006400b92a2a58f138c9634de98d52222c58886d91bd2265a969c8a714594b1e8c385a2a56302541c652a790a629ec57b88910d5213dc4fc5209997e1b628c3c4ef17a132ae0b8819d02a5168e95392b125ae32ac27185a299572aac1ad835d063e01dc24486348b474b5c2d1836d25b6461c2788cab0c3a0f8c442888f0d8a4b1a655d187034a4a9c96b929325b6168c1b692c10c5e1314904801917be1b1465592d2a30f4b6c95392d72526179495885a306da13bc27892d52442023c442888f08d24b047e786191f2e02943329186a5bb44b416752d789c64b5a96dc38325614b5e95892a70b460db41b3928b09e24b5496b862f0e1e4824262801925b618d418f86eea5b716041fb808f111e1b1496492d98c361a2a96bc2911472023296ac56b064a18d2969c015258d4ac627192b0a597351444b52b1a54e4b2c2d183c509de))) (q (q (ReplayFast.packedGroup 6 0x2cf48eb5379a18a0ca28ebc9c123ae28b2136cddf04d90b56133836a8133138c16a918701314dbe1a489c284db09b410a4779a082493a16ac2d509de1de29b2d36514650b5616a809926de4dde530856120714dd60468686a6e7135c4ee53719fe628ba9b7c099092a0b549b78077029205f4194536f89c6026424a8d42a67b28bc84689c0a4cb49943015331a4c2158c81c53298672276a98ec2630c694c1e26b829f1aab3554420530593ce322451152c7939232244e952c39bca265a136c28704d94ade0d68a40813313bc04c52b585fe4c7a959cc3f135d4ab694f86d888932c442248a2ca49b270476589aa98e331c498e4fdb936e079c4d04c0f91262d14142c9c113ee30944c9426d850a09b25f0d0170ef92bb639c889692e70c8c31a4683829e0cba221c4c118650fee26084c50c29054e11c81d48133054c16a84e309e202641b389730132138c1fc84430d060fdc226844b00e60d9c27884e905aa0fec37486b515da499c16e4aed81d606dc60743fb89c61a0c91b8aed01320fe403a844303fa01cc926836707f613c40a982d524860dac194814f17c1303e098810705b92bb634184e3013248dc1e28c0f24aa138c9468a1b1fb6176204cc4e30d0613c40a982d50c3a4b0404c8973a26225ca04cc68309c613a491b861d078a2bb4374871913ce288c5028a2f0f5e0262576c68309c617947e78073246e18740a9844305aa4ad4576926f09d228bc5028a2324bb403c4f34be18652377c2b3925d24492bb627184f101d618742f284e9078a2f8495686b30d6a06dc91f92b715da4cc2956c7150e26169c71b8686a46f185c30d83f69fb7214c57b93309dbb4c1c4d74df5811a023c04592c28d07138c0a982d509e20f146fa83c51fb60f143418e4124a521ee01889aa8d074ca42b4850d848a0cba221c4e302a60b54221849517a22f4c896832902a21a0a221c15305aa14342788b71078a110c1fc83f700e648dc30d887b22623b741989255251a286c2ec8a7b115a1b7c5164edd864e07442004be1829e16a476e487b912e21ec43a888f0b8a18ec5f0529183a618527edd13124a534b66968a588887054c16a850d09e2179491b86170c3a3f3c0398401078a13a49488b1f05fa03b416680c3140a110c4fa89dd09ae101c7ed444389f6110c40f529189e244c431a888110f60084191856b0b02322291bc15305aa14341e2932f22624aca912d291002d3436898808f0c5e4cec34546838bca0fb489692dd064e0ca4341823d260914362448367225a1794193832925ba0544341823d04724ab20a9c779244a4bec37781531ae64b1a0a9c4e3244a1de497d81530dde0d84820848906be1ba435a850d05aa0fdc30d8b1f203e03b468681ff234215ac99e82cd0b02389c06191d52542495491b8ff31fea22e45d78c970bfa4db618e8a02a46f0f1451089fd246e294a98fd267020d489627192249c4b02547125243811a023c0459242a5bf215c4e8528184260b6a938d33320a5246e4d8891b138d48963bc850d02a60fdc30d928102a61de41fb861b07f214341b3807500e64a6496f81fb03a218d4938477989c64c7c0a9861d0c2e179428682d5078a3f3c5e992c100e601d491286e90dde1ad41b182cd01864a8458f8d0d0ad616045178ff30ef227da9b5c6650c054c7e27181530c3a185c2f2850d1f9e2f4c91285e500e64a6493c92df89e21002286c15325be143430b861b09c60fda96fc1530e32138c37486eb092a2f4453082671f9d419e50c89a9118626fa459c6b50e25143627182d502a60f1445983f90a1a419c4e892ab13a6272c2e28a62a0cf419c4f989fb25be27d2833d31f143e289c4d789c50b8a419a98fc6c91b37366c9af450d80ea13c428681fb039e407a975c9a1136e246e31d891a91670f1416a81530c3a4b042f28fcf09d213c4286882900ea22ca414c9c913a6272c41489cc91672bbc27b88b295df207c6cc880711564bac364935e916727744fa89ef080e135c7ed89f701da4c7c31a457f85fe0b72286c0732532100616782c90602039a0a9c153080215fc2b68bd30c3211342b88a610a1a17941e284e926d623f44ba89d7144a26b44fc8a07053e4da44e182a105ce0ccc57784f71032208c54f8aff0e7e299415c83a71da23d040ec80c3019606a41b78963116604a29b5ca610ada13c42af8d45112e4c844fb536986be4d6a9b3ce210db14d964eb8b1d175a34ea9b1c6651a754d8671086d90672276c84689b29b5b36b4354457f8802054c271857ea6bf1b6419c8bb513654bae5138a091aa227aa973c339069226ca2bfc4950bca0f142bf92e7146227e427b8d9911564b9497a52e7a5ce1aa4975888b15d62c4467f92e526a14d766949208a6b713c492745659dd234ea200c40124b615929aac95b0c014d2e28980d6a67b3c34623411d85b60474171531786e62722170c0691a020b82976c33125d3030c167456589d21592221c80708852b76278933e8acb10042b28adca59b02f402052cb86e6274a933c1a324cd496692c8a32a4cf066c2b54add945e4a7c98b4a6d9a764bf44ec456594da159416a84e31c1e4b049668add0c6a36c40a681a30ad529b62b2840109c6489241cc2eb138d159641c840102a617941e283ef0c324ba416482e509d21594519925914d9489696083f3259a18bc31a933b00e6) (ReplayFast.packedGroup 6 0x51643908bc328ca315ca1ac715052250d2a32c81b1785518e33d946188da248aa2cc72117861c5438882910d52222c58894610cf6486c1c59458a8c32c4494f928d0da9517e52e826306d151760cc81a1025d516e36a86d9067234faa2cd05722ce515e00a80170c7621d2a2aca1913a6514e31d916694e711a4539545191222f2aa27c073093230eaa26c9fb17ea2712a25c2670bdd4d7694f935ca6ab1b249aa544983ee17baa23d293288b18c405385eea88725b49ed8958a883005c00c8874a87b50f44f1543f8b1e3d12a1eca1916ea28029ead3d5136950ee4e989cd16ea2722a1cc9f513de34dc4ee543794f2279aa1ac38b17bd50ce94f9208a8630e14720808ca8572c44277942aa85f1694388542d94122c744e6542b89e24f344475429911e36b4424542788d218baa12c3872512006400a8896a8470bec1654273950a354c334913f04e61a5a7ecc6690d1a3f645205413847a504c5288884a843032c469541b8b8a506aa0fca490ae2507652f86eca8372a8446985d8a83327044c98bed13ed505e64a84db097218baa0ac9b305e22612a09c23d229950462b791b50dd5503e3668ea4a81b0dd479b540b8ade1ba2a04c5c51791501e52486eea80b0bac4df540389b61142821d043203548e631d86a92472222c5758b1109f20ad436f5401809e48ea9ffc2b10bb94ff612281d4a7f719046cf4bc39786187a9fccb1321194fde9b189d882e705cc0ba82caa7eb261458e8996a7e7215c4fd53f190ae2822466c8cd0e4948d691a8724a79307ec0e893c8a7df07fc56553ed8c721b7a9f5c099093530ee61d856aa7d30a843da53e785622e8a9f2c1b501a94f8e1998937074606cc0a053e186660bac1cf53df939a0a844dc53dd9ca226ca9edc0a101362584203843ca7b344fc13e86fea7af1aa44458b111b3d4f561508790a3f7007c8fd53d3809610fa9e8c84919fe21fa9e7cb1d13a54f3658e8848a79711a489853c99e124f1e23486349e133c2403b510f86ea443a9e2c66f081e17ea9e1c1ad0b7d4f06026822aa77f027404f83a4a77b014c4e84f9b802a3e6a9dcc4a10bf5491e9dc8dfb248d4eee82086eea7730ca41938149275d4ede4498d0311162d240da85010b8611fc66853b5814202742e153b38d8a16442c98a411772295a9d8c2050ce244fa9d7c23d00ed4eb658886451b3d4eae01e803b0c014ea633893a786ea1bfa8b2c46909350a6614c9164a74b43bc2e053a3836616fa688c2611a21443e5dc910ea73f0f5c32285d8a71706cc2e151d781a60d1c15f4f238cde3c8a6d1c2f505ee26025e1cbc31466368c83e938b0c96475c2f789db03ae4bcc25289c6a7172f0c51752f3a73e4e2a5e1d07d1b462f0c32592f30bdd4e2e0fb8a6115554bce32592f304ce4e2a9d0c9630bf54e7e133864b03ea410423490b897872f0c515539d94c21bba9cdcd3b13954e5e3d7869497872f0c45c9396a73334ec4d95397a72e4a84984938ca72f368c8eb86390c9619542f19399225e0b945158ff3272d4e666d191d70c9618e45158ff31cae4e5e35588912713354c7f0cc3f1355378e07682de9b47368c51a8de3146628bc95789b113b64e2417282fb0d56266444a8339053e3f829c4d07d272613bc2f781f527114bf60768d2a9b47378c97e89d7146226b49cc88bf0e7e4e5c17283391b454e5e97e8de313ae00144e1939720fa4e4c27785ef03ea4e129ccd2fd1bc6275c9b18a24a72f4bf4515539581de258a8fbc33923ed4bf697e8de3272a1aa207dc0fb00814e5694b84e911122b8c9ca8e510df64a529cac88915c634ea97ecde313b21aa44e9866511122b8c27492fca727178c3269128a71f172c2fd53018ab24e3c1069300a72313c4424526b832649aa9c7c1d30ab14d5619f82a106294cf602989d2a5930bbc17c8982a4d7062408c5269878e4d5283ec5e10131045e17681169bc7475c31c85e3267a19348278149272213a493492c90662378c5128a33146241f44d64de39e42222c5888de30dbe28d26f1c8911aa6222c5888de3144e26bc14f86650d2d49a60a4817d06520db49348f2124d628cc51889ad26de41f2934c88b16224e3c4448ae311162c446cf9269249619943825391829244b497292c9a722160427884ef065a0ca4122836d21ce4b229c8c56b0c560cb29c7ca3520ea271a99ed1d70bc618e499e84e9271e01cc51584f109c6493c1988a2f24de1aa4445888916222b8c36b924b1fe94e3e32f912d25ba44bc038826505f6453427180e6a71b3fcc37f533d945e3fcc51584e924de395c3558b4b11162c4499e924aa66327ac2038a08a5ff099c981933115554bc697886e8a3af475c97f925aa33f0e048cf538b94c2496a9c3d22b13554e0e5b881f714c14dee0fc8267113e0c9a8ebd1d726f64e1c9c184ef271313c4442537ba26209149bd846908da18c40f980770d160524949850ca70f13bc9c2c4f1110d4e0e8eb8099270617bc0fa84ef09e2474c68686a908d215a43328889225a2b8c194836d21ce1bfa9c1d1d7013217bc27784f11a1a11b42b49383048a143431892930d154e0e27784f11a1a11b4046868b2703227c318537ba26209140ea846d0c620a3c34551d7945e4dec8eb8a2aa6ff02642f74f97802a3e5a9bec4ef2441350e03a8d42a6f7026427885ef09de07d444151d79e42)) (q (ReplayFast.packedGroup 6 0x420ca619072a1070a7c4cb8e4721062282839c7110cf650d2170cb9b297e2e9ca5c861d09d2530417089cb133a0a7c1a489d515da530c4c28bf5215e2282576c7150e2231ac83942e1974e2e6ca5c861d09d2530436482a115da0b8446a89151342267c4d18407296e33fa576c2a1067e27dca5682e505fe31044c942e197362e9ca5c861d297e13a4a6082a10d9241f49e894c30d6a2bb4331867d0e1619ec16e82e1020213bc8588041039e17bc31c910495db2e6c30e871728d20e241c5921b15ca21f400a8aeca9872e6c35982ff298619f4385867b298b0b7407e82e0a9872e6c17f861d12861c5ca3483890716340400a9282a7a31c543888c6b06da0e2c33d8ed124363fac9e854c1928626cc4cd89b7136a26e419c84d7080e0a7c58e88ab115e22c46cc8baf1a061cfc27c851b0b86228406180ed0352260c4898126a97f13a45d38b9b29721874a5ed2af00a6423c2c692c6a973138ca5c54bb880e405c5c053e9a7d222aaa5ccb9b174e13a452652db802a21d27f3c3891e0529363108431149a27644a08979143e26bc50489c51dba171415088c305ce0a7c19987c30f7a2d345aa8b1b150a2a7c3ef837106de08ac55988a11fcd293652688f1126225a44f989d1134e26f450092db06721b2415082e7115622c43da87c7175e1cfc065939f9da23d047d1c36f1f452936975863b149a26744d990310db9293631d85c522ce1b2445588ad115e36246818b99165e17649cf83cf149a09cca1f4a4d93720a84526543f992e17149d58baf0f6a0aa415082a7133625446048ab300da50fc52052eba5d6272aa5bcc891156163c6cc8baf0f6a13e428d85cb2929246e93a92df296e246c51054b790ae00144de54b58cca28d2a59c66514414cde04993369a1334244de544da89a265aa58c4990cc145160fb91450bdd52be93f8716a80701140479402974f138c5cd8ba7295e28b4a55c2fd295552be5cd8ba70c3a0bf427494ab295b250c94f89e713ee281465f84070db21ebc45588af1b322ebc68184f90a36170c06180ed0352049ca4454aba0fa4e4c2f784f109de52a60fa92a8a94f4a7c517925d140940465d7901113dd4c0683e82fd272613c427785ef260207d40208aaca94b4ccc47754a387aa27b25d3c4e9174d52866808aaca93f445c36a52dfa5be276aa4cd301155a407c0d08f65a5260e325d3cf65174e28b2a4bca0913d6210e20384d710852e9e7b28a1f17362e9c27884ef111e521c049867b08da3844a279460a90f0bf45728b1f203e4c4c0e780fd188d2e9e51a924b252e199437e88b9175e325c0338b7701da2e9a7b2cf6514362e6c7b2929f05fa525c4fb5441802a5102a32c9df13de18ec5f14f65a8ca2e6ca4c89db1a7e27444ce82fd09e213bc4248f651b123664597948b290d3d9643888ab187e3df433183310e2e0b2457281d11ec95266a328b9b293228844f9949d85fa13c427792db10ea22ac6cc84f901860b3416581cf03e24a6480f86611c222b92a4ccb9b28ca526417e8a7394e6526e3649497a8b622ac6c48d99292d29ce27784f10d92268444b863b23ee198c38b8a7307162b94236946100e630eaa4cc6c913fa18ec36a88ab1b12366417e9497965e13e4a45c1d701860b32a32cb9b0de6490e38e82fd23a213c42778c472162073c921540b89ee2e149e74b8b87aa0b2c16480c303ae2e2a9c2c1cf00854a8e1c58ae524364a8a62bc65528152e6e62b8a2b0c3e41f462b8bc328ca192c70885ef25e6188c44f8a510c6218d433e846909d23e5c217838b09c613c4a0b88871736073c07e82e2a3f747ec9c2546598ae2f0ca459464a92b02ac19c86c90db222ac6cc88a505422fd43c885cd193d524e530855f0ca64c82a45c67d0cf651b47cb52a789f249f60699420a3334a9ca0d4a738abe29cc4914ce9852e19a46744c5798ae466430f907d24fa49fc9ba81f314c2522ca3581f526821a1aa45cc572332187c83e927d26ea07cc530866309de1aa44488d53291a01cc239856b02de512637786391fc107ce32b81f30bdd49f627484e318ae2f0c8cc861f20fa1c4493e94490c46524c58c85e30caa1b8ca4582cf0ad62cdc06f8c9509762e6aa49c4f109de1bbc2f781f505824aa2a24ca610dc2512293ecbc30e2e0db48cc927ca92330fc4ce548f97f62702a40c29f290111ce25f8472a9171bbc58c85e32915523658c86ef0bde099c1b1548b82da0b3aa44c1b513254dd627884ef254a4dd2a43c4f9139552161c48716a9070e2c38b5481a7c23d9c1d2519998ae187c3258bc320fa17bc979889f0c6a11a4318867d14a238443118c9509c613a42b4855f085e2aac3748b9b04ce1c2c0fc8077002e05d48cc547f9f1e2fec82b547d88d230eaa3dd427277551e64de85c5137d51de4e8947593a6171451d5473852e3d6aa38ceaf135551be17d8106a8d713c425f92a50ad607d4638527f812602443434e118cf6384262bd46b28ca315c83e946f0d0e28b4354888b16224a7c93f929aa8df51ac62b86a9111628b4588929f20fa4a9493fc6d50c7217bc0fa927e973715245cd546ba8ca2f0c33e867b28d651b61c591eca8d7006400b9429802a50a27d1c5cb0b9a30244b18fa30a2d4f4600b801527a151a604a846d28ce18dc31782470c9a007c26f8e0d09d210b2a33c46d11455166827944698af) (ReplayFast.packedGroup 6 0x420c4868473155213c4277889728cb07d454d4aa9a106243423989f7136e272c36484ef15362aa44558a450c7217a4a1fd2c127db4cec05386349553075c3e08aa905ce2682025c4070d924d7c7c188ab115a22c42c5858f100a2eec39f843d0cc619a438b875506da1d0c768804aa10711cc84193e92106331e17e8cc6a7d3150c18086c0a107420c4868053139627344ed89b30b1a4e7e6318be513094a2e7d98ee91181420e9459082a55b0c045e0528ba5d62432841d083139624344d98be5130a2fd439c8d990d4222ac9af5083921a11cc36492eb0672420c5f284f109de4a2c95693852162473c57686b7208e0fb42f394171c2210bc22b52ad8bda0f146cd528b88e64ab44558d9909ee0f142f685e904d2197c2468499289e4a2ca5752eb85fa2f046635083867224944ae88e50d9224344db82a1210622a417f898926b21f843ef87c10f6a2c448b785cb0b9a1c947df508386722434239854309e213bc4fb90830d6e2bb65768710a107225c8589359039e1f7c2f58b1127d939860088e2b1b3534261fe84c9089d004e1768012923727cc4db892b1341243648689fb1236536c625c9d91cc200c619982a105ca06d406882b9169a1f7c01889ae9237243450f89fb08e61b045398997123631062748cc694e7289c29d8543292d246e4ec89c506660a844fd823301a20ba41b682b90f8a2d1475c8c24921b243417e890d123629cc4f9949d143529ce48684730d82310429d854314e6312c4e989e50d923672625d4651086526c4e44a73921a246c4e589f514e627da620c4e9198e24366848c4109d22432620c2e513a628644df892b1351243684182e5189627444de8339054231044864c4ba1060bfc2e28c4b11b226cc4dc892f06721b2445588af19d2409c6c48d0307ae0f3ca1f8b2e98970d2499a88ab1b322fd44c286c90542312a841d2eb13e537564e989f5137e472c4c84d0989d211cc68489d313ea28644df86c905421ce484189911baa2792684c4731a121a8436489cb13a234fc4d98be30e7227246ea89849a134fa49af88ab116236645d7873f1a121714a3c88f1126225a44e88a0114de269c173939e9a1311cc9f4935f115e340c4558c97175e36646c48c4b1a1227444d98b2f056213e2684c33905420a9c15489bd11b224644a88d0913721b042a184f719d22acc4c183cf036a30242de858f14814fa64e589f3136e17149f48a4692375374a6c82fd1235537638e84730d794fce9f989f2a9b70bf44e2540f9ca2503c45b54d9944e28a496593cf1c42229457188c109d2280aa6bc26700ed331e27884ef21624e1466354cd817205b4073544b95060b2a97dc9630a2d472e1508738890b26e424289c48dcf1b9c4e54fff9b1e4d7a625d05126bd2e6e2e283d51ffd1b9e4fd89fd13de12162c6890e88e7138c170c2e11736312c24286e70e32315c7b787151b421ba4277864b163211cc632816f24e51b9e5cd848518960b8438c8f6f20fa2984373944a9957079c5aa448598960b845cd8da10e321884a6687150716397454a805115da319425f84b9299613bc97d84850d721142242cc4b05c22e6c38c87151b4253343108e5d15da319425f94cb09e232ac92a84e90cc62754a6b8485239626fa242c2e11736312c6d086630e3253343108e5d15da1c541b689f709e2495427494d7135226fc4c882e705421212a6bc9f7216207fc2fe885915d653564e094d389f253460688992a99f30fc4cd4aed8e2a0e2c148836d15da19ec764921b15ca005443e8233112d53361708b9b18961c648218da10e2a319425f94cb2992474417e8c46a9971c6438a86e91b5e51a2a64c56f14c24104a63c2690dd5312e1708b9b189613a4a5f54c38e7e4d62081c10320a552fe30e92a9297952e6957866500a627344ce89c9080e163426b829f296f299c436869aa95b3dbc62b9040a55341f417e84f109de4aa40fa889d23ba17bc06f8b18a77b27244da93170466261a99ec9dd13de405ca1c4c4b98960b84310843109d244469de933d0b8a37a475a8053255e23744aa89cd123a267495586650b1a0a7c634840d081e52b488883310dde18e4a48902f1969444614f82e70b1a19942e28a6321da0f5ca5b8bf716aa18fc88854b78d420a9415186fd0e5622e43a6863f205552b6173858d14c2298c63190ed049a0f5c3a687470ede013411587a10f3e2bac5718a9f14de23ac07a831c9fff3ffc27b4e878b8a3a1a625cc4b17360b8417e84e9174e288aa4cd165277551a69458c3aa8c709a41644c4b98962e6c2749455a6e2275451792551a7622e45d78c970bfa07fc556943581da4f4618e8a0498972e6c17084e920861ad45d3d04309e213bca4c89070ca2292437191290596073c06f90b085c3138c17089d317362e9c4df93d11dae26a417389f5144e0cfc150896d126a23d467f87c71156032c0698d990f82312c27b53d185c22e9c4df8a2713a633fc45587c120cd2e9e1708a23173652ac5d3508393ea36745134ba785c22e9c5cd8a2313ea289c50c863b13a61b2436a88ab1b3213e406182fd11de0b2c27884ef290e4a64a314ba785c2274c02982e114460b845cd930109d2289c4e986c928aa22ac4528baf15c628a45019295063a0db461e42e189c60b845168b9b29721874a5f84e905c227ac4d78a09080e2e9c4e289d90666)))) (q (q (q (ReplayFast.packedGroup 6 0x12648ab45278982149a7d4c0951f5143a629490e89ddf0eec777406584d601928ccca570e922904103872499ff0a84364905119fd461e3a48f5b0e4a163c98751599fae0f6a895c69b221316e41d250af84a6096c60185b90d3942161b881ad21853e8e354888b169a2fec0eb82eb112a1cfc7a08891150a2d2415083331f3e034c065892912c223a4230840b14022e9c502440ba32a506c0f0863d1eb61d24333840b0e493ace04e809f074d2e9e32585ea890b10c4242804b08e6153447e893d12ea28944fc8a0713860a841998b251d663e9c5d3869f0b8a172c2e68a1d0c9617ac2f481d7078a0adc3de87c5169a1f2454f8af70fbe13ec7a080cb0e5a1e1c0a08fa325753e9e06987c69d67270c6e7c2e7135936b60d685b925f5331e2c78c93835a16f2103c669040e17f25d3c333054227e45038a2512ea23f42a683b70c9617ac2f481d7078a0f8c15b87c30f8a2d3458d8a8515ee1f7c27d8f41019613c444381bd03a226b431880970cc64e821dbc333054227e45038a2512ea24f447e8a1d076e032c15c87c30f7a1f145a68a7b150a2a7c57b87df156613ec7a08ba7154218fc2308f5e974f07a42eb82731ebd0ede19983b70f861ef43e28b4d14f62a1454f8af70fbe506c5598e771e8218fc3a4875508c319a487985fc876f0ccc15082b914ca07a40f09421076e18f48cc43b786661d2452b8bdb0e4a10341db87e11e82118442f86010bf643cc3c6c6671481118640b878d0a2e162c23043b7881a2ebc64b83b715661182242c04b08e612144eb89cb13b226cc1a48bcb1116351458883c5266a1b7c6e7890a890b012c2a68c9300962e9c3908485198e36b44e24cc785d63e9c8398a34919b032c73b919503c250840318749102a2332649c8fd127a28944fc89c314624dbc1508cff0d9222ac45288af1b3636643da87c91a060ebc53784f90b8a1734398872d001a034c3d987870fee0f6c030847f04f2170c0c18140974f4a7c5158ba7138a0ce458a4c6586ea19c43824bf991fa24f45128a07138628cc92c82a106661b341b98e51117222dc45e8baf0f6a1f2c681831d0b96173495d8f451f563de47504b25809628aa242c6f3252e0dcc2428a31141227145928bca890b1bcc9b08485121e22ac5fc9258974f28ac1758fa7145924364e59415130a324c4d9404b89d2012c632890d1d6652f46638301174d331e4868eb3198e52f2841c64b0bd250fc2f54eb388e63acc9f48cc71d67012c63284731d662f9481fc64b0bd20fb4a0b864b0bd20fb456185eb07c613c49c290b1239e1adc44f84570cb6130c81e4eb388622434888804a9d57192c97985ea98cb24342398c651d562dec18092789d573194486847305fe1b042a18a2f14462814950925c9cf713bc54d42859b0e0a12731c3c5008e0ff48844e619c72266a632c4e9198e243493c4aed83ee17aa486c04b08e61c6435e82fd00961c642398e9d15da012c38c87151b420e2c54a84730d7a473c74e86bb09d20db463285470972114c1e28e611ede0cc448689cb136626145fa90af1c31243638c86bd05ca27dc4e082a1121939866d084bf230e532a625c9fb189627126eac9fd138e28d44ed91cb1331012e274804a9a0b12342f44aef83ea44aa554c58d1d65243681f89928f9f436c391427b81a236643e08c011c560afa0c9d2c11651012e486804b08e64bac554404b809627ec50489411202276448685d1138a0a840c98a3524964a5c7554193809627644e289fb1412289c4bc8941120224342398c4b0d8220a44cb854313d628b426b882908e632242c5858f03261a7c13d883f10e2170c0d987cf078a0f442f486390d2a307c334908484f7101c6cc8baf192e29bc28d877d01ea19a473d41939912163c2c584d710520ccc15081930f9a1f8441f88710b8609ec1b683970e2e198c34d427b8366135c19982a10a9a24dc18a822d04f60e6c8ac8d050d3509ee3e3839f019609ea0c9cd99032638ac27b482986660a8406882e90f8d1f3e57784f684f7050414b8e6280972434239854d009627d450193cf115e340c6ea89e51936135c2c5858f0b8606d44c8827b060220a213dd3cf115e340c2e188ab1b3222c439f88a50f9222b46a9940b078a274c364896d126a26fc1508a6f0bd2398431c839507361f3c9f1827b1cc53756025890d25d62f946ea404b88e6420c025943b8e3a254a841c04b21064f5602989cd13b64d842c688ab175e50ea025d083121a11cc0258aa985fa20a627884ef29522a6a025c473121a420c554804b11ba25544e689b31392101c26b8829078a0f442f4863920ea22ac45688af100a354c681843d183e4f542e14193880e1f045d787b5057a2dd428d85cb0b9a032c0c98c9ea92b101c364935f1b3622ac1e38d99175e13e40c7cb750a36064ca4a404b921a420c55494af02121b249af88af1a0622ac5d788051b322294456833908e61534025818f1372398417389a2831f2c2c6a985d109ee3fa41e285e90c72413c0ad818f080e463426b8c1f0b86510c21e93d59b2252720c7cb0b0f921b244da93d5054229bc2e585cd0e5a003439887870fee1ecc1ed806108fe09e47c1818f0281012e364935f11562ebc50289c11fd225c44f387af009552be239890d21062aa42a386c105ca3984a60549d853a434aa4dcd3d0bd939863648e609553) (ReplayFast.packedGroup 6 0x1c6482194ad24a932f602585a90b4e0bf427884ef262602141c494a0989717342e585c50d3e0ce436c88ab115e36645d78d0309ee2c2c27c8b751fd214642dd80ab214e3ac24bdc8d912a226e44db947913823e3c1378c4b138a1c644bd4c4b8b9a1a7c19c86d9115622bc6cc8baf1a0613e428c8517198e02ac4b14485943e243c51043b7809616040c783b71406274c4df848517f338945148d3917cf3944591c8b9175e30f418e448593ea274c0258581140626fc3cc8a270e32410c51143b78096063c1db89cd13660ecc71289db1a72199480f8b1f03fe03b418e8b2310550ece17e804b0b4e16a41d99056876f063c242804b076e389469c8e2700a60bf480f8b1f042a006c0e98bd9128e037c08f8b570d821c74954913b28a92ba607685b311710ede02583b70e322ba4a5682fd23a23102574c5a70b521c647c78c6b13810ede02585a90b4e2ba44e283b717bd2ba602585a70b522ba44dc83b723e52ba602585810f3129ce5758b1118e6512a3ccc6c9163a22ac4578d99175e1ed46818b0b09ee13e47f4906d05520a9c7a285bd0e4a06d4373c76101a9134666a8c9a890b012c0c789b7090a38943738d3909a227cca5f82fd203e2bbc10a44d19c4a34e44fe83730b021e640ff901e890b012c2d485a7207e0ede17e83b3871208de781929a831f063c51283b31456171450e89d713f2281c2428581055615345fc85a70b522f7433e823713ae134451843b3831e275c24282ab0a9a2fe467f85a70b522f7451883b3145619f411bc64b264608dc8fd43b3831e27e44eb84850a9a16048768dcf076d0c5e73c8a2083972f9c4c7418f890a16042a68a730d3e1a8c0c7893513ea23d450189d318960ccc5748a292596394487688b9116e2ebc3e5831d0a2e0c5c18a83b31ef23eac0e58ea095d3169c2d48719014a2ba450c897b14452ba66358ae89897063c50189f50b02289c4e988f50d3e2ed44558f8309a236645d7851709423a02526c69f1dca28d20c7c18f0b8a1a8c34f8581055637a4526891d139a23744ed86651d4e1bf2526c18f12bd23463258ba7014e18c20c7c5a90b4e17142c092f7031e1c6452688d113a227544bd9056949b2804502897b23e5234646887190b8a29346258ea912f6279c3d789ab080e0a7ca5b83891979312e38c8c6b24a9293600a8019002e21d47548c891101234638c88d10b8a52044bd8829132525ee325867d25261c4a468c82910f9063e97b85a90b4e16040c789cd258e27620c7c2ab031e29340c785c5055623446258a1f17824c6a468c5c509a31a7c155935f1b363e0c455802b1b322ebc7478516831f1a8c99a945704de25ec2e685cb0b8a472c2688f83122223440d681b3031e3cda99ac87d0e722f7a97bc5a90b4e171434f858113ee27cc81f867d282a4cd44fd87190c964bda99ad03f0cfa27bc1558be526e627749a38407104e20ac5888807148a10dc31c83c5264608dc5354a73890a29cc4e98581266a503c51453358b52169c99a52f78e264bdc374533593a633fc5138719014a31ac51151118cfa27da81fc015003250c2526c2ff285a22bc6818c9b13be150c5f28a4d0d8129ce242858105564cd453989cd13b240fca1589db05fe4444a5f8bc1210627249508d34a223272c4ec89cd0b0227446419110a85750ac4ec503f8b02273499a89d9055650ac4ed8665297232b488894bf207e2752a15c5a70b521c6482b8c6b13a929ce1558053090a50fc99a85810b4e16a4a358a7314121c648f98c6b140929ce53982ff17ca4c6c38c9495080e2dd4634882f0cc61cfc389836d07123b447cd531b97be4c6c1c488271e0650aa539c2ab14e61c6472e8c89292b220463589e69103005400c8017110129ce17f8a1f149a29cc360546b890a4cd42d485a7287e515c38c946aa90320a44c7546b905221f46358992a8af20a44cb543f8b0250fc4fe83731ca222fc39f8ed1134150fe99a89fb0e3216a42d389f709de31ac00a9431802e225a9cfc33305422f9c4618980a66b33fc4e692c7939616048768349266a4e7c963533592aa247469f89d1266a22ac6c48d99285f29bca0d542197ca277aa0bc49309b550562d485a709e2251ca0584ef112d502e00b8ae526914f8e20687be8683206c33e8f96831f0d044558baf1b32018427c8a6f09ee1c943f783db080e063a15ec7490e9a1c943ca80cb05720af417381ec964b0dc449b4485809628945928a2b0b8a275c49e88fd140e27e417082ab090a27a4a4a93e2a80739dc9f48edb14ad4fa631f81e915412c9602589d719fe012c5128a0713ae0aac24289e913f20b84592884327c728c48418a1ca3d304148f451978036465a88fc2f5223d040e00d8102a1a70274869452d871214b27bdc1a51ef51a9627186a4a74319d4a1788d716d21c442d680850c2a021c1448637252612347ee511b804e446a017cb0b005d36b604e8daca21f1b14887406ba22a01aa9b8d2c929014da60389368a61f024ca35521f85ea487a747c03d1d1d351e2a18d469b6744546d95209807e500a8fbc6c923ed38c67189208a32f465c0ab529d83364a720a6c19d0299434e01290d28a5b1a042964f7b81223dea91fcbc1247d458e03a916292ef16ac4bb42078b9a081a97dc01928ad2b762778adc960f1b2c58352eb8d8e155294bc67d286149762f99370a2af)) (q (ReplayFast.packedGroup 6 0x18fc267840d14ae1d243a287eb17de1e844138859012e08ac28c8a4101e201325f7c83319da2fba674c1e70b8a2f9c6c48d990f461f0465b802f280608ac06891a8983b17145f3890512fa27b46418ce10b16163c401880116922bac5539403183a464c69b4ce1880e342a65ecc252012146264fc8710b8a2f9c92e8fc5145e163487688f912dd323e36e89ef13ea23944ae892513e627f42c68665267a10c44d08fdb05ce0a7c426863f18ba1f8443888b90d3623ac6328f370366487262ec665109a18fc31e829f05ce17146c487a3192e177404b8b81278a3c6c1d583d90fde1fdc3aa872500c60ddc152834716a921364268cb490b706d402381188dbb019c353804b0e320c64a0f8a1b00ce1a9c02587190632507c4e080670d4e012c38c8319283e18e436e8a04905f36645fa46dd93ee495441787e1107e288c38c885b13ce397436e4c519b2226aa5fcc2970d2d216e42d8c8897cf00f401c803b18911b76a698819103e2a9c53d827327562e249f48993036a1b742e1485b8b02216c3318da0905f49546c48d9914461c642ec83d513ce32d45fa8e5d13011b760da8cc70b7a3cdc2c083471be61c5218cd4110dd1019e353804b00ce26fc4de89c510ae271c4e08a510ab60ace36e8f8e80cf0acc38e83191412289c4fd8901128225e4a5a8a1f146a492c2e290ed292e31a44b7840d0f822ebc64b882f00ce2ddc35080ed03fe397416f89971dba0b9464e4b23a11a2eb461442b38d4e012c1598a2d0ab629445ef86dd870e221a159c6a700960acc50d855b0dba221ca208a51964605448644887829e14349be46dd870a4a241c3801925b50ace52882b3069218ec44386de856718ec36e863b1b1232d44d18baf1b32362427c8edb14de3fa41594b918cfa424a528c6a7009627dc2ad897b09e22944591c67d04864a5c23786368ab711b433d855a94a340fc0a784ef0a1a225a4bdc385284925be2e28c69081e20fc43888b921c6319447587551eda1d22417c5c50dfa22e46c48d9920461ed49f48e7722450c6641786c5265a0c6450c92492966338484643198632423431d888792de22aa18cc31927e120be51489fd128a25f451083490c761b7c4558d891b3231749538b2e85670d2431d8f7d165e506c45882b30e7e3aca3dfcd43296116ce2d9883e8ab72a5c9524485991e0b8a1fcc4f11c8213bc43f43b78e021bf41b686631c810c662c686c5176a22ac45288af1b322ebc8118ae31a062c2c5378c650b7636b42de42e1a4fa0ada127d3f1140108de9f989fc845f1b243668a34831f2bac693404b8096063c4e189d7144a281c4fc82371786496411785c5189628745158eab146108be4e18a071466496451289f90d9a0dcc72888b711722ebc28b831d117a340c7a288bf0e7e36642a68799146208bc38f94ac845f10343e589f9127a25d447e8a1d1cee20cc15482a70e4a1cac3a48785066a3eac18c824f045e0e8c0d68962846f012c0c789c313ae289450389f9046e171450e8a2b068228c462584f1163a160427788ab05c2221c6cc81f529350d0632592f326fe3aaa11bc04b031e270c1a08a31046e52b41db8bdd0e1228ac32584b328f50ede025818f13860d04518823705c23aac515423780960d0451883b7031e270c5158e69046e012c0c789c3090a0bec1fc44b38ab629843708e48876f012c0c789c3068228c41db858109660bec51583f980a2012c2a482e1143a063c4e18a25140e27e442189e90f7e13bc5e6842f012612ec25a8c3b08b201cc1fc47bfa08601442b886e10dca4d6c0eb8d1114c629441e28bcd208a1162259c04b031e270c2c08a2b090b121441784b30f7e25ec377482fa086298437086e5059234440f88a5124e1121682182cd0596344482086e3278d0ede025818f13860d045188a2b20860edc11bc70d0b4e16a45ee823705f613c44a38adc876f063c0258a25138627e41a08a31140e28745158c8313d20b841db82fb132a152402889ad053e13bc5e683fd085e145c261882f172231421dbd043090a0eda4bdca4901be31023dfc36128fa4102259c38b05ba03f4620448593ae0a9c1549043127a23f44fc8485289613e41b0904106be1b940618469059a30ec8d092171881121640c8aeb153e20f428c8517198e16f420681b5193d0ede3db87bf102e0ff428c80ed05be0b74146838b0e1601a470684b323a90ece7a293e50b790d060c7804b13f2275c50389c3144a24f44ba88fd0da61b243cc8b1d0b02162c2c788ab115e0b846cc8c970f6a340c27b84f905520a9c1e280c3076628742428aef076e4a94a368340890b0f144ba88fd140e27e424289ad13d2101c934448585f626542a48051036a116426485c2876f512c577914525320da48a4816f254a2cda1d9c3390d920f3c6048ce91481012e0258581031e0edc1d989f51406274c4df8bf9137e16042d385a9014a09bc6cd896d126a289c9e788ab115e36645d78d0309f214647a28cc70b7616f405584cf036a396a1d9c3b70d3e012c2c0818f0b8a12144e689b3139627444ea83b313b6199469a86fd13921874755916b13b112161db85c50d3e012c2c0818f12f6389469c8053090a2f9ca5f8eab140a28bc591930c97cf389469c858114022f9c5104485809617142c0871d090a254c30e9301294d25ee02585810b4e16a465e897a9b37) (ReplayFast.packedGroup 6 0x21c47e288b9107e1f842c68c2911d63194871839721da24044d78941132e133c8c18f37068a2282431c97b1852218a136c3af122600bc353804b0da622e4438883f0fc2218c5de8d270b1a26c44cc8e39187e0a7c450836d0c720cc419483270dde022444f8a6104da0b8a693cc63117221c44c08999187e1c141cb863913260db42648dfb248e29841f69164977b2384490899f13da261c1738c3f053e16344758c65036a1a6c87685311e6d218e7e285d10212327c4bd82e7187e0a7c2c688eb0dfa3194871869b21da1a7c35084cf17ce020c3aa88630c9201743028bbd0fad33a639c86a11769307626b8c1c904b16344128cac993b2f944f54c1da3061a6a1d7c913005e32741d789c7175e16345ba89b511b224644a885d11336086464b8f1b053e2ebc2c68517081a103c5ba831d0f4636640da82f301de45c4693895b1d6208a408684fa92f72f944f643af992e244c64e8baf005e1744417897b075e101c695860301da07fc67443af8ba220bc1d7897a903b10349c747d78e861d2402681e304551dc65f29442875f325c64f8f1b053e0b9c5d78fe91b322c2c3d185d109ee29bc1d78d55103a1c943968059035a1d0c3b8804d01ea08a43eb895a92f736644bd8b0b133225244c0858d18393276489802f193a366427b84f911b224644a88c97175e20142e883af13363c6c6e7898317ca26d42038b751a56180c2c5858f0156256a6e7c1b5018e20746b7c4071c51207639287ef1d62456426a881c993b1a9c025802f0dba32746b78baf07060bfc5f282dd25fa27aa6b7cd992899327601789131b3229bc5d78fe909ee2fd45858edb0d4e012c64b85d100ce0ebc64e8d55080e180c0ff82ff182535562e88eb11e36327e5f2899e993b325c1d787c11302252478d87251d621d243be86a30c090ebe20683af0bf5323e076917c92f72fd4591899892df16a41c38714922700bc353804b13ea26dc48987e110e222ac4bd866512de27f24bdc9a1053e1a6c9b98be513420a7c34d84d5187e26dc2e89359068a0d1c1a48c8e92df1b744b789fa922700bc4db897b0d4e012c4fa866513fa1b7448989fb13420a7c64e8be513ba41e460f4c9d86924d6483b87de98af0ddca06497b805e1a9c02589f50f82315c4fe901113ba25ec369861d0b1a325c4db85d113420b9c14f8f1b193a2f942c6895d11ca26240da8c9f068a349c1a38c8e9a4f13546aa85bc993f45bc1d387dd15c6299c4758c6512c5327661f886d13ee2b8c32587050bd20db41f69246991f2574472922292f727f44db89fb069230a44bd88be98af26dc36e89fb1226268483c8c3e95831a5c6b783a692f71cfc5f2935892df41d4489c63913ee2944708897b110e40fa36ec7191ede315c8da40678c82135483c8694805f1b740178951123223644df89b9137a51e44e38f750b1a31a4033883f1e8a25ba033c8d912a22ebc64b831d16ee03b40ff82df1336244c9d88f1b22e24e52017c6dd00ce1b4c353804b191e00bc5108a1911e225a450092492966269c14f8c1d10e222e434b87050c72286c1b6924709de4f2c5604c1d853e0b9c8768d990f822ebc64b85171e36307445d88bd117e354c681873f0d361a5c871922322a614c43028375054a36b260ec8eb18ca29bc4b14ac189e221d20d8c58d0b8a31a4206840f1b1236645d78c9727d232dca018edb063a4ec478d874d148203cc395406f836216f2017cc8f0dba00bc47489611252280c50585c50cca01bc26b8ac10c7a3da441f88710d360e5c2c985912716460a1cbc8b910e220fc1cb85c080df00bc50186dd1416199464780670d4e012c03787e110e222e450289a305ce0a7c426869b0c7213bc60e836d22121c1260ed24710a34f2c278802080df280c5058665125225844748d890f461f0464b93e913460b9c0f3829f196e3c6c56a822b079e475c52b87490e8a1c9402682a5193900be64786dd0d4e012c42888f5126a28a42c690ed13520a7c0178f69107e21c460e90e3183e19b43358d26805f26a414f81e705ce28a42c690ed12da24d447a802f0fc220fc45c90e314463074336866b193e349c2ed884b10a6215454f8af7168a1ea457f822b1b9e0134068806f0eb63d7a6e7c9a905ce25b449a88f50e861d143aa8a57035a0d149ab4d278c7e1a349e1894a993f28a434f83b723a5307645c8871053e163447587050d3630fc1ba8b898c7e3cda017c29f03ce0b9c6c48d990f461f045d78cb7005e08ac28b80cb01a201343a18745210245741d585dc872f1c141cb869a90a3171464786dd00ce1a9c0258be710a22e242c6866521da320c64f8bef907e2e544b74b89983a10c45f74851961621445c44c9f9b121e8c5c48c9f129a0b9c7f64c9f992e2ddc0ff8baf063a03b464f882f130233a617f82de993f0b9c14f8ce897df17145f386d3060a1534482897d13620b9c14f8ce90fc220fc4388c9f17de162c2c78d270cd229043f68dcf0c7a18fc3468df3a716295a6e7c29f05ce171465a8d911096214c2dc879115ee0e9c6cdc2af09f1349e14f82e7109a1a6c31c85b9074e0e94198836d0dde3734a098a6097df0b9c14f8ce9107e079c2e28be721da2fbc33486671a4e32d465b93e90d1a295c95b85c09a4f212c42a8a9f0f52145c2fc822297df43b4173829f19d221c40f385c517ce2134792869b18d2))) (q (q (ReplayFast.packedGroup 6 0x17ac2f48cad077245569c286109a0b15ac59b84891a09064e3258ba7032617a251ed28d24aa28f436f514d870e0e143b84a3d947a286a8a2c08905b9448e7d38996a1e3289c50f89c5109a26ba6c5c5c51b15439e4288b84a1270ca4193814902a234442005079a08a0cba83bc01f1e214116278823f207313bc046501189e2041c56e5009847a413c31a4fab9ede17a42468076849f093c5014fa79322215c4c74f7d976a27027b7c5ed04d217a27b6c6c51b393da638c8f5f87061c52784c9bf138e271442b89bc9e0701cc03886609dcb0a3c31b4ea191f224e44b88a589d0323c4498896914b139e624c865e966703fc17f8b331e1939864fd8997138a287c4d7801313d5396e6c7908c850b0a144554e4981a2046a247c45708aa123c26d4e2986022dea0f6c79303d9389e73089829c1b2724794899c9b9f52243d785c09aab52243d785c29a1b279c4c98de5135533a6377849b236932b62f486ef07ce46d2017c4e9005d327e13381fc97b309a40fe4b8584d60daa18cd41f06312cce04282de9647010402182de95eb0acc9304a7796661b6247bc237143228a4513863b10ff13e45c28d9e87f32884a598c2884e3150c4f3411f93622bd44cc402f823e1a9c0258271023e281408f8a0b140600bc353804b10fe0fe4127487f90fe0804591411f91ee047c4fb44639fd62282195d48910f5047e47b832b0d4e012c0178c9f195a196417e838318262c7c53b801b003e074c0e78bd9290e0cbc8978c470b4e118c2b0811f14e21b0425c93ea94ef00bc353804b193e0e0c58f80ed05fa304c19588ef042a030c1478a710b0229da656c3590e321bac3768daf14c25324132914d0801327e47b832b193e49bc517928d1fe6163437e88b711762c446a98d9f2565327e64f802f0d4e012c1ac88f70af60cac17e82c903e207440e78a611e1244d41968aad16e212341b6919f0ace03b424984c707fa146c4158baf150a22e45178ff3195a49245bf8ee0993f00bc1958c9e995b3fcc3824c9f85fa414c27794a491ef1a9c02588f70ab729442ad8c9f26fa1dc264fca51002e4a244434237846e27d247bc6a7009600bc19588f724862c8e122801b06b244d419681491492100498193c891ef00bc43fc4f109de23da428c07300e2197a195c02f0d4e012c1958383163e03b417e8c1303fe21fc278885109de31049c2948715de2f942d3907d14e217bc33186391446499442f8c97102e21c428d8407187e267a489c1f527f921fe17e94ab15de214617e84f120a613bc020432b87f21a9c025802f06561c744a9861d145e163498243f98d4e012c017832b07f11b761808563a25a44bc16581f701be01da1fcc2fd18821c74980873a865708041ac82fd25522bbc16493831632052481942018c964e0c04cc5ef013217aa017c6a7009608040178271940a294413883870ab647ca138ca5121e2221c8f9402f840226e4501802f141609c43328a0913de42344558d9917ea262c4528ae30d8a24a44b088e90dfa1bfc2c9859106ea13c45208be514de277c27784f700420f1c0de8c0884e3080401786a700962814325827125e21b94530823d24c24c0c159c563065509c63258aab09de21448da4201805e1a9c0258913040226fc1388a2314a20acc1c380a50cf611b454b91d2856729448788887014909c6353804b14520acc1388a270d8a2ed44528ae3165a230414083ae84e3198c7f9864b0c5e18c4234823d04e10ace51482b31646289a159c2b30af6192c27784f11a1a157c23491b685670acc511431785463ac2159c64b0c6209148e942018d4e012c01782010566244c18b83f90db91dc60348d01109d0fe6353804b0cc61dc44e0838307f11dc643f8d99100a2fd45378c9f0ee2252264fc87f175e3fa433386690cc6327c4318518993f0d2469281ad198e064441e884716221cfc8aa907490ff198c41f88ab20ea1a342dd88638b0229c236ec6630dba28b2412c3451e6d1b761c184f109de3904447431792261a9c025802f04020acc18b43af8b1a423463188ab115e36645d78d0314de3fa418e8cc7172a349218bc6690cce19944e383171b321f045fa899914de13dc76d897d128a24144bd8c89231a0f1c2c7934d13610c5e455886285671b7433185d10cca497418b82b30c5e18c4960823d048a29aa159c64b0dba18745d385e907da4bfc138d1b5273909b681c824884031a9c025826d075e21c4100899b187e270431c8a511c220aca100c6a7009600bc13686dd075e22ac438883f1226080413883490db2331c34f8be7195a1df42c5885910be2bac55d8b0b1db646349ed8c1c84e33ca44d74201805e09b41d788ab10e220fc3f089130d4e012c13883490db2331c34f86a10e72209439c834900ce45fc1004825993e2602100cfc517ce0b9c14f8fa70f8e1a6c1d38027019616e479b8a570e9231a42308745081a218402687250f520802138c6dd135e27ac64e861d132e0a7c61f88a10c720cc41388a5a84db0ebc45c802f0d4e012c13689c70b1a30a438289c513820db432584f1248e13bc9e5887e84db0ebc45c8871104a09b2431ca35069241d436c8639145e439c898846d0ad2467c286482589ae209434d829f136109b648983af005e09b44314bbd946a33a44cc4863917221c441f87e110c62ef451a89b11332349e1a48f00977b) (ReplayFast.packedGroup 6 0x9bc4e083050d52224c6818b9511122a7c4458aeb1692495437989f711f224e45028a1b144648e476d85170a324fa42078e77081a1d2475087eb01e633b43924fab8dda3eac37452c387124d227f6c9511fda253295bc67d2909301e6038984a2bf01948af52b5943e2dfc5134beb944e26fc5f589d2a55318647b75243a4fe490a953c1ab1e6d4a5e9dd904122bd49c623f85baa4d335cc37752658c3e014422952618e42456a923c9c913a234dc4e65243833a1c5a79ac1f71e6948762e593e2a41f0bec16e45f183ee17c28fdc943024d3fee0d6918295131aa45448cd09f5736bc7fd488d87160212428cd05111a17a44288faa88934a7c22451f9983e26d28f2c1b30741477e0da898ea3af0e240884c7f935e287c4ec8c7f1389472e0f3833305422d5281ed03d091d46a69a2898f1142269a8c9c08905c5462e4d9947925c226f28b2c2e7130135566818d54a2b3169c2d48018a2ab36245975137802a006401f50bd99ee1702833c40709ae52da795d06713a52ad630e8ab49c6b19dca304af595363c440fc807507e525be8f288ee916719e431b43f7805e010c45980930b520e1c0a7896f1ba61c6471a8329065e0fdc57a4e35829e33961c38ce49167010c01788b309e238d2459c3831b62084468c8c131166183a71ac043070600bc71a8f2b0b4e1dc48ed86b5022138d6021802f1c6a169c3b886811d05424e4d792c313d541e64d089dd13e637944c45063843a220a822c301118d3db64378d9082e705cc0db4f2b89e200bc0218e7b254a006474fd1f9010d39ee1c28f1c9c6b010c70b802e9c47124426d4e178cb238544438f1d0031385633f84230c193396048826c97171b1467286fc8acf1304262860c80872e2c021802f09de13a42b38e151c2e02440d2832f0a1a074c34490629c2f005c11f832f110e0a4430d84291c69385627484f109de388c0214df58db218ec721426d84da0cba5ecc2870516183a5c5c043005e39ec1fd4b37987e26c257ace17166e25ce0398e148d0753444e0415388da1a0a021c15312e6010c0178211041e0acc30b861b0d0649bc94689f7145a286c36a88ab1b3250da341c677152d054e0a98973005e1a0c274804306da084415986170c36083c54a8325064215840ea86ed0dde1ad413482df0cba07f4076849315ea198c26383fd13ee28bc16a8f2b27a12bd651789f714362bd437f88b9175e4f4257ac69f1716279a54ac56b0ade29848da823984720cb24b9d2a50087054c8cf804283273a7c4d84043805e010c27784f11be9010e02184ef09e213a40458192924f13bc2788658910f39fc0428a950c1d010e0a9802f233e010a3dfc2910d111a0e89b9493048a1bbc19681491491010e278868309de01046fa804306321ad416f468389de196602180450c210b568aa8a1a841f12fc25d8c32832713bc017929b008a249c5ec92d90c2e25ca0a9c4e9041e02540498193005e054c30d841f014612e416a92a5003e2f4489e42d5841e00bc0a9841f09e213bc8224153841e00bc0a9937709e20b5421180450ac20ca41978e1707ef074c80f42d583264ddc01782d5145e28b49468d9f115a354c27884ef011e158419781d30c2a198c9cb42d59c1e2bd43df4153841e064c01784f10d0613bc04783f71eda19640a9888723be12ec24d912d2125054e0c9802f041e1a0c32c84ef07ee13c4047888723be12ec24d856b029201dc11c832705aa08440a94887910e00ba7b6c02f041e13c40c9808f20f212ec2b58f6d06b2424a7b6d0bd0c123db437686b505b542f610882b2a0f3083c278802f208b221c0474f6d86b60c8c8d54a9393fa27b44e389b11332004c5104887842230cc6d882db097e4ad2341c4f10cee13bc720808e841f1a0c2788193005e3db43df8a930c36221c8be841b1bea083c2b090bd0d11221e2788887118a006400b804517b12a4e0c986831eda1efc278904522d600bc2778df522b215845498688a08b13c40c9802f110e231400c89729edb1a0c278871d005e3db48b2861b0d7a45f420d8df5041e1a249a09079208a052419382c105a945f6308860d051e1a228b2d16522d713bc214516589ba1a0c0c98f6d0cb213c4277802f1bea0fdc8ac868920f241149a081490ad20c9c24d94d69edb13c40c9802f110e13bc4b9861b17b201147208679002d2f66907934292e710a49a18679207e22049038bdf1eda5102341d377032600bc278897317b2186c2778df5041e1a248229341064e0d6c89a81fc841f183c10781d30d06462a5ecc02f12e613c40c984dd09de10a41fb8df522b21a2483c9045268215a4674913517b1456630a934303a61a0a57ac56f236a29842b88a49047a2bd24b9d2470ca211a437789730ad5455668589e6a023280451092490a2d39fe308897f0c19064e274802f0c2e064c1598e7b84224a920c9c02f03261c7473d8ea909e2185c80891130122221c3444e7b805e185c73f8abc995b10a48aa8a9a832700bc30b8193012602541598cad083e46ec25c913d07da4a948da8dde9a0b12fc25d860c995b13c427793851cf50ace30784c30c21064e0178617032632b410082b2995b185c9bb8d0502922c642f48cad0ddd0ace18c864b174e4564372889f056618d28acc64b155617a4656c3ed2369064e017861726ee32b41008192995b13c468281491632)) (q (ReplayFast.packedGroup 6 0x39dc8cc8749054a1fac51d50a786b244d4593814902a2233492781d320c70984124458f8d5a225439f8889153e0e0c2c781ad0a3203b40c892a505c60e841988dde9e670d141cf4e9f881e3a7a70bcfc516161a5c34a90a72305169e2d38a2a981f224c6818889153e163c28c81850b81169e70b85a71cae3cca2d3c4f1181e102c1be84ef20c64a9404585a6a0c7138c10881f503aa4da41254f33981e138c356888b1122222444a8aeb169a354c54f873f13ee23e449c8971140a27544e0948f1db63d044d58ed11e6607641b78f5b1e6e1d7ca384e179c2e40e617a89aa9c2f138c607840b06fa1ab44458b4d1c2e4b541c589d513ee418c50d9039138226ac8f58993210b03f490750638d5a222454f8efd07161c5c3318181112a1cfc4488d5311162bac1b788f9143626aca38911f0c7e3cdc0d990a310f540e646189aa9dfb00f401c851b1251385e27186ad112a1cfc4488b1b1aa6222c5758c0f0816127433f871706da4efc4ea89f71c2e316c4d588f914360a7c91591eb214a39dc1d28331066a264c3a68749035a0bec3a387550592075c1158f61183a013270bc6ad112a1cfc9df849d11162d3457588f91272286c4e0948f214a07841508f4121b651cc9f045a7802a005c0438e170cc618642d34e9f8b16145a62dc03d0072316c4944c0f8816138c1be8a71070619fc3b8814f164e0cbc13681d31b62304c07680fd05ca28ac60786b09adb06d44c34a678cfe4b522d3cf9711021aa426b88911dfa3e6a1bec4e306fa169c017437d88164adc1be4a51936a342c4de47d99396274468589c886fb13a4502840b256e138c28985a706fa012c3ec86a911162d344ea8a5103ae523c0fa929a94a3102c94d93410e2e0a3494347d988164adc3ec48e9961623a452047b98f7251da3ecc5a709c6144c533837d0096024404a840b0a9a288c3ec948509e225fc1c488cd85b651bc17147d98a261aa44488a8524aa222454f8ab31fd2222c5758b0b169209bc5ee88cc86fb2944515840b21fe0a2c3318d6d0d52222454f8fe9112a1cfc4488d5314a20c1413786f31f8a163c2c580830fb2296c1be8331270d35b63548889153e0e1428c80ed0122025456e4bdd92e2286c4e0858f28062902534cc952451299e271840b22225212474d0a5277e460c52b8335073d16a619a8a568b4f102c8d845a5853e4f02205c4e30b4e16a4205915900d2005400b80450b4a418c01748838c2e39fa2d2c5a90b4e102c00b9159002a20dc3ed80350b4a47cc271903f0b022f7447480a511062f7c3b8905718961e643d8c2a121da2f2c1758333111622244498895210a1ec45758b4d153e340c39f82b90a32145c065840f1a4a03d41b7876d21b64b1a441c40b17ba23a42d385a9014a1aa44458b4d0ee2005c00a915914ce5104441864b068251fc0eb916a94cf138c2d385a9207e1dc482b801722b2005441b80351a0201a42d291f30b0217144418a671f1e410c38682e294cf1aa44448a9f0a2e103c44a873f11222a1415082eb0666118453348e9881623a2483c069043a4b52474d1590b52169c259c015002e3a7a205d2db0816138c01784b311ae19f4109860f0d6a476a3fac0391a4912ce271802f0cfa16a42d385a5051a0a24443821d0c6e186c6b6440b89c616943fa840b25b6294402592f709c616943fa92db14a24b64025440b920e1fd453492db0966138c2c08a510b4a012c35488931a062e5444a873f11222a144458b4d169209bc980803d2072280c474840aa07300f435488931a062e5444a873f11122a7c4488d530a3203b49619303081e40e472b826f261a3d04982530d98f23492982c1ad06e217041d286930d22533a81cc0a92071299e3548889153e146444a873f066620a47a08a671f3d4c0e3548889153e146401e88950e7e22446a9826f280a26fc19982a110523d047cf8f811a4a26a426784af1d5d4c0635488931a062e5444a873f11122a7c4488a8511162d345a48517140623a4494840b93723d14175833305422fec7a08f9f03ae032c2058a0125ff192c8b5d37f174d102e2e2840a94d34b6c27185a50fea1604528804b0d52222454f89cd0a3203b496184ef2721299e7c08d24920f4b6c52885a509c61fd402589f509c6160413785a513de29444e584b30d52222c444889514ce2d3454f873f14d112ce63584b3071219f42d2947b263213c4277820d120d29a64ae88e5136e0bac19982a117f60ae47a08f8112c607644d04a67911227bc2c08a668feb1fd42d28a0725b629444eb867d0b4e160410983890c2a45ac1fe8a1d135a4c644e18a6911851fd6354838925b6169433e8a510b4e4bfc4e682130c2a45ac50093190fe94bfe96d8889153e19f42c0851707fa3cb297ec99d255641fa8b5cf1722d54bde694942c8feb281c3fa89b89d8727e44e589f3136e3b0c4d052dba5b64bdc271802f0d02185c74152f7a5b6286c27183f713aa00bc4d592f725c2270297bc29f05420ccc0f382e712562d54516836d0e320442978c4e313ed4b8617e91daa5b728ac2d28a0525b316a42d385810d52222454f851901da0e2456e4ffb89ae100c60f8ffb0b814b1e52b9239a14e16ea466d23913821aa44498d03172a222454f8891150a222c5a68aeb169249544fb88f91272281450d8a2313aa523c76d82eb06660a844668f9ea473) (q (ReplayFast.packedGroup 6 0x22c46cc873f09ee4d441a49358806327ec4ec8997006227121b3c61701462a64441424b810e008412582d589c600bc30b8e1505662a6c27893848497138c010802f010e185c27784f11959021e043840b18b2008404382e109c60fdc01782d50c36092c3858927042236c480f80ed01fa28b4142943285ab0b8401084e30496198c1fb82d486834b942004313877e10a216ad28d089221bc9cb424b810e102ca414087849613a4043424b8042138c017837d08162d9c96a408786260084271802f06fa1c2c043816b8c36028a043c4e300420fdc1be83130e160b84017840b09de13c4043808f0422083c61982b307fa1acc35a894305be05ac6a1824b229207540fe82cb018627dc27c881f100e0b520b5c56b28d205ac94e43138042138c017837d0816299c38b42e18816008438c87150716138c010802f0816368433a871916ce0df496a402189d2008215ec9e503833ca44d4402186fa102c27185610ab600840258dd30cea1c4415e846d1c1e519c31b81230c2a0ff420f89e9103611b431b822d06da275c27189f903820d043708d0b138649cc40182a1066604cc99242bd8ac2156c20584e30042012c1be8778838317c450e414195d62d3417084f6804315842058021028219ec40d414da80a2faa0a0c40b06fa00842ad91ed09de2b941c594288043158401081410c9638420a0c40b06fa15842ad80210682138c15e84731d8605044e68a011372280c2e28fa28283316c1be8341093a1b4c379854d06ce102c1be849d0cf61c5c1b683410d52222c57588950e7e053458587cb169a15340a08951137a395c33d871706da12740e086391c2107064458aeb1cee225439f889104e6303c474414185d60a8476d833317f63d049f090db277e3e7c14b80cb1eb629040e08b3102820c4a0a6cb0b12da2864a0289bf1cee05321b3c6a911162bac5858889153e22445428b4918b625544e989d1136639dc17593e91db6018c3a487510f761ee467682a5230e1c94334881c857b102c1be85610ab600841a0867b08da1c5c388836d1c1e0af431b86e1139a26e4116927305d60a84357833302664c9a1a0c46d0cf6024ca33863709e229840538c7124e50af62718561004219ec205855b08da1c5c388836d01260df470794670c6e2924370822d20ca029c2789273186631c4099927702d60ff420f85450d52222c4488889112a1f2c4038a9f0e7e146c07692130fb2051452882a106660c4a0a2c9b71f622622010c5610816156c1be8145139a1de423986a911162d340108341174e3c544dc402189c605142b0840b06fa1de450186a911222a148f9838b0e2e198c2ad84731402171489f85fb03fe0ff490c84ef00420b8c07e8bcd0a9232541b3844f243e268a0a2c5610816156c1be814509c61de41a08473174e075c15e864b1a9617a215ec9cb094a26da0a2c5610ab62334331840b06fa1de4354888b1122222444a8aeb1aa62a7c39f885b18b62c2c0a2836d0e160e2c7e2904320ae0294a208ec91d3e39dc175814d9e823b6c8c193e0828b1584205837d0ef21aa4445885b18b622445428b4d0ab62334239814d09de10bc54a88d113a225a40c086a911122a7c74f8891150a198c40e888b15d62c2c44a873f1126340c6a98b4d028a11a43139221037a157c2b493bb0dde26f419882eb05423b6c5fd87b10396385c85780fd057a069c0d48500828b05142b584f12926022a468c66309c634dc89f81ff24320b8c04580fd0a922b745e68c9508d218b4313836703aa113c0eb8bfb11a226d25e6d49324cd2b76923805117992a561be8d0115b90536205837d0ef20294277814d08d2189c79588d18abe4eea0a6c1450ad6524c8e94145828a0534524863490b7138c2b0840b06fa1de43548893168a2244542855b119a198c239903f13ea27cc1c5913f1b6e50e40ff85fb07fa13bc17182db01da03f417285491312216c5e648cd88160df43bc847309c61c5c2778ae5071610bc05286a91122201c46688d1002a40fc89b887514d2338444048cd8c6e228c83247799ba619d41c580868be3192ca23907d11a1156e2ad8561945615842f8935d0ac228b22f8c5610816169e1c191ec8ac328ac2b08a048b1f42a474a456189c6169c2b08a2308160df42398a95093a4bc435488950e7e22446a98c5b12e227545ee88cd0be21de438b836d2072163c4d58c3f182a48aa2c7c6690d52225439f88911aa6163c8a884d518a12336271840b0b4e15842398a2306fa2a5424e92f113aa2f743548891150a222c5758c5b0126495450d84f11cee23341b68bff0bfa40e4354888b15d639dc4b888950e7e303c47482051355303e4498d03198d2ffe4b886a9093a19a481c858e919b1c5c5ff88cc97bb25c4354888b15d62c2c44a873f11222a145a68b4918b62704a4782eb06661ec40eb8bdd265e17b25eed25508c22f723bcc4e3261e29842b8856f03ee13c43bc4a958d0e4a8c38b45f1a95a298437085f11a89163e44a873f11162bac47488950e7e06b46bb8c0e8ac3281427185a706fa0e0c2058a7124fe429c51186630d522244542881d1aa63f144458aeb0d0e127425c84bf060a1b4c379854d13ee23e449c89c105d63b6c2c78e170c7243fc9ba8a950ac21bbc67491b508ee0fb460e89e6a1ff1aa44458aeb1db624e447c8891150a2d2492a8a1b27d2) (ReplayFast.packedGroup 6 0x2f7c36380cd091e187443a92fb1f3617146eb9027115a0f146a9840108a1033601a80210032005c00a8b3323e6259c2c187411102340403485430a7a21f444b8c630ef900d63a08881002e005400c9207019a02943328015002e00643a08881019a00d405240cd8c36196201acb3323e6481c2c685f3019a1bf445c8c970069033600c8017002a1b2c4b68844806b2ccc8f9881d0b1a1d044408017002a006441b87db006a340403486fd117222dc45d8d891b322ebc6a9851910ce2ab47c7888310ea3c9467693e9106602cc16f87251f360b9417f874903ce34dc066887c910734040348aad1f1e005c00c8015008a00fc30e8be5091e21f429e8bf5112d219e440801700320054022803f1a0201a42e294410c3a123c2a1853d10fa225c5fa877d955a3e3a3a0cb3323e6219c0528741240e163433290170efa1a7c69a474190ce029426b8b3323e600844b385830e821452433c017002a006443384b3240e2ccc8f9858d110512ce00c84b29107005c00c80151106225c47d8eff0dfa1b2c8854883802e005400c8045110621d426b8b3323e613d48e388450042010c90388490b1a23ec3668eff0df920be417883e96672ccc29d887d002e006400a84e1112e34040348aad1f1e034429b888109ae20dc3ed8f9b036a0a7c0248bcf0ef6361c6a988070fc220fc60f8f29087a228471c85c10a020974140834720392cce00b8019002a138444b80451a0201a42978b3f12ee1dc45568b3306da21247c7823310f92cfe00c8015002e13a40228d010b6a14ba0d5c3ef008206ac59f80750caa35042f781f90dde0b048294b3f8356023c045808d07de011401f84db2412114c29e8619178611c496a864b0bde33a49f641ab811e022c04683ef09c247cc41b87db006a15b46c6857312ce09347b78657255248242c1861d0bde029429f8f9b1f2e075c0fb887d25923e3c59f86b1107e222c44888890b7a01bc2dd8b4d150a2a7c0d584d517ba048479b8749081a081c392521f88be1542909c071047a44ea901c019002e00544608b0719eb33d48f951ff8e3a1afa8edd03909ed474e4f689b509ea261c9de804313c247262c38c62a30b36bc607441599623d3c2f98513230a278c510898f134e135c36585870092326c41f883d100a20c4798843d0a9e0f441e384a7082a39643fd5187819e13e28c2ccb1230e0f548c284f713322bac2c38f50a30f3d3c658898713da161c8c38c5ea33b084405b511b8d96446a8c3c5870d9624844ac883f107a20ec6cc8ae309ee13e41e7911ba2361bf28c2c3d509ae13dc40f8aeb100e20f47988ee5136105ce1808ccf1e1a06640b9516b89ae3794798880b100a1cfc4388e390df63ca28acc9f1142a437c6ce51518842328c76a84b922f944de0288458a24b125416792e50a1e15e27a5ce1b224a3d2a665cccb0d5144be06180e309f227f21ddc06502fa17bc24a83bb263a01da888c965004225f287fc6c7001202b49758553095312a422f4ef99df222f2869ce111add433e14f84d7009206d42e1883f10821e8c4028d5318da10f42fc8faea01f1b14807457d80e215f2857d4890b7916a619b85a8a14f28d42c38a14a0fb161c508506f9fba18ba77dc1b51df616f282bc21116f32de416d496fa916046a493c4ef124e084464840b791de02dc4b7503f900a3cc281cc9eb07aa287a7d1cc5f13151d2e3a5811a9e2b437c51a94b50df93b962c38c9a9d931b2c5084ec39936272274ac4d11bad39e62a08131025a14440bb906e9c6b18f48ce4e1581fe4a0a708c801153e1452707c1f700ed36f60f3863b205536de6cc8bf513f9365e22a8459096a2f5c26d42538756104210bcaa10d2e449c129821723fd352e27593850591350e63189bc888f111c4a14d37969a20cc67682bf054a349639283470e91338603291c8995b15346984c8989f2030c4774c71a09a038c372904118b70fac2884c59a91613ea628c1231dc9306e0d185b0982b1cd43ff85190a2e3494004841295bf106c1f1845289b301dc58c8dbc882f28245c18a1487bf0f7c00c841709b116de3548adf16f916c62d880210b6d303e24c8578978700845e144d989b2114a5ffc6a914612fae1278a0a85270a4c1b78fa097bb0bc41528c1a979b18642f44add815e059c5274a999b2e2f22442c4e509ce221254ac0e5060215048c2813094cf07d44b68a290c3a27b49018a519416392c644496d89c600ba48dc29f0c2e17b42f481d70c72307c43888770f46340c4658c9b133238a472548e9903e2bac403883d087e234686985c2919b410c517485b859644bc072826900ed214646984fa8f770d2414f90cf073d1ee61a482ab223a4d843d8c021139d1de6384870b034d17c682785ef03ee07d485c848b00ed1586270802e8ab727f4a518a20894b47dc4d5444f82f2517a224cdd307121de2205cd53080313246c843bf91162c44718437d903a0f6a1b3c1f501310b860eb88ca85ab0e2438a40878d021c42018c33913650086271840b06fa008401780310cea021c735877909c600bc20f82d4810f008420584e3005e00c417083f706fa021a125c91b1395021e6e98779071611b4707944f1c6900c627484e3004200bc17080870c2e21441fb929f06fa092c5f284f1222619fc1b3838b124e36c41089267203e0b6c6a18e790bd20f14018935f1156))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x263a40bca5723321db442f80f5102e35a285fcb4915d650ba84ecdaf0dd540ce4dd8c63131940765b4914d02232da438a8111202f16b400a500393ba27c44f78cf7a13633dc5ba4f9b9306348c4da4ce38b0e338a7cbc4eb01153e3e9378ff49e2b3c545134f57975e366427c93469dff27f44f8937318a93b9e17e8aef1d9a414c5cb8525020d3b3617e90530122068410a901e9d0b14ec35c8533113a185c29290529cbf09141964e0ba006375a6eec5cb1065371e0448107032e05fa6a5d365146134d613481fa9a5726644c680cd1315340633a8907043933d604a867722c12ec62468fdd1761198613486608d3321cc34c4ce98b0e27b2626ca210b0e2832605d11511e12f7e49986d697bb19dc33c8014979f183c1598688811f13c4277808a811b393c37e408b8116023c04680149763189c306454b8a2213842a54487890e18ba5a9cdf900292cfe2cb8a14966700844ff4b239316268c4ef89ef00262802561ca31171628ca533ca0913fe262c4dc89a30d8e2ed47f58d2694ab1b048e78e4494970bec786496ba21a2ac487b49678b2e2ec4886491b83c2001c01182b702ce3a12483c1230c6d240e3f488a491f7008447d86310c5e419403a8fdc91f70084326864f1fba419431b48cb8dfa0a04380489789ae527a43ecb1b100e31b4705843a90eb192c37485e910cf1254561485b871600520e5c2ab06660adc0e5939f1fb504d609a89a48397072c4f948499b1a142476645e782b20fd60dc817e86f70f544c340e786b2039c17e80bb0595098614f82f30445039e1bd835904c2039c17e82c90596533443a43418cca0332073c34101ce2dc432b864b06b209841bd94cd26f20bf444e434186b2099617e82ca84c3039c5b8826506b2098458c865501ca216c87086b70bce1442130c26101ce2dc41ac8341109221f41fa886700ee197407290be90cf09941bd84970926138c02888670d6a11621fac26516e218e438c83f509c2138c27288670d6a3244517925514463fcc5028a4b13cd0fd6524865101ca0fd243ec359050e074c6fb88f301ca2922424c26506b21adc68882c886830d6489a832d033a0bf416584e3220509860738b7106b201d417e885a81cf099438c837b06b21b844658a5501ce36341308c2281cf0d040e8826110fa039c0bd884905961ad41de85e881cf039c03b82cb11e6125435a85e884cb0d64376889704ca0084465c56d0085225e1ac86eb0dda1264200801b109237f403b90330172458a424c07102f623ca132c3590dd61bb424c840114aa09946c68077068205ec0e888f286f70d64180904b05920b2c1fb80df01b22124130807706f61bac24c86ec910339cc688487d811e0234045803486f71c641ac83010596036406f904b07ee0b2442481d104c22c8c03b837b1a2226c458c83e712f617a448d8a6686f70d6418082cb01be0b2482583f701b2212438c88811c960dec43e8d1090930d64424487d86b20c0416580d901be412c1fb82c90ac607d40fb8b1916462dc41f3848b0bd2185c82980fd02aa0ca4862836d213a18ba1bdc30106b2412c1fb82c90596036444087191c96037c45c88bd175e340c43e8563255a07d458c8b2307ce17a430b905301da14641bd487d91723664180835920960fdc16580d911021c6472580c3111e1b2c43e488f89f227c2441ccf1140522061808d4b0ab921f645b883106b20c041648553026621d6688832c90cf0d6416482cb120634440728849a34e44d2422ce45091d20de57187e9216d1dc664d8659973e29e2200c3590dd61bb455b8b190cae05c497281f526f10c3664883c10c2106ae31d8dd6814b232c7ab8f30808b38a429d817301fe111c29740198b0e394200bc35f0dd500562009207002e006400a8045005a241c052402d9a0201a46058019002a005c016920703561b2c422830d09d247ca186cf9b006a3e5c016920705ea1ac44448ae3061906ae01a8f971f360bd401692070d6222245719202805b00d47cb81ab0d5e00b444541ab9f3600d417a8f96805b006400b8015035621d42e2802112ce1dc47c7802d10661b3c32c47718be63e6c01a8f971a02005c03482e320a60db417d91eb10f906ae3b881aa8fb7192c72f41ab806a3e5c7cd8017003200540d588970d52225439f85f31a0201a46a283c50fb60b8c829836d05f638e443e47db802e006400a80351f2e1aa444587db111e2d34a3f81d70bde192c96a41ab83562f7c3edc771006a3e5c354888b1622006400b8015279906ae00c8015002e3e6c01a8f9705ea1ac44448a9f0356220401089670a2a035a3becb531a551d0658c86570c960d746ee46598ee22122259c651284d100600a801700321004331804500d2185433280a4880312cc32c88b9167a100232ccd0100d2302c38244b38032005c00a858d0b0e33d2200c0350d523e5a066d0f70b2e3b9a01fc6cb0b2e34d201ac035007e12cc052403f8e82220400b8019002a011401f8401019a123a200c0cd0032005c00a87411102187443a85c51f3610042f9803500422ccc2d88659111e1c646d087150d0e0db43be87db0a0e2f423edc6e90dda406c31c833112d63e3a3bec045007e482422886511899196600c8017002a21d44b38045007e1b1c97d949f1b8e409a200c0350042259c3a08881166616c400b80150032011401f86631b42) (ReplayFast.packedGroup 6 0x327ca63512388b64fb283dc32f22f20c9a7a9d1231331389e321834b20f50a16142916513050a1617482f3133500c67cb84ed09d2138484c828500620db47a98ae50706310c2d5934d0e2218e4331939710e221e46cc873f1166389c99fcfb11da226027a9c4e909c23e5c2769099050a00c41c18c4326b620fc45581451cc100c638c870b006220fc4558f9b1cc205147a982450c6218e483a414592664d7a018c7190aee1c2c1b68d9926b60e0c1c5836502b206e40bf8031249e4cfc9af88b10e7e4d940a289caa6cb13e427b80d1078a0deca2c898e806326ec7cd89c500624d8666a90dca67f1b1c4c68bf513e1493e4cb8bf513f53d4e41f88ab1f363984767ce2d176939864cb8d2313d5225e363889696bf266c4c190cf136910ae4cb89c518c627ea16bcf9710d2493a142c4ed09d60a142d685ab21d24cfa142c4e109d21c5438b87190cc60b5c17182db15e203b417286b508560a14261c67b0cfa0052215c997138a27ec73089eb01a22d7a16bc71509c20444274935d0e321c5c215867b09860b5c16e80ed050a265c4e289af13d60ba48674285938238b41428bb485af1adc16b852e885713ac215897f020a3d4c29741119f2e35d408890191d9e3c7400a821115e135d67cb8d750e1646165728427186535d67cb8b6915c92eee7d591852699003e1f486171f2e13840078bbb0c7213849ae91d31326497426b8d750d292eee7cb84e11776003e44e81f50d6a003a5ddc4e10c2e0fa49ae91d31776264a8e9d1d313b92eee92e89ab014b135c14f8f2910e21e8c40280a487d3192c5dd861709c200bc9b083bb0e323e5c27584ed07d24b042fb889f24ce18c4238868b00e6122c048829102aa1434a4643e989d63e5c32587db22620fa45e98d7315554d862708bbb0be21ad444e8f9697771384594c64b0bd22e9c84192c101ce2ca25afc1b509ae348c5af883f1082361c5dd8435023541661b69058a6bb26444fa89e5194a2e7e5cf8d22a6b7366480ed4d513ed3cb638c901c9167272c4c28bf513650a261448f2d062622ca221c8d70cea347c0d285b108860f2a9a8c2a10f6d251e16e82db128e006c10a534d8dd635cc778534181a2298c4118aff1fa54cf62c389f0a66b267c4d18b7513514cbe50089cd1372268c7438a02a65b278c4da89c9133e3a1c4f2532793e6272c4d089f51d0e26da591cb2313714c961b989cea6471c4c0d287109a87318c4c84101989a350c4f940418202010208fc11f138d4c764ea86cf142147ee8fd854690cf219c37451f98a6e3d3c210871d0e12482c2974d25853e47e23adc5cd1066071c300402380461d6c69282be86f70dec4c452ff93a227248b5899ca3df0dbc1b8833523dd449632585f725fe449298dc37300323ba47d0530f8e7a348a983d30721354c3695b8f9726314a9e2de92a70b754a763318a5c981f1bb460786eaa13b0d8484e4ef99df23942621cc7718d6310c00a4e6f937239bc2c68021138d0eee94e83ba9d531c64754530187fa4c02982c7a3100a354c9014ca38a6e1874651842116ba12e42475121a242154a96dc01f28c9003e96d83611632003c2f753038b0e2d92980c6631cd54bee9f68d051ddd4bde0d285b0a40f481c4cc52eb86c22c628a1d1431ca13bc63748ef10dd54b6e37586ed1632178c97252d1a5a21ac296cc0df28454b562ac82e2a24b449437752c9804215e22f8c4010c96406c55b800f02fa17c206dc0db01154b1e32b8aeca56303b406652a58e323f3e38a871324fe383e26285b095bf383c16444db95be106c26d84b91cd50eee3258ab70dd205f403b826707763f3a951cb2907ee11c425f9380a53f3ca46758d3aa53b1944374929b951612543ed50b9803e0f0c85c44f3805e0bf41668c470176351c27952878c3a136281fd03f107d44be26081a300293fae7f583a6a22728d450b8dd719aa426a4afc95f13b541de2f485eb27da227c442ceef097e18c20c9c4e3110a324450b82e50d8e064a648c2450bd2499c777913083270d2431c904f148a22c439f819306da18466e6816f0a190ee6159861119220ee483b4fd38eb60aec01182bf054a0d1c82a4ee38e9a3b8c82a4d3785ce079c2e28b49169a32d42ee875b0576120c1e786a11a6d205e0178a1713b628a43e88a0b1a92205a4bdcbaf107e426a40bc02f05fe26c408489ed12f63f4c5108817225e34c447747d185fe3c342ae87d10089205e575883d103e29ec40c87e9153e285c7498a2912fa25144828a0b1c96331c0908e9f1aba1e44295840d09aa0aa440b863f00d51a2600d8c312226130c34441978332065c17152778e3a1af2939c66727721a521e6cc09079a295a933c631097e18d2709c6771c25493e27584e9248f18c431b848d08e13e5e2768f96a45307fc6364fd38c3a186c7e98a20a1ab0dfc86a522185fa3102904c0932561481e14f81b5142e392c74985bd107a211c418873f0aa622841848e38a4070a7c6c88639014929460178a509ceb17141e783d70056325c3658b770cca2e043da93ab0dfa071c45b88310aa6153c05a84a71ce9085e9f4863f042d005ea3180169eff20fc41e8d99162213e47bf90dca3e727ac4f1885713c945668ac8a0ca34f20bc691516393ca1dc450c51618cca3dda885c48b1fb9204e66385bb027e127c40950c59a861dc48e94d439a86)) (q (ReplayFast.packedGroup 6 0xe0c6988f11207a29548f340e9806a0a54025904f0c9a192c0808f9717ca187407483830c2103a627680e900a215dc31c83650bce024c57894171976475422c8663078a141c281850b836a265a283c2850a0627144d789d9053e0ccc5604503a5ce4c3445588b11b321cfc27b9358806b138414a804b209e192c31c93870a0e150427384e50a06022c01a850b0d661ae47cd87110e2642c4083940b097a0e0c8ea450b81160a54025864d0c9618e42f6828514ce075c0e885a2806b299c01a8ec28a0f192c9c382950096413c31c84e709ca022c73c85e10a0e142c36082ff14ce3b0c01a8dc71dcf0e0c7204dc786ca371c773838b0bcd3b9e38b82e323aa12f47774e79a70e250c8278ee701c20bfc73c4ee789ca139c326938709be0a54025904f0c9618e49c785e309ca10b4273808b14ce3b0c01a8f9b020e502c9c8836d07064b9c9c986bf05a60754116938b17be22ac45288b1175e1f2439f93551dce49ec28a89cea7270e0c1b6870d098e116c9c9539791561e8c6365393a5ce24cc5ef88ab11622ebc39f927b2726160c4d28e3913194e4e7058b7513c14e4638986b505b93e6e048838b0e261c5c35a8946806b056c331867d0cf62b9401a818127224b9c4998285271637047cd8dc30142135c26a84cf005224848c15391828614329c7c08b052a012c326864b0c721aec2f6828514ce075c0e781d11d86168c331867d0cf61c2c01a82e324824b9c7cd938b937626fc4cd898321a626d27cdcbdf115622b43e08d5314ca52422d1c63708e212f438b8a7106da168a761ca27142a26bc4f590d3132d168e761883d108e2c4439f930d0b453b0e7308f9b0022273c2c18ec2a70f2f9430e93838a7a0fbc0289046a61b24cc97386daa60b2914692899a9dcf26d49aa89c898a307d40ea46dd89ce4c1214ac2950c9e193417e939315de3b3482980bf1dce022c36e83c327060e24628930ca707091c01a867b0c6d4c7e4e98a0f1352264498dc29f2635423e2c38a0e9ea3161c4d2462b8b0e263214ac64b05fa4e4ca1d404b80960a544b644f182f6049a14ac14d0096185c010864b2875012e0a693750042413c32684e9009613c4277808b03ea0844972912903aa0bec3158629263e0a5490482e2809713a4325802126ea08bc0258a351462492c6c7ccdb144d012e27480210c964dd41178639147e138c0254b6f946a52d45b7414d89c60084325937524ea18e4325802126ea05341178f51139626cc4c28d8f0da93d46010805297c31c7455e414d97c2053432593751ea200848478f4d8e3a3d32847c02125793d465f0802126ea4af40a6864b26ea185c01084e9255e49d4847822f0b1a014c6f489c9031e3d425f0c0210c964dd45f09274a01b19dc2474be18042192c31c9375045e28fa0a6c0210c964dd45f08639029a4e0c117863925ce40329c1ca350d52222457193f697c3138c9ba84e90095293651a924b144e52d450489eb149a2f829bfccdb14694df606d82ca845f08bc71089d8a6f30d940bf53778a1a481454b5375a6ea413c0a4808f0a1a09149028637097a467a9bad04f0292023c2868e5f02fa15ac9b4c46d233d4d7e00a8677014534064518d00a68717343da533d8ff2104a941c0ad1025040e07f82ff1286040c0b99282a64313942b98d8d0ca64c8411d926708e14c16272808aa4f3038c9714f859f0a22e21f2c5410d81086e10d83e5202a18ba527c5530a9e057c1d68a4ea3f3474c1ad8a5f1b1a1ba28e9c6ed0aea37f2729cd4107de1b847298b18a34f0d8416551898a824622097c2dd025e04b4a2e80e1036d45ae30b8e9c8e531ca415b4b218c363d3c590871923f12eae17f80ff17563e5a8adc1a5110d446630d90c5884230c47cb4ec98a7a47fa00bc35f0d721acc00b4eb7932627dc70ac2331381310630b92c68087138c6208e1509d20bfc0178021008613bc278808b04220b7c16d80fd241210a43df93429c5f3adc4d84e1589c600bc0108043208a49e266ac3d522d5310601084e3008649e461dc4e32441137626e8e2f012630ea549c4e318811096212860c810f021c01092a110cf138c1fb408794224c745de80e71382291c66a899305d21c6454980870b021a844d588671436079c6868af3177e14f44fb4cd5a63a291c5de8719152633547968a050e26198c7a689e7260e26aa66ad31d0706291a043c71516ce021c1c3801490cf3cb438c80e70c2e195c6988f1123ae0e0c3a08866977b38b45164a93948e4c7438c80bc8caf46b46c68657223102f61c18f5f0e26131493f868722b60a2c52d832f06ba02f40aa4a479d9228ba268c9e71e5226aa215c24503aa178c9334101801e250c29d84e109da0bfc70a403185ce291c1a48dbd1155003e01884e109d2003c4c189bb136e26d44e384d7218a348c41f8841260a266a007c03109c213a408084e909c200c48e9800f08562ef44fe442ba1be2a4c215858726be429a215c42b09a22ed2549d33d13f63bcc66a8bb48203474c5498101234e262499e8de51341469e862898d00262692862c5872189003e01884e109d60fa48d3800f1535469e270803123a613a40eb936913fa469c4cc5369850a27dca68901d1032208c57187e915fe0afc1988333173e263485b8984a6cb363c5da4bbd9332363c5de535f9cb626328bccbf509ee0dec4c7516583fa) (ReplayFast.packedGroup 6 0x1b72761c6ad11162c445ce84831b3d34b69d68d2c9cf318fc1a281e9205136961bb8da49c2b19b49d34dc78b2643bc2de4d2580424a82680c2a501960aea1e6c5cf0bb617640f083cc886710cc27b4c9d8e321c4a582c2110db91d2e3a584f895cb4eac8cc4a4f804e293a10bc061042d28f63698a3c82072eac08140bd804202f2074c6dd01d12b762e2927295a31bcc7c74a9b804e2b723ddc2e70f75249e0cf9242923f19d4680490d89d2249a0abc0dd2641055633a862e81bb524c047408b81ba022a0a3c1470115052e0a5808a81b30364045415182a2022a060c0c1011502ee05d808a817302e404540bf817e022a054c0a90115007600e81548037006c0ab45e7803605520acc01b02b1041e00d81068aef26a44c88b8713c913b64d78b0513d50d9617990ce846726bc5c389ea81d7263486e8996818b13842768f9709d6031416f82dd25864e14572922701d6421c095894302e62a6a095c41d0a7214ba075cf97018a0b7c0e982dd15ca08cc1b2838b09da0e0c1b684e101d606dc2bb8127025614e44a1457793ee264c70a89d486cb413c9334233818a0b741c584ed00420e0c16f8f972586489c572836d09d64e140e9821109c20d94164891f1536107429785392132179c14285770da61f3c11986ad11162bac80e423393f2270c11989d686cb031416f8f972586489c16e8ae507060db427684eb270a074c10884e1066205e416683650da61f3c486891f13f2270c4eb82331537470454d4233883a14bc11985391329247e70d8100921b27043978e570d56225439f8ed113551f3e43f92668e5f26cc4ce922b16722f2a062cf9709da008408280c50706304c0e991811bbd031648f8f9709c203fc44e85d1121a041427680ff21d2138427580c50e2e4c4c33d9418818b3e5c0de84e106da0e2457291f5018a26444c182eb0042263436782a112222624356888b112a3cfc5a688330e7e2fec9b887ce818b127401080c50e5e246446c895113760bdc0da86ad1126225457e8c791a061cfc06785890b862b441d240c5804226dc4f886cf06660a84175892511ca27d43558e7d1f3e222c44a85cb018a2d3439f872514ca48ac86d81ec923f14947cb84e101fe227464e810509d613b44ca89f91386247c41489d6923f00841c1891f20f53276454810096bf48241c6829105ad299e4c08ed1130916b629785ad0b560b5a43fc64b006a28c45138a6713f618e435488911126354c681887f14aa351434a8663296a206c2c0927090ff192c01a8a31144e1aa44448ae31122354c025904f02b618e443f80350796192c3908c4295eb29c44ec487f942a25e44a0890121be28d4a5a8b6f067a21fc34b4ad194aa460a1e8c3d11a89299e27083ca94ab11fc6a243cb8c9600d451883cb132e012c46a8c788797192c01a8a31009623540848a15141217441e589fb0d52222c44488931a8a32a45758a9f1a0649c483683db09f235a47c08cc71f0e1fba1e5c0350c961c8431c904f009623545188a5520e628540708a670cc61c4c1b68383071627642d884bd079618dc0e8822d25c6271435483330542222c3e586cf0629299e51889af25660bd481a4a559462289c86f937e92bf025404885b1256d235650a85831411220e28189988c23429c78a45e18e722632283ca17141e278480789fe89cf26ec00289ce83731bf472892be806b192c01a83d30326012c86f82950c721c7475e8ab509c2141c0dc8e4b09ca139c04583b7116e22ec5888d532609141e75e84e127aa06e21e9c1930c96012c01a90df052a413c31c83d3144e2854a5a9275256621b45718f770dfe28241b686111f2d0f4e0c9864b009600d486f82950c720f4c4dd8f751b3e22945718d7c87a7064c01a863907a62f9428388830bc22642441c04b209e056c32586390cca2f9486f8e1f0692441445588a51b8637044a688d5122a26944c08d9915c6034427e833d0dfe11fc43fc37723051786068887e8a0f064c325804b006a437c31c89f5220226821e9c193009618e41e989f513e22774332889687a7064c325804b006a18e486f86d5115636645fa90df0daa22bc68183d30a07261c3158c9a87a7437c1e9871d15a10f4e4578d03114a2b8c29d92951c961bf4140888304be0eba0c9c035052a271c0c989ed0c96012c31c81012226282a0c9c04b0c9628d486f86390c3a0f4c45a819312bd0f4e5f28999146a1b546db88aa83733b0c50440e995ea0ef478840358c96012c01a8577052a413c07483d317ca187429b8d311e220f8c0459099018202fc82986b718d608541719219070606e49bc43d3852a04040748035052a012c32586391a620f4c2f08a0887a7151c28183d30b06375c45588ad116236645d78d530e7e4cd49a38d25053e0b9c27b834919820f143598f108a07289c52a8a1481d3192c0258035052a18e4074850305fe2f942838a27142a282452acd491939141e28385e193fe268c4ef8dd70b470a7c2d145079286141c1e9c9a513760f4c4f045a39b7e307a283c5831bae22ac5d78f571ad2030c076812c8a0700d4074864b00960a5431c805114ce140c9ae8ec3050a2d7c83a8349115622bc4588d991a061cfc9ac8bf5131a426c4c34503809600d40748d310a06187414a864f1e2240f404a867b0796091c38b863711f6325422b45038c3a03a401a82950096))) (q (q (ReplayFast.packedGroup 6 0x116420f83929ff31424081854105fe3af45d588cf1ce626cc4e889c9139a267408182e7053e3fec38c89db09ae163494285bb107e21043d18d5325fa383460f81ff0cc618e47fc86149ff7276483980309ca731bc2a08e528a13040c17e88cf19ce261428489c909ae0f144ce8f31100e21046914ce785fa233c2a080e312862a560968a9519ce03f40db450985fa3fec2a08ebd01c6142428850298dba3f4617e82111fa13fee7fd81028a131b7428482cb059a1b940f891489ff70bf427086dd160a3f4616d8aad1e9706840834c57930a06d4081861b119e237448e829f00a213844e6858d05fa26cc62b8f4b0992170434d883f0cc62ebc7e84f4b820613844e6858d0a7a186c22b83fd09c61b7428b8211175e183c45c86630119315e14f81b510ee21e4681873f0b82228471c834518ad38960e781f89a9f164c9e14d1589ae460c60e869d0cda345269cca9f09ae16348608517072e17047fd866d035a34563aa8e349713185c8414b4182063ef4595c02113b6040c27489cd0b1a186c27a8985133a48844d98cbd01da023c6188db107fa0db428b8b411c7121f6081861b00862aac75583311366040c30d899d053e0b9c5f28985180e09ec3f0482185e6012458d887d1c562e1a2cfc59f1655040e0818d390c3a2e2401789cf139617447128985036a34544ed8d4f107e20f46cc8b111166208478fc71912a5353e5c4802f139e38944c281b51a2a276c0818d390c3a347435d871913b2353c6cc88ab172e05126a7cb89005e273c7128985036a272c2de8583139a170c26481031a72187445984f7078a3d2a68ac5871a2a353a712cd3917ca040a69cc9c9171200bc4e789d31a922734867898506ca2672680c1d7170d338664d883f107a366458888312051319e30e8b46971313845c489c90206274c4e68c67215a276a633c4070042273c4bdc97b02412e260818a5397ca14f41f7861d00a212d622c8455096a0e4ea0b8b468407160c6338514820726741018021139e040c4e98a53139218841c986bb1e3e15044e690d31309294e0818a53130a3af44e9899d0726080a529c9d3133a080c1c9899d05e60424081853d053e27441018021139e27545ab8c4313664aac4e6907b0b06474c1988c070fc21e8c3e08baf04560afc0868518928f474c670901a9087389469c89468407040c10187b189c6273a101c9d113a6276c2c386cb0cca1bf445c8c971176354c45e8d0313a6276c3328f2511ba255448e85bd0b7606cc0d684cf23061a5c4ce863f27623cda081c02f139e080c4ed8e4f020626142c381b50b7a20ec57181b8889f161c8b088b91b3239d427b4103889e080c4e9810325be2762081c53b02061f4468089b2889f080c4ed89d3005e393c4e789d111ba24744e68597133a06e4332829f117222ec45e8c971aa6340c9d894910d36324c7a28b88840700bc4e7820313b241cc42189d30f62294c69f945b115a354c4ce844f292134762a18537130a34744e64a538d7e150c29b8985139a516c0da85831f151ec610189d105fa41ec4d9420393aa274442182031366272c01789cf13a61c642e288dd12aa24749a68d010c7229244c288b302b6034417481b518c6366452985890f6241641eb91828407272c4e989d10e3223744aa891d23a226744c281b505e60a7c82c8d891b321e8c73b84f909ee033c06383cf00da01ac130863f0406415282cc7e1107e0e9482c85bc908727444e48843130a272c5cfc3d5173e13da421c9c9139627444e98843139a433e29d8102999f06a466750b1939214544e650ad89c6273c4e9899d053e19946a788bb1aa61a6c70684c90c3a2f9429e83ef226d340601789cf2132276c6a788b91a022f944e850998e3239726a7ce4f0b0e06e2680c9cb021210c44e985c50ba223744aa891d1b121e8c3e093e9133a353c1738cb71a02177477180d31fa541ee4ec907300622672692cd25263941ce4ec822f004224ca3d8c5910b0a1ec44ed503d896209dc3aa4f5587aa18fc14e910710de307a26ed3bb293201cc23484dc9cc718fc0f28f54919306f47cb43938042274414f903d1cc626cc1c989d91a7e24cca488dc310e20cc46c48b3d165e355c0eb8c2313ad0e4e4d9829f0de623744aa891d0da61c644eb8d5705ea2b2c4488893112a07fc1028d53168a1cfca48869b1e4a18fc267858f11920db41c987d305b60b8c0b382fb01da04544c24e63853e27442e285f305ce353c4268d3f13b21c644eb861f1aae222c4488b491aa62c6c54285dd0d3638341158e630bf540f601089cf0de627442e288dd12aa24743338669089e275c6ab8893112a340c39f88c9207a0d1c4a78e350d1a1d542c493c2a07b199c334844f13a217144d9891d12aa1bcc4eb8d57112a1cfc46488931a06222c58882f50cc60a7c01089cf11ba06ac81e8c350c7a18fc34687d302ca42a485685bea07b24744aa86f31aae225439f88c90662224c68181d705920bec4c291eb036a0db438b85810b79232617a829f24560e9c0c388c8889f27543318021139e274438c89d9035624cc45580311b1226cc59782fd03ae308c22782cca06b14dc30d8b96a053237427c86c70db2059c27b86d50906255412e87491f372f6c59d854f075a01fa410c9d113b213dc1e286c7104101fe36385530a9e43fc09f807f08bd3e3e8df8f1583ea) (ReplayFast.packedGroup 6 0xf143d186d30a66456486f86d50c720f7668085ee82bb1b4c86f85330a7614dc674815d133218ac4c48c9b107e20f46cc8b1109f21b64061833104ca04020aec5330a6e14ec674815d0da6437c1ee903f107e348a81fc9b10a6627f46cc87a317ea13e44e380c305fa340416643dd89ae161c62a883f107a36644028b1110621b6436a81ab04ba1904198802b0aa6153c0b083ad207e25741ee503f89ae2fd427c80c304ca25444cd80630092205421e84a708bd33a636990df19d227744c38c5f107e20f46cc8b1117ea13e436c89b51dff030c80e415d82ba26249b989a1207e3bfa0aec4f7103e2bac403883d11063b940ae89b0a0f714ec29b88831a46278280ec33104c916662ca85990eb132668b08c9916ed12d61f7861d0a7a12d280bc6cb0cd6166c5a54ffb8c2a0b8c33f885a8a1f36341af8d8d03ee0b3c6c681f70aea2c6428785ee950f2a1c15f4e918b063a446b444cb8b0a132c2dd4a6b80ea195453543858e221c4c1c28b409ff3014c1fb810290f71b4c5de89ab0f760b9c1a48a1121ba22c439f887b030e2c5c51588ad1aa622ac6cc82ab0062286c80e81b317ca399e4d5829f13ce134460f86670cd219043218ea09be728d45108031136137b60b688b28f1b19a43c64d3f91de421c05d91e3226534764c3882913690eee2f883ba92af27dc4c989c113560bb44ab4ce1993a1c5433191469947263406889f08e6f1cdc0814c89918a1b748988245041e467c00a92411b6131064a989c0980f0d3458b4c0586ee37b25e3c60104fe17ea5dfc2fb20952d062d5901696570cc48594b139b623e5a566c3bf0d5d2aa66a283d514352a560298102939316848c7491f81c6150454a48b39166066c2f348b3a59a066c00e487d8b7616f42408c048fb3199c3468df31fb11ce6566866f21a116763548b131bdd14262ce83770e01040e08187d90c3621f445989d920e634fc36a88af1a0614244e787391a3a1b02284c02113b6142445989d920e621f469f86d5115e340c45581030fb23ef44c289cb111a14dc55489cc9167040c3ec8fbd0a12272c4598b2b139d22ce48f87398a12272c08187d91f7a261443e89d10e7223744aa891d05ca0bf44d992ab268222ca48fc54d02061f647de89850c361b0435e85370e32392c43e81030fb214244e58109036a318c2de89b3107e0bf481a8fd11b32322243ec7d90a12272c0818be5130a247c4e4871913b62bbc4d9887d2392273a43ec91f0fb214244e5887d01ba010a4e4c91f0fb22f944c281030c363d3c43a89cd008642b44e7491f82061f6430d907313b22f944c285091396247c5cb8c06923f040c3ec861b123e276c01089cf20e6276428489cb18ae347248fd07313b21f645f289850206186c28489cb0de6223429b89cd031e1634630488d8e3a2efa3ecc5091396272448f89d107aa1f644ed8103111a2eac97f8984923f040c30b8c4113b2328c3ec89db139214244e5858719c122363ec89db139214244e58103139a163464d883f107636645d78ae309ee145c1ea83fd13aa27447358b890cc630a44ec47d98042273c4e487390a12272c08187d913b241cc67091a30b06274483d89cc8fb3040c38c89d508874e8422147398a12272c081873913b600844e78bc713a2399c4ea8b41139229e440f8d99100e22ac3ec81ab07fa276448f821d193a368425e888c96831ce44ed8103178e27444ea8e670c363b54741860f0c1a110c4ce935f0422106c38c838b00823fec5a04bc78e72276c0818ff9178e2c844e64bc79ff22f944c2873913b6040c30b8021139e1a7c28489cb215a1c644ec81b50b06063c5e350ad8a12272c4a989b30b06318a7fcc73913b6040c4e490ad139a3fe48b581030c2e1ce44ed89c9215a27347fc86bb0a12151a7fcc7191ff142b6081907b8c2e2eac4c28d23108220844ce4b41963e26ca39cc73916822744081861720f6161c651507b9682274439c89c90a12272c0818617188227646708ca3921a273a620c1030c2e142484189d48e73040c5a089d10c2e14244e585f312aa24742188be5130a1ce457789b317ea42b44e68ca30a6e473c3604aef97ca185c62082fd250e2bbc028807306c2136c9be47399682274408186170de6276439c943b13651ce628489cb168227445f289850d461ce25a0c99d13aa171c2e4869f0a12272c08185f311ba255448e907b139240344e6858d215a13e45a0883f10762ebc5718b2d063a3e0446088cb22812d0628489cb0206275483d89c9201a24744aa85f3139a42b427c90ef078a16342e388e7099244f41fe8517104e2ebc45c911b1682273a856c58d0d3e42b2877c58d0d3e13dc856c81915d62b8c54f883d04be0c744608191119616f40da8c14a01b186c5d5853708423b54028900ca0f714244e5810307aa135c27b881f15d6201c41e8f3111ce26145d589cc9fff12f497b4ff98a12272c4ec871d0042273c2c18ce098af063c41e4c079ffe26ca284cff900a2267408185090c2e261482c89c90f73348c3d8c821108114263d88509255626744e887b9160a040a3dccc071162211c45f87b91ff226140818d231392186c63784e10c1e1c644e686631eee276a3dcc50913661ee44ec4c078a1226cc7fd873f0f523fe44c2850913660ba4081829f170e27246378719180e276c1a38c56a0b3185c29e83ef08aa)) (q (ReplayFast.packedGroup 6 0xb9c5108a351be618ec1a486a117ed399e3188635097e11c2730c9731881396e1b98d3b000a22fc7b8899a9bab38dc3454cd38b2e2e2a642c6630f5e41bc3064c41864e0e041bf801494d30fdc86f49578a862f8401746138e3a2ad2078c0f101de290a2d1c3c50c5509c613889aa8817321478b42e9812a02442d88e7a84e33104369861304e21ebc2d182e900421c7463786bb12a60fdc2a18dd485d33104369861305d209c43d785a30816392c38e8c6f0d76254c2a192ee88173104369861304e2168c3318fbd00a2255c1c18389071600548dd841f23224a3416988cf0d7a38c4534870d115a102c263495784e2184c33185a318821c5c7de86630c1a183c74180a3225e084458f8f7b02061b744ab4c4184e2168c3318c41034a28b2647cfbd132e23544fd841718c620fc42389c51b321cfc27c80c304ca0cc478089ae990b0fbc36e81cf0bd930be4ef8a0913de36745004acf93be30bc4c54613988209c42d18663034a168c17486131882008404389e713ee28445168a051b3a2b3c84d461393ce168c8598c85132506966d08c9d0e320e240d286bd002a0b4c2608612990b26ac26b82710b46198c02482f3157f183430783fd03fe2afa291cd23131d0ba613882e90b46198c2914c418f5e28ba291c60d0a461b025aacaeb1b3220f445586d51cc12afe21e8971957e31b2174c27117560ba23d8c7190d750ba63d78a2f04e2198c043899305fa27041748a2d193a3cb43d8836d1f62040a174c2e913251ec64c987af145e008450882710cc61f7c3f28b111a061ec451681ab1a46286c5ae89e68f631ebc51782710cc61c646d08f4f0b02373a138c7af0cc640fc3d88a2d0e3236841388c85168109c6502827113261ebc81f86630f6228b46d085810b461c6435d86bd12e214f473389f692e31ebc81f8a2304e20084508899313ce434c4d5427194461ebc81f87b10b4628b438c86bb004214ec13847b194461ec42d187af207e25c4859802110f62d544e047b18f5e40fc2d180870f620ba44c990b30f5e40fc01087b110f627023d8c7af207e00842d187b113262d561808e290d8209c65aa82708f631ebc81f81090f6206d433188630b7925c64c987b12912021c65f86d91162170c39f869112e1239e29e8b968f6320f458888470e7e264c3d8868f11ce32fc4b8c8a11355239e3d7903f004219a441f8baf107a2c445088087176a27043d886430c8220c46cc897111f2199c18288e7140a13844fb8bb909f213dc75087490b123e6a473c021142235a417e8c8e8f63021c36a42e993822ed417488af1162340c39f8663069206d490a83a706da1a4438b85810b7d1ebe37985a30f621ebc47389f70a82334a473c5a31882281447386c105fe1eba620c7af17563fca473c7af0f6228b42d180870a86279c26b8d9d11ce2b3e62b8a1a9563369455891708f5f1ebc4c948258b1a239c2de868d1e1622ac6cf47af8f621bcc2d1871d188226ac37987b10e3a28b404380311a4e396c50d87e10fc627dc55a87a3100a354c4f387af24051ec62d18043215a3fcc8688993291228442c3897111f224e4335866d0be6021c4d58051053e0bcc3d884e10a7a28145cb89c120b2286c56787e1107e22e445085c100de36944124acf83ce1e8c5d79023044643ac56747b19356264c7f989e71a1a286c3d88dcea1a3168c85690b385fe0f92856c04314223fcc33189f7215a42cc5028fbd13ce1ebc84d91c7107e286c5d78e6b07fa37aa859cff3175642b60218a1113ee264ca4485870b7a318c42389c10e7e039c9848e391355399e63182fd1381168e00b8ff30b46010c508861b0c2e286c4a190ad0a822eac50282ff160a04bc16d80ed06da25aa62ccb4915d631642ee45a39cce168c4e050ad9422161c68645a38b46039c08180171fe6186c0218a110b0e41ee3d78ef89ccf005c7f986170c3627dc4d58a1b13ce004c4c98bab002e27dc7f986171436186c0218a11140a279c3d791c6802f198c51785a30e3236840218c851682005c72e8ebd142228144f38e670c2e135c50d91c713ed399e02189e714462d5650881139a92281200bc5a30cc632741c181031b421c646428b4106da1604021801716aa399c08989c113ce41ec4d58a11140a434c4c9507b89ae264499f81b5241a1f92089c1030c2e278c4de933f02261f92733cda10e324c8c642801509822d045ab85471f1e1884613cc330db92d5630e8a1a802f168c3318c9d0706040c6d08719190a2d041b693230ba2309c30d8b5505fa2d5c29e8017188e07ec8d0810715592d564e08285054226ac0f3829f06662d52613cda10b0234322d1c5a31cce185c50d8a2d184e279c0438d9d25e1168e7338617251a309c5168a1b13ce26ac50885a30355247e180891e9ccf309c7f98a2d13ce40fc0108a231286021c4d58a1106ca264c73389c11a9205cc5024e6793560a7c5da834905ce22b44588d530e7e0e9c0d981ad1ccd40fe92e8a28984f1874946861b145a49547f98a2f1436288c4d58021142206ac45588b11b121cfc2ed8cb503ae270417e82cd0186308c19889ab010e0a7c450899324f2309c4fb4d01a96a289a674c0ff1e1a414c122919f0256481425e86368c57185c2f4415d82ba33a4315883f20f533a60ae88af1a0641ea315c15d0a6e27844d284d70a7626340248805087e) (ReplayFast.packedGroup 6 0x18a419881751cd6069c1fe8581050a2bdc0758c81137103ae07586fd119629ca57bc9fb13de357c36b4a7394e61b5c4558baf04f625244c5851f0cd61fd2539ca09132e2e3c60040eb917222dc58886d701d609ec4fd4a69825e1874a1d49578c3a45421b3c04b06ce023a442ce0513dd214e19c8e5a9097187401a802f032717ac2f4889f07da0f8c733412f802204bc0c98be50c3a205c04387af26b622e483e86fc902f2e9c325889f0bd2221431a47c589ee0f142dd8d090a2d0c5e45e8d0311722ebc6cc84f71616438c8368a6f062e3a9a26dc61d1611064e7fc812f8c3a4b1c943836118461874963928700e64ab402881f5025e136c5cb82fd1d9a414c29b8f3c825f187496381f5250e0d8440b4023974e192c9f685e91dde0fb41f18095014e399a008c12f004618740c985e90bd60fb41f180110f8a07dc0fa9041250e205e06d82648f8b26c409780230c3a28bc0c985eb0bd20f8c1f6835b254641dc0178fbd09d23182008c023025e187451781930bd6075c2f483e307da0d6c4d88a350f8a271c44f881713320bb4008810307ee399a40bca2f06b618742f483e307da255c73347c5825e008c517835b13fa18740c985e907c60fb42f581f700ee07d406d8a3514d20f1427b8d9911563e6a0c9c12f004628bc1ad89fd0c3a18e40c9864b00963d3451a90df13321b544558d9917ea50ec4e3435b8c3a184c3258b46812f0e0400a4023804628845398a291362205c4e38a2f1cf6138c04b8855196a18e43e28103023f047c3778c9f06ba1b741228a5d24ce375208fc5751b1a0d6c08f47c5902e014a04bc9b11442205c4e38a731452008c0978a2f1cf6138c17381e70f522bfc83f88c303fe040c8fc80970aea3634372811f847a314a04bc53d012e0cc48da82bf07d6030c28840978dde194c0fe93fd0db9008e539802f142e27f45108a290b8a26c440b89c703ce04bc218897d120a251451782e700461a84957811f15e60bfc6748a0b1c96298c87683d7012e32d45fb90bf10a60d143d08af714de3b8a04bc29f03ce18fc71a8a570ed61d14026822b0f421e7c3d38aeb153e340c5378d69198e03d2011c9b1025e288440b89c714e627f45148097054a0a8c01187a113fa17140f3843112fa24144a2829f0456298c1eb83cf10961c943e290bb17d1212e1e78fd30e4a42ea011c1e712fa24144a28b49169a2b5465b93e9079e41540698022812f288440b8a7313fa00bc0978a2f023e0bfc4fe811f1362271c51485c503ce25f44828945255e1e444198ce9109620ec3cf882710b2282c7258cb527d2025c559887c94a329440d54a739b6e29cc517812f0c36205c4e38a2113621b747de821113320acc6f98103066611744614df3848a322452f8c409b6f28bc097900d102e26c40978fbd18c3271c4cc8c6107ee040c1998db70fc23c02630ce4b25dd29ce40b89c7025e28d438e8df318de29a240bc12f102e40d40978817208a0bf44678d3e902f04bc17e8e63102e28d476491ff13fa00bc534854314e6392c6308998902f398c09789b101ce040c40b853d0a8600bc90348179362039c0818a0b05fa28a4097897d120a1afc360881718e2138c7e586dd1332285c0de81b50b7a3db641f8847175e1cfc09090eb1ad20a4c9ca481781ce040c4d8802f102e481a731c2fd025e14dc8ff80e7145e1f442708f9717e22ab480f810516bd29468aa88aa8b472fc405b412f825e26644f689b1215a168c4e3812f133227b47318f731eda34fc5284f6d93da3db44d84f738b46271c0738e631f1e28bc4f68b8914a1168e4d889ed025e266402482ed0b4627f406881b50e95168e51789b1025e266417689ed00923dcc7d68a350c96168c0da880b0efe1ea439f811b170e0ad47804fad9ee626c4097899905da0aac4f680491cc6282c86886390b4620044058a9f0f52434c51485151f59434e30b83b90bd607fc8b445a3825e26644f68e63141626c426b8d6f0b463cc2868c6d31ee626c44f6812f1332398c50590d11576135c8898d6f1e62012c2d1c5a3145143463698f730556398c50589ed10ee444c610804b0cc64e0404c4f7393da26c409789991edb2884710cfcb1bc929a65348e20825f04bc73189ed1eda29465288a289edb04bc51782ff13623db451a8f731653185c5944f73825e26c44f68e6314160bfc26b89fd1442156c8e384f7142e207c41183f71aa6201c57f81031e52342c461866307fa271c61988ef09de03627b6c9ed09ae27f4369871d22ee28842ad863b220e3db27a4cf0f077104be4a1891f21663af44f68e63141626c4517871d09ae0a7c369812f145218841e5840709c6285c7258515296e20ac33188070c6210dc44f83c50bed04be51789430a820bfc73186dd09ca2c1409782db01fa48046198429041e2a5c9044e639cc613844fe4e639cc613d48674e6389c226c44cc82f3036a27f44f6804912fa24144a28a2f09ae42b41f48a210ab637947988803101620145a48aeb0efe1ea439f88711cc63dcc08c811b24d631b45c38e391e5202ac13e81db09623d22856c29f146a0d949878a290c762884837c6170f71416677f84f8a07f10ec811c80b0efe04660da82f302313ec61dc821101d13e6e80e86d89cc3139436e82451cce499c7304d3f85fa3f4469f419d833a179a7b8c6dd048a297472f4e7b9362)))) (q (q (q (ReplayFast.packedGroup 6 0x2841ce81ff04521e9c58d87a31576340c3f188711a260f544ae8af7200e25e257bc09f013a251c54cc719074a3f145ca86fb00210e7627f89750c36256404d80a1073a1e9c3d18abb10e210f41fe8a98873b13fc4ba861b12b23d8c0eb839c95b7027c0509006873b027c04d809d0142308c80f82fd155a0cc41b681a114860ff421e880b0e7e0e7227fc05700b201e403d807d00aa2a3c74086ab11222c6c7f68f6303ae2b6c27f82ce95b70cc43558b391d6513fe27f80a10d5e311444844ff8186026c04e85d70d5e222c4498aeb168a046c4a480e309fe257254ccc191f892a3e30b861912b22a3c4ba809f0136028435788911aa62c6c4038f63087e075c1e28db90bdd2a3e30b82f512e9290e30a920105bd28a67cb83c1085212ec4518cf492af28546f58a08920b00440c448cd8c7627ca435c5c5140120e649e88fd14851e5e2b3915a8ce7138c4b245d387b63c14209455b8d52222c5758a6f1a8a3b6c82a44b189ca022a257c339162d12b646280148633133c2c285ba80df01bc0778ae484ff1aa456d869c831328cc18c818913da09fc2568a21096212bc1f7926c895f288451a84af146512c64f68a21146a28cc1e284af8d52222c5888dd70daa285c92b84af009617a2256c31904fe28d451986a911162bac5888dd7142e2a6483a86df03ae271c19884e313fa4ba427c427f83120c6451a863b1442190c320863913da28cc13f84ad0d52222c57584af0bd20f1492f44af8c322f0a256c9fd146a25f44828a1721be1aa458a8d4511160ce41a68aeb10621d243a684f916761fcc76083ad07b509fe51a863b1442190c3208639146625f4482894507de35045a385ef145226c45e181d70d520bd414f8a1721be22444498b171aa62c6c681834d04461f641028eaf099e3cdc2c4887c83130c6451984ad144212bc31c8189013217bc1e28ca91a8a392c9a589fc831328d432186410d52224c68188911636354c26b897d120a25140eb89b105ea0a7c794822304fe32a42e187d9031212c46b844af94661aa44488d53086238ba256ca3306321aa44458b11146a06ac50b84310ba2135c4488d530c7630849188c1f052e0a7425684e30ab512b631d86a91122201c4458b11169210dc2ec8cd10bbe12bc34f85c90ce629140f5879710d50c6638f8a3312ae0c642e985d1095a27f42ad8d44895b1c7c25689568633255c38f83190ba728842f88a2e8633255c38f831913fa12b64a38a2e8767104c78283d8863328cc18c89db119a3a4c50b8957055624144a286a91116224444488931a8a2bac4188d53150a340c1e784f914d2174c35182a9246a003460487610ffe29cc1d98a17086225f44a28e4b0b0616147cb84ad148220e45e38a2894e7162464944ad8822129c256854e907325f44828421042230cc4d8855d0cc6266461f80cf1c69174e519831913b623347498d450d52222c57584f911122a7c4488b1b1aa620c421888330ba617142ea8a29107210844d88b3705ea0a7c1118663176d20e650b89051416392c0908f81107129a62e482a70f2123364ab871f1199255e18c92ae90730f842a743199466255c5108a2f0e3e25f44a2831923f227f46a286a911162bac41c84f914d21a8473489c7028249f41988cc3212d29a638f8a2f063247e44fe8a3312ae1aa44458aeb09f229cc061883914d2032c06389c713320d64a114a73a3f227f40ad80d31bfa0d644e3483985ca20e417b83590596266406f8c0e94d30c648fc8a2113fa351450b88f7060a25f448289450d56222c5a48aeb169a20c473b8afd018629a419886eb181e05c472f8a731cf233b42d24a73938e34d48704a6993fa2bf406186ab112a1cfc4458b491a8a25f4482894514d2271c1ac90e10dd6303c0eb863902e2176c59385c906da3b1482a4a69969a2bac5a48e7902820a8c82a84f692af28bc38f91ad156e17c494d91b491ef507437445a58e661d343c3872b075a3b02177c1e705de1694657825521021f5a2d2c74d0e8e169243dd281298905960b281670235110669d8a8f170d08de00f8e6681031c74040853716ad020643d871d058603ac0088e4b2876397430d8f53046e11040da80c31f163e6c040487b805e186ca1d4757a76219c41ba875683cb2fc45af901e831b367c70588a50fd2154c31d8d9f114a2b8c4558d990dfa1c04465866b031a290440781e508f60f3c22f41e5a04e13f405685ce810324044d78a1f142a289c68086110b8a22e445b88bb1b12366464b87b51cea20c46a98081256a3c6c27e85530a9e3c940f283b1094e02bc7514853989a161c853884b90ae283a220ce4b11ee110467845a3a03e168c58f4441916e2c4445c8d9909f227ec4f881ab13e50b0e86f83f7045d05367bb8a0481d7187453480eb029a431442541758c3a00d40c9414d825e03ac5348be500a2255c01789c1145a21ec51140eb97ca29a4142812f0c3a004407587af029a0fdc5168175138109ee5d68d9e82eb05d44fb83491d9e22ac4528ae304f63ddc4c6417593de27fc4c5834921ba09ec455414d80221ebc081885324e903ae534812f0c3a03ac017814d179a023c6188441111903ae534812f002203ac0819275058600144dd8597121d03ae09790df17ca29a430e80111a62064c7888639006a413c1e283e3028e02a405f90d526be06041c0832f0652) (ReplayFast.packedGroup 6 0xec01b89150ac22464339894500421c6449689410d8e0b9c9cb8bb48ce7158448c891505ce00ec01b803d0cca180c5488c6c8ac3245428f89290ac224441b289210c3a14dc5cb45618a3e24a4956894302e5147e400892d0be600ec01c803d0ac224f433989410b06147c413882b10622a145be86031262198c49c80350d8e23fa339c561127a20bc3398938905f20044968513007200f438c89451c963e148b046738ce600ec01c803d10ea24c42e28c48900300e401e8021128a200449e858d1b5120062f9896c8ce719cc49885c517cd19ce2b0893d0c3a39544008a9f1fd116fe91e89148ac32dac7f4450f875a396226ec2fd1a7e02dc8294291a06627c2144d209071a0a44144435b92661b3c50a4143870e0ca46e681431bfe066c6e98a4925a90896122823d0296050c233807681bb024c62040a19fba248a04fcb3f1411026e40a845e80fb37d46cf407b8356278a03cc0750245016602280251f86013a02bc045004a00dc52c4055828e01da022c94d008a25d465393b4808b01e403d805700fa015402c80dd129601144ac809b005e25946a4836512c2433c4a4409b813619ca04ec943123d026e022895900f201ec02b807d00aa016406e894b09c225847089442808b01144bc809b12fa1c64010809f013a0284112866304e236842c0835b113218e4643439d951618ba1adc04512f2026c4be82250cc632741b682710e32027c03e807b00f2016402a80570a7a2ad48fc894723a61afc740895512a20cc417282a1195508967e288771a064ed204dc07900f6015c03e805500b203744a586f30cca3f144368ae3013625a407584e306b6259404381938b0e3fd204dc07900f6015c03e805500b203744a5804512f219947e2886d15c621c464b87a30ba22ddc0ff809b12a20b9c7f6409b81ce407c4aa836d0d9a1bfa022c0dd008a258404d86d300f201ec02b807d00aa01644a5819312ca4444010802f10ae184c4b44193813e027405086c70b0622642df86390c7620f44b4861d18ce063c4ae409b808a258403c807b00ae01f402a805901ba252c04e8959201e080c888404580f201ec02b807d00aa016406e894b014201144be86651f8a21dc6818c550ac22592022c09f01424ed44208d530d361bcc8888045100a1e8c03c807b00ae01f402a805901ba252c04f809b01424ed441e88411622354c0d5869d12d218e40c989591a2610f41e285f9044a17ba0c9c0450f46386c30e82e5073a143a022c19312a201e403d805700fa015402c80dd1296027c04e80a10fc220fc438869b0cc619944be85bf0b021c5c1b68e39008a25220c9c07900f6015c03e805500b203744a5809f0142064c43888ab0d3619948d99110832701e403d805700fa015402c80dd1296064c402895927b6064c15581008327064c29e8543276a25744178948832713744b4861d0326075c28788790e7e22a417283491d65143e04f80a10d3a18e42f5419389ba25a430e82ab00f201ec02b807d00aa016406e894b013e028428787a310e21a7434d863904e219944be80210325143e7b182e50d81137603c807b00ae01f402a805901ba252c04f80a103ce18ec597902f0d3908960eb82248817308c80f81cf042a02541438c40873b075c7b140dd80fa01ec03c805900aa015c06e8ea086cf1c6407540dd81ba0d9c4ba82f5073a25a404f80a10a1e1aac0eb88910bd6354c6dc439d86ce25d426e8979013e02846ab88911aa6401a1b3c4dd12f2027c03e807b00f2016402a80a100ae0d9c740863b0d3a21bc588945303562554433896486cf13744bc839d01ba0d9c4ac89430816257448f87b91291102e06e84dd12f20e741b389590f724ed44a4883d0e761c740c786f30d8e44421b3c40b12ba0d9c4b293b50d8e315a205c40b0cea0d6a1cec95109ba25e404f809d06920b9c1ce83a68a1f1aac5698f6289bb13744b480dd0c9617a41e284ff12ea0bd4530820116e2143c5ce895c84032e9c10092c70c9617a49f6802309124b046c693ba840308049794a6181ba13744b484ff10ea205c010871e89ff21d438c84ff102e138c0758b2889ff192c2f48ba701ce3aac97d44dd81ba13744ba84ff05ca0b9c17986c112a225242a189591286243455d44ff89ba25d404f809d09fe039c4aa839d074a3acc1b9833114c244421cec0dd013e026c3f087e30f46354c1ce4a61813e028453086390d3a21c43d18cfb1ec529860738955013a028437587190022161c1b985bf1fc64efa27fc0dd0ba2027c05089511fda1e8458d87a3169a1f8c43888c31d661a747e28955066218e433192130dde18343178a612215137606e809f01360bd435588911aa62c6c1cecfc51a2e08a206ec39d01ba25d21cec2f50739037627f839d05ca015c02c807900f601f402a8a8f1d02186c4ac8943153225440738abb09de2a4c27180dd208648dc26e8a490dc64b6255dc0a112ca0bcc4a4891f175625748e3896095330b9c1ce44ff873a015c02c807900f601f402a8a8f1d02027c4bc82f512ea186c4ac863b183e21bc58881ab1b3e44421cec4ff12ea186c4ac805700b201e403d807d00aa2a3c740809f013a0e744a88fed0f421e9c58d87a3169a2aec68187e310e2344c1ea895d15b625e44618955153247e21cec4ff12ea186c4ac805700b201e403d807d00aa2a3c740809f0136)) (q (ReplayFast.packedGroup 6 0x39a44dd8103105227c409acebd131a0ccc4d2845d0269330e635871118621c5265ad0bd16e920a650980870776283472780110886283c62189ff18d6040c73489bb0d3e20a44c68e5d13c2320c670858118621c421ddc6a507750a0e04a80910b6107260e381c9050532ae3ac879b0411329e0da82f3023247c408d4c93a3d2407a119c233132d30c6618867b10b5321e17e91dc98c3022c7668f3c98bb0fbc8234c57848a1b72629c85b0e161c342634bf986022fe2626d1530b1d31161b9801098634cdc1c64c1d8a7a31c48e8412587de22d430e9047024a1442424c8490db9306669a82ce8afb01d42be4c158c7218d49464c098706464c53f4bf981c62fe2600c0e305f62fe68ee86dc97ef073c1664bef8cee18da16ac5b105aa005234cc6990b81299e08183731f66299a0f9c5111b1a07cc36e4be98dba1384108830c824b04940284be786da2c1a42dc38910b52f0e1bc86dc976f4fb42f74bad853e266a5cac871107e08845af8c1e971f4f744e34b8798be263a5bec2550fa52d7e0d68940967f1d540798724967314fc2884b37a5a2269a584c2f5134d2bde4dd9135139d2b961388a2a95b724fc36a455b85be0b740ff855a95a719a45fc420b940e49642c1802114250586105879b0eb1026e4188b110daa1b642a9854f0c8619040b083b1094e018c04d4abb8e561d6255cc9411e651cb6396878695470d1c8f24a9b9bc227d2435c86b1405156e1b6855a90731c943a447078eaa1d222adc707227d01160228838806f00dc022855a80df011403745a5806e01142d242ef808a00dc1774599806e01142cc4317806e0c5a54cc0451ed903c601b804501e11f6602280370fb121f601b804510f91e3601b80450f192a4601b80451a292a3e02280371a710f3602280370799298602280372079296602280371a59293e01b8045149d085e02282168b5301142d44a57806e47ba520c0451c6925f601b8045217d246e022891a92f700dc9534979806e011469b4975808a00dc7e94969806e011454d4965806e011488d4963808a00dc6b84961806e011460a495d806e011482a4851808a00dc4284141808a00dc0a0458f806e163a4adc0371c2d1fd602287f492b30114a014955806e011460e4951808a2b924a6c0371d61252e0229222929300dc5f747d7808a1f5a4a2c045006e31720d8c037008a06c24a0c037008a460a49ec037246924e6022803724f924d601b80451fb124c60228037283524b601b8045221d24a602280372765249601b80451d75248e01b90808687011401b83428fa701143e94921808a00dc8ae406d806e011403648d3806e0114469451d808a00dc28e43c9806e0f22035c045006e01aa48ec0451f7d246602289628b9f00dc2e74915808a00dc7914911806e01147ad4861806e01147b5485f806e3cda398c0370e61003601b800c8e5b00dc396482f806e3022395c0370e551c9601b8724900300dc0228a408eb300dc02287588eab011401b87548e6b00dc02287348e9f00dc022874e810700dc02280828e6701143994751808a1d42031c04500c51d36022874c8f53011452b4749808a1d223bac0371d4d1c8e022895a8c0700dc39145b7a262122c11b439985be0e6416d456185be3d2c16d451f8e260cbc0cf8e0e87330e2c083435b8c6e12f4923422786b641ca0c6c39900ed062e06c82ca822f1ffc209403b808a00dc362863b031900e6326846727d900de48a8039127a0bd401c893d0d56224458d803b006e31b201ec42116ba186433f91fd1cfd00e601c8a9f044e3bf201cc775022e24d401e8921006e00e428f8919208a062a28fc51f124a1dd401e8921022e24d401c8c251f7a244228fc775022e24d401e89210c3600dc01c90b30317245408c8910807b089c494851f128a10c401c803d0b1a062a28fc03d044e24a4010897b1259089e08b8935006e00e401e82271262147c7a789210b6e244448a84e1124a0f5481f451f8ac2045c49a851f223224822dbc117175624d228fc51f0e3225142c3822712621dc427089248ac313a4496451f922a089c49889410c76045c49a829f0e3a00844968dd7115a354c61f8c1f0cc63b544904227844e0bf408b89350c2e431408042279c36395408b8935122a185c5bd8911006e00e481141178a3e24a42db85610be600ec01e82270b8a24e44988035022e180c33185bf0cca25122dfc7130e224a4c5a04227807600dc9d588610f52045c49885bf0b6e24649d58117126221645a485610a3e24a42f982fd16ae20bc586853703ae24945518920822f21843d4851f125216dc2b085f3007600dc08b8919122a200411381d7105f32c417e8b0d188d20062b0851f125216dc17286bd1d0a1afa08bc86110be2d1440089250b6e158428f8929006e00e47938911122a034408b48018f5216dc2b0851f125200ec01b8b0d05ca31b448a45b7927a16dc4a2851f1252158462189388b6f245417a86af11222a1440045618ac224f428f8929007600dc2db8931105e245447fcab918d920be17280c50e3d16de2b0893d007600f42db4801807600f49b54561807600dc2b08931100225144178b7710c21ea42df482f923220044a28561126200ec42b866516ee250454280e7117634ec48e48018ac224c401d803d00421c644968941035622ac64b8b7c8ce72974122945e8ac3) (ReplayFast.packedGroup 6 0x472c4dd40a5802627c44d2800f141a339c17e898d119e38844f0405b9dfe1b62009c05b002628540cc898d014a26ec0aec15d25ad0666008800f141a2eac425401380b6004400980e70fa2039c081898d134a003c50683731c721f745718cd513c240d49b18a0e80270044007805b141a13d44d288ed1376004c4f08199131a328c0d89119141d06c614f866512f221343bb87df10b221bc31f8c251e0238e49d8869b03220d1c42f419980222eac17f84e719d22842009c4f5134a003c50684310026433c4c6405b801e283427a8011134a23b4725805b13c2250c1ea81b109ae28441d789bb09ce079c009898d1a620b9c87684b70186032c0db86391482066449186630bba36241cb41b79b2240bc765419985fe18c431783c301f6049c16e8199063e06dc0bb86ee875f003c50689ff2976283c4d280e705fa34fc698810311de4a7c06f80bb0cc629241e1862e8363003c27a915880b7392c4ff8011001e283402d8a0f0362215c50a41b1941e19944d2800f141a23b40d889bb01ce0bf472781b915d2156a0d8c66521da06c44a4405b9c9613d47de805b05fa0a4202dcfbd131a186c0088e4b134a003c50686bd075e03b438e82f307a6039c4dd82df05ba079c0ff836d20fe016c71c43d3934a040c99292631ca10ebe725898d13fe13d40078cbd1a7e26ea08cc7a90f19029606881091b0622ac5da86a10bc1003e35380a5137604644f0861d255a0144007885d07de365a007c0a513760bf4007418f9ede17a422c818f17ae197a0c7c5e908b21154326871a801f0ebc00880a5137604644f089f1001e1c6430e8a1514220f4c575818f09f213dc11380c3078a17a41658357209d0f4e508811913c20ebc00880a513764ab44c6800f0e32269450a87df107a3c0471c8c5f06620ce41b685810206374c20541198232283c05289bb07a62fe44c681b5134a012417984e113fe35bc405877f0dba046c0618c8682330ebc00880a513760f4c5fc898d001e135c30b89a500920bcc4108abf0ef61c2c61e811887a726941e9898d06ca41bc50743d3801e0ebc00880a5137610c450883011052185c1e98907258217bc79a81f50ab2291431885071826257c1234a458e16407a483c00f075e004405289bb142220a430b83d3267618bc385867b210a0052414c3af002202944dd8431142227c471489ff09fe17a41e292c109ee055440f9353141d13fe18082950c9e19345d886751ac6158c48340a5801e0ebc0088719142a029435084ff13e217844148be513c120a64d28829001e0ebc0088719142a029435084ff13e217841558431148a14ec529cd3101d1291600783af00221c6450a80a50d4213fc4f889a510523eec2f0482985ce003c1d78011053e1c6450a80a50d4213fc4f885e10692187435986b513c2135c41481a9247e030c3e348299fca170a391c4d7240513fe0528087001e0ebc0088719044e0aac391861709fd1c8e36e84e51922091401a8bb117de19d4923470f8cc642aa052c3af0022003c38c8a15014a27fc283898d09c24d944f8450797ca138486740a58a0e27c405283ef0b16141c4f880a507de27841e2800f075e004438c8a15141e354486688028b17185c5f440a58a0e27c400783af00221c6450a80a50c2e18ac8598639131a2914458873f1a4e2692052c50713e2144c155800f075e004438c86a70b16263438780a513c2217430e88b5239e3172387c66304e2257c01a8e612889029600783af0022135c38c8a150692370431c80a51349162e155800f075e004438c8a1517ca26944f08a1112be00d427f85ef0206029c7c6863110de198c79445078a26003c1d780110e32285415588ed176a22ac45688af1b32354c6818bf509ee13e476d8cc7131a0f140618be505fe278426b918d1936170c2c581a9128248fc3598507141e3ebc60f86430fb1141e5f28f4889ff00d473044419e7a02fa1d7c3af0de61c7400743af875e039c9928e4f088227fc46088bf0e7e040c4d28e39131a4ab404e89e109fe4a7a220c3af01ce040c37989a50882278494f827109fe2fe41f444ff84e219945948a0e875f1bcc1d7845d8202110627080ea875f0ebc50786170882198c1388e030c963212220c3af141e185c3798e4b134a13fc04386fd1176354c79489e101d612d47298050875f1bcc72589ff0cca269414f906713c2294c075400f8e1e004435383af142a117441489e1001e27fc220916b1c963bb2220c70f001e20a42838a0f0c2e254c7d8400f8e1e0ebc50a882913c226940088f2707d22634138800f05fa039c8bb8b0d188e040c0eb8440801f3c9c3878829001d141e4c6870f105227841b289a4875f1c3c41483af1e4e05745ab800e875f1c3c41483af05fa45dc28343af8e1e20a44f08011134a26ec84686c513fe22945718da51c2a22ac64b87c10f4626ec1a482e7053e23b486080830f3a0ebc75e898d0092404c6368f070e46199440e43af8d8a27fc4528ae31c2a43041d789f098d706d466b470f942233d45078035188631ac4d289ff198616046708e0f0e1e198c0d1819f163e121414f907720ce18744f04cc39ebe330a67ac6170f2f1e5c68f4ce18e263ffc31747978f2e235a414cab501d5117650980870776283473489bb0d421a7c22e91f913e226940f382e715e6263472e906913c1117650980870776))) (q (q (ReplayFast.packedGroup 6 0x287c48f89c51dba28b433a821b0a4e364431c81550c621f7427087b88fbb19d4010848b014218540e986dc8f73144436e84e501c2074c11d80770c2a1194214452785ce21c43d18baf20fe07fc30a83fd09c2235428b8a0889ff26bc4f589fb0042135c00784ff21362eac50444ff907e21046cc8d5309ee476c6c883c50c7218aa1dcc9af13d6265c83789eb06ca289a176c9af13d6135c27f89c50c2e13841dc81ff1e1e0f148c4899700920bb44b88f3089ff185c4d789eb0042003c3dc8997060238a43608a09260e198c1388e6b052a13fc2938a390c55012e02591f71335012e7c6886f0e35005e00b800f0d8e392c02588ab176a39bc3bd86d88097208402542958c2e19d46e98e6b1c063f7431788a30c6e3bd453890648097012c00b829f001e1b1c14a86630fba39bc1a482e7176a22b44588d530e7e1a6c414c5b9074d1f7600b8e4b052a198c00783a300961b1c3bd829f25f222844c592ad13be3ca46df86d8852b005c725804b001e1b1c2c0871706da1eec737877b002e392c025800f0d8e1f742c0871706da1eec73783a31b324be471c898b17f227bc6988a7109ee23ec1e28e6b052a511a1d1c0171c96012c14f800f0d8e160474d80310c7639bc36a88ad1162354c39f8c3f1b22198c38b836d0b721dec1d14821802e160c007480b82de22ca388c71104c91dee198833904ca040c388c38314fe37b458f431586da0c5216ac0cb01a620e200bc021002e1b4c38e411f9e7a4cca04cc4631405012e23189a2802f16043ee8099002e347c725401781321f7423182d50206005c0108011009649241b983390d921af4172811f1345026604c896d1c9502663ee85811985012e025862b0ef6026216ac8670b02392c38a8711070e0b5433d87dd88c628123bdc77b0042138c9f680eb25811dee2c08e4b0e224fb433d8eee88c716342c180110042003a00bc0171c960044231863b2492185c4b6446380221634725858108c6040c239861b1346277c14f91c288c7392c7e483f6852701241498463194d005e3bd81030042003c2c18581002e277c26b8c37101618ec5028e9b19ea1f72405d11722cd1f766618a04802f040c379861b0c3a28044d1863b1986005c8fb477b8042003c2c185810e2a1c441c38b6305a91dde35488931a062244544827324e20f6459f87ee8e3730fc610899e8bc31994847456d9d26393c4ed42398ae636342b691b5232e08e2273c5731b1a15b411d8236896f03ec16f44b1941228045f581ab166503de07b84638ede1d62148c5871c9a13844f8417b869614c44534135801e1aa450940b98f1a3aba007ca11002602e450a8719001e05ec4a391f9137604d4081417b802602e450a871905221bb4607817b08c609944dd446381722854009871905221bb460781710dd618e44d2829f001e28340f382e708c60ccc53f81028523269414f80130172285438c800f141a0cc414886390ca241044dd81e705ce118e81587e110e23302148c0130172285438c800f1de22a2c0aa829113764744621840b9a621372148c00f002602e450a87191de22a2c0aa82ab1ae63d7c1e9858105210f4e72e86211d3902e650886d3134a003c14f80b9044e0f4c4c6840b1a4e22847d089bb06620db419483271b9a344416784b12999102e05c869f001e283431d89a50fc21f7c6c48d9920622c442ed89bb03ae102c4f886df25da13e2205c9a5053e003c506863b0fc6354c60f8d9109aa30fc33180b90fc2362481889bb0fbe2c443698227142223b420586de87a7118c1e980b90d3e003c506863b134a362481885db1376075c1808a3687a7118c6cc83d288c71b4c05c8227001e283431d8013115641d436f89bb06620c0416484559a22296a1e9c0b90d3e003c506863b134a362481885db1376075c18083d28173269414f800f141a18ec47686d5115a22bc4588d531a061cfc61f8d9109aa0f2405c898c87930bcc62f8455205a3e841a587a905020f2205cc00f141a18ec05c86d5115636244d2803113760c044f88d9d13c2231c5078b2f03ae36641e9c2cd0186223a05cc9a5001e283401889bb14221b4c05c891f01c60c042a0894307ca113482682cd0a22344454e40b9934a003c506803113760a7c0098a110c7623b44c680b90cc60f4c6c88c1f09aa115419c81030816215439f8fa106da1c5c8748b1e88ab118c36b440b89ca13d4198834b069a1d343f98db303ae0b3c072808b1ee206746e643d3853e21bc43c8b110e7e514c7d0810306da06da05cc29f23ee30fc6e1810310f20cc439f84e51f420db419483271b9a02e411e88f2823f18ec14f905c81bb0cc41ab929d1b85029616582c91a220cb406e94cd02da179c00e80d8802700444d2800f141a004c4f880a5010e437c72780e713760f4c5078665109a18e408f43d39c9e021c00783ae836f390436e40a5802627c400889a5001e28340528a1510ae283c38e803118de26ec4f08943123e38844c641b18cd62002052c00f002627c40d880a5142206dc1d7c0e719121b743298211048a46aa0dbc9a5001e283407389bb0022283c332884d0c72047c50841b1934a0bcc173898d137606662a08ebd18e20272052c011264a040c4d2829f001e283447680a5141e19943ab8d3b117622fc6a9873f187e1a6c31f858e814b00449928103134a0a7c0078a0d014a) (ReplayFast.packedGroup 6 0xb0c0928e511eee1c044ec86631a0209c41b683b70c36020425a8e830836028405189730773052c194410b822a28d445c88bb175e354c4ab810b0cd6128475789ae8217049450f81f113f6282408a80131172366473b82c3146a027c0878baf12ae0ff445d8d531b12051c480810b0f5218fc1dc8a270c364acc25ac6630c19042e0928a1f03e227ec5048115002622e46cc8e77058628d404f810f175e255c45d8d531b12051c21887fb021618fc1dc8413079e171c2ec43b9946a2404a5a82171931043e45b88311172366427c815f0aa5042e3fd8a09022a004c51a88b9175e43dc0768957117e1cfc45d809f03e20b0c4fd8125143e240408583b9132d042e3a48d99156203bc4a08801124619b41ba87b50392257427d810f02160e921dccd89022a07c40a38431058627ec0928a1f05fe0ee45138413208a0f3c2e38edd0bb90ee651a94b50ab5051e08a81f1024a287c4f583b9028d105e28488cb100102c627b881915c62a7c3f48509119643dc2a980b10fe90ee60f8821b822a3fe417e81f1005e04541618125146a28b4274808f141234fc10882db155a0db407e8bb307fa290a0a3c9fb0cb2051a101c3b70db907c627081152496080c0f88125143e1c746379092840726bc08a8125143e28d451384e321be1d5c00985c51a0207c44cb890104063c6c2708a09278a207407880cc84072a1445d861083e33af408a871c824b086c27184b50a1607c4504812513d604549258a350026080c2de8417144d086e08a81f1096a265c1dc924b024a27ec2a38b97043512d608a83b9091b1c7474e443f8cc610665718f76882f20fc41d8baf15c637ac9808f76877307c409281150c2e29320f8c12513d613840f88115058628d4513802f214e2d920f8c11503e214ec5f041f1824a27ac4d784d7132e01240f88d53100e391c21f83fd078a39ac315866317a907c64208115024a27ac2748147a14e326a092c115024a1c7426d4125822a184c09282fd138a04545f2899713f6492c6314125822a187493b41198a7a049208ac14703e204645f289970a160ee465082e5239e0bf44d789c5096a27ec5fa80d110463e5c3bf873f022a38e478080ed06da0cc419982e31bbe27621dcc119028e2f9424681f1270604640a38be5132e2824246802111aa142c4fd841718c620fc4e28baf05fa146444e80ed20a5051e516848d144e07c408c8431004213fc33186670cd2147c6508537239e0bf41dc89d907063b9c53889771c8a211412190c90832296c0a38973170a11c4319451f823207c42468527144e13fc33486670cc610c428f853d172e01441dc89d914e21394722842f1089147e08c81f1091a149c4cb8021145a257c46a89fb18c627144a982fd02f113fe50f848d144e28b42e281f10232008400784ff0c7e18f428f88d51412149c4cb85ff0a7a31a45cb8051050a0ff4247884523ce0db41c18c7e8bff282446a890113f631a4207840d18be20fc6cc8baf192e13e487580cf018e2542293c5431f75147e0f8848d143e289c2e281191202328417282ff05fa265c4e28edd09c227ec92780d114c6208c57f897489ff123450f8a270b8a046428f853709fd147e0f8848d172e43c227fc48d144e282401088d50232003c29e854318d227ec4cb840f18be20fc4208d99175e354c27c90eb019e256a279c82f1f81123608c8fbd03e2046424688e70232123481a850b0042323a246c1191642265c01088d50a1607c408c85bd107e323c3d189af00a212d450f8a2d1dba19d440482608437318c4e241f1945a046430d8a2703e2008410d86b5135e187450f895f02f227142468103044e3a1a246c95f00420e0c60982151a62377c2868e6102de2e120bcc021091a308c16682ed02f20e0c6098b1f042a22cc286448d9a220f2c80f870b0c6e18c424686608797073c10a42ed8042308c16681792532517c1b491290cf6098c65d863483e328b410d86b502320bb47cb84eb09c207c4384870b0cf6324c16e41f18c36187477384f31a2207c431b8e650c610bb608c861b144e187421882ed0cc6199c33483b913b20e0c7208f96877326bc4e282e7143e3b7414f83050666230c63f87c3169a0dc458d87df0eaa08ac7808fde85db04644d789c505ce187450f8edd04361ad4359829f0c36289c48090f10c7e0bb40818c7f0666230c1b8836f0f862d346a987df0d360e9c0d9885e85db0a7c2e28ce9182601440ff907f0f421e7c3d18b49154e21c42ee85ff1b8a1a6a10dc21b188628b210dc1190c36086c4ec83831ebe1c4c7e7851f098a18a41228c1b25a9086e08c861b1cba289c50489970042003c28589af0c3a287c48086cf082e20ec5348a988233086c08c83b9143e008484984e111a9086e4f581190772265c26b89fb23b640e440f88071e6226ba08cc9eb1202086c513811913f60bb41e58a1f23b62f8c7aa8aeb0c7a20f43ec43cb8436289c4f58021001e35242838a0885db086c51389eb0042003c08c89fb1a92282426b850713d6287c8ed903917c63d5440f863d1aa63ca44744119945a13844f5821b144e135c010800f11aa28249988cb50a2a06cc0d6882710562ebc5a48d53100e2a1441f8d51087a3c4c1e28047123e271408c83cb0bde26bc44f8ccd1e5104665138901143e4ad49f48118843727ac26b802109fe0bb42a089af1286)) (q (ReplayFast.packedGroup 6 0x2794084801700b6008400786c709ea437466b88ab114a36645d78f570fd213dc28c8e9f1f02153c23d818501ea143c3b6409b80fa005c02d8021001e026c0a6d3611935026e03d854300fa005c02d8021001e1b1c27a8c9b107e20f46cc8baf192e3d5c5888b0b0daa026c12e8517029a1d6c50141478d8e437445588a5115e36643f48d0309ee153c18c927119360eb4756407b80f6016c03e80170042003c3638331028e08649738e4314fe04cc2a987e9114a06aa10cc0210ef5051e198805b002e008400786c7028e20f409688190fd2154c0998a7f0672040a0a3c3310042003c3638b1110621b542a785530c72116c0998a7f25ce38c45cb8c230bca2eda096c331002e326c1a48c5f09f2030c1328219136901ee02d807d002e008400786c709ea437445588a5115e36645d787e91a06154c64d807b025a1e4405a8311028e0bf44548f5719ae030c62f81a9247e261a188c5d1002e2fd415183b5161613dc8369271129904b603d85d100b601f4010800f21ba22bc6818017193622ac5d78d99025a051c5fa8311076b50844c543118a2e2c2c7478d5c828f26e44da861d0f8904b602d8021001e1b1c03e801721ba22943f4854f076a22bc6818c9b0aa622ac6cc84f505fa2e5c4548ed71eae277c66b84f724e202b40b18c4b102501ee02d8021001e01f400b812d0d8e437445287e90a9e22bc68188ab1b3213dc18c9271075a01ec4068760825b016c010800f0d8e01f400b90dd114a1fa42a9854f115e340c4558baf1b320aac64d831119fe040c1c1812d028d0c464358517161635747bc83e11d1d051e16e80ed0d8e437466b88ab114a22bc6c48d99175e325c3f48d03161613dc5378edb1ad2153c2a9831924e20eb44358a031402060c9f48950825b0bfc161407d80b6051c096807d004213d436982c305fa2d5c62381d70ef628f40bc8fe71f2d0b0e142805b0042003c36381f1115622b445788b11b32354c681873f05860d245fa91a91b7a2602161c983133623644de81b5053e18ec73b85c307921a5a0f8c6c71bea375a0a3c12d00fa016c01084f50da614dc0f886b7028e311c0eb877b147a05e429092b6828f13d409284f522f2051c411863b0e7e390c8d441f180fa016c621893f24aa14dc0968021001e1b1c3698271028e2d5427c8adb1382030c45588ad05fa0b346c48d5303ae30842ed89e2828f016c010800f0d8e13d48bc8d9911561b52096c4f5219e016c79382ff16f614ec07f807d028e33a46a3812d088e16b4384852e828f016c010800f0d8e09c456d893f271222b203ec50700f9042e17280c481f713dc01a8d4c80fb01f402d82fd018901f602d8021001e1b1c36980510202187429b8175031e0f1427b8d9911563df203dc8ab114a22bc6cc87e91a0613e42a98c5f1e8a02b406a405b8da613d41618147002e01ec017800f01f6016c45b807d162220c436c8b2b0aa5016e0a3801700b601ec08584f500221b4c16186fd1eea2ed445588af1b32340c64d866513ca2f94652410b89ea00bc00780110da60b0c7848beb03e210c408588cb176a22ac4528d99175e2cb45fa89c922c22582085c4f500221b4c16188b71622469418b40fb8022051c03d84f500b6005c36982c306da4a5445b88bd1622340c8d28c9b01f63c2418b8bea81f7004436984f50586051c00b805b00f60db494a88b7162246940758081917a340c64d89df062e26d203ec05b152901ee04080110c36185c0a3801709ea1b4c02d873707ee003c03d85f3058601f461786fd119622ac45288af165a2ebc68189c9193620944b0408189ea00440a3801700b61b4c161871d0d763a742a380eb02161cdc007830500fa22ac45288af1b321fa468184f909ee153c2a98fa324e20eb40af928280b71b4c27a82c300b622e445b8d991622416436c405b828e13d4369808100b60bf400b801105860c4438086fd06da198c3d78b1f203e21ec108808f01f6003c2d7846b0846131c2648f7f18a90c4617e87011fa2151c1b68e73016e2c7a02dc147002e004436984f50586020418884f5002e1b4c16188b9116e3d5c588805a86234a5437e836d0cca2c7c4f28a0301da16cc64d41f18da647cc03d916319060fe20a3c1470da613a40ae414789ea1b4c0a388ab115e366468185ff175607c47fc8311002117fe0a388a515c622ac6cc80110da613d4161802f001e161c2ff8cf1194917fe3698610828f1b4c2ff81470c231c7479345ff8da607c408041478da613d4161814701d62ed4784414789ea00bc007814700210c4600788830b0e2fd4188455b815a057c09f407b916e22f45888d03193601ea28fd35b115513fe0e9924682eb00840ba421b850e08520f8c537111905365758b111062463427b86d9078e059c3a687490e562f6c87f41478d8e051c2c3814d132227944d484d71936012441f883d100a026c21e414d8b0e1b1c3328b650dfa261c4cf88b9116e22ec6cc8c97162220c46a984f709f23c6c7dc8fc7018e293a0a3c8f526062382092c983136a26dc5cf89bc822b18842218faa813f05340084013828e07c44fd8125143e045451a809f0a6e2234513802f0c22214c00988b901023b746c48e7515a9027e0f8821b013d042e1fb80810e6d02864138baf15d622e427b84f9079e259204fc115146a027c504810b022a004c51a814703e2) (q (ReplayFast.packedGroup 6 0x354c0078a1302c626ec47686630cfe1a0442d8015210a26944c68eaf23d6295c780477f85d6034c57e475b9f2e08441228e13188106560c881950a311d5e0b189ba8e734ffc5d147379d3229c2391c2431b751c4617d8b27299a4382361c1e720fd1aee620849390160cba112d3af1ccd0156121823d044a00542328fa900a9121e24984868cc3003c509865985ea2692319c5c50e7229622d9d085131914ee0078a130b8a2f240eb834913760ce44e7834b069a215c50b800f14260cc447686a9111622444498b4915d6354c5428273168a340c56e85b313e2341c1eb853b079e13e43d4898d018e1d1440082f700da50022d9c8ed059e038c4c681b50b6606048818a7e8c570c9c197835d11651846145828f21aa0c9c40582e286e3202c19341638c560ccc1828611264a285c1b685ff112a1cfc0078a1305d60e9c0b185810b721c5c33190a082c717fc445861106de0dc40078a13169a0bac15083330572225439f88931a0623b41d38163134a181442f85ba8c570a7c4d246118bfe225439f8ed1134917fe0078bcb1425120634d869704b612043d445b390be170a2d6c2970a59168e00786ad1425150e1758b9d0d5a120c5f9453b8662075c5ac445991122a7c4488d530ebe128c6bc9036872713ec4f8418f941a00845104189a43e1b4208ec6ad11121b145968ec30e0d03862a180e10c3214ec08e8051031214f4181418987de18640f9818e823b03841f792a90c3217b429d8e251e2e198c6d5889f168e42cc29f81f30a22455c0328675188249d47e5818925ce2e2a070c3ef255218642f6853b1c4a3c5c6d58b470726038408e904f10b61efa1c9c61907de4aa42f6853b1c4a14146d58051072611622a1c619160a2de229dc3ef0dba07d42f644bf8c6a18c499b84bf12fd14b6041922e8a4318e482788a701ca4122184ce3906123c0228fcb310ab513764d280211361129635588950e7e2244542888b169a0adc81282a308c208242fe4187873e061c1d3449f936e292c4f74025804a00a4115446b85f23ce2223d2ad17f200bc4f289f5141e016c2c38a2701ce274c26b8ef887f307044fa83f900b60264513909922c50fe64fa805b144e1c6479343c98cfa2d020e0c021141e0f244fa805b144e1c641dd82710382264475489a913ca4c1c2838a028383016c5138719077609c41fc84db03810fe60da805b144e1c641dd80991f9e16f41b688470e7e38e44d443c987f226441e487190d4a2ad413881c193ca348c4208d5303810fe60108a0f0de62fe44df89a907f2289c5f286c7176a1eec4f288ad115e135c6a98d030b763ca418c85890502258a1fcc7191d790f2651381b500b627d41e485bd09c2005a1e4c05b13ea20fc42087a3100a354c511803518ce279439189a887331354690433d9126340c4448ae31b8d0c4e8a990d928110c460d98cd68587423445287e90d8a1c041bb8349082e2cc42a9855b14ee0a9409f4295848a37344b982368513142419e875484f734141894265853a389a0cec27b2219060e144808f0422407a0b5c59715c61fa459684170aa62cc409f41479372280401889a2828b26046de898e8263117c76041279b9a09140ce832c815b127c255949e81372e64470407d8e563a5a03dc5bb1f46132461c851680b7016c03d807d05fe026c05683830e1a040c8bb8443127e09c425240ad80f601f45d58fbd00b6049c04d80ad002e0bfc010800f0d8e250c43d84c1097a39ac3068b930d661b5445588af1b32340c27c85bd018606a4098412780b601ec03e82ff0042003c46b91770d8609c449f889713cd02b65d582ff0e12383c74e8607242d026e03d807d05fe016c04d867f10b621ea04dc07b00b602b442d8b6700b602b4538807b00fa46c45d580170042003c363809b115622944578d990fd2340c2a7845b00fa016c03d8bab002e0e2c42d82ff004213d40b5894309f216f42dd80c3035213240938c531a62108c05f40ad8e2e016a03ec07b00b601f4056812d8a5a2d02056c05b00f601f409680ad0e2d04b633f920b10b62c4a08fcd7505fa2c7c80f80c5233903ee33a8dd3015b46147cb409b8042003c3638e31052a516a03ec07b00b6008400786c700fa437436a83310c72026c9708c230e22029c71886750c61026e02d807b00fa008400786c70daa18e486e8331028a06ac52d8e43113e3f3203ec8af1a06005c7d185bb099216f4455807b09ae366427b83c5175e3c2c28b898707fa44f203dc05b0042003c363807d002e026c07d807b115622b445288af1b322ebc3f48d0309f2154c2de8fa3063202b40c18f0b0a321fd44c8898f0c7609ca03dc0fb00f6099435b805b00fa026c010800f0d8e516c86e82c306621c4207dc07b04ca1adc04d807d00b6008400784f501f6227409690dd06620b2c8298ecd023d04b62e8805b00fa005c010800f115622bc6cc8d03025a051a07dc07b04ca1adc359805b00fa026c010800f058622ac1888d9901f50b0e01090dd028a0cc41c1914514fd099602d807d013613d403d85470042003c363826505fa0b0c0ba8f7d062313d428f42c385fa026c161426580b609941c4807d013613d403d85470d7a18741618c4707960e6426e426580fa026c27a807b0a8e1af430e85a30585026e03d805b0a86026c13280210ef60d244da426580fa01ec2a1809b13be) (ReplayFast.packedGroup 6 0x47ac7808a570b85073693883d8805b285c29d8163139e285c1c18a17001e284c2ba8a151422089417586ab11162d240e686d1005a1a043258a0d0b8a176c1568832805b1b440078a1302c6273c17586ab1122354c56988950e7e222454f88ed005a0a8c1528a7107e216044ff85170a3224640d68191074100b6368800f14260bac355888b169a2d247cf823d005a27c40658931141a192c314423d801e284c0b189cf05d6056c7a18a4913e21bbc193823d1b19073650b800f1426058c4e78575142a284411282eb0d5622446a98ad3112a1cfc47691b508ee073433184c30d2a1a5c0c084cf128214b455141cd82c6273c1ae91b514be285c0078a1302c6273c720847706620bac35588911aa62b4c4448a9f150a222c5a68aeb11da2974317822d0486119423380150152060454089ff0e2e160401684590a2e27c448c840d1db60a8c2e690f5039a07744a842258aea285c0b189cf070608940078a1305d61aac44a873f11222a145088a1511da1c2438686630986060439b86a305460a9423085fd0bf607fc48c8af113fd1cde0078a1302c6273c50a91b508ee222c5a68a1105d623b415b8737005a27c239bc25b11162d344448f431e32252a386ca1514220894384870d0e2e08940078a1305d61aac4458b4d056e096c7cf8163139e28548da84771126340c4448a9f142223b42c0873713fe48747c08f450e9a252c0f0872a8e6f058c4e7835d1682090c89d470d801e284c0b189cf05d61aac44a873f1126340c4448a9f11222a1435182a3054a118453885810e1a1c8c5a0470d91da27fc28b90e5035a2462384c6390c521b460b186d1139d089631c8a11142a058c4e78331044a1a04368c14309851a06198862982c6273c193862f02c6273c6e6805514fd16d60168a108b670a943954575801e30b4509453b896e283a290c6671269139e26a8ad8805b00b436e43ff9f2e091493343f194b629c41218b40847303b46d841978aea08e2016c00f142600b433086ac805b225439f8197005a0fc411289ba87e3003c509802d06da0fc44c691eb13490fc60078a13134a48ac1988bbe848329243718e3c844b058c1c189ce832f00b41b683ff141e003c5098a17032e437c3308ae6832f065c007871f23f1065e0078a1316da00b41b68a170ada003c50988c101ad00b60078a13044a28341ff8a0f032e285433086ab11222a144458b11169200b412087170cc644fc0ff863b165e33440eb853b27fa2f7a0cbc1971f9604d40cb83ff11122b8c50b8a0f0cca02347208dcd0a1a4cdc1ae85e6858b1aac4448ae3052239420cbc661032e08ec6c683f11376089450683ff141e003c50984e10d52225439f8889153e224454289ff005a17140de91e70e2e21a433186291566060489f86ef06624214230898d1e0232aa0cbc3f11376089450683ff141e003c50986a911222a14016871702ae198c261913f03fe075416d819705c60b04162819b02fe501a1f8c3ff141e1bcc3698225141a17140078a13037a23b40b182eb1796273c4488889112a39046e68a850e7e138433184c306622dfc4ff818108c2103c48c874f054a1b443c8422587fe283c11289cf02c626ec0fa84e113fe0fc432584e687e3003c5098a15044e198429086ad0bde22441e283ef100e35444f0422584820ffc00f8e41048a3734286867d098605bc920904f044a0fc42f785a387960b8a120c3ff0482273c7208dcd0a1a05bc99b85e68483285c749824089cf139c0fa93bb07e217da120c661001e284c18286ab11122b8c27089ff264a2302016c02d1b9a14340cf80ef82de179a016c02d0cc616041ff8a0f037a273c262870909860f244ff80ef04822852077c00f142623b433086ad111622444448b111f1a2a1454f891d13762074392851901de16ca262c4c5266e16d2120c9470ead00b600f835b03a239044e7802d097a18bc12087130b4629243718e3d0ead168e31c89cf001e284c50a82270cc20ce4453424189c216ba016c01f06b6074c12083ff141e00b40d182e287ff12dc2d1836d001e284c50b83ff0d5a22245718a9f01ae3f2c28b870507fa198c61943ff801e284c172821105be035c7e583fe8b4736c410880ed05b60b940078a1301ae3f2c6274543833e339225bc6810b0204b44ff800f142619843568889153e33f43408581025a27fc25b870d1376150c2d189cf070636c436e4543801e285450986610d5a224c6818889153e222c5888aeb11da27c476d8bf50a86146479f90751216331c07a825b0ed61d22386c5a3139e0e0c0078a130d0204b433086ad11122a7c4ff85810a3231e4076920f1319168e25b800f1426198435687b9111512de340812d050612dc2d182e3034644bc68c86148b471c3439b82fb131a06d433086810b0231d42d14737934a08440ff84b7001e284c3308681025a0a0c4dd8bcb02c6222c44889cf15d62c6c9bd86dd13e20a7c11181e7141a1d047a3470d896e003c50986610d0204b44ff858120160b7225bc68107061c342218a108847108c25b4681801e284c4d282f50f5e26940ff8737139e003c5098163053e26ec2d18891112a1a0458d873f0e2e088c1b682d303ae304491547b996222c7450a47af8cc21cdc4e7800f0b461a0438b885b1422087440d860f083e12ec0aa864b0c49108e90d84230c291a0644a873f1122)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c8bf846101f108f601686d3096e437a11ac6671dbd04d601686d321be24cc1c1802d001e1b4c99590de81f316ec28b84a110f900b609a89bb005a15d450a402d801e284c09a89bb05d60ab401685ff111622245a48b4d15c6301407c8a0f154a4ea440087ad047a171418982b1054607843ae919504690ac6016800f142604d44dd85ff11120c4c476888b15c6301407c8a0f275208f42e282eb1a5e0cdc4ff8aa510022bac5a48791054a20bc1d585dd09c20ac41c94337a1fa2462189c00f142603e4507802d19b608f409a89bb0bfe222c676802d0de6392c0078a1301f2283c11e8135137617fc4448ae3180a4ea455287590f36200444a873f11222a144458b4d16920bac4768313066e2a8c37f891504110cde0ff8135001e0db487c43138b8a0bac8ca831303d20a9437d914f105e0eac5bf423d805a04d44dd85ff11122b8c07c82ad139e1bcc506823d1c960cdc37f836d1422192c7cb83ff1c8218443454337805a08f407c85e0847b03e4507800f1426336c01640f9805a1bcc07c8e4b13fe08f41ba800f142604d44dd85ff11122b8c602888b15d60bac19b8c4f165a1d6427c876f0196034407a40f9847a0db407c898d01fe2c4a07cc513005a08f41ba800f142604d44dd85ff11122b8c60288931a062d1417581b516a21d643b78337184a3cfc07c43378b6a27c211ec02d026a26ec2ff888915c6301444a873f055a273c46086ff166a27fc3318277131a16d40078a1311da08f44f8427781fe3e5c6d89211186508f61758aa3036a38641d2834504ee23244884135801e284c09a898d05ee2b2409a898d036a003c50982f7005a23b4571823d06ea0cdc50a86ad1116224c44a8b111a061cfc0bd8299853216f219bcae3047a0db415689cf164e0aac57b802d026a1bcc007833721c2344438f8400866f16d4a6642c583a23e5a11ec02d026a263411e86fe853324a4148c5011b3d08f60da800f14260bdc3568893112a340c39f83a50d22170a09ac00f142604d450a82fb055a273c11e856308ee269417a802d11da0e3c35689ff1116222444a8a4b16222b8c39f836d05321c0470a8928847b0bec15689cf047a0d645df80a4847b26940078a13141a355c4448ae311162c4417d82ad139e0aac016823d09ea038c14888ef076e284211ec23d142904d617d82ad139e0d641658bbf018604d44458aeb111d08f611e86d8855b003c5098659001e284c0b189bb055a285401683050de61ab44448893112a0cf45718d030e7e34ec72886631c960b1419b898d0aba12bc0398075024644ec50844af85f6410496c8ade866f0dcc47681b518560e942e18335066e09dc42f42c5801e284c01682c50d5a22245718e511a76225439f833d111627c41b988ed141a12bc0da8c2b074a0cd419b8a610e920f5c88344af805a1bcc0078a130d5a22245718e511c9634ec0b189bb131a15742578a0f0da308447cb44af8be61782162c00f142600b427a82c4855b003c5098661095d00b61568a15026a222c5888b1d055a285c0078a13139e0e0c016898d18f216048f6402d942e00b44dd82ad142a04d44458b1118e61c22156c6d1139e285c156873713190ab650b802d13760ab450686d1139e1d043ab8f8f0ecb12dc17d80c51a6202fc8294757a0821954198800f14260f9c2f781d70582269417a86ab1122225458d873f053e48ac6b282228e83285c39b898d001e284c4d282f5177e0bec4f88c7b059516ae525885b01fe16ac0954737934a1c3e0078a1305ee1ac444a873f1126340c4488d53036a003c50988ed0e1b47ac780836d14ae17043878eae8da300b44dd82ad141a285c0078a1306b23e3c1c18a7f0e1253344c686a922da438444889a503ae2c6c130862983fe0b8c60484eb25990ab6314800f14260ab44c682f719de2852314c00f14260ab44c68c8d112a1cfc31483311e022692314c6d30b6a003c50982ad131a323444a873f1126340c4458aeb036a0bdc01688ed0da218f429885c30d260e9c1d28a570c521f4a368c5b513e2003c50982ad131a0bdc01689bb0da2075c63d82ce8bab17545d146d1801e284c3688a168e130bec1c192d914fe22cc16e46d1896e502450742ad801e284c2da89f1055a1aa4445802d1376285c25b8a0f2812075c97184678186432a156ca1708ce19842da800f142627c435488950e7e222454f8891150a222c57582ad005a26ec50b8681801e284c73b88ed096e0bec507868113fe157452581ff06da216c56583a1073e454c24e81ad036609dc3834681896e283c0078a131cee23b455986810da20db416e82db01da07fc28c870f15951b461cf9153214a1d243aa90f304ee2b2a340c1ad032a0e82322cc5914d21912156c00f142619641564645879e24f2156c5b513e2003c50986ad11162bac3228e77055919164458aeb0c53428c4f842ad8b6a27c40078a130d5a2224445802d047a285c476910707aa0f3c4f082ad0fa61d24534893d08cf171429d42ad8b6a27c40078a130d5a222c5758b49005a08f450a8a17066a097454189bb139e09342e890e11a2246844d281fb15ee226c9448a0f0cfe107c30a423d801e284c4f886610d5a222c57584f7021219840078a130d5a222c58886d5069623b41a686450e9a1d9457583cf047a001c06a84f8847b2c4436a8645212225a457e4225836a) (ReplayFast.packedGroup 6 0x5425c845708a60ef405f8bd120a61adc47b40a386fe1842044c2e307ee1844019852700a202141ad80890a1a0ca41d491b5017e43a41de83df208e4cdc35b8f5e810b00cc22a83f706b6039c0078d31010a06940088e4b0b5e1b2c0bf8fbd0146198c0d380ed019a34ac1d089ee834f00cc1fb835b1a6202140d285af08aa00440bf8fbd014619dc02882dd05c6182c24786b711ee0f4c8da8491092a44f2051ce830c1a028c20d814b017e0ca40d3835d0375069633a81a482ff0fdc073800f0de6392c05d81391de61bcc00785bb09ae278c4da80a118c643dc44180ed0afd04e6365883f10762ebc5718deb1bb61bf205dca0113de1dc44ef408587ee0d6c6988033001e0db41c0837f0706221c9af80111c9619dc1598d050c1a0b4c317863707fa0f0435e86391492297c3708325017605fc0d489671346277c14f84d7113100ce22a83f706b6039c00781390c3634c44a1808511ee00cc17f832d07020dfc1c18015002216bc33b8243073a303c0bb84f0865b23dc16d83d30c0e0e72019c35b08aa04e404288f70c360fdc073800f0a8e2c8c35f832d11ae004436583d3073a198c303803301990f4e7008c0e873b46d452f839c865b0fdc007836d07020dfc1c182d3002a00447258677221a358430a40858c36250c1fb8d3101ce003c38c86b50d66004472585af0d96090c16f82dd0c0e18241b68381010a484c5a78b23221a22dc418832d149237e403b432d80e6137c46d84c6848702fc1e083c3048603f4521920105b218bc43d86512589090e07686cb1646022479e80cd0342198c1948a5f0c5d04e622a862108620fdc1ad80e7001e34c4196905305ca0bfc35c86b511ee2dcc121836d07020dfc1c180150022392c3659295117222dc45d88bd117e36645d788311aa6340c67985531f4637ac206813884870b8c2ac82151492090c830432d87ee0d6c69884550c4202fc1e083bd065a0ea417f86b9239e1ad479e845111ee024c711432d87ee0d6c69880bf08aa0e0419683d31e790ea61fb862b05b6090c10a432d87ee003c38c80110d960d6c7258d31017e0ea407684550c4210c4073836d07020dfc94a8015117222dc45d88bf1b122ebc4188d5317324db42a981398cca12741b686cb02660cb411681390a9d0cb69338a5f065904e664b845d0272269c22789a282730a7c78d8c3f08fa117c40a880f001a04e440082050f1511764d089b713e627bc0f3894488ab0d6c07383f71a620eec40b864b0d6a185c2ac82df017e0f0c1de87da86b7039c1fb835b0a0e115440b861d07d1115622a8f2d017911561ad80e708b90e564d089dd06ca26221adc51307ee003c1ca843122320d6c043827124aa02f400885871f2e06f44fb8a230dfa22e445b8d99192e1ed44188b0b0aa6153c05a8a1b16fe129c1d884f286b70e5429b911901ce0fdc1ad83ff1f2e0914606919f0b6e1844161868a86b7194c52f81fd1f2e13ac12293fd1b9a467c52d82d9083a14bc262835a872b039c08042c38e3223dc05e412f8d8e0d245da8b8b19ae229433781b315c60b0c1ca8700824b003c0928fbd0c364464725812e8743318c4dc412f84e20144502807b9eee22e445e8d99175e340c27b83c500f5049627a805b002604bc073800f07422eac09291c913250e8602d801304e2039c18286a7001e1b2c7258a05019a3ddc21c88b9116e043c6cc8baf1062020427b8a790aa6153c1e78685136904be0738617025e04045294393835a0ddc1d042bf804e00a415f4163808602f472580870d4e00b47fa88bb1aa6058c36e833d066222fc39f81d3063e0b6c17282ff06550cf6138944882c7065c36e40bd8e3202f204fc271013d04d645d8d530e35033e08189d6805b0044519400f805a0ac45238135142a033c4dd85ff11162d340078a1302c6273c17586a1067a2834325871f24b62adc19891b5056e12540eb85f6867b003c509802d019e26ec09a8a150bfe222c5a682b1148e058c4e786a111da0c4c38f833d072647e44f8439383c200da19ec00f14260ac438f802d0d42033c4dd8135142a17fc4458b4d16920bac34f82b7198a176a189c2eb21290b2e55186f91e890ac637980cf1376058c09a802d0fd61fb429d89a5019e26ec2ff88950e7e224c6818891150a354c4458b4d001e284c175802d0d421a7c476860501720d1c3a484d51b22148475740b9853e11841d381870366217c05c423d866246d41d3847703661d22067c9a5053e16d40078a1305ea1ab44488b1b019e1bcc11e8135142a0ac450682cb139e1d0438787570eca2632165c35921c21c241c18a7f22da075c314822285630ac44c685d1001e284c4d282f50d5a225439f80cf047a04d450a870f1e02273c198845521c10ac60078a13134a033c25b8a0f0b6a27c417a86ad112a1cfc4448a9f11222a144458aeb047a00b434f82fb25c60b2c0eb83310d025022067c02d001e284c2da89f1026a28542b68a17047a0d6416582e50d5a222c57584f7112a1cfc4498d0315fa3a4c15588ed05f626944c681b5019e31e42e186f908fe3e845be83a0847b030c11e42ad85be2fc4829423d801e284c2da872713e104d611e8a0f005a24cc36990df1c5a198434f800f142623b409a866309861c841c386ab0e2a222c4488889112622542c083c91bfe2c446a98a85153e340c39f89ff0662)) (q (ReplayFast.packedGroup 6 0xcc08186a702c6261c0bf802d032f049427080bc824b0bf438c8b0d024a1afa0bfc665253d058e14f803302061a9c71c88a106da0dcc1988339203e00b4611801307960a3c64e415d9286279426b816302fe26fc0b9815d132220fc690417f935200cc081833305ce3c049ab8ccf1321058e01981030fc21f7c3f187c11aa60af4138815d137e3cac7c6850707d2004a0aec7a31b0e27944d4894302e60bf44c8857705e606d4024896e825f016c2898033020626844ee8b1d115622bc4588d87100a340c39f90cf13120bcc02484cd24760a4a093c6650ac904660e8906281cf14f430e8c5c817b004c02d839513e9028e2dd85bd09ae35b204fca012136278a01ac9b51e52266a019c03309c600cc36e809f006a0e0c01981970afa02f405180e7023229fc49381710bcd04660be836a81cf00d41c1901f014a2c7a05ecdcd048a2a7204fc0350706027c05e80e71dce37342868245098605bc9208b1f170a0a52073c6dd006502f601986dd006a027c1c180a3017a0b8c9618ddf090a05bc49385e6817b00d41c18033014a304c17f80bd09c2041a05ed27f034629c2052c1d30926377a051c035001e004c1c180331b6208442708c13203e466c60d82e505fe1aec7af8c0903a21ad419890e70bd624fc8f087df0655027e1c180330e3232747b482c323f2138433f8e0f183636c47bd4035806600d436e408593463ca44ef4035810a004c00780110d9600cc0cb80351f96138405e8119013e09143e780a30cb5027e13880111fea22ec6a984d0806b00d401980850026065c00780a5075e09c42708127013e039c74441278066021400980a5075e00d430d868905660dfc5ec86bb2691039e50280110d962fa435a92b105bd0296008800f0b0e00d4042801301ce004400786cb026a029464f93fd02ba04bc4d540a59176354c019819701ce1bbc052812682bb0d7419088b305c504d61db8ff4825f00d4042801301ce04bc72f8c9f27f904be042801301ce003c00886cb1fea22ec45f8d530e7e049c198812f065e0db476c89c0825f00cc2708162824f00cc0cb833c81d7091431a80a5a7fa194c0fe4035810a004c00780110d9600cc0ff821103a63f2c270803501120edc25f88b714be20c46648e5e8113004450d8a051932288a01ac0850066004c27085af03a6073c1088197003e46b401a8119237215ec21686e30caa310426f8475098d00d601980350dba091425f4085810a1b4c00780110d9600cc05288530e3a3af47d381b50112093c2de883f107a20ec5d78b1115c643dc5da929501da2e8478440a5810a1b4c01980eb006a029473040eb8da60214019861301d3004400785870da61c7475e8ad11aaa22f206ec8b9117a2ebc6818d691f4502160428033017b03842c5408989c200ca042c089010a004204fc271026a027a044c6d300660bf438e8ebd161a40a2042c0890066138404240a5806600d462b86dd097e3142051c0a30d1502260198639191224fa042c6d3001e1b2c01986a7028e02145728c891e061b745c28126810b3ddc45b88bb1622354c70f94ce80670fdc18280330026016c0448011017a029404280dd136d0216052808507ee02f469882fd1d9a110415640dd8026016c4fa8885025e003a052c085011200cc1fb80bd1a62003c009805b13421b1c05282fd136e03a401880eb13e5029600986c724ee186c30b8d3f01d1021604480110066004c1fb8085017a34c402d89ef110a268400786c705fe0574463829f01d2123430b89f3014a18ec19880dd0dae0c7c8ba88aa81d3016c4d089b7006227cc30b80e882bb0bfc044803300260fdc05e8d3100b627bc007905301da004c02d89f500221b1c1a040bd8066004c044801100b60fdc00786c702ba26dc84688b10e7e02f20aec03301120fdc05d41258a4a0ab205dc15d00250226019801300b60fdc00786c7070602ec458873f0112144c05e89b7093e1dec9ac40bd80b62684018834913e6141c9ac408987ee00cc009805b017622ac5d780850706268400786c7002e34c44af8089042a4d1c80f8175136e00c44f940bb80b6003c3638bb50db21dec4db40898066004c00b805b13de0fdc00786c7114a22bc45887e91a061cfc2a9909b0266277453f8fbd06624d62042c0330103004c02d89f6806700cc4fb835b006609c404380e707ee003c04280bd0022392c37e8a2316ca28142278317010203ac4de408580660d6c1fb808501121c641c187131ed2150c7074089824a0042042c3f71a6100ce1fb835b01ce003c22a8033010a34c404480bb0a4e05fc64e80111c96014421881a711ca27d44f7845d117245820d3c1a71eea19946a141a78d961bf45b0807a82ff039c142805108620fdc007836d0706004472586cb0e0222e445e8d991b0e340c6798b8d0cca117403dc07b1f4502ee07383f7001e069c1b6838302fe004472580bb12d603b41219052834f039c1fb8c9d0022392c0d3832505b6090e17f8242864b1c8c10a42438cca4d720d3c00f01761b2c06686fd01da22e416e82e3175e0bfc0ff943d19324d72044c3f706b634c4042803308aa198c0518215011205fc17182db05fe151c3d880bf266e3cf20bfc3f7001e0db41c180111c961c1405d88b911762ebc6a9943d268e113c15e408987ee0d6c69880850146085401984550a4e014404483811b2a) (ReplayFast.packedGroup 6 0x49540438033020604e400780bd09ea016c009827105fa0ab405b81bd17e2407c2b0836d03420494650838d002209bc2c381b91c6622e445b82a91af636244188b990aa6153c09d83b1094e2aea09cc023008502f603d802324aa021c019810305fa022c29e8b5701761c64009928d04321b6c45588a5116236243f4873f181646a42ed85d903ae0b3461180e506d2138412686dd0746154c2a781bd075a11ec49240bb804609c417e807b24aa021c01980110b0e06e445c8c970bfa07fc556901f03421384083824e811727dc011c02305fa00cc081807b011600bc00786cf017602f409c81990e32004c02d945b13124dcc82f41998d7e310c2a340bd80460bf403d808b017622741568ecd017a0fa42204139805e003c00885870066040c36781b9027222f2011c07b011600bc05d81790332008c017840a804700cc30e8022833302ec045807b05fa05e40198e1b024a0ab408281e5016d05e601981030026016c19c8b1d298622c20b9c05b0066040c58e88af1a0626240da80170b79022e05d807b0066022c29e805109c2039c17e8b57049e15840e781d3041a0b3461180e514ba30c458f8107266e1c640bc408b89c2022c05d807b1f1e0bf4310824f0d8214145fb856082c7005c03d8cf7130e267c0518fe302c5022e27080330206004c19c808b0022005c0b988b7162244740c1c4e3001d05ce0198e510205022e17e807b0116060c299817283071b0478a862082e702ec78a8013002e00cc08186c928b622bc09ccd030145022e166808b1845037e3bc84c281170394010803325320da4272912904c608dc04540bb860202ec06f891f1f3a1c644a1812f81c6150418083e5123e00cc226904b059a452c28840df81760084158830100f600cc06f8bc123a21c641fc801300b627cc52881d705d9037e05d80df0e320eec03d91d0823f27d4736900281bf00cc0818021056201ec009805b13ea277458e88ab175e145409789ee819b06cc5af40bb80220c0403d8033017625b472580df033203346988a490ab23b347b2901e81bf00cc081890f002502ee01987d080f701ec5d580ba819b037c8d340bb817601ec066866304e23b541f484e103061c6405d807b019a047c33182711daa0fa427081830d661ad4274800f0066040c00886cd0b0e41e4051883f107a366441884f90a9e030c22d82cd110218da08fc66304e23b5401984b5084a183c21384e909fe28a2066c07b0176033430b90351f1e4b6c7cb408d8022003c2c380330206023445e8d032286140a066c07b175604e403d80bb0d4e40d41098043001e03340b9811f005905ce03d90350de605ca066c043001e00cc081871900220dcc2c3870519d60332109c07b017640d409c8033020613a400781830e3200442c380a310762b8c381418380f613a40079035274200440b9c4150b0e41e209cc4e100f503364f384d70d3634349a240858a662d5a03dc0bb0d4e021401687190066110c03d8a04810b01ec4d1803302061bcc1b982fd010a262c5498e391c96416c3f240858de601ec05d803302064114673808510da2b8c06686172106010c1388e4b0e05033603d80bb010a21c440290450066339c4f789a313be040c5008a051a160ff41598c330cc64a7a042c9a3208a277c0198ce7053e021460f866304e218e45c486311a220acc6118d310966410205dc07b0066040c009805b019a02ec4f7801719ce0ce44c58acf108e1cfc78089a2817703344a181730176138408f40bb89d202ea066d0350026016c03d89ef05fa233a03dc03302060a4c0c1800f00f6004c02d8339163a22bc4588d030e7e426c4ee904526b101ee2898293019a01ec30b8b9715de151a03dc293019a060c00780330206084c30d807b1312254c38c80112636268203dc2130c36033409c805100f504e60c1800f019a118c353898f18be254c09c829480f7060c007861b019a1a9c03d8f1f005901ee30d84630a26028409c8f3b00f5084e14980cd0066040c0c1800f0d9e118c83c80a3107e20f44238d9910621cfc27c84f70aa6030c109837b07aa0c244cf4213a03a46a2066c0cd22d60a4c8228183001e118c01981030d4e084c2de883b15c6006419084430059084e066916b208a0a4c0c1800f0066040c0d483210426110c622432184e227dc161c9e7057b135c98391c7134d084e06687a50526144c82283010306003c23180330206110c0088ef91ca225ac9b988b901da366454191fa819b1c6400882930a26411418080330206060c00786cf1a62250c15982711eee033445c80ed175e2ab458f8deb042648241c683fd28ba1acc8be42b3a08a0c040198b2911de037c06c8a49078642e49f6835f1845060e14984630a2600cc01082fd187641141598043208624340c189430d66517484242b3802200cc08180130e3a016c8b589f30c763742149cce705250a5638c802c8527144c814424f91de3184829424380662a52093c1271da5069e0d38099813226a44f289911bca070450c41a7834e07f64d189df06ca262a0d3c0210562160c01981030d9e069c009833919ee31ac4c341a780420ac401981030d9e1c646a4932d0776279a0cbc033269905fe17e894302e60574019810302fe267c4c084d7036a065c00886651a7622f468185c10b023d440178473161d065e4a18173032d05fe4a1817302ba))) (q (q (ReplayFast.packedGroup 6 0x13bc0a8802f26ea15a4898402f804208bc011804309de05441228569182a00ba021c005005a1b14518402f8a9a00bc010822f0046053c27781510d3e010c36286a911222f2454281d727fa38dc0ff806916ee054c51340438a9a198c88f84dc806700145ff402f943e1b140c7402380460084117808f152e4da42864023804208bc011846d0c5a189c1979293012d008e010822f004615ac04782450c6a019472f4023804208bc9bb808e802f0bac7cf4013800a28c4504924b16d6145a008ca2b000b008c019810300a6010c00884f5002e00bc02d8013000a008c019871909b6310c5dd40438086001200bc005004644640804011800a008c01981030022005c4db89f505420ccc5d5911913120a149ac89a113ba4dcc3f087e30f461f044028d532406072a008c0050046004421881008087008c08040118022005e2708004802317cc0028023006627746f480110e32310c4fb4011804626dc4d082e70066004c4fb81750495001601180330206005c002802f001e1b3c008804313de39b402589dd17ca4c9a025c9f5005e33dc0074043802e001400880230066040c02183f900a5010e00b8005005e003c01981030d9e01ec150804300962e6c50080330206016c009802300a61c641dd8a048097004408480330206005c002802f001e1b3c01183b5265d010e02d8013002e0014017800f002200cc08186cf00f60a8401186a708c635248768043005a1c6472e819711c218e44f383bb13c617144be878f107a29ec1398cc71aba4fa442f40439a921b3c728844f062d004600b803302060014017800f0d9e01ec15086a700860044725806d1ca2019c45c88bd01ba1ed468184390b8a1dd47d14043802e001403d8033020600bc00786cf00460a14021808d08c6012c63180871301012e021805b00261c64019810300460eec952836d1d6d010e4f7898901022682002c017008627bc231808b26e601ec01980050096110c4fb400580f600cc08180050021010e045809b0086016c009803300420ac438c844322d609c41618a048137022c00b854700b6004c01180330206010c01082b10e32110c55e8271140a0af468e408b8116003c010804280db27bc4c4833300d90266302885e8117005c7de854d00f600cc081808b1cda262419981b50b7a530c423408b9f7a005c01981030c3601ec0118285011602361508f2f1315022e0b9801308c600cc08186a700460a14631808b0fc2299c01681a51325022e19982a11b321f0427b81cb1c560ada03dc017004600cc4db805b0026010c38c807b0886270203dc023002e26dc02d801300861c6401082b1133600cc08186cf137239bc46c89bf1a9226d472e898318be20fc54c82a7268501b636683731dd5019e01981030d9a280c4c892cb2515012e01981030e323e0c0094017804600cc081804b00f615048598ebd0086008415887190026005c4df89a903820b9c4958a18802f004c00b802300664b9c08186cf05fe2c74458873f00ce4f7c4dc89a3028e0a7c17383a714ee06a4061923e80cf00cc0818b1d114a1fa44568d53115636243678cf70a56154c2a7809b027604f403682a10f6a172c2e6872b105e1e34033917f0e9901b60118033133626d430e89bd2316294423d83ad00d90226492855680f7008c01980891d6a01ec0118089130606d44cd804b08c61f9c14f8033020638e4450836d06620ce4009871923a64a92044c07b08c6008c028804b0066040c04580210562069c04486cf01ce26a44c089a7036a17147c49350811700cc08180111ca23ba4533408980f6008c028804b0066040c01082b1034e1b3c0738081010f2644743898e810300cc081833308c606d43f38f0080f7014402580230066040c3538a031372262c4d18127066600b478081a70fc2039c3e088c31401012e02180230066040c01082b10d9e012c7de8c6f01c21c640098017125e22943f4852b0066040c011892f11621cfc973807b13363c044c1407b804600cc9738103125e22c439f91a9115e340c45587c1050a0a843948145158a4cfc0f4836f12f5012e019810300420ac4367802317d2185c0258ebd0e32004c4978147115e340c84d809f136a00c44cf404b97d2185c01180330dba2c142b086b50886012c08a91651b1a075413182c6809709c401981030046004c946804a8087090c011c043060201ec0408bc1004630740974023808601ec0408301178247440118087006600bc007808b00b6004c38c80110b0e1f440448ff503fe22e45568baf2869020603d808d005e008c021803302060204714873b023e016c00987190022392c83d4081811a008c040802313ce01ec310808d005e003c0118043010e027404c8cb10e324c0c008409d808601ec1fc844700210266046807b005e003c0118112811b0274021408580420ac2021c0430026016c01189f7011a1c740428043011a1c7403d80330026016c01180b713ee0bf40748953108611ca046c0b700f602340ae8098811b008415880b700f6008c04681fd02fe35543f2408d8086004c05b851302c5010e011804300f600cc05e871900224c7c0118043001e02f438c808d1f1e02ea05ec08d016e01ec4a98f8f0c4102360118271008602dc03d80bd16ae151c092808c817b1c6404640b7816e187417e8953116a0d9c0bc40b780f6008c511807b0046) (ReplayFast.packedGroup 6 0x3e0474642c393360a7c0808e570d62225439f88931a0622446a98085058623643798539059a260c09784cf23d62284539836d14ae0cc44d9852d1826377c47142c782020b0c72b82c70d56021444588911622354c58d82cd0992114420e89c105aa18e46eb887e85ab266c14f81011cae0b5401189c500ce2c5c97385bf229a0f240ba42d5933617dc0eb889f044618c40ff8af109850b364cd8d911d5e18e433189c10c6216fc44f85f700cd0b1e0428101058626e47378f211112224c54f8d0302420ff422884c90b750b0e08083c507de35144db42bd8d5a0402159d05121b90a362ae828d1495085e4388a8e81631b2c05840a18b1a085a02fc5970141017602f805c845f008c11740038546000a158c1a706550ab66929314852b01d494b4069981a01a2149c07120110a262a685788037153400d42858a9a179a0acc54d02b100762a6801c85071534238400f8ae2003a0a4c149001d053e0a7800e84f7157c00742718ade003a136c46d001d09ae237800e849f11a4007408f811e003a125c6d300461b62124c6d3004633ba121c6d300462ed2058c597016108de01385a4842f19944a4405d80ba085a012c0250fad08be5b781148007000c48d414182821f1a113c6cb082d08660148480842744541e6420d8e5e033a105c6c71c1507f6365828883f313b408a41e585d639e2010c0210e1103ee09680fa83a3009c16a40f187560eca000c00101e1072e3658508838300ac4ae41b98056253202ac24500a906be3278aec82af055c36e41a7a39a00420d2ce57024d068e7348022834315ac0074199938a0bac08a41978046363c08a4005800a082a0c7c0050a950116002804482ff00146a54179800a2b0a0bac00523d905ce002926482db00149b74163800a494a0aec005259d054e00292ba82a3001497a414b800a4af20a3c005238105160028444827300142a2412f800a0c0a093c0051359049600288fc823f001438f4119800a152208ac0051461044e00289e8820f00145034103800a27e2080c005138503be002899481d3001431140e7800a289206ec005143902f600286248177001430f40b78b0e0296274800e813f30144658754813b1b6466b88ab114a06d40d68d99175e2b8c59684f90a323e0446587f481370d3418840978a3202cc7bc87b7105a154a049d1df0b85023613d860c81172c44010808b0561012e0028a3113ae012c4818b1c81174b9c88e407b883a216c171405b963a39c2025c00500420ac410580230a9d01061c180210082024402582e325860a1c1938093065d010600880210706022c03d80a51826016c194833105ca0104046405b80420e0c045807b014a016c0e8819b11664894039816d23364b74020928d002249544d58a1b129e2702046d28d00464b4a03dc26d00f60dc2045c38305ba0b94020928d004628b466f801080830e0c02582e30082377c52d8a7f050e37dc08c85ef077a0302020c38300960b8c02081d3050e0c8c13640418706012c16e808d04d6197c24b80411b62026c04585ec808300841c1832f124e0104049c16f01250236025808d012e026e1c182e30c0e010a04bc00500960e0c19782e30042249c0208215012a4982049c01d018102361c1832f00960b8c0468093012e249c4bf85b114e1025e1c1804b05ba36c404585ea81270e0c0108093012a010410a867f0ace29c2046c383065e0b8c01080970082023404a90190429025e8fe8926811b00141c1926081170b049bd404b870600840258493064d012e0258383004201ec1458a710a520a0a043c3bd0bdd01ee136824900e222ca025c3830042016c11f804a80b74904020404b800a28b42d3800500420e0c0528c1305ca03b4011858103462d0408382fb0096281c4e18bb511562ebc28c404b80461ab44448a9f0a3230b44dc4041864e03bc197402380462ef4010926e8047001434f8023001e437c11386c71462012c33184c30cea0e1c513805b143e21fc020806d138a01ec17181ff0bfa2a14a28407b800a008c00786c721be089c02584c30cea0e1c02d8a1f10fe010403689c51462007c040899705e2289c076819b020a0ca4504807b0efa0f8c4f5408181fa4b5203dc023001e1b1c86f804b0cea016c50f887f0bde008c00786c721be089c02584c30cea016c50f887f008201b400f826703f101b600f838709d642141de85ef0ab2304c1608c088083008c86f804b0cea089c26183870cfa01b428690fb0046089c86f804b09860e1c036850d008101b6011822721be012c261819b0296008c86f804b0cf6089c00786c70cea130c1c3805b143e21fc8988eef237a17ba02dc07b0102008c00786c721be012c33a8a27044e130c1c3806d000a008c86f800f0d8e0cc40258675144e28c426181810cc6240436790890d3e03f408289971412016c565888b1122222444a8b49150a2a7c39f8ab308c21d54041852d0f3a430c9158209035e29048934081800a008c00786c721be012c33a8a271462089c33182e5182607fc6e4913e80f7008c00786c721be012c33a8a27044e130c1c38329033601b6002866314620b7417182e527dd01a631880550c5d019e002872080b7001400786c70d5a28c2025c023044e437c1c18043800a4caa017c0050e42235a011c021045e008c2778151048a00bc31b93691b7500be0118021045e)) (q (ReplayFast.packedGroup 6 0x4c646d882dd00a207fc303860b0dba0b942f5811903ae123c0384079a3ae010442d838b0cfe2da45b384c118664a348dd86dd07f601e44a1813905a60b645a740798c2a07fc1698b05210e075c03c8011077e1aa2057c12d20323c748fe801480e301c403cc1f9132d01c6566801080d300f431c8675008e33e41c18069164e019a023c6750c620554042844300ce03ec1e1804710b6112414180792631011e33a863102aa12f48f38465041e41949dd86dd00e24b2201ec0350be6040446c80851cae011c057803d137a1aac4cd888b112222244498895053e2d245888d5316362a7c681873f035627140b381c3137235a409083fd138219d410e81ff21ae41fc0ed81690012171c83688330bb21b3c31c89b300d20e0c1948331047a061c4508f8682d304840b493a31b223abc520875f267905a60908d69099e135420987fb105e1ea40558f79036636040b441c3806a2d0c0804167806a04045a18e6e81ef128420987fb0ffe203c3b980f51ef211e42a8403d806a02bc4da81011cae17cc04280e1136e2bf4356888b1112224c5758a9f1a0613dc07b85bb007a26e40908f8120da12840f540f7815e26d401a803d1cdd02be4e081011cae00d42f988d9010a1bcc26b86b11116224c44a8aeb1a061cfc05780670da603dc2c085890b0a39bc6e9836d02ce454c27089b714f20f442e181b31295059e35888911aa648b4610829712c503de0808e571a1d02be0808e570d62224c6818035274239bc64d4047806a04040238067015e26d465485811a3e2702057c1011cae011c4e28249137a019c01a86190f2e2702023c0f70202395c01a85f3010a0af4445888911262bac4e08a9f1a06059c4de8047038626dc57e84f7079e02bc07d81eb82022bf44dc8e6f1ab63a447a2841301aa1da43ff41c3806a040472b82bd138219d44448a9f010a035c36e812107fa30ca023c167137a040472b82bd1116225439f88931a06222454f88911aa62bac07b88d9010a29e426b89b709c2035c36e8e6f1ad206f40238fd503be02cc392822105021a6a0b3c0350202395c15e888b138219d44498d0315d60214325865b0c5e059c4da84d7038626dc27086dd1fee4a420e1c4f51aba4b044dc82c50bdd059e0708bcd1a7a26da07bc4cf010a161435081011cae1aac44588911062354c07b86950956153a07bc0850202395c355888b1062161435080350c72270446d8154806b0bf407b86a1138200d44de8101059a1aac44a873f1122354c445883115d62d2416386d3137e51e446c8085038607ac61a82730bb21a741e284c908fe08a41d283a718060db4183833113661f4c6fd83270652056c0b3807700aa292427c849b0ae626da114c47f035a16e4400850f0a9d07ae0e180f7006a26f408082cd0d56225439f8891150a354c4458831058e1b4c4df947911b2021431e863f03d606cc3d487510faa06b40d986a110021e34230869b06a616e418541eb938200d44de863f0c7a18e407b8101059a1aac44a873f11162bac16386d311b20e941d3836d060e0cc44d987d31bf6059c37784f91b1a26da0e1c0f7006a26f408082cd137e51e446c8085052e0a7c0e1863d0d1e1a4c0668acb038e32ac08082cd0d56224c68180850b1217020e1c29f052e0a7408086ab1126340c61a81c303d61e4c5398754844342a416a41df89ae088402393a3035a0baa07bc035137a040416686ab11122a7c04289bf01ee14544458aeb14f20bfa07bc2f1045203b40ef866301ed077e04286cf136600d44de8101059a26fc0c2cacb03fe213a07bc0850d9e26cc4318085006a26f408082cd0d56225439f88931a06222454f888b169226fc46c80f7024210340ef81cd030a06441c841cd8f1a1fc40e68cd10d1a16ea0efc6ab11122a7c090840d0cd2224c6818afd1aba29cc7a28f810d1a217c3c6882f03be425a07bc9bf0cd2199c08082cd0d56224c681808501ae26dc57e8a7318be03da114c08505e21b3c01a89bd02020b3435588931a06222454f8891150a222c41882c70da626fca3c86f31ad20c045bf8bc70cc6199c06b89b715fa08a46a283cf07ae29cc2c0878d0e9e2cc4407855b031108a604282f10d9e08a2180c08505fa0b3401a89bd137e040446c80c905ff035c4db40c98d56224c6818891150a2bf46a283cf14e6104417687ff0ff2032439a8a4104e50bf608082cd0d56224c681831901090bc601a8101059a1aac445947910650bb620887fb0ffe20bc103873485d71d5416aca41183d0b3672b8100858f040472b8035137a2714124810085873e5c1ff914d1b9908a653889b281f32c44418917a80f7135c757869b052e01ec20280470b121d643a385c3019a06d47eb93d280f7135c12b8eaf087a10dc7eb88d0808f135c2e08f13019900d60428047136a26fc0808e570d62222454f8515137222446a984d713360b3401a92310cc6270431c862f01ae4b02023c1011cae26fc46c8085058e011c4cd829f00f626e473786b1112222244498d5316362a7c68182290456048410285f9187e096c07c407b858e040416180511336011c72b88ff03fe03fc03d852f1f2e4b0c5a042c7858e0b0e0808e570d62222454f84310ba226fc04282c3137239bc090840d05aa14fc63c898285ab26e473781010d62224c6818889153e26dc08c8afd1aba35147a28a550212) (q (ReplayFast.packedGroup 6 0x55c1b081bb010a41047c78359012201d404683eb0d62222454f821f128e194402386dd01ae006c0908d6907fa03b40b980df090d087ea4480750122055c04286b11126340c5c180d6811b03940ab808520823e3c1ac8331012201d435888891126225454f8b451a061cfc5c680bd043e194404680d704ce14544c38f01133d087e143808482af060c0728359012201d4356888905e22b8c2708156828b1ac44448a9f202e27b450584030b2a145a072cbbf1092087c04880750dde501c55586390ca2039418082cf09ca075c6888d350d62296c4458893112a2d24681873f181605141339409131e269c11289d084cf274c4d48225132105160428675028909061418636841f083c5f7421f84823e3c10f884901c6099c37782950cb9087e42484e10dde18e404883011f1e087c03a86b111162d2460588950e7e224c6818993135608944ea430190920b62162c2c512090b7e16f85ba8483212412042df8b06161c505424185b2021416f8aab0dde18e44a3809100ea4d2c3588889153e1b7406b8241039e075c05e830d05fe160ca0493352462279217fc9e31402145450c42df85b22efc04880750d62224c68182df01090a1e35888931a060a1c50242df81ae0a1e2c18dce82af28bc50293092219024603a8011128e0244198835920821b947c786e3019e055c27083eb020e099c1438085000a011c36e81bd01ce03bc0da8125024e3c0454c87e10b822ebc264851707fa05ca143d041128e1b9413380ef09c2041c1ac80cf066200b41b986cd26222302133c0e305bd055e0898157010a063c08380471a92039a0c7c0fb00e1055e067802d06e61b342708107000a230445c88bf175e1cfc61580ef24f20bec36e8519039e378a0a2c637041e0a0a048c18f002201d417f8f8f02ae0512038c09100e1051606e84e5010a2efc07781b5024a1bbca0386390ca6194407282cf09c2075c002812723423444143829f1812132406782671c721f843f18d891aa6177c61f83c50cc6144431b8145050612ec0b942ff80220bc608f8946831f00445df8f8f09ca055c3779407202a03940c742878b8221cc6c8426786da4c6438b86631582295c34c421f9812296c1c18ddf050e37da046c1550cea023203ac21f1b46099c2b980e300ea0b7e1f58b3880eb099c7c780e305ca23bc05e905724f201d48d08d11043e075c039818301ae0b7c16d80ed06da25ac482885b05e2292493342f1855649540378bc91611099e10f9041177e368a10fcf8f05ca087c07682f124f22efc13382fda3420b7a178c0ef05e6049a10fc21f024e0bcc077927901c62efc29f82672082363462d421f824e044c06e82e505e602f40779279177e099c0fd84e120ae041c07384070b8a312428d821f1056135c6f342eb89c2041a16cc11f0dd90b5e2e2866715ad0b561088560859b1b2c2c38b4a858f0c3c2a942c5960e060a15ec727022909ae135862e854f401439541b18cda06c211ec67704790a3e317824f00ed0a2e08a8113000a3a52139c5c50cca3b1a136c725148108f6136862e8333008c08a8199169508ee75c90f684433e5c08341f985f6158a0f5c3f317a649a20e1d1ad0dd609c48da41919252317a0c3c6a10b0e448437e416986b244d459394cd1a220b3a0b3c6d10ab9058e4618126825706cc0d68706820b20c429540c9881a0f3c64040a7906220cc2a982a71249022617d888b11122bac54f84f90a32030c07692e307960b7a037c06924aa02bc01e8085002228142c180c9020a2244444889301122a1454f8b451a060b946b48121171a286c31f863d014e5224511899303223614206806e820b00440d386b08193004417d86a901134954042888b11122a7c6b480ed0f020b7442d8383093a286c6928a9f024235a441885830c7e18f44198a2313aa02cc2068a690a56242404440af807a02bc1c4828d019202440828663051e0a2c8ec913505ca04aa096c0c7038104ae0089489014e1aac47c89ab13aa224444a829f1aa61cfc1d38a570d35041604883890e2e160414680111b461ac44498d03215d025619882b08123024404a867d05ad02be034803d015e03269468067188502be5a085130c72021403880af0cc61a1c24e810509c227dc00892550d52222c4498b4915d6340c5d2812b0862286c0d38a2301922b82095c9f713ce29e42914105820a0042057c63900e200445a0871710b602bc082c0ff09c204ac4fb8aa913cd02be5a0863900e21c5c1b68011014f264c8f589aa80e31384621808500e219ec261870b15e2421408282dd07960854388801f03a618d414180730376006c06f407196821c5c538885b24ce3e5c31780a70476119403b92e52775015e2c4805680d301c46ba803d00d2004442d867f07160e2404280af140a46ec2c189ab13ce0bd468740af8706275442d867f11f200446ba836d010a286c31f863d140a1aa42c1888b112222244188b1b153e14ac09087a907fa1d1461989ab05ea47ac6878993009a0bec914842280e301a4008803d015e01c40348639025a058c10882db2632212478e86ef16e20b048e281d482c701a436e812d815e17cc04289f70d52224c6818889153e222c4188aeb02c613e450280798b063a4428c812121362e0c6ae906d035a03da038c0690c7200f4020806700f21c5438980af251a19fc7078c1b210a) (ReplayFast.packedGroup 6 0x253c0f38cb7079e1a8c2e481d1057503f6001836d01f907ce5718b2d1c2a369475041ed86b21d6a0e9c755039b25045208696834319e433b8015029e06841278627236d061605e8ef682a7292414740d79f2e084406b8db081fb292c0b440d785b600fe07f812e80372004065882e8007006c001803f030a035c1f780e10022192c35285f7122e18c4261867d0e160f2c16d82e301fa04ba06bc4e1007e000c0c2815301ae039c3258113020e00145ba882b100e35441e280e90bd106160018153023e1a920a9c03f0021035e32581cc807f006c01f803d0de6395c00180d702a60fbc07081850c9617dc48b81d70c621aac33184c31116224444a8181169a354c58d873f158e2fec4e9899d053e30fc7578223099e08142968c4c830b000c00d8e57007e00f406b815307de1ab44458895169a1cfc4ea82a106660ae406181f30a7e0ac20a9c0d7003600fc01e8e57000606140a984e10d56222c5a68889153e02140e98bfb03ae03a45d341d3a162274a0e6c4e102aa3fdc582821c8337073404240d7803600fc001865703da0fbc07080d70c962e440cd85f7122e130c38583cb235d035e001803f03da038400d80851cae1ab44448a9f0dba035c6b480ed03a507b60018657003600fc01e80851cae0614325819b09861c2c36e80d72372050c12286350a1a2f2c2c181d70662116c099888b16063d720cdc64b181a1b720c2c03f0036395c10f4153807e006c01e86dd01ae2f2c4448a9f030902ee15185b2807f000c482811f0d4a195c4ea83730036395c57c82c48007000c06e819b01ce171400d803f007a02ec067833305420214367812509c2041c00288330f6e1ed43c7885910de20b43e68a7b0a5604ec9f481ed06de2f1c334820702a61034792892483db1714419885903d904ee367813b1649084e07385c506660a843678125020e001441987b70f1e1f7c42c882d14f63d040f0852b27d207b642f81ed0c7a29043d487550f1a103c5bf41ed8b8a1edc416883310de21647f88add0d3a250423d854e8337006c01f803d0006052401f80bb0006033c06e801b007a066c3d087df002213844af812703ce3b4483f836d03fe374c10e912f05c507861b78ffc838b084c400419b803600fc01e80030176033c06e8b4d02c502e61168314800702ec00d803f007a021427a8e570336000c4e88a190d9e0a8419986ab1f3e222c4488889112a2d343e58d53153e1cfc5fd8f41001202e486c8c0304b609441b781b5046a0c6c3a78767200102e65fd808509c202e209ac1c50c060034417829f10ca1e3434b8fb50c9102e60e288f11402160c0908f810c0624641b78ed080131b3c73e4007905e1c9405c81ec8007066c00d8e57007e00f404284f50d56222c444889316922d343e58a9f1a062e9400186cf05420ccc11c83130572172411280ab1ad213844354003803600fc042803d0176395c0cd86ab11162d245d288950e7e224c6818b4511122a7c4488a85100e354c4188b4d0de613d44e985c503ca099ca3a810509c22734004858301ca2abc0ab8007001607841038f251e36176c02c81bb000625447d286930b1d04162e28134801313d436989cd020a160c6b480e50a2a2abc0048f790eee290431e8bdb0e660622133c08509ea0a8c15284e1020904d603d8669026904164e68583024235a40728515020908e6752803c826b135c09a82d7037508962e386cf12461cc43b087b304f224941cc90008337006c72b803f0d5a222454f86dd01ae061604281211ad20ff407692c3044902ee11c81850dba138401f8267048a007c00d83831dce296c28684c30cf646d452f819b085e0fac89882dd192a04bc05d8e8a84730044270801b1cae1ab44448a9f01ae00fc04286dd1ad203b411c81d3810a0e0c17181d31bbe0cbc1ae8927050908e672b86ad11122a7c042812107fa35a407682e9044b08447fd41858dba138401f8085044a061408381131a92039c33a82391fee2a5a0c2c22509c200fc00d80851cae035c3558889153e04841fe823905fe1aac4448a9f010a35a4076858309ea343c4f281570309099e33a8ee6847319d405e860c844b004400d8e57007e087e06b80850b06343c4f341cd8b06343a0ddc12b0b8500065698000832b07848a741738b7a16ec18c84d50255055e3568889153e145c20688950e7e224c681888b169207340ca81ad072105261738126826b18f460b4105955e1034136877681cb06cc5c1403f920a041401f84310036052c7e580e4820b2414082811f23f1041600d803f08623f2c00880e583061b2c36e81bd1cae035c356888b111220c45718a9f165a232c37e89c91bd61464400875901221e0441787fd0166104c2fa883281230ec42a7407582920ca201fc01b007e24142708fcb03061b2c03a81250226040408380dd019e0dcc00c8967116e22ec45e84030f9604146a98d03126e3c4c09d8a9080eb060c36586dd1cae035c356888915c62a7c6be8b071bd6198c98b83fd080e30cc965403f920a01d4270803e80eb1b747e581830d96006c72b86ad11122b8c1db8a9f00e900fe0838183022600fc07380bd17d1023624491b4802f1a8400b89c080eb060c36e80d7145e4434365859721ee0db411c8134803701d404880e506be3e3c00d8157010a1ac44448a9f24f20bec17e80ed1ad2035a00dc4e101ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2e944498d0311122b8c4488d53167a3c940148513013e1aac4488d531e4a222c5a48ba5112a1cfc4498d0311122b8c2c8859300c2164c2c886ab1122354c792888915c634ec4458b49174a225439f88931a062a144df947915962e0402e82350e6a06ec3ff84d704a635120d3ce57059a1aac4448ae313e6029413441938006241400b802700a6395c355888b16922e944448ae3023e3e447ba8665143205ac36586cd13a6061647b800f801e09c48da8dfc80a7009c00b811f120a000c14780531f223362029c1a30d5222244498ae31a06097c1564027802e047c4828003004e17c443a8e570c321aac02988911aa604ac3318cd904f23832095c64b0c6218bc44f92c10bed02669098153001e23da013cb6d0132009c10f8904813f1c141cb8f4506ee0dd426781d28133241401381df002e047c01488f1140249247bb88eb0dfa1c1414786a106ea395c4de86ad21da222c59e8b4d134e02641cb4029802e047c48286a919b22cf41478e5700521aa44488d531e4a222c5758b0b1126340c04f87051e8a0ddc1ba81d2813f1aa44488d531e4a222c5758b0b112a1cfc4498d030b2639bc030c16b05961be44a0912a805316442678396804f077c00b811f120a198c33586a911262254681873f055a395c0c2802711e226f405b8e5113a200a40c9829d068a0e9c13b91de805319b4335809f0eaa1bdc0d68d771a9d009e35488931a06222c5a68b490cda19ac030863f0c7a1a340dd802b004e00a489c88d880c31aa44498d0311222c6c4458b49167a19b43358663222a069c7a2812b06ee1bdc3aa816b032601845ca89b5049e237c4cd41a78d52222c5a49115112a1cfc2c986f50df606c40b581a7053a442413f41a79692445488383d70f522eb485441858cd6198c15686a911122a7c2f981a7140240441fe8c33030a10c4048808e834f1aa44458aeb1616224c681866d0cd60a540d3863f050d069e35488931a06222c5758b0b052a3d144448a9f16922cf4336866b02560ddc37b87550e6a05ac0c987ff1372018428b8217034e3fba095c6a9112a1cfc4498d030cda19ac3808535212e436409542ad8d52222c41881a3051e301400c85870e4e154c28f8226825704ac1c842958dea05ac737428fa036003c13890411bf9077e00b811f120a000c4f981df273609a40f68e57050b0b34052426991ca27bc354858d11d6222c4488893112a2cf437e870516922d346a98d030e7e0e5c0d183751e4a133c72b89b71002079416587a883bf000c4f98017023e24140ef86a90cda19ac33188e51126340c0e189dd26e609a431f863d037509a691889a083bf19b433588e513de1aa42c6888b1122224c7288b49169a20c46a98d031396077c4d08269136e3f6c0f28285050f18f4346812b0b810a1617a8d9109aa425c6d9809f0fdd09a60d18359076e42dc04741df8b1a19b433588e503bd087e66c80a483871b4412741a79f6e29f200bc0170021064e7a287ab0e9103f662a8278802f1aa44448ae301fa241400b8ff3023e34ec0c9827913a9064e365819281fb1aa44448ae3120a005c7f98d3b13aa241400b81c31fe622445429255144617f40ff80fd1cae15740d340fd81fa1a8448280171fe6222c5a48ba50386144c4448ae304ce286c4488d531446495454285fd00ba2b845a68aeb167a087c4e08f4314ea25643fd826906ee0dd437c885f072d09a63c1825309ed087e08f835903e6427416c849900ee2bf4061915e81fb241400b888b16922e940e1888915c6099c50d938d01fa395c0b589c08387241400b888b16922e944498d03167a281450d8a230b1a3d1405040178d52070c4448ae3002e2414984821e8387005c0e1421f960e02920e1cb6d055a241200bc11f120a000c00b91ad0802395c10f81c30dd61b2c19891b5092a29ac2f78bcd037a075c3569017111622245a68ae313820adc15f82a513ee35140e58e15100220bc1e389e6843f047c00b8401235a000c58c800f13ee395c356888b15d613dc4498d0311122b8c41889050d9638542c3825f0b7a08a42dd4017823e2414001801703e6395c4fb821f1382286c79f86ad112a1cfc4498d0311122b8c4488b1b11162bac5a4863d11f22fb40b586a1059629e40a082ef1355005e00b80030c7236bc10f8285093232ca0b5cb49169a07945758e15180a427c6768edb1221005e182811f120a099c13486cb002e10040b5401784ce09a448286cb060a047c00b81f302d7395c35689c115f23cfc57e8889160e034c1bb816b140907ce1ac86ea802f005c6d7849903e509a608f826904f346b40e1800f163109a608f8017001e09c48da86eb03e7099c0018639043e01dc13491b5059e31f4894401784ce047c001828716e21bc419891b508ee286c72b86ad111224144e0888b169a0afc44a873f153e2bac5a4821f140a0e4c18e8edb04f2079452081f3002e1dac06580f4850f000c31c821f050b0d6416c427981a245bc4288a8684db46d41ae83ed14d60a142864267800627da048c6cb0d5a165c66d888b1112356c4188ae3165a369470a809084a31b2c2cd84a70a9d093e2108614847320043aa87a914820f5c668423586ea0a5c23090a91f6a1f4a104c48309ed045e0e3820881231cd40488116844b26847ed907e843f00447908e5713ee222c5a48b4d143627044d5924d03ca) (ReplayFast.packedGroup 6 0x4492044cbb71e6a0f0c12380bf0c621c2c171402186b200846044047831e19d4023815514e20d6425e8dff0b61017635480570112222c575826709f213dc06183c500ba3e5a044c6a9001e0214133888b15d613e44498d03055629cc50280839126340c4448a9f0b0635a40728e910ec501f64498d0311122a7c445883115d6280c539807480f329cc502807589ee13e42c181211ad23574748906d086603da037c079139901768b692eb06f1015e155800f010a0174029805711e227443548891112622546a98d030e7e29cc0378c4301f602bc0388a1915a61b8c524815b25b2024c8d4833510bd01be001800f00ba015c4f986a91126340c042895f1402017c2c18089170d015e029800f00ba021402b86a911162bac27c80c300de310c07d80710dc61b843298a49059e4b648d08d3515e205641fa406f80ae003c042805d0d52222c4498d03111222445428d5300a6257c02f806f00c31b3c534831915d613dc1e784f9161639dc54f883114ea29cc03085c5127a20cc154882f10021e345e381cd01ca0bb2037c88b15d613e44498d0311122a7c4e685831d2202244c240619406160c0908d691aba3a4407b405f80a6003c02f844280af014c007805d0556021400189cb0d52222c4488889112622544188d53168a340c39f831900c2310c07d80af00e227d4a048ad30dc629240eb815b25b20b3c4c493591b46030c0da8c79276e0cd402b811a80c30c6454f86cf11ca27bc534858302422ea42dd854f027a13541d8807c80bf003c4af8053010a000c33a8047195a1b8c3298a49048e18dc1e180db18310176007800314360aac03780850de627dc3548891112622546a98b1b1a061cfc539872706323f84061805d03ae50244d5896305ea3d8202ed2e3012a0b3a029c00f00060d641c1802102d100a68c3812c804f2bac5378aeb09ee0f3c676872d00332bac41884f90ab6154a00bc31d147602cc07a400f823e005c007864b0be22adc3748019236a2a2c24a913114d5006600b811f001e17c4013814a801f009c00780e70032000c0818125120a037402980290d961bf413988b9116e22ec0c380b51b12366464b8e751062354c5bb8b8109fa153c792805d038e09440af83b1121100a60138017023e0a3c014405380a602dc4824053804e003c07380dd0b8a00640018103024a005c08f8905020e00142278c69051e1034207810121da02846c48baf192e4fa418e8b7701da07fc02988bd117e340c39f8061248a017a030c37706ea08e202fc0a1175e0c746cc8e771b124fa464b85c500be06b46a780f3074a1a4c498405f94de2542029c8eb18ca08e2007c019004e005c08f8905001e17c443a81010c32044c09384d71e5221dc43c8d030e7e03f476980ce801f005c013811f120a003c36586cd0106033c5ee814f011e23dc13d8d92801f014c00788b7106222e43e087a3004e017c08080dd0be600640018017120a01d42a7806108b60524093829f03ce230c11180cf1f2e07fc0754075801e22e43e0802700be037400b811f030a04040b180ce80a7009c482858700be00a600b811f0051006600b811f0cc6014c00c400f804e005c00c811f120a003c382870306da033c37e86cb010619e433b8015029e1434047400f802e0064013811f120a16042c380750dfe1b3404180cf001e068203ac027120a161c00b811f06e60614067405f8be6006401380dd0006005c08f890503460a3c2c3805f117a340c62f80ef02ce01860818587116e20c42a785531172366453c88bd1a062ebc45d8125020e043c73b8a7305be37ac2de84f706323de44a083e1045210243da83750391017e0138905023e005c14785871eee1c0c08381ed019d006601380dd0006005c08f89050cc61994335866d0032040404c806100ea22e4058836d06e60ddc0678e4100bd02c66cc8905023e005c01380e7010604040018103016229e40e1811281631e8c073810717660ff430a81ff0d86049a04cc149020101d6482811f002e009c33180830202018403a40838d961b3404c80ce80eb005c01389050cca19b433586630006020c1b6837306ee033c1db805f80ea3e5c081810718c6017c4b083d5016101d6909815306ba01d2041c701120901862c38029830a052a00cc017004e24143318003023e406c0d1828f0b0e006445b88bd1062340c2a78c5f08b603bc3178a4900ca4b6200cc28f0b0e068c33280e70cc600a4656870100320db406781691bf607cc17d81fb0ca244a2014cf970422093c05e860e804f047c00b802900a6198c00185f11cae1aac44a873f11122b8c4458aeb0c961ba455b817d0662009c4828393059a34ec13c939b11ba26cc1b18edb049a098c933868b041a09bc42f90a080a7192c3748ab702fa18c43178263151601da014c027002e047c48280030da6014c72b86ab111622444448b3d16922bac5a68d5315c62e940c981a7005228644de8edb00c22d2c382839718ca1a841bb809f099e2004041885f0c0a250410c879d068a1292030c6ab11162bac5a68edb112a1cfc4488d530b22164c0dd86a10df2436c030829715a63ed44a5406180c23f5c27b41bb8b2616444458aeb1db6225439f888915c622446a986ff2752018404fc4d521410186740894104ae0d1441440298da6000c4828017004e014c72b811f0326069c355888b1692)) (q (ReplayFast.packedGroup 6 0x272c1c189f70c962e4400a89ef195a35a407692d4802b3e5c1ff8ee7002a198c5fe8af080b30a8c15086a3155e0cdc3ac852d0c021e6c9158116801301540078111010a000472b86ad11162bac00488931a06222454f88310be601e202ac0070002003c001864b0cea01540aa8dcb2581015e488852d1d8901560038001001e192c33a93810bed009e104894b068a37c2004c003001227dc0038001001e000c33a8b5d0255002600780010006395c3568889153e001c04289ef0b06066c28b89dd07fa18646da860c800f003c000803d0052000c0078085000200f400380dd0012040c37980550f421f7c413883d10b221bc539831900ae01640d98aa3068e009c1d382a10b590166042831914e6039c035812500ba250402f80590e9a1ea43a3878d12aa013409381e7045501ae31e83d71b1639da02fd3e903d20d145464059836a03445798b9f0e96300c0f3805880bb021418c81250de60a84067805d14e216045a085bb04de13542968ab902e50176331913f03fe2bc4261801080af021418c8a73024a041c002821321da35a46ae80cf01da13541c182e3128207fc09381e7044501560078003000200f400380dd0012039c081812516922bac5a693e91db639dc53784f70e9a25f446983cf017618e400882b706620ccc067805194fe296c0a18055098618ba004c00f000200f4004802985ce0692004c00f000e000c000803d010a040c06e80090f421f7c41e8111000a43b418c8a73024a041c002909b18c635742de84d5019a049c0f3822b004a088c026875521e61d141a287a8804f034c1a387c6801317cc04280dd024a2bac5a68edb1cee2fd453c8a6f09ee234c1e78127053e24843a2876d0ff604440268107000a08ac3cf87a7153e340c539831901ea3e52003c00f0002395c02b8009007a009c04286ad11162bac5fa898f09ee3cfc4498d0314e62bf450c8edb1616225439f8889153e22445428b1b1aa62d3418c800d00521a8436789d1070600fc50080ff05c6269c9a281ff0c0a180411183ab03b20ad4003403f863213dc2c18d6916ea41b491c87f5040e06e2014c8911aa602144458aeb16163b6c50c88931a0629cc79f84f70632003444a873f150a00a2006c5cb0b9a20bc006878d0fee3f5c4aa83da80532bac37988331cfa366c230852d166d009e00480011cae015c007803d010a1ab44458aeb1cee3b6c58588931a0622445428b1b169a2d2457e8bf514e629e479f84f711a60f3c5fd802706260504028869f06320bbc4a889a8804f2bac27b83cf1cee3b6c58588310d4202ec01387851022161409840098006015c4fa8a9b0002395c35688950e7e224c6818891150a003c01e80850de600a40d98aa3068e16f418c84610b12002429640298006003c000803d1cae015c356888b1122354c5428889153e224c68189f3010a2d2440388e513ea2d340f2810500ba27bc4fb805f0d4200a403587a9007e060426183f106623f6c581406b88ee3c948da866307e100fe1c1878d227e07fc609803f05c5017e44588931a0627cc0428b4911ca27d45a681e5153620cc73e82a514e6222c67688931a0622446a98b4900be18f42658ad30389017e4488a85111620c43a487a916761c943c6813f16fe0ec42aa405d969a2d244f981e513ea239404285831ad20484072815701da103489f8f2503fe1d3405d884f0051015e0008e57001e02142f9805700ba1ab4445888911262bac4188a9f1a0629cc03a8b431401017602b800f00021b4c72b803d00ba19d401e80851cae1ab44458aeb1db639dc58588931a06222454f8831169a2d242f986f303ca1d243998b3b17b601443678afd14e613dc18c855b079e06242c08a711ba635d403740518d5a222c5758edb16920144676893b054a070439c405d810a1ab44458aeb1616224c6818889153e20c45a68b490be60794539803700ea06f47cb8a0480af000c4f980030002395c00786ad11122a7c4488b1b010a27dc02b821d07fa048407d89ee80af07fc1124053863213dc2c18121213641b491c85d280a31a8c356888b169a2bac73b831319da171c023c1d10baa0aea014ca9b2116272a000c00f000200a408880570c9601c2014c001001e021400180470206049415580dd022202bc02980e7019e0044621807114921b8c0ad92d901de049c028883f107a36246cc910711362a8427c81db00510146179829f036a29cc2e18051187e2b0443c8a57251d014626a86690f1a217c2d4889b24a23c02010cd990ea500060018047001e0214083800100a2039c02b864b0be2257c6568d49042a044c01080890401014600782ab00d2011c0018107010a0004093829f00a2017408940518206001430c92c709b201cc25780ef0232014477d83c520d5000600780850006011c0818005020e049406e8053019e1b3c02f80e701921714093800101de0bec0498a731aba3d1418c84d500d618fc3468173014e081481d406b8b8a02546c48baf012e01aa04ac83510e2153c61f845f101e1e32049c6cf055620fc41e883b1b322ebc418864509f2025c29586e68003171406486cf1df6317c1eb883f107a210441d8baf014e354c5348d691d3e18fc000405f808e017c008405d8e7a426a02bc011008f003c042800300ae017432585f1031e32b44af80470ab2008410080e9011302242f283ed2082) (ReplayFast.packedGroup 6 0x1f60008a3480f300044f540718002282202bc001143d015600786d4806f003c36b4029800226ba011c00113b1004e0008013143e00dc04286ab11162c440f84013800201c40098249144d004e000800f002600f40428071004613d42e286ab11162244444889316922c446a98807150a2a7c6818ba500aa4fa400a8067020a310c25880e50242160c206883302ae0a94792802880ab004c04286ab11162c440d5401380e2004c4df8afb0002289c01fcb110485004e000807100461aac4458b4916222e940098a350486271a009c001001e1aac4448ae311222a144458b111692171400989c500f2301403e40138d5622245718891150a015454f888b007e1384009403f807e003c355888b162217145a4807911122b8c4488a85180a015a009c00f0b8a20cc67682a50002003c51a89011412004c4e4891880fb301c02b4079801e191c36b82590bb501d600786ab11122b8c0fe8c070e9101c6000800f00e2287c7218b1680e300dc04286ab11162c440d580010d56222c5a48037007a021401184f5135e28b433a80711d962d0c00088931a06222454f85f31412160c090845924e20ff4078860d086202f2038c001145a021431c815508b62d0c000800f106228242c1854e80df00041fe867511122a7c44587cb007a28247fb86370a2e08b42c08dd306da2bd400782a1160100de4828023030600dc037800f0d56222c5888def1f3206ac00786ab1126340c4448ae3111601ac47887a90b0e0b348f081b10d1a4e92037c00100461aac4448ae3145a0004007858704064ae2035c00f0c82337a02fc23d0959011e0078cde806f00044de82491389008e000800f0046037408a81010062049a011c00f0002008c4db89f319ba27ea011c001001e011c72b80370046017a01bce57001e000401988931a062224571888b1202017c01b808502d6241201bc00f19da20c45a68aeb16922bf476d8e7706323cfc6a2803712720f3c65790250e560cec3c288110261017e000800f1ad6271202ec08f1b9a0914107919e80af003c31940518002003c0168115000a02740834047943e30b44de40238d5a222c5758b4d16220d3c0288047001e008a028c6ad11161a8c02840478b92171c73b804680ab003c33893d880a3003c5a48aeb162233b441990211bde0a940e093ff09f500fe0078351162d00a603187490fee1c941ec819480471abc4458ced001e1aa44458b112042167449d82a503824f9c8a74021801e1ab44448a9f15c6272408e401d847a09ac2148c33011d00560008a2c801f0004011400d8d9635f2004c28d07961572003c27d08d5000e24482828003000c0048103000e17440078001007a1b4c006864b00aa007401f87a10fbe209c41e886f002a014412d8029053a0214067833305421b3c07387c703c20e7c1d38af314ca032c1b680ef0f7a00842e6879080a300240078001007a000c0428103001a0154073801d019e00fc3d087df104e20f436980070ba2192c437801500520a7419982a10f8e07841cf83a701a2032c1b680ef004208c40ee878914c9008614e81250042041c07f82e3024e07fc0f18222804336b46ae4015810a00f408180cf00420ccc15086cf024a00544a584d5090611f42808d5d0b7613dc0d481b5020e160440c80ef188603fc3e487e90aaa04cc06f863101721c5a00ac103019e008400a812500ae014442f85c307361a7202bc015066604940f0885f1b22049a010c33303663b6c06981370041014656980e6807f003c000803d0012003400e80cf0666021436780070c96000c0818aeb169a20c427b83c5176e17dc22d81d70a9e29940858004803b015407380070c96003c0018085070637ec028835d003a17a426c92c1022644c46a48220803b003c003864b00a20e0c6fd805500ae0004042800301d24dec1368e2515e232b200aca7302761f2441d400d802200260018001001e00f472b86ad1126340c4448a9f11222a144458b4d15d6001c2e88085002a007457e8bf514e6032c27b83c5001a192c2fb81d717f60adc1988ab71556002401f805d139a2edc4c280ff09160a240b8817701be4e0202ec3831b9a4dea004c015001e000401e8e570d5a222c5a6800715d6021400e84f7078a00342fb81d7056e0cc45fd864b001201f416189d2801b003c000803d1cae1ab44458aeb010a007427b8afd0196224c6818a7317ea2d3476d8015269e222454f8891150a2c6c6a980070ba20c6402e800d007e1a0c4198a051a4a03fc1c182e303fe26ac3008c6d075610d4176405d8012288a00ec0010006003c01e8e570d5a222c5a68015269e225439f88931a0622444038d530012001c2e880850da627d4133864b003a3e7c15b80c303ae17dc5d3805713961b3c7a08ddd00be07ac226844b1cfa26849ac829f0c0a0e9c09a81a901520174094405f94720f8c331807b13b9015e00385f70c96003c1c1808700ae3734046913080af02fc96a401d800e003c000803d010a000c19883331556272c1c18a7f02863734060817100390056000800f007a395c35688950e7e224c6818889153e2244542888b15d6002400380850de61a8c15082a3002a3b6c57e8bf5161629cc15784f7078a0c6402b826f052e43cc1cf836d050217f4511899100fa17dc07f85a280bb03fc6564015801e000401e82a10d46001c042800313ea))) (q (q (ReplayFast.packedGroup 6 0x9402780891cae016403886ad11122b8c4488b1b1aa6222c57580a7000217cc0ab817b02aa1d64400876f0f3600a414f8f0700de1dfc02480170f5208242698d90802f1ab44448ae302ae2a7c4458b4d068a078c812801680df000472b8013004a016403886ad11122b8c0aa815702f61d643a380790122013430c8109025e415c0474059804a000402c811100f9016672b86ab014a009400080131126340c0dc8ee500f1013e0128015004a395c009800101c21aac4448ae309c201c4027807d0cea01bc613404f8232060c7bb910d0cc60db40db801480970e0c0178040808b047c141403582aa06b2013c6dd0b2e045a007c06700b100060078001006a0524027800f004e041c073809502da000401a80850096040c8d988ab115a22c464b8d530e7e01dc06783830086198c261881d22fe06040228187025217340e88127053e3ed2022c81d0d460a8c15284610bf6103c0224077800202140078095004e041c01a91b3115636645fa88b10e7e22943e48baf01ce05b409282a1019204ec0f081870196172c2e68195123220bc2cc876d1f25013e007801080970004042800f004e041c073809502da00d4018804f02a2352400880cf009622ac45688a51162044c150845b1aa61f243f4873f07de02f409d819303c22edc2e585cd027a18e40568044804f003c00080670037310c008400f800200d40428e570026174403b809f014e021c0448bcb111622444448aeb1aa62a7c00a887f011601c45578edb001e0cc4199834500460e0c0218dcd0cc6130c040818101ee06a44ad400f813e000401a80871796222c575808500ee02240458edb00e2222454f8aaf002a395c00988950e7e22445428d53169a029c2e886f30036008c1c180430cc6130c0c0895b004e1a8c230800e8037000401a8bcb112a1cfc44587cb169a021472b82a101be04ec0f0813f0572173400d408b8002022c04fc001004a00d203bc001006a395c0098085009e027c03b8087004601c45e5833305423e7c44588911112225400a80bb169a1f2c4038a9f0e7e21fc812813b03c2075c2f783c507de01e40b5877d08762abc055810d0fe9027e03b80010117019c621801480ef000401a8e570026013c5e5808b1115013e0208383010a139436e8ee71b9a143433d811f02de0a0c03b4001920a00040738665012a05b40278051016e04d2027c0e709c2199404a816d000a2e2a000c905025a000472b890509c21ab444588911112224c44a8aeb1aa62b8c5a2873f171a013c04f80930282056c044815f02aa3abc61f8edb0a62217a04fce570d5a222c4448ae311262d145c68d0316222bac67981651ece0a440b18265125a02a2027ce570d5a224c5a28b8d11122b8c4488d5311162bac482817f0126021c0a0815b011202340af815502c6050c7248edb0eaa027c3a18955009d05fe72b86ad111622245718893168a2e3468188911aa62c440b28f751306069c2738155032100064828001025904ae0bf8904804b395c09540018212395c48284e10362029c049808702b6022401486ad015200044458891013e0dd41bb859115d6354c58d88010eaa3b6c79480248363395c0b28f750509059672b93f90d5504b60bf8e570d5a2224571812d1eea30a44dc40c985420cfc0944025804a0a6c3d440078d5a224c5a288911636222c58881bd0092001c0b2824a800f2224571817b009201ac0dd87a911122b8c4488b1b0362200470e80c9000d06ee3568893168a16840dd41bd8c860a6c01b82591c7501fe254807e83773e940be405380fa014c04241b98c3243120d9c0eb10024fec3d441ada02e01ac38341a98906252a0d3c6430d2e095401b4077852601da0d2c055114a1fa404e417f81fe05fa0d1c1170db906861b68a9f0475066e0708be88333198c452862f0fd2116c04c405180a2040a095c349018502b625180ad0415016663b8385229a0f2409540318026037404a81010062049a007c00f00b100660078018802f003c00b4197801e0b1a000c0010331065600782a68327003c5d4418f80020a2a0c4c0010579061e00782b281f3003c07c4185801e28fa0bfc001032d05f60078bc48137003c04d4097801e025a025c00100950106000804080870004021402f800200ba056c00f015905ee007859e82f300043394177801e05ea0bac001046505ce0078ada82e3003c534416b80024cc20b4c00f046d058e0078aa482bf003c602415d801e4ea20adc0011a0105660078b1482af003c6d24155801e3852018c00f0061054e0008f528287000411741418002142a09fc00f1bb904de000817e826b00040bc4133801e24ea098c00117d504b60078c2c825700040ba4129801e29da08fc00112e5047600092b282370004a5a411980024ae208bc00f076d045600093f4821f003ca4f410b801e516a07fc001249500ce000803281fb00040ae40fb80024a3207bc001267103d60008a6c81e7000498540f1801e3b02075c00f213d037e0078e7c81b7003c6ac40d3801e2ee2068c00f22e503360078b2c8193003c13a40c3801e2c5a060c00f1a6502f600787b48177003c41940b9801e369a05ac00f1b3902c600788c08153003c57340a780022402050c00f0df9027600785528133003c2a7409580020452049c0011389019e0008066811b00044cb4089800227ea043c001144d) (ReplayFast.packedGroup 6 0x54c48281b502ee055414c4023803a0c1435481591a8a222c1a6834b00562bac588883109f2015424180630e6620543c380f1075a01fa005c00b08be03c2004c03900120074018803500fa0184004801d006a01f401c8f0d06da008c0548049010d00c600480310212021403e80a500e200cc4488889019a354c58d8ae302aa055c3ac87470f36008c014811d053e046c7839231009900c601c8009003a017c01a807d0062018603880330b2e22240d0817c8063002400e805f006a01f401c8f0d004600c202fc061003a00e4052805f0012021409540618012029c00e80fb00ae01840448065006a01f401180290d56405c14f8889112a2b8c39f815503961d5452090a914ea0db4048809f00e1019600480fb00c2022402b8109010a01f401180290d560a7c448888916362b8c0aa80a500e203340ab87590e8e35141ea85d72781018600e8039001201d405580ad00ca01840c1803500fa008c03b91a10d5605e403d88890cc61064038406f918a2f745a9403580820e0c04984c3008500360e5803480130024024800d003a019c05e89050d5205644448331106d00360048039003a003402fc08f00b2084403781d5063e0b6a006c01d001200340248067017a2414354888b1622367c012c63900be03ea006c381012500260048067003a02f448286a91112224c5718d0327ae0094006868d18a9009600e8067001202f448293d70012009401c801d00ce02f405d80af018601cc1f383ed128604e407490710132028a061c009003a019c05e80bb0c72000404740bd87063d7c67c80931c1d02ee4828009071e04c2000c379000102de5e18000815f07e40004013802602ba036c06d000102b65df8000815749e400040a381b2000204fca4b0001026696d800081274214000408b80261e62041c9130001020644e800080f715740004079a25a000203bc8ef000101d6071800080df0b240004069802607ba032c355000101861ab800080b70b04000405983ea000201cc2fb0001002600082fb001100960008021177d007600e8da30002007403082e500b2008c012815900b60cc40fb81f5031a062c01c8cbe80c3009c02c405b8002007417281590d520cc4445846705a1016600e80231a52042a024c1670001011e01482f90119009617a89a080470bd4014400980120b24010c33102b1007600e8021004a008c009807900d2011a01ec0790ebe00a414f808d02ea43ac024846b037e38fc0b040238042008c012801d00a60052011c025003a008c010801300d200f403c8047a46200a201ec057010a029c2f984310d56222c4448831153e044403881710b06048404e9233013100c657c8be6804b007401186ab11122b8c03e8e51016e03fa00ec021003a012c023401d8d5a222c588801d21ba4ca402c86ad11162c4400e803d00aa190486e825d15d62c2c418805b0049007602386ad11162c4471880210c7200c4356888915c62414052801d0cc603d202dc6ab112a1cfc4448ae3068626740aa829f205a072c0d64059800200c435588931a06060c482805906622efc2c380a280b33afc4454007800e26aa025c01300d100f6472804a8063008401e8031159a014e00080850c3219d40d78e031e2e1834091841f08360902018c021007a0384356888b1622015431c8bcd078a00c2027c0010c32023c10881f51e2e3824628404b93fa0d0c4e54045927e011a018c6ad11162bac58884f726ce0ce44e540258026437402a825d01a62bf439980630ece205487f80d4804300c40128021004602340a086b1112a1cfc4498d031122354c01480a70e1900c60108085004a1ab44458b111c62019c62186ad11162c4408a805b18f100960108085008a029c04380670062009403c86b1112222244498d53100e2a7c681807b0a2a198c00a807110fe16fa012c013010a00fc04480330312224c0128d0300e229cc0414031808a021c0538021010a015c355888b112222244498b491aa6201c5428d03006201e426b8b5b020900c654f805700460214025808900620182025c001010a038c17d803124f223bc03881cf1bc635a2022c03d00421aac4458b111062000402a863905f600940008085223a38c402d83310132448c164403f80020fbc071853f0a221b745e1806522d900f6355888b1622042a018c5ab0001009e6008000804b000417d80c480430084043807d01e602a2010c9050042009c47a802513a5009e0108d6711ba02a4035826506ea01d2012c3430d5500864828021014a1aac4448ae30cca03d2010cd6713a5005e1a680c280270aac000c013020205240098017005a00840258000804300040098017005a019c2218010802f00c43798017002602540b680210296014400081830336139458286dd27fa091421585e31882011431a4017802602540808127053e005c3ef90c706da035c00040218026004200bc013020200fc04a40139cae004c3558889112a2b8c39f899b002e009402789b9004e004c02789b9007a271c355888915c605544458b11012623644db80d301a20082013c013007a271c0138182809f004c01e89c70d562224571815511162c4404988d901a602940e590dd069606b2012c013007a271c0498b8f27324b9c37d922a802f2704009c025009e022472b805900e21ab44498d0311122a7c4458aeb0026174400085f300a6)) (q (ReplayFast.packedGroup 6 0x5c08980c100360d2c1a6801f08ee01bc3d487330302089c3c38019116d007e0018113000e002c0028127015e322c1ee80ee803b000c004802d001a041c00885970f421e7c21f80f88037000c0048011001a041c016859721ba066466940178002002c46280050c322f349af83ed07c60e0403c83b8800f0004005800501c2001c36e814701050046000800b00420012006c0010016001400f8f96801700040018011000a002c0298085001a063a008c0010096002a006c0010222002e0018009005a033c00581130672003402880a50b0e0532006c0030016044c26b802d0306161c77c400b8012000c000802d000a0384027858706722c7402888a516ba2b8c3318702800b0004002800f000a00040338442800f2fa40004005800e000c0048013000a00b406e863b0b0e478445b800b0076040a005c003005a161c0d140078012000c0c1802d01ba18ec011400580060024003810301ba001400080030012001c06780dd0c76049c19c91f70cc6070c02840078006060c0678003005a138408380030012004c2cb80dd0c7606ac67191e1114a19ac45b87e9221a02744308197027a173c06d4005816a044a000c01d000a00040068041006a002c0038011002d002e000800d00160102006c0090006033c0008085001a040c58e88ab175e1e8c6cc80e7000a044c00e8011020e32b420384f70a360f140769053024e03a401c829f0bda0b840774011800a00747cb80e9013100360018009019e039c0028113003a1b742708059020e049c01380e9080e03bc2f585ed0c720f147ac8d7f1005001e02c8099028e4ff2000c0090006039c0168665000a044c00e84d7201e043c0008106800b00240018029001a01544568d53000a033c1c18127187e198c0214005800600a4003810300ce006c001800901ce041c0028024801b000c00480110c72001c0818029003a039c0338c43020e001400680cf004b312c0454007800600a400e803f07de049c077829f05e600940018067036a00ac0678007008100ae00483391fd6459a000c003002218e40008136805310c401480090006039c0168665026e00ac67180239b3e22944578ae31a060294011402b8006004c00480e704ca040c332801d0ba218e400886410002041c0028c29013622e43a68d99192e1fcc1be84f68053002400180e7005a199400e8127053e00a46ec82ea80530fbc012c639016d0076004800301fa021407380dd0b8a18ec0d588ab115a22bc5d78c971aa6340c5698025020e001400e8add1ad2331c04b81090fe900960018067003603f2011c003005a041c0028051197202c200ec003000a317c077401580060042009c0030249002604a8003800600740208003003a0024007c383005d00360428cad0029002600e8003008200340018085001e002400e8013195a005e00a864d00f2302410d8a5a802b0e0c2ac804305c6130c03680be801b000c00e804100060074005c067000f0e0c7af8cf90dba130c0cf850c8007001c004800300fa003c02386af1122222458d8ae3153e005400480470be60074009802100e202447bb84310079001e00180150006056c03e8009011a003c0098c8d11122b8c07f80a08007000c0048da28007002c001800d145d000e0058a2f001e000c00586ab003a023c108805903aa08fc5e78619014a00244498b45171a279c0048a05000e264a005c0090d56224c5a2800f00062e34445883116222bac00e8305002600944cc8023002e00ac4fe90dd030a13e427b834b0c72082406383c50e9205a45e68b3b17b605140054023801e008c0014025801e000c011800d80121aac4498b45171a2224571801701a20032011c01d0043023c00fc2110105000e482801f0d562224571888b16222cf400188f51406055c0aa80d11dc202e40d94003803e00243558893168a2e344448ae3112a1cfc681888b1622199400180091c0e262a00fc00f002628bc00780131fe61aac4458b1101a6003c009888915c622446a988f9034e003405240138012007427080010c9a3e5c03c808101060b4c6e6400382ba06d40bb8298800302947cb83ff003e00040019130801f004c00a80090026023401080890d52224c6818889153e008c042801d001e062474880708047004c00a801300fa00840448009011a32344448ae302aa007444a873f1122354c4458aeb00ae346c0af80eb0eaa008c01480251e01008e053815b1e4a461c0e6402180260054015801300ae008404280870b8a002404682f70d56224c6818889153e22445428b1b11162d24053801d276e008c0078071005204840728d6921d62abc206813301661472011c01300290086004808d05ee1aac4448ae300fa056c05084e101fd004e354888b162205cc004803100460074009802119960096198805c804300740098025029e0e040108328806300c4009802b803a138400486dd048a084416a820f27fa016c620401380560074020802b010a002400980239b461aac4458b111bae008c4664013803a00ac354888b1622004c01b83310706373436e40138012368c354888b16922e9444a873f11122a7c4488a85163600ac04280130c76263c4d38a1914024d14068806b21d62abc8168e810e9a081c102879500d20982018c0091b460112015c0090d52222c5a48ba5112a1cfc4498d0311122b8c5888da30012) (q (ReplayFast.packedGroup 1 0xc004800d020e004401685970016001400386390c9a06740d280792169001e00180090002004c003801d0022040c005800d195a041c0168597060a) (ReplayFast.packedGroup 0 0x150002000c007800a8007))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h52 h53 h56 h58 h59 h64 h84 h91 h96 h105 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,Z4125,Z899,Z899⟩,Z1749,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u7 Z297 7),Z3839,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1130 7),(R u6 Z1921 6),Z2850⟩,⟨⟨(R u91 Z512 91),Z3935,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1417,(R u105 Z2144 105),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z686,(R Z4015 u84 84),Z686,Z686⟩,(R u91 Z1572 91),Z2382,Z3441⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z972,Z4152,Z972,Z972⟩,Z1780,(R (R Z2696 u84 84) u120 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3871,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1223 57),(R u7 Z1965 7),(R u57 Z2925 57)⟩,⟨⟨Z560,Z3955,Z560,Z560⟩,Z1457,(R u105 Z2197 105),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u71 Z729 71),(R Z4037 u84 84),(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 Z1610 32) u64 64),Z2401,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,Z1827,(R u56 Z2767 56)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3895,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1306,(R u71 Z2002 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3975,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1490,Z2265,Z3341⟩,⟨⟨(R u1 Z798 1),(R Z4058 u53 53),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u105 (R u65 Z1681 65) 105),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3566⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3792,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1089 70),(R (R Z1876 u5 5) u53 53),(R Z2805 u120 120)⟩,⟨⟨Z460,Z3915,Z460,Z460⟩,(R (R u91 Z1373 91) u123 123),(R u121 (R u105 Z2093 105) 121),Z3198⟩,⟨⟨(R u6 Z641 6),Z3995,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1526,(R u105 Z2309 105),Z3412⟩,⟨⟨Z854,Z4104,Z854,Z854⟩,Z1721,Z2579,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3658,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z919 u27 27),Z4130,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1757,Z2630⟩,⟨⟨(R u71 Z303 71),Z3858,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),(R u70 Z1938 70),(R Z2856 u120 120)⟩,⟨⟨Z527,Z3939,Z527,Z527⟩,Z1431,(R u105 Z2150 105),Z3245⟩,⟨⟨(R u7 Z695 7),Z4021,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1578 91),(R u48 Z2386 48),Z3452⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3719,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z976 u52 52),Z4157,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1794,Z2730⟩,⟨⟨Z368,Z3875,Z368,Z368⟩,(R u57 Z1235 57),(R u7 Z1973 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z575,Z3959,Z575,Z575⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2209 105),Z3320⟩,⟨⟨Z739,(R Z4042 u84 84),Z739,Z739⟩,Z1640,Z2424,Z3515⟩⟩,⟨⟨⟨Z161,Z3773,Z161,Z161⟩,(R Z1053 u69 69),Z1837,(R Z2778 u53 53)⟩,⟨⟨Z428,Z3899,Z428,Z428⟩,(R (R Z1317 u89 89) u122 122),Z2011,(R u57 Z3112 57)⟩,⟨⟨Z616,Z3979,Z616,Z616⟩,(R u32 Z1494 32),(R Z2272 u112 112),Z3372⟩,⟨⟨(R u1 Z809 1),Z4078,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1696,(R u57 Z2497 57),Z3589⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3824,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),Z1886,(R u56 Z2813 56)⟩,⟨⟨Z471,Z3919,Z471,Z471⟩,(R u32 Z1387 32),(R u121 (R u105 Z2102 105) 121),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z656 u46 46),Z4001,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1531 u96 96),(R u105 Z2320 105),Z3420⟩,⟨⟨Z863,Z4110,Z863,Z863⟩,Z1727,(R (R Z2588 u113 113) u122 122),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z939 91),(R Z4135 u53 53),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1768,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z311 71),Z3862,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u70 Z1946 70),(R u56 Z2869 56)⟩,⟨⟨Z538,Z3943,Z538,Z538⟩,Z1445,(R Z2169 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4026,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1589 32),(R u48 Z2390 48),Z3483⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3733,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1009,Z4165,Z1009,Z1009⟩,Z1799,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3879,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1277,(R u7 Z1978 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z579,Z3965,Z579,Z579⟩,Z1481,Z2251,Z3325⟩,⟨⟨(R u48 Z752 48),(R Z4047 u84 84),(R u48 Z752 48),(R u48 Z752 48)⟩,(R u1 Z1653 1),(R Z2430 u112 112),Z3522⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3780,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u6 Z1063 6),Z1847,Z2787⟩,⟨⟨Z437,Z3903,Z437,Z437⟩,(R Z1321 u122 122),(R u48 Z2022 48),(R Z3129 u53 53)⟩,⟨⟨Z625,Z3983,Z625,Z625⟩,Z1500,(R (R Z2298 u41 41) u46 46),Z3378⟩,⟨⟨(R u65 Z824 65),Z4083,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1704,Z2541,Z3598⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3828,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),(R Z1900 u69 69),Z2824⟩,⟨⟨Z481,Z3925,Z481,Z481⟩,Z1391,(R u121 (R u105 Z2109 105) 121),(R Z3210 u122 122)⟩,⟨⟨(R u70 Z668 70),(R Z4005 u53 53),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1537 32),Z2365,Z3427⟩,⟨⟨Z876,Z4114,Z876,Z876⟩,Z1736,(R Z2593 u122 122),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z953,Z4147,Z953,Z953⟩,Z1774,Z2676⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,(R u32 Z1174 32),(R u70 Z1951 70),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3947,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1452,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3291⟩,⟨⟨(R u71 Z720 71),Z4031,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1599 32),Z2395,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,(R Z1821 u44 44),Z2753⟩,⟨⟨(R u65 Z399 65),Z3883,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1292 u58 58),(R u71 Z1994 71),Z3098⟩,⟨⟨Z593,(R Z3969 u53 53),Z593,Z593⟩,(R u32 Z1485 32),Z2258,Z3333⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4053,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u65 Z1670 65),(R u48 Z2444 48),Z3540⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3786,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1074 6),Z1851,(R Z2800 u120 120)⟩,⟨⟨Z450,Z3907,Z450,Z450⟩,(R u91 Z1365 91),Z2038,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z632 u69 69),Z3991,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1514,(R u105 Z2303 105),Z3385⟩,⟨⟨Z847,Z4088,Z847,Z847⟩,Z1715,(R (R Z2562 u52 52) u58 58),Z3611⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3832,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1124 7),(R u6 Z1909 6),Z2845⟩,⟨⟨(R Z500 u27 27),(R Z3929 u53 53),(R Z500 u27 27),(R Z500 u27 27)⟩,Z1395,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3227⟩,⟨⟨(R u70 Z676 70),Z4011,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1549,(R Z2377 u112 112),Z3434⟩,⟨⟨(R Z892 u84 84),Z4120,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1744,Z2613,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3653,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z902,Z4126,Z902,Z902⟩,Z1751,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3840,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1132,(R u6 Z1924 6),(R Z2853 u120 120)⟩,⟨⟨(R u91 Z516 91),Z3936,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R Z1427 u84 84) u96 96),(R u105 Z2145 105),(R Z3235 u64 64)⟩,⟨⟨(R u7 Z688 7),Z4016,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1573 91),(R u48 Z2383 48),Z3443⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R Z973 u52 52),(R Z4153 u53 53),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1784,(R (R Z2698 u84 84) u120 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3872,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1225 57),(R u7 Z1967 7),(R u57 Z2927 57)⟩,⟨⟨Z563,Z3956,Z563,Z563⟩,Z1462,(R u105 Z2198 105),Z3317⟩,⟨⟨(R u71 Z730 71),(R Z4038 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 Z1611 32) u64 64),Z2419,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,Z1828,(R u56 Z2768 56)⟩,⟨⟨Z421,Z3896,Z421,Z421⟩,Z1307,(R u71 Z2003 71),(R Z3103 u123 123)⟩,⟨⟨Z609,Z3976,Z609,Z609⟩,Z1491,Z2269,Z3351⟩,⟨⟨(R u1 Z800 1),Z4060,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u105 (R u65 Z1684 65) 105),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3568⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3816,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),Z1880,Z2806⟩,⟨⟨Z463,Z3916,Z463,Z463⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u121 (R u105 Z2096 105) 121),Z3199⟩,⟨⟨(R u6 Z644 6),Z3996,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1528 u96 96),Z2311,Z3413⟩,⟨⟨Z856,Z4106,Z856,Z856⟩,Z1722,Z2580,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3660,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z924 u27 27),Z4131,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1758,Z2639⟩,⟨⟨(R u71 Z308 71),Z3859,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1152 71),(R u70 Z1940 70),(R Z2857 u120 120)⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,Z1434,(R u105 Z2152 105),Z3246⟩,⟨⟨(R u7 Z697 7),Z4022,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1579 91),(R u48 Z2387 48),Z3454⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3721,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z977 u52 52),(R Z4159 u53 53),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1795,Z2736⟩,⟨⟨(R u1 Z370 1),Z3876,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,(R u7 Z1974 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z576,Z3960,Z576,Z576⟩,(R Z1478 u125 125),(R u105 Z2211 105),Z3321⟩,⟨⟨(R u48 Z746 48),(R (R Z4043 u53 53) u84 84),(R u48 Z746 48),(R u48 Z746 48)⟩,(R u1 Z1644 1),Z2425,Z3517⟩⟩,⟨⟨⟨Z162,Z3775,Z162,Z162⟩,(R Z1054 u69 69),Z1839,Z2784⟩,⟨⟨Z431,Z3900,Z431,Z431⟩,(R (R Z1318 u89 89) u122 122),(R u48 Z2013 48),(R u57 Z3117 57)⟩,⟨⟨Z618,Z3980,Z618,Z618⟩,(R u32 Z1496 32),(R Z2274 u112 112),Z3373⟩,⟨⟨(R u1 Z811 1),Z4079,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1698,(R u57 Z2502 57),Z3591⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3825,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),Z1890,(R u56 Z2814 56)⟩,⟨⟨Z472,Z3920,Z472,Z472⟩,(R u32 Z1388 32),(R u121 (R u105 Z2104 105) 121),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4002,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1533 u96 96),(R Z2326 u125 125),Z3422⟩,⟨⟨Z866,Z4111,Z866,Z866⟩,Z1730,(R (R Z2589 u113 113) u122 122),Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z942 91),Z4137,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1769,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z312 71),Z3863,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1168 32),(R u70 Z1947 70),(R u56 Z2875 56)⟩,⟨⟨Z544,Z3944,Z544,Z544⟩,Z1449,Z2170,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z704 7),(R Z4027 u53 53),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1590 32),(R u48 Z2392 48),Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3735,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4166,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1800,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z382 1),Z3880,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1283,(R u71 Z1988 71),Z3095⟩,⟨⟨Z580,Z3966,Z580,Z580⟩,(R u32 Z1482 32),Z2252,Z3327⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4049,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u1 Z1656 1),(R Z2431 u112 112),Z3524⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3782,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u6 Z1069 6),Z1848,Z2788⟩,⟨⟨Z440,Z3904,Z440,Z440⟩,(R u91 Z1353 91),(R u56 Z2023 56),Z3158⟩,⟨⟨(R Z627 u69 69),Z3984,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1506,(R (R Z2299 u41 41) u46 46),Z3380⟩,⟨⟨(R u65 Z830 65),Z4084,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1705,Z2547,Z3602⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3829,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R Z1901 u69 69),(R Z2832 u53 53)⟩,⟨⟨Z487,Z3926,Z487,Z487⟩,(R u32 Z1392 32),(R u105 Z2112 105),Z3211⟩,⟨⟨(R u70 Z670 70),(R Z4006 u53 53),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1538 32),Z2372,Z3430⟩,⟨⟨Z878,Z4116,Z878,Z878⟩,Z1741,Z2594,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,(R Z4148 u53 53),Z954,Z954⟩,Z1775,Z2681⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3867,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u56 Z1176 56),Z1952,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3948,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1453,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u71 Z723 71),(R Z4032 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1604 32),Z2396,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,(R (R Z1823 u44 44) u52 52),(R u56 Z2764 56)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3884,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R Z1293 u58 58),(R u71 Z1997 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z596,(R Z3970 u53 53),Z596,Z596⟩,Z1486,Z2259,Z3335⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4054,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u65 Z1673 65),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3543⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3787,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1076 6),Z1852,(R Z2801 u120 120)⟩,⟨⟨Z453,Z3908,Z453,Z453⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2061 u112 112) u120 120),(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z633,Z3992,Z633,Z633⟩,Z1516,Z2304,Z3386⟩,⟨⟨Z849,Z4089,Z849,Z849⟩,Z1716,(R (R Z2563 u52 52) u58 58),Z3613⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3833,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1126 7),(R u6 Z1912 6),Z2846⟩,⟨⟨(R u91 Z503 91),(R Z3930 u53 53),(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1404 91),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3231⟩,⟨⟨(R u70 Z677 70),Z4012,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1550,(R Z2378 u112 112),Z3436⟩,⟨⟨(R Z894 u84 84),Z4121,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1745,(R (R Z2615 u52 52) u59 59),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3654,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z905,(R Z4127 u53 53),Z905,Z905⟩,Z1752,Z2626⟩,⟨⟨(R u71 Z301 71),Z3841,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R Z1926 u46 46),(R Z2854 u120 120)⟩,⟨⟨(R u91 Z519 91),Z3937,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1428,(R u105 Z2147 105),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4018,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1575,(R u48 Z2384 48),Z3445⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3716,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z974 u52 52),Z4155,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1786,(R (R Z2699 u84 84) u120 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3873,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1226 57),(R u7 Z1968 7),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z567,Z3957,Z567,Z567⟩,Z1468,(R u105 Z2200 105),Z3318⟩,⟨⟨(R u71 Z732 71),(R Z4039 u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 Z1612 32) u64 64),Z2420,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,Z1833,Z2770⟩,⟨⟨Z424,Z3897,Z424,Z424⟩,Z1309,(R u71 Z2004 71),(R u57 Z3106 57)⟩,⟨⟨Z610,Z3977,Z610,Z610⟩,(R u32 Z1492 32),(R Z2270 u112 112),Z3352⟩,⟨⟨(R u1 Z802 1),Z4061,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1693,(R u57 Z2490 57),Z3569⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3817,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1093 70),Z1881,(R u56 Z2811 56)⟩,⟨⟨Z466,Z3917,Z466,Z466⟩,Z1375,(R u121 (R u105 Z2098 105) 121),Z3200⟩,⟨⟨(R u6 Z647 6),Z3997,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1529 u96 96),(R u105 Z2313 105),Z3415⟩,⟨⟨Z858,Z4107,Z858,Z858⟩,Z1724,Z2583,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z935 91),Z4133,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1760,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z309 71),Z3860,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1153 71),(R u70 Z1941 70),(R u56 Z2862 56)⟩,⟨⟨Z529,Z3941,Z529,Z529⟩,Z1438,Z2154,Z3247⟩,⟨⟨(R u7 Z700 7),Z4023,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1584 u96 96),(R u48 Z2388 48),Z3458⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3722,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,(R Z4160 u53 53),Z1004,Z1004⟩,Z1796,Z2742⟩,⟨⟨(R u1 Z373 1),Z3877,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1274,(R u7 Z1976 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z577,Z3961,Z577,Z577⟩,(R (R Z1479 u89 89) u125 125),Z2214,Z3323⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4045 u84 84),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u1 Z1647 1),Z2427,Z3519⟩⟩,⟨⟨⟨Z163,Z3776,Z163,Z163⟩,Z1057,Z1841,Z2785⟩,⟨⟨Z433,Z3901,Z433,Z433⟩,(R (R Z1319 u89 89) u122 122),(R u48 Z2016 48),(R u57 Z3118 57)⟩,⟨⟨Z619,(R Z3981 u84 84),Z619,Z619⟩,(R u32 Z1497 32),Z2276,Z3375⟩,⟨⟨Z814,Z4080,Z814,Z814⟩,Z1699,(R u57 Z2503 57),Z3593⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3826,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1105,Z1892,(R u56 Z2815 56)⟩,⟨⟨Z474,Z3921,Z474,Z474⟩,Z1389,(R u121 (R u105 Z2106 105) 121),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4003,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,Z2361,Z3424⟩,⟨⟨Z868,Z4112,Z868,Z868⟩,Z1731,(R (R Z2591 u113 113) u122 122),Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z947 u84 84),Z4138,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1772,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3864,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u56 Z1170 56),(R u70 Z1949 70),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R Z550 u44 44),(R Z3945 u84 84),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1450,Z2188,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z706 7),Z4029,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1593 32),Z2393,Z3491⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨(R (R Z1028 u5 5) u53 53),Z4167,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1803,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3881,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1286,(R u71 Z1991 71),Z3096⟩,⟨⟨Z586,Z3967,Z586,Z586⟩,(R u32 Z1483 32),Z2253,Z3328⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4051,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u1 Z1659 1),(R Z2432 u112 112),Z3530⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3783,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1071 6),Z1849,Z2796⟩,⟨⟨Z442,(R Z3905 u84 84),Z442,Z442⟩,(R u91 Z1354 91),(R u56 (R u48 Z2025 48) 56),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3987,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1512,(R (R Z2301 u41 41) u46 46),Z3382⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4085 u53 53),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1707,Z2551,Z3603⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3830,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R Z1903 u69 69),Z2843⟩,⟨⟨(R Z495 u27 27),Z3927,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u32 Z1393 32),Z2117,Z3225⟩,⟨⟨(R u70 Z673 70),Z4009,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1543 32),Z2374,Z3432⟩,⟨⟨Z880,Z4117,Z880,Z880⟩,Z1742,Z2606,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z957,Z4150,Z957,Z957⟩,Z1777,Z2687⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3868,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u56 (R u32 Z1178 32) 56),Z1958,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z556,Z3951,Z556,Z556⟩,Z1454,(R (R Z2195 u44 44) u59 59),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u71 Z726 71),(R Z4034 u84 84),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1608 32),Z2398,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,(R (R Z1824 u44 44) u52 52),(R u56 Z2765 56)⟩,⟨⟨(R u65 Z405 65),Z3885,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1294 u58 58),(R u71 Z1999 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z599,Z3973,Z599,Z599⟩,Z1487,Z2263,Z3337⟩,⟨⟨Z792,Z4056,Z792,Z792⟩,(R u105 (R u65 Z1675 65) 105),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3563⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3789,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1077 6),Z1853,(R Z2802 u120 120)⟩,⟨⟨Z457,Z3911,Z457,Z457⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2062 u112 112) u120 120),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u6 Z635 6),Z3993,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1517,Z2306,Z3388⟩,⟨⟨Z850,Z4102,Z850,Z850⟩,Z1718,(R (R Z2565 u52 52) u58 58),Z3614⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3835,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),(R u6 Z1915 6),Z2847⟩,⟨⟨(R u91 Z506 91),Z3933,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1405 91),(R (R (R Z2142 u41 41) u46 46) u58 58),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4013,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1560 u27 27),(R Z2379 u112 112),Z3437⟩,⟨⟨(R Z897 u84 84),Z4122,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1746,(R (R Z2616 u52 52) u59 59),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z4129,Z911,Z911⟩,Z1754,Z2627⟩,⟨⟨(R u71 Z302 71),Z3854,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),(R u70 Z1935 70),(R Z2855 u120 120)⟩,⟨⟨Z522,Z3938,Z522,Z522⟩,Z1429,(R u105 Z2148 105),(R Z3237 u59 59)⟩,⟨⟨(R u7 Z694 7),Z4020,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1576,(R u48 Z2385 48),Z3446⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3718,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z975 u52 52),Z4156,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1789,Z2729⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3874,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 Z1234 57),(R u7 Z1971 7),Z3052⟩,⟨⟨Z574,Z3958,Z574,Z574⟩,(R (R Z1476 u89 89) u125 125),Z2201,Z3319⟩,⟨⟨Z735,(R Z4041 u84 84),Z735,Z735⟩,(R (R u32 Z1613 32) u64 64),Z2422,Z3514⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,(R Z1051 u69 69),Z1835,Z2771⟩,⟨⟨Z425,Z3898,Z425,Z425⟩,Z1312,Z2005,(R u57 Z3111 57)⟩,⟨⟨Z612,Z3978,Z612,Z612⟩,(R u32 Z1493 32),(R Z2271 u112 112),Z3353⟩,⟨⟨(R u1 Z806 1),Z4062,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1695,(R u57 Z2496 57),Z3570⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3823,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1100 70),Z1884,(R u56 Z2812 56)⟩,⟨⟨Z469,Z3918,Z469,Z469⟩,(R u32 Z1386 32),(R u121 (R u105 Z2100 105) 121),Z3204⟩,⟨⟨(R u6 Z650 6),Z3998,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1530 u96 96),(R u105 Z2315 105),Z3417⟩,⟨⟨Z860,(R Z4108 u53 53),Z860,Z860⟩,Z1725,Z2586,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z4134,Z937,Z937⟩,Z1763,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z310 71),Z3861,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1155 71),(R u70 Z1944 70),(R u56 Z2863 56)⟩,⟨⟨Z530,Z3942,Z530,Z530⟩,Z1440,Z2161,Z3257⟩,⟨⟨(R u7 Z701 7),Z4025,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1588 32),(R u48 Z2389 48),Z3477⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3724,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1006,(R Z4161 u53 53),Z1006,Z1006⟩,Z1798,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3878,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1275,(R u7 Z1977 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z578,Z3962,Z578,Z578⟩,(R (R Z1480 u89 89) u125 125),(R Z2221 u123 123),Z3324⟩,⟨⟨(R u32 Z751 32),(R Z4046 u84 84),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u1 Z1650 1),(R Z2429 u112 112),Z3521⟩⟩,⟨⟨⟨Z164,Z3778,Z164,Z164⟩,(R u6 Z1060 6),Z1846,Z2786⟩,⟨⟨Z434,Z3902,Z434,Z434⟩,(R (R Z1320 u89 89) u122 122),(R u56 (R u48 Z2019 48) 56),(R u57 Z3124 57)⟩,⟨⟨Z622,(R Z3982 u84 84),Z622,Z622⟩,Z1499,(R (R Z2297 u41 41) u46 46),Z3376⟩,⟨⟨(R u65 Z821 65),Z4081,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1701,(R Z2511 u53 53),Z3596⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3827,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1110,Z1895,Z2823⟩,⟨⟨Z478,Z3922,Z478,Z478⟩,Z1390,(R u121 (R u105 Z2107 105) 121),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4004,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1536 32),Z2363,Z3425⟩,⟨⟨Z870,Z4113,Z870,Z870⟩,Z1733,(R (R Z2592 u113 113) u122 122),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z952,Z4139,Z952,Z952⟩,Z1773,Z2675⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3865,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u56 (R u32 Z1172 32) 56),(R u70 Z1950 70),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R Z551 u44 44),(R Z3946 u84 84),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1451,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4030,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1595 32),Z2394,Z3496⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,(R (R Z1820 u44 44) u52 52),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3882,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1291 u58 58),(R u71 Z1993 71),Z3097⟩,⟨⟨Z590,Z3968,Z590,Z590⟩,(R u32 Z1484 32),Z2257,Z3331⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4052,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1661 u41 41),(R Z2433 u112 112),Z3531⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3784,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1073 6),Z1850,Z2797⟩,⟨⟨Z443,(R Z3906 u84 84),Z443,Z443⟩,(R u91 Z1356 91),(R u56 (R u48 Z2028 48) 56),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3988,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1513,(R Z2302 u41 41),Z3384⟩,⟨⟨Z845,Z4087,Z845,Z845⟩,Z1710,Z2560,Z3610⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3831,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),Z1905,Z2844⟩,⟨⟨Z496,Z3928,Z496,Z496⟩,(R u32 Z1394 32),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3226⟩,⟨⟨(R u70 Z674 70),Z4010,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1544 32),(R Z2376 u112 112),Z3433⟩,⟨⟨Z889,(R Z4118 u53 53),Z889,Z889⟩,Z1743,Z2607,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z959,Z4151,Z959,Z959⟩,Z1778,(R (R Z2695 u84 84) u120 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3870,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u56 (R u32 Z1181 32) 56),(R u7 Z1962 7),(R u57 Z2923 57)⟩,⟨⟨Z557,Z3952,Z557,Z557⟩,Z1456,(R (R Z2196 u41 41) u59 59),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u71 Z727 71),(R Z4036 u84 84),(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 Z1609 32) u64 64),Z2399,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,(R (R Z1825 u44 44) u52 52),(R u56 Z2766 56)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3886,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R Z1295 u58 58),(R u71 Z2000 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3974,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1488,Z2264,Z3339⟩,⟨⟨(R u1 Z795 1),Z4057,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1679 65),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3564⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3791,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1079,(R (R Z1875 u5 5) u53 53),(R Z2803 u120 120)⟩,⟨⟨Z459,Z3912,Z459,Z459⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2063 u112 112) u120 120),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3994,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1525,(R u105 Z2307 105),Z3390⟩,⟨⟨Z852,Z4103,Z852,Z852⟩,Z1720,(R (R Z2567 u52 52) u58 58),Z3615⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3837,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1129 7),(R u6 Z1918 6),Z2849⟩,⟨⟨(R u91 Z510 91),Z3934,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1411 91),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z682,Z4014,Z682,Z682⟩,(R u91 Z1571 91),(R Z2381 u112 112),Z3439⟩,⟨⟨Z898,Z4123,Z898,Z898⟩,Z1748,(R Z2617 u52 52),Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
