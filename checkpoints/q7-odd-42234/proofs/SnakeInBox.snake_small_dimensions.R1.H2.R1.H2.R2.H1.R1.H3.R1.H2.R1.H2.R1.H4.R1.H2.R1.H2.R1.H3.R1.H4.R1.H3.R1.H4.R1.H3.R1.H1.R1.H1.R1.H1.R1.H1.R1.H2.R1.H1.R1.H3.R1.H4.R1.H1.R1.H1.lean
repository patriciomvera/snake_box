import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2462036 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 2072701) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 13422862408) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866527) (lf 12839492372788972978204)) (node (node (lf 647215) (lf 3277077) (lf 647215) (lf 647215)) (node (lf 4094009387) (lf 14630920282) (lf 4094009387) (lf 4094009387)) (lf 4899528771) (lf 15772442819)) (node (node (lf 7822230220957885309060) (lf 3350935) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 131953878499386) (lf 12148170915) (lf 12148170915)) (lf 6241755211) (lf 131407411962027)) (node (node (lf 10805813403) (lf 3506535) (lf 10805813403) (lf 10805813403)) (lf 34638576115755) (lf 186923151433748) (lf 8523735087))) (node (node (node (lf 1089541) (lf 210015244632158) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 17046741118) (lf 1368103) (lf 1368103)) (lf 104465954111648) (lf 139103053717661)) (node (node (lf 663569) (lf 3277089) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 102264782405656) (lf 12684992677) (lf 12684992677)) (lf 12101424440460528091144) (lf 130307497681093)) (node (node (lf 31337759301653) (lf 3162443) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916265447603) (lf 136353669906516) (lf 103916265447603) (lf 103916265447603)) (lf 14832738501) (lf 68726792478797)) (node (node (lf 4228112411) (lf 3359091) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 22952001606) (lf 62129856716849))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 13422878792) (lf 31339370061861) (lf 31339370061861)) (lf 14161633475) (lf 140202699612367)) (node (node (lf 14161191059) (lf 3522861) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 15301640232) (lf 11879702695) (lf 11879702695)) (lf 8560226109437932765320) (lf 196819964149798)) (node (node (lf 32437539397651) (lf 3490133) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307680295) (lf 138554169589866) (lf 34638307680295) (lf 34638307680295)) (lf 14027448523) (lf 130307900350669)) (node (node (lf 1318945) (lf 3375485) (lf 1318945) (lf 1318945)) (lf 12685107373) (lf 1794139) (lf 1085498367919587536))) (node (node (node (lf 1286289) (lf 3195149) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 17046757502) (lf 129204361732267) (lf 129204361732267)) (lf 117111478853827) (lf 122060556337312)) (node (node (lf 46732801187861) (lf 3506487) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 139650057355316) (lf 132503030849709) (lf 132503030849709)) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 132505178595533) (lf 9298240007367613317292)) (node (node (lf 3422871587) (lf 1106053) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 120410684874907) (lf 17047683319)))) (node (node (node (node (lf 548883) (lf 208915598639164) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (lf 12819341473) (lf 14832853149)) (node (node (lf 1695889) (lf 3375385) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 15704662122) (lf 7315267629) (lf 7315267629)) (lf 598087) (lf 59930162520133)) (node (node (lf 30238650343447) (lf 3178821) (lf 30238650343447) (lf 30238650343447)) (node (lf 837768498751226002) (lf 116561655005256) (lf 837768498751226002) (lf 837768498751226002)) (lf 7315529805) (lf 1071986469458690218)) (node (node (lf 10805813397) (lf 3441003) (lf 10805813397) (lf 10805813397)) (lf 11584825526706189451290) (lf 117112149942421) (lf 132507192090799))) (node (node (node (lf 565253) (lf 1720444884026638398) (lf 565253) (lf 565253)) (node (lf 3154452519) (lf 1187975) (lf 3154452519) (lf 3154452519)) (lf 5033730115) (lf 8523604059)) (node (node (lf 1712273) (lf 3227943) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 125354526933016) (lf 1433647) (lf 1433647)) (lf 128106595147973) (lf 128108474179749)) (node (node (lf 10330428896601853558792) (lf 3342667) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 99517816152213) (lf 128657491050586) (lf 99517816152213) (lf 99517816152213)) (lf 1695823) (lf 62129722662957)) (node (node (lf 6375858207) (lf 3506547) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 188022797156374) (lf 1657386792661942320))) (node (node (node (lf 79790579942186610048679940) (lf 3326211) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920688686960707141640) (lf 14630838362) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 46734143692867) (lf 14967087313)) (node (node (lf 12013756563) (lf 3309873) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 16912449576) (lf 16040452267) (lf 16040452267)) (lf 1663051) (lf 136905372803301)) (node (node (lf 50031738740763) (lf 3424599) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835947558) (lf 139654083887216) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966972619) (lf 139104396091621)) (node (node (lf 10805829785) (lf 3473789) (lf 10805829785) (lf 10805829785)) (lf 103916399665309) (lf 1558297154291458074) (lf 1085498367650955440))) (node (node (node (lf 1417349) (lf 3326221) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 1187880) (lf 102816082649251) (lf 102816082649251)) (lf 125908377182403) (lf 827491)) (node (node (lf 117108257235091) (lf 3359035) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 14630469686) (lf 1466419) (lf 1466419)) (lf 129207314784459) (lf 58830516477995)) (node (node (lf 1286173) (lf 3342687) (lf 1286173) (lf 1286173)) (lf 11511308765289750265880) (lf 16174948557) (lf 62129856929839)) (node (node (lf 11208532131) (lf 1187973) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 990912328639266970) (lf 25233924152)))) (node (node (node (node (lf 1597573) (lf 16980476124) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 15704563818) (lf 125905692565667) (lf 125905692565667)) (lf 12685090993) (lf 139103053766861)) (node (node (lf 1433759) (lf 3522841) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651620) (lf 16644186232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 109964519030918) (lf 1603340847750594628)) (node (node (lf 3691241495) (lf 3293509) (lf 3691241495) (lf 3691241495)) (node (lf 29140480991253) (lf 131954818023496) (lf 29140480991253) (lf 29140480991253)) (lf 100344827939109294114947140) (lf 1941613)) (node (node (lf 14832345237) (lf 3162479) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 121510330671253) (lf 140203773485231))) (node (node (node (lf 1613957) (lf 140204243271902) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 1105960) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6644392003) (lf 8523604047)) (node (node (lf 3422724115) (lf 3457321) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 138548666662936) (lf 7449485359) (lf 7449485359)) (lf 128107132035269) (lf 1044961022799544484)) (node (node (lf 119309428007061) (lf 3178833) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163571348) (lf 139652607492186) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449747535) (lf 68726792429613)) (node (node (lf 14966595743) (lf 3408249) (lf 14966595743) (lf 14966595743)) (lf 68723570860085) (lf 136903762026697) (lf 132507192107185))) (node (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 15704580202) (lf 1400875) (lf 1400875)) (lf 46734412161093) (lf 14966988961)) (node (node (lf 29138736029715) (lf 3424565) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 109963242962996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 50033081278531) (lf 1117024664621449416)) (node (node (lf 10404369013426501156891) (lf 3359067) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11437260579116744491030) (lf 16040845519) (lf 139104396091565)) (node (node (lf 10805813401) (lf 3383707) (lf 10805813401) (lf 10805813401)) (lf 12685058221) (lf 122610379350219) (lf 2023651))) (node (node (node (lf 1679533) (lf 3260687) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 1187894) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 876643)) (node (node (lf 99516339658901) (lf 3178813) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 16643981366) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 13355929156955920744490)) (node (node (lf 6241361947) (lf 3424613) (lf 6241361947) (lf 6241361947)) (lf 16711622809) (lf 14295916739) (lf 69826572574799)) (node (node (lf 11476983971) (lf 1089576) (lf 11476983971) (lf 11476983971)) (lf 11732412989545260630046) (lf 68725718605909) (lf 136905775456441)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 16644087928) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 855787295642878112) (lf 14832803997)) (node (node (lf 1187857) (lf 3277083) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 17046839422) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 1603340847750348836)) (node (node (lf 86871620378758) (lf 3424585) (lf 86871620378758) (lf 86871620378758)) (node (lf 11363464596172608782356) (lf 119860995244116) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906480331) (lf 62129722712109)) (node (node (lf 2214846487) (lf 3408241) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 972894631594852500) (lf 1144046262788145326))) (node (node (node (lf 319495) (lf 1148553160883421374) (lf 319495) (lf 319495)) (node (lf 31338833174565) (lf 1105974) (lf 31338833174565) (lf 31338833174565)) (lf 15235326147) (lf 17114587355)) (node (node (lf 10109040946669330530323) (lf 3195179) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4228243495) (lf 12482723880) (lf 4228243495) (lf 4228243495)) (lf 128107668971721) (lf 7449894951)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638441930803) (lf 138553766936676) (lf 34638441930803) (lf 34638441930803)) (lf 6375989319) (lf 139104396091627)) (node (node (lf 12819095703) (lf 3506553) (lf 12819095703) (lf 12819095703)) (lf 68723570810909) (lf 14564270233) (lf 132507057856721))) (node (node (node (lf 368669) (lf 3178761) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 16644104312) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926090784102505085681668) (lf 14564335777)) (node (node (lf 46732801122323) (lf 3359031) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215841098488869093392) (lf 128654940913716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12175328513094859710530) (lf 136355549880520)) (node (node (lf 120407060603027) (lf 3178845) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136309) (lf 62127843418185) (lf 9298240007368016167084)) (node (node (lf 2885984291) (lf 3506559) (lf 2885984291) (lf 2885984291)) (lf 16980091037) (lf 121510733373595) (lf 1859763))) (node (node (node (lf 647185) (lf 3490067) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 13422960712) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 6641530511650192507012) (lf 3162431) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959840803) (lf 116560715481146) (lf 3959840803) (lf 3959840803)) (lf 1053962173398212802) (lf 130307900334283)) (node (node (lf 4093878293) (lf 3359079) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 981901281160872082) (lf 7449960495)) (node (node (lf 8338730055520019054755) (lf 1089590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325179) (lf 68725718556749) (lf 136905708339384))))) (node (node (node (node (node (lf 548869) (lf 68726792364093) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 14227767301) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 14832853205)) (node (node (lf 9961593105864873607174) (lf 3162391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 15301640209) (lf 7315234859) (lf 7315234859)) (lf 4899528771) (lf 15772442787)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 136351925076026) (lf 12148170899) (lf 12148170899)) (lf 7315497035) (lf 131407411765419)) (node (node (lf 10537361557) (lf 3539303) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051498) (lf 186922681532436) (lf 110621361578709332567638062))) (node (node (node (lf 73733) (lf 210015244632126) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 139271) (lf 30239321546787) (lf 30239321546787)) (lf 103366442483872) (lf 9298154428528259072156)) (node (node (lf 1187977) (lf 3178789) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 109961363914776) (lf 15906218149) (lf 15906218149)) (lf 1477220814650114056) (lf 125909316706469)) (node (node (lf 31338296188951) (lf 3195211) (lf 31338296188951) (lf 31338296188951)) (node (lf 101716973740181) (lf 138552693194836) (lf 101716973740181) (lf 101716973740181)) (lf 15906480325) (lf 68726792478765)) (node (node (lf 6375596059) (lf 3391859) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 22952001558) (lf 1657386792662171728))) (node (node (node (lf 1630343) (lf 3227907) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 14227767303) (lf 26940786647049) (lf 26940786647049)) (lf 8338874188302428700867) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3178801) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 15704342568) (lf 12819243183) (lf 12819243183)) (lf 8560262138234951729288) (lf 196819158614054)) (node (node (lf 50031738724379) (lf 3539285) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680279) (lf 139653681234026) (lf 34638307680279) (lf 34638307680279)) (lf 14027448519) (lf 130307900350637)) (node (node (lf 1297054836638056464) (lf 3391869) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 12685107357) (lf 52233044189259) (lf 1085498367919587504))) (node (node (node (lf 1417361) (lf 3244301) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 10200743953) (lf 102815948431523) (lf 102815948431523)) (lf 125907571876035) (lf 122060287901856)) (node (node (lf 83417800140907063963435012) (lf 3522871) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686383) (lf 12482723894) (lf 16174686383) (lf 16174686383)) (lf 129206509478091) (lf 59930565173323)) (node (node (lf 120409073868947) (lf 3162463) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 14027448521) (lf 1957999)) (node (node (lf 6644097059) (lf 139269) (lf 6644097059) (lf 6644097059)) (lf 34638576148527) (lf 999920078253867210) (lf 2039929)))) (node (node (node (node (lf 9518817198302440767492) (lf 1711436585126035516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 15301640197) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819308721) (lf 121510733455565)) (node (node (lf 1302663) (lf 3408153) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 16107044881) (lf 4094009381) (lf 4094009381)) (lf 581699) (lf 59930162520101)) (node (node (lf 2080579607) (lf 3195205) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 119860189937736) (lf 1482805) (lf 1482805)) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 12684894365) (lf 3457387) (lf 12684894365) (lf 12684894365)) (lf 11584834533905444192282) (lf 121510599237829) (lf 140203907735759))) (node (node (node (lf 1122437) (lf 140204310388927) (lf 1122437) (lf 1122437)) (node (lf 3691323431) (lf 10200743943) (lf 3691323431) (lf 3691323431)) (lf 6644342851) (lf 6376087583)) (node (node (lf 1204243) (lf 3375401) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 128653061865496) (lf 3288719403) (lf 3288719403)) (lf 128107132035271) (lf 130307497435301)) (node (node (lf 10330428900450345598984) (lf 3457357) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101716973625493) (lf 131956025983066) (lf 101716973625493) (lf 101716973625493)) (lf 5436465227) (lf 68727060930637)) (node (node (lf 10805829787) (lf 3539315) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 14564368585) (lf 1657386792527724592))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724715757726105608) (lf 15301640199) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55530236715075) (lf 14967087265)) (node (node (lf 14161240211) (lf 3309875) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 17046683688) (lf 12819226791) (lf 12819226791)) (lf 50033081294923) (lf 132506789388489)) (node (node (lf 50031738707987) (lf 3473751) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437260579666835947542) (lf 138555109113976) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040714443) (lf 132507057823949)) (node (node (lf 10805829785) (lf 3506557) (lf 10805829785) (lf 10805829785)) (lf 139100906021045) (lf 1558296054712582170) (lf 1085497268139327664))) (node (node (node (lf 1679493) (lf 3162383) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 12080021521) (lf 129204361715875) (lf 129204361715875)) (lf 117111747322053) (lf 7181475939)) (node (node (lf 99516339626131) (lf 3391803) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 15301640246) (lf 3691421747) (lf 3691421747)) (lf 120410416439491) (lf 13355938164705535475786)) (node (node (lf 2214830107) (lf 3514795) (lf 2214830107) (lf 2214830107)) (lf 12416622745) (lf 16174948553) (lf 8523751535)) (node (node (lf 11476967587) (lf 10200743941) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 999919527894007962) (lf 25233924152)))) (node (node (node (node (lf 1204359) (lf 16980476092) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 16107044869) (lf 125906229436579) (lf 125906229436579)) (lf 12685090977) (lf 139103053766813)) (node (node (lf 1695903) (lf 3162395) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 16912449553) (lf 11879686315) (lf 11879686315)) (lf 113263121064070) (lf 1603340847750594596)) (node (node (lf 84022336846697872777953286) (lf 3342661) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538930286629) (lf 136352864600136) (lf 33538930286629) (lf 33538930286629)) (lf 14027432139) (lf 62129722712165)) (node (node (lf 14832607389) (lf 3244399) (lf 14832607389) (lf 14832607389)) (lf 103916399648939) (lf 990910679573217476) (lf 1144046262788374734))) (node (node (node (lf 1105927) (lf 140204243271870) (lf 1105927) (lf 1105927)) (node (lf 11208507526) (lf 12080021511) (lf 11208507526) (lf 11208507526)) (lf 11880144576919061954627) (lf 8523603999)) (node (node (lf 1812127763) (lf 3506473) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 139648178307096) (lf 3154468903) (lf 3154468903)) (lf 114912455598217) (lf 1062975421309026468)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 828761849185206420) (lf 128658162139236) (lf 828761849185206420) (lf 828761849185206420)) (lf 5302214727) (lf 110016382146554406048989228)) (node (node (lf 10671579287) (lf 3424633) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 119311307448473) (lf 132507192074449))) (node (node (node (lf 237585) (lf 3514795) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 16107044871) (lf 58827831877675) (lf 58827831877675)) (lf 55530505183301) (lf 14832836817)) (node (node (lf 46730922074131) (lf 3473717) (lf 46730922074131) (lf 46730922074131)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 136355549880548)) (node (node (lf 102815008792731) (lf 3391835) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 1319069) (lf 3408255) (lf 1319069) (lf 1319069)) (lf 12685058205) (lf 122610379350171) (lf 2023635))) (node (node (node (lf 918828892453732484) (lf 3293455) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 12482723857) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7822338331541218279556) (lf 811075)) (node (node (lf 117108525703317) (lf 3195197) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959873587) (lf 16912449590) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 2214830101) (lf 3457381) (lf 2214830101) (lf 2214830101)) (lf 136351858458776) (lf 14295916691) (lf 69826572574767)) (node (node (lf 12013854883) (lf 12080021509) (lf 12013854883) (lf 12013854883)) (lf 11732696719070832476190) (lf 51133398294557) (lf 136905775325369)))) (node (node (node (node (lf 1597587) (lf 139104060407996) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 16912449541) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 104466222612656) (lf 16980353229)) (node (node (lf 139273) (lf 3490077) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 10200875032) (lf 11879686309) (lf 11879686309)) (lf 40136939708425) (lf 130307766132963)) (node (node (lf 86871553228934) (lf 3457353) (lf 86871553228934) (lf 86871553228934)) (node (lf 11363446580124630417428) (lf 125358553464916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432133) (lf 68726792478821)) (node (node (lf 4228128799) (lf 3441009) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 990909030104334484) (lf 1144045712696787118))) (node (node (node (lf 581639) (lf 3162371) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 12482723847) (lf 22542605918217) (lf 22542605918217)) (lf 13624729795) (lf 14967070879)) (node (node (lf 10134659219) (lf 3244331) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 13422362664) (lf 7449468967) (lf 7449468967)) (lf 128107132035209) (lf 6644359207)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772796951) (lf 139653278580836) (lf 31339772796951) (lf 31339772796951)) (lf 7449731143) (lf 132507057873101)) (node (node (lf 14966579351) (lf 3539321) (lf 14966579351) (lf 14966579351)) (lf 11658617006051033448476) (lf 16711884953) (lf 132507057856689))) (node (node (node (lf 630813) (lf 3211529) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 16912449543) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 97926681079912863791333380) (lf 122060556402896)) (node (node (lf 29139004497941) (lf 3408183) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 131953475846196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 12175328519692063703115) (lf 1117024664621449416)) (node (node (lf 120409073885339) (lf 3195229) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 12396576851988690042896) (lf 8855504637150434525356)) (node (node (lf 3422855203) (lf 3539327) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 122610245066955) (lf 1728691))) (node (node (node (lf 647175) (lf 3522835) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 14227767313) (lf 1417261) (lf 1417261)) (lf 8412670172896167501956) (lf 15772459235)) (node (node (lf 7822122132367603810436) (lf 3211583) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840787) (lf 119859250413626) (lf 3959840787) (lf 3959840787)) (lf 1679437) (lf 130307900334251)) (node (node (lf 6241361941) (lf 3408231) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 1744981) (lf 69826438324303)) (node (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (lf 17114325167) (lf 68725718556701) (lf 136905708208312))))) (node (node (node (node (node (lf 286727) (lf 208915598770268) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 14228168788) (lf 55528357437477) (lf 55528357437477)) (lf 12819341497) (lf 14832853197)) (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 15302008932) (lf 3288703013) (lf 3288703013)) (lf 5302198343) (lf 1053967672365564066)) (node (node (lf 30238247673875) (lf 3391811) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550824099) (lf 138550948364346) (lf 12550824099) (lf 12550824099)) (lf 5436448837) (lf 129207851638955)) (node (node (lf 12684861595) (lf 3359083) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 1531274456545656852) (lf 140203907735787))) (node (node (node (lf 172037) (lf 210015244501054) (lf 172037) (lf 172037)) (node (lf 2751782947) (lf 1187847) (lf 2751782947) (lf 2751782947)) (lf 1597507) (lf 1826911)) (node (node (lf 1319057) (lf 3227941) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 116558433779736) (lf 15906349229) (lf 15906349229)) (lf 1477224663142154248) (lf 130307766132933)) (node (node (lf 31337759301641) (lf 3244363) (lf 31337759301641) (lf 31337759301641)) (node (lf 103915996995749) (lf 139652204838996) (lf 103915996995749) (lf 103915996995749)) (lf 15906611405) (lf 68727060930661)) (node (node (lf 4228112407) (lf 3424627) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 22951804950) (lf 1657386792662171696))) (node (node (node (lf 1122313) (lf 3260675) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 14228185172) (lf 31338833158153) (lf 31338833158153)) (lf 1613893) (lf 1144036915530023070)) (node (node (lf 12013723795) (lf 3211569) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 16107044904) (lf 16040468655) (lf 16040468655)) (lf 8560262142083443769480) (lf 196819963920422)) (node (node (lf 32437673615379) (lf 3359063) (lf 32437673615379) (lf 32437673615379)) (node (lf 30239992635415) (lf 136355548954736) (lf 30239992635415) (lf 30239992635415)) (lf 14966989007) (lf 139104127639757)) (node (node (lf 10805829789) (lf 3416479) (lf 10805829789) (lf 10805829789)) (lf 16980091067) (lf 52233044189211) (lf 8892402629997261095088))) (node (node (node (lf 1679505) (lf 3260685) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 10201735192) (lf 129204227498147) (lf 129204227498147)) (lf 117111747289283) (lf 120960776274080)) (node (node (lf 83418980732527781374738436) (lf 3211577) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686381) (lf 13422362678) (lf 16174686381) (lf 16174686381)) (lf 120410282221763) (lf 59930565173291)) (node (node (lf 837756402579759250) (lf 3244383) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 16174948559) (lf 7584211051)) (node (node (lf 3422904355) (lf 1187845) (lf 3422904355) (lf 3422904355)) (lf 34638576148511) (lf 999920078253867162) (lf 3080313)))) (node (node (node (node (lf 1204357) (lf 1711436585126035516) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 15301910628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819308705) (lf 139103053766869)) (node (node (lf 1433735) (lf 3424537) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 16107315312) (lf 7315234853) (lf 7315234853)) (lf 647239) (lf 55531981545509)) (node (node (lf 3691192343) (lf 3227973) (lf 3691192343) (lf 3691192343)) (node (lf 33538661834789) (lf 125357748158536) (lf 33538661834789) (lf 33538661834789)) (lf 7315497029) (lf 1062978719843958954)) (node (node (lf 14832378013) (lf 3309933) (lf 14832378013) (lf 14832378013)) (lf 105016045559987) (lf 121510599237781) (lf 140203907735727))) (node (node (node (lf 1220741) (lf 140204310257855) (lf 1220741) (lf 1220741)) (node (lf 3691307043) (lf 10201653272) (lf 3691307043) (lf 3691307043)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 1543675923) (lf 3408169) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 131951596797976) (lf 3288719399) (lf 3288719399)) (lf 128107668906183) (lf 1062977070778040516)) (node (node (lf 10330428900450345582600) (lf 3359055) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103915996881045) (lf 136354072559706) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 68727060930605)) (node (node (lf 10805829783) (lf 3252619) (lf 10805829783) (lf 10805829783)) (lf 33539064504365) (lf 16711885013) (lf 132507192107241))) (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920724719606218145800) (lf 15301927012) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 46734412128323) (lf 14967054545)) (node (node (lf 7748434236364146507923) (lf 3375413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 12080037940) (lf 16040452263) (lf 16040452263)) (lf 50032947060803) (lf 136904835899593)) (node (node (lf 10404224882845128286226) (lf 3490135) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437233557518980268054) (lf 139654620758136) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966972615) (lf 132507057823917)) (node (node (lf 1319071) (lf 3539325) (lf 1319071) (lf 1319071)) (lf 139100906021037) (lf 1558297154224209946) (lf 811059))) (node (node (node (lf 1417373) (lf 3211535) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 12080783412) (lf 129205167055019) (lf 129205167055019)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 117108525670547) (lf 3440955) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 15704342582) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 13355938164705535475754)) (node (node (lf 1946378261) (lf 3375461) (lf 1946378261) (lf 1946378261)) (lf 16711622837) (lf 8855378520966094717072) (lf 7584211023)) (node (node (lf 12013838499) (lf 10201636888) (lf 12013838499) (lf 12013838499)) (lf 69823216672815) (lf 1810525) (lf 25233924152)))) (node (node (node (node (lf 1335431) (lf 16980345020) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 16107217008) (lf 125906229502117) (lf 125906229502117)) (lf 12685025441) (lf 14832804045)) (node (node (lf 1695919) (lf 3195163) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 16912621692) (lf 11611234469) (lf 11611234469)) (lf 113263053914246) (lf 1603336999258325028)) (node (node (lf 711652314142883974) (lf 3375433) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661720085) (lf 138551887888456) (lf 33538661720085) (lf 33538661720085)) (lf 13758980293) (lf 68727060930667)) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648923) (lf 8117540287063797563540) (lf 1144046262788374702))) (node (node (node (lf 73735) (lf 140204243140798) (lf 73735) (lf 73735)) (node (lf 11678310534) (lf 12080701492) (lf 11678310534) (lf 11678310534)) (lf 13356277955) (lf 12913288357382577569822)) (node (node (lf 3422740499) (lf 3522857) (lf 3422740499) (lf 3422740499)) (node (lf 4228243499) (lf 12080021544) (lf 4228243499) (lf 4228243499)) (lf 128107668906181) (lf 1062977070777794724)) (node (node (lf 7969714099905612644488) (lf 3293521) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846776247694688404) (lf 131956697071716) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989323) (lf 110016824881924623630434348)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 136903762026649) (lf 132507192074417))) (node (node (node (lf 368657) (lf 3547567) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 16107233392) (lf 58827831894059) (lf 58827831894059)) (lf 55531042054213) (lf 14832836769)) (node (node (lf 29139004465171) (lf 3506485) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695688745) (lf 119858847760436) (lf 62125695688745) (lf 62125695688745)) (lf 58829979607107) (lf 131957033566408)) (node (node (lf 120407194837147) (lf 3440987) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 1712209) (lf 139104127590573)) (node (node (lf 1319065) (lf 3441023) (lf 1319065) (lf 1319065)) (lf 16980091061) (lf 121510733439179) (lf 2023603))) (node (node (node (lf 253969) (lf 3326223) (lf 253969) (lf 253969)) (node (lf 1053944579064430763) (lf 12483436602) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8412634141899923931268) (lf 811043)) (node (node (lf 117110136316053) (lf 3277117) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691405347) (lf 17046683702) (lf 3691405347) (lf 3691405347)) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 4093911069) (lf 3506533) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 14698569923) (lf 8523735147)) (node (node (lf 12013887651) (lf 12080685108) (lf 12013887651) (lf 12013887651)) (lf 12819325103) (lf 68725718605901) (lf 136904835801273)))) (node (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 16912523388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 104466222612640) (lf 16980353181)) (node (node (lf 270353) (lf 3178785) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 98966247473176) (lf 12685025453) (lf 12685025453)) (lf 44535120437257) (lf 128108474425541)) (node (node (lf 1253401) (lf 3490121) (lf 1253401) (lf 1253401)) (node (lf 11363464594523139899412) (lf 128657088397396) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14832771277) (lf 59930565189709)) (node (node (lf 6375612447) (lf 3457393) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 990910679573102740) (lf 1974385))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 31339370061863) (lf 12483354682) (lf 31339370061863) (lf 31339370061863)) (lf 14161600707) (lf 17114587343)) (node (node (lf 10403094675) (lf 3309867) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 14227767336) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443769540) (lf 7449665575)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638441930791) (lf 131957099724906) (lf 34638441930791) (lf 34638441930791)) (lf 7449862223) (lf 132507057873069)) (node (node (lf 14966841503) (lf 3187075) (lf 14966841503) (lf 14966841503)) (lf 11658900734477227884572) (lf 136903761928345) (lf 132507057660081))) (node (node (node (lf 630829) (lf 3227913) (lf 630829) (lf 630829)) (node (lf 96218878664867) (lf 16912539772) (lf 96218878664867) (lf 96218878664867)) (lf 97926681115943859833552900) (lf 999920078052524192)) (node (node (lf 46731190542357) (lf 3424567) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914660876304) (lf 136351522422836) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 12175328519692063694914) (lf 1925227)) (node (node (lf 102815008776339) (lf 3244381) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 12396716465226540220432) (lf 9298240007368015970476)) (node (node (lf 6644080675) (lf 1105925) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 122610245066907) (lf 135255098540210))) (node (node (node (lf 385055) (lf 3195157) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 14228267092) (lf 3288703019) (lf 3288703019)) (lf 1630279) (lf 15369789635)) (node (node (lf 7822230218758660702340) (lf 3277119) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 92484965266054652776169490) (lf 125356808634426) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5436448843) (lf 130307900137643)) (node (node (lf 6241624093) (lf 3424615) (lf 6241624093) (lf 6241624093)) (lf 33539064487979) (lf 51132995510293) (lf 69826438324271)) (node (node (lf 29139809902627) (lf 12483338298) (lf 29139809902627) (lf 29139809902627)) (lf 17114325151) (lf 12839352759550854397980) (lf 1121531562716496056))))) (node (node (node (node (node (lf 286739) (lf 208915598770236) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 14630469637) (lf 55528894308389) (lf 55528894308389)) (lf 12819341489) (lf 16980353243)) (node (node (lf 1433745) (lf 3277079) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 15704342545) (lf 4094042157) (lf 4094042157)) (lf 5302198343) (lf 1876069)) (node (node (lf 1677910035) (lf 3490115) (lf 1677910035) (lf 1677910035)) (node (lf 12550824083) (lf 139650460008506) (lf 12550824083) (lf 12550824083)) (lf 6241787981) (lf 1071986469458690250)) (node (node (lf 14832345243) (lf 3391851) (lf 14832345243) (lf 14832345243)) (lf 11584834534455803985946) (lf 1531274456545656852) (lf 132507192090831))) (node (node (node (lf 303109) (lf 1720444884026638398) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 1105937) (lf 30239724216359) (lf 30239724216359)) (lf 4765294659) (lf 6376087631)) (node (node (lf 1450129) (lf 3309861) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 119856968712216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142137864) (lf 130307766132901)) (node (node (lf 10330428900450345598996) (lf 3293515) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103915996995733) (lf 125358956118106) (lf 103915996995733) (lf 103915996995733)) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 6375596055) (lf 3473779) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 188022797156374) (lf 13577312605488510795824))) (node (node (node (lf 40134926082057) (lf 3293443) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145828) (lf 14630469639) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 42336097181763) (lf 14967087321)) (node (node (lf 14161207443) (lf 3244337) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 16643981352) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443753096) (lf 1612349146315407398)) (node (node (lf 50029859659795) (lf 3408215) (lf 50029859659795) (lf 50029859659795)) (node (lf 34638307581975) (lf 138554572243056) (lf 34638307581975) (lf 34638307581975)) (lf 16040730831) (lf 139104127639725)) (node (node (lf 10805829789) (lf 3441021) (lf 10805829789) (lf 10805829789)) (lf 103916399665325) (lf 1558297154291458122) (lf 1085498367919390896))) (node (node (node (lf 1286277) (lf 3293453) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 327697) (lf 129205167038635) (lf 129205167038635)) (lf 125907840311491) (lf 1859683)) (node (node (lf 99516071190675) (lf 3227961) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961229026328720) (lf 14227767350) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 129206375243971) (lf 61030076801067)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 14027432137) (lf 69826572574827)) (node (node (lf 6644129827) (lf 1089553) (lf 6644129827) (lf 6644129827)) (lf 69823216705591) (lf 999920078253801626) (lf 25233924152)))) (node (node (node (node (lf 1335429) (lf 139104127525053) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 15704342533) (lf 99517413499043) (lf 99517413499043)) (lf 12819243169) (lf 121510733455517)) (node (node (lf 1695879) (lf 3490073) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 16643981329) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 59930162274341)) (node (node (lf 3691175955) (lf 3260741) (lf 3691175955) (lf 3691175955)) (node (lf 33538661834773) (lf 128656283091016) (lf 33538661834773) (lf 33538661834773)) (lf 7315628109) (lf 1071985919098699946)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 119311307415701) (lf 140203773485263))) (node (node (node (lf 1351813) (lf 140203773386943) (lf 1351813) (lf 1351813)) (node (lf 3691372583) (lf 327687) (lf 3691372583) (lf 3691372583)) (lf 6644359235) (lf 69825364451359)) (node (node (lf 1812111379) (lf 3424553) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 136349643374616) (lf 4228259887) (lf 4228259887)) (lf 119311039013061) (lf 1062977070778040484)) (node (node (lf 119307817394325) (lf 3457359) (lf 119307817394325) (lf 119307817394325)) (node (lf 846777897163571364) (lf 138553095848026) (lf 846777897163571364) (lf 846777897163571364)) (lf 6376005711) (lf 68726792429645)) (node (node (lf 12819112095) (lf 3375481) (lf 12819112095) (lf 12819112095)) (lf 33539064504349) (lf 14564368537) (lf 132507192107217))) (node (node (node (lf 684626317392527492) (lf 3449251) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724719606218129416) (lf 15704342535) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 55531042021443) (lf 14967054497)) (node (node (lf 1220629) (lf 3391797) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (lf 58829979623499) (lf 136905372803273)) (node (node (lf 10404368998033204142098) (lf 3539287) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835849238) (lf 139654889193596) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714439) (lf 139104396091597)) (node (node (lf 10805813401) (lf 3359103) (lf 10805813401) (lf 10805813401)) (lf 139100906021021) (lf 122610379350227) (lf 24831082546))) (node (node (node (lf 1679517) (lf 3244303) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 442385) (lf 129205167022243) (lf 129205167022243)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 117110136283283) (lf 3522875) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 16107044918) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 13355938164705535279146)) (node (node (lf 4093878299) (lf 3391845) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 14698586323) (lf 7584210991)) (node (node (lf 15235063971) (lf 327685) (lf 15235063971) (lf 15235063971)) (lf 69823216672799) (lf 51133398294605) (lf 136905775456473)))) (node (node (node (node (lf 1597575) (lf 139104060407996) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 16643981317) (lf 810742502000967812) (lf 810742502000967812)) (lf 12416589985) (lf 16980353237)) (node (node (lf 927837191354318982) (lf 3244315) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 17046683665) (lf 12684992683) (lf 12684992683)) (lf 1646665) (lf 13134568224772871192612)) (node (node (lf 83573018345606) (lf 3408201) (lf 83573018345606) (lf 83573018345606)) (node (lf 11363464596172608782372) (lf 139651399532616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832738507) (lf 62129722712141)) (node (node (lf 1302559) (lf 3375473) (lf 1302559) (lf 1302559)) (lf 103916399583387) (lf 990910679573217428) (lf 1080995317913600174))) (node (node (node (lf 188423) (lf 140203706269886) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 442375) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 14967070927)) (node (node (lf 3422773267) (lf 3162411) (lf 3422773267) (lf 3422773267)) (node (lf 7449468971) (lf 442408) (lf 7449468971) (lf 7449468971)) (lf 128106595131529) (lf 7449894983)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 136354743648356) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 132507057873125)) (node (node (lf 14966579355) (lf 3473785) (lf 14966579355) (lf 14966579355)) (lf 68723570810925) (lf 16711885001) (lf 132507191877809))) (node (node (node (lf 630801) (lf 3383707) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 16643981319) (lf 58827831861283) (lf 58827831861283)) (lf 55531042086981) (lf 14832771233)) (node (node (lf 46731190509587) (lf 3522869) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695672361) (lf 125356405981236) (lf 62125695672361) (lf 62125695672361)) (lf 12175256455500821782594) (lf 136355080077512)) (node (node (lf 102814874558611) (lf 3490139) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 62127843434569) (lf 9298240007368016167116)) (node (node (lf 1335331) (lf 3473791) (lf 1335331) (lf 1335331)) (lf 16980091053) (lf 121510733439131) (lf 1859795))) (node (node (node (lf 385041) (lf 3391763) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 13422362641) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412670170696942895236) (lf 7181459523)) (node (node (lf 117110136348821) (lf 3309885) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405331) (lf 109963645616186) (lf 3691405331) (lf 3691405331)) (lf 1053962173398221003) (lf 131407546245291)) (node (node (lf 6241394717) (lf 3539301) (lf 6241394717) (lf 6241394717)) (lf 34638710399027) (lf 14698569875) (lf 7449960527)) (node (node (lf 15235113123) (lf 442373) (lf 15235113123) (lf 15235113123)) (lf 12819325087) (lf 68725718605853) (lf 136905708339416)))) (node (node (node (node (lf 873787397950718084) (lf 69826438225983) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026919682631049348) (lf 17046683653) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 104466222547104) (lf 139103053717709)) (node (node (lf 401425) (lf 3211553) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 10200989720) (lf 15906250925) (lf 15906250925)) (lf 1477224663142154308) (lf 128108474425509)) (node (node (lf 13745439023113) (lf 3539273) (lf 13745439023113) (lf 13745439023113)) (node (lf 11363464596172608667668) (lf 131955623329876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906513101) (lf 59930565189677)) (node (node (lf 2080595991) (lf 3482023) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 6375923735) (lf 62129856946257))) (node (node (node (lf 1237127) (lf 3195139) (lf 1237127) (lf 1237127)) (node (lf 31338833174537) (lf 13422362631) (lf 31338833174537) (lf 31338833174537)) (lf 15235342531) (lf 17114587295)) (node (node (lf 12013707411) (lf 3326251) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 14630469672) (lf 11879702699) (lf 11879702699)) (lf 7969930299079227113608) (lf 196819964149830)) (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 136355146301546) (lf 31339772698647) (lf 31339772698647)) (lf 100949364644900102929465414) (lf 139104127639781)) (node (node (lf 8191210140627843104918) (lf 3219847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107381) (lf 1117012018828214424) (lf 132506789224625))) (node (node (node (lf 9887797121271134814212) (lf 3178765) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 17046683655) (lf 102816082665643) (lf 102816082665643)) (lf 112713432342723) (lf 122060556402848)) (node (node (lf 46732801155093) (lf 3473719) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 138550545711156) (lf 11879702701) (lf 11879702701)) (lf 113813212455107) (lf 61030211084363)) (node (node (lf 120407194820755) (lf 3277149) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 114912858317001) (lf 9298226494919463764140)) (node (node (lf 2886000675) (lf 1089543) (lf 2886000675) (lf 2886000675)) (lf 9298010295745849426076) (lf 122610245001371) (lf 17114800375))) (node (node (node (lf 647199) (lf 3227925) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 14630469649) (lf 3020251173) (lf 3020251173)) (lf 43435608825923) (lf 15369789603)) (node (node (lf 7822230220957683957892) (lf 3309887) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 128655343566906) (lf 12550840499) (lf 12550840499)) (lf 5167996997) (lf 131407411962059)) (node (node (lf 85837127663781805736280084) (lf 3457383) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064487963) (lf 186923151433796) (lf 8523735119)) (node (node (lf 55528088969251) (lf 13422362629) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866543) (lf 12839492372788973043740) (lf 136904768684216))))))
set_option maxRecDepth 524288 in
private def p2462036 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x34f65018d3d18e934fe2c18d3d927634ee4268d3993621f9269bcca30fc9246e4cf891a9a6b26dc3f24d338e221ab2698c46f0b3934be507871b141534ae3f48c751a2731244d84d0d854201ca60bc36f0ff52fce1b787f890a3285c4288d0c92e7305c35f485186a6344c69589f710a227cc1aa89ee90a333e44f585bb020627944ee8029004a00845f98a030b0624fc42881d512e604ec69080509a5b25b43b58857139e20a2695ccf913d616ec1a987fa9a270d4c67c8d1313d534a642b89450b41349e4028d2598722702691c76b18d134863668cf49a1b343450b4d1590ae25e43614d0d9a2a34344f94d1f8f0a2f3a686c027004a27dc4f782eb0636233c42688ad1a19347642688cf17f5346e4e288ac9a3327444b64d0d804e008c6864d17981a16824a4c9b51291345667c89eb06de009c0118d15197e2fcc4fb8a0318ea24ec42688ad1a1a27ba68accf90b7627aa689c5bb0ffd34465ce85a09a1f27444a24d0d8456092a5f9c7d513ca008407a8bf306620a841994d0b97ea25b2684c6c919e9341e04183f111fb21c44ca88fc91e726fc4794d058ce2340e24486be9a0319ec3ee4c57804e00941758c56998714bc6614963937a258a67fc2ff077e0cba43ac083109621d267ec3b1070933ee4bc89d1122933e608689f699ef1f643844cf599c6282a679c2eb063533c60b183a899df1d2c03948b587aa205242ac855116922be4da88ae99db30e44b64ceb8efe2082674cc5317dd339e46c88571156092a672c711100d338e01480271855338623786ac99bf1d2c3e54cdd8e9e32ca66dcb5911a1305e60b898099b32d6449e4cd78ed6335633486be99a71224668c6690d85333e63a8a02999b19a43b586c09997208c5b7cb6f139d332665e888a998f0b2c04b4b97972e273a662c85313721fa2661c5311041330647883bc997f0db43fd4cbd938a233a65dc6251973316c4104cb7922e32d64e2896e99671d440394cb1937232be4b5888e995b302c4114cab8d9e1fda654c7750d8d329e30a8ca588d6164a651c84f1365224e4de889299431dac4114c9f909e26cc3f34c9d8756205264dc2ff074521b6041814f10da22564df889499331c945f64c9790ae273c64ac76b1041324e2d0853b104132463b88820991f215c4e78824991b273c42b89970f49322e3c585650f8d32264db8bb50d81321e2388072916321444584c858f9e23344e889a0990713bc2f54c818eaa01ca63fc61f102131f63f5880918f726c463cc9c5138531de42689c3101131d601480250b0531ce5b988cc98e30fe45b34c6f909a25ea60ccc19049531b661188d898c715bc6314c6b98020c5a634c857139e208a633c4f10bd5319630e807298c7180c2f248d790aa235a630c93b109a317e4d887e898bb0f5c0394c5b98761fa262cc027004a315e3f589b1138a233c18d4c5590a62502629c58318a325cc4cf893e989f160c18d8941189b25ac46a4c4b922e31264e2893a988f30e448a4c45974e234a621c77f104531063a48812987f1dac3f68c3d904630ee4d78c3993a2273a61bc725141530d635f8c3397ea26ba618cbbf0fd530be4d989b5133530b624386be985719a434a4c299236267c4db48a9935a22a2613c38311d3215c4744c2585d21f3a611c857184326bc3f54c1f85da307601380250635306645888511831306e365846f098d30664db87ea982f128c60ac8531239304e39f8812982316c43fb4c0f891a168429e86be981b2524605c9b513a930261b687f8980f19c43e74c058c4e12342d04c038bda171a600c7eb177b2ef44674bff87aa108a5fec3d510252fee17683b1062d2fe633987ce97ef0bac1aa822b06361b0c4668bf593a225e25f9c7d50fa6165c2cc833103262fc6290807297df115434a4bed8cd21a4a5f5c7df17d316ec3fd4be781de165a5f2c4710b1e0cd41e98be387a201ca5e2c51717892f861558258921310a427f84d708b624844de890897bf1ac435785230e9a01ca5eec6b10d5e148c2394bd18a9e2f425edc26f0e1d2f6633587130dd92f5e49d896f0b061a5406781fb06692f56335871b0dd52f4e4e0898593a226125e8c2cf012d2f3e3ef8830979b19ac3794bcb8a320a640394bc984d20ea25e3c5190bd12f1628c881097871f6c1ca85e497831e2c4184bbf92de2ef64e289b0977704440878b6097730d243608bb791be2ed64cf897e9767033c2c04bb1862e2ebe0fd86b2975b0e8c0de85e49757058c2f24ba98d222e9e4288972974b04341a54ba384560d225d0c0df173f168c2c08b9d972e25125cdc3a30faa20ca5ccc84d119e0c62420c84101b220fc0054b9790ae24e25cac2170d652dee005820916f52e4e308807297230f3c3a24b8f8e121c3c152851900e52e3616581f8971721b45c4c05f10c321044304b878eca1b025c2c83d01b22e0e41d800a97031a04278870c96ff03845bec00b16f7017c41d89bd10bd2de64de883a96ef1fac1a48b75935e2dce4e888d896d72dac4354b71928a2dbe42b8b6d935e1f925b5c9bd12611d163a3874500e52da627786410bc52d9e17f83bf07452d961f3882296c7123c275844296c308b41178b5f8016020c41f89bf10d92d76436808296b720145acc84f138d2d5e3e787e7134227444d74b55887210dc3834b5381ea16625a8c02d017a060c0b2808500e5) (ReplayFast.packedGroup 6 0x2e7e1038c2a90a729f42f68625173e29b4081885317422992429ca6d020602940518085145229c408d82eb017604f41a98a691bb62384429894d0b452e7e05280a3010a28a45cf8e35152204641b7813c9c6b040c05280a3010a28a42d1894510ae26bc08c8dbb027938ce1b387ea973f040c0678b9e9c63343c4d74e2f98c21602716c0cf01be0cc45364e2b821a168a714c5a3198b33144a64e279272043442b89450b45386670c83189c4b02a405387850e721f1a711c4550afd38862f686609c3f17b42f88a811c3b18e43304e1b83de1f72639cc730695386668788cc9c2f2a34709c7671041381633587131c091a5e3b188308b1b2a2441e858d14ca16bc53e80cf0cd616e453c845519d11636067883d0b1a384c34b8a909c2b1d8c681485f80be135c490885e9c272a243358e119a861a4a707c7ed177e1a4a706c607102938163b38e051041382e3f489af10ae273c704c7751041381e335869297af13d42f5458d8b1a1c44544871b10262a522c6ca8917ae1c6c54a83d50b1a2a441d580cf107a29b41b28d7b98020c7a5ebc58d15220eac067883d151219ac5eb8a6d06ca35ec18f4bd787562a24335869312e2213c4e38bd69bfb36ac22a8c528b1b0eac08e8687151202a4053806113d237f470387110e262a343e588110fde163408080fb064e006400d80c10d0b1a143ee4e07819e1a5e41e8a890cd61a5a702c9cf10ae380e4b686929c0311e424a84c09bff1dd435f4dfd907a2a243358a950e3637844e3884f12e21a4a34bc5b70b5a29e453e845518a61a5a6fdccd91015378e1798ba29a772d646f0483d9a762a4441e836d14d2081c536483d94d2081c5368687014e0294032806308460f5454a875f1079375e0868a64907b29a441e884d133225ec544866b0152029c6eb8a8d0f8e1d8c3608dd9845629c26ebc71b14d219ac3b286c1046f08dc3d24b5996b225c269dcd3b1079364e1f083e7083e30961e28a74911f1dd4360483d951219ac4d18a69040e29b441e83bf1bae29c241eca691bb2081c536883d06d6299241eca69040e29b44d181fb151219ac41e8c25066920f66c98a9114d237641a987eb1372214c447883d019e378c6fcc10d14e137de22986909beb112c24084a29bc70d4c09480470b5629e26ecc83d1b262a44534820714da07ec6ec8a6506ce1fac4d789b910ae214c46c888f1bc60cbc19b82e9019e29c4086834d047604a26f9c3d514d9378e1d58a69040e29b44e18bd787aa2f5a6ecc0a50146021451480f5066604cc181811a97af378c544483d94d2081c53681ff040a270c4d1896f127607ec544866b184a20f46fa832e907b2a2449d89a3138629a410281ff040e29b44b78a7d1b9619ac61281fb144a279404c808900ca01844f48df3152a37645328df90bda37dc19a8bd701f6113c00d80ab018202f400584f5107620f442f805f0be617a45404df99b9615fc2c0844f1bb937de54481fb127625bc4e18a69040a07fc1038a6d0cd6268c6128df59be60f5454a4df394fa372c3358a2513ca026403089e90e361a446d5844f14f216e45328ddd0b0217ec02f885f107a20ec00580ab01f60cd41d58de09bb304c419a8dd914e137c6222859a9bdf1c4440c4de987aa0cd26f3c22b0d852dd63f58b750695372e335871d08ae1a426c9ca69040e29b44d1896f127607ec6e58d931512379c6f48a7c9bdb04ac6f5c8d913a222226f4ca890cd61a44388871b152a20442c68c250665379e3358c250b06033c1994d93951219ac3fa86910152029c38887131b25379624485a49bc72a546f0c71b100d372e6e58ddf8b6e29e26eeca2513ca026406980dd16f9376e115834c9bb30f2c6ebca751bab0bcc3e74dd390222a526e8c66b1b9f1c4c348449b8b4a126c094483f937e20fa5c5cb8b010522fe08685a4909722fc26b884b12513736086834c9b9711542d68a7c9b930d645384dc790ae25e46814dc581b60c626e1c0df0b05370624486c29b7f1c445f64dbd90be017a6ddc3530fd536e631286609b6f0eac6dacd81101136ce63d87e89b631fa438a8b5b96b626ca6d7c7e5152136b606f85809b5711543484da99a861a426d3c3650fd136964118da387c20e825c1c83d170536861f083ab083d367e3f28d9d935e366e42b89451b3312242d04d978e3620126cacb5b1279363e3f280df1b1e26e26c9c7cb151936464e58d8f98aa16026c6c0df0631362e335871b1b1311546c3c69116b625c26c2c7151b0720146c0cd3b138535fe22a869118a215fa6bec25304ae17242e38143029613542678b7c9af731143494921937a24826bcc4370a2a11e26bbc56f0bc931fe6ba8c5d0e9e31fa6bac8151026188466e4d739012270442b89cf16c935c618d831d1adf0d4c1d5842299bf15a466f4c5d87b231726b6c51f0a361ab26b4cd691ad7186c3a988109ad332046b24d6783a6187432f4d659022204c30e8c5c9ac720c441a83fd17a1358629280730c3a1d7a6afc52108e5357629084789ab335543a987551ab1356e6aa87510e9e35665c980731aaf0f6440a4d559022204c1eb8b929aa70d846a8c04702592e4e3098b929a9f202c6a6c9c11a97215c4d087ce9a93075409d4d478b72198a6a2c3d50661346e3eb8598919f346c4674cb3831a14946594d43977e1f9262bc35918ad35063e582c50f81)) (q (ReplayFast.packedGroup 6 0x337278bc7cf1c8a168278ac02d0062166a4c8c9bd13213c4e041811310e22654443496f938a25ba788c2ed062d314662886949e1f3b8c2d04f0d976e0d2249dce4912753c2e1d889c710153c263ef87f69e0f365c5444f058e222012780c60311b1215e334885692772364301893a92ff1fd4211493b952a213405480a50bda29f433185bb0b6e299453c84891e022a344bf8f050d7e19cc33a893b138a251c7814d9181be364249dc93b138615fc2c0880508a21cb46ee4f058ec61dac5e78a9892ff25fc4cf894b1e0737e42d24f0189123c0454280a9014e1b243e587c90e221cdc3b18a890ce23c0c4e2897b0d7d3c0e49d89c3130e268c2bf858110161bb43e78451089207941408ddc9e0311542bf893b138a245c251804714d125164e889450b493bfe39284551dfb201466c857e927b26d449e4efb8b3e1292724c60711b125c64da8970911b26d4446491d9c92247276bc7251dad3aae4e38919936a24624d9c0a9014e02944d889b3138a26d44e189d5100a202438883ab0f8e1d8c7554ef98ce21dd472e4ef7866a29b2471c90311c53bd64ea88229de719ec3564ef18e0a0ea2777c0c902c93bb633487251b553bae3b187089dd31064773c3e110453b9635f876515113b8e5da894a9847308c4bc4ee19876208276fc3090fb9364e6c98a709dbb1dd45444d93814e02946c94c0b8f9e208460589a49db717b476cc7251b053b5e40289c7136a25f466b4ed58ec6208a768c2ff1a01348e69189c091b3213405488d91da13b4e0548ed1814a198a767c47d0b413b364eb87a9133b267c4ce4d138fca344c2bf4ecb86061f72764c6cb19c131363a480a9014e1b243e549419282313418c4eab9d56208a763c8310ec63b162448cd49d871c4c7034ea58ed61224745cd17104138de725834a91b32364548806500c216b431185b714f216ec5328a7d150217b471b8a990c523a2c5ffcbff14d93a2e06f8e389c6f236454885bb14ca019403085ad0c4629f442685ed0fbe20d41f08a7117fe29b41ab8e3697ff029c052836d17fd15e600c801d0af138de08680df05d616041a58c3596e624e246cc84d00c201942f68e37186a29f431188d914e1393636587ca91b32a043148a990c56189c72687e9136226dc4d789c5133e274449d897f11b225142c0857f1c9a3a941f088370ec63a2c2cf8ebf868e1b12745ca25013227942d28489091629e42dc8a6501a62d847454ea5944a02644f28ea50b4a0d3c1a5848b05ee2d82752ca25013227942cf810d14ca16e453c844917761b0c3e6834897f31fac4d889af138a27444d188d917f236161a58bbb069121be4378082986b2a0471b8629153217b42c585ab0c2e2a5453c80a9014e361461a8ea49b0b2a346c287e5151226c44e289c3100a1c443928a850cf63afc3564ec1821a379275fc7e30db130d63b18e9d091230d43f24e3780c2019471b8e4d0c4616bc71f8a649c9b37247268a6c9c6f1fa44d789d1128a168472085b91c6d39067208a649d7b36743f54ebb89123ae62d0894b133e25fc35f4eb79c7e1fb275ac7630f8d3ace3ba8e6a9d5f1c544024ea98036058c5eb4e9797a61bb274ac4610da1375e3ed84f117020e7c2f548578e4a1a42429c8050e4a2a12426ce95109a2a4453887df1d2e2a5442985ed1d5e0f841fc8a7505e6215c753880914da0eac1b68ea890af270442b88d91bae3ac62d687fa9baf0d4c1b88dd706953abe4268a9114e2029c0528421083e0d4c1b6837114da29a453282eb021a3abc4e0885711b2376a757c3ab1d2e2a54756c5ed10112136538884d14ca1f944d78857128a18947154eab87c2107a754c0a7014a108a426c84d10a6029405180f506d6191c09e484d94da3a542f68e97152a1f944d8884d13863a9c53a83f9014e029471d841e9d4f0ec44044ea58f8e1f943888b5a9d4704346ed4ea195123a7e3c287c69d3b1e1474dc67115113a66365866915093a5e30b885296f3002c5bc889c9d2b214c04480850c061912749c7e70e4a2d6a748ce550d893a3e3348de69d1b2fd44e04e8b869a1f343604e898f46273e4e7899793a2265a743c0f502793a1669288089d072014740cd25104139fe5ad87e69cfb325c4e04e7b8ed639aa4b7c96f17d939e63b286710d7d2f6e3418bda9cef1c444094e7587c220ca738c0cf1ce139ce07783349ce311142cc4e6f840e2fb268ccd1911b139b638083a89cd72dbc4104e6996de384a733c7631041213e4be884f13aa2082732c7990e0d398e38886909cc32fd449c4e5f81be0c6a72ec22b0d81396e11587cf0d8231be63789a29cb30d2472bc9d511bb26d446e4e5593aa394e4da897c9ca3081c18b8c4517dd393e62a857e9c9b029c052835317fd392e4a68e4992d62382723cdd50692268c4e288da9c8b251c4e289a29c87122422a8e3d8b422e765ce857e9c0302a40518089145201944f48e0090a7191c4294e37891229e2429ca7d1c6e2a4442986250bda38f453287e51c8338d44d74e3f86be29c271ec0a5014604ec09a8353019e38ba71bca7d0146214c0528e37027629943fd86250bda022404287d50fbe29c43228e2b0c0e251454a8857127227042c08e2d1c770eac4044e3794fa18942f68e3706e2299271cc4891a2334442c04e3786da29b406f8581127238d642b89451c5629c25d0c207063d) (ReplayFast.packedGroup 6 0x28744d2499f9432267a4caca21132925ae508896a92cf28044b3495b93ea256a4abc9ed12ad254e506895292a327c44a8494d93fa253249aca091269025e4f48096925f27a4497492d93ce24b201ec02b007900ce4ef80329203008448041f3805e07ca028c02b00a1013e015804e8097026c025404981360122026c09b0099012e01a804a809300d4024404d806a013204bc9e1012d005e00b8096802b005404b40138026025a00fca55003d26a6522801e934f28e400f49a594ba007a4cfca59003d2656530801e92d7294400f49679482007a4adca35003d255e516801e92a7293400f49519462007a4a6ca3d003d24d6524801e925f28a400f492d944e007a046c08d003d022e045801e8087010c00f40418082007a01ec03d003d00ce019801e9203277400f408f811e007a01fc03f003d017e480805e80172404005408392ce020a423c967108d24ae4b38934924f259c4934865932a2192424c995109121164ca8844921f26544874843935a210a473c9ad11cd22964d688a490ff26b443f485d935a2172491c9bf12b5241e4df8922917326fc45c487d937e21f247cc9bd11f122de4de88b6910726f4441487b936a21ea219c9c5086502e64e280b8920b27144a948eb938a23aa43bc9d110ed240e4e889508523240c1484871920621c2477c90311dd2246481889090e725ac439417f92d605fa434c96b10d1232e4b58956918325ac4a6453f933e14fa288c99f0a211f3e4d587ce913726a43e7487b934a1f3a43cc9a70f9d14fe497853e90ef24b429f451192561442219c905086521ce483843285fb232c17e429191820a420bfc89b02fd02e643b80b890e321ec05c486990f202e2041c87301052196438808280bf21a402f486390c6017a424c86500bd002e424800a908f211c0054845908a002a421c84300153f063358f2697cb00c45f248fd8ed623f278dc6691e352eee01b8bba96c300e45b04cb3814a32ca754c5771d51358e0218d629077009c41d4c338cd230ca7d0c67b1f413efe3b28d04995319c465442db813e0b6a16ec09f05b9070e04e81c281cb009407242d9813e0b62105c02704150836013820c822700dc0894231807208c222dc02908b52426014890888b300a422c455b8142156a025c0230095012601180488abb02842ae404d80460132071c02501c507ce14a81f29abf0db467f4d5d8062357a5f0c0311ab9125602184948923010c24844938086124a23bc03108ed014601e80508adb02a42b640f9805a03e207ec02d01f903ee01680fa81ff00b407f42e7814e0b9a027c03d009d09f613e8be097a3010c5e84115807e045208cc03f0231045e01f8116846b010411a411b807e046a239c03108e504060168100843f00bc10f4233808208ca23cc03108f111d6018847488f700c423d4219805e086210dc02f0435085e0178216843b00b410e4f1d8a2a3c726bcc0311af120ee33486730cea002c106883b137a228a7dec4ef0bc53eee277870c9f730f846654fb7878a38327dac6610cb607542df4c07939e208a4d1c9c51346301a7d9c4ef0e0d3ec63e185470f953ebe14f84229f5b13bc2a94fab86ae2e924c5c99f1315270e4e187e891a326d44684fa98c522c624c3c9c5130d3e9e0c0841c9f4b1f7c4194fa384be0b427d0c7410e0e145435649c3938626c27cfc1b707453e762b486609967204c65988149f371c442b487c69f331cec39e80729f2f1d144094f9584ce0e827c9c17b101121ae43580829f231dac3d44f8f853209ca22ec4a5094e109c22e4f8d877220227c5c2bd05760d227c4c0db07720c627c3c17b0631219e02f896710cd3e1631485a09f071c544034f818cb21f2a7bfc7c30a3e1f227bec2eb021a0d5c1a68e4b0b4d3dee6928eae9ef31dac58f4f7783a6107a7bac669163520fe41f800a9223259c4884f738bda178a7b8c2d910c3017c43088c499ef33dc1d0490d935a24327b7c2af055a0d22485c9bf12153db61e288129ed716f43ff421d817a060c07f41f383d608720f8c1f303e20e827b4c7d90cf619fc7b3c27307413d960868aa4938727144e188069ec70a541d04f61845a19d436048fd8eda1dbc04188fd07e52dae5b580829ebf09bc1d04f5d85fe0e827adc4630d59265e23e89969eb307340b081be932f155425f4979932e25e27abc67116393d562b587c89ea71e944038c7913313d4623686ac9e9f0ea41d08185171d33be2cf834c8eb31d3467747578eae01c43ac4f4d8d261a6433684589e970bcc1f383849e9301bc036875a9e8f15bc30688151aee3d162f182a5030a2f140394f4389121f9471885a69e830fbc744c633104932b67448b6492fb32b44be4f3f859209ca79ec6210c3e01ca632c61b18c93cee29685a09e731c543d14c338fce30cc3614f3786660cbc0c780fa97bb2f7479ac0310d6135fe3348d7e9e6727144d187ce977319c45dc4dd584562ee24d0c9d1134237524b9c04712e532de65b84a29e6308ac78686be998f01046634f2f8f1a0ffc4194f2d805a00c42cc4f2b8d921ad2794c2ed05d62b8a793c45517532ea43e74f25878a205278fc2071e3e39ba791ca59012d11062f285e7088213d2790c1850bd139166ea8e451c5531be24487cf18de1afa435c9bd10d52ea65d489a69e3f311418b4f1d886e13d278dc6bf1a161a4278cc02d031e))) (q (q (ReplayFast.packedGroup 6 0x300485146e785da271c4e088d110f623a41c2838303ce1b9c12d80590406053c06c831ca2370bb41d89121188627544e988d118f223ac86290851d4e0e142fc911b112636f2890c2ed07622194435889922423a9c40385f90bf636f4613d0850506309c466512185da271c4e088d111d2446c1c2511f8dce096a88ec0e10639446e17690c50632446606c814ea22f03842c0511581b21602889cccd22232ed443c510f890a345a886c6691ca1324e3188c92a21714ec2d04d178c62345c67551099b023a9a883c36305da0ec44d889af18f232f44758ea7100e428c78890c50632143c0fe80d91b7a218c4218d4b112622dc33b814f220b096c1c4444d90d611345ae4f478c1a204440a856f1e8d440e3358ad8a2032b643b38adaa1ff1dac56d50fd902a204c3aa8b92889b36f4226883ea1f719bc336883ea1f316042858582a1bb14f43198d4b0cde19b486e50f7888a1ac287ac67b0d5d41ce3b5822b20e6208a817c3eb205d43ce4a0858084773ccc48b897b094a08ec3614e039a96380a878cb6f104943be3348beea1db11542c150eb90ba012a874c09b013e093a873c2b10576091a872c9df144a356452550e393ce02646ac8a82a1c310ac79950dd908a210c44c886f029e437286fca191522356459b50dd856e0e2a86dc0d91c5d1136226857ea1b315fc33384450d65435e864825aa1ab115434c50d3941a1cfc3a48a110ece2852868c371153d433e3098d56a19b41dc4fc50cb95d627e46ac50c98cee21ea863c68304ca1c22862c2ed075e038418c4041802e004c02050c38cea3cca860c7370db142fe37685030de542f644a88b904b60e24057814ea17719ec3a186b2a173011c25350b78cd61c743765095840e19a473787812129385e39f87491c2e2a2285ac20718023c42858c2070d313d1e7a283d918ba2f1429185e92162166a436c2b710d93d1640a88111e8a17926b2d0310c22184c6b24f218c1a205440882a50ade3c547a38f210e7e1d4c0398185031e17a42cd90b38a923c72854d0a907093c86306881510220a942b78f151e8e3c840c78073178a17a4858c0bd1fd13c86152856f0c1a3c542cb859b0b62148c23a8073086e3c82857c673215b19d45af504f8fd226c44d78c49120a30e42bf85c90b8e2094410814909fe14dc82750ab8ece2d92854c8ef13b5429e2228582a14b0b4c3d450a386c642161769084a1431dac5b2509f86c2037c84ed0490635426e3ba8822a1330f9c6f15097840e19a47378ceb212b1a545ae850d17111cd639a805f131d424e8208b2898771f9c61d8fdca123081c738ccb5197a1a54738831aa11f1f9c84589b0a11b19dc799508b85da268a844c229044a2d7a843c6b10d5a0a8c10b5085875a080c18b508389b242064908dbca0ff34a44d7507d8f82155424f507b981a208283ccaf320ef3f741f3835520eb08ac839ce57202541c63388ebaa0df1b24357506d87ce2e8a835c3710ffd41a61f3834aa0cf2b0c605c6710eea302a832c9d31041418e2378b16a0c34134596505f8ae211a4221505d8d6e168282dcf331a7141663388b32a0af0b543d450558eea2cca829c3af20a30fac827c3e9171541361b187e6a09728645489041167d218643082daa09340ec466504782962df2822c5b5206d410e43f8862a08340c4310861f1acb1d146b2503f9502005c0098015126940f622d800b122540ee3348d4aa0730bb4799503786e21fea81ac7df106940ce38f89aaa063204440a83d90e8940be1f48f12a05b3f74815cf3313a540a63888810a04f251c6cc50258bda2042811c4570afd40864218924a03b40743f4501f8fca40764d8901b8cd23cca80cc9d51946405e3f39015a02a0d741b18acca02b2ad41ac8ab6a0270bcc1a4501184c21c2a807c5450a9a1312806c26f1e9d402e07b83d30661402608685a6a00f401c55b8367153d401e1af835d153540163e98591086e17a2801caed0e362baa800c367008e093a7ffc75900e611c43594ffd85920b340fc4ffb84de3e643844ff99f321c1a7fbc0950a921c3c4de82709feb06ec08c4ff38a9a1252447c671111d3f9e7f38ff196861c6c59d4fef9fba2bbc7098aec9fdb2d0c5a48feb8eca1baa7f4c1b702c93f9e5a18fdf16753f962c68a849fc719a438d86909fc325ac4a98fdf8cd61a427e2cfc5167a1c6c59a4f35805e3cd27eec3e710493a3e59d8acb1d1e2bd27edc0910f313f66017802d06653f5e3418fd586021f727e9c5710d021f727e8ce4b06993f3e23584be9f9b118425f4fcb8376046a7e4c3010fba07bc1974fc786620cdc180821880a3028c0284fc58e2a1c945994fc394322a440394b518ade19ec23484f10b361c1c4de85e90e822d42530c00d001e0c2251ecac716062b7451e8b3694bb2bac50e8acc94b32a9c0868ae894ab16640c8859294a30c0c2b987dc949b0b9c14f8a4985261c22522c0f5026d290621b8465145927a600c830313d128f61d88725143a28e666d8806946b01bc0b24a31805e00b419b4a2d8e0e26f43b04a298e12289e35989b583d626d250ec20717f527a607789e186660cc4150821893bb15bc27884e90ba211d42c949d189e2110a4e2c5b1137f1b343fe49bd8e0e0a6438749b5852a085a4d6cb550cf611c42798706935708145f6401f942a007a4d4ca051351269e4fc89a6934b) (ReplayFast.packedGroup 6 0x343c4db88b1196a189424b8629230a3ccc4878207241e19b433790e92422487e01d80370b49243e1b187e713620bb47998cbd218a18a4624890f21c60c548728a46862b0d8c3f389b1197a428c1768c1d135e30e44db899d23160c5490ec7671045438e8718a7e862b18a4318863306c61f9c4d88cbd21460bb460e89af187226dc458899d11d631248c588230ee60c5290dc86b12bf2164025490f81be36b42c1842b0a16116c300890f12bd46161b187e7136232f417683752436461458c8b1b0c0e327485a51858b56185c8c2865b14122a042b38c5d1029486e90d8a7d140a356458c521b8b5646146b38a09150235a290ccb4523562d1a90bc24f04960ab416d52139ace28545468d68a3570d8c50a8a8d1516284c52982ed06ea18a459586071e8e356458f8b35040e42d482683ab1362205c65a8cbd1e661c44336866f2162115c90846b78d6e484c8f491aaa42732544e991eb05da2a4450c8f33242648346058b3ea42b156c02f89368e3317342e3814b028617bc5be4291875a080c16b82530e320a42909c669166d447617683af223948461769085218a0c6c5c2cb851b79483e22b8727216147ae1b191eaa41b304c905c3d91ad11ade5a286b724130d8c62f5207839a107a35bc2ed209a26bc6878c391042168435b8f32a40b17bc2bf520386c62d1c8c78c3ea32316bc2b786030bc6197427784e90ad943ae661853909493bee6e28047210a18cc31890eb10461dcc4328b5d114246fc0e185591df604aa875c81f20a215643d1850d21710c5643790eb062946162d59190a1f3077c12d431596ba22e444a90a306c60bb4862886d1a962e2487c82ed062a0364125814f03c646128c7c3e715e5462e3188cbd18920bb4862918b222a463a900c5ab23ff180c2b7912e9d9b1dcc16a8ecca3fb0ed440451fb8e5a47e616b87aaa3ef0ecc8fac72d100d08de6668725046e2fb2158c2b1057609328f9c28d100d0a2616d82890766201a766cecd104547c608985a2a3df0f9c61f51ed8cea089436051eb8fd247a664b89aea3cf10dc8f2c51508e93d364858b89040a3d3268dc5b10d9a11bc68d86b0a3c705ac24f51e1977a41328efcb83234f12042d04df18ade18346f891a6a3bb243422c51db913222f433d8b810e1a13a48e681fb063a03640a7887b00fa44f60f3913ca3b303842289050a3af17e42fd91c720a147563189050937f16f44df515990ce22f41d882ed22b1474e1d888cd11ae30e44e688211d4e201c3b885f90bf61cb482844d187d20fac8bb90510e2e42f223fc3e907d60ec41768361237e3e245fd831922ee454443181fd01a2155c421847f09a1461e5ae8767230d474628a85e8a39f31e446d46e785da27044748383056e020c43288bd11321b9a8e6c6af0d661b342394cdb99b63a9a6c6c3611b19470e66d8318a2b32fec8ac91c2a39711bc2cc513f800e02bc89f825aa39309043d451c785ae1cb43d251c5804a009c18e4173813e1ea20b5cd0f1229016602c82ed02e605ac18e91c3871207f412d51c1a1422bca8dfc3611b8a42145c451bd88fa110a8ddcfe90bd144fe17683ad227d46e62d8912ea36f46646bb519da33a178a8dac7370d5946ce41f9176a3631acc8d7c9b50e1913465c48dbd16ba2e0c3b884d10a7d46b659f866b166d46ae8268b4a8e2f156438b87a2a3531a0c3ee51a786c642d485883ab1bdd46962e485010b99468e26c85cca3431dd45a0519f808e128a8cec1b70bd145ce0239172a337041c41f8f33085e16828ccc183017a03e28cbc1830b354656115824ca32741b457451918ade183478a85930b2e35dc2f180cf030602f40b284370a2a0c640498085075613d43a28818a31b0bb48c6486d85da0c641c2838301b2068c436518ba2ee462c2838b88a31f0fa41f58c49218611328c6c3af1f0d462e40f91770f46143c5c4518996ba461e45c825aa30b096c1c551838fce26bc5b98de2a30307f418d4dc585da0ebc6e2517f87120944384517d86c61fa45de90c4a2470d8c891517b976a1b128bcc3b3100e0a0c1c150578ee6415a8bbc3eb07d22d728bac2f306b62e928b9ccc30a761292834c2f320d145c60768194a2df0f9c5bbc22b16ed45b65368013002e00544ad516b840a1cc45f6502f8a7640ba266c4cd0b8d45a63398842a2cf26c44d788eb18720e142e28824a2cb23ac8ab419f9a4a2092059c19f0166053a8b1cdb31d4d458624484a4a2bf08ac362515d85720abc126515b834a066c0955159834244928abc0af07123ccc15a913ca2ab0bb41d88ea7100e143c613915102e205ec1c2831911a223b28a9c2ed07623a9c403850f119e45440bb817b1f12332409651518bfa21244af48cf8406421414488cf049d453e0bd914d98020c628a5c50f0bfa2584891805ea29300544a85147802a267a639c851183a31cc4fb514598ae27da613c2ed184d450e33d86b2a2831dd459f513f84060c725a8cb210ade2a4450c8b37227219ec5a880f301d2164c384899f08e20994039513d8dca096a67cc025004633e4094513b83be0e2289ccb210ade165a89bc0ad0b4544d604d80a10fd226c44db8cbd12360c64067859b088a11bc899c4a714ed44c646a8caf025144be2378592a25b3c44842912b83fa2df2894c0b30b45449e2348592a24b0bb48428319109202bc44c814ea247)) (q (ReplayFast.packedGroup 6 0x419a11dc29104760c5283ac5410ad92a063398f32847708ec5408b46a0e712a421a84749ca32d748bb8ecc9be348845ae4d558ade180c2cb4a8195e60f9c1aa90728477394411d90750b6e16b42dd862505da18cc3188629150237c41b08aa913da2a9c10388171aaa2aac6df866b21b937c68718767219a234c46688d5174e26744588c3918aa32bc76181731be232045548b1b161a2d7406f8dad0e2e248c6a981770c0143361768c1d244e27544b888af1d8637c48748aa916364334586522785da30743b38c811046489c1038ec31e2248ae4b68379130a2f62913ca4b15062aa458d8b0d16ba46fc866899b0e2d438e872922711aa31548718aab13da205a871d0e3102e28148658a00a1c72c7458790cb81be43b211dd0750b76432c1b0823aa19729944f686291ab22a9a11dd0750b6e16b42dd86250c6218a454086e90ece432c4bd8bb5197a275c11d8822a197432c6ac8d051401432e6828b0a84771a1c87186e905da08ec3038d59102a27b450283ab1b1908ee1768c1d210a2a9c5858b19148e371406f86710912414418d8559047541d617690cb24560d5417690cb24560f9c83a82ed21964284915ced313f22bac40b8aed245319ac86e8ec2a44f4394909820707563c42910d0fb1a95484e9098e0d1651484e40b88150c0e2822872ca0d102e2cca865ced30d0e43941aa86292195439687289d513a6237484c918b21162bb2872d18b0c4a359c76990e50ece2d944fc8d68a1cb428457650cba1962ba2728c2ed151a285440b8b3d21ca16ec2d685b7155a2c7c58883610c522cac3038d59102a2cd41d5866b1ca1439650a8a8d102e2cf41768aef07ce439459a866b241b1dd48158822a1cb189490950cd808e037c1b082ed127a2234468887b0b0604a418d8dc5210a114421581072255427e30e8814a127197c33285450ad941e64a48d98862b0a4418a9079241a427c7f789d512e2427c87290931d87081c761509fa19a0bb491389d511a2427c9108816a13f23441768a01141a081c84f85bb0b5a27b450283611cbd427e10389e713be00844688971242227e49078bef06aa427a913c8251fba364c4fc8816a44b0d8406f8c4f88aa313a906d20d1929488649d8ed30b7616b45328a7d193a3632906c9d51292462c86682ed1816480e6cc8b0ea31746ac39f893b102143362db8ed3203e424c10390cd102e325433489d512e21a4c38990e5a0ee2bb2849d07715d5407e2db8ed30d9a1fdc3e88f351ad218746ab4315968e28545468817167a0bb4605429185222b245628ac7062a28bc4f889ef14d2299c56482ed06ea18cc3188629157e35647a38ac1157a1f944d889af189232f47998c3919022d7449190fb01b244542c184570d1a44743004817a062187491046b79ba233b4709431593e229a4176901f1582483483342918d6e205c148920316950a46176837505220c5484950df86f2208a86ecba710f1424e5488a190c4a18a4596860721be3d1c7da855520622cfc3b3866b0e2621e4702c99d0f4537c601a8039149637be103824a82e702840b94c8187d22e163b988228ea71d4c640431586c61f9c4d88cbd21460bb460e89af187226dc458899d196a18941ba86310c522a045c290e91be20c546f7876710461c5c7028f4721264394829c4551ba138161b18b27148e414c85a4df186c61f9c4db88b121d218a44d88cbd21460bb460e89af187226744758cb5005a277c5068a09040e42d46f8831b075e28148c580d921ba208a6f7c3630fce26dc4588b8521d218943148a8106ea0c547028deea1d343a41038a829bdf0d8c3f389b1197a428c4d78c39136e26746248cb50ed6208c8498def21cb32f41768c1d1496462a849c3630fce26bc61c8b6515cd37be85a84551c460eac85885ed1bdd38167a39092862b18a41b187e7136232f41768375147e29dc5858b0d1e8e081c584831b01be0c525c2c6250c522a041b182ed0fce26c465e8c1d137232bc4d78c39136e246c4ce868721c61ba43b38b850c0e43946ac881114021c443d18efb0aaa27b40ea8660970b0d8c3f389af187218a43128a810dd21d9c411868721c618c44d88cbd21460bb460e89b9195e26dc48d899d1616291c38b90511df645f45538b1903aa16bc30b865e950302940548a810c0e1982374d1ab165228446ac41998332070a29fc1890cc90a468f58b1305222cdc1038e0523d62c4c1488b37040e2a3c52b8a1705da412c5908455192a27544b8893d11a221ec90790b10b064474336866f0e522e12148ca8f14ae2a4450c8a1705da48346ac8b3f165a384c3b389d513a6275c4ed887b11d62414846899d052219e438b853f244a41446de8b8302961ba41c5522585da0ebc0a183890dd31ba42e6453f8aae1214269853ea433114424f51aba41a19ec39f802f00621aca769d1ab1da548460168031140a185c2ce51ab814a02a44268664902f2d145a391ab102d427e336866f2421243e238856c902f2d141b187e7135e343c6cc8b108d6f0bb41ba86b72432243c5a58a91143218943148b2d0c0e3d1c86f8b21040e205c2dc909f155d205e1038a911432359c32f865b03aa159c5578c5d06c2037c40b831b0e8a233459f92238cd6352a487c3630fce26bc61c890f238148868188f9707ae31928c2c6171029243e1b182ed0fce26c465e8c1d135e) (q (ReplayFast.packedGroup 6 0x295c50b83b105da2cb489089c71382234451e83191642033c6aa51219d9a4414854ca8f14ae285c1d88ea7100e455439585fb147a23343198f3987620bb488d91252152320251ec3b105da23a461c83851902310c0d1912090833b348828a3d2296271c46886291d9a44141b08aaf2296270447489c9133a271c0ea881f151e295c50b862507620bb4596863123223ce46a588410f461cac39691c9a0a2472488e484194ae2a3c8bb8b2d127a0fa41f58a1705da155432e86090c0a3f0c13d91d50a0a016c2c290c90cf221028ead11720a1016e44a82ed00b614142c280d9217a053c0f383889e732c843018f38a3232a3c52b8a170bda475c79cc65d0aaa3ce459b91638e4a1e8a79cd1391e722cfa8a5ca8f14ae285c1d88ea7100e47dc3928715167e47548b18b36947b3b348828a8f14ae285c1d88375147a452c46b89cd1d4e201c8fb871523224756596862d2469464659f91638bda2a3c52b8a170c4a44e43189232a2732c8489c8d7723fe46640ea9190a29744141d88bfb03fa452c4e0862911d20bb418c80cf210a0fa41f58a8f14ae285c5968d551642431406c863122ee352c85e8677107d452e8428a8f14ae285c1d88ea7100e463439591d4a20b0ec417683630fce26c44db89af18f232f4475899d18723a9c40391f7062e3204395871503fa32848c682ed0762471440f81731b7a456445b85c522093b361d882ed168a294c5098a8b06c642d48269123136226bc63c8cbd11d630e47538807231a143c433898d0e66311c370c3830dc2208a623c9b118f23a9c1d888070a1e32f41b1918d07d60fa4828862d220e452a5a8c363218a18c4314904d136226bc4758c3910da208a23fcca320990c5611d83b105da0c5476691eb142e295c5478c47104a27544e988af11a225246518c7911d63a9c40391f707060e14395871502e22e246de8885112611fc1b0835516a2455e05985a2988f47ac5478a57142e311c1b08aaf0b7216bc5898b21192a27544e9894918f216842429236988f47ac1d882ed22c62fec18c81fd23c216ac2d78b13155e011c75587710aae12144108c4709493aae1f483eb151e295c8bb844790de2a3c52b8a17076216ac2d78b13155e03448df88430e56156422388071d5642e2766c3b1168a294c5098a8b06c642d48269123136226bc63c8cbd18723a9c403882510424634287905110ce1dec4c68732910f0fa41f58363224641348be91070be2413a23fc17105da0ec48e28bfb06321f9c0fe8a8f171236f44248933116e220412d807d01020b5476682b3224a156c12685f1008e40ba18ac23b062a0ec4176847f06c6285c5478887104a27544e98c7911d63a9c40391f707060e14388872b0e4a1c5412881711b7a2cdc59f88b70cf61c24386854b10f6079c12d82a90f312d464a48149029621ec08981e70b5210bc5c1488788fe0d8c1b08aaf151e295c50b83b106ea221c46688d723a630e44e688211c263a9c40391f70ec61dc459f85ed0e221c9491a8b511659221e1f483eb08fe0d8c1b08a8f14ae285c1aa83b105da455c5908c9513aa274c4eb894918f223ac4ce8ea7100e47dc91b85fb0bf21c543b8884910ce226444388bd23e217c491c831ca3e303648f8523985da07f4120825b0f520e2429680b30b5148de75391f7246717ec2fc9050a2af11fc1b18361151e295c50b83b105da0dd42bd9233165a32544ea89d313ae21ec63c88eb133a199c753880723ee17d42fb87110e4a48d46de8849166e1dc445b8881246e0c74072800722ad48de0fd82410d661ea42378557162548d62fa85f720a148ce2bd836306c22abc6aa856f0c06033c07980e90b260c740fd8207166e47fc2348471133e3f0c33f923313a631e440387110db21aba919cb371042384c3b18b3f0e862d4223fc3b105da458c60e908508fe478441289d513a625246518c7911d61f9c7538385151e2c84918c5fb0bf217c46de85a3112602ca8f0d1e1192a27544e98ca318f21f9c75385f1164148be4e089030b8d47861f4908505da30741d88c9513aa274c6518c7911d61f9c7538807151e2c842fd85f90e2a456283fd07f0fcd45fe47789cca2c70ec41768375119a235c4748c39139a26ec41288211c263a9c40391f70fce1d8c3b88b3f0e221cac50b8a57151e28f433d905102e245fa23fc3b105da307418c80cf1aaa11fc41289d513a6328c63c88eb0fce3a9c1c28a57151e2cb48c685f5029644b4871c67310f511fe17683b10632033c5fd81fd210a30742bd8375192a27544e989d7194631e43f38ea7100e295c5478a3d165a17b48c685f50b3a36f4424846f116e2204589916508fe0392817c14b0286039218acb4506c62a2c52983b105da0c5458f904d136226bc65e8d0f18720c646c685a3226e16844128fdd205e208218ad1e106c60ec485a8b3505da0c640678291162211bc2ce85ed22c50a461b18ebc84770bb4148823b159229a44f88ac5062a438c2dd85ad0b6e2a6c55e8abb01be18a455f86071ab240c45608ac308aa19ac2c1922d98aa226a871c62513e229a4176881715862adc3b383e71046275446e90e306960d5c54d81d50cbe18a43038abea1c7438c55b52278cd621ea871c6250c52043455f8a9b0c0e43360ea865ea0cf185c2ce85970cca197c3e985450a361fdc258856c862b0bb44f88a69102e) (ReplayFast.packedGroup 6 0x208c0fe81a30ece096c45e8083006e0d2c51b40598c5a310c69291548047111c24c83b105da207c02c85bb0b5a16dc268802306c22a9451589eb0c6248dc4e389c9138224f44ce8c3923ae471c76685810e563aaa011c2ed076213443f1802300b618c444688d511ae32bc4e69237006e00d451580df025122361f483eb07620bb46c690c517f60c648428a2b03fa0364919923719b2113202dc2ed076213445528a43161218a40239153138e27244e0888d11a224644ce8c391df5016624c8447184e0bb41d88cc9138e23448e289c1187223a44e4899d139639f41b083e907ce28dc5378a9f1d9a1cac3968715192e016c316917720a222e40708059028605fa02dce7d1992271c4e4899d138223a461c83e7146e29bc766872d0e560bb41d888d1238a207c318805b2391325e3128c969d9b0bb41d888d1238a24f440f87a3198645dc8eb8ecd1ea6471c120911d17113b36282857e80b70fac1f4886f05da0ec446891c5103e475c8bb893d10f63b34282805b0b0a432433c80d910853b3617683b1238a475c8e391d480b7017402d4e7d903e0fa41f383b105da27dc51b8a6f1992271c4e489c111a226744748c39218a2fec18c908503fa036473e8ecd0f461cac38a90510c5a4562766c93d07d20fac661844c9cfb0bb41d888d10632036484290c50be217e48ac90c9225933261f38a6f146e27dc89c4c27888e126461383e706c2207c31283b105da2a7c5738cc9138e2724468899d0c522ba46aa8603019e0c7412087a91ca3155432d4cc98c4a3a9c64bc5ed2199309e24c83e7088e0ec41768ae7184e271c4688319019e35543148ae88a2315642884c2787ce29bc51b89f707d20ec41768ea7100e47dc39587150dce46340b888cd11d20e2431891771172096c0f38d4a8dcf45443169050888f12642238a8b1426294c64b86e707620bb461389c7138223444748c3917f60c648428383070a208c62181fd01b23322613c3b105da3a9c40385f90bf6309c4338b89131a39443998a1d119a23a461c8383070a208c62181a3056e2d72728c2ed0dc22344864831901b244b2370c8ed13aa1b8264bc6e71516284c52983b105da325c4e389c111a223a461c8bfb063242141c183851046310c0fe80af1993068c15b886f0106210c45e90d6992f2a2c5098c698c524552428c5f122ad134604e8a6314f6332453b4023804a008c4288c1d226227aa266c891129d12661d882ed09a2133441289d513a6275c49e88d11ca631e4475899d238a3a9c40391f707060e14395871502e239f442488671712325c44c88bd12660d5451b8c690be23b3483b825b00fa1dcc159814f01b21b14728855b0932160a83bc1e710f53b3603f8081227e053a634c355146e05c473e8dbd1ca60bb48a8876b23da31a273ed07714dd325e46882ed07620c645fd81fd02e24714457884910ce2e2444088bd1266096c03e80810ee60b5415991250be240bc3d4824d008e156a266c4d11cfa0fa41f383b105da3a9c40391f70e561c5451b89f714de13342fb923510ce36f43b888bd104227544e98e5311d647b412d838918d3052c8718b82899b0f9c1d8880714de27dc51b87150e5647dc75384cd07d20fac64b85fb2466474c4248867113222f43b8882113ae26744e988eb13aa394c17691ed04b60e240a780d9063a08e41208c68992f29bc4fb8a3705da45440bd81710ed620844ea89d311a2394c475831d23da0e248c4824104721dc441089d513ae394c4ce8c698f52210629686c4899b0fa41f383eb07620bb451b89f714de21044e389c111a223a44818c3917f60c6484288211c2607f43b88b5d1172096c1c4816d015e2e2485e883f0bea1332420c3b1100e1cac75391f707ce27dc51b82ed1082414443188670ee222f441089d513a623445fd831903fa459487188429083463464b88cc89a30ec41768a5314262a2c223882513aa274c63c88eb1d4e201c8bc838509a21b9e1aa8aee89a305c42878867131a218c46883b105da28745fd83190e6607f405790c91085111e1f38aee862b08ec1d883151d9a441450b8a57151e21042688629088e0d8455785b90b5e2c4c59086330c6242a44e086e718d142a61d882ed1d4e47dc2fd85f910922e2444c8b5d190227544e9894911d60e140598de4888f44142688a8f14ae285c1d882ed2152271c4e088d111d230e451e8bfb06320e146408c43164207f40d1844716b942a688290a909a32a3c52b8a17103e18a42688361155e16e42d78b13164218c491b89c7139224f44ce91c723ae15fc8ec85809d57038482844d1903e2a3c52b8a1707620bb489089c713922704468899d11d22fec18c908503fa3aac5908d8d218a2abc2dc8b130c621342755c6311d5544865478a57142e448489cc631246d332606f8d8d1992354a890ca8f142e2c842d585af16262abc02391529083210489086291d9a44145478a570c4a0ec41768b2d0c6618c489c89c111d230e41c28823027e1b9c6318b20a2732cb41b08aaf03aa2a3c52b8a1707623a9c40391f70bda1cac39287150cba2cdc59f8555227217ec5c48e50a24321047669105151e295c50b83b105da4484316862f13b6271c4e088d111d230e45fd90850706320441181fd230d276e317862d07620bb475391f70b8a17d42fb8385171223bc5ae89db190144867669105151e))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc62c491185da0ec482689b1197a0c640678c791d4e201c28785ed238a26dc48d91230b3644d422290510076128a22ec04722e61dd4399898d122224ac2ae845c918b29dc51f90510dce33aa144c36107620bb446988cd11ae22c447489cd13763a9c403850f0fce285c5478b13166e011c1038de10e62092c12782891186231445b8b8902e243e41c44d93988e0a426b3cb21216a2c6a691caaf154e18a41484cc9805a00c42ce4c69a2a6301491a423b9da615ac36584c50cca1f2c3e0823b0a9e073417182e5002a085a62cc361076231644e089af1d4e201c3f3850f14ae2a3c589910f20a131661768d0f1a9631640238c69193f18a46cc4c6986c22cb453f8db322a531665858a77147e19cc60291b298830d845908a7b14862c241ecc0470fd226c44db89af188e31e448d8c3910423a9c8a99173246908ee3e587c10d5e0b8c2a7867b0f35079e1f3805903ce2bcc1f3823b1b2627e41ec4a098cd228321ecc3d907ae319466e881084770f9c176823b141216dc2dd83e11b26310462c8a0d13da2804103922498b316dc6348c59103531a640b8c410e222b945758fc115d9282676983e705da27e46ad881715d22824576423ba30a2b9a0f3c3e700b2079c6348af307560bb411d8c9f1642332459b82071522286440b8b3f0cd6352c4b688cd1b1a2abc2dc8bef162533265488a191ab246ac5968a09167d327e5488a1905da0dd48258f47165a28263148c0a84770eac1768363209a448c85a89b1135e32f46878c1d062e0c640fe823b22fa037c06c8a09149628345418a8515520f5c62e85b903aa319427d8569161a19846de862523bd282611d874906c60bb41d5904d136232f418c80d922fa0c5c0fe8c1d1892448c1f483eb07ae20442f6860711b231944ef89e71412413c316844c984f028404d913284770eac1b182ed209a26c465e831703fa30744d78c391a1e42d41ba8c271636292c5068a83150a16bc7a38aa908fe08ec4104c27993e309a650c62d1041327e30b861b0c0e23645028c5c98d30f9c6348af2992f18c46754c6987ce0f8440a86550c0e236420f82e513f2319262cc655083e0b94632447f8c522c9a0f3c3e700b2079c57883e708fe2bcc17683630756134485a83e718d23b4c5068aa907ae31640ea8c6518e715a43324c699da60f9c613861b18b327e462e4c278e92204223fc36307ce11fc85a8af318822baa4e5c9a318bd11fe1f38af308fe0d8c176901c88ff3b4c1bd83ad075e272c3128c411416292c5068a8321ca356c6b38cdd164e206c31685ed20a2133c2e5847f12a928f6172841e93970d8c3f3837b07c226c448288150bda181c2e48b270e92282461341e780b2079c50c8a91169631fc59041e780b20d8c0f389cb1646316485a8a3d163531665918363075e0eb41bc8a3d16361f9c4d88987140a29f45018a4314f6207c6ad881716322c7431690b720a128f653e83632356423c58e49cb86c6272c51e87e706c60bb44d88cbd18b20c624e5c3e7139531660678d55180f18a459749cb8756272a0f3c05903ce279c04c8a9318fe29ea0f3c36307c201640f390b5180e2c8c53e8a0516361d249058c2790363194172841f0cae1f1c60dc7631971301e1f3805915e628f69088ed318fd276e067914c93974614579488d85ca1f1a223c56b183508ee2d185a1233614ec8bb41e786c60bb41d5823b088e327c0f3444786c6316211dca5b230a290a0f3c3630fce2754410895506f60eb41d781e70efe111a0f3c3e715ce0eb41f483eb075e27541d581e713aa38220f3c9af1a1e26c465a81e7212e366411d4447a34a414211dcb2f167247fc58a41e79da6484a02cc23b000a2b14223805903ce2b1c650857b13de299c1d882ed13aa274c4688c7911d63a9c40391f707060e142f885f90bf61c44392871504a22afc42488671582476c56141e780b228bc53383b105da079c44689c7138223444748c3907060e1464088231886068c3b38b5d112a22e424c831d223a0364314814e911b28bc4f78a6707620bb475391f70bf217ec5c48d3711da27541c28c811886068c5ae44d181be369c5de831883cf01644f78a6707620bb441289d513a6252463c88eb1d4e47dc918838480b328bc4f78a6700b2079a24cc1d904fe096a0f3ca2f13de299c1d882ed104a27544e988d1129231e44758ea7100e47dc1c1838502e21cac39291511092219c431814b1102229c43d81e7041a210c5fd831d085e40bc09085a6888f0f9c55b43158ee21214745407b863a44641c4405b9c0a2722011c1dd0419001611d83150932111c011800506aa27dc5378d23000a0d5451b805b07620bb475391f70bf217ec02f8b89126e18cc3188b5d0ee60b5464089d513a6275c72988eb133a0e0c15987a90d8a12242ad405b93ee134451b805980b2274c650405987620bb463c88eb1d4e201c8fb89db070a1cac0b89150800b134402c888d07620bb403d805b00b2223400288cd1395001675385fb23ee17e443388bd0762201c38a85f105da23a461c8a3d07063204002825a9397016475385fb111a17e41d885f105da18cc8928f39070a00ec01b88ed1292169203dc07f00f60204316911a80b322342688058911b1f8c1768c7289a31dac603817280b30ec4176805918d2016e4e389c111a223744748c3917f642141c183851902) (ReplayFast.packedGroup 6 0x191c4ab8a01064228348e6880f0e7e28c4508895b0ce2461e9168dac86431f547218629064228828bec20712a145ce1158950a2671f54190c83507f229841909132a2cb1f548acc3f91069455e3b188311441455611b801ea21b0044007800d0d9e25448868a00a2a703848a5c457227f113c5be51398e221c943598a0ca26b1a5c362513386da28c2898c6711d71448e2a485e8864329841909122a24b003c00683d5078a0c22891ca6107aa28c2890c10d069623844608e2aa23723047604e078412381a88cc7430e8201ca887c22b0ce60d340878842a20f0dbc882c0f5066143e6037806d0ebd43ae2d290e59dc61b0a871c489008e1b0c67dccfb0949150e36784c682d7122402388bf02d6129221ec43d0a86125286bc48b091a2d7a864c3db07ba01ca5f8c81310220f6c1ee8bf09a1b204c40886af0326343285ec97b0d8542de790860d102a20441e683cf0a4601ca817c5a5186b3ccc4a347f3986a1fcc58b491d9aaa180c8db47f389121fcc2228af505d60d4c1b88ab3159604341158047069a24742514c35a05e2cec3f9844515ea0bac1a9846f164a0dc45598acb021a037c115834d186a160a85ac9c7100d42a639b87c0a12f037c4a08582a05f1fcc2228353205d420e2b584c4a0ef10d424a50678ad61992827c9710d21413679988daa05f19a43438af505d62a5c52f8acb0456081c615896d12ee2fd45b988551d1e1b041a6824b091212347c58111021a486a3f9c3710fe53d360868ab29e7325ec3604efba1ba39ba76bc187074d3aae1a58b999732236a3f9c7d30fe62acc7558af5021a0bac1a98ed7119a2dcc1a6822b15953b5e57a82eb0fe21f441a9831b03f61ac459d820715953b361d1829707513aae06780df0b322c92745c2eb0cd239bc115896d17ea2dcc360834d0692069447e4c2f8f4630bc3f34e7d83561972702c2b303be09626c9cc9b074e0b1c7c74d67996a2662691c55b1e9a24ca643c97111a231a63498c598f9a0c5a4eec56f1aaa180c8cc85e513ba17a2623c617102220541528c4700e6147c2098664988f062c0c790669883241479985c90b9610c4371862d0a06420a600c66f05de21ea5bdc20116f52f8e1db89798e62201a47bc66f05de3cca11bc7250cd21dac11b8823104206a44bc8be30d7e3c6c76b897b1ca600a42858cb518f2266c5f6880702e61e8c3d2817d0516219c6de8cc3119223dc43582d91cde0eec1f38a3697c71dac11b882312f22084334872517c6266c4cc89711ca631e45f6869119c6333440288070a1605f41458b8710f60d045374b8780762e1a5f1c76b046e208429c84890076208c4bc81a90cd21c940b987a310d624c45f18691174e272440285070ab52f8e29c85050ab508de3b586690e4a27544e989d712e2394c63c899d17da1a446718ccd046e201440381730f4a0a2c28582ad02fa3dc25c3cb89122125e63b5872505720abc66689790f49290e5b98d4b06960d24339810502122d824e6c3b10be243ca495c36b19fd244629c88cf83522d7244ec34b05720d32443c4810b491b9e06882f10631111e2cb85990326321a148d00b17c50a263388b8684771a9c354852683cf079c1f380590f3a08ec2238af107620f6482691231416292c5418c47110e0a24148444787ce111c57844858c621212223c3e907d641342238d67052341344d88cbd05da0ec48e2912308ba0a442d78a7b1486364c584429188ba41344d88c791d4e0ec4403850f197a0d8c8c682ed238a448c5158a6315461b9c148445d8b7216ac5524447876241344d88c79100e1c441768cbd238a26bc61c912306c6134422e856b0b561b2c3e08a7b14861d8c62388208477079c1d883e704760f64578423b84760f9c575423b87ce2bc40f38c6906c608ec0f383e7088e01445738db3113923160ea813c913b0d8c6008ea70762201c28785ed06c60bb48e290850632463406785971aaa15cc3f389af1872231469181d50cbe3f2c09a444780b23b4c1d882ed1256271c4688bfb063207ec0678ae70d96111c237802b0b3a1ad430c87588477079c76983b107d20fac176811d06c2013c46784d101be363452b8a8f119a235446b8d0f195e2734753823b0bda17ec5898d530382070c32f889d0c4a21ac242c4850b41233e02c81e71da60474027836107620bb46208b21088e2c4c46789c711a2252418c80cf1aaa327c59648cf9da604740278b21088e2a3c50b8c59119a343c1d888071da604740278b21088e2c4c0238a8f14ae285c1b088cf1221316675383b1100e143c1b082ed1b8a2fec842831903fa454406885c118b1310602c81e71c0a117622e912314063102702ced3023a013c1b08db304770ec402c8ea7100e17b4388823a9acf38142dc8d669c0b26c463c8ea70be20bb41d88cbd238a28ac531910698d331a46b3c36307620fa41f582ed0fce26c44db912322fa31e465e88eb12363a9c40391c5063217c42fc857d1e66309c89291590dca0e22634c36303ce36cc495c0591da615ac1d88ea7100e17b4388866503aa013c11d43d986c642d2144c3b107d20bb41b08d670b560a2450e91c5210a2cdc5258a8307b22c32488cea7008e0d84634445d86c21a1c1d8879d05da413489189b1136e26bc63c8cbd123630e47538807238a37145fd83190a1e07f406888c5008e117441090eb1222)) (q (ReplayFast.packedGroup 6 0x26948f886b313e22834008800f001a0c844cf83530fd226bc5b989b1197a312465a82e91a96477c8f085fb0bf219bc336835305d2279c4ef802110061cc434586891b7a0c5c2c18b8313ea034c1b589eca3bf31e48ef51f18022003c0068321133e0d4c3f489b105d247c45068737134628428f8c011001e0034190899f134a0d4c38887e9136231e440289af16e632f465a895123c30ba48eb89f505fe27f484c89f8a3af42c410391d58afa0c6a8bec8510022003c0068321133e22d4408895b0e221d2439c8a0d142245f44a848518bda0044007800d00960d4c17491d3136226bc63c8851140a475450691d7134a477e40291db98923ccc344857ea3af012c8eb91d9a24a204a8ebc5ed0e720d4c8e989af05d226c463c91d5141a488c50851d58fb200c4008800f001a00bc35987110e9220144d251d38022003c00683211c6f1fa44cf48518022003c00688510c2e2692428cc390bda0044007800d0642267c02583530fb200c401787e9136231e440287110d66283438d896b1c6e474c4288820a3a7240c3ec8763103e1c1c26485ed0022003c00686030b8e24d271bc011001e003441288518c0618a449a404b8022003c0068321133e1f6c3ec8031005a00bc428895b009626a4796859b0bda474c5108e37134a1f944d889af18f230e440288091d4e1c441d5894d0d66283438d896b23aa0f841cc8eeb1045475632a841c9c6f003c008800d009638dc4d451d390a22984016800d0022003c190899f10a2256c3ea82e9005620cc41a878d0f161e1404b8a110ce206c40dd813312ae352c1b28c2094c30fe4530517d86c6081c3358e0e9e6b0754210404b8022003c0068321133e21444ad804b06c627c2025c00f001a0044428895b238a26c465e8c7905d21f64018802f12a2012c1d58317040e283435987110e92201c4d2404b801e0034008885112b647144d889b711623cd44a8804b137232bc65e82e9084607048be895701be354c18d8967040e1b2c506517d801e0034008885112b647144d889b711623cd44a891c9009732f463c8c490022003c00682e90fb2279c4ef8031004200bc16987bb0d66283410383170636093c1d580df01b2038440989a517c63ccc47b866d21f62e0c42d8dbd009617e47114f35801e0034008885112b647144d88cbd05d21f64016802b1e6a28344a88207062e0c6c1d580df13da075420e813322fa046a8e4c1d508454716008800f001a0c848dbc7e5133d46ae1038e0ea34b06f40db83a4a31318f45e0517d805a00ac0e581b9026538de3ed8031005a185c2cd4851a2fa38dc51088510022003c0068321133e27e451883ab05fe27f41ea89a51a720044007800d0fb631e447588091e9617b409f8f150bca28142f8893490a30bfc4fe8011001e00344fc8a3107560ba43ed89e7004218941ea89a51fba27544e9894918f223ac8bc8809100e3d2c2f681710a1e3c546de8a051126214271bc7d51c6e20d4418878d0f160ff404b4e37a2fa27e451887d5005a00ac0068fcb1c6e2dd44f68133081220cc3c6878b012d2dd6008800f001a0c844cf82e9021a0d7c5ba4e378c4a0044007800d0642267c174802d005606c409989571c5604341af8e36a2fb27e417f89fd0022003c00687d5005a00ac1f083e7144220cc41a878d0f161e143128097142206c40dd8671026639144ab4eb58cd208ac80988db11be32d4458891b176a1a4412684a70d821c4416985551d693396336866f1705313e1038c4e942b25042c343218faa0ba4008800f001a46248d28a0519ca256c8d5895701be46dc5068321142a47143fb85b7140211542c1894311ae45f418d51c581be0044007800d0d9e28044a8820723660c6a8dbc00f001a0044672895b234a28148d5895701be46243ec8031005e1ac43668a0112a2011c24489f9021a22fc2668128a367122402380df11a6233446a891b1a1e315465784a51b3216046a985550c4a17b40e086608643003c006801119ca256c8d28a052356255c06f8321134a46241748725236628e651c8318a3670034008800f06422694672895b076227e4392918913ce277c74589f0a3570dc48d5510d8d92443450651ab8b761f543fd4ce5805a00ac67289ed0b760dbc46251a58fb616b47964ce586da00340078011064226944fc91890faa0ba43ec806b005e28c43fd83ab0b5a16dc50091ab138246945068ce5239946ae4fc810d05fe27f43ea82e916e6343c1a58e2b07c20f9c31288351441469633484892337226c46088bea313003400780110faa46244fa89f9197e16ec4ab835b13e146261a9802d005646244f691918b7623128c4c36113e1455e7df8a109c33037c70c8e2a86430c84889d12510290c863ea8011001e003430b8607126a0c848c48a0d22ae259c2db87f70d9e007c4a89113006200ac008864922673fcc25f51138cd20ba44fc822b2266444c51051578c2e28140068011001e181c49a8321231228342f691570c4a390a8abc3210bda185c502800d0022003c3038935231228343ea84550afe24e45fa86690912390c35f862922ad46261a987d505d21f640188011001e01ac006802f239a1ac436686c90e7e28044a8801f1422122433887651d7218943148a21106a0f8479889f88643185c502800d0022003c30389350bda1f5417487d900d600bc3fd85bb0b6e) (ReplayFast.packedGroup 6 0x283446d8cbd143941263648a0d20922872796c3b1006200b4008800f001a1ffc796910d135216643e987fa9e5b0c2c02c8a20918b00b401588c497f300b4015835306ae0d644f69191143101a65fc8f2d00d149061998405066944e629b8fcb8852135a034c00d001e00444fc806917f23e944cf8fd91f961fac4d78d0f0c4a0044007800d1c56366489c89eca47f238c1a6523d8cd62d5a796c3fb07fa18f404b4bf980d227e4007800d00223cb44ad8bf906b20d5c50c923913d92fe641b800f001a0044796895b07f60ff404b852907c20bac4f389df004220c43ef8bf9133d48ee206865ea4730dc45f552238fa620c2892c71110193cb6025802d005e0ccc19a8405106d01a64fc80691e5a27d4008800f001a44944cf804b005a0044007800d005e3f64199833506d60efc4a8895713fa1fa4115810d05e626bc5b9834ca443212447a83baa427190c2f151d38d7e1b143398bba9e5b27e40348011001e0034892899f06b20ff43b1863f106a1f4c3f589af1a1e474c4d48f2d0b5e16ac4ab8ec11401474e4fc83590fd626dc5da8f61135e343c5b989b9039a0bac0cb89e713be00440078021001a484c8e98957022e043406f81bf113a169409f886921ad474e2dc8a010912474c362521386b21fac4d78d0f16e626c462482eb13ce277c016802b0042197c2f68d8f222a27b409a8103113a435c2d251d98c7e20d2892c3fd0022003c00687df106a18940dd81b1224a255c715894f11c60434008800f001a444c4ad82eb06ae0d348e9c22b13e14496016802b06e204ca4e6c0df1399444e025802d005e449271bc3fd106913466a589ae80d327e4034878d05921e44508911300220034007801f09a227e2644c22b06ba32243f3406993f201a400780970aa21e3c1398a11222619c43b18e369bd3012c016802f1bd13f66025835306b23f6271bc011001a003c4a8822b0d82260c5da88e3136e474c1a483e1106a1f7c71b51d380960d4c1aa8fd99fb227d28abcbb7202544961b68332a2270044007800d05e6444c1fc894ca227012c008800f001a0bcc175894d13ea28c61df83a089a327c4190c7650ce2396a035c2c505cd012e008800f001a012c4d3406786ca1342025c067224a012c2f688148097003c008800d05d20c844cf8a3123a626bc5b9806b069604344f6810322262814689804b2273259c016802b03aa16e409a404b8022003c0068a3123a626dc5da80670096007c3ec8031005e115450686b30e7e455a889ca3124253dbe28285070afd2dd60be8a6182f21602035ca61144201ac3ea83e1106929861f08011001e003451883ed07ce0fbc4a682ff12b6298490989a894c30044007800d1462474c4d780670096007c3ec89e713be00c40178b750ee22d745308a0d21a61aca5bac067224a204c008800f001a0c844cf8a3123a62dd42f689b7133a012c00f87110f4a0b4c89c81d51b1e255a5bad11300cd298691182e913be0084910406b8c4a28c48e989af187201ac51088250022003c00680670c4a012c00f8a3123a626bc61c806b1442384c4b58a610e7e283491182e913ce277c01083ed07de2dd43b88df096eb01ac510862514623b848e9406b946201ac3888a61a3b2019a518c0670022003c0068321133e0d4c1ac89f5224a28c2035c06b105e019c530912516ea28c2035c011001e00348e989af1a1e2dcc4db8bb5133a012c00f87d505d220cc3b187a51ede01aa89cc067224a107a035c7630c4a488c4f389df0042168c2d081111ec2435a033c00d0022003c4d28067129a27e417f895b0642267c1ac9213140a012c00f91d3135e30e44d88c792272279c4ef8021100a201c0be85f90be20edc5c48935238a28840358625104220943b9877107de2d7218ac631062947865c385a480d70034008800f00ce25344fc82ff12b60c844cf83592426281489c804b003e474c4d88c79100a17c449a85ed0fb617941cd85e3100e0eac4dc8caf136e2674035907512ae037c8f081c123ff043409351e1883e198416985550f5541d60ea865f0cc216e483a51c58faa0fe478ac6391069019e8e28067138e328c8e94067a38a0dd489c8011001e00343ea87db00ce20142f68f15140a17c44fc893523fe288431c88350bca0ff40b251c5a2720d4c8e289b118f2201c1d583b123c148de1d889c2a4470034008800f134e0044007800d0642267c911835306b227d451883ab224a269489c92319b02201a911c10f244548960ea8134a447474c1748011001e00344d78b7306960f8468789b1197a31244dd9213140a488c51083e707de253417f895b01b221c42c1831b063205bc14583ab222a279c008800f004200342f6850b1b7a205444989a50be20542911c7d5106a18942d152138022003c0068321133e1f6c018802d0b3617b430b89a5227239fa905c10f10d147fe008800f001a474c4d88c79227220143ed85ed1e2a28142fc880702fa26bc5b98c3911d6012c00f82e913ce277c01083e722f23f746408c43069647c65c481a716b944e6008800f001a012c00f87d9006200bc89c51e1946227d28bec3ed1f16208a428c26d0e11012e02583530022003c0068321133e0ba44288a2116ea1e144e58a1096eb1f54008800f001a20cc1f08a6113f20dac5ba895690a3012c008800f001a1f6c3ec8031005e214478a8a0522fa))) (q (q (ReplayFast.packedGroup 6 0x78415c802ea4db303c24584db10e549ae2d285390b4549965f689ab24c949a611490e70d81067608585a3033a049a506c5a3141a049a933c20524cb07fc5be52638c523252930c2eb134d497e10082ef06354976367925698a7037c6294cdb99b62fea92dc6291c2549663d7866098a711546298c4ea4af16dc3fb5255821618ac2d15253891211548cf52518c5e2092927c785106549361dc80db063d492e1768d4aa49316dc1de52478be2344a627c207189e1f345f752458c0e2042921c6290b454846661855ca3eb2164024400f8bda003a8edce531999475e33486c0a2e718a4412512b8b6e130a889c6730cea210a869c5e320871544383419b83360674412502981be277a77acee30b493aae69b899a9ca306a46834ddb8bda201268dc1cd0cb933261788f3297f30bdc7994b798cd21a42510c52d0ab928662248b7c941b07046dc4a018bda196a4fcc5f1101127c682180e293bf17c42c049418d7a1682478c6251b3123161ff83a090db0364438449b85d6376a218c8a50419088e29c86be8257237477a406984da0ffc1d4404b840644aa018c9af1a1e26dc48d84891b32127c3128e50805f20fc488402b8ce2226a010c0df212e0c6446688d51a1e32bc24d401181be25046d6400fa0521a42006c9f90022003c006802f00d22884436802b1432357c4ad8021134a0f1440a85ed1d563834478893512ae00b66d686291c4d0086007800d002200bc436802b1432357c4ad89f900d2288402589a905d6277c018802d0022003c010800d17f216b44628599199235544ab87d30bda24d43fb8629021a25444f88a01008e38ac4a3894f197a2414799889111c63e242e485c7025204ac6f4834d086202bc0e1822316f127c6016802f1a362834008800f001a27b636791548097003c0068011005e21b40158a191abe256c4fc82eb009628344f6895706ae037c4f88a0112a2011c1158f7d821a37ae0948deb06993ce61158f3893eb08ac2448f7c93e300c401786cd0b6e1ac43e887f693db00ac4788a18809700ac50c804b13da23c62dd88c4877b1b3c3ff404b93f2003c0068011005e21b40158a191abe256c4f8866901be0d5c1758207190a0c6a015c86d009600b4017802b13ea0efc19a402b93f201a4510886d0022003c0068951005628341de88f1134939de1d58eac94231dec43549e79986156a478c3590fce26bc5b98c39136e2ed44d88c7905d6279c0188011001e0084006802f04560d2444783ed12d619ec35987110e6e2014403801f07720edc3b58c2f10421b142838b86877b0bac1ac8011001e00344a8802b077a0f143f389b1135e30e473b8987078a28340258c131026284486986ed104609446d143bd941a00c4008800f001a00bc33386b30e921cfc00f8321142100ae1ba8011001e003401589a5078a444c478820706b20bac3f389b1196a32f418d831702f20ef41478e6ea22700340078011134a081c1ac82eb13be00843f389b1197a0c6c8b989ed23ae46ac337866d1706036488951d7801a003c0088e77134945ce1ac82eb040e1f9c4d88cbd06360c5c0bc89af18722dcc8c589bb112645ca015c20706b20bac1ba89e700421f9c4d889af137632d463c8cbd18722dcc5f1831b062e0ee48588dbd1126462c015917381a205348b9518b87de0d2c0d38824a1631cbc85880978a162012015c359040e0bac3f389b1197a0c5c1dc831b06ea224c0158097188302bc0a6409786b21f9c4d88c7917c60bac65e8317077220148ed89ed13ce00c40168011001e008400689a90b5e310449a86030ade1652015c9ed06b2081c17587e7136232f418b83b907560c6c63c8be3135e2dcc65a804b13ce277c016802b0022003c010800d100646ac8eb90b10cd619bc33689a90a1625ac5c18b89015a0d2c44e83e116ba0e841d1852904da07542d78097036604d28b9c2eb13be008479988f70cda2e0c08280d110e1459e1db91f49bd30fbc084834a96a3114c283849e94131fa4502ce310b4927f62b7859a91eb0ef442488f490db27e403489fd10da282450289ed14420044007800d133e2694889800f001a00446f4895b06b225443f589b1135e32f461c83e713ce277c008800f001a3f743148b51126a0eac7065113801a004400789a90b5e4842502ca21001a003c008899f06be0f9c1798c6d14092826006800f002221b44d28069144228244fc4fd98272072408d4a09801e00340088de912b627f41f382f317f23aac50485bb1fb2255c49a810d01be38341a583ab17312826007800d002237a44ad8bf9118a255c504910d9e66412646d8ba49413003c00680110ce225ac8c58a089fb327f41f382f30022003c00685bb12ae18a489048c586e22312755c011001e00344d485ad242121b64fe806913f221b44fa8eab22262862755c9f900d228847ec8eaa9e5b17e44024eab98420f9c1798011001e00345b98a05a2e60d22436ca210022003c0068bf9140a267c1d883e705e6279c4ef802113861fa44d889af18f232f44758c391d4e45e44118fdd1886459c8c6850f10da4542502cbf9076228841f382f30022003c0068f2d0b5a16ec5028957021a037c7554f2d97f20c2c51083e705e60044007800d1e5a25440028011001e00344a8837112ae2fe417990490022003c006895117f20c2c17980310fee1f4408690870696) (ReplayFast.packedGroup 6 0x491c53e40619da601846ef4efd8e2a3bf26c4ce531f7d01860308a850cf62a249878a8d0eca199c6c4530f80c22a1433d8ed3127602a405380a5010e02140448c4d0d922a5470087110b5a198453e87c90c4a1e6c6cc8cc5128e40fc986cc791d1b17c44024e018152029c3e540619da616b40308a8d0d0e02a4051806514fa4c2c7468a790d9e3802746c061151a29a476984550cce02a40538e8d0f8e1c443488975182a16ec9298a649d1b199c3b18d89927602a4052866117ff189475d40618d0e3b4c49d87d700ca01845368e8d260a2ffc53e859b1fca03bc3418681125d2ffe5ff8a950e4a08dc54c8e8d14f224ec3338087010a02246c485f1198a40fa700ce01087e1302746c5b71da52ffe5ff806180c24c32406ce8d10194c3649d8a691cde1c443928dd280c33b4c6ef8ed300c216ec532406180ca24ec769868700c24c3453e845512ea31546e1530d8fae16c4982859a80c325d462a8ed30b5a0184185930d14f2033c8768a7ca61b16f42d88100a61710e423c530982c617a2983c4891e353a8605480a70e221c6c7505305887211d2981c3551e3d4c062d685b714fa4bfe53c848908aa168434892fd996a251a97dc43925254be617683611e3d4bde1799110a5eb17c46c752f3928e38aa978d02b22e54bbe2f88a7ca3030bbc8c052ed98723242975c13d027602ec08d52e981ea165a973c6950f9a0c6a972c4c520ee131a971c74108ce1c1c2a78442a5c30f2c7ae52df8e261baa8f2cb5523c94b765718b071df22bfa96dc01b01f54b66137870ca5a70ccc197818f25a54b5e17f832f078f0f1c1e48072a5ab0c0433f8333065e1abc358818f0a464b4e1528072971b1a0c37a82a3171a3d3a968c305060e269a967c3ff04da1e4441c92cd8fa21c22964d2c90bc61794277816125564b2e13683a1059e1c22964d2c904da4b2c2ef84ef074606f495552cb8e0e17a42a8816125554b261d385df0e192e161578b84a58f2014404872b076a36f2962c7d507460ea40c9829700e54b0e1b7804ea5830f0c0ad819493b3232c4ec52bf8cfe1aca95ec5770aea269a95dc525032601ca95cc9050b8e17244128537034202bc0b682bd10ca21bc5ae8899108643ec0a682f91e654ade959861d18ca337495ac3cd10254ace40a8811079e3372958c74507ba2052957c59b0d560cd2956c56b0b56196a6fbc72f1bed23e61d883b707e223e46de52ab94e200540098017134d4aa633e867f134d4a9e01480270d314a965fc82f510854a8e02f898f0e654a863458c58a53f1f9c5df8dd0a53b03bc07b8166a24715bc8918d76a537299400a80170026255a21ec4c7087a130a94cc0c101f94a5e0c780f8a2332b4456d84891d721d9456c50fd896a35725f8c4270b4100360068bf0a16f003485b4291801a0a42864c00d21911d4e0068752a083003488c4f97801a3e5a818c00d208134360068d0c888f00342234c47801a311a7a2c00d1e89403600690fc9acb00346b24041801a01027a3c00d1e8d3ffe0068ffe9ff700348184ff9801a3fea7e1c00d20190236006808c9f3300347fc408b801a022a01fc00d007d023e006808e808700340214f3d801a3cf23acc00d0eb131960068c649e9f00347a74f37801a3e6270ec00d1e6d35d60068d749ac300346b04cdd801a337263fc00d18fd35660068d589ad300346b44c5d801a31726adc00d1ab52e4e0068b92979700345e54bdf801a2f7a5cac00d172901ce0068072971f00345c74745801a1d125c8c00d1721331605480a51c3932762bd806500c601847e18089010a021c81f884d0c4a37242df8a65198a16842d1810701be125c6e487eb1b1e26c42f785f3189232f42c18427193a289404c89e506320c7c1778b7b20794a560c9818707493a2e1aa8e8aa527148c23a52918eca41c2947c7e5136e2ed47df528d9a864a12945c62910414a26335905aa50f16cc07c5285888a2de2941c51509e54a060c28164a4ff11c42cd52738c2e20428dbc9d5194646da6d2c29504e132ce0068da519660f540468813053e0b9a6d2c3d5102a00341ea8da5084617b4497927f1f2e32cc4d388130ea614943ad82a3065e0cdc4a887d5019e49cc09780f5197e26a44cf835d1c5d49ce30b80fa9b4b00341ea892f24fe3e5c4b58da506a60db44cf89a710261d4c9398953132a0fe44a682f3247949fe006892f00da319445a4da587aa106c20f836d133e36940c688149b4b003465983d5011a023c4978f9710261d4c4a98da5132a22d4325927d8f2e20da93dc6291dc132ce1ea8cb324f31d444094cb387aa32cc40a526f8312107a659c00d19660db44cf8353125e0f54409926f19ba1d244b5819112a6086433583350fd60ba42685277830e059a659c92f07aa32cc1728813001a33743a48fc703222052659c00d07aa32cc211527586b20bac63548cf8a5e233a6d2c01f12d61d9c3888033125a2404343866b0eae2dbc7098823035236943f38c2f136226dc6618cb5130e267434986910dd62f643d281d908520ad40418b5d117a20fc13e82fb1e6536964b587671046269c1f38359129a256c17f83c51b4949ce93789a70c3a00344b5892f0ea633744a9801f0cd61d9c6448950a4e3086419a526f925e205e00688169b4b00340468f8f1b492dee22b844f16f500be3e680b11042208c35f86c1084e)) (q (ReplayFast.packedGroup 6 0x36e4ae8a7d0132279406780db0b36218c2ff84450a21216e5ad8a910fd602a40528e490cc218947698d0f0b4620541d58b510e2226c465a885b0cd236aa42dc9b9195e26c465e8c49144a02644f28a790b72299408380df1b5a160c18f925f089e2dec103883f02ee216c026812c94db392440a8b51010a021c0448e49198a40fc5ad8a910e2202a405286610c4a3b4c512809913ca309454287490e7e2a3454486710eca3ae475d8a790b5616e453e8a65193a38fc53687eb079626c44db89af14ea261c799899d1a1e1bb417d82f90f4a495415590d6984b2d6c5488e490152029433086251da630942d785ab14ca29e471f8ebc984b19a47248b510e2202a405286610c4a3b4c53e8c250b724bfa612c66916b62a443438e49015202943308b510e22189476980a314ca16fc71f87eb136226bc65a8d0f0d222fb42d08445107a11f471286d309812d6e5a887110152029472486610c4a3b4c2db8a7916b636644a58bb5184a4c045424c258912313439f8ee515192d6e3348a850e7e3a6a5a8ce49102124be6cc8a788dff1e64384458d84a2019633886ec80c71dac66540618dfe2a140308a910b1a29f43338a25013227943f289b1136e26bc65a8c4912362ed46878c0f00c629e45f78dab08aa12246cc828d0afe160c35f86c30b4a2d440bd82bb23e1018e044843f0dfe1634032930b0152028c2608063097d10fe21f849480c7018c0308a9114e20d645ad8a6c80c7018c54a8e49125e1c4440c8df300c62a54724871110320eac0308a910fca26c465e8da91e2230926d4c6ff150a0184548858d14fa1f944d88c490d1e160c06f85b914c924be37f8a8500c22a443f289b1196a24bc5f64b5b80c62a5472488b4925f1bfc542883d00c2018c54a8e490da6213639c88108b1b1634222806115221bfc5428063152a392433388110e2236a23e2c7e5177e1a522c6c6ff150a018454887d700c62a5472485930b3616343f289af1a1e1a0c340892f01d229942d58a7909123c0a37fc0890cf619f45448063152a018454880a9014621342f686ff0f8a2a3424a928f14f213043508810909b19f4044849500c62a5433d86ff0f8a2a340308a91151202a405187e5136226dc6248bb51f7e29e4260844508de15fc53e47c58152029c3a487ca8dff018c54a8e490d36374c031c06115223604031867f0cfa24bc37f884d11b21f5c03280890cf613d42f580bd1d5229d454485ed0fb202a40538eaf101220147538a8d07561c4453683350d3e1f2a031c06115221bfc5ad8a7d0bda2a140328d1308aa29e498580a9014602243f289b118f2365c5448681092a12fc2dc8a651b1e29b46248581019e1f143ec806310120eac9384b5b9e021bfa429c163074d1bfe42980a501521bfc32e49f18e361a4a3e2c67f0d063c1c54246ff90a6018454887d7010e021404480650dfe19ec33e867f09ea24bc2f1903f0f8a29944f88a7d01d2166c6ef8c2316b527c633e867f125e02ac33d8a8900c22a4404c89e50be2377c3f48e2f1362312463c89a30afe27e4402850d16ea0c3c39189f09bbf29c41ae8a688f8b01845488e3f010a021c04487d710a6019437f867b0cfa13d42f1903f00c22a4433f892f15121fa43e289b1136e29f44d18bb516b6166c0778ddf22d92d6e33d8a890cce11bc53c84891f7e1afc546876316b51f162f8867b1512018454887d90cce02a405387e91c5e26c44db80cf01be312463c8bb514da15fc4fc88051d5e14341d5828f0e222a3419a869f0f8a29a43b191ed0d7e109c6ee4e9f8262040237fc089010e021437f916d00c22a443f289b10cce3ccc6efc2eb14e11bfe0308a911bbe1f944d88c490d021a0c49787d700ca3a7c37f859b0b564c1237fc6810d0624bc542806115221f944d88c491d3e31e442987d90fae02a40538087010a018c0448a7d04320cd41d589f9207e178c37c86ff100e1f1c3928a8c9d3f214c3eb8087010a022406780bd01de179453e89df207d37666ec86c29c0332f463c83b91f260c7a6efca8500c22a443338a89107a1c6c708485380c22a444298a991bbe2a1431280a9014e08dc3f28a8d136226bc65a8c79187220844128ceb0ec61dd454487c707c21f643338a250132279438886fb100a201c3488693075605f4145850b0742414453a4ddf80c22a4454c86251cd619ec76e4b5b8152029c03293050d3a1a843e248539da6214c5ad8a7900c22a4438887e5136231e440292ef0b5629f2429c85316b718940308d9f1521214e6ef8853151a38043eb80a9014e29e43658b5b25de3a7a5adcddf10a62a347008a7914d21b2c5ad8a849d3f29f42c9859b1d3e3f925adc06115223b4c2dc8ea114ca2d6c719485380c22a443eb92470b2629f442992ef810e021404485f10c7240fa923c62500c22a449238d9f14f1214e6c08eaf151219ec429524780c22a4404380850112491c542867b15121f9431c85ab136240fc53e8c790be23aba923c0611522021c04280890e4a1f944d88c79100a18e42d592ef207d361e3928d869bbf10e4222806115221f5c33380651bbe2a149858475248e2a3470084b514d2165c3f289b1196a1a4434a871b040e2a24536868301de24ba923c0611522111433387251b51377e0308a91088a18943338087010a022433d869d1512380454687650c7240fc75d8a7908de) (q (ReplayFast.packedGroup 6 0x20740024f01804e499a5bdc02716f53bde01d90d680b30c2c02c4ee58072422276ec4df25c5273617689cc9da70d8c8d54e1986ae3862030c43900c13af633592de9d6f15447fb4dff8ce237fa467c0a1119d244601d89109d431a0c96c4e9d8fbe3ac23f9c7df0fe53a6e141913c9d3319f482f46a18d424bea6d2c1eb1b49331e22284bc928700bc6634041802a0102448c89112853a2e0fd84450d693926339848b0d7d3906179834c9c7f0f9c8094e1d8032084c70e4e35819e161a716c3050fb93896115867121c5387e068831a9c2f3aac3d14df98b360ca43ee4df3803203e26efc01b02c937763648c089bb32e244674dd3876228e26e4c0df06ae0c626d7c5ed1b0536a61d888069b43443c4314d6f85160a1c1234d33a47e260a673c7df2089090e86a8243094d33662de86d4998b07ac10c4c258796206254cc0cf066d2a56137870895230eac9184a8d8e4a3a2a544c3f910652a16175834c94fb19ac3898e1094f30f1440c4a718f02208c15c91d692f30ecc4bc4a69a50a164a4b7c7e512de26c2532c59d0b2e15c423a4a4199ce0d32512c2eb1f55279e8228cbf01f1279623a89b3803603e249dce55104d23c6742882291b30864197433b83f60cba17ec97d0d81036e4ea89490b4502a63888bae814f16bc74340a58bee17d45c4406188d22902017c02f14fa3b4c05480a500c219842d68a910b5629e404cc6251b3d01860178f0114f900be0178ed30b762a443f289b1189201842f68098814720940d285a2813300bc76985bb152216e453c87e5135e343c2bd80a911e23ed2030c061153200bc76985bb1522036c54a80a70c6218cc04c8a8d13661f9204cc061153200bc2dd8a910146036c54a8a25013227943f289b1135e31e461c880510120a3c5ba8dbd10d631a453840a79da6018454c802f0b762a4406d8a950fca029c05289b1135e31e461c88091b422092051c0db152a17e40518805138e24f401780db152a021c53c85b91da5028e06d8a950bf200bc2868ed30b76344c54840898bf62022043c5f908a215fa042c13d027602ec07f4061805e036c54a8ed30b7616e45488a790146021468987e5088a11544d88a8518f2018478286d90d59021604280a3005e3b4c2dc8a7901b62a5405480a7010e1f1c3888d7f01122a1433887371511028e06d8a950152029470f4089814e02a43e38711091235fc54287370d4e2a24534808912f63762044cc4918f2268c2c0880b05d2033c18783ab1ded021e0178ed30b7229e424485bb152202a405280a30ec63a7475c86bf0c4a25ec4c08bb50cc2312446089b70bda16943f5858102060d4c0678132810b00bc76985bb152216e453c80db152a02a405380a50f961f2438887630f0a3a7454484891d721afc312897b13022ed43308c4918f2261c4d188c1136e17b446c857f0dda1bac2d287eb0b02202c2e08451089207941be853509ae02b46e4833b124e0bf2017ca6513ce00bc75b8a90805f00bc54c8ed314ca036c54a80a9014a021c0428089127616dc3308cc514f21894977903f204e01846248c790b0215fc4fc8805088a1154228844907561c441478a851bba1ab43fa8e2d091219d41748f1693cf02a40528e410c4a198449d80db152a26c463c8e410c4a02a405286610bda29c46248a650afe26bc6878df90b4a109c2c080dd1da615ec04c89e50b7e125c40488050a1a0a3c02f8ddd12260bd4497d1df08b500be7698a6501b62a542bd8a250152029c052809913ca279c546802f0cc21894497882510421d8c15e87c70f921c4466c8a910b7e36bc74c86cb136226bc5348a85196a31e47998d0f16b638448b58e6f100a309471585a303fe48cc041810705f9336653285b70d9229e45428a6924a632762448d29122924be05480a5005e19843128ed313aa25246518daf0b6e24ba017c0db152a029c05285ed12762a4401789d513a6328c63c87e91ade2022017c57b1da624ec2df89e7151a036c54a8daf0bda289405480a7013227944d889b7189231e45da85810afe201438887cb0f8e3a643b1802f1e65279e53280db152a327454887e5135e343c6128b5b136231e4624857b1da616fc24b80a9014a38d431286610bda2014404872b051e2dd43b589e6993b3b4c05480a5127616dc3308a790c4a3a92649c5750fb931a63b983ed104525a643a89690c69313606f831e984b042c31985a298431cb440382870f49279e4d78c39136e2674512809913ca017c5c4893716ba279c5c287a8975714f48854b5b9a1e30e46494b518aee2eaa53ac213066929b63c0882292bb18a48f44925888a1ab242dc9d513a624f463c857f100a1114699483d99b2277a2ffd30d13611446297853d0f45137627885e281b7392405480a51da619843128b5116b62a445368a9901b60d4c71f8a650b7216bc53c8a7d0fca029405189b1135e312461c8d0f0b46040c09980cf21da385c54240db81b62d6c5488a6d15322d4405480a51c92198431287490e7e2a345448c5b1c25036e72488151be62d6c5488a8501520294724866114da02240428645102a0eac2e08a9916a21c443128ed31842216c53e85af0b5615bc5328a790fd626c44db89b9196a32f46578c690dce343c8d38c390e222004512809913ca20f410082090dba1ce441f8843151a249497684dd01b620840ce877316b9) (ReplayFast.packedGroup 6 0x3cdc8f253d780e64e8c9d353d58122024c3cb4d478ad6351a9e9c2fb1a95411e0a19046a2ff0ec46d4917f07094f463c68832a79f0ec47c153cd8c7a20c29e2d3c127894f2e2b68664a793317440d53c785861f1a9e2c1bd0aa20b3c9e1c013002e26529e0c551037a0b3c00a53bf876a3dc29dec0d31e0128864528862809b216402644a78946288425344c5809e13129ddc07308e2164a658c367008e1fb4658812898330d9c0238c18a7730a6c17353b78b5e4d242cb53b584260cca9d9c3330662278411d93a2a763085496986b2828318ec0a053af86060c044ca53ad8a4a4eb420f818d00e60a641d283a103560c1c3038166a75b149414f8073030e4a541d182bf060a0b9c39c8272a7571c2c38381f704e128463be8a10a4333dbc90c53a987fa20ca838c77520e1281650287e4a74f03c419853a58be2172a9d1c3d307a201ca6c2cd850bc94e862b78d771b0b178c0ad84e900e5336646e887b0ce636125f9cbf319b2305a9cfc5b10d9e3c229cecec3188a28729cdc36d1d394e661c5838705f20bec1da83b316f94e5e1ea87d5065e204c45a82a30a4a1d6a427c775109e223a9cac6191e6d4e4e40a88110e9e432291ac2130d6532864ea89d3130e21ec1be86ec814b26c44d78c791872320405292350ee2328291ac3eb23ee48d443592c6814b26bc61c8c81136231e48fb8825188618bc4358b5d014a4b1a9c8c78b00294e2e3e9938b0f1a1e2c00a91d987fa47629c7c04f097d4e361358014a7171f4c9118833037a18f49c4c3fb00294e1e1fa8014a70b189470453838f2e20e29c0c3c326ff0f04039537d85d6268a9bdc81926f30f3c1e68072a6ef205440883cf0ea54dd62678b8a9fb7024c7ed537387f20e829b8d29d06694dbe244862916154db63148ebaa6d7122478b536984c60e829b3c353066640529b2c7870f12004a95dd2bb0d021a0c4a852bb8e0e1c341648787229100be01792baa58700bc96152c5805e4b12969c02f25a54b5e01792d6a56f00bc95b52b3805e4aca96ac02f25a9205e0178816801b00bc00650b7805e42da864c02f21911d4e01787528dd300bc3745041805e41027cbc02f1f2d40c601790309a1b00bc6864447805e111a623c02f188d3d160178f44a01b00bc8064f21805e3c827a3c02f1e8d3ffe0178ffe9ff700bc7fd4ff9805e3fe27e1c02f1f853e660178f98802b00bc00a4013805e004a00bc02f002d3cf60178f3c8eb300bc3ac4c65805e31927a7c02f1e9d3cde0178f369e3300bc78c4d75805e35d26b0c02f1ac133760178cdc98ff00bc63f4d59805e35626b4c02f1ad1358e0178d6298bb00bc62e4d5b805e356a5c9c02f17252f960178be4979700bc5e54bdf805e2f7a027c02f009d2f460178bd080e700bc0394b8f805e2e3a3a2c02f0e892e460178b90a6c70a3c9105277874e0e840da9276a6c30a3c18b535f805e183c3058072a6bb03d40c5818d220a1f6c2cb49f18cd627c29adc67d0cfe267a9acc02f2192204c9abc2a30669451e0178017228d3c8e01786410c863c8a9aacbf516e6379c3e6834ca6a71f443e9933ca6a3197c331851d0ad94d3e73c8bb70695316e62d9172878f00bc1e34291805e0a44882534d854a0a8c19b534b81e20dac7e35149805e005c8a44115817604527cfc1bd1f3d33061aa822b0cd2081c34a896d12ee2fd45b9885511ae475c3618349069a49a41238317063614ec0d2828702f221ac66051e3a3c616929a4c02f0c2a18640394827904e39548eb53478e1a1c1c1648270a68b00bc00a8013002e25329a0c70726821c2a9a1c7d110561c1a9a0c683267f0b1c13852b1805e4ac44084d65805e359299ec02f08de44bc35686b114aa14941518072a6771f7c3fd533989123efc77185a690e300742768272828300bc27480730c1205542f240d7971220fc06b814110e14cde183830512b5435e0d990d6a66b1c5456c533383021982998c15b074d4cbe1338708a65b1adc56c532b95b62b5c11b8adea54b06f4952532985e63cca993c22b045a082a992c1a307154c8e0ea8662a643381445b8dbc9883172c2e381a318814c7e1fe83fb22d94c761728422a6370bcc5ab44d185e6134298cc02f0f861f04172856918ca317440d53178372033298ac7110aaa1f02989c3e705e60d42988c56d0cb54c3e0e6865ea61b00bc32881d31e6e1f1a05bc0b702994c0622a8f1aa5ff0f9c97dcf3313a620a2740ce811b2d4bbe15083a083cb079412d52e3a5b22b8296fc633104a06942d44b8d805e13c4274815b02c601cc5c6808ca5b31dd456c52a58c6e45b2942c10d21d535262dd83711a91499e01786cf0ad616dc1de865b06e2013c2a184c5086a2f8292fc455260d491e17991e8a4672b3c1798acca3e3145c27a51e99a9a201289ecb0115fa2ae45398ae314762a32885cafd040e2ae252eca5d156d43b62f585e3030e0592871cb010e4a2bf286bc0c302c9422656d8ad31dda2b4282fc2690741409e8888e789fef1e3c4184fe58f2220ca7d5c2cf0f2d3e4e175810d01be0d5c5d288db11c2312465788c10b0217b45064b9997322e92783c02f002a005c00989a480830b34017804083cf0c2c0f34059903a016276ec6811db938661758e189c0f1c7c7034795805e060c03947938f2602543ca4d238142348a781c7cd254923e61dc88f8800b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x502e7e2940b167151fe7e28699100e2bf41d88ad6a8fb51f43419474a8fb02448dd856f003a00649ee816505fa51ee037937ba8c211d28ddc275003a46ec9bd867f0d524feca3d801502c206f42f38f1d09d209bc23987090d961e62a3dc305059651e613481f8a7f70ffc2008014a6f746ec13a801d088a35e423b93fb26f551be82c938928de20944ea89710d223f14a05cb410e262d1a9fdc1bd270d4dee750830507c2502c2f385e302c20e743eb801512860ffc0fc81fb26f61b3c9c4905928de1a549fd896d22462d02a37cac116662baca34d09b1caa3be29fdc69512da30e411b909b16794e265658b4f16862d2457a8fe7045625b45fa8288a377007400c93890fae1a7423c8d7900de46ec2f1538984ea51a425884b527121aa436686cb28de3c74a3a93fb002951de54d8b77153d51d616782c70e1151be1f0946528de18940de801512860b1c0fc82e906020feca38882513aa328c80b8ac7160651ce0028adca8e32b2c5a68ae106c62b2c5a68b7715e951be2f38155002a250c16381f90fb6178a9c4c27528d212d400e844508f235e4a33806f28ca01c400c801502ca0b3c38393890bd21f4ca378cbf043d51be40881fb07c24dee82c8ced0f8a4dea676cced16994dee9bd8b3aa8db25b45d38c39136e2094a35c7e7169951a600e847708e619fc354806f0a2a5196a329467837a06d42f35465803200544a18165058e17a43ed81f8a8c70bf42cb545b960e2bf411b8b0085fb060c0b2427585fa09d4a1bc093012a100a891cc39213537066e08b1684eb50dc2b782fd012a024c00c864116d2178c89184e10a960594036818304ea516ca30c4b50b2d517e1768cfca8b7007423a86a928b5517656c8fbf15a1516e33f94250faa20c2a1bc01d286e13842a0854928b311cc25a865aa8af19c4360545596962d1c5a08ac915e6514e3b294458ce23222a21cb1f15b6370c556543785fa18dc049801d003250a62f3940182ca01bc0c08473096a12c432e51078c82179a70dc62528890bf604a830505fa448c1ce943705fa448c1c888190ade5004182801d07c2111470d86cf08ea01c428a8ea12886178c312942903f6087c8839451289e41644b88e530d2a512aa28cb1715962d0c5a78b3b15ea2acc2448fe3045604341ad935512d950a62b785e30c4a3a843679123072220641ba809507c250a43e88d5f286a41142d3c5a71e9a513e4ea88249e9b25c4729944d2895169e2d38f4d15e9513682c9446a8972ccc5869449891237faa23c6951fc62b641038ac28b4f2c5c5a784891fce4bf42d34e1b85fa448c1c8881907c211141fc8e1b0c4a15247509445a84e43c46765441967e2cdc7f18b4aa87b102c3e3543b86d6441270dd40105fa448c1c883f902b60e742b785e309c201cc18282e50fc2386c1534ced967e2cdc5a5909b19da3f8aa13cb4d169e1f945df8fe6a7fb4154411537ba0b2511482a87c522810bf6a00801d05fa1b3c364847685fb18dca0082fd003a1b2c23985150d5219fc1828095284e179a17ed401060a007422284791af201bc0388ea1287a1f5ca2182fd0bba4dec10f81eb077e0e9a9bdc625060a0dd404a801907c24dec40c942128754dee182838f28490bf600e94011af2510c222847900de50f43eb8ea120b20f849bd85e727fa0e741c8876305fa07eca209445904627544b88ca30d2a1f9459b42fda0b20c1400c83e1284207e411082fd287350e45a754438c821e2c9fe543d9d4217a42f183910c4a1904a1e5441969a1f1459d543f840e1f12a1ec30506ea00641f0881928761f8470d9420a8774164a1a9439104a27544b88ca30fca2cfc7f18b36a8732d345658b3b1fe23b4c5705421866a24ac07d5401860a0254a009123073a5084a1bc67f0d525092a10c637284150c6115884ea8435084a00856f22460e440ad839d003a00642f184e108ea01cc25a84b70b2e50c4107907501f150d659c8a5b15262b245798adf19830bac6605433952e297c5658b3b15c22a3457a543181260a9c205840f1abe4bac07c542f8d8a1224587513196922cf4a158775226150b65a4884f167950ae2448b10a8530c142f49427873a509282cc66920b1509611a81f8a8472d3c4278b40a8431b4ca00846f0db1500631b9401283f12d4a0ec4b10cb550061fc801d08e6500428a8ea10f25506e5a48b3d166a19aca0cc82519da1a42a0bc6370bc550563f087dca8272d1c5a78b410d6e2ce2a08cb1b164a2c7435b8b1ea81f344c77e8b3ea81b3b0c55e537ba81613849bd540b8bce0e4440c54098912409aa03c2eb069150161758b76a8070bac1905401803a11cc28a851b27ff12442a953fd8bc615bc23c84770a3612a42a953fb8c7606bc32e44af895e146c23953f986b24aaa9fbc50722a14fd60ad818f074d42be30192ac9487290c6a583ed215d4fce5b08348a2ab45544a9533180e613a47cc41b385fe1c2439d8f37078e4cc2061c1b30186046a9f8c7130cd62ea29f7c489093e305444d53ed80de01c41ef53eb80a204f2611cc2323ad4fa618383a889bb15d426e53e787c60f945ae53e5930e25ea84fc301060a2b841d88b069ad3427c6b453e384521de436053c3802a4f0a9f0c51b0a421992813c671204d4f7e3928e10a4f30f6c93c53dd8ade448c78e85e8a7b74ebc19a49db93b6166a9ecc7d11f32) (ReplayFast.packedGroup 6 0x52d29bec0130a924c262bb93089c4b18e41ff910b088a2d4453294a30bc6179c9558017228e1f6c1c889a912d61f944d88d3f019e0cd49be916c8db7204488586db0ade527c2d386db08e211a4a2c910b0d5209d41f08e2508060234a3d941b0c4a52e6a5c94d1104a274c63c87e5279f2c0c59f8b4b168a4f3c56e54d1969a52cc3f3541b8db65164a0d54c596862c5c9478b489c4b169c36d847108de15bc234945922161aa413a83e108060b3c161808d28361894a3d94ab0f8e165c2aa80e91c4a5146a2894c0a8f74e8c739c3031ce5506e885947b08054e1e4468072a2ff2c3c561941b15551b6ea2c910b0b4e1aa434e827507c2100c04a94931e3a4e1c36486cd0db61f542f4813f05fa49048bf46db8db65314a67d4c929955316312910b0806025478e949307c211141b694c52746119c04683032482033c073920d28fe20944ea893d0b0553365a08af31df22b2236dd10b0806524c36d4f3186aa3cc2a65cb0716862d245658ae115ea0bb4190517fa2fe5326a638f2900b22bfc5718ab906422c02a63cadb159e2b3456c9497156945fe5838b4f15c24cb4176917ea70f51643f09386a987405ca3954b9936226bc63c8c39104a2c1ca5c8b4ea70f51642d3827507c2530c312938729824014a28d01910494e1e13a85a728b2530c8858403012a3c74a4986a9270e1b6425a84b108da4e8ca4794c4a70f51648858403012a3c7413a94930b4e1aa41f084450d964e1ca62835306d65142712cb3f16262b1c5788e25155d531619b82fd0bd1530e885840329261a7436d52dda5ba2ae2a60cb0715ea0bcca38547396062d34a398ac6a97f26544b5907112cd44068808ae0a977145421b8472a9732d0c5a493cf15c151662d3827528b215bc237847127ba52e441587df105a178c78e854114ca0564039888d0db152e62d3869d04ea52e2a2cd10b0d3a52eca5c882d0bc63c7428a84370a825162a5ed3a3066952ee2ba857714ca18e4a1454b98c721b6aa5bd22d0afd52d61538072a92b2c145a7805915bd51fe5a18b1725222d22a28c62528321f9c4db89af123630e44128b1715962acca0dc489233d50665a68b3f162633e684d84891caa37fa4f5ccf913d54dee57f871516014cb65a187151691483658e8ae716122a94a448b1ea217024c78e9466a00b2c0c59f8add05da307e338920c97cf307c4fd46db8fba17942f180c914c9169e13a83e1088a169c2b794830db64f740b18391103229942f1862507ea0fe45f34d718eea20a25f3c6372786005ca0c4a659e3a10dc04746db9022169ca41856f04ea0f849bd8a6508065254a4f862528161114a0d86db096a11840468be7253e504c41289d318f227544b8944128fe5234189932d15ad29969bd85a729060f842228403059e0b0ca4a87c729561894258851b0ca211d4a5a8a65019e0bf48029045197e1feca288353296e3d344ea882920aa51344bb88d725b23ca46b883190762442aa5ac5a729064dec20182cf292a0b0c3e386510c4a52d2a5bcb4115e62b7c5588775144a395c41454b585860f842228ced28820d4c211938721e252ce57a835915c15066783895312d619ac38d9418a9632cec5a78b171fe24c1aa4fc5ad293e165aa55c64d0f8d527e17e93dca92b169ca3dc56f012a3c742f1537b8b4e15bc9ee81b505fa4dec32083fb002e004ca3d8164a8df2c345758b3329122aa29bdc5a727ba06d417e856f0bc6145421b937a8b4f527c53c85a69fc3086c15345a7a92a527c13a83e11fc2169ca3794aaa95f18dc00b546f8c4a1114a3754ad8026007aa55cd7916a2178c2ba94a9934a45544ca45a784ea527ca4a94a91fc20dd46bc946728c60f8422286cf08ee11ec0288575002e01c42f485e30aa2086431287c7081e357ca1e80c3043a50d409985a6a9533f841f084451c3635e42228b510bc615d44d2899f294f25ac4a987e5177e3f8a7f0cd7928ce1114a5192ab002e004c783847712d6254c38d8fe112da2e9c5fa89b70fca451c367801f229252961158288a8db2d0c5a4947d162e25b45fa8fbea88351b4a3e882513aa328c3f39440a93f09d4a4a8d7928ce100c6bc94a3146a527aa51c6410bc652862ba8577011d527e31c85e6946b005c0098a3508f152762228e1aa92b4914a4a549b88121992a4ccb4d1a862cec5a18dd1169152566bc82752926178c31283e1088a52541fd946ea53f2d3494f8ae085fb02f417e549785e60c82a4ac2c3059e518c3e354938aea15dc04654918ff6523e20686649b9f2ce45a08dcf168d52367e28806a91708dc5a2547d9fce2d3aa32c47708f6006c51a54638962146c23d538785860b3c9d1851b0f8d46ee31290f0928712a421a847684eb250c13a91bb29064e1a67ec20f054d25fe36787c70a3611d24a1c2752376520c00a82c3058e0b3c2b7947d0cfe1aa4237870928c63c749ee85e328ca04fc0c28181103225fc4a14c8f962a2d045a38ab129122bca4facac516222bbc4fa8aac9287250c00a82c70cfe07e4167830105d21c2416183e10c7218942d7864d0f8e522c3f28cfd135e323c5a7548b968a2c4c59f8af1155e52260869338a90f1dd46564cfd8fca26c44d788eb187220945838cfd15c1521658a8b41251e2d1aa41c1bd036a35da94fcb3b16862d2457a8359253d52060e98072a8c715bc00c946327b9)) (q (ReplayFast.packedGroup 6 0xa9c9d18efcaa072b2c5708d8d156554060cf94b908c6040413a86d9037a18dc32493c7002d53fe304807293db52e44f68100a97309d430194b8a6f753e49bd8804a973040413a819f0d521a742908d5d239a1b2c31c86070c4a0f84a5c94fd8b9e0f84a0a830106065342a6bc7e51699040613a8101003615d4a6b4efda92a537c77e857f127224f461c89c729f2426c57f4efd96863bf45a454fb963a426c59254f99d4e53de56d8eaf15b128565818add07622852a7ad241274603eca79c36b065d53c65908b03167e2b742bf867105da48b250acb2116062b1c5578add01be0d841768a14a9db53b44048b0516462d2c56f8ab129df0bb403354ed938e27046518c390fca208c5a654eb9a262c8aa74c19103260cd2080c2750c060402a72c10d15415176a2e8adaa9832d0458a8fbf168d4d3e086934e8203067c354869d04ea14846ae90fd239a12c436581012981534e6898af8a98314841f094d329ce53049d1832f017e5392a73c40d0cc5534e1f094d329835324a6054d387c24904a6994e586025342a71c1f90119537e57c8b2500b22b4a080cd5902014d9e5da94a498c331842bf41018a4247343049367020215dc99180fa8203522c17e85eb1e3a152c331883103aa103420487d5065e04029b3c5210c1201cc2f683e1088a51541fd8663081a07542078409066e0a9c13c81f526ce2c845788add1f262aba9b3d367202e538c4d88c4929bd538e40494e1a9b6271aa6fc57f298e0ec457c54d38606490236dc551002d067e0cf827529a6174436d81bd0c0614845f0930b003a3adc00b54d384ea180ca694fbb84ca00543418fbaa9bb2ddc55c5183960a2bcc5a591831591536e46e8ca30fce2c0c5638de315e1067e13a8603033d4f1e16793c6a94f3c1c7918017002a004ca5354d7886e53522d3d40b0b4d535629f85eaa917024c0da8f1d0bd5510659b8b4b1b0e2d120cfc2750c0e067a7decb1b1a262cda696c975174e31544db87e50afe2c820cfc2750a4211ec5f094631af211147de94d5037a52bc31285ed07c2067c367938920b2522c5a38d2d1b9d067e31283e1033e2ce45a08b4f169619ac564884f288208e43e2419f85860b3c31285ed07c21f1ca058805033e5262a6ac27529a735e45f0801b0a7e15d42f5548ba8160f848e854838cc610343fd51d1a0b247429fecb231a262d2a8e8c805138e27044b88c3928fa1a449fe4fbd803614fc2ba85eb13db06f432083fb002d169e65a8c79100a373a29fc187036a059213ac3e104ea169c7de89ed0d3a1aa4a3a91d108d215bca41846f08e25184a45937d011e4cfc364856d0f321c24133839900e634043f7853f0b2d522ea30947516a24e846bb808f04ce0e4438482a70f6a1e62a30c56f28c220bc416870907321f72a30c56f274235dc133839b0e1220ac68051d18b4e27b434e94751f7a09d41f094db23a206f49be94610d9a118c8855461a3a206f47de85a713da1a74a3a94db04ea0f84a5d94d50aa2005ca6b933ea3a3536c2d389ed0d3a51d43548fbd04ea0f8426e8b51236e522c047899509d252ec8e686cb228e018c00f50f1878e0cd24f6cfbd29a615bc4f68819079a0f3c1c891d100e527b6a6d94d329063ef4a3094dd26fa169c13a83e129be11844a98995134a27b44ca808f0c4a43c2a6fd48326fa18942b783e123ce53542f487630aa24f141ce80170e1a259c333882913aa394c68154dd87ea3ef2a19d43316915186a6994830ade3ef42d38275088a13745a893a11aee178c0468953011e01c4133839123ce206425a84b11e0e536c4ca94dd0e12199c2cb8237003e1b3ca309146a9bb2654046808f07c21d8ca6c8ccb228d536e1fc8fbca9a73ef42d3827507c235e4a339309236e534ca6a882f0aa2005c3128477011e527ca6cc6cf0f315356383870b0fae0e742f454d3859e2d5404651b78bc6179c3eb839d0e193ef68db94d32906169c34e94751f7a100a99fc01322153ef6a6994830b4e46dc34e827508de11c431c856f28ea35dc7de816500da060499f870929aa100aa6bc6c90f3153562f184ef0f0a15b433054d38b4e46dc34e947504ea534c0de8eb7002e389436681bd0026005c31283e10c72527aa69c5a7236e1a7413a84dd283e38927dec5771f7a004aa45c1b5011615dc2f24e25a976389423951e5830219728dbd1e504ea169c8db94832916100a878d0f1228d522e13a85a7236e520c31c941aa8c3005c00987c50fca26c465a86910e4a007c4a8820722da03dc9c3541b8ade178c2f291e705fa51828f2c2750b4e46dc2b782cf058e0b0c36d8b5523ca13a404684b50962165c07780ed00e6086ca4d82a6a6832cdc5a6948b169546de6bc94670db628d4a5085e31d6e15449858071268128d66bc8a35002e17a423c87d71c4b01c49a346db859e40449a045a784ea169c36d869d07c23894234856f27ba51640b1839b0fba20b488586c929a1442e4ca8625236d389613a85a70d521b6ca0d910b07c2389436486cd29764c241fc94d10aea005c31b9458a9a3269c4ca896b003e2544a5ad4a52247395484d4e2584ea169c35486db2836442c1f08e25224618949be94af293f267c8788994a2472d44a2c8575133e26544b587e5224626ba8dbd1b7104951665a88a650bc5506e04a82c70586524c78e93090bd202341c8815b08ce) (ReplayFast.packedGroup 6 0x554c2f1556b95ca2bbc9478aecaad318e4aa995678f0a20daab2cc1d13e53e9e0c28fa6aac712246f355619b322b92aaec0850c725574aafc7d31069557631c85e3283e52eaaadc1111ded55661798f16a4df063c937555780da05640468270aaab037c69f55539e3a33b432088368417288410555519a7e05ec68954a7a94e2042aa7c2f315e155360878ef6817702ec01f554b82ca4e342a885e6aa932c6ca98d5311645551eaa284e92a521c241309522aa8b1c1c164870caa872bf45b28aeaaa831dac5778fdd160145560098f07002a45549e14d439a86215e0098856aa7f54a404648579e0e00544a98857003d54f65918adf1b862ac2a9dc0910f3248caa9cc79104c21c22a9bc15f011554d641c8ced0bc554ce575823715dd54c611b8b1eaa3735e431c85e2820304049ee951b0b2d33b62a58f1c946b1b4c6768a350fae15bc5f0847908ee35e403887070e1a4d1c3c3938d2a5f18eca0f54dba9b6275251ad4af146a46748f384b52a5b0734833552b8c7635daa4ec3b1159952061d88388946b527467694810ec61e249b28787002a4f0c4a8899f146a506c3128cb92a4f0d74955548199da1b5c25884b52a4e11ac833888d290154a6341938d0e11549e23c8d7900e21c1c3858683291609c2a92c68304ca1c32919c15502be48cc039552380e609c4076808caa43178ca8d85e8a467431c0454fd985fa0cd273ecf29246533b6222949d1fb215bc2bb8be108f211dca318d79096a356c0378ced0bce39f40b2551f86d604eaa8ec3e715cd3f666ad8fd8aa3706dc17e4fd9a93a11147ec8ced8c4a33b2a13cc391ccd33b6a138ced0fca26c44d78cb518725464a3e8824aa2f0f9c578518fa31e2c12a3ecfdf07ce545a7ecd515295e507a4f4c13d13d23f625accb3b16862d3ca3e8b591b2d54665828b4115e61dd45b25517aa2e2bf27efcfdf15d5545e7f18afe9fbf2bb48018fdeaa2b479c23a85210bc533b65818af107ce33b2a7dc20715bd529e3068be0a93b1b5c25a84b104e9522e17187c6a3a3190432194a68db7004c0b242758c7252bc32d41018bc6506c0498f1c810b0f8413a852102020214a7d8575086e10d421c86db2916474435484630d9252743c994ff07ea005c1e08d5f0c6e17ac2a9839d0aaa0a9c16995151e6105ae5888ac515de05ac5565515aa22208c72a9514aa231daca8855159046275c4ce87a92a272c446828b3caa231dd459e4f319e622b828e8c2750c064742a82c36d0661474608094fb0db615d4a458439086e021413a8521088a11ec367949d0bda0f847b691d0a71318dc2a951d1a712502c82c91d10b4e25eca66549d8aea52743ef9510a9f709d4290808529f61a7435495049e632c5c5a48af516862b2c33884890eca0bac79854fb84ea52be290860308f13a5682c89c7139225c44c5869116663fac59a4dd185fe53ea1c6c6c90d9e11d2042c0851ba21aa408085750db6522c21c843704ea1484304807307f21f843ee839b071a17aca578e1b858e0b0c1534dd18202021436d8e1b1d2a374236dc439086e15d4386947516aa0e742f581bd0db5374613a8e1b0bda1114696951316362c7c6e88b1caa2734b47de8d13167e37445a25441966e2cfc3359440aa1b1a445d38cb5139226643d28b471b2e2cf2a4ec3ff0c82005a70dc085087210dc08082751c364d7ca8580851c3609d43068439086e15d408083e107f25274a8655118bd60e6c3ee550b84ce1c3270dcd5b0202021421b843528c6542c21c85751c365436a8685eaaa1f3184592550d8736505270dc101010a10dc21a94632a1610e422281bd1c3651d45aa8787002d386e1f08e1aaa170ffc20080170c821e2c2a9408584ea180c042548b837a522aa7ed015202e26bc61c882325b2426c561940515d951c657a8ae105d651c2a7dc30504353eb6320878f1f5953de9308b76a1e31e143844eb785fe43c2042c27521fa0404290844517c2357434e86a9096e12c43658eb70c1201cc0429477a8ea099c384870d09de1e62042c6070c1217b41f094fd296a515480a9017136226bc6248c79187253dc404880529f64cb4412862529ce51dc0ea8084a8ef161c18780df28ed53f696b94fd29cd52d65a68b3f158e2d14a5a8af0a6872bb438a8aeea01b2e4c1e6900c9d6f0fe4080419f9a2626a2080c2750a42067c34e86a9020251d475b93432a0b180c8e64eb7803a27b475b81bd002d4d0e9a18101033e1a74a3a82750a4254142b785d51aba1c1c38686cb0f32528413294feaa0b09d43018275268604040cf869d28ea17b42228d5d0d96100c3f08efd29be344ca3955018ba21c1c2a88798a1fb162c87e53438202067c34e94750d5209d4290950513da4d0c8e687df0ade183c2c5935f0fba54241fe8fbb2a0154263ef8cbeaa0b17444178706a68704040cf86a90d3a09d429085ed088a27b4304860300e6357487e84b1268615dc2ea870d04ca26a4689899ea68701cca8283fd2685541e5818ea715b94d0ea3a83e11f764c8ca8087dd268613bc98f92ab00264a6c7c989a8aa0b4c8c9d194e7065e0cdc18180faaa030c247778c83002527b62ba89eca9ab31844d454b986ba2dda77ec7dd1fae0c0c04549ed803613c4a6a4101833e1aa413a85210bda0f842228101037a52e423489ed2a021b2431b86090c0e005c03982c70586))) (q (q (ReplayFast.packedGroup 6 0x54842f493b300323fa27becb3b160e2d3c5a48af50cd21c941798ba8825f04bc3018f7caa8f39f45828b4715922b7c579918f04561dac5b283551cb154ee1f68b86aa73016456d8ab5153a2b34115876b06b60f9c72c8b64a9ab1f543f883329efb04bc238856f018a1b3436486a90d3a484ca6a8f7d0b5a53ac2cb4f7d8b5a15bc7be8596a0f32ad472e8acc9efb15bc869953b1aee1894067856d2aea19940e981d500e603e4009954728021d8c1d58e7d1efa20844ea88d120f2016418c8ab906aa2b8a83cd07915a13df65658b1715c22bd4559822b008e0d547be54eb8ade54849ee8f1d01260bf2a6ac12f08e20314354836d27460cdc197858f0faa32fa732d54521a63992097c0c50d9a1b24354869d242602148e68d5d2a9604baa55d1b307623632097c07100de1b346ae86c929561b34a5d8a350d921aa434e836d066654843e9857701f6305c097842105ce0afc16081f92925534e2dd8cbea95753246e0513da27a2b3aa3dc20719b5503e04280c893eb27d456d5213810a03240624fbb866a0cbc1b780fa946b1f6c2f4919d1ddd03263ef8f14818b031430380c5146a03243658fba942b51eca5e8301133d032606480c50bda28d450a8fbb169a2d143b58b03088a11bc5908af116ca275449e857e942b03240628a35142a3eee3018d5c942b14842f686a9088a11bc50a4fad86c632e250acfad29a6285406787e5136226bc6248c390b0e2c9458f90a115cd28569d18a1529793eb668994de9c4b07241b94a15866e0c04181835329a9032606290fd0a4228d4354869d010a11143018d5d095212c436580c90c062c845a28b4b0c1201cc31c85ed2646198c41a81cd0faa2854a0793a3066a54e47d6801301f50326290860900e6180c31c85ed088a0324a758663106a1f4c3ea81cd29a61f944d88c791c4a554ca7c8fd90bd53896a9c8fad1f76004c0cf40c98c0618e429085ed088a0eac9d19323202e26c46248c79101254f2062d213146a111406480c50d9638942b794aaaa33533472a9518a95755f4a55957d2b2e561c80b9593936e2ed496e95932b1d565eabe87e5136e246c5da917f2b264b72acac10d20d1564e3f289af187226dc5da8dff21360f9c2448ae4ab2339545b2558f95fe2b0c68d8aec9c4b032451a80c524261b2c6e08e25297f2c0c59f8ac715e20bcc77c8f358ce24442712d213019228d406286cb1b8211cc28d8e25010a3ed43128637297e0b8c3e3876319720d4c79a90069b832c1c5a18acb15ea0bcc11586711b8221e2ac6c7bf0841562e2d781d50c4a197aac4c6370cb5561e2d792e8aa5f179ca978164ab0b2cfc8388b12ab07079c56e54bf802a004ca5f552f8aee178aa8fcb07169a2d0c5658ae105da0d8c4e540c59c4a032490980c51469545e61490b8a9e71c543d2538d8666104419a4fef86a60cda130cfef04c22bfa062d38d2b02545c23686a929924e8ca8f811b02320314a7955179606545ca5a551fab02532425b84b52a5e0754a8f552fab025444803952f197156065a48b4d16862b2ca298af4aaff27acabc557b9602016456d5335a66a2b6aa97c625283d38960648a3501263c7471286cb2a5e55eaabecacb15ea08ac5a68b430fca19c44db8dc1976a3702abdc0931e3a11cc28d94c2aaef18ec2f355578fa64672a97c56f23394e369c694ab2a2255ac3f289b7135e2ed461c8b6515fe2bdc7df8b00a98b26dc559891b217152ae581951728314e36a628b4ca6cb55044104e25aa5e1b62130ce13160103269098a350d521a7404280c91c4a15bc23890d3271a09843c49365255600549a293c32292346c4cf42618e1254a41308d772956223414b82e52a47194420f54ab84e2548c17194ab0b2d0986aab8fff04c21b6a9c6ca351c4a11c4064863b1aee48cc0d587b30cc1389651a80c90d961a74a5d84731c4a1c1c386851b0f0e530c9c6545180b25142a61c63b0bce06ac33040c981921b62a28cb65159950a607993b6a1a713bc869540184c245be16f82a69a370bcc184c35d22dd032651a846f096212d4909869d088a346ca149417019218943f087dd05d20c24181801329be530ca399015055226bc61c8d0f28a2550465c430985d21894a0094df29860c244d79529002a30e4687876305522084a399451a02a34ac5ab94511a7e168c2d09137034a55daa00d3af060225344d383e72215032651a846f24261a742f294010fc203243ee5429896212d468d8a3508de484c354869d0fb615dcabd94e309de18dca14557b8aee26544a6899f003e254495e835d23dd538e9c694e2a08713bc821553baa760bf21efc29d07bd55e68c69150aa9752ec2398e250e0e1c34aa2806f0032552c0498798aaef2a5c33a8ef6aaeb505c31d953b0bc9505e2779416a9c71c2402094e30f31346e31d8d1aaae717942f486411e3955b61c181a1029d55761908a9aa6672ab4577942b117d484e04293330c86557c909538387120e1415a825aa42702149998643146a55749c180910d521a7490985e50a2a057c919808b0e0655b43ea9424aae31224362556da666190c0428834a707190c04880931e3a178c3e99382aabb190c0498085106a1f4c90985e50a2a3c743c29232a66728d434e80852aba15bc238846f0c7235dc2f195692ada2da42b6956f26660592ab7c01302b254e4039556d8c72) (ReplayFast.packedGroup 6 0xe840f889b503ee51e24a1d0b30bd24164a1c815b06ea11141e080730756189463984150f8e1d8ca1a8943104234ec4ea8d37166d504e062940f060a00fc042941c9fcf562436880c5281e00fc04294fb216646747f3941310313b86a888ee0a827031401f80852b12503c36894fb216646741e28fe78c4a0c1422294131fce52341d592ef874209a431b80149fcf271c4e0897118723f9c8e8d51110411b46368940f2b121b5c25892ef102211148e8937f8f1a522a977c0c5060a00fc042953528861f4413192ef294d1b46062803f281e562404286d1060a55cc0b094fb0c82005413483a102b6546c235937e9d2b3a54a4655898d3a1aa4a0794a7018a00fc1829414aaef0bac03354fb860a5076a0e9442a94f031401f8639060a178ca218f1d04c60254a1254798c6e51e2a21c5e30bca14540ad8072a81f00fc0628d5d28b218948599309133e256c4b594a7250b0d644d352258fba47ae1838cc0a3a700fc0628d851d2f0f3440c4cc1933e256c00f899523d625424a1cb3f16662b645618aed040e49d2377c355008e0434520452f9c261d9c646427584c607e201fc0c506ea357422287d70ade15dc01f827508ee35e4367852f1d4255144ad8953006624b4047808b003e25449558a8d198114be0628f6d0a5e15dc13a856f007e11dc36794a90f26250c6bc94630fb6031404295772712455413483a90bba507a297d40f007d09d62b7803f0aee1f5c06280850d921b34a5d82750192566a13ac0c51eda1f5c01f856f0d52473428d86cd092252ec36480c51aba0214222852f0dde09d2730d4c11cc254f265dcb491596500c57a42758f2615bc3ed87d72aee4e2400a947904d208840f883a90756177433081d504ea2b4456c8a9d159a1224338928484eb32ec58e8ac315da2aac1aa82749977565c1758671113621ec62a89c728863e0ca9e46ef8d921aa43ed87d30fae1bba42fc7151d2e3e0a377c8351f4a19047fe87968a5f15dc4ad8967003e25ac24492bd05d6409a13ac2eb212d00fe2b7803f08ee12d46bc94630aee1f5c0628d5d04ea14bc75095450e0e267c4ad808f011626543b1865b27f232ea297c0c5007e14bc2b7847900e2357423b821f096a35e4a3190590dde55dc42f4d2ba9f62b2242fc7db0fae5624ad646ef8aee11144cf895b12a650fc4a842758ade11dc25a946304e914be01f86d2896f26c44db8c79130e267425b44af9a56280a01fc0c50ade00fc25a94bb2aee15dc3eb8d5d088a12bc4cf895b12ce0234480892d011e4fe424487eb257a26c44db89af05d6246c5da8d0f1346127c6cc8de512d614bc383876323a512be06286a9007e12d42b784af297655dcad844b79f063abc38a817d0f4a1bb437782870cee217a01fc6a90aee15bc6ae80c5088a12dc23994bb00de03fcabb95bb133e00f44d4895b007e023404793f90fd626c46248dc3244956ee062856f297655dc239851b2b631f6c3eb86d92b623ed2ad2c9870dd92f2653c80c4896f15bc2bb8445179212dc4cf95a5135156be1e18072aaeb01cca0ec3c126d112de25b85771aba11145e4899f1352256c01f8d3f01be4896912895697931f6c0628085283a18dc31d85dd179200527b1c26f07513576062808505fe3574aba85210b224d7c1e38f631d6d32765878c9d22fd51bea378b34aaeb3574aba85ad1aaa03bc07b8085019215bc06295bb184a56f48f384752a2a467403886372b5e08646af55af85fe56baadec2ff08d61b3c1e3807326d252a2addc2ff0d3a1aa423887dd0fe24b5aadbc2ff077e50eaabacd5d018a55d425a858f2b6e1b5aadcc625133e259c4ab89a7021a3d0aadbc6a92b6b11c475b55b38eca1c5461755759aba0314042856f0b2e55d436b856f0b2e03bc07b92e905fe12c423595a1078e01cc1d0826704c6267c4b5945912ae25444ca862506ce382aabac0ef01ee15bc17f86a908e24b5c1e3807306a60e841338263133e25aca2c8625294f18e470589949abb031404294a70a422f846ae83c70d9a1b2c64d81632ae956c631b95acab571f4c2f1559d98f25232a53d59d018a0214a5395aaab5f00541348a309a7734ec7f155aba61211e4038806f2b565082ad6c01528f23ff416087c69a87267c046808f0116350aad5c2ff043207ac51855a994e22e2aabbc1612aed569e59b8d3f163556960678d3eab3b03143548d5f2b39565e577959715e551e6a3c8014ab3b1aa40628085294e4c24ace86cb08e601bca1055a3976a3be2a10c2ff077e5082ad0c6390cb5567e3c29330ab3b031404294a7261255d436c559b9d42023caccc7072a8a1e62acbcf83138e394c144556baad62bc2abac6a905fe11b41e38eb70742326c3ca826704c6267c4a8896b003e514c4d354a785fe14546bc83c70d520e8464d8eb702c61e54133826314c9031609794a70189552e2b795210b2d4ece3ea87f129aa0a841984f7d80b22b5a062c0c5276616b46aa812f295e15bc7be86cf24253df606293b30b5a355409794af0ade3df4909d1e72a413df606293b30b5a04bca579213088a12c47be93b308d603142d68d55010a03dc039836d274632fc20d87d505360cba9d9d3b3018a04bc23b86cf096a518c5f09213088a3df633281d51efa551e73e95472a7244f29d9c0c5025e11dc23c806f1af2518c5f084b506da32fca0f87d30faa)) (q (ReplayFast.packedGroup 6 0x1ecc7d1438d807e10dc2ba838d0bc5474e9d18fd9066a0cbc0aa836b01f537665c282871bb13f669408fd8a2df033ca5e516586ba2b9a802c6370c76005c171862521a610849d183532a3e459458190052b062b1a8b2d51f0fca32e44d78d0f0eea480a6e6cae71b9a2a921c6c03f071a02148b786d3010a00fc1c69164a2df118c36c9165803610dc2ba85e91fd206048ce928121a718dc00b90b385c6107a82fcad3040e2af2770cee10fc90e361c683c510320e3631c838c9d2b0f1c1d04d9f92fe2f0e6e883a097370f044bfc25f22dd0e361c6803f086e10e40fb8625088a25fc9a08d3713aa4744a4c497f807e0e3442bc4630db10f367598d9f161d0e3601f84370aea17a48ce838d02b602141e682ff0dae117c03983c70742097c149801708ef15142a887c6879b00fc21b85750bd246741c6815b003a18dc00b86d708be01cc10d825f05c20e5e9c082a6871b056c354846700e618dc00b825f05c20f0415341f78aea46748699545002d00fe0fb803f018a0dd46ae844510ae2e6c1d584770bc61794a2c94431786132428a8f1d072e0f34150838d012a25fca058e95286925fe34e942488ef03147b680c5173600fc42b90b30bd20e548ce81f71aba02144bf84770fbe190400a8dcf20b23274a0583ab06ea11147d294350ec652344e389711ca61a447ef8e5d1581373e34e87dc993b1f7c7974477818a00fc0fb8b9b10ae42cc2f48395010a35741d5897f072e18942228477193a1b4682c86d12a2220844ea89d312e231e4a468dce993b18941d5869d0d521b343ee81f9284a1fc411082c1285a3274a119381084211c40ea920d1de2565c7c182eb138e27044688c39192a540a778caed1c322aaa64ecae1109e2b6223bc857010a03146ae803f03ee2e6c1d5897f216617a41cb839502b64674984862506ea111436486cf071a11dc36880710a36087c7788095284a1f4482294351e9a271c4ea88071042415438d8c9c9de356b43e8904501f216b42cb497fa1664c24222896b011e2694778897e9737215c0fb803f018a021440c8b9b28b2510c1829368973711148599309233a2e6c3209165060a417c00a516592d62694778cef1011a1e5c7d24ef18d921b3c4a989671f4a1c6c24487631e3525fe85993090c4a25ac984897e973742cc8ce862517360c149774bc99c122b0a5cdd30912d625fe4ca89512862269a42bc1f7007e0314042897f10ae2d442f185e51b0a474c5e18161072e0a8481a8515071a13bc5cd868329c52e6e28a838d09de02343cc87090d3a52a242bc811010a0314a07885712fe07dc0648085018a503c5e48ef1173603125e4c0c5007e1a74a538b9b8a2a4e0242bc97f03ee00fc06286c90d9e479c2f483970e161e1442b497f807e03140428f5f12fe20645cd8b511b0a02340478267074233dc8b28798973702140fb80c912fe02140628f5f17362f24778d30929512f262ef83a3060e52a25cdc97f010a03140fb803f0d3a1b3473294bb0a2a177c1d2826704da01cc17385ad24de35524bfc085018a3d7c0fb88570fbe493a42bc1f70d92031436791e72612254c4a884451aba256c1038c2b12ee21544b68c39007e5454312899510421d8c4d3822b06aa091c169897e83ef07dc01f80c51aba02142228bc9244a503c5cd92bb28263bc4984919d133e256c046808f250a1f9c4d88cb51022215aa09c445294e14549bc940f1fce34ec6a152bba44a2e6c04280c503ee2f24a07844525764c2440d8d42a57707dc9128b9b010a03145e4940f088a177c40c83a3060e350a5cdcb9b010a03140fb8bc9281e489401f8d5d2575503e75085df1ec54aee1d592bb1de24c244cf895b12a2254c1039275134d3bc63ec85df1de14aeea53851528261e14a078708973707dc06280851ebe2e6a733d59f2662399c9e14f5f860a3d7a5cdd225179207dc0628d5d010a11145cd86670fb20e841d18f9f0e0a058c95d899f12b650fc4a94b9ba44a1b5c25a8bc903ee00fc0628d5d010a50743c287070bbe2e6aa0ec6252a3614542ef83a504ce01cc0e990669fcf529c2ef8f6321a618941c983a904ce09b4039818f19823f9c9be4393860e0e4c37fc08d0dfd47ae31295990bbe47ac1d152258d521a745e481f7007e03146ae8085283a48943659479060a09bc0f881f8a8f3434ca3c86252a3614542ef94bb07460e94183826700e650a4adc551ba612467438392bb133e256c4ca87631f5951e631287850c8634eca94899f1b3e259a912c1f7283a00fc34e90d3179218940628d5d010a18e4acc85df07463d8c3ea9224a83b1a745e481f7007e03146ae8085283a51e4a5385150bbe3d8ca09c625282653ee1838393133e265480a8c1b0e11504ea5385df2825529e2f483970e1951e634e80c50f0a1c2413383c32661507634e8bc903ee00fc6ae80c5010a1b6423690d30c7256642ef941d1ec70c147b1541d8c4a48943ea94138752503e13395ae9fcf06ec0664d3b8c860c1c0b1806926f92f265e481f7018a00fc6c28267010a1b4c1e083a119ee37443da82a6979303140fb803f1b0a099c34e87090d52178c277808517920e8415387b5058a47143cc4bc983ee031401f83c11b0907de5e481f692871dd456146d196762d0c69d8b4e83ef1b44ac48d5d018a00fca0990b3233a3f9ca078305010a1b5c25a84b11286) (q (ReplayFast.packedGroup 6 0x2dac2ae4e61a6b61acc10a82130f2a13944cf4d5d85fe1f8480387dd0fda19f433f92a9136e25acad189509a5b1dd475c4b9f9df225aa5acc4eb011d29962758016947b17ac28b83c70b4f326c1d382c704e512d62d38b510d963ed42b485650882056c03984b5042a508234ed35b0fba1acc2ba8213133d169e302860900e61b2c25a82ff042a4b5c49594210b7e058c7548ecd0aca539a25ad46507c25064a7e947088f3256c4d3899f12a209e61ae9404825f0a841d240ff9bfe2cfa042c575002e05842f5403f807e181c04240c5958e2cdc5cf8adc810b021409780c90b4e3d3401f852101fe11ec23c8575003612d4a318d79018a17ac30482788b4f3d3401f852101fe04bc66084790aea518c9858d7920e603142f68085088a17ac304816100e6542c3c98553002e097c3c9940b20b22d642d3951112f62664360822105a20b4ca8687a5166904be01f85211e9a03fc23c8575018a18246bc85eb003611ec25a9463025e09e60b281ab0cc504be01f85211e9a03fc9858d790c1201cca8585ed088a4ff46968fbd1fc6529a07fc03f0a4203147a680ff025e15d421b846304f2330400d80850bd6061c0b28073012606ac9a887f50baf107414e84208bab1fbc9a844a9830e17aa1c9c6090caa28f4039427981fe04bc21b85750036031401f8521010a17ac0c3816500e6024c04881ab04f20e4c93e8b81052e0a4c20f439381fe04bc21b80c504f215d42f5801b007e061c0b281ab1e9a148423186a90bda02142229441106a20dc3ea87630f6a10848e9835329e21fac4db8bb518c22c746828b0884f303fc09784630db203fc09784370aea03142f5801b007e061c0b281ab0a4201cc00e86a90d3a021413c8b5517021ed414b841e84f317ac0c3816501221484039827905ca0a9c9d18ede82d7194c44640ff810a03fc064816a85c31f6c2eb8ecc82d703fc062803f0a420214a3c84b50962118c6ae93810c1201cc8e2932307420dcc080c293083503fe17086a90d3a3d34062803f0a42021422281010d9a4734a5d801b0aea10d42f5818702c201cca85819f248a061c00d80ff0f2601442f680c327024a1400b85530aaa194c32b8135083e05ac1698e6107261ea43d5951126590e4e4cd8999123231e4757917e833f0f1c17f8fba82033d34062803f0a4217b40428445020201cc0ad8193252a0e8c3ed8305060e17ac53284f109de09b4045819e82030b8434e80c5007e0214a3c84a90962118c1c987930202154c2ea85d921a50406042803f0d3a0b84a3c8463072601b47a686a9018a14842f684451d524a140cf81610202022a0cfd147002a067aa3cc2e10db13e8e32b841e85c33d34062803f0a42021436486cb28f211cc41a801d258a50c4119818702c2005c039878d05c23e8aa3ccf4d007e148436584730aea51e417f87e11b9d52c655e822b15cd51e67a686cb297600fc29080c508e615d42f58187010a51e2a53cb3f1a262c72a17d457285d52662b29388a8f31484039946585ca4e04a21c41f083607541b94e959d6e0bfc14a8e94a8831e145aa543f821a2aaaa18c78b106d5076a8585d91fd1504633886c28727542c13385d909de0404766839307494aee9c083a0a1a717ac0808ecd060e2992802d38104ce3d7c10d839785ca0e5a660c6c90d9e11ea42bcac515de08aca1640c590ae021406480c490af49146608857007e174431285ed088a52bc21c93692a8a2d6482c91d10b4e274a660c0c50d9a1a7442b803f0ba2148404286030c1218dc31d864b08e601ccacc8017003a1e4c16f841f04660a5c1684857807e031436485210d9e180c23d40c5807e181c7a68cc10c4a00fc2f684450c72401406294111a265102062d00510ae0312802c03f0a421824039864b0c9203149b48f4d198217b4042844505c21f1c3b1900521a53b7e3f08edea1a718e431d862527fa2d6441089d318f220241d590d2a00b031401f8521198218e4325808508c6401401f8609018a4aec9b44fe9a7020e927a6c603007d33060628439007e1744aa293688da3543c5a640c5807e02140628d5d0a42174c96285cf0c4a180c23c84731b9e1b2c18383050c723302080c30504c60ea201fc03f0aea10dc40881010bc50e362d6865e82031b447a6803f086e10e40fb838d010a040421b857500365074a318fe8a83b4da421b85750036118c23380950ada3fa67f485e8a8270db41974fe99fd248940c087f50cc9040623485750b5a04029b4c6370c76005a4f3c2ff077e0db497746d1807e15d421b919d0c6e005c21c81f7010a0e3406485e902b63d344f386d0a5df0e8415f841a8da34aec00e801b0da20bfc1df942107420a5410c46d1a576189400e821b0da125fe5878ac315b22c746298aaa8da34aec22286d50da2117c1d5897ea5771aa42339285a70225fe4bf807293cf006c2d689e6a44b3e9c7f44f4d902200fc1c68f4d086e15d431d86cf0d924894a3285e8a44b16b4aa54f4d807e18ec31b8017071a10dc2ba85e902b6021406484392a8a1b243678625003a111491286510c9e4a1423d807104320b8c0ea8d5f0f8e1d8ca58882113aa24f47a6953ca50b006c4f3c4650b2e01cc12f938113ce493e3ea83a0a44b10dc2ba85e902b618ec31b80170d9210e491294630cca1fbc3ee839521a5489600e85ad08ca199403982330f7e) (ReplayFast.packedGroup 6 0xea49bf85d302c24e4441b4ee7860a4dca733c5610f8d214e4da812f0ba61742425c9b50c723b7c14d82a1042213f480a85d107c20ffc2008c8b229245b4955801729ed17461d087d510690f361e6855fa01a29e227ec30710a50f3601f83cd09fa19ec2af884b0ba23dec4ca83070aee058c73390432b3213a47739475037a4f0a7bdc5750d39212e42590432b3213a42ef84f1133e0c1c64d8ee79ef60f1c1d14c9ba8ea06f461e455f8cf60c14750826f0abe13a42778709042201cc3cc815b28ea3d8a425c84b0aea15dc4cf484b8d3a399c4cf45d189fa19ec1e6803f10960bfc359821504263b9c34e90d30c4a410cacc84e90ba2177c1e392cb1f3e326c9be8fb987c2527a773c5750aee566c00f87e509d217843b589af078e30e47738c9a909713f433d83cd1096410cacc84f11ef60f84a3a81bd002a4cfa7bdd0432b3213c42ef85db0ba213a47b18fe723d5212e27e867b079a00fc8a1884b0aea15dcacd84ef0bc23dec1378f630e1251d43cc4f7b8aea15dcacd84ef011a1e64770c9b50e11212e01f83cd09fa450c33d869d1cce566c42584e909de09bc10887091b0a01cc3cc94752529399e183816320322d442f5947728ea13a4277807320e6004a425c03f0d3a023c04687990e12099c869469d89e2110c383854f2b31157e750826f03f213bc38482cd0f3113f61e684fd169e0dd45a68acb0fca2d0c5a487650ce24cb450f8a97136226dc63c8987133a2ed47578f831fda1bb48e386c102fa140499044fd879a1704a88855f0d3a199c425862523a227544e989d71ca6261c4ce8ee1142e295c5a28b4b167e4d6c07f884f0e2a02ac37586ed0f4614ac27e842d09ae077c810484b85fe54444258f7a947b349c411484b8d3e0bfc425835319fd212ea8887e7135e30e441183e12032399a34ec3cd2a220dd42e0869d0c4a47444ea89d313ae394c6518987133a1f945638b4516962cfc07f91ed0e2a19c429786eb0dda1e8c13e852b09fa10b4425469d8abe00fc3598213042a0bfc1e68fb9168a2d2c59f8715147a1f4c2bb869c947b2d2ca31899f2616518c4cf82ff0bda28f42ec88050886271c23e8e5301fd3ee6a888fb9288151969af859aa8c70bfc0b18a3d16a151061099511288215d42bb895112d619c464492bca883084c17f9019042a544476f85e50bc6056c03984e512a225ac3388c89134d3dee5a28b4b167e4d6c80c8b5107c217b47bd8822a833217c3754ee18c4a3b82a02cedf0bc94f5e2ba930b8bca178c0ad84e500e54a1e2f68db490bf17b426485e28abf0f34a8885cf0abe199c3ec8e6702c640641d483a30c4a09441d591d113aa328c80b8b451696217c59f4e679cce4d6a80cc16316a23b3476f4e678cfe19f4333895119124aa22afc3cd0b9e1b6401f855f0d6626d480c81611ccd406635989b50b9e406410b830507520e842e985df2702159c293527d84a20e822afc3cd0b9e00fc2af81610d6626d4733c12f060a0ea22e7d511096a173a2afce67007e0f3436c9019042e0c144da83a107520614039821703d226d436c87930abe00541688415221545fe2b7935f0b364a1c2c9510b9dbe12e22afc03f0abd40664da95110f2601c414d82a104222e7c2e78fe90742058c3ed899f16c608cc1688016973f12d41d087db060e08cc80b82d1136e2ed45b1801722922e7c9554b6396c6023a733c03f0d6507c61e081f104e9173e1f094b48abf157c2708edf0a4d12e633084b90cbd12d61f0901910450f3601f83cd096a19ec75c8851278645fc33d8eb910a24f0c0b085cf1ec63eb22e7c3e128e112d61e6867b10a23ae401f84b51cce30f40b081bd1ec6442c17f8c9b1d9a173a885c1bd1f5b1acc097c9b5025e085a733c4b5079a19ec01f8fad05fe1acc10a82131cce3e7c2e7c3c9078e4cc427487b30a4e1f842e787dc9ccf189433d88511d72005c009910b07c21f944d78c391cce056c1e48c9aa4230dac9eb4fad8cf6214475c8a270c4a2e04384870d0ec6177c7d681bd234a3d8ca7d83a89f5b189400a801322da3eb44a844b5879a19ec4288eb9007e12d461e921122ff0bfc359821322fd41ce0dc9072a42319ec75c8851187a1acc0b089b51702484410b83f71ec548461508211074e474e183899e987b004c8a344b5879a19ec365803f096a1acc10a821305fe30f48bfd17f0aea15dc045517f8fc2340261ec67b10a23ae43ce8017002624b44a88967006612243f289b1136e26bc624891b1872343c64b90d30ade4b7c61e89a90ec61e0490c8707266221d476f85e1079224dc90884a5008e4a6c0e880f10329434e76f8d84a0e7064406644b5879a19ec4288eb90d9600fc33d87e5096a1aca61ec9b7176a1b1411589a6896b26dc5da89b517021c243868763187a0f8483984b502c21f6c1d444b5936a12d4839c9b5002a004c10b895112ce122415086c5074208ac96848518f1221427a6c16107ee326a76fc60529fd3ae627787870e0d12d60b0812f02810f361e686cb162e2d3404c84b49cc30fd485943cd896a189436595850c4a0f326aec6030b252dae1e695848a6321ac46182da896b12d42b786cb0f3a00fc3018c6316a2178c2c9859b0b5e033c8cc8e611aba2a5c52f8b4315962c5c559867109120d9c02387eb136e26e448d8bb5195e129425186bf27c604a429885050216))))) (q (q (q (ReplayFast.packedGroup 6 0x30e48e853b180e24ec29c8c56900e54dce3ba8afe879b35641e6535b87aa2062806cb0116ca2bba220c0930c76110269bc749248928a663c8f830ce2261c376837d1345167e69b8988879b0f342cf8b0715ea0bcc5148b4d169e2d2452f8a1f152e1b64565835d0fce2ddc4d883e507c631e48fb900d0eda21ac9639201164a41ce2fd85f91b794036115835d160e0bcc3f389af16e60d344db8bb516ee0f8c1f28a1f152e3d84aa686c48d3b19ec278869d09ba17ac0c390409943274c63c8ca11f05167e2cf8af114522d143b583cd16062d944ea8e531ec2275c4ce89d318f223745a58a8f14ae285c36c8ac7092e08ac8e393130d821b14339848d0222043c77b883f17060b5449992c70f4a1ea4287855a8b3f41cc1e68a290d4a167c80687e4a67f1a9c3a092d2a38303c419b500da01a26bc61c933f23822d1a99fc9af18724cfcaa0881f26b61dac577535b85e61daca5c8ac4a67f26bc61c89b7176a26744d88c7916ca208c4108ab7146e27dc5378aef07d2471c8f6933f100e20143d18511076a141c828533f95de29bc4fb8a370cf61c443958f7b0d6608541099347134e13a4055807302d2218c5c388430ce61afa2cfcb0115722b8c7dc876b19121f9c3e689b7135e2ed461c8b730b3d4036a889519217e40343f2530ba6860d74562871515852d4e2b78b52a51f144429c899b1ca637fa806d511136226dc4d78c79130e267461c91d116b22d945768a3713ee29bc57793430ce23e0c288900ca17f2ae457f944515c50a1e1438b86a0e70f34514957b1cfa405480b89b7135e2ed461c8b730b3e016487f94508b3f2ae4571876b045620841a6859f0d8902a665e8c791b5202a45fd4fe790463afe2448ebf1bc9346e569835915cd31ae57b8b01251e2bfa514c3cd0d4a1b2c7f3867b0e6e28a45a68b1718d61acc10a8213268e13a42788073275e42fc4ca4c6b969e2c1c39b867b0d4a2b8417683b10d662d345658ae106c607ec6354a299fce1cdc33d83cd0d4a28a4359821504264d1c2788d1b20e6267a68dc6a514523f9c39b867b0d6608541e682131a3542fe2bb815901d6122498580cc9a374d1c27890bf0fc24c8468d89510aee3b2a8f5c56f23d54c8695e8ecb134d47ae07b9464a17f2534839c57706065052514c3cd1fce1cdc365879d0d4a42fc5a58a2916252ebe43a893720e528a656e8b0305da0ec4563867b0dba1a1c0f38eeb11a2394c2448baf14522b7458182ed07622a3c50b88230d8a274c11c8c7911d60c74a839179100e05ec28792a2975f23445d78bfa9dd723b44ea83831046094477550bf879a3f9c39b86cb0d4a42fc8f5530b8206281296ec3b105da0e0a85fc67b202e26bc61c90bea3d72bdc55c8acf06c61f9c4db89af176a30e45b98c9709122b3c1b18a73147627ec73e8ae316ee462c6f383ed234b21bc8bfc675221d450e287957ea17f28a44118b65156e079c5664a298ec628a2839c4a3094a14142ae50438c6620a27f3c6cb1fce55f2810c56f0c06561a7f3c3cd0d963f9a806c3b3076a0de485f90509fdb2b0ca248aba9fcf52fcac987e49f732ae41ae8ae28d4b1a9401f4f158a1e45425b5cbb515ee512457f4b63a02e26dc4d78bb518724b745b18ad9159a3be455a4b63ab1e1dd484d8b6503ce2ada25bc3a70dfa2d8a1e6c3cd096e41043a1874116d52e7e9c0869b0c4a2d8c37e84f11fd20e9c27e83e1060a11e25b5c15b27023b7c34d862516c61bf427784f11fd20e9c8d283e107ea0c1499f4b63a61217a43ed8575074e0e8c1378fb88d3736142f387db0dfa0e9a25bc4b716d60f3435386a50d363c5417f8b630eba01bc28c852526122e7ca104b63877e0bfc038806d0532173c27e83e129ea0fdc1fa856f046a09d4a688b63002d2e7e2b7941496b3544441144b796d60f34352869b096e3c522e7c3c105320e8225bc7930e2256042e79511173e1d7403784fb0a321494984917f096e178c312885723a227547298ca3202e2cfc56394a515e112dea2a85c10fb612dc5a28b3f158e2b74a018af0896f544480a9017197226c44db89af16b231e44c38bb516e6201c1d5817d095e18c41d082511fce29ac56d84b715b13f9e1db8065150e293c5618aed10c63d8464482eb221d2e7e03883c1053e0a6427e83a11fd21f6c182816116c608cc5cf82d118793c565b586d89b131bac6c4898896d70f3439b86cb0e9a1d643dc8f150c4a2dacabe4f1582b6174c76f8fb496b326c44db8c79176a2014a6645d3a6be35da2e8c7d11e2907a61e683f9007e1acc0f48213042a174c36583cd077e0bfc2d383a102c6056c1398b5900e6524c04684e50926110a0f4c03f0d66174c1e685d103d13cbe1758ad12ac62ad20f4c217136a0fe40f48305075205846ce80150c8250c26cec78d05c60b422e8c9b50d960f3414d82a1042213f45ac85d104f30f841ff840104f12d665ac94a284f34aac8a3914904f245b22e8c9b509fa04bc1d085d1036e1f5431284771e5e4aac8a39149002e0d743f58d9d12cd3b9e00a8272978319045e0485389122c52425c6711bcd174e01f86b3079a212c2e983cd136a3b9c4da83cd05360a841088c8b10a613f41ff8401228d212e01f86b3079a212c2e9c21504260efc17f85a70ba60fe41d088370f1a09ca425c84b07993b9e10b83051dce064c03983f90a3a) (ReplayFast.packedGroup 6 0x33f63bf848d0d7d0e1e21683cd166e19a456383870dad326e1fa83f718790e1e2b583871606326c31d8637187a1e24a454c9b8ad63ef4a51876315e2564472e43878ad63ef41e3947919fa18ec31b8c3d193609b4341868109fa267a0f2ccb511d645ac4338b89117a2d740d1838703ca0e1267ec3c728f20bfc67e8b5109ba46dc4cf84ef0d0609bc42883a702c2451a67ecedf04ce2e0427e83a7133e176475047b9a6be4e8225ac26519f910b61e686d7085a12d482e873d0f723cdc9af9462977f2efc7314b9f82b62e7aa31c5ab0cca06246aa505d896a00fc1e68d5d0dad250600991488a5b14b435f44b5896a0f3421686d712822db45258a83141630e4687882119d62094a7f878120ba518a4a0c4b5079a10b436b89410cd253c45b794ff8ad63ef4410876329fe18240e990670b72401aa78ca67145e27bc3f38cb9135e1dfc3c08c391a1e53c2a7dcceb20a22092a5ac5fb23f9250625a83cd085a1b5c2b58fbd12820d4c1b394b50c7618dc5b794faaa1b4e8c20e54fb8ad62084412876307c253fc30481d320ce10842dc82e3253552d62b58fbd0fca26bc61c94b51041250625a894129f553fe79b9386a9fb1e2417183f5261a107aa7dc7e7136e2ed4a7a8669288a26c465a8ce3135e343c61c8ceb29e3518c41249418fce26bc68789b71162026c04f824d128232e2a3cc3c705fe42561d183a102b651e225acd5b09690abe8738823055e0ae41234e779cee19827dec73b007e519225ac4b5079a10b436b909515922af43f2856b14ce19a431289b1135e32d461c8e6328ca528ca4f876304f63ef441149d18d02274284ac7e5079a1b5c2b584b50cd2189421689b1136e32d44588bb51cc65194a789095294653de3b18e5d15e553d6114878123ad52fe2878690a12b15aca3294bf212953c62b594f106ce4df453154f1813e026ca71c24d045629baa5fc9b1135e30e465a916b0c4a3ef441194b58ec6528e2b5949f0e7a2232a4fc07303a6442aa3cc26700e5519639d84e928a3181429350959362025c4d78c39136e2ed45388cb522d6338c3349451135e30e44118763188629ec4db8bb5288a15ac3198b5d171205a479b888d1dbe4252a28ca7b0cd226dc5da9445136232d4671881f035239748f686bf0a72020c77b88ff1e660bec1f8409798f232d4397809716f1511601d80390d853ef633489b1196a3acc4d78c39136e2ed45388ce318f2312440f91d70d7e00e4a2844b5879a10b436b8ac11ab61f944d78c39167226c425a94450cea19cc3198c971f7951163c0882307da2baa7dec56b1636292c5418a0b0c4a125c4378fbd121a210c02e845b1a7e034c554937d8b724c8a25ac49714162a0c58d84b510461e04621856b136218947de827b1dbe442ca0f81d31e6e425603984e90a4d3ef663c8c491636292c5418a0b26fa17e47de890b8a1a201225ac9b7176a26c4624881f035247b436086bf045224444858ef709163ccc0588581212a34fa0a8c89317060544436408987720222216c3cd0dae12d4216944528c951c64d88cb51cc635762b785ab1ab9398e2228e63007d5196561905928c9331614a8cc4a8cb1f944d78c39104a0f844d78d0f28ca0d4c1b38aab0b720754833841d0c0a4e8aa32ca87149e283c675882510421e04a31c5a316ae069405a85a10686020c77b88ff05f20fc2a22c42d079a2ccc82c86d71ab61f944d889af18722d043128ac3215e26dc5da8a71196a45ac63c8c49141e293c5438b1d1d6651145078a4f150e207c35f94518a724df2a22cc4326fb18cc5ae8b89210317ec5ba88089d67115c39786909cd714d47e5442d879a1dd49be842d1d6639aa740c82113a6261c63c89d512e23a044f88fe31bc22f54285828b02fa14cc8408fca9d67356c53389ef15921f944d889b7135e32d463c8bb5187227c47f18d971bc237fc538909b0516142c0be8b86885b4164a22835d1d6629bc69c90590fca32d467189b7135e2ed461c888f1bfe426c3ba842ca88b1f9c4d78c39213626dc5da8dff136232d46718775184608ac65c8a6f085b06a429c8987045608a401c808311fe0fc479982fb07023b942168bcca6fb356c1e68ac10eea1b5c9be9445288f0d745755445a89232e29bec775092e4df41b38aa90fca26bc61c88210c4a51060ea8d46a6fb2a0c505877520b21f9c65c89b1136e26bc6248bb5187237fc9f191ed213624440d4890b1e663bdc58d8b39001202c42c095a7212b17e422d44b59ab612d22cac2eb1e6512d61e684b514b62a4c59c8b411592468456f83630fce32e461189b7135e08a41158bb5187251046ff44b5879a416436b8497212a15ec25a8a8716662b645618ed3040e0d8c388872f0fce00fc4d889b7196a32f44588bb5288e28749348aff288a1d8c2ca4459922611622cac56f0ad616ac301952d20ce1f1c956859503a60754171937d01f1512631290aea88b1f9c4d78c39136e2ed465c86bf10462444213890b08b1510684d85390352079c6835095a0b212d45438a4f141e2ccc56c8ac3163a0d8c76982070fce1cc439789b1196a511c2278b5705de0bc47008b7c96c71dfc84a44b5896a2d8a93ec20713e112d680b89b7176a26c44c38c79202a41643ba8cb9096a1894a188de10e3650841d586ed0fb649f2a18cac11cba2baaa10c98718f2365c42f8bd4a807)) (q (ReplayFast.packedGroup 6 0x365c2f6856f284257163b1957d2b11570e062856f29462ccc31c8603215e178c58791e70fca26dc5da8ec50ec655f441b83f92b1157061b18a1cab7f402453b55bd802a005c4a952b5a5662e4c3a892b4a273365c7f18de10e3627c4014850b075605f414583a11b7a094449086ed22721bc2addcd99161956e636183451a954ff66cb8b23162a11549fe55b1a4962b42ad7cd9915ed56b63b1878d002a004c00b89671d8a254aad3cec51611568e36d801717ad567e53284f4ab2f15f434a55938c721824ac8c1d30cc1563e1ff83870119506ea0d95898ade179417e859a83ef1a0427881f6ab0b1c243ec83a8a3d701b48f555838faa0cc26cec3fb1b3956061fc9478aafb0ff4321883693a315d44e854a3818a1e1431c91b729461b5aab9d10b03021792aa5cbb5133a1dbc8eb82ad0f49550613394ed17022652a9ac0d916f53d1e7928f46aa3f18342b7881510220f2c86485230a32546ea9089fcaa33249c46454ff8cd22fb45bd86909b771f9c4d88c49196a383c34882091b7553c68cc93dc9b77115c5bd805f1b764452a77caab163a53bc57f54ed84ce13f2832d03920c9522e0b1808ea8e303cc6aa49978cd21dac5f6896d196a2fd44cc86bf132e1e8a40cc7451031476e8ed89d4a87313842728494a4db26f43dc43cda69a4d7a062c0c5079a1b4a884c05f1b7725843004c3184de07e25dfc18903160cc2368c6050ace196a062cd5b018a2d3c36883cd169a1b5c5658bbf160e2cec33486370c7615ac9e18dbb1cc630c4a3887ea9863297c50f8a970b822c9461887ea9cc70d7457a4c318cd226c44db89af137232d463c8f33176a343c8b58eb316f20bec884844f10160ed49324bbf818a0f3436b8b4f0da22d3431b863b0ad64f0c1718dbb15962cec5df8ae106c630c47374dbb85c61c447f887890f8d2efe31b863b27860fd459d866905fe0efc9778bbf1b7611f44db8bb51d1d1b466ad86d09b0716cc97446d18da20f34a7f46d19cc603146c18b07169e0f342e08b25167619a45a68a5f143e2a5c36b8acb0972075455983670fd626c44db89af137232d46248f33176a343c759916b05f244243688581089e03749e98dbca21319a479982f905f632d475985fb1b7a2484a788b831fc649b2731c0c51b062c1c5a78b4d0bda398c8848ae0a7a74f4c5c14e639dbe0b9430293a3018a360c58383cd167619a45a686d7159615aca1c81d50caa2acc02783670fd626c44db8cb5176a398c25f847d1d1d50e62118af509a236ea6c1c0c5079a2cec334948b1b0650e45a894ed09ba4e044ca950f8e762e7a6c1c5ed018a2d3c5a68db7018a360aa45c3cd291653fe85786d6a9170efc1858375018a2d3c1e68b3b0cd22d3450f8a97164a522ca768ff1168634e465a8c791d661a4c6cb8de1051617ec910548b818a0efc6c1c3cd169a17b45a7948b1b0553c62278f3305f60be45c14275860a09d2a76cb5109ba265413783051ebe0e9c0da815b1e6e39426c1cff11b05522e3048edf1e6e522c13384b70f0e1e2427e93c3132a0584a6dc305074d522e13384b7218e13f44ca546585d619a48888ef8858f0b1c1d14f9d87824e0476f8f9c9e33138478c8526a61b0b8c3c4930c9e331eb42a94d7591c60d3a426c60d1aea21344088cdd1e3206149ee89fca8c716bc86654498c9e07549c74bbf883e106c32781d506a6013c3f58bbf097d404679b87892021503e9c083f5083d4e8600c80faa62f382458752f9862234fa8b0c28b100d4026050809b22c1136e244900888674e0484a420188aa19a465a8c7917de3acc5f18089040236f4431892109b63ccc1788843090610ca8e9c3110b0546de39d803f01fd451e38d925ea27f15bc2c9501995b20ec457f4fc3976a34127dec08f09e93a065f18dbc9ca31a0c75c8c9b9936005254cc1fb1531326e3c4952898031a0427889bc8d37056c76f869b031619825cfc4e91d4121461839019262e004a25bc68109e23ae44288084885b056c2f540ff8ad25192062cd5b085a0f3459b86d70b822d2c07f842d096e2d2c1e680c50f5a1eec3888b370dae1cf479b873b173e2c0c5638edf03a6419c2dc8aaf18022b741d892f898032c0c1e98423083e2bc41a983e129b63f725cfc625294512de2168b4b079a2b1c59b84b7180215bc64d44b7818a1cf479b873b079a1b5c728815b1dbe2e7c17f83c7096d3946312815b1dbe442c0c5869a818b356c21683cd166e1b5c2e08b4b018a03fe07f94491801326e2e080ff0c4a2cfc3ba866906ea50844bd8ef9193503fe59f8775151e285c74088211caa03fa600cb21079a2cdc5a58ac7142e295c5478b3f18022bc264dcb3f151e295c4bd89d301fe4f8c84d85391ca1300638d86691df225ec65a8c7917f23f8c7598d97089e17ec93240c5879a1b5c60080c48ba730f40b08ecd0ba5300601f8d5c870f1a0c1828fc2818b0e1c1e686d7085a326c5908add16962cdc3348ac7180227544b8916b1d660312600c8251f7a079c58140c595ba2cdc3348a8f14ae285c4ea89d312e2300443d8c79018a0bc4044913e9f7b15ac7de9381104220943b183e10f8e528ca07909505c64da48e9505d9d423d7c802c4e92701351e18390189937189456e8b4b158e15ac7de94a3293e1d8c3c38789193630f458181cd0762079c25c8d470bda53b264dcc9b2009) (ReplayFast.packedGroup 6 0x378e0629223018a07a436981c70db2378c3528837106255f41f087d10faa3bf42f68edf276253741a994e09dfb179425c82fd08121034ac14de3a17e1a9441887d1202e40544d880a9298d2dde2a7854b0886023a2afd4ef15b107b638a8fea838f0314369867b03d21b642af86a52ae61e440f68f071c4a1acc9dc81c70fa620acaec95e2838f1b4cab980c50cf607a436c855f0f2207b47838e250d4a1acc6d28b810ec6071c77e41ed818a55cc3c887630da619ec0f486d90abe1a940f687d310562ddc71295e30d660a5414d8211042a2e04045901702be26c42f28c790bda57225bbc017268a004c00a92ab229224b448087e506ba0bcc11584d116ee26dc4d7867507c60f945da8b730d8a55341a641ed818a55cc3c886d30cf607a436c855f0d4a378c0f681c71c4b410437a86092bc1071e2ba857701161e4433d86b31b4a084438684e900e6071c88541ed8cf61f74af1874321760a5414d81ed042a2e04045815f202e17944d885ed18f220241fe8e249bc74d1400991490fca26bc5b9883525560f841ae8de2abcb19ec3598da5042a1c34274949eaae70314369867b03d21b642af86a52bca55cc41855e58cf61a9404891a70d4e41043a1860902aa578c26e85e70fb615dc37e9425011555ce3e995e520821d0c3049572abcb19ec35987070e12469c27484f1052a54a4a02455f8f1e13bc4de8edf0abd3ece3c78fb2abc73b7c0a085e2abc305542f355db8fa620c406251838bd6145c2f24efd832e2b245828a9314361f7477e82e9202a405c5799183136e26bc1158c8907c62ed45b986c5069a19d4aa655c99c4a2022ab7d0bf100a4c2c9a182f32b9142fe85f8b010eca2bfa34fc7d90d3e0cba8d3c67b234d54a6a94956f01193fae3388feaabab2cf4aea8aeea9bb2014388930b2686537435954f9900a1c44359821526f526f627789bca9bb0854a7c8e7d29b91b4e0f486d2a83350644025519859e0ff481dd345002e005400992ab12a60bcc81d52cf830254ba8f2c4ef14593cd693586349bb706bc0dc813a9b2f546416c49a1a6522bba2e8c3fb07fa3c1a2afc5630126154c883952f095a479225bcb0513422bca254c06f0a4a54ba13ccb231b5a2b7a0f4c0c50c7203146cb8f350ba207a413c867b0f0a1cdc25b41e99b2e1b2c2e88b13018a3cd4244855f15e22d2c563878b1782488c3e884a9167e07a433887110eb2379c0ad897b0bca31e46ed44b7a59e12dc3848c3d04de574a79ac0c50c7217445818d970d962c4c56386a5018a1224aed8af105e608aca518c3d2afa1d8c3c2942f1e6a2cfaaedcb030f1620dcae18af1167e0bcc85ec22b0ce2268c85e54a38f1a3aa61fd88368ba3174431c80c48abf1d242af45d19b2e528c06286cb2bb6578413cc5d103d21d2c3ac87ad1d52056c41b883104f24fec3ea83c71b2517462e880c4abc30314a5195df8f1657761fc8836abb719ec3c28737259e12dc3848eb904de574c00992ab0fca24b4019896712a22404244822b06ba26dc4d78a05176a2dcc6878d99034e379c36287cd0cea443c7c5853d10dd574e2008d47011517461fc85d09d7319ec75c54a3818a18e46cb86a5018a528c41a87d1106e1eb43d987b50d6620dc3c587850f1a1f4caeb8edf2ba657661509206abaf179433086db8356060436d4e258756571c20f8e250835567e0d582fca94703146cb86a52b86528c36583fd07f6567c2ba8577271625ac4d3894d0fca575633884d0ab3f574c7da85e30ad21594acf55d39dbe1824302874d05ca322cad155c99362268cae455d189c201caae6caf92962404c57355c9ab8a2b0c57687cd16ed3736a588dccab8f45b41d89344ab871e1439b92b4a947365c35293fd8c0635de6bb89fd036a0bf295ac67b28ea469e3848da50d65365e6cb92b5018a18e48d38b4b1b2e2cdc06283f927f944e665a8c79130e44e2254c4ef29ee12a45b4526d89de49b26cbcd5b234e2cdc33480c51696365c31c93fd906a1f4c9fe4d9796062d2c1fe83fb15e230f479182f30f162f0443d8d4b24461f443ea89c712da1594ac994f7167e1c6c6cb89f11b5217b40fd8add0bca0bf492053fd8cd220dc9fe8785294625ea981c2f307624c0aa7bcf371d71528eae48b3ea7fb20dc3b186c115e208ac56351a7818a528c82c91a716661f944d889b7176a268c31c8aeb05e62bf41fc95c6a34f0314a5190590c72356c8d383f927fa1f944d889b7176a53da9fec7e5136e2ed4ae18ac2a34f03148d394a320b257149fe87e50ad618e44d889b7196a31e44c38bb529ee5734ae7cb0509a22bcaae6c3fd2b2618e44f88d971bc207ec2f683ab0cb612e4a9785b9081a13248038bd50ec620c43ea832f2b9739f45ab53fd8c721f944d88c7927fa17b47da87b30ad21594911957d106e178c1fd959eab8b1f9457f84d115d953de41a87d32b9253dc56455c3906e572c57651a7818a528c82c856f2b86571431c8603215e178c58691e7234e0fe41fe9588ab8f20dc3b19430a34f1f944d78d0f136e2ed45418a0b1a0a12243b187770d8620dc31291a715d55716ae180c5109a15bc31c860318c642bc2f191e72b8a0fe40b088370f1a1e2cad68f072b9225eaae2c0c5109a1f944d889b72b8e2ed458a95c51a0953dea7b8836ab971d8c72e55c9a8421d8c41b51a79e86469c5dd55c798f2))) (q (q (ReplayFast.packedGroup 6 0x57d63b586cd234e4c84af9ccad0aaa5642990d3212be30db470ec3011c394cfe5808ac528562bbc556822b07ce35d28d3c36f0b7603c40e893ea8d3b071c33d86cd00a21a943e987d50fe21fbc34e93b1267e1acc109934709de13a48d38073012202345df80eb02b24bac08c80ccabdf0db499f4ecb8cf61acc7bd821504264d1c27791a729263b2c04651a78f32469aaf6c0bb13c156f622a8b16a9df16dc65f4bd788aa3b14983897b0e521c9ca774bd183ca56f43ab803f17ae071c3ef80c910624f547d58bd10a8e1b545f985b7271d51b65928b1708aa51b25ebc1e52b7a071c36a85b706da32fc36887d30faa527c9d1806d27660cbc14d841b084650dc0ea81cd01f60bf400d8bd699b325247298cd90b4a0cfc36255eba4be2bdaaf4cb0128562ab457788bf1342251aa8cce372a32005c00a801312da007c4b38eed1351579e037807109d21814af1952eab7b07940e386d50b6e5424ade405b80b62012adec1c703ca1b542db836d197e1b443e887d5293e4e8c197820f052a0a8c14d8b810e121c3420d842329520b3c27781cd002556c63ef903510621e3c2e84f39958a2bbc4d08f38ab2f1f7c81a883107f60ff43c7947d802656f26bbc2f315c907960e3947d038e1b246bb8d1f03ca2cec3348b070d9e2c5c5658b25236e565caf48ae0ab2f2c9459d86692b1907960e3947d03ca2c8c0e386c9167219a43678b15160a35dc8db899f15be34ac17695e693d303d41b785b513d107960e3947d03c939c6738897aa95715bc82280f50b6a4ba49d9935ea3370bb4a5541e5838e1b240f2919b15f9494e8d98d8ca3371b243678b0d09122b0457583e7045635d49168aa89aeb22fc086835b1aea253a0f2c1e51aed0806179919a83cb19a40e386cf236e1b7402885c103ca27ec5398ab915f228ec57b84891a2e56345678201122e251c4bd92530b4a379c550810321a207542dd813aab1b0db49d18a9883cb19a40e386cf236e1b744cf81e515762c24ad88ad112da270446682ed0762081c75395970639079673e922d0cd2122437784551a2e57ac6a581e51272370c55a46ef957a2b9ca588ad320be1bbc552522d8d9e01441b881d50b7604ec33192eb03725632519c2ed245a370a0f2c4550cd2494c48b8915196a312481c8bf51a1e34246fb86910afe28cc5358ec529ea36642fd8803103e0792af5ca9d153657a617682072bcf352c4b68beeabcb19a455e8ad320be2a9417683b106c23214788499f8cd201441b693a319d2267c5518abb15ca0434179822b209a4c4a75ac4551d6933a60ea85bb02764bac0dc841c933f12243348a99157a267c5734a9988aa33a41748d4b12da24e45f78a990b0533a622a8331065e033c0fd8ce89d6b011c1f3835b1d6953be62494eeabc31154a26559f95f22c745738b1b157a2b4c38d93029aef35dc0e386c90d9e25f4a3ec56f0c06318c2d6838d2b3e165a4bed05912fa3704af092f7231e340c4bd8bb5196a51f4a8e84552bca21e2a8ed51d15f153be2bf94ef0b0525f682c8dc12bc225f497bcabb161e2bdc57292f71df125f64be8d02abcb2bac1798afcabc3576c9b9877509122b0c4cf8aecabb72c3c3ba8b16abb3415459d55c9963a1dd459255a3812601bc30284e12a5d35de0e387df206a2f04418878d0f5a00fcae4856f1aee182c30783fd2b4557260e387df10621e343b18bc1206a1b24367914787fa174400a8013002e259c4a9896b228e26a2ae2c78f221555ce14d82a1083d55be179866910f21f3c5d48bb508ae113c35f86c11ec212341178bbb01ae2d72a9acedf2bad53e62b7860d1e894ff69fe8836a9df05ec88454e18ad218147da54dd8ad24e8a887d3d52af93aa61aa8adc933f0bcc369d1111bcd071e0e38ac703d21b4c59f899f16053896086835b0699267e5a2949715e11b4e3698d59038e03144cf87d31c4a1e3c3c88e3718793896aed899f838e1b4c35280c51c4a13745b485e50bc613a47548791187a057c0aa899e9d53031471285e309d217945b484dd038e1b4c33d910f208205547548c3c9c4b071c5a586d30cf61a9458181e9018a17b4a6e878f0f2230f436c8ac71c4a2bc4af286b315ba07ec1aa8cdaa9bb071c36980c529ba5384abe8c3ca9c33aa406254dd8cf626f476f499f933e01cc10890baa97f23745d2528181c254d2887d2332a5230f2885c3fb07fa30f285fc7d11061368610a86b2838f071c06281e91b423bf280bc54b09e93bf63038de327aa3dcc3e985771c1a20d49408efd1f553dce3038f449dfb152c2f34de38c0e488c7a24da19aca071a2afc50b297d07b63348ad6838f07a40e394550da607a40e386a5018a378c9ea855f0fca26c40f68c790fae1f4c80b88351dfa3eaa0f6c0c503d21b646f186d3038e480485f93d50ec61a944d889b7135e26e4aea8c79130e26745da8b73195e47dc0b98f73106a1f4480b85e30bca12e4264854b030207540b29007003627ac27a84fb221607b45278ac3163a571457691ed0bf61f346d0510b936e2ed44ce95d502e626c463c91f7135e2dccab788091d5e0ddc1da8a4f15865714576886323da443a80bc5ed29f23b7a7b9c9b118f20f847d5956f0a963dca77ec5770fb6152ca5085e704263f622afc6d303d21b6490081c7217e405caea89b118f24dec2f694c709720ec40ea8f830abd) (ReplayFast.packedGroup 6 0x8029f7c66915464d3e8889314a67f0a8403953158cd221e45d384551d8a4fbc3488763262903ee05e818301f52ece1748bb30661265e3348996a1bf19a486f524587a60644ac1515785da00446378aa2a1bf1154a5b50cf95a62b5c6bf8ad0a04f2b5c3898ad8820304045f9c6071022383430390cf18ba2f1428f94c32a5d23b602c8b3a8d2f519ca9741e5838e49141b690cf07aa22d49cb8b9317e602fe151934d017e0cba0e3d27917264e4a05fc0bf01f504060e381010d4a1a7c0f2465593361ea20f2c1c702021b3434b87df0caa03241f088310ec607945828b1515922b7c579848906aa08ac8ab86c483cb07940e381010d9a1a5c32a8e7d01921f7c41882cf0ec60f84476879727aa437c8cd92390a96151cac9952f0bda531c81383b1260757e457b5027a366494c00890271545494e5848aa515ce2c74244934e91db071c36680c90fbe20c416787630d4a1e3c24989d111da2bdc9a295f9035e16ec9a848ed81921f7c418878f263e39f416786cd076223b28d9c35506c22a7a476c7df1c6e48e400a801311da4a6a8cdcabb17c22b0a813d2530912409c55548ed9352259c92989508d2f071c08086a50d3e19540f294950caa071c08086cd00a2079479c8e7d0d2e41e48cd88ed29bd466e5838af70ed657e283cce7d159e54e45704f398b7607541b8935101264baa5f0c67118dd1a5e34b8ada91db0ec402c9503162e2b2c8d98ab28d2f2c0458f8ac51622466c5564101820223b434b4bd7976e2e8a476c6031aba12c43308c630356506a34bc101038e15bc301869f2836479c8ce41018caa39f408081e5038e2f5c34b8b4716722b2456f95b124522d0234bc1c71cfa1a5c59a8ac115d60c8499f4697838e44f473e87df0d2e1c945f0903510620f843b187250cd22ea443d8d4b1e6616dc368802911da271c4b6897b293e3264a22827b20f20ec4a2f8e6f1016299c55b85fb2ade05145bd4be195f22b4c55e930315cd1a5e33487df16021a5c79c4bd78202071c3ef81e50b822f8450d8a93168e2ce45918b150d2e2f5a5f0c1e50caa39f408081c717c22cd458684892763409c99fd59716653c2e086802097c304040e387df0caa0794418876317c21c94785920fabd62be2785c1e50caa04040e387df10621d8c5f08725206a0ff41fd8e7d2a32152c2a395932a5e17b4406c80d0cd235fc43d8f0b15a1203656995a7076220326bcc01312a52f863348b0116222b6c76282ed222112e611b9531162250ac98042c1a762516a080c4b9038e079436a85b70da2527c036810117c235e401f801b0aea17ac14f82c0a23b2c1450d8a5b15262d1c59c8b2315922d3c695908905da19a481c87cf1a9625ec4e988d712da53d467e911d241e41446de88290c6621aa66cd45b267e2c345758b3b1ef60f9c2448aeb1506292c505954313aa0c5466c533f8cd208dc3928b251e4e2c5a25cc65503ca1b5425c81d5267e2c1459c8ac915e62b7c8448669045640e44bd91d6a67f516c99f93b1aa8e2cec5658af50a7e2b8299fd57b16910406080933ea71f51b459d533f8caa0794a67520794362a4c5a38b39162a42245eb4f7d846e3df2844cb470ed62d3a7bdcb350ed62cea160c2a5058139ce8448ad684cb14943b04101838e04041a9837104c92f4616f82d0932f081c06f8bf68a7f1c94981426583ca19542f68264858314fc903816484cb551c1328ae0852f2c7c0088aac84cb551c5a78b07167651ec565421b96722d3c69589968203079436a8655038e3b7c080821b03e60a8c14d81ef05421c24a92841b0a960b3ca6c41018c123b7c0e381e50daa16dc3fd87d10fa61f54132810113da3dec14f82a5083504060e386051dbe079436a85b729520404277849505820a5c14f82a508450a5e14b82df28ea1082160c1d50cae4e3a14bc6d529b229348aa8709039a0a5c21141018bd628b40af8101053e0a9420d82cf08050406acc870d286e0a5c080426584ca07e411a82c1059a0b2c5c7841a8cab39cc32a86a517a13f5633f8fd49ce719540e381e50daa16c4a848655038e07947398757264300fc34f5149aa862cea7d7d5110eca2d0a739c1e50daa15bc0e38bd1007e11ac2308761054a0a8c73994a906023f5c3f892d297a3071c34fc56f0c061a762d685928cab1a740e387df17a21a940f29149019220c47d593d50a8e152cad1959306da32fc9d180732a5e1a7c10a86551f5e1aca8a4c69d038e1f7c5e886cd0d4a19ec41887910f1e124c4e880c907c21f7c91c8e372642005400991492536259c97bc489045635d2765c015295937069d18bbf083933ee67d86be8d3b1a740e38bd10d9a1a940f28dc1162a53042448981267e230457988bf29a62ac26e0c69d038e2f4436686a503ca4cfc6e08ecb161e19c497b4ecbaa223b2ca6995f8a67f1b343e887d30faa1fc43f793b11dbe178c8d3c65b0a82144c2b64ecbaa22437c99f84891d962b0c576822b29a60f9c8d3533f8e2a4d0c56183e704561224a6991a79aea2aaa86fcb01167a19c479c4ecb8ce23efc4bd8bb518f2261c4eb8f8321be1bb234ec1c703ca2f44352869d1d961d0c76f84dd234e4ebcaf751a7838e1b3434e86a51d9641048d3933f0ed61d0c76f84dd0e2219ecafa8af72be62b92afac76b0d9a469cafa95f995722b8c5508489045622fcafbcee30d89)) (q (ReplayFast.packedGroup 6 0x4e4e394820917d9328638a8ca0a58f47dc9634b9985d62e62407c80f1ed94d2e1e9934a90db0bc44364faf8f3a3eba93cd27918ca4e4a6b5cd691ad631729dac34b0222043c9f952b9804a4ae2932d2a724c9348e9538d2290a3058c42853b18cf65182797c7cd1e5d1a6e036869aa75b1a1ca2652ed8c624bb20f3c81d03cd311e2d68c469a2f123468b53598ca25122916d22d101914c604f8530a5df0fd497745a785fe169a0f8c30503e10e4e3028392a2ab005c8aa480f901e4eb25c6c6fd17194d560389358a69f08ac9aa534b80da4d2a6c9c2ff1b250016185800493cf0fd44f3439780e20e5a74ac0711d294cde2c894eaa60719c49f14dd385da374a96ac5af28e140460369010a5071e44ac74d3b9a762d42929c751111946fe176948093db27b426e518186c646027fcc6831ff1378e31c8de2a27f183489f4e6b89fe39aa8abc301276921c604a88709f9713fc7e54f0b905e4f1275cc2ff266d38ee21b9282805f0a940174e378e7e43d2710c76d16b937a63bc822f28ad36460579382998f41647994bb38a321d6a008cbf300210b0618c924b11990046160810100220db44068c090ffe1f443e987d50b6e2ecc9d186050bc652ec28c86ac97670cbc198821501f65012500c4891ae9222e71d8bb28d2f084c96a41518d760d42095c47d198d01366c88ea680230b0408085c11cfa20340088b0514362a4c5918adf15e62ac41ab810d009a2d3c8c790691732236c1d683af189236b4a9e850b221101368df934f168d00460268101101a0044445812b0d2e27ec5398b07159e2c045718aa10ed60d5c0868ab904562a1446d88e111ba312463c88c113aa36b48b380890b4a38ac41185f92a75008608683570ed63a94244802118de18cc45f83b7077219cc33a8947129e054462480871b791a5e080880d20f20404406812b1cfa54e41d8867b101a2bd434b8ab3088a037c1ab810d0d5a43cc01090410bda2c5c0e985b70cbd04ae5928ad315ce2c7ca8e8aa50ed604ac512488b8022013444594c9160d222e008804d299604044068e7d2a710a5e5008b2480230134080880d1cfa1f7c0648e3710621fdc3fc83e107f610342db835300221e3c98f80150026571c00b929b25562e644d440118ec64c0c1f08e7d1f56531c2a38e2107620a5c9298011155619c48ab404d82020134100c80d0cf61cdc8d78eb90d5a16dc2b59077098901360808f0b101a39f410093b114e62be451d8acf15c62bfc55089a301be0d5c086888b11b6251c0948de9113a2a142d2926b10d608ac244804ca76304044068f0b0402280473e93b1159a2b6454e83e71346043446d8947069616941a984890ffe16dc56853b1820220341d893b1153e2bb433887cf11ae363455b53b18762040440683e717322aac33889a311b625ec9d885b7154612246f38a9aa7631ffc1a98ba315352e6606f83571731280673e8ad315ce547458e8aa5144a268c46d42019cfa2c1c5928ae115ea080455983b10b6e15ac1ab8a0100213c2e4068e7d0fbe032471b8f0929461fe45e080150026571c00b85b706a64c7c955929b13523c2c4b3534fab622d041908ac8a37f1f7c81a8bc10ba135ce3b583e71046274c4758c7913aa0ec46b985fb0bf246fa34bcb2515c22bd434b8ab284032d0c3388200a62b16ec1b787fea37f459c6d48dbd112622dc8df51af8cf61cdc35686af297646ba88ec67b0e6e1ab435794bb042a084c9a350f781ce0cc2842c21317b93df6aa28da50e19336692589c0896f07ec87b42c185822ce45918b050202170466c84b7162a481c4be8d6385e62bca25bcb390cd22c1493385b70ffe0d4c1b684b715be447456488cd2109336659c86690fbe20c46b18c090ec62c5473e8c6e92fb19a49a742c192fa04041608afd1efa2c342448b3515fa2bac17993b119b13df659a85b71ac61ffc59d836d1ef90b064be810105822be4871945b0fbe20c46b187632bd520362dd906a8d2f0bcc1d88357212d0b06334897d02020b0434b87ff06da0dc473e95e919b21f7c064883107f6539c2a395188d2f19a408085bb2bd208dc39282010fbe032441883fb0ec654642a585472b261a5c2f68c091cfa2032160c66912fa04042db87ff06a60db41b88e7d1ac641e43e782c111ae28745624d638b6e1ffc1b8804f0fbe03246b18e3707f648eca7384c30ac6005ca5751bf91ba0bcc7a5887b070602cc74d822f262525f6080897d06a651b4933836d06e239f48df8afd15d62b5c5548b0d021a0ec401051bf9cfa46fc5678ab91542314c57b51bf8cd2352c79993ef12da233448a894712f651ec7598ce314ba56fc90f8c0f262a4f9c55d91bf15a151ee3348f3311b625ec5d2931515c951b658d926706da0dc473e86ef161125f608087ff0b6e16ec4be8afd15422bdc334848915c62ae48a3c10d045643aa629c36118a5267e06f83b105da352c49c89c1119a370c6d4868f063925f608087ff0b7616dc8a3897d15d62aa45868b3b15820f9c97b497d82021ffc2dd85b7228e19a4100897d28da51eca568e7d1812267ca61c7d32bcd52b633487cf11363ccc47188c112f6274c98a8ae507ce04345b283510d7a1692a3dca9f05e64fbaa36caa515ce5474179810d283652c41a8541b8cd241328a3c5b70fbe032468f8bcf1782528c3b1914684032c5c5598af50912) (q (ReplayFast.packedGroup 6 0x41e2100c0110c6e18ec312899f262e080473e8ad90ce225f27e8c0110c722b8431d862515ae3f4456d823715be3594a634fd183da267c54e8e4515993ca63678f289f6716a435d93129e5316dc2b587ff25864b92791c2f320593ab641a95c510613a8e7518bc11e46442c9e84ea3906a2f048854dc18cf646d251ccaf515962acc51c822b06b604347e84cd78d920db460487c10faa1d2c6e0875883cb35646b281e491d30bcc9b5488b8602023224ac947052f312463c888b1e650136026800f16422c0c31d86370c7230f45a680c5052e19a43388b37167e016417187370f121f0a14bc639169a03141768a57151e18942e0903910f6352c4bd89d31312271c4b682971ad62cdc6ad8b450ed6335c67e8829091645dc4838495102e2cfa24acebd1b96135a14bc639169a18ec31b8c3d0c4a2d2c14b906516890a5e1d89039128e366458989d312f6295c5478a1705c615ac7aa87cb0ec61e243888829167e202c37685f90bf6094c67e9050801f0134312830b0c72003c3e68297160e19a43388afd15fe0804580876b1042275446e89491b322bdc2db86cd101a1ffc5718ab915420d4c75142018d92080214bc6390c6e18ec3128ead0f9a0c2c3348671052e125447480590616267c79486c9235e3eca794cb39161a2aa41d88d99128e32f46c68ac091d34c5c02c449586163ab414b86750ce619c433487cd14be287c54b8b4f27862cec5a183b1092a23b458b8d99128e312465e808711d23ca43a090410ada074c33285bb2a053ca647687cd0cce0c2caa281f709d247340fd8c5900a2540c1a98bb383aa16ec97548ed8b6e1b348af4495a62e2cec5a186c9235d003e02686390c6e18ec312800f160e0c2c24a8af7091239f478b4495a62e2c043b5882113aa3ca443d400f809a18e431282ed11da181c4088815054a35646b28d5b18ba2ecc291851f27e61254007889b118236645878b0d24522aea24ac6370b6e1994a4d84130ff61f4c9ac85e9092a006c91253f3964a57249f985b70b7648329f9c66515ce54740ea8829154a27541ab94bea2bf457c3fb53c58b6e419a476c2ed009a18e431b863b0c4a23b45a7889b1e6623044e98d99162a4c5c844918f10514c5e4cf86cf23c125f644d8f17118212242d18aa3021a2b92476c30b0c7618dc31c8625052e25f498b93c527e61b3447653c5901a4f129f9c2ed1e2e1224a159065162d4f161d882ed061601646429502a62f0bb46a58f331382274c75380891b522f8c2fc872514a6284c54594fb169125f6185829705da267c4be889b1182366498b86c90d9e2c3298bd1e111363ccc78b88c113a61224add8b1704024c5a8f0c5b70ad62dfe02792e4933f07541b885bb17e64f124bec97d0d9e0bb478b899f09122a8a4bec2ed12fa352c79989c113a63a9c0448da917c617b42fc871116fe2c5c53b89ff147e53ea5bfc5b70ad6419c5bf83bc852f23bc59194df23c22c6c3648201101a0a5a8f0c68723c257949f1c1d506e216ec9e2c05125d5478617186cf1eaa1e24acf515f8fe61ffa6a0c6cf0ad635027f2c3710ff13ece5a083b11de13bae6d287089d5b35646b290589b2b36546d64e8b87f63f925f9c3710b7a0ef25cccdad156528e65598e2b15e923be009801711dd25960098017002a259a007cb35162211546cc8e43001e251a477c015135121663b28b1c801f32d400746e9a22a53fa29ec48b1e2d01ee35d85a4809b004408088ef00f617043348b370ce21ba45a58b3f0cea19cc333830b28e62d1458183b114ae285c18585c1103a2bc4026811d03aa4f8c4e389191292394c51c865f0cc216e42aa8b13091236642d284a5034e043c4218b8312ca216431a80490a7a457a51cc6091dbe41047d9910b2ae61aba026c3b105da2c845478a17155e037c6e4804d021a0d5c70c8b99119a17e42fd8a3907c6343c39691e096ff105c3e5407b8cce19a459b8671167e4ad45a68737160617043748b4b07620bb403d88d11dd6079c563407b8cce19a459b8671167e4ad45a68737160617043748b4b07620bb4590830b00f63a2c5579441235d23a62f68edf0b02445413d8b7e80f724e449e88e9138e01ea477c01117e62cdc6b5801117e62cdc58182ed16422d2c1d88d4b0f9e21ec4e088cd11de3ab49e2867b27e62d34403871100f54fce33d8b0305da352c46689c107620c2c5788dc9155e4f8e0ea88072a0e1c442f68fb30cbe198488585b90ada530c41a53c586164f3a756c01116422c0c17687cf11de352c46689c110f62fcc59b81011d5a19ec39b92b500f62d32745c0df1b863a2c18e407b93aa2c0c1d882ed14ae2a3c50b830b0b82201ca838089192e3bac2fc905122ee0fac1468283112a01ea756c01116422c0c176887b13aa352c4e08a57151e285c59f8ead169a0ec440380892136325c391872120a13ab60088b2116060bb443c8bb51a9623344e083b115e237245578ead15e24f1458984891bce2b1a5f9c011160604045f993e2a7df262c43c53e385da2c8452b8a8f142e2d2c1d88d4b0f9e21e4799896d1382238c4778bb5128e4f8c5a287251d664e4c40585fb15e22e24a7f8c0f27ce043c1a8822f28be05145ae53e39642352c466897d162651045578d8d158d072e2dc81cb0cbd4ad639b8785106e1f0438392b50ad652ea9e2c56b0b725682832c76b20c9) (ReplayFast.packedGroup 6 0x5444ab785c11f6e1fbc7ef920705c24e3c1ba89510fa61794a97899501f612e41df836d2b0526560ea85bb0cbd25462e08fb70fde3f7c90382e1271e0dd447c86d5181254bc25cd2f72a224164a0584b923364c5c5868a0b15062cd4175802091f31b5440647ef85c23edc2e089510fde18140288f39132a17b41ba88f88fdf1f4c3e885e50bc6056ca5d8cf90fde469a67cd5310d5a14640394b9586e207542dd813692a30b847db83750b8201444a885ed0c0a3ce447c899586da387496b48f98dfe23e465d951123ca2bbc57293430ab2016a4a8c05105c23edc1ba85c116a225441f083f707ea3ce44ca8fbd2be21bfc79891e515ca33e4576499596a238b42f18a6529a125465a882e10f263edc9488e2d0bc62e5426486670cfa4aa44b589a5003e26544a887650e2a3be49f286eaa5232d440288f39022e3d641ba85c10fb63ef4aa1815b01f64a4447c84fb2ae94a461b6915691f31bfc47c8cbb968632ec57048f991f24796a88919b05d6451c7ab8c6f1611466ea2e8ad1153a446c4c0514785d6466c8a38b3d17c22c428a3c2eb0642283c5278a87161e008455548f995de29bc4fb8ae515da4d0c5668a9f156e12247df92912366011c891897b130618cc63c8855100e457447c46ff95e62b7c17586fe9f7b15d495e896b12ce25444ab867117a312248a34b9596a238b43ee85e50bc6516411982ff02c2056c1cf8b9500e63ef45e88a64972b01c428c8b948dff2d3c5a091a10ce2551a170cfb70dfe52bc2e08fdf240e17b43028edf270253b417083f707ea45548f287d70d0655ea8f2c3e11fbe51dc8f287110ec628f4aa642e19dbe53b47af82e12af552be2e08fb70dfe3f7c9038b5109ba52a418286832a5e52bc1f083f707ea4554277959b0bce2f6c38883910ec6151caa6866103aa103407d92f706623e4c568925f15ad52be5a884dd295209bc34183050b823f7c903843320ba3d3c7af851f0e221d8c1d583bf0cb655342dd92f7216a25c44688e731b930bac6e452f7955a08dc55446ff8cf62e7ca0e84dd08e652bc277856d0cc2196c37f81d30fde54c403946ffa83a52bc2778b9f00a23ce437f87db08660f841fb83f5255625944a092f7253552be26e8b510cf6566ca5785e6a83b2e7c33d86091dbe410413394772839067e10a819eaaf752a434084f109ba181423d8a2d13a22ddc249556f8bda20144e38e530972512aaa6cb1724be2ceaaa3cc6f1629550e2f38ecd075252ec13481eb002a4afc270875caa771bf45ca46ff89ba2d4433d94170bca36147168d01073e1d0c37f5533805e0e9aa98c6b105461ab2a97d1b515e9021604281611a8e3d8c04540858122024c042552596921c9459d532ba6562b82a8cc0df0639508e037806d0ec144465648af30456508a74fc30702c6004c06682c7031e3a7a747caf51d1e0bac8884b8b941e293c5438b8aaa1f282c5258a831715541e115801f2a071dac72c550186ae397aa7dc80f1e4953de8778b38a9d7056c1634e2d8cfe38b2163c2c7074d53663098cdca9ab2c8c59c8b1508aa50d2a67c71b15b146a618291a89a17342c44754cb80be244c22d51f18bd647c42f25123a24637fa813d02715b553265758aed0e262bbaa63c52308f5530e33d8e65295e17a29f9c7d30ff1396672c8822a387470c4044a39a7e628e2a5fc22b07c2209aa30c4ef294217a206dc0db1c112e7e5cf9460a95f056c82054618cf61d042749461294256624dfc371137d2e7e3a08b9ea7f70bdc42141b385fe1a0c13793fb03661e1c00a8161074e543c1e353fb8f1209b40d952c380d200549fd92c2978f1d841328bc68c87190cae954ad8e963d42a4dc67b05fe084c618548180da08545ef547b878e01cc0ad85a6a5af0bfc1e392d70662085407d85a6a8e34c244ca546da94a2a6aa30c67b0e8213a4aa295991cca540476e85eb02c6566aa26c2ff078e4b5c198821501e201ca7b5c6cd1ed55126359803f0d5d50167668272a7e70bac57a4dc18d9237029e8c643080220d29b5c2eb10f54c5e01d8037007243aa989cf07250710049614d799af24b0ca3e8069a5060c1c0b18068a58705847b192c29af30ffc9fd8401002e35e2961c0910c86574c042c4f101094a0e3c8826d25061a04278870ea23b209441083e10ec60e1a7d9c681192510b6277842d29ed335e2db86cd0ffd25f6008863b0c6e0db431c86c91e521ffc88e864f0c9a25f41718421059e1f224bec79b0806335a474c0110c7618dc0f286390c4a25f48aa82a903ca23a47d991b4a44b422433492faa36b54cc5794fb39e463f74334867513aa2a0c5058ac11ef623744a48e5304563ecc362907982225532474c1e506da2d3c59d8af5169223a433482f30e4a16dc7998d4b175232fc3ff8acb128e25ec4b684450fa21f541908e2b1d1e397464c8b43156611f43b181fb13a24d2ca6a832f171e039c13589949fbf5524592497d802218e47ef897ca0cb0b8c3c4930d08464e8c8db8f7e9fbf004431b8f2903ca18e431d86251fbe23a2816d3a308453f7e7ef8669161a2bac6cc8c0d1fb93f7e7918af315d64aac57282e31b3211544a3958d1d7632d403785690ec63f7c7e8cf370f8d23a659d8b1715ea19a4474497d96362c943128ae70cd23c8a100c0110c7218945708fd1040243fc41089d51292366456886cd101a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab4109821508da51ea2efc56709ca149a2eec2eb09fb08ac72c4491858e13f4182808c88f70bac815442d8ac6123c5329388810b18ec04242e1860e33c2168c6b1210e26d452641158456540a010c7e3004204540078011033e189431b863b06da25f44748b0715ee4d1457e866920ca4dcc75d41158042045417f8d5f077e0db419882d105c20e5e07d8cc5074d0b86028895085a30db416883f7077e357c6ee93e3042608543e980fb1dbe169c2f494bb1b810b461df8b67083a075407d411580424adc1ba811507c20fdc1fa82d100a2535451c86ff05c21bbc2b283970f0e1a6c2488392872f41644ab839725c61dd45768f9315550b4636493e305a2159431b83930a961d7c7d8874d0eb23b7c0e9925885a30b4447743938aca18dc3e482e5081e3b7c33042d1a53625948b692ab1282043406f8357008e0bac1158dea822b008495b83930122267c08a87f30dde0b443b1878920b2255c1cbd0591766177caf08dc712d90b460108393022a0254048899f256e1bbc3f9849305c610b423d9059072e1c444ab88f908360d4c4bf87750bba2f0c110825105a123e638883ab11f117765d990590bba177c68595e091f3416447c8957962e2b842448e8e91f3274485a45df95ae255c57545dda4be2cca1cbc2e30f8e15a49c0940f03a6194432b807304be0e5a216c2e31efe1f249c0940f0cb2194432b87f704be493a08ac2e30d92045466f82c92702503c1d081d30faa1d647c087f68727008495b8375085a1d8c47c805129aa28e417085df0dfe15942a5878707261eb43da803f28a24e0420f841b03a60d4c039897f072e09443778bc30bb91bbe5738ad305d61bba5e1d05913a22ecc4c48bcb0dd90e5e5e1839697974164801871b15ae255e1758c6e8727008495b842d11f2014451c82e10bbe1bfc3c390590a9615941ba94d50ec61d7c7d8871112ae106c1a9897f17962624376825107421f6c3ea85e307261fda5e5d0591ca62f2cad3954d13a327445d94bcb961a2bacab18ac092ff25fc5994bb397662b424abcf9d082600bcad587f891f31b248d7879b0aca18dc2a5875f19be3ec49c08f770eb11d7e1728edf0cc2178c20b93f2885b008495b811500a21d7c216905914720b846a381171eb21bfc2b284910e221eec87c895711f24e041d0841b05d20c141a987f5011e196c53285ed2932433c23e86ef17963a3a377cb090dde2c6a5e5d05917662f2caec8c6e979725fc3ba930097672b945878b0d28ca2aea47cc0710c0a23e2248c565111a00fc76f93d70cc212440e98f1900e528e6916863b0bb510b602891b7270210cc4a887d90fb60b8421680850dfd1d7e08a92b7101a0b846a38a39022e3d6437f85650f921f041728edf0ebe23e69eb84e111f128e617080850dfe159434d87c085c318dc31d86fe822b1b2440691af022a15a49c08a390f860b8417289b5042e293618283a0947315a49c0874d0eb21ef476f81d302b649bc0ca42e18d923cac17086ae822b1f243e082e50e961d6476f938103a6056c0ca86610cca107422080fd022a4a6431b8e9e92cf1f543e8826d1e9d11ee13691b708f63304ac2816312cd11ee39d8f3708f6056c9f4896693a325c472995e12895259e1c389d10119255e7c78bcb003a005447cc49129311a6e34d8f368fe72c8c59c8b1515be2b246298ab08dff4a6c4a0947d12ca23bc629916c8bbf024c042879a8bbb3fc4aa644398fa64b142f244038fe62b82134cb2515ea2b8470c8ab284bf2d44134825f27ae0232100c20127850b8621c84728403005c009801512ca41c44b540218fc60084007819f040223a40f2827795fa2c1c5808237160908063f1800f033e0db4008863b0c6e18946ac93e31c3a0804a3f95110bba323c13b82e105a6106c1f0882913aa252472992032ac238ac77c8a9a85c351fca889131192a27544eb8949133a53cc9014277a8fe54443c9823307560f4413b82e105a60b441f0882913aa274c4a48c7924063e0c89842e1a8fe54448988c951ea6275438a89492405080633d820105c2100c16194750846074c82044038cf6107420d81d3058a0afc820870885c3100c3cc8a4d0835080633d93a307a213a43a09346833f080456740218b820dd417086370c76008432586050c0e182476f84b922aa004c78393c3255650749f1819f23c912e616f940e80430b8431b863b092618942e08f25004245547ef952f07ea279c90384b911f24bdc7158947196a312465e8e731b860bac06f8e1906ae1114799831b07561a34a37826d13a23d7c27e895280433c94170863b0c4a170401093e30bba279c9f1920d28fe54441ba86ff13ea32544ea89491ca651748a395608bbb18ec31b862526d2004c00a896525564a6c00f948912d5176e1b88bb280432e7c9c0802105fe357c1b689e7042a4ee419880730312108a010cb9f27020b8431285db0042014457089511471176e5cf93810cf618ec31b87d30faa530c21994bb0bbe0fd41d3801504ce54ea010cf25173e4e0433d82e10c4a0dd42e0805112a227d42ee85db09e21f7471682e9060e4b4475c895712ce2404019892d134a00844d445dd973e4e0433d86372612530cacc80fd0bba4104674c1d3032925461b88ce88fdf19ec13390410e1912e658b8b491676366497e8eec85c317047db82e10fde3f7ca05938f240e) (ReplayFast.packedGroup 6 0x4ec223cc53d01f218e430184dd18c615bc23c810114ca057eaf1815f0e8608440454a658c7211e408080f90a7a19ec2b786030bc62da4a7c8c6305fa35542d78a650f221bd4783934522da4a6c3578da706ca07ec68e89b094cb15bc31c86030bc611e463182fd1aaa16bc29e94f901f22da4274856d09ba15ec2e08a650fca26c44db89b918f232f448d8caf2b7e2d4c0098015268a45b494d801f23ee3a9c6d4836522852d4e33d856d1499299633d8f07149b54a4ac9904088f3032431c80f90a7a19ec30184dd0ade2da463187b900d234ec0b092c32556099c3a1896522da0d6438487e70ec626dc4d78bb51a1e3afc23c453d8ade03e43018b690c72178c274856d0a7a024494195d693a32c546698b388c872bdc7628afc8a7b15bc31c80f90c06178c274853d2b0227f229ec6390ade180c29e89d101f114f607c86390c0613742b78b6906ea01a429e8d3b2586190c6bc92ab125a00cc00f8a8d128128e626e85e30bca13a40aa8f37246527f62b789d189ba5454ac4484d9dd61aba36dc215217514f631c80f90f7201a42e9853d2625190633d95308ba71e3c2778bdb0c8114f630687471d2d04c6339853c81f315bc31c86030bc61324a7c80c928c603e45578b13167e2d2c578867113fa2d142e98b0305e61d7c56340f98ade18e430185e329f2318c06480f903d2528c42689d10f1633b436d95d72b1215a43db815507fa01cc20f83d1026127462b786030bc64ff441b83931e392136a5183f902c605840ad9569106e20d453289d081f318e42b786030bc653e463180c90af6170488780f9109a0bf42d78a392b121454aa98ced1e3a4e8c41885412b0610343304a39a90a31acab58a39150e2cf456c87e506b20ec493a9237136226e4146872b18f232f4657957f26f528e6a428c6b0fca26c44db8c79197a246c5da937b2b7e51741ac83b124ea48dc62b918d051a1c848a840f98ade180c2f18c6307f2058c8e288372aa6152c3cb85930b36097c16285af07420efc07c49fd8ce21d9438a8d88909b15bc3018d55266e164a2e9c0c91d461f54a5183f9106e1e2c2e94131909a15bc2f288370f161b6cac489fd0b2605548cc813107bd27464e887d119f1084633f82110d5d27463b1878b2b5a0054a3e8f0712f650844b5499f961e558c56143df883a0f7c210497fab3a26c24becb3915be3b4c564495ba88e2b024abcb3f166e1c6c5a5495194ba2b8a320c56f0c821e3c277926d0bd61a04a4547938cd20bac6f382071ce1190e034864312b645b40b1879291e319ec99e47fd81d216621e6c5b50ade4ba407a836f079a16d41b78b53007e1ff2350d1e70e16479c350870e91d342dc89f48518ade1834a8f8815216e4a5c2cd47f3819e04a23f8c6cd1821032630185ad0c72032491d8e9c81f349bc07c47938c82320a3afc48904560d6c0868d331bcd1b465ee9087042e01c423945df978a4c22266ce851041131627285e8885b50141d442e195ae2bac5128aa885a311546d68aa2843720342db84c483e72e6459241f184ce1cf438441e584c60e9a0cfc2c710a1045e56b82eb15d50046007863900221f7c8ac40858ec623c2010c0710c0a3612007c7e3004202140078011033e18dc1b681e51e52335c4748276810b00842db8085077a2fcc367856b06da478431b926729ce0b42042c021010a0bfc6af83bf06da279c9dc8cd708460cc466281d501f60e9a042cfb7004216dc1ba808507ee0fd408b91550c6e158c32d866329ce17b476f81d50ff61f440f8871128ee502a0f8c21b2655045e1fa83f707c216dc66b8353022e18dc952936927860054009894125560baca83411787ea0fdc1f094e72476158ca0e8017002a004ca684085804216dca7d875f010a1d5c08b86370c7645540f887d503e609a401f87f125de4e0430285270cca50e49ac42698b6e20345bf41f38ace19449c084b929d601ca0f8c75f022e18ec01085b729f618dc8aa80850eae502c99583750fee1fec01f83710436013c2f681f1060a0c1c6e880fd2952177c94281d3258107c631b81f11fe610fc64941f1a6b212fc2b39381281e0afc1d04117804216dca7d875f010a1d5c3c98d470da24e0408b87d10faa10e41d0816102b607cc03981f1173652a42169154822f00842db86d1270253ec6a3875f010a1d5ca05932b06ea1fdc3fd949f06e2086c08b85ed1eb2196c2b1915504be367a042d4fb0ebe4cac7ef952f010a1fcc312863722aa09b417084cd02361f541d083a9075608745ca82691c3223e697b8ab0899b00842db94fb0ebe02143f9863722aa09b447c871105c21894a97932b1fbe0dd43fd835306e2013c10d85ed12a21f643ed8305295213c42f4870f072a0b1420f81c1099a11f49ac8445286a50cc97b8e271b851336995952f12ae50cc97b810d01be16a426691fe92af2ce4a1a8ac91a5619a42be8bf692a310cc7d985670a4644ca47cc2e120ba2e04a5447f3804216dca7d875f26560dd46a386d1270210cc7af87d529521fec26e8dd706e217b4388821b9fbe013c10d94331b2a4bda10dcb47286a111410d475f804216dc366880d0fee013c3ea875f05a218dc31d92e50ace19449c0841f07420afc1498ee685a316dc36687f70faa1f44368938108720b441d0815b08c626d403985cf23991d7e5cf84328ddf06bc331469b8d5e)) (q (ReplayFast.packedGroup 6 0x18e434d883124463044ac149a18ce21fa45ab89b105e626843b28c8915711a6e2a3854b012618e488392cf0cc113d614a825f09ea2bb434d835d15851a6e4b58aff2afa1e5c3b18aed05e618e4561822b0fd626dc4d78bb516e650bc1a69441287d13d614a825f038e18e40808b9b0fa613d43e883fd221e0734abe8763179619c434d835308421edc17295348d3718e43f48b57136239f41798c79130e508462b8aeb0e2252043568edf0d352f2e31c81011f7219c457186390fd22d5c4d88bcb1cfa50842b58afd2bae2fdea408ede89eb18e400b801509e92e6e41a83e123b24d1495582f3297225025bbd1d911dd1a6eab485e2852b10e412f863901920a544b583f9238a20d441b8d470fa21f4c2a5869b0bc60f042f683a1294e098c2228b768d3718e45cd429584be071c5fb86390d3634dc1fc91c5106a20dc3e987630a9631ac2f186051dbe4e042e783a1052a361234dcd390c72097c21c83f9106e1d8c41a87d30fa2071c064801717ee004c00a801f03d2471449686712556170463c8987134644e462b82eb28fa1c448b6869b0d5a53842394d378c7207a45e0c56517821e2c3e087c90fa60a7c76f86610bc617940c095d09a171c84391886298af18e4a0c4bf78c721c545fb83f9238a20d441b87d30ec6152c2f185ed0c0a3abc9c089c90742262c2c64bf78f3a1e5caee496b802e004c00a896a97bb156c3d144418e563cb20e3c1c718ae097c0e38639088207a421c8f070aca2f043c587c90f821f4c14f8b9b9dbe178c68585e4887318e4200816127a210e43e991828883032459186390fca0fe488791c5136220d441b8d471e0e31243e887d30a96178c2f686051dbe15fc9c084450742098c5bb41c78882362412f863917ba3bf48c48d37038e2e6c8b689af27f21faa5eec6071bc62f149598796978b18e46c488350c0e378c2a5910707223832220c6391b1220d430381b528ce2f14220485f8ce218e41d09381077e181456e85e305d6132443d89891fd5097e31c825f10be2cfc5788b0317ba528c5a24bdd85e60c84563485f8c72097c42f94a317b92f2e33889b1136e26bc4d18bb51a1e0bcc57b848917ee379242fcbcb04be032431c82a907f620dc3b1885f163a283c5278a8715fe2bb417987e5136226dc4d78b9f18f223ac7998bb516e6343c8fb8d790cea22dc64a825b07ca4c9242fc63917960fec41a87d31a721c5431c8c79130e3abc42f8fea9b2b39f44d18d3884bf2f2c31c83ff106a20dc3e987d50f1a0b241d083ab04be2cfc5a28af10e2a3e0c33889c91382352c4c582eb1fd62b7426483c70c0a178a12fc63907fe20dc16488350faa0e841d5878d0fa62f2c0649381077e18142f185130cb63ed42dc8d9504be2c7c5778adb2aee2ab26cacb1d15da2b64abb8aaa84bf1c5480a825e979736545e58c5716952f2e31c8bcb1df9365631c83ff106a20dc3c694551b131f4c31c8f729b0b1f44a24425f8fd226c463c8639138620142f683ab04bd2316a748fba89eb004c8f890ed0026231427a4b5389de1f443e989bd0e1e2d4c00c82709af347dc83992c6992b0bcc7b08e49192a2e0c11783e3021e0d426aed03b16d933063b78cc09ab319ac6a1c35919a534ee4318dbd10863254087889c9a3b053c1c44d0b82b65742678c29504e533b67248b6099a70bac5ab4cc1845e475a64ac86b1706043c9354c93807600dc5024b9b8026005c00a934528fa45b45cd896a99074c9c1a44c6b966a508469c4c57968219c4ae787e498230bf42f24bf7868a1b0a5e5c78d03d22f2a5eecb012baa1f925e5cbcb24460b0c3e194d91e892f2e3c68836978700dc7894bb38fca2e7e4d889af1e66343c33a85a120f2168a4c9c843132526864d08b00973719ac92540f9963e3efc58440c981f2032431c90ae96d30b943e14a6582b245c2526c8db150927f653590e914cd05961fc91c50865032631c80f918c616ac06480bd1aa90326526863918c603e490094f90ade180c5b484dd02ca03244fe844514ca18e430180f90b56318c0d5865e94cb00546a1416581221e440b2808d0d0629924a8ce7d136226bc65e8b73069a25445794b9995921c945624b95805e4d5a5bfccd516712d4e04984ef21d90596048806902c92996037806d145a1d84278953e949b03e42b786030c7216ac2f189fd1e3a28e62b1865a93fb357407c4839a7aa06d441c48c580de139404581649117084c95f425f84be2312426c7d110691ee6a368a9e8ba70a943ad443b88763fca29ecb410cd62ce20afc04f098103e607c85d30f0a14f40af8639019215bc3018c632bce2da426e8a3910624ff461e87d12a2a1cdca9446ab87f61e4441b45d38c7203e42b7853d2bce180c5b4856d0ba60244aeb45d381f218e42b7853d2bce180c5b4856d0192057c63184dd187a1e442e9867b1499174e2b780f90c0618e426e853d2a2a4ff229ec15f01f2032403485d308f34a0c61e415f8c7203e4064856f0c06318c5b484dd0bc613a40af878503d228e441887d108f227f439b9529109911e60f887b882bf03e431c860309ba318c2b7853d08f22994080815f0c0629942b780f90c72178c27484dd16d2318cac4888b0f221aaa445c56f01f2180c5b486390bc613a42b695d68d5719eca9490410d5605644458fd894cb03e42b786390bc613a43dc94790e86) (ReplayFast.packedGroup 6 0x263e26987770dd524be2b884690b3600bc35948ef83ee51c2371ca7f00422a5a33bcc79189227e4402857f051e05e42868dbd1092017c4408913131e1b8c49780e3061e23bc33b8f32925f0024058892e8dc731242bf850d120a1154224873311de038c05880af1e661b8c9d248ef989215fc286911511de2e0a6acc009015e4e942e4853509b1351e62e88129a6f164c40888150a46317268dcae9190f18a475246a58d4a1a7a09dc1bb027531ae64390b498af16b46aa4c11a0062bca5e9d01329ca0d3a5e5cff1169d2f165938b2f0e362ca25e0c9df0b062e6e58a845516712e062f88a3c96fb2c9c58c8b29161619ac6fe4b77954235d455c4891912204b25b6c22b090e1db43624a398c6e28e25a9c8051012140c0b7936283cb0c140f247fd8b6a15cc3fe4a5b80222cc2524c8150e8e3192514c49b15e927b6241848716bd2686175896d12ee2dcc42a88d7150a092c08f831a8cef339433b873291df23dc177873310bf19e4799482b80e61d4c7a846b78fb21f6c221469b965e18e659385d7846e2caa062c0210189174600d811a8a570d941788e1e89eb32d44f88c790cd637841868f3288f3204428f86648873151c2a88662872702c40bc8b7c852b03dc036836d20161f6c9d784692692166a142c6cd0b624d4a120c0f706de16d49ae813c83d3186c86441bf96f6160a0b2c57b0021054657d8da915a9035e5718da91599032633d90410d66085410993470177145c039406980d202ec6b58b4a817702ec5b6802116921894a0140bb80d218940108d6b169e39a45a040698c4a00840348b3f169a2bc45a58b45166e384c33589d50c0e22d49b58adc80d3189401085c101762d3c5a08b4700d22ce205dc607116a02ec59e8aef166a356456d40bb8176181c45a862501921f944d78c391f6e0982064c0210b82287c52f8a9715ea2d0c59d8b2529662b8494f866b0e261f9453e8dbb05d626c49408c4916ea453205dc6071e8d01a63b38e130d6e19ac3898cb913aa274c4eb852f12e2261c4ce86931d7a2f643d18241050a14ac7e582ab1b2d013659295bd1675008606480110c72035c0a880210c72035c064816500d2013456e87d32bce1f543e8910b0d5602ec61e4165804218e475680d680d3008406b806908f1008606b86390042054604a878f08722d4c418402181ae008431c80c90d5605443c281e92ace20c4abe83f90fa24ad46ae41518c721aac5778393250647641fe81cd16021f443e987d505e6579caf180bb020255cc56d8d8506b2407459a41458e7a29243e14101853e0a9420f402181ae18e401086dd02ca13d43e887d30faa579c35585d102a21d8c4158101028a02ec3f28c930ec626dc4ce8173135e343c5b98bb5136231e46248e7d032e1b7440e85c118ea42046bc8295192a527205dc6392bc6073435580c92746107c20e829b05260a7c9c6836b284a2e0405d80fb037d051600b8013002a4aac496890100660bcc3f289b1136e26bc63c88eb1e662ed45b98d0f23ee35e422086730cea22dc5c18c9500fa0f940a2410181ae032427a8151105618e401086ab0fa6579c47781cd0bae1f9c4d78ca316e6271c08045d786a6543468d410181ae032427a87d30c72008408086ab11de578c0b285d10fa2175c2f68ea7100a3a4c56987111636190610a86ae8baf035c06484f50fa618e43ce80210d5623bc2e88ae705e6579c8ce90751b9905460b285d10c72032401086ab106e55f41f089ed11de004c00a92ab125a240401982f30fca26c44d78c791e662dcc6bc86730cea2e0c08781511409174631c80c900421aac27a87d302ca2be44fd8a3b14e62b8c3f289b1136e26bc6248c79176a2dcc6879345032e55f4af1876304f639247b090811f72097c6de8d3b05ee2e0a27ac0c90c7200840b286dd106220d474591d90ec60f844f68b77268a004c00a92ab0fca24b4480803305e626c44db89af1a9631e44758bb516e6343c339867523ee35e422088b7192a2e0c03e8145828a096c9cc41658c7200840808d6501922c8c5828af30ba220d441b87d30ec61e447838197039a578c0b283530bad059613d87e5136e2ed47b08e49135e343c5b989b118920bcc52d8a1b1526097c69d9551088a190459c86691cba2b22010c63902ca0fe4aaf8020887313bc3c7863917b6528486985eb1802522a1c9c0171d950a5663c91f7189231d414a8d7884bf3dbc12f8c2e852b258c45b889311d63ccc339867517064e0c0599129028a3cd212fc50d0a1e31820e3c0b30715035e31c80d7038e097c5a2878b106e0a540808392852b18e40e380d704be577c5a2425f81ae2bc406b81c7167e1e7412f8b4b0e2a1d943388639052a2c0c179887b23d226244e385ed18ae1a6c911429581ae071c59f879d04be2d2c38a87650c720fe48e28835106e1f4c2a585e310be17b41288eaf17a6019212fc639178a3bf20e3c0d704be30f421c8b0315e20bcc59f8671134625ecabe87631cba2b1a06bc2950c7213d40808529038e03244d08b1d15fe2bb45e082f3150e293c5078b3d0fca26c44d789bb18f23ccc5b98d7923ee110433986751706043c50280d70d764f9c1a849a1852a18e427a81011782071c14a89a115c62bbc9a187650fca28a44d849a1838e0a5427a86710c72568c4d083531b2a4e8c5cd85ed1f724c2c9234b9b8126))) (q (q (ReplayFast.packedGroup 6 0x14ee5868713161d00ce18d831702f20a3c47a401f820e20fa00bc047175d005611594068027007c9e18941001e30f400b801500261f944d78b73006625344d3853986ba4262019c015002e004c0078c3d1282007c9e187e5135e2dcc61c89b7176a24b44808033126a20943c092ab06ba08aca5c834f0f9a0bdc17a95b9034e3bda019c015002e004c4d3801f2786003c61e89410fca26bc61c803310421e0400a8017002624b4480835d1c520d0c5cf4033802a005c009800f187a250400f93c30fca24b44808033103e14e44af81a906ea005c00a8013125a00cc1f888ff0c62020a29cc01f2786005400b801307da269a1c9cceb0efe14e436242018f9a0bbc17888431dca21bc3c086c0803f003c61e82010fd6007c4d842019282003ca938c3c803f003c61e8d35002e0054009800f187a007c4a9866904023c1c7998cb5103a2504480803311622ed41c989f1185632644d3866906ba08ac72e82f705ea49a4668853b084e264c3c14393802e0054009801f12a619a4010903f04023c1c7998cb5128245ac63c8c49125a240401981fb03fe0e4c4d492ab002e004c00a82f3129a49848b682e9004223541df9370872717c44ef8eb30afe113c34783931015080600b80150026007c4a986690402005c00a80131965117639f867b2361007e00a80170026007c6b589a4803f003c61e8941002a005c009801f13521f944d78b731362241463c8c49004240fc4968901006617c44ef89f9100a344c0bc828f0a1a2e2422e894d14924aac115901306f64f9c9d285350b91117600a80170026007c4d48021207e003c61e89410fca26c463c89f91892277c0bc85f1100a0a3c480892d1a261434433898d1b7a24844498863121a26dc5da89050d0e00cc1ba92ab188210a4781845b13461ccc5b684d8803f007c00b80150026269c00b8013002a25340078c3d0fca008481f8941125a240401983c986ba26bc5b9822b20260f8c1f282f31a1e30148d284d0803f003c61e87e5135e2dcc4db8bb51282005c00a8013125a240401992ab06ba08ac1e48b71003e257c3b1876f08ba0f84a5c834f0f9a0bd417b955b2b71257e4d78b7304560d744db8bb50d821f341a68349034a19cc36291ed1a1e22c475f810d021e3bdc5c1895f22b911761e492ab001e30f43f289af1a1e15ec41988370fa6375c31293491b3238ac4b2845d225d2dc633d8021002e005400987370f0a26b438481f10d66085c1fc8dba8793003c61e87e51362008400b8015002625ac33883f9079249847994a4986ba269a261cc4921b23cca216c4c31ed90f2600b8015002645b475c842d02ce01b41e48f6692b325642878dbd0bfa0a346264935801e332c61e48d5802e0054009926105e645b4638894c8dff30146cc84891bca18ac5dd46d196e2327a261cb911491010e176814b020e0344373886911a900f678786c4801f1bfc02187df2a121fdc8b6800f0d9a48e44b2894125563a3c94d400faa1245b400a8013002e003c00f803d12a6250410392ab0bb60d54115929b1342326476189a5102e25aa021c6ff002a004c00b800f003e010c01e93c30da220343ff929b06a60db44a092ab22da0434747822b12ca2a1426188db11be23842228c49176a23046e18ccd248626a46f1947c8f27490c314907a8da300540098017001e007c01e92ab0bb64a6c36889650d9a25044a9915504560d6c40b8cb312d645b4761820713411b469e180150026005c007801f0da2321c49a88510d4a52a2368c0150026005c36846ff8dfe005400b80130b5a26a42db89650b764a6c007801f125a24040198021207e4aac24488bf128e252c6248bb51f7e25ac40b8f070be2277c043857f01a611246e346ffa786005400b80130b5a16dc4b286d1801e007c0088c87207d0806799926122d9003e00a80170026010c01e800f1cd22592007c00f0fbe0804604916d255625047478fe52535080600b8015002600f44a092ab04561b3c364896512a619a424490eb021a176c94d400f802e00540098941255608048b686d10d9e1b244b2895304564f0c00b80150026122466889811182327c49a800f295622fc94d46d1840245b41b693c3128230243ff87d11ce61b444b28489255608ac81f8c9f12962ed46688ef90d8a51f44b587630e6e370438389ad29751b462d6800e84030c2c9e18015002e1e4c008903f1ce618a437f947d0d92080433d86d08dff005400b8013061600f434385db0dfd39ce00a80170026010c01e8e688f274aac4a08355002a005c0098043007a39cc3e9822b0f2625943678bf30b62130c142929b088a254c10389a118551e4e955835509123a3c94d83710b6a1ffc3c986c928f93a3e1158355021a3b04742ce4b150939ce4a092ab05d6005c00a8013208a4a6c73889650b5a1fdc36489530cd21d7a738c5b1195539a62db8e68938b0a144e24e698d9e420a0e8c0f303a204d2713c5671f9d387e2b584be9c3b20348cc8deb86da1ffa6f1d2011269375e3e88743265d36ee5b3816700de060c2798eb7198a1cdc3834bbb821e2eec6dd4dc798f2312440288090e5a2dd44318f032186210a6ddc6c50d861dbc8564d9f8326188a6cbc51b0a4219826cac5af224d362606e85809b0b4ae44104d75809e131a6b2c7d50fa603dc95745d5901a075491685db012617526aec36d19ad) (ReplayFast.packedGroup 6 0x22b411583551bde53d41c9918b243543a61b885bd14a62bbc87482eb26762d245628f6b06aa2cd433482070f9e3ccc77d88d726c214c611588ad11b625ec4e98247231653d41c985309bdf08ac1aa8dee8e8f1d1c9cb4cff877e33fc4f393b9084543a687490ed8d9a2032874c3710b7a4cec5a4862915de2b6c562822b166a19a4a168747168e43e4a2d82ff077e4d2c2e090e9198a43dc87650f985e60f9c97850ed877e3ecc7738166a1d324ac7918b00a1cb0dc499d50df8206490a77dc2eb1df543661fc841ca1970f4c20c50c99e42315a861c5ad0ffd3c8634f860329e118363068010926b2d0c5838af505e62d2459d804d27e121465a18ae116922cec9148aca8c1b3c843068f248bbf24d400888e9102a16d49bc85df10a1203e79283f9101d42ee55a832115b10b2e1658234a16f4fb42098d9f279523e647c8ab2a16b016455050af95463c9c55450ad8f1e1e44009492795b6249c56b5099aaba2aaa842cb1f157a2c741908ae6a107134c9ba4c47882216b462387faa0f712248728d98a0f32afc3148acaa0eb0f9c7235073abb250c2838d0cb1535410ea8e8b24a07f2b3455b8ae7153e314c5724eb596622c9c5858abf154e2bec58c8eb515d110463298cdd0822355a049c09301221e6a066c0cd011540ee8818ad69ae30ff420f4d6d95ee35fc57c4d47960e0bb45704d0d859e107a208c6530ea2104439c8d60931b0e8c1638eca8e930f9c6b846539022186c6a344118d921d24329898d0fa21fe42088812931b1d24364898c8ca71d2436487cb1a1a1d2436487cb0fa21fdc32988109a1b35b4686502b8fbe2a22493cad120a62b4a29ac53504b222f449380830c5e39aa0c6d35100de0634988500d8d9652b2805c2e307f61082801cac30e362b027a7c525005e3d3a7f2cfe518c9021604287c69fef489c5614fe587ae4c727dec1d50b7219927cbc6751e660784361494d929a2a927a4c3011fc939561ad84fc87bb0f747a4474787aa3fec5fe8f970e8e3ef2609c10d06b638ac725906893b3395472e48d591aa41023aac01d0cfe42123a9c9d90b8d0f6e1808303011503266b483db07ba1d4c6328810801b1d5439f92b1182600340c980c881d703ac04544918c7a12427f8c62910513f9617f8303268e10dc0454fd98cf61cdc8374fcb883a108c16182e69f7b06441b68fc6892318fc00941f589220b1c0fa8307860e022a7ddc5ad22bd23c62d888f083631ecc33281b10cb51e263c38789002505060a0919c88bb132422e4f9da45e2012296c76d0a5a1e8a606caad15de04346064d1986aa34626eac7370e721c443b187890dee1e1c3d88785002606d40d78f9d1baa2ce47dd8adf15e62ce40d783e108460d4c5648d1985d639bc68c8ba29f7719a45798b4f1f662c145648e5d176a108c1b688df0a722d2a7d9c2ff074d37563c287370f121e1c0098f9d035e1ec43b183e11f662cec57a866908460d4c7dd8b0705e637545654fbb8f121e1c7654fb38f121e1c7d980129f6f0ec478f4fb38ec61c441f08fb31479391e1798e469f6706bc0de85ed24b13e760d781bd005e49627c0c7d71eff1c242a5870c8a331c24387851909e53dce29085989ecf03cc0c98596827316d41b780f502713bd617990de83d34ac40f489649c8b2cd45868aa916662bac2448fbf021a3bd2047caa3118a2bdc7228629162e2ff445a8b9107aa186c0474f5996222c5411b8b0c9ea72c447118b348dd332d462486e89e933d24409402b953e00ac5554f5195de2cf4015c2eb00553d3e1d185cf030e01ca7a3c5ad1e56165c8938f4581da022a633c2eb2a012d4626e8b51011520f641e8e8c9433277c2bf808701ba034c50c45758aea319a79cc26f29b53cd63c083e910453cc61fe8f2d87f6004a795d34927753ca635786ad042a3c7623880729e3303dc787c6190b2d3c1e4db89af133a30e43d28f03a01a2d2277ed2a7141537ee4ef85f11bf53bae3ea832e9dcf0fdc1d04ecb87ee004a75ccab306be2bd2756c5770aea022a05fcab315ea0d7c0868e28811f3d2405f875a811b1d9c5a2408b8116023c04680129d4706d420c4e9f8be215fa74bc73b0ad21f02627d38107ee107a622c0df040e0d541758e5f188a313a739cb210be22cb26f1c6610cbe15ac2df4dc7a2ee410c5ae4dbb959a2ad480a822b18650a4e14982e69b0700ec01b85a89a6b16ac8974d2d8c4e4f9a666c5f5101530368b98c0d248532ce9af8d82976f3be45db8538989b4d7ca8d4c41806e00e45428a36857b208415e8824987b0dac1ea841c977722e441f814b27052e463ef8b71a3b23a2c009863d1fed2926572801115d2321c57a48f58fbe23d460449a9a0722b321e7cf6d0ea618741e78814934f18a469649a5a5162bd24c9c7d3262a561c07a93b326911fc614287f0931b204435685211a19259640a861d1f2d216642c8b1e92a7148c2c9494d88aa2a8a1cbc3970661250658c8b1f15ce3d943b58792925b164c2cb85230f2923161e58815125a231449ac60d002124b61e58813102a14943aa82ff003224b47cb80731b2602f49aa492d80da064493848c58796204c40a85250eaa0bfc93b82991e7a01cc462819103d649c23aac2ff0796204c40a8c130ea61d540c394e90426169a480caed20a62baa47ad5091ad616dc36a48d58d4e4702399c3db1025)) (q (ReplayFast.packedGroup 6 0x13f6175835509f9003e3ef8e8b106220d43c783fd001d29962a48e3a94a3366458549a7aac2168c6cc810d154524ce30c8f4683f3084c0fc485b8fbe40d4419879109211b8e5288fd3011515de5648abd1d1a2afa0acc15916910dbe693936484bf1d049d1836d04be1d0c820873718121a9c19b81891f950c265a78b0515922ac48c78af305e6422472a42798ed628f212fc7d520821d0439b836d25a61f545df93a303eb108c1b7841c833f00340accc0d165503b65a790891995035e5838b2515662b2c570836101be374a00fc73f0042067c3a190410e6e1c4476f80fd04be15bc90092d503ea505c13c86e30282004c15480d715ba2d2c52b8b4d142e2a3c5818b13155e36a43b58489138e27044a48e5318724bb472486c51a0637946e381e3003d035e3a18edf04be03f439f86e30e6e41040cf81f504f2008438880d7011605640768c631aaa18943278a65075640544e18e7b169d035e3a18edf04be1b8c39b873f2082067c07e81f504f2008438880d704be15bc33d85770fb9035ea4a82e9202a1f944e189b1136e427c63c8cbd133a1dac18480d72aca05cc51d895f1571050676f81408dc71d0c0cf825f03ea15bc07e80210cf61b8c04587e11fa91b8e01087e114a109e62b78711168e2d1458087e5136231e46d4880715b60eac0e98d6514ca3f54045425f81fa1cdc12f8279168a1806562835d15dd09e607e8021018a1cfc0cf904102d21c4433d82791696295c5a68a17151e2c0c590876b158e180435e86e31042274c4eb8c79133a47dc3d18d1710b617e490a46bd99020b54646460180422d343b58a5709123a943718c8104523a4213cc25f0e7e067c82085c10c02324c13c460180420a1e7318aca84f30d4c0b487110ed6360435e8a93160a2c8c3f28d171cf626c44db89af050e18cc624899d1872343c49187a30f4a208c6408b651ede0b4c1f081d310ea180486589370b0209e456f855b01b23c4c6f246bd8ed605a438888070d7a27ec5398af90fca11044db89af1cf6267461c87a30f4a376441146bd8e2220143b591f70d7a141c70b46bd8ed605a43888d3d0d7a3aac0b946bd97121f94143c9b7135e267461c87a319022084467882284bf03f4010873f0e6e067c2e0904102d21c441438039170e269c38887370e7e41040b48021033e03f41438039170e170412f8b4b169a285c5478b030ed61af4371882113aa274c4eb894918f226746cc844123ee2e2449987a31a2e156a371ca8f142e00845a686330c6221ac6bc89c118722d9457846bd84522b1a12fc7e9136226dc4d78c4918f226746878c7504be2c1c5a786e3088247dc6bc8b8912c624cc5ee85110c6a069c2d28de50d792f762d08d99091a1af635e8bdc84bf1fa44d78b5b1362312463a8d0f136e2ed44ce80390ed630fc73d817304be1e8c3d281a9057221ac43789311b7a22a42ad82d71d7e12247cb8230970f284c5c3428781fa008439f8737033e41040b48711050e284c5298b8795162d1c5a48b1f168a2c046d98807100a0ecc2fc8dbd0fce26bc61c8f3516b64144744886a9377056404542878e7e008407e819f0b8241040b48711050e269e5908af916462c945018a7b0fce1dac4d88c2f18f220148fb93f6850f1c4439b873f208205a42e08021033e03f414348418d2e03ac1984287850e21045a78af3231e0bcc4d348419376297c5a686e3143e2bd43f382f3136226dc4d38c79176a0f941f18d7910d61db44208c2e937726ec57882f307ce269a4ddc76b0fce26c44db89af1e0e32e463c8bb51872027c5c2844123ee1b144118b6513ee2e1a143c9fb14e62c0c5828b070fce1dac4d889b7135e32e47838c79176a30e45c2880708821b141438822934f0d2447189bb0fce540c5a6457781fa00843f0430980b22b341848ab48aeb42d454e41f58ade13c42348c4c81fb1d0c76f80fd003215dc7a3801081fb410407e801101ee315a07ec0fd0ade004207ed04100224b5462b904103121d0c76f94170e821cdc07e91b90b5a4f2a0cfc19f0c7618dc820815b0e863b7c009857509e21d049c081f48aeb15d4a4985e88aeb3d8c9e08bda833f41040ad8741033e4e0479c419fa082056c2ba83070e862d444d3808b005e06442bb819e934f2d44a5084ef0bd6061c0b180731dba022a183c305060d11760ea85b90cb90f36231808a86df0b0c9dc434586ba26dc4d7895f176a2dcc687934f1bce04443e6917f17563e2c437400d8b760dbc0088b2b21ca2d244d38b1f079a2c4464f86292262251c62489051ff617b42bf8f530b8e1114006845c816b1f34244894712f6366460285a51a061b0c31580b5068a0aec78949a7a1ca269a4f4c0512321269e1b7801116562c7c5a383cd162204745a485f11516294c50984890c523e146888677128d1ff624490bc8bab197c332863d0ad90dbe82285b5079a0c0e028813b86e204ea120c489035b19c44d3413b83aa176c09d85d4827303d41b785b500a209047438139035a1ff408d89e9060611c4882933f06651ff609c836f0b6a3a1c0d687fd02350f3657790e9165600441b889c5166a0f3456d856f0b7a32cc562909185d619a41aa9090996743a45958011079a2b6c17590f6879b15bc1b88cb3079a03d41e89582a1ef0dc48748b2b0022271459a80211692125c08e8a8b14a62b144e9897b11b6) (q (ReplayFast.packedGroup 6 0x2be42088b050be216f442586cd0b6e3c245838ae3005a35745674a3ba606335a425caf7096e2be40088afb0b7a28ec58084110d922c1457185f1101a539424485a5128e252c6248bb50afe11146e08aff10962ae251dca3b14e70dc42dd83030ff528ee5718af715422ae4023848914e628ec115835b29ca4d3c45f8b771112252c8ad88fd22f532363668ce0938b1b243fb44b7991a2ae425b8b0115c608ac2de836d138a2bdc2d68e9d1bd62c1c352876b15f61224314803c991b2ae45718acf191a2a8469385bc991b16f42da8371138a323225bcd37159e16f43648ab915c608ac3f88af70272122455094e506b6011c9a788ab122a302412584a30fa212da69bc5bd0d922ae45718c3d1542349e74787f115ed30f62da906a970f19f404545bd970e1f7c2de8afd157216b46938d31160a32fc5718acf187a44f2698c7df188d349e2de8ce7170d335e2448917128e1694602810b175d32ae2d68bf3191b0c0c8224c3d86aa08ac2d68aa129ca3a3c5428af711b649745e7c7d321212e1e5c385bd0b5a2bf455c8bcf15fa16f42d68ae3160e19a457b84891bce26044608c9f15f615bc6aa869f0c06484a5e7c6cf0ffe0d4c571822b17e637aca728acf1cfa506c5424b87a8b62c142de88f5988e21b630b85ad0fa634da2e2ccbf06da4e5a2decae300222bec5c38b070b7a2bf457c8aa10b8a23d4a2d8c3d160917163348a7314762b3c73e8bcf01be21ec6a587cf0be217cc4ea8939119a2c146338411037e4d9408285c510d930f640b8afd15f219a41b683d5272e2a6465f85b7011d23d61b6924911e92f3e5678e7d230d16f60088b870b7a2be25c3cb87187a2c142db87df197e32ac89e4b8780222bec5c38bcf160a30f640b8796979f2be457e90e30be235b25c3cafd00222bec57c8411160a17c457b84551afe15fc38d893915fe343c68f86252b5d16f657d8afd160e16f447ac8f515ed16f65838afd0cd20dc45f985bd1602516c3b58b050ff61d1c5718e7d1cb62ae247ac6290cd2390c75d85f10ed62e1c58246bb8f9a1aec1a6479795fe35ac57e866b191a2c04389879716062ae447a8acf1df62b8a3cbcd6b15fa1e5c0108c8d16020fec57f87130cd62b8c5e78aa129ca0d7c66b87eb1c6249aa5e7c1d5187a2b3c77d8ab88f2f35ac57e8aff191a2c04389849115c61e5c3b28bcf16062bfc6468b010eca14a46b58afd0e26008466b8aa11a4e16e42d7920e9a4f07546b58afd2646197c2b185ed0c2e35b266bcafb15fe1d944fd8a7306be1fac4d889b7135e331c5da8d0f05ee0a247248e2b0c562d825e7cd6b15fa48e43ef8bcf206a2a84623854707c22be492f8f9315ee53bc5674c8d88223234581479789223cc481a8837160632343cb47298e52081486a4ccb8bda4ac2659c5c90b8e35640a6807f09b132366b58ae324f22b3c1ac8e7d102e318e82c8b56989b17ec06e8e2e92171fa44d88c790bf2242c6304c0d812e56a233bcc490cee277a5dfc2f101b20c6a5c3c41116012e068208f2894931d940324a3d8b5e165c0b380e8937f3fac2e18804934303bc3ee498f8cd241ea448c8910b011d1e208874692830d6c4d049338f9a45fa296c6690a5923be01088ee91e30084aa04839804239923fac0ef1e8d15de3f181e68ae706dc41c456d87b657b227ec0212b3110f60778932880719c44c743cd9d5a51620fcc30103f1059e2b8912681df15c40b3408b81de022a0abc157011505760ae808a81d303a404540e781ce022a0b1c1630115032e065808a8183030404541678ae6022a05ec0bd0115031e063808a815702ac045401b8036059a00cc01902cd046e00c811a86df0a5c4d84309957e17c455e42798bde1144689425f81e6186469841cf8c5604442d1419f8c523a0a0c6c9411649062e1838d0082b32b5402c8afa822b062c0c08f3881af0034556406b819e277a00ac73f003e2e4412f87370e2201ac00a80d7087a06343888737003e097c39f8b9100d6005406b86cd0b6e203466b87f706a60a140cf8159022a2ba413c8ae6822b0bac0e7811484f317c413c4115822a2afa0e7d17313aa274c46e8c791d1a373200ac06b17221cfc00f825f20821d0439b8711177e035c00a818d95c22cc45658af5164a17c41758355100a473c5d1401581ae2efc00a815995aa43fc5c08ad2802b035c00a876b001a056200acbbf104628f44ea89d30bda237463c8b870aee16ec0ac91b3002a292206bcb4f15be2bcc564908909f901ae0c681cf079a23c41f08b9104be007c820873f0e6e1c440e9806b20860c242ba80d680d71d0c3a087370cf64e047af841f210e0b9c03582bf29761c3a0c6c1cf079a23c41f08b9104be007c3a190410e821cfc39b8711031a4e040e9841f05ce0afc7e592950fea2e1a0c6c3e10806074c7e5841f0fea0b9c04a856d031a199431285ed06120dbc06b44039b3e062c20184210fea42dc33285450cbd100e1738095012215b43228660839f0f3402883e12082073c1b8841d031e46421e6c6cd101a16dc36688f107c22e4412f801f0e7e1cdc4df83cd20861ffc201918f0aeb39f4a9c8575159e2b8c57d8bdd8be200b21e6c7d520821d0433d93811ebe0e8c8438157079926fe36687f691e32f7421ec6cd050a16c423788f1137e013c21e4bdda0821d0439b8bbf8c3216b45c3c1d32125) (ReplayFast.packedGroup 6 0x41645f98dd918220a5c979468f848a200404c895700222f142f890591f8a38c43478bcb0e3612dc66c8ea68e371f7c64e849122b11a3e40e8e310d1e200404c89571cce09140088bc50be23f145f9893f047d1a3e80188010132255c73382451f8a1c446ec804f18a608fc367856b1a8216dc93387c1201e1e6a1a0c8010132255c1a08bcb0d1e00443148bc48d1f20041a08bcb1f8a02644ab90590f3a399c38d8731182232ac5278dd9200604e41158e83080f0bac1038f330a610d061a08407100202644e88956880f3f14400809912ae18943ef915900422f1482c82450be2399c933871b047e11542bf893d138e27e41d5901906da2a621a0c80100422f1404c89571f8a339c5f98beb048a08fc2f8893e84471f944d78c39104a06947a140e386823cca04ccfc50e22101c04c856b04461c447e280990ad6200409c87e7135e30e4071804f080e18943f18bcb10421d8c3e387c1111a0b8c0628bc51ea609149a485ab0cca54b40e9801300e615347e74099880e026411f44079f8a416438884070d1e08fc3f289b7176a385c6458f311c2a20da70bc68f1002038c6ec823f0fca26dc45882d3200604e4023824d1a5f08ac608468f9002101c0108bc501c637647e290591a5e3c4c388856b200604e43f389b1136e31e4458868f05a60b94686824513f217c47558d8f1e66304411582f3049a026c9b1468fa946322c00981cd1cee3572203cfc50fc6416438888011796400c09c87e7136226dc4d78c79176a30e4a2281c30d1e08fc2b58e1705ca22343e58763018a32e441186c11cba2f147c68229080e014c2fb91fd1a0d385e7e2868f047e15ac40081390fce26dc5da9059179626bc61c81c31362400c0718dd90fc61c4468682451d56101c7c68cb91ea6385a7c6c7e30e2206a431788231c2f2f143b180c50f81101e82c94451a5e3c4c2038e1726062cca755cfc51a1a31341224d0da6924ab2347c80102721f9c4db8bb520b22f2c4d78c390386246c458900301c637647e287e31e261c4424b80470dae343416982e505c6400412682290d1e38543e0468f851a15542b48565217201cc009868f02d2065ca874d0d8fce26dc5da905910023f1438887c30ec639746084d0b8bee3e32071cfc503aa038c1228d0b28823feca3182e50bda3aac3f18fc50e22200409c86d718fa1f0c76e83ab1a193aae40080e3048a3f1468594630b5e4c8c2b285ed1ff60b94a5180131aba0eac7554d0b9f8a1f8c3888d0b09223d1e1718fd49a171c447e281d50c4a038c12285af0fc620045e5813919721d8c6858665111a4d22685c5af0ad215ac2b286d700a21f0c17282e300e6004c0dd81d081c7342c312811d1f8a1c444008f47178a038c2b585b919d62f2c7a989af02721f9a7a9c5f11e26200461c89031042209415e85c90b8e068429b840702723d4a7a3c6251f8a1f8c38888010042031431d86371796004c17187e50f86509c4d74d0b83aa04747e287e30e222004a2087e5135e30e4071802117960314685807105ca3b743e1940f0ec63d1c5b28c109a170474071802110022f2c3f289af1a1e30e44db8bb5136234bc7e28edf0cc215a40398c93289605a45ad80a31c2d038e11f88010fca26c463c8c4920b234bc5e289f90be2277c82d8d1302f202c4187845501c62ccc541887f1a153fee9a494629fab4dfc3c68f938ad61b5c3e14f879916004a741ce831c6127467e29003100230446ec939f273608fc7478e30927f11545f983710b7601448c880cf0b0a24fc5d389d127593dbe1758c851b911ede0e687b70ad2313a7a9c5f718fa05bc2e44f4795fe1c6c57e4f138e5e1c845994d118be23442161c2c300253c1e93d87ec9dbb1f0c7d8879a9d5704e463e4e899a9624e44ef4e6797d6376482c8fc510023044801822b1cce3a0e1b69249021a08fc24490ea9ccf20045f58fc5009e400c6088dd90e2238c4747823f0d9e15ac73482690a9e1f02732c04711212fae3f1880112ae0dc45f546778be219da5f5c80112ae39945f58bca9ccb20044ab8e6500222f1482c8fc520aa2fcc9b6823e9ccb32ac7e2485f85ea217a203c40716661cc45c544078e461c6ca874239a746101c73341398272400c11c895706ba304272ac5b920cd385e38d8731150e3032051c63301450dbe1b787e4847308e470b940b17e601442dd89d18276534a11cc139200608e47184245963a1c6c58d423f961e1c6c5864139959204e456f823986aa304209ccac91c2e502c608835d12ae2fcc09c8b23162a122459c8b9b048a274411c823f196e53da122c97b130232d460a8c2b048a128a70bce17182138c6a678ad69c2f385c564835b1561385e801835b1bb32aac38d8aa89ba74e8c20e841b03a636ce17280729ae3124441b4d6d85e60d7491e469d8fa61a726aec1cd1ae133ae9918223a6fe12420e1cceb0efe088a0cdc19b038531ee3f28c7b011135661ac82eb231534f6175835907723e1c63e4d378cd232d463c8f3319320c34403468d8d1a4752693c5810afe44548a94ce18b5a1fda21ec6af1e520854109843c992307d419b4b979fae022a5bbc5b51365212e3188c908b7b2e8c3e68e5c8aeb36b45cb9262896f33845bb879d0b7a212c36684b700222be42db901f1e1237ac5828575160d33862de90ed10952dde4258b0117e62a8425b801115f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ea43499281040e2dec55f8a9b0296041c43442978c8e003c248802b0fbe1fec91c8cbf0f220b24162878d105e18fc3b1802128161d5c22f8e7d052d117e02790590d0a0ba41838dd108be01bc0e9940e88bf006c94283a50ace117c1d584130cca12fc2f6847d10f2352c5da89c110162dfa342c3a107520f0c00d801901961a12007c64700561f7c00787fb24ba20d4a7385631f551a3e5668ad1153a1d7c55a46478fbe3e942a1d3cd27523cb214bc02b1e121b3c3ef87fb06a612dc047802124720ef414b940b20b2352c43d8879175225b44558989176a00a434989fd040e34ac54d8ab7158a2b0c1d8910d0eca0a24201804307ca33b21decacd21762b6a14bcabf165e2cac9ce8b28811f1f7c14b88330ec60a5c42d808f00561f7c3fd923906a62aa408b8aeb15824164086822b1a66397214bc29707f612441fe801300561f7c78487fb29ce158c36a429787f60ff4009849100561594a73933a811f5424015c29700560f842d685b70b76023c1de88db122e251c4bd89a70c4a35ac2a1868f096e0bcc3ef802117460d6c51d800f1bba035c551893f1561150e4d386250fbe00845738ae515d22a7c53789f7091218ac31385a5020e2adc02384a308923b9489a43bd811e0a5c25b85ad0b6e16ec1de8ae715ca2a7c2a18b9115d9150e0108ae9146e27dc53789a30a8639f40648af2877b0a5c25b802b07c216dc2dd8b9105e63ccc3388a191556253c08688e306960d6c561408f852e12dc2db85bb011e2c345758aa909120bcc45f89471722331a047c297096e00ac1f085ad0b6e16ec010808f082219a438d8c490f3e0ef45738ae915e6115474f43bd8b5a16ec2db802b07c20a5c25b808f0e3619a41798647077a331a3cfd32915c91c6e208879d0042236c48b894712f6269c3128d1f14321c6c5518ae505e62e941ad8aba8e37487c4d386690912169411f95bf181e29640d3886f175e21743cf8ae70e362bca3cfc48905e642f445f8048877b347c31289a6811f16ec2db85ad052e12dc1de866917961e7c1798f33052e12dc01085ad0b7616dc1de8bcb0f3e0bcc4d386250cd200ac1f087df11b6245c4bd95bf181e3b1c4ff8b0916162a8c315810d144a2e9444d902f06a22b441a98c550916023c5b080d317811e7e3348ae715ca2a7c22a84890b4a240448b897b093e128c762811f0f3e37f2480c4550cd232d46248f331dda24042bf8e7d19962bca5e5c6690b5a16dc4a3894b196a246c5da864715ce2b9422a84891d8a127c3cf86908c8f251c14b9329096d0ef657793330cd20bcc61a429787f200aa07cc0f9163900ae2d685b70b761f7c010885b052e20cc1de90350ec64f5431284910c8e0b244d3894718f200ac46282ff191e0ea41d08185003600641d580cb0fba199c75d8b0f1f062c42015d0350c4a269c4a58bb5128e3124460920d0d8e5174a60802b26ee20546e18e450756115470c8ae48d8f269c4a38c491182483401086c71ea200ac6d685f114b22ca499c8b0a927f24fca048a18947746cc54e835b159927461d9880a8e3717c46c542978e360a5c25b885b0b5a16dc2dd8021127e487c4d38625106e1d8c50c89d112f63efc57294a5157528665878aab1d822bb24e8c987189219c438a89a30dda0bcc17c825315d22b9454f8a6f13ee2b9c4e7c5f1143124fe4a3894b176a24fc7df8d77134524fe4a58bb5128e31e46248a4f150e283c5948b0f163a2aac2f884891f2e28641d9872d10151c6e14b879d096e216c2db871b29822d044bd8d6313451c6e14b879d10b616b42db85bb206a189432388150756269c9068947116a39f43638f330ce23bc2363cad90ce2446214bc2970b6e2c4442d8b3d0ce23e9481a876317fd150e2f88c4918f2268c17c8a1907661c8c4054297896e216c2db85bb0b5a1f7c0108411052e2d045948b0f163a2aac2f885430d921fe41a989cd1bba2b622a1cb33013235fa14bc5ad0b6e16ec14b4495954e037c58c42978ce20a5c2a184948d1f2a6c7608aba8a8712dc1798ab6892b226c46089a70c4a20dc3b18c6f15750a5e3388411096e1f7c0108495052e08ac179889b10f223045da89a70c4a20dc3b19456852f10445798ae5153e29bc51b8ae915ce17c414b8c490afe11543fc86c915d51256338802106a60db473e8d4b113621e43e7893911822ed447189a71b9a189441b8763092a2bcc56690d120522ba224ac22b19de1b1a1decc9d092240d21a0c971127a1a442c180d319c90aee4e7928a848b32ac04c8aeb15da16b402782bb15ea1dd41228ae50ad639a42a1847d088a3c6a15dcab727361c6c15d8e9c848b013c3ba8245260e260422288c10d3e327c57442bb896e39f456683531f6d0a5e023897b147509163ba8dff1a0a11f47348ae4847f1b0c15d86be8133200404c8957048a16b4400809912ae09146089003068208fc14b8e3120b212247478de71bb225ec8228bcf17d50d0614b8e31100202644ab824506823f145f9939f1ce216c46ec8bcb0fa630448018139021a08ac54288db11ba42444ea95d910410a5e12288010132255c7e2836d052e08fc2d883bc852f0a5c4a58bb51002122482c86c31a5e400a14bc3411b31091614b823f048a200404c89570d1e0db40088bc50be20d0482c84951b310a5e400809912ae1a3c1b6824500222f142f883411f8a) (ReplayFast.packedGroup 6 0x36bc5a74cdb852a2b2c1b18b4c99b3008414a82871699335e14a8b4c998333042be8698888f16cc2234ccba7ce0e0a660c1fb152e297c067833706d62b2c9de8ab299770fd4aa284e908651d7635695310eb932de3378c9d85f2352a5d8c7d905d22ec2647c60302c254aa641cacb052a2c1c570947306c6336a62cc0e90b3128de51b8b0698a700743418b86986b0a840c78072979f11fc5548e2b15d51d1e0cf829506da16dc52d8cbf00221d1c4cb8fdf096e2f3c2ebc47f0c52175c5974bcfaa5e0bcc14a83e7179e30d49128b38986b0bcc7ee89d513a625c44a48e5318f224146908d83046e2a0c5938d790be217243b58f611502052c5c14bcf801a2f3a483c5c90e4a20144e08c39138e24f44108825057a1dc40d08b5d120e30d427f844f09b130d66c38585015e43ea0cfc6cd033e296e2db8dea833f004480f8a5b21da013c14a95110d9a30d46298ad315aa4cd42f8819e98a730446298ae7153e2ba42f8857498a75444175909905d604343c98abf06422ca2608c0d7163e2cac5ee8aee94b70044608867b0d9a0db434b80150d5e1ab410a846d08c63d249d18a5b00e5312e6928e8c986b2cbc5a38b4124b6275449e89492a7a3e14222847d22553046366801517d719ec5f54bff965217c458e4beb8d5e1ab44da846d08c62e1a5e7cac5155a304c577473f8cf638dc39f8f7d0d5a38ec2368463012a36945c34bcb860e1f72430c2ad0e5e1cc44304bad88d2062a5c8c0f5081929ce62590b894b703aca824a398762470a51bcea715c123b624488d3197a2ed411f8cd68a7f32dc6154295852a2c5c29f8ab315962bd40868489045622fc875894f0f9a238c51b453f852a29ca19dc5ad1bd50a760e68c4e852b2b2c4768b3b0cd216dc14e86cf16920a5429f8ae115ea08ac0f48b4f0e4a32fc1b687d5132e12dc1798a3900222c94598887b0be2352c4e3880b12da0eac19d8c989473264c559904d146d265e2db8cbf0faa0db46af89e7077e33fc66295051f663b9c0ea80fb253a004c3018a38836b06d400c453f853a1b3c14a881715ea2d244768b3b15962d3c29f8bac853b16dc6f5880d053a2b82476c5b70d9a23b452d429d9566013c57a8acb053a0dd45c88bad0d9e3eec73488ed164a11f44cb8b3a975b2d3c18588ed28652e46208842d05290a7614e8b4f0822205c14a429d97222b2a0c9c80d06e20754210841d27da0a740398193031e19948c884bb00a12e4657a835504560c2c6a384b7146e3a3c46d8b17197a23b450e8b3a970f1c24386854b09e52dfe7fe879896f708dc56042bb85761ea2474c8e9002129167cf8012925f16dc80788f58b6e4b92428c0950122191214ac295138e394c5a18b4915ea5294565429596862d244348295167619ac47a8b4f10a22bd45658e5d12f632d44f8949703f6357c25b4851852a2b8457a82eb10a123d649788f516490a5665d892f164a16b465f892f164a0a542d687d30faa3cac1e882152825042e085810716bd24be5228b4f0af635ac5a18b3b0cd62d243898acb15ea24bc77d85b70b8a2b8252dcdeb15c129165a18b490e2a15ec40285f114b528de7128af493fb037c6fe493f9272343c921493586ae0bac886492f95ea2d0c3358b490e2624d4462892e8683115477f85f90bf624fc4e3897106821ca46de493f9af247dc435834120a218cca27492f9df62b82480c5ad197d21a6a888869001e2d22434d5110eca003c5a1485b9f5e2d2241ac021211209dca9787e7135e2dcc4d88c79196a008474991f70e4a3bf44038da9076a0bcc11b8c990eda19a452f8a970abe2e2443193e7114a320a417c7e7135e30e413b952f22923c0c3f389b7133a05cc4d78c39176a26c463c8cb516ca287c5a78e9323ee1c943348cc10abe1e944038e5d277d203e5778e7915d91fd622786948f731ee416385e50bd2152400947b982c22eb238dc7671d791bbe1db91f318b11b1e1ea868583ea0cba223c36b148910362068215088e1664198846907b51036199840d066d10ae07280071b21047e240842b110e047c2514653a3b6498a323c7710c5a32e2206c7d9125e0f6a1ffc67f170d032e23486b28057063c1d2400fa4721f7c01587fb0042476420684910d0a0ffc81582c9001e074c20983a1052e0e92007c40d09221a1481582c9058a1d8c1ff802b001e1f7c65f89c51e121b3431289f51ad62e4464791d90042107c1d583c10786194c38a86c70c8e0ba440583a9138e006400d893d1ca6032ca2e942f0f723cac6d694b08d8f00ac20684910d0a40ac162940f27c20ffc20f83c30782003c6b58b911e121b343ef89c50c4a323c65f85ed0d8e00ac3ef8cbf001e1fd46f9859c881b2e443ef802b001e1fec4e28831206a3eac20684388d0b00ac00787df197e2e4478486cd138a189424889f507f620cc3b18e7d0ca619c46378abb06422b92329cb0f15862aac5768e8f15b1191e33887151a9d117e3b78e20877b01cc9a4865b0a36164a007c64700563c241de9035059e003c3c587b30dde004a007c02b1e12003c36a43bd80563c24007864709221e3436a429780360c1a047cae90be22b9a007c02b0fbe32fc323800f09221e4482c878d011e00843fd923906a60a5c4078d31096e39f443c8f331a96421445888db119a27f41de90c51882117c25fc7110ca5117e43c8ba71136)) (q (ReplayFast.packedGroup 6 0x34c45898435012a0fec3c88e8b0fa604045578e8f158d10d623f80a9076231e401082ed1e6619a459b8cbd17f607ec18c80cf1ce634c4589848900622d142f68a8103ba2bc450b8a5713c623ac248896128c61f4c557859b0dce04347478445107e478c41d855704fe332a054c0310042278c48288eb197a31e41d882ed19f6350460e8bfb0632033c0548491094625843e887d30d56294c5958aef15023ccc0ee8669166a132c3c7883707c210d496e945f0e2209fc666904689972cac52981fb00260734487880b0e220a343598bbb1c761c34128838307124f9c82386270996171a487c5ed0be2198432f8b1f0b56243c2cd49618a8647643f6c78f00251aae65e82ed183a31e48b389e3076220246d4850f231a017c4b0831917f600843558a470bfa2ba406c8d430ce6012c50e46ab876232f463c91671012463447582ed183a36a428789e31092220418c8867117a27e421586e710c62fec3f489af16e6310479981dd22d1128e0548491197a0ec41768c79006233ec6a08319019e2fec0fd8c1d0042278c59e8a4f291a36a440491670a1e46345ff8d4710c634c43738b0f1e661fa40ee89b7135e210c48d8d0f023d02a665e83b105da31e40188cfb1a820c640678bfb03f6307401089e311d60aa40548b3d1652293ca468da91012459c4fc850f231a2ffc42488671a62220445e8b0f093210ac799838903ba28743f69047008e26dc21790e1094502a61548095197a0ec41768c791a82307401089e30f221aac74586250fa21f4c40480a90be22ecc574410183aa16bc9db8599020226b2054c031004223ac63c83b105da36a440487110bda288c71d89db01522c7c3928b1a9a8f17b45ff9463155533ee0108031076231e47c18b2b14a6284c63c83b11b5233ec4044d418616405267dc50f13c60ec41768a211e6500c663c8da90e22422c0184c3da01612425afc9a32545288633c8723144121369c580ee8b171e34248884d0f16004c357858b0d6529ee52b8a1716bd20ce23f8cbd165a2afcae08b26906320dc7988c8b0aca0b9420793490cc1150e2a1883280630bb40188cc708fe23ac3c284351e8e35c221ac3e107f64b742488251259a20c2018c47f197a0ec4185803103f63c4453d843492d719ec87844358616405459f403180620ff41fd80130922322c2b2878b05ca103c3e086610cc64d243658435217e1aca21ad0fd297610d42a94031900200c4a519567106e1e2c4b58c3d0b162134357458b839a365c01087b50f66357433086630b16367a61ec84d0d6500c6176863d09221e349bf82e30ad61924326865108420d4c01886b317bf199c7994031804211fc47583b105da111471d8a23167e2c3c01887ea94f719ec3c28ee0945f152471d86b2944323ac84686e51441288e385870704a21f4473a83829443411c1c44a1d851a288401142b780420adc14a48a38b5a004223fc2b70693003c14a42b780b2288c2d689e311d632f41d882ed061632ac1ab8bfb063207ec0678d55114628741a48b271502292c52e8f4b07ce0adc96e43498b5a1b244e287d10fa63c3c5ef42b7997a32ac1ab8319015e05b40fe80cf03f6307463c804b108617d445d880b0e221c8424c82b3056e0d2446e89d510523ccc333906f0b5a355423f48a3997a0ec4176835706322fec60e89e311d631e455b8a9b145e2afc7a583e701a22a0496e827f03b2411c5c185f51146202c397820c86af0c2c51d8ab706ae2a6a03ec07d029d288e00889e3197a0ec41768a2314f62c645938c3d154e363455f4c3d940e2c644068ae90d9235cc5954a7b944632f4176830b06ea29ec58d8c3d0d922b9c4068aa506ae268c5fd8b1d03f63f6261ec81d29bd29ee63c83b113f1288e176901a93c7278c53d8a23151e026c04e8cbd05da350467d8bfb14ce081c54186c9187a29bc5318d47021a37b4aca4d4783f601e403b807500ae014c02a8a97273e29dc533820715063f643fe8b8a9a83288c54780591a67003c54b4cfb94de32ac1ab8a62944732f402b805300ee01e402a80751446543cae08a66984f12243ba8cfa94470bb479986671446278c53d80a9088a11bc3f389b71236309a511c36314cd128e48d84a293c731e4753857b0be229fc4f18011151d278e17683b10be231e46d487110fc629fc65e8c491e66278c06c831d03f61a2c54180c5214e1ad24f1c2ed1e6631e46d4807700ea014c47589e3112e22ec0a78e9b237d278e1768f331446278c88940238d16008a698c46f0b5616642ce87d70bda44943594d2f8a1a142c4054d25808e42e425385090a0e202a690c295169a0d9c8474d1f8bee31f267fc2e303aa4724210802f278d33be038806d0c4533b61a9842299b300845a48607169e008451b8b3b17ee3b6c5a64c839bda2a1251bc021190628dc3038b4e9907008414a80c4946f28dc5fbc603002128de0108cd9169a1f9c4d88edf18f217b40108bf70cf620241d58f0519b22d0c6418b4d0fb231242f680210c062c9451b82150d6a0cd42228e3499072d346d88b4897ef2fdc0108b4919b217b414a8b4d0fce3b7c4d88c791d5e3c145a19449042207ec10a82a111e2320a5fbc02119da2fdc5704ced804233bc6768b4c99df008414a4ced861628de66c85ed00423b7c30282e50e9a1f0c3e58fb10cae1fa44d88c79146e1edca07801299cf) (ReplayFast.packedGroup 6 0x297c01381fb13c623ac63c8c4904060aac4338863117a21fc7998369101617b42f88b251a622c5c3f589b7135e246c68783df270610ac08f904687bf297c01382ed211a012c69091372b162aca1b4ca2125450aae66d8319019e34bc2fa880b0a120aac2bf8b248557336c5658d31162e01441558ab303aa16bc09a810318da28a2155d5171c65080e65e83b105da00c40338cdb0632033c23f8b4d1596570459d8023169201f40fd8c791662080c69782ab101617e42838b251a62355458b85af298a1faa155c72109962d0a101c03100ce32f423f8b4d1596570459d8b31018a0ec4176807d03f631e4101880b0e222f7c357420380fa009c65e803108fe019c5a68acb2146278c1d882ed19b60c6452f915101b210c2080c5ab20cd019e011806700fa009c4f188eb18f20ec46d48809051a143c101810125ba0da410392a30dca40e2080c07d004e31e46d483b11012143c4f18067040611fc17681e70201080e4758cbd07622004176830b06ea05a40b8918d070a0d4c0ea83e107bd019e03e8027004611fc4f18cbd18f20ec41768203168a2ab40028da91012121c1b280671f120a3478a420380fa11fc4f183b105da080c15584a3155e31e40fd8207166e32f46c68b2106c20c640678d311626011c3738f89086a126440585f50a0e2cb42658b3f0aaf19c461344cb8e6e1aaa24cc7110e421262251c47f05562b1a24cd0f5167d0aae65e8c79076220241558d41231a0da617689e300fa009c63c83b1101236a42878100855701f463c8da9051a0ec4404850f004e008c4f18cbd2b820d8c8c683692545080e03e80270046278c65e8c7907620bb41018da91012143c14682ab2b8215dc1b1918d0fce4a8c65186e0855711fc1558487018a2a9a243c07d004e128a155c07d18f236a414683b11012143c01389e3197a0bb41b280671f12128c8a8420388fe2abc563847f00fa031459689e3197a31e41d882ed040e0d8459b8f890dce1b2c21a8b131a5e17d4023880b0a12140c10184870c5a1dfc43b89150941080e23f807d018a32f417683b1040e2cdc63c8b2d13c60d847c486e7086a17d440587210406009c52b81fd1502210c45d88eb270605245c18931107e1b2c58980471a5e008c8bb8ee514f64b74155824d11663054692443594ae009c218ca810095053e09981370b72014203ec2ed13c6008c63c83b1101236a42878cbd063a009403e868702f6053c5af436998f236a423f88eb05da3ccc0f386e525b9053e65e82ed07620c7463c880902f636a4788803108fe23ac14191790712068405784310be254640a7889711ce10d45a683e706d110d665e83b11a823c42218ccbd07623c441859015197a0bb41d8831d11d631e46d48283071202bc8bc880902f63c44018847f169a0f9c21880e510fa23941b4c1e706d110c623f8cbd076210d478843e98f121c2203eccbd05da0ec418e8c79101205ec6d4850f004a3c4423f89e31e6601f41b280d114ae2cdc6728e8080fb0bb47998c791b52026436e8cbd07620c74404817b0a1e0094011803113c623ac03e8a4b16764a8c1419179071202bc33a8673108a211c44c8881117a0fa44fc80e480fb31e41d8880902f636a4287802513c623ac1768be311ee21244338899110222f421593830be201f2011c47f13c623ac65e8c7907620bb46d488091f06459c28784990af610c42fb80231e220c74012884910ce220445e842b06ca10d61b08ac6804710c44758c79076211fc018879d1f06459c4048da90a1e278c2fb802710ce22f421a814b114e212444081fb093215ec3928cbd05da0c2c1ba8f3300460014a398a5f19b62cec89683190fce10bc87080cf085626dc698891b233e2c5a218c4990af631e41d888091b52143c8b389e3197a132c2ab802708620d8cabc44318996155c63c8da90e4a0ec440491671f0623ac21846ab8cf65122265c3750616200463c847f0f3a36a438887250762202424c857b0a1e459c4f18cbd05da285c59693cf166e19ec06286af03f60c740bd9150893331e44f1847f0d56285c018879d164235e445b889301122d3426583b11b5223ac65e82ed000a126418e80d900fa3ccc1f483848d57132c63c80310f3a36a4392916707623e0c40488eb0aae1aac5928005086312640b891bf086a076421888ba8933009c63c8da90762126440446ab8aae009c63c8da90e4a0ec4404850f22ce3e0c4f188eb197a0bb40448d7910ce224c45b88a7086a01f418c8363041a001c0ec956c80fb31e40448da911d60bb406c8f33029e068403e455798f20ec401888091b52143c8b38f8313c623ac65e82ed1e220c741b2802502f6212443388631132220445e842b01b23ccc03e83e914be444a1f4c3e907d63a6c68e407da5ba517c03e8e9a899731e41d8847f00621e744048da90a1e459c7c189e311d632f417685c113f217dc7398b25140621244338881117a00142518f11063a0d9421544a398f20ec440485f71b52126628789e305da040221ac3b105da0e148df82b50931040650e8f32806311fc054803115e20d54563403185da268c65e8bfb004211fc0548b2d05da3ccc0ee8af1167e00c45a28a1714ae278c48288eb18f20ec4540810110160a343958bbb208e0e1469685c8820302a423f802105da3ccc3348b3715e232f41d88319019e2fec0fd8c791ce6))) (q (q (ReplayFast.packedGroup 6 0x34ca02bc05700eb2464adf405780a62a2c02b8a830d9a0c2c04f80a100ea22bc4cd87ab0f521c44434876b152e00845f54057813e028410387251932359c3d5405380a629ac02b95bf00a629ac48f885500eb29bc04f809b06aa465202bc09b013a2fcc53191b314de04341158c8280a729bc02a8a770456014c04f809b014237743ef8a972012155c48f8a8710aa3f640fd824880ab1b3c52d405380ea01dc02a807900a6015ca87866914de08ac53b90090912345448a41f988c2164a0e2d573042d05561ea941281ff11842cc40d5904620840d4863101aa2d749458a7e81ab4a2c52340bf970a0b62020c0bf055603545838801052a2d3456580ff16920c8c57080c5008207e40e28e6302aa2cea0fcc1f707b60a544008b49169a199c3eb867b0d06505c59d83df278607e4a9080eb09d201cc9d1940103f64f7a0fcc9e106a6055641a882e80830a545a68acb0ec601043338c8915e9010607f80d5017e0aac14a8b4d160e2b2c1918ae11fb60bf43cc82c5059207dc1ed84fd09d24e8c02082a71ffa0552020c295169a03545838acb01fe2d241918ae1017e0aac7ed82fd09fa13a49d18799058a0b241678041018a07dc0fd81f908562cec1c28154885707ec07f8295169a10ac5a441f9a7460a545a681f9096a2cec03986690e4a074c86583531c1d10ae33493de85fb07dc1ed84ef282e18dc2f387d72b460bf47be94bc87bf54dc31d85e4838b1c1c27493a30e1207dc357838503d6055603980eb137633a207fcacb055602fc06a8b07052a2d34062832315c20f7c07f856f02aa13a4215415583ee0f6c5658295169a01cc9d1921123d603dc9ed8ab302aa2bd40fd8e5104563064831821881ff0f7c05f82ab052a2d3406a8b0715960c8c57080c50fca03fc0e2842b09d213bc0aa93c30f120b8c3e1442ba33a39443c4870b04e20afc3e141c5852a2d3450f8a5f152e1f5c7568e5102aa01bc998876312be2bd20aac073274605540e2819481ff0a545a68b25017e0aac0fb83db01aa033c2158ead1a7e3944222863b039a03fc9088de2885707dca9084e909de01cc3ca80eb0bca3944048842a87bf0a545a680d5160e2b2c1918ae1018a02fc1c283de885718ec00943df81aa2c1c59d8669052a2d343f289b126522bd21c2c67b0c810c8e01892088557180c51b8b3b052a2d342f680d5160e287c52f8a97164a1f944d889af18f22014404872f0e620ed46de82ab0d12113c65b93d285570a546898b4c8407073432b87890f8d075e1b591c8838f28dc59d85ed052a075c5a640bf8e2202fc2f68805138e328c0e341d79db22d220e3c29529ad02fe06a8b07052a2d34101801f16760a540eb873d0e763cdc38880d5160e1b742e080bf0fb615bc90881c703a6378c31d8637002502fe0eb8f37003e2cec39e871101aa2c1c36e85c1055602fc27781c702824f0a0e3c295169a1f9417182a9164a0f4c0b48a1f152e26c44d78c7911d62dcc4028807196e17e41d988671092074c45e8899083e33b412d8af507c20bcc0e3834a817f075c14a8b4d233a178c3129417002641941b580be8557007c59d8295169a3cdc388928d23d5075e00f8b3b0e220354583829516920aac57a832303ae17a427886f907b650520ebc2f3052a2d342e08a1f14be2a5c2b78ead164a075c3f289b1135e3b6482d8cb518f2343c2fd85f90cda201c6bc83ab12c62e0c660810f0b4649ac05c81a30c690c8e06a8b0715ea0bcc1558295169a007c59d8b490e22287c52f8a97027e0c8c2b78ead164a075c3f289b113723b6482d8cb518f217ec2fc866d100e35e41d58b831982482a191c0d5160e2bd41798295169a007c4008a1f152e505c1918761028213a425480130c4a0aa45d9432381aa0aac03682a305320f441c2832307be377c9ed43df812206dc8ce84dd0df20f6c1ef4323aa420bf419184f10df202441efd4252a6d0e1614f83d1269a0bf40e68ea285570a545a680d5160e080e57080311a71035614a8b4d143e2a5c06a8711003e2cec10187d90fb60bfc1838af529662b8427882ab0bda178c2f4815b073e3cdc3878b490ec61f9c9b48c2f136226dc1548507196a32f44ce93931cde34f47b887a485570a5473f8b4c8407035410187d70d021a0c37c86fb02c654cc2f4420381aa1c4414a8b4d040609b41fa8a910741080e06a82031d5a0aac7a7843316a213a42f4936902c50aae1018ead01aa1c444008295169a0fdc9e184ef05561c3c1c7839d19ce1ee2155c4ef1d5a03546ea8f0b0bd6434c1c281628407035400f8b3b052a2d341018bdb0ec619a457a8c891595080e37a84ef1d960e1a06ac0d5060a1a0c82e8ea119760fdc27793c281ab0aac75682031dbe0c1c0b180d5200a1ee21c2c4f11802173c7858cd90bc50da600f8bc70627099c1d342ab878223c2101c68109e207dca858ede83fb16ac3e98ca6826b01cc9a48ca4823f0c341898b5681ab3a84477407d8d7622fa033c7590e9a50a2018c3b105da31e465e88eb13c611fc018807d03f6009c0338b4d14be2b2c66d95c103fa0c6459d80cf023e46346e290c502da03544058ab3164a0e148df81d50b5e34c415a8b1700a204d40818af5150228a411583e51086237c4f688bb176a3a6c361411f997a0ec4176803100ce336c18c80cf08fe2d3456595c1167601f40fe90a30046) (ReplayFast.packedGroup 6 0xdbe161943a818f16e40ea805715e60dac2f6836f15d217c457380f50586031c743859d096611721b7c5ed003e015c57987e7136e267455b802120422bd457385fb0bf200d402985b903aa419c57789f71cf618c4319862508ba155482b8b5d069347ec5c440ff87aa0dac07f4057869216e402b4349803e1f9c4d882e907aa205c6b48cc6827b159c302865c80b7014c01a85f10e4a3e7440289c11872240c7098906803f014c01a801f06ba016c2dc805715e604f457a836b03aa27dc08e83490c4a031c573836f15de419c21d8423083a0b941f08edf104a2ba433b89d2887717b46db40c783aa03d4a1d844707a206ec2e893b70236031a1b7c01f0f3a0d24312835d027a2bd41b5805b0b72015c57981d506de0eac9d185670cca17b43b584cc86df0ca40fa8fcb083a386c0de92ab0a8a18dc67786648693016c2dc81d506d6198ca20856727461a1209ec01f06ba016c2dc805715e607541b580210366072c991865f0ace4e8ca1d813c83970dac0ea849107f610741d593a30ace4a1c7de41b383aa30f4a20405b80a600d40d9801f06ba016c57383db13ee0dac08e81d50b72072c3ce856b2882419c67f936915d219dc69c41cb8366007c1ae81ca864b12ec33141cb9002016c573836b03962baca97866900422ba42f8836e8397072c0ea83db0fb20dac23186b3064a07d20e5c1cb274600bc193c5671f79072e0ea836b065106ce00f835d06d62bcc1ea80ff83aa49e41a4405b87b61f6c2d980fe803f06cc1ed82ff0fb62adc1b581d50b720b0c55e801f07564e8c1e983d5064e2b2409b90d700b62b2c0e58abf0c0a13120e5c2ff157227e44e08c390c523f7202dc7d523b2174200fc5b905862adc02d81d505fe0dac00f82df03960d26409832988460a7c7e542df8b720754833932319fe10742489437037a1912161c3db0fb603fe07a80fe839707541b58fbd027b33bc7e5401f87b60bfc3f18e0d09962b24562813d003e01bc30284e5146904f609e8ac0803f118c00f413d804208dc565405b83aa0bfc55c83db06d615542b385630ad64e8c562805b15824d2c039813d1596072c7068b99195a521c3b18c011585072e2b3805b269601cc9d1856b0ac607541b58423083a07d416f829f066e004c40980f5037a33bc0e5413d8faa476421182c30839016e2b585630ace0f6c3ec87e31ad6118c00f805b09ee1d7425586b680b70dac0ea85b9027a1f8c2b3856b1ad60f6c231801f15922b149d185550faa2dc402d8aca827b0f6c23187d90d661ab419484bb0279016e3ed87d90e22235499e83090ed6016a00fc7d9018a1ab400f875c80af07541b580570d8d06ce55b834906d610ec2518ac1096a06cc5648d45065e4d2c06781fb041e01cc3f289b1189212a45c98d5b10322b1453e8ac2895312a428f85251f7906ce25a84a3156e0d24560811d0fca19a44d889b7135e2ed461c84dd00422b2c11b81c3158a128401a8053158200845658237158a31e44f78809100a0a3c38880991ca206cc0cb8ab9076a303226ec053006a2af44f78abf06123b6433b44cb8b72075c2b5932305c64da225ac4a308760dac19782190536075a254cabf157a277c2c08ac90bda4d6a251c43b156e0d2455e836b0fc60cbc1988213042a033c07880e7242219f48068ac50fca26c44db8c49176a128c7dc84a9018a1a9c55f89df0b022b242f68c248953118c33e882b0d5a33e4564904113be2b0c55f8e791d5a46f2251cab705e60dd43f289b10946268c56144a38cfa1d042738f7c88772adc1a484a327460f5456483ab0fc63604236880710121c442f68309018a07542b385b928a2197421d84bc89470f5456483ab15821f944d88c79100e20245cc84a18bda12660ea8e5486930dac2d980f52b6e50ec6a2833315720eac9d18ac905e611ac2cc859d0fae03bc2f685250a2e084c4048f7d15823fdc4e3412987b6210201dc56b0d9642a201cc28f254500de33d80151b821f042b28e3b0e0d00d60948a47093200e401a80370076324c52b83490b52252c48d8bb519a21b0c3628a4b0cce19c43b18a4f002a1ab4222800f14be1dac52987c10aaa15ac2508a3e825304a46498a5682531264406801121860d4c62b80cf006a00dc01d8a2b025225144444499807200ec2518a4b093233421a4c6290691128e6498a570d92294c01c803b001e0a543b586c509332604460921e890f1f5c33f867d18b110d617a93fa88671724218c37b104910ae0298d0f0b46043c61c8b5b104a0af41a18df085fb2be458289f915f50b6655488bf15d50aee137826702ba054c273807285574454087893e84932cac2088b2c82e72a7c5738ae901be18a468840a18bf2408a04fc10d069e06a4715409d8c2a31ca04dc15700e502163e985af276e03cc79540798faa0f147b68f4f102901de0188c5e80eb17b4292808480a7014c53340579fca419a029c053151e015c1ae8a6e80af014c547809f01361f9c4db88b129c5014e0298a9308222a2c0078a970ed6014c549805708222a2c04f80a100ea195202bc5b7001e2a5c0298a9311d229fc2088a8b0ed6027c05082ba80a7014c545805714d601dc0078a970e8e08dc3f88a8280ef014c5458a770912027c04d80a1001e2a5c3b581730576266c53f891900221a7c22284a080af014c545809f0142015c4cd87a90ed6)) (q (ReplayFast.packedGroup 6 0x2bbc01c85ad0fbe0a543e987d11e3205cc57582450cd23cdc10d86cf26422b945748629193e3aec4a38763120a3e649ec84c918061a7210dc33b007105ce36487591e51015601c88010fbe0a543ce91b5050a2b942d68055159a321c57486a51bd5015601c87df052a20043ce91b50b5a1dac3e9805515d22fdc62b86a502e620843128e1d0bc905ce40087df052a1e748da8039050a2b9402a8ae90d3e11c462b8bf709121f543e987d113aa274c72982b7101e12dc07e86ab186a4b2202ac0390fbe0a54400879d236a0a146438ae480731f7c14a880100722b9402a819f236901563ef829500722b9402a8acd0d9e00442b58bf302e611f410d40558072015457240398fbe0a540088ae90c522b9c2f889f70912390c6cc8e391c7a251c4a4845118f224144ea85c902da014c3148c8710122014704803884c3154432241ef8872191432f41e38b760c0a0e3c3bf1dcd06ee750851718a5057e2dc815e8367553c581413d8e1e152428c40ff87b60cba035d3a700e5015e0f780e70cfa0862020c3d51f960ca4399401f81fe007c02b806b008104de010836b077e0bfc63883f9018e3e9c0e4801b0032039c198411b857e0a4a035c053006a0084035836b03aa16e40d980c70fce046c4d883ab274631e42b382fd1f7a17b44048b2f1592286c1e4411b80423f2c0fa8329083a33bc70d84910cbd031e1df90d880d703d41b585b3058635141b793a308d6166407791570b3a00bc3eb83332b6e145c7be85ed07561f9c4d88c79018e0bcc03540c798f23ccc404853c80d70eac1df8809160901a62d9836e808b014c63a843a808303fc034856700e201042dc81d500ae007c1b584971f7a18540358fcb0fce0efc02240839c5e2c8a035c04101fe01a42b3806b1f7a145c29285b903aa4f84331807101061f0425e84390c8a024c21f8ff3018b00749a3408380d60dac06380ff00d2159c7de861503aa16e433186250a2e14942f68071003e1b2c0628083019e04dc0dd85d1023615b2062d3ab0f121ed40de842080d70dac06380ff00d2159c0ea85b90cc63ef4292861500e201043f183bf083a0fdc00985510f821f84365806a810738bc5928e0b163901ae1df836b125608642bc8fc880d316e49d1836f0082075402b801f06d6125c034856b20ce0b7c67782ff242101a61b587e7008a51340348b31169e2c945a48b3b0be23a4a034c03500a61f9c4d78c39136e26744d88c7918923d047ef8c7516b601a455f8b2f16562c9c485908118d21c9443589311b7a156c8fc4069806a31d461c8f411a1e18a4921842b02062ce40358136808b26bc61c89b118f231240348045020604dc0678083208645cc58c408396e630e463a8b5b01062bec4ef8b04810700d40298f4105e63f748be8629180e21ac6bc8b2a80d3014c63c8a1f16622d3c5928b49160e17c44fc844118c247dc74982f3076a4384a6540459a1e2dcc834924315f501062dc81d500d204f49d18e0d2882408402b801f092e1f9c4d78c39008a020c00985630cba071c0208f410189071e0ea80690b72011424b801f00ae408409e94412746383404180130ac619742f6836b289a071c0678e2f1fbd071e17f8337026e331406183a681074e8c0cb8f4d008300d402987e7135e30e44db899d136231e46248041160a2c1c4fd8ab915f22c046348b5b121621d45ae89370ab642041a4404180a600d46878b73187223ac2e0836b05e60104834917d07ce38fc0418b648083014c01a82f318f2287c5a78b2500822d249968b4308822d5c8fb8805100e423433c817d1a7503160e38b4e808b16e40ea8069027a4e8c7068057003e0dac04892eb008a0dac0ea85b9027a4e8c25194412042125c0628acb169e01040e38b07168611741798d6d097612cc5ab8b3b0cce1d72062c053006a0dac9d184a305521f9c4d78b73187226c447585c1018a098417990691c7e0f9c5b2918b0107040c621813710ca020c0788899117a352c03981e304f6447c1a3c383071605bc059426180a600d415487e7135e30e44db899d160a2be45808f4116b6242c43a89370ab630fc1f0881f214a1062062c7e7135e30e47ee8347104901a602b801f06d61f8c31286370c76004c06380c500d2205c5a78c3b160a0efc1fa826d1eb903161b586370c76004c06385b903aa4bac022862500ae007c3f184310fce26c44d78c7918723f7441088250ec60d1c1d593a3077e201c8718261018a3e821a3c3e10fce26dc45884a308322ae41698e29068e0932251c3f5088f3d7415f841888631f8c1b586370c76004c0638acb008251ac5a48b4303974d9c4db40c78b7207542b58cff20cd015e0298035003e0dac55b805715e61f9c4d78c391a1e16e40638c7d07560dbc0e5802115ea111c3128cb9104a0af42188bab0146341a223c0530396008457a85b900ae2bcc1b5801f018e31f41d5836f15ce1f9c4d88c79100a312455b89f706165104577872b086210ee5ba93628863014c01a8c7d076a2b9c3f389b118f2201414783ab135e343c61c89b7116227dc7178b5b1216028c067905117120cdc4118b5d03f6439a0e5cae90876014c02b8af3003e031c63e87e7135e30e44d8890518f227dc18586250396171c2e48af508622d4a21dc5b900ae2bcc1b5801f018e31f41d5836f03aa10ec67793230ad63f2a21dc5b92199) (q (ReplayFast.packedGroup 6 0x2754729911110ae39745bd432595762b146438abe84c31b1c2d687ff10da015401c87df052a1f4420686d503fa0984516869b09921f7c14a805510da175c36a85ad00720c94844876b1ef6035c33486f506b63c8c39884b7080e265c995432590da1f7c01c822b052a01542eb86d50b5a1f4c41089d513a62374729890523ae1b0436285c716721be42f692f70b2612c47de426184560a542eb86d50ec63f6c410826113aa237472991d70d821b1459c86f925ee075419285da8df304341ad86ba8deb1f4c2648f9d0bda164c532941e881b1b1c2d6828500a204ec142805500721f7c14a822b081a1ba6314936f16562a9c45f876b2bed103614280390fbe0a543e986e50ed6035c58889f5285604341ad80471a52103444487f28dcb20844ea86e19292269a363c86d0b5a015401c87df052a2b145648abf20f208dc9318ac113aa0a144a480511576136c09d8a9a8d5742445264435821a0d6c1a74035806a10d2029c05314f51a9e0298a1c8d3b014c9514677806a014c33b410b806a014c085434180a600d41a04407806a101a342c053006a349a22fc03500a6117a33cc053006a420a05ac03500a602d2298c0350a61195e01a80531a0d1956029803518190d1601a8053068914d601a80530a69190601a80530dd118d602980351b8d012e0298035009518b601a805313d9179e01a8053139d174601a805312bd173e02980350dfd171601a80531b0908060298035040115e601a8053229506fe0298035037d15b602989588aaf014c5a9403380a600ca00bc03500a6005a29fc053173d082e029820a8a5f00d40298c948a4700d402989688a33014c6bc44fd80a64ed227bc0531785137601a903c8997014c39a44c5806a4f4a25ac053006a4a02259c053221112ae029803529fd12a602992208947014c01a8bae88eb00d40299046889b00d40298a10887f00d40298a42814b014c01a80a4887b014c9b1443b806a014c7804431806a233a215c053006a49921efc03512650f360298910879300d402987188717014c77b4383806a014c546436f80a600d45b14369806a014c8bb434980a600d4828433b80a64542199c03500a61132005c03500150c0e01a884485fb00d441f42df806a210a161c03517050afe01a805316b90a8601a805310dd0a6e029803510d509f601a805310e909d601a805310c909c602988488437014c433405f80a6017a108c05310c5083e0298b8883ef014c6de41e380a63b920a0c03500a623f207ec03500a635f2064c05316c1015600887d50fa61f445fb8c570d3e16b402a93dd266e032449682a505460a641d0869f059609d40b183cd07ea4da2064c0110d3e2fdc02a93dd0b5a315c9908e1c80ab01545fb87d3282e00442d6869f18ae1f7c3ea87d101923c6407e81f71072022c2748073041e2dfc86340fd8a4601cc15282a306da3baa064c0c900aa2fdc3e9941700221a7c62b860d0fbe0a543ea87d12656016425b8c8f002609b49fa80fd0a4601cc1528369212a2e341678a2c81fb2fdc3e994170022323c00987d50fa232ea064c05517ee1f4ca0b80110b5a1a7c62b87df052a1f543e8828501fa1a9423886ab087a01444da8c350e121e6496584b71cfa04eca9c4055802216b434f8bf70fa2015407e86a502ce11c47ec843d136a050202ac05517e6078a02ac0110d3e2fdc3e9941720ee16b43e8804f1cd227748f38f192aae1e247cc403980722bcc30687df052a2ba4314805500722bcc208936513aa2524ab087df052a2ba4314805500722bcc2db821101921b3473e873f18162bb2108c03915e610443ef829515d218a402a84b726ca274c5758669135200e4579841103d2171202ac03915e60154037806d08223db421683cf0eb5015601c8af300aa17b47924055806a00e457988c5159a0dd42088aef13ee1f7c14a860d15d20154314926313a6261c1088aed1816135417882ef108622ec7b68aef0ed61c44032827d0a5d084601c8af30e8a3db202acae90c521d4c931403980aa2bbc01c87df052a1f543e985ad0436084413882850eb200540338ae50c322bb486484890b2e19c4574818f031218a432f86651e2e21442b28a451cf909c6108821b00aa2bbc01c85ad0fbe1f543e982451e6e1cf430c8a550b2e03cc0c781890cbe19949e285650f5e4a4c4ee86450d4200744288f9f04e1084602a8aef00721f4415f8211191a15ac12287c10f0e09a2108c2bf04362b3402a8aef00721f7c14a87d115ca122416186ad0d5e11142388469136a050457687751a0a25ec4c0847f182a12dc83e81ef8fa21ab4238846902821abc2d687df0faa1f4c049821126923cac2cb93f5031207ba108c7df0faa0a8414d83a107ea3b720a0c7d30fa22e1c3848bf70f120f7c108814085872b9415f805515de00e43e8824505860b7c74b814500e50b7e575803900aa2bbc122848904362b342d687df052a1d8c3c48cd512f600c425b8c8f15d241ac14942c38b5a1f7c3ea87d30fa201bc036861914aa165c23a91e7031e060c0c4801d03ee2d549a383a303de06f432f42bf84362b3402a8aef00721f7c14a86c90d9e4c845758ae515d232ac14942b78fa24f640f893490d390a4e02980350c5212243348ab7040e27dc1ab8a9f008e23b429f898f1e2e34a4926845308960bc44b688ab24ca2184127421b80aa) (ReplayFast.packedGroup 6 0x4bec72e9078827700dc01c87df052a0f841f38079096d00f601b841102e600f43ef8747102e21a46b5805500720a5417581171cfa2b5455a80790c5252fa01ec0371ad6205c82c841100aa05cc01c87df052a1f5401e85ed18ca0f5c40987110546055486782eb113621e462a88c1176a03e406b8bcf215e0b4406f858481af0dc40ea8328807b00dc6b5881720b21044434805502e600e43ef8295102a204479288b507561c4425b8e7d198e0f9c3e792fb12f6235c3128fa928ba26546e490ae806f015401c87df052a0c94155830901ae014409d83bd007a0bac10e80370be2155a10ecb0b17ba2a8a01ecad10d362a7201bc7df0072015419282ab01ae014409d829506121b4c0c9822b043a2a8c3558489056e1b2401e8763006d087601c80550fbe0a54016869b1615064e14a868f13e9035e01c82ab04560c943ef805502e60a543e885b704d204741b8880d03aa2fcc7b580d70bae4cac3b582eb0642064c25d8fbd0cc633bc4288fcb05ce09946cf842127da145c1f0838f104e1c34599419384d22fcc0ea83710b6e0c940b987d50bb646446ed821d0326108408d83a884d300e4155822b064a05cc02a87df052a013c51d8269033e175c99588f9021a3a1471542698b6e1b3c2b592491cd21034134854d082e198a184c2ab064a1f7c02a817300720a547d48ad3069e0bac1aa83091eca013c6e688db11c23ccc46086690b522c6c23e8e69033d0c261b88bf31ed65522155c173157a015455f832502e6015401c87df052a0aac55a8ac9061200b454d837117e63dac5bd8c1085570c943ef8039052a0aac56f8ad113e618a42f88d991292126a155cabb0fbe0a54314803905d612246cc8f170262251c33886751592312463a89050c5217c401889df010e0aac070800b060624a444c8cb2864b1f7c0b9828500a204ec23f80550dca269c4a58bb5128e312419282950d8e2aec56483091fda390c2bf86f515811b1e3ef8173050a014409d847f00aa1b944d38947189231d44a788e312962ed41928039052a3be43748aa715462ac455585f10d8e15fc37ac4451b811ba6115810d06b610d41a683ef07da1f3417a82f70de91b963ef8173050a014409d805500720a54369c62920f22c2c2abc69b154d0c963ef8173050a014409d805500720a54192855704561ba20bac17501ba2242347c76b0dc9155e3ef829502e60a14028813b134e25244ea836d104a4d941f08d5f077e279c9dc841a893725544e389d50b92171c7ee855688ff1f7c0b98285069f05cc01c805103de04ee2dd813a850b0db4924874684c30b0c0fb41ef957a2a9434d8b08835f0a6c0fb417382e606bc142826100aa00e43ef8cab069e101c11581ef153a280456841ef8fbe00e402a81af050a05cc1308cab08220ef41a784070d92430c1a9829505d62e8c46d88dd08fe275425b81ef056e2c2caed8ff0880f41e455a8a9b1576289472584da877b12c4564434f8fbe0a5401c8055035e0a140b9826119560f9c25b81ef077a0d3c4a78407056e2c3c33887ce880f2b5464f8ad0877b1f341758ad515a24b8c9b6434f84c200e43ef829507ce12dc0f78cab02e606bc142834f15b219c4347434f91c6098465581af0d92430c1a9828500720d3c5518abb021a126a1a7c26100721f7c14a83e7096e07bc65582b789120adc74786d30ce22aaa15bc48915362b0c0868671205d07be0b98261035e1b2402a8037002a3f644da81ee82e706bc13085ad0fa61f4478c8172835f09841a7899300aa16b401c87d51bd60db436782b704560ef4a82832f03f633142038b0d154619a41ad86f9048e0b4c20d842307c206bc723929d074e12da37cc0390faa22b4455879f16e612dc6d18434880f0d3c15b89930d8d0ef62d687d31e32098402a87df27460f4404e83bd080e073420a84770c891b1e01c822b0fbe015414a869b154e2aa4314898e8d371224115810d06b622fc875894f0f9a48fa15bc261069e16b46f586cf0fa63c643ef805500720a5455f907915822aec33484891d7655640d68763096e0adc561434f84c232ac1a7934904c21f7c01c829505ca1a6c0278629081a1aac56881ed153a2f4455a46ab85d60d5c3558aa315522a6c24486690da51aae175810d0d5619a43e78f3311c6251c1a684db04562aea355cac11d1e2c32206c6cf0ad639a47aa854f11e90d3e1308cab0fa616b42cb91990fbe0a5401c82610b26033c206804f0d5627cc0f68a9d156a04341ad822b0d8e238c1a6834f05ea0bdc1f783ed0deb0e2c87546c7929e260c3e785a91e5e11f473446ab86ae00e4175804f0d56043454d8aa9040e4272355c03905d61aac4a787cf0b5219a423e84891cd22c32355c03905d61f7c14a87d511ae238c18c834b20d20eac1f083a3096d1a6e13085ad00aa00e43e98b2715aa32ac1ab8a59157e08ac355440d8c4a4ab432f865b03aa074c2b489e4880f1f4c9a4895300e50986130836d06e2101c3ef829500aa0a141928039081a1dac87f80d71d1e2c42258cb1515623a3c56f440d8fbe0a5402a8285064a00e411586e90dc9101e43687df052a101c5608ac5046e2b22203c26110da0db43ef932b0b5a0d4c01c837111f2043401c82eb00aa1f7c14a87d304560d3446d88dd212227545939263166909863ef829500aa21b420685d704c24164434803923a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135e2db80370fee1b343fd8353197e156c08b84d715d5156e20885b70c1a003c01b8cbf102e21a406b82950ab62b34761896d18723fc22adc4110b6e003c01b87fb06a632fc40b8869052a135c1158e7d104e53ec31283f507ee539c2b18012807f156c01f84b1806e497201fc03f002212c22e2c947129231244ea857f0b02113c2e244b18e66003c5a384b1169e035c3298b388e671ccc564415d82ba0e8a2adc55b0b762c545648af30d362ac22adcac9007e2c8c00784b1167219a42ad8b4f15e62e6c115873515be50d41aa90748e6b00dc60b455b95e6156c55842278ee6089c72c469f806e1fea2adcb1509622ce401f8b23006e2b246228cbf15bd00fe2ad803f006e39c22adcb1515e61c64558869b159100fe5a38719156212c459c800f169e286c8448669007e035c56492630ca6275411482251ca633f4724810b0f250cf62ad805980be24da01fc4b1006e1a7c02c8757007e338202cc00f169e12c419e8f590d3e11842228c570ade00dc5cb8adf00b250d219ec4b1167219a400790890e322ac424b869f088a0cf45644719806e4112258c00f09621b2484486ff162a2b244298719169e301c6cc894b176a1b14399c22b15e512c601b8ac90dfe302440684b115e51c6600886a5806e1a9467046ff8d9a00dc92b4301860229d237cc8b9057d1bd638a8989138e26fa369c0d901c2098235ec29b05210cfe817897b067e3342347cde9071518e64d889af15022dcc27e45bd8ba21faa22cc7cd05de0bc434a800b08b1121e23784871d91167e3eb859686c31c4c52443418ed616f218ec19f0fca2cb20cfc00f01af0d0418e819f164e0d8458c80d715aa0db41428b0b049319a454c40d781ae12dc3f1834104922cbc1d88abf033e2c9c37a829486c31f8c1248b2f01ae12dc14a8abf033e2c9c01b890115aa2ba41d886c686831e7401b83610b3e24041a0459f863a067c59387250e262cbc4b28b2886c3035c34743418f3a035c14a803702b20d04a698aa68683035c14a879d02b20d8425b8abf0d7a0d021b0c79d0e8d0d060cf8b2716322c2c18e80d7096e0a5455f8a07062a0d0459789651652167c574431d81ae12dc14a8abf033e2c9c01b8a070c722cbc18e94d312022a9c58c828516160d845958725062a0d0435ec7730d790d860cf8037063a240414294d301ae3ad218ec639165e035c25b8abf033e2c9c56a820710660bb446d86d316560c744698ba70df22a9c1b080d7096e0a548c98abe8df3067c5938037208a2fcc58c90ef16150c7631c8b2f0da62cac06b84b705da2afc0cf8b27040e0eac5fd831d06a60d84067924913d22a9a369c0d7096e0a543ce80588c730eac06b84b7157e067c59380370fc609241ea881715aa2ca41038ec312ee235c788835306c21fec2dd8aa681af18e41d58abf033e2c9c3698ad5040e035c59786f916561c94635835515d11be631c83ab0da62b5406b8b2f052a2afc0cf8b270f3a1bd657486c7840e0bac1aa83171e3e32f439885308c731b4c56a8abf033e2c9c57486f90e2218e41f08d188c7318e436386f91e6e074c37a46f98d8e1bfc37c83f504da33da37fc6390d8e1e241fb81cd0deb1bd420f46f98c720a7437ac2d30da62b5455f8ae906aa0bac0cf8b27040e19a411582471e6622b214ec7c70aca15a414e80128dcb01c4172826718a63f8231cc0d70c711b4e0cf839785fe00dc1b683bf1abe534c48083968d8f035c0cf8037178a1b1c56a82ff06da0efc4808331050a033c5be46c79652067c59380d7165e2afc93e896d17ea0a5477c8ae881af2afc0cf8b27006e1f8c1248411118a311c7b6842d15aa2c6459482071d8625dc46b83c515d2035c6338aa68d6f1dc415f4639965e0a5431c819f801e00dc0cf8b2b24ba00dc0cf8b2b0d921fe41b88aa718122b5457486c7157d067e3f1879d0d6e1fc40cf46c79d1e2c2a35bcb0b165a1ac45538abf0d362ba2358c0370d570dc45f4468f82b20a5233cc6b7060d15ce17f8a30852f1da433c4079804201e47f483a10ae60a5a2edcac715e22abc34d8b128b870a84454823082772fd4687813a8b5319640fa459f86b6565472b90aa8aaf095412986788a67017c48944d797ae529225dc67b0d664304358449b8cf62e0223fc08b0b2d103607a8b9122ae03ba1ebc469060d0ef601b85ad13890e3e33d8706869f041c0f1433d962a214c4b942818db21ad2134c0f707fe3684039423d8fae48d407741df8cf63df435940f381e60652031c5b30b39000e00186710ed64a3c41089d513a6394c4c386bf0a663faa001cb6f1c26167c134806303520a84454827d12520afc3b58feb00ca000c4e389c91ca6328c4ce888f0fce1e9419e81df047a08c2001c807100a05f414085010b86083c00184d684d319c43b5834f13ae48745c282b504d253ca1a7c76b133a2ed43d282ad111d0c963b589b7135e267461c8309970a1e92046c86901190b1e1e382c686070a2c168c17d06750ade04c8804811b023459f42ab8366352a148c7230e4207da134d5a51331099680a8ac71d522bc210ec213125501e61fc807882e71f344d78b7306ba17441ef8f8b054105564d78d0f136e2ed409dd5b90b490156334910c807b1f543e992e901ea3dcc14840398606226201bc05500721f7c14a80370822205c6b5886920b200f443c8bb50276) (ReplayFast.packedGroup 6 0x5320edc1db0bea17c4501820e83b7281c58c85f9041d066658c85fb0bf231e45038f330d4e201a047cb1901be312465e85810332319c0474199833e2cb458c80df18921604503858303324384175808e8333037c62485810bf617e463c8365197a459c108890d114a083c44f81f703320c6437381db058506666d389b9195e037c1b28cbd189216042fd85f90b060c34799868d03ba116c0cc820c88672c6406f819f165a0d9465e8c490b02160c22485fb010e281c21984ad0f9a077418c83b7041e08446d3889f114a26e41068caf0333354c0cc8cb0895b2c642fd8cbd18f2067c5968365140e3ccc0ed830d05e20b0c2b6880688670d9422a87eb136231242c1442b9e6e1e243e0888d095a01cc2718552804726c401180a515a9104617187b11ae10d5e3ea8542859b0fe46b8878b002607343db866126921854165c2e5189d095e175889c849315ac2d5937f0922343433182e5039a3e1a0d0c6cb08de16ac2b58d7482eb133c2f785c682cb494c632402d95b2037c555400d801a00b400782950af600dca698011033e05944e389490c52269a0b2c57b0022067c4fc857b001a0594008819f001e00b401b94d3052a18a437081a082cb15ec0b2801102ea2cd40168b0d001e095c14a4165801a00b41b68175001e0a540b2819f0be209244e3893d059509264fc8e8d07561c941248b10859720047118f58815b02b41a54175801a00dc6ee857b001a00440cf85f1006e534c016800f052a30241b68cbf02ea1c4404c82cb12aa271c4ea89f907560b347e383570432357c25b862908650b3603882e51ba60b341f08ed50f8d0d5e07d83ab001e0a5479c93a1096e074c0c88433084618943df8660859b19642b4902c8597067c2f8802d0af6003c14a8971127a252468485810afe2f3c4a6868908aa1cc406980dd10f62b9417a857882eb17c42bd8e8d107a271c4b8893d129215fc5e7894d089e115c22a80d301ba10ac55d40f983221992006c0370d560034016800f052a15ec40080f900223d64995819f190e304207cc0f914760d5c55a40f982ca067c2f8802d001a03e44e3893d02ea0b2c3348dad15510b2e2f88ad71c462b420bac5f1127a0e3c4b8857b10f6045c81f82eb05ea2b4454e8ab517de08142f340f9801a00b40b282cb06ea067c2f8879d001e0a5474689f9051e0b3407c89f315ae2b4454e8ab50e5e011c0ba84a881f30adc36e857b0112104481f82eb10f6352c43c87cf13aa25b449c8bb511c6462c07c8ce306de3972208ca0b022e1a7428694b6859b05940cf8e8d13f20a3c00685f1056e1b74016879d03da0224334867514162c345548ac10d3a179c286850914e50b2e0cf85f1005a1e7425b8e7d05963a9c4048e8d13e62b5c5688a9d156a0ed41d9872f08aa011c10d94b723be232434588ad242d0b2e73e84b7001e0a544e382cb11a2237443d8a5d0d7238fa165c9c71382234461c8b6514b906862f8800f052a25544e389d5034100360b2819f0be200b40078295006e00344e285bb0c52269c4a3894918f224144ea89f903430684402400d82ca067c016800f052a18a4165800d13e90b2e0168051033e17c40078295059a1dac2ba87930596040c6a442cd990e2b42165cc87154500b637f802c80b71b3c2b58bf324ce013c497402d801e15ec400801109621d1c165802d001e4caa016c00f033e17c42bd82951822016c4e388050e4a2bac0168aa880b717c449e8949071e2f3c314805a859716dc01b9036846b08cc11a82cb059a0e1a1e7ce530de90e3e01480250b090536299845a815f02bc0b6814c83430a3c2e4816f0e22171c28184c9104a208415e81a10ec61b7c29b838f17150da606f867684af321c0cf4255876a0d2207cd0711575035e01f855b04aa3db4388842d079e00dc62388c50d62104407c80d705d6045c5688ad915a6249c22a8f2512ea17b472740f995da2b345758a9f15ca2b9c33589fc81af3db4388842d006e311c1e788c501f2035c5688ad91f822b5a06bc3cf006e311c21680f9001e0a542ef80d71eda1c44358836909a6095c5514369801e177c06b83cf0d620da414a44d3a0b23c9a07cc0f916350da655482579e4a17b40164255807e156c12a8d6b007e156c007860d01ae205c14a8b0d04822cca12ac255006e302434384110da9095601b8c47096e095456982ed01f3205c58e866b08223ccc4bd80f884ab205c358841104aa2a745558aad129a0bb49f84255801e183406b86870822205c434829504ae2c445688b0f0a760bb433589ff134621e44e9898b04a9095e007860d01ae1a1c208881710d2115482c8a330d0e27cc56c903b204e249c7e08dfd12da0bec06e85dc84ab1bac37684d309aa133c12a825704a6194c6a5893906d2083c2f98d8886d30da415f862f25f5194e17d838105fa20a431782be8bbb26146a586eb0dda0be426a84cf04a609822adc03f09af00dc2db87fb06a61fdc366800f052a104465f881710d2135c1f094fb096e39f41f38aef15da53245668aeb156e39bc9158f1e89af10442db800f006e1fec1a98cbf102e0a5426b8b3d158a2bbc56d8ef904560bac78644d7882216dc00780370ff60d4c65f881710d20a5426b8ac315da177456c44d7882216dc00780370fee1b3465f881710d2416414a84d7156e2ad417592fb0c1a003c06b86290529)) (q (ReplayFast.packedGroup 6 0x3b0c593404b8046205c597402387aa002456a8a0702a202a4598831d1362008c63c8cbd15f60e1c06a916700950356217816907722024403808902f61c443928b19063e2c9c077830d03f619ec68086b31bae3c72054c15107aa067c596800915aa35c45b8831d12ce26c40548afa809705440ac83d500122b54503831d136226dc4d7802318f2267461c8b731a1e2bec1c381990e221c94593867b0e0e1c24184804b10120eac04dc08f07460c1c5aa8fac811f09b413382bb0026138c438809a8097281c39581f71106083c65e842f00122b542f68803067615ec06a8c69057a1894047804b154e0c5c5df845d05de0b0c08988871615035615f877101a90c260cf8b2d03973564574419998f2201c402876b033e2cb42178a071042208c0cc830908f1066621785f9033105460e5815088f3083c2188c2e82a32ca438a83d500122cc41ab831d136231e44c38f8302a20eac1d082511491072e5948715033e000c5964159863a072c5988159165e0024503802315f626dc4ce855507aa08dc3b58b270f461ea4388871505a62ca433d87070e12144c13393811eee01ca0e5c19f165a0564597842f0aaa0f540048ad51ae20c744d880a915f62a244b395b3165105663ce83d502b235ac41b88170c9219343288811102a11e42e9415996621e742aa800915aa067c5968ae906b20f540ac83c50396510a1eac19f165a002456a828d07c22ba40048ad505d6067c59687eb135e2dcc5d18abe86bf0fd476541cb85a6067c5968b2b0fce26dc4ce8f9082ab05543f5400980122cac0e5842f033e2cb41af8b3115d22afc11587e7136226dc4d78c79176a2dcc68785030a0e1894248878d05c60f540eb8e2b154d141e41b95670ec6515c594450387c20fe48098afa860715942b480132746528c1fd82e32a450ade0cf8b2d085e1f9c4d88cb5164e37dc63c8a071652026415b8de1060627c21afc35f15d1125600b878122ba208a23fd08102fd0f561d593a31f36201a1afc19f165a10bc3f389af1a1e281c55f835f14a24dbc1a2435f833e2cb421787e7135e007c5538abf16e6281c37443039b560c0a166c1d31e6d0026574819f165a0024598842f0ed6281c2de8abe8013002459482cd15d100263ce800908fe2bea0e5c19f165a2cbc40b83d5165235ac59384950a0622d48c285ed1632072c585905308aa25d45d38c55136e161c3f580cf1fdd072e0cf8b2d15d2007c553835f0fd6072c55f4503965e49e45954495965e35ac40b8bfd116a0a8c6b0443383aa16bc04e8e87274601a4028442f833e2cb4574835d157d0c46640829b0a310a361b18abe83b72bec01889b1063906fe087838a8333067c59687e7136231e4503876b100a30bc28382d082f305e4254404b963217ec0fd819f165a012c24a8aa70a0626c46248cbd011e160c3738b2b088a06fc2198b2713862c2c38886cb0d69012e0cf8b2d023a1fa458c85fb0bf2067c5968a07136226bc6248d0f138614ec146858303b60c4406c888503322d5c025842f0a6e168229dc5fb0bf226bc68789b1197a15ec2be831905de0bc44e1828d03b607dc44282c3084e2fc429bca09034e044a299c67505bd140e0cf87e71659134e0cf9231165912ee4d78d0f136e26745d585111e7630ba004c021033e2cb4503881d15d20bcc004835d29721f9c258c3e509a217443b6817288ff0fe41df857304da046c182cd711aba1fb2166c021033e2cb440e86710eca3224004417f8fd226bc5ad829b121607da092c3051861048e07785930b2e11ac7a28072824303bc23f410b8b560084574810b15da09145788ae50b5e2a7c243879d0242048c68792550ce21de46878bab17ea12243618d4b03c2170c7198c29002d048e54f824515e226bc7198ab682432b940858aed02423f0c4a54121890e16bc572810b15da12ec26981250962008454f8ae515d2091457889af134e37946d38d050c4a2b344c0927915e617dc3f594a3059a048c0908ae302860ed40bf44d380422a7c5728ae9048a2bc426784b1135e19c46d38d05159a25ec93c898715e61c8437544bb95ca12c454f8ae5048a2bc44d789a70ce2369c6828625159a25ec93c898715e61c8ca5182cd0dda094c571412580422ba42d78a9f048a2bc4243879d15ca27dc02f8937097626bc48a84891bca30142ae84a5024a1faa25dcae502162bb4258cbf51a0912b679982fb0bb9121e08582452ad50f5e1ed86e28217042c55b430d87ae2ec2149c66919a208fc2e1410b848a2bc40858aeb0cf60a4c3c287371d9216bc54f8e33135e343cab0862510610a4e0858aeb00422ba41228af115de16ac3f289b7135e22c448d8bb51a1e16bc54f824515e24954572804713ee12246028de5233e12940838445097607ec60c900103c61e84724410ba0620a4c577824515e2008457489f715e61c943f289b1136e26bc48d8d0f0b5e16ac54f8ae5008e37d45da8489180a3794aa58f9702150a4e2d582930b5e2a7a149cae50f3a0914578802115d238cc4db89af12362ed468792552ac2189c3348489047e005a122c245001e2bd2122c0d7006e12b440091b524ba2b9418685ad048a2bac11b848712022b344ee829315d112b6186800f0dfe2b9457a83bd0d4a346c5774487806e4114186cae703bb003406b414d8b66121a004cabf00422b2a000c0090002) (ReplayFast.packedGroup 6 0x12c1e09348809700dc8d4813d00c202f40258bca827b018400a80371fa61a041cf813d0e1a10dc0a99295232d054e03080371fa60e7c340813d0e1a10dc17f85ad0312166209ec061006e3f4c1ca839f002a04f494a852500e60a7c0a98c57033e006a0a9c01500c200dc7e9839f027a4a540c5413d806e3f4c17f8061027a166c2c9818316ed04f601b8fd305fe1194234813d0b5a165c82289b2827b00ac030806d02a61e24818876080c300dc015801502ae3f4c17f80610dee0e94017813d08ca3fa209ec59b0b26063c5bb4061806e005401581571fa601840d8813d0b5a166209ec465027a01ca0d8c037002a00ac0ab80611fa6062e17f81898e3226ca030c037002a00ac0ab86810316063c0c88189074a09b438180610b1e003c0da80132b3200dc0d88ce0836b15442a3865c80c300dc00a802b02ae3f4c33c8a550a9e01820c5c5ad1e1d055e1838e6d179504f63ec8307086e542a08cc52512a501862d88492805700ac08c830705fe00541c3826701de40c401b85ad2692338482285930b2e26cc0308b550f7649ba08cc037002a0e1c015826701de268468081190746055c2d6859301aa4c1409e93e082af00ac1339348827b00dc20987fa823300ac1339349006e00541c389a11fa602f4025c5ad0b3d00ae00a8387006e012c0158fd3017a0ea2015c119009600541c380ef0fb20bfc183870f086e164c2da89b3233200aa08cc04b002a00dc94a811900e602ec15283a1074a0bfc822919881774e0467b404b809602ec08cc5250a2e1c2a05dc01500964a541c380ef20624e041d08cf70b5a0c1c79b80610b31012e00a838701de00dc2cb859b0b622eb43504015806e012c1cd80151342199c7e98163001203bc6808157017a0e741c883e1048a40c41af83f92a0a046409e8e711e6e1a84372870b0176166a09ec295059e4caa08cd031052a0f843b187870bae4cac23d8828802b00dc025839b1fa60e748d486830ade06d40378b87206204646ea80152845046601b91a90ade012c0da839b06be061c08a86831fa60e745ed813d0a820c22025c037009646a413781191f020d7a08cc21f00963ce4060826f0d060f0c9c08409171e147c9e08660818309bc01781ba809700dc02580c1080a3ac2025c35f006e3f4c34084ed07321c3c02585470b5a520a060c24507f240c41fb835f01de030401b830703162f2c1d3866704ce1bec3828701061a033438c8118861b0f847a280e900e60c342a29349006e149c2c79490861b0c34995893511f10c3601b8e710ac24ffa060c03705fe3f4c1df95051e7203045cb43098b5a197210fc0370ade46a42b7835f28c213bc305935f0bd64e04133804b074e1f644de41258d06087c09242cf85d64bc2166c4b71605098626a84cf04c10af63418a94816333241c540ad816202b215dc3ff0d4656d2065c67d01950ade82d82af8d761692146c2f105bd01e663f83c520620fe479288131e7a187c310829900f1091e15c865683f31f3435d8105087d076e1f68a6c83970efc17f9270837b1c8c1d989c2833f06ac20f41999ebe3d8c0db81850031048e0d281a90b45047e4d78c39136e2ed43b5884b0912340c36286750b85044e244829b23ea128a06ac0ef03f2048a054c0ef03f20482011c56b0d961f22004c00915aa067c596828d0046067c59687e7140e1d8c57485d1157d026e82c89c3023e3842025c2cf037a1544009402380122b541ea80231656012c59780a901aa044c59487370cf60c744d8803115f63d7c67b809b0e0d044e089831c82cb15ac36587c08227044c1ea8023165602a455f804b165e002456a89b1136e26bc0188bb518722bec0ac8b31106e35c49bf86511cc10566981867103863be484d8e0902a306a432b4113833e2cb40258b2f07aa008c59580a901aa1d640e9841f08222cc43de8711085e1f9c73f89af0bda30e49c2866081ab012c5978b2701aa2c2c0898b290cd60ada089c00915aa012c59783d500462cac593831d136200c457d89b7116202a4217811319ee09b414e82d3157e081c0b2411380122b540258b2f01aa2c2c18e89b118f22f8c65a8a070e22201c4028abf040e42c486a82d081ab02a40118b2b00962cbc21783d500122b542b58abf040e03544d889b7135e32d463c8cbd006222c461c8b7324fa2bec594811316620abc8588be302a2056420f82d302cb091c1158ae882b3067c596804b165e10bc0048ad5140e07540e68aa700264934294820f03960afa0a8c2e31cc20b343e34113906e53f46b840d580122b540cf90608153012c59780231656002456a80a90ad24e040ed40a9875602a4388804b09a62cba054c3ab00462cac0258b2f085e067c596800915aa281c3e087c7082a2afc3f38c7d064626c44d785ed15f631e465e8d0f0cc24e04403862509f602a4593820717c64a846bd8e010f8a15f419d40a98d962942025c04b1ad62c9a025c3d500462cac02580d5022602a432887bd083d044e06a802316560f540cf8b2d00122b540b2881b0e221ce466e8b2903a619ac20e835323562afa06ac19f165a002456a83ab078a2bec1ec8abe8097012c62e861b0ad21d3c33084150f8d012e02580a919ba1ef47bb40a98ad24c649e487bf1f45012e0b2881b2b223372011c42f00962ca40118b2f033e2cb40048ad5157e1f9c4d88d6b196a))) (q (q (ReplayFast.packedGroup 6 0xfe42e88f2f0ec615ac6b8883726fe18947a78e2b09322a72142c0210509119656689f315b6110c23283e107f24c7c73e85290c711196566818b13e62ad423288370ec61742232cab504ca2b3424889af16e626dc5da818b13e6529411585d115b21d8c3b68b7112ce2b3c72084d108bb04440b944438fd2062a21fcd4d13f10b0617682c0886f1e9428487a885bb18a42e240bf817e0b7209dc7cd02750d162448344802b0af400a40038e2a000a219c06d0fdd10be2e08644885b170431140198b82006200dc5c1003510ae2e084f8801317a400444158bca00220b1c1630011104e4dd8008882313ac00444098c160022203c60f00111016309800887fb1764004415b82b600220b0c16100110f562f08008878b139400443bd8c2200221d4c63b00110e7e31b8008873b1824004439b8c0e00221ccc60500110e5e3018008872b13bc004439189c200221c6c4f100110e1e2748008870b3ab400443738ade002203ac51d00e903b60768192844f0fb4113437186ba16f21b7cd6b0b1503ae1ed80ea84ab0ecc12a41bf822206fa041c08303250db66dd818a86af25f40c940b7816e06c209ac5ab02690d561b38d50807b0dac01e434b804a1b4a0afc15f09790cfe01485788417009c105431f8052137218ec36b0865071e17f81c684bf16cc12f43178b56389a0e8c5af03a10c362b88d94861301c425c42e1a28a06c2167c74307090aae25781b0854b3ee416642958bc60022142c9a315b10a062f5800884332d1c73d819281d701cc075821929790036006914084cb0034132426b801a0a0212cc00d0555091600685da836700340d94053801a014a11cc00d235908de0068de2846700344ab421f801a3ed20f7c00d142907ae006934083cf0034a3941dd801a079a0ddc00d209506d60068ac68363003450b41a5801a2cfa0d1c00d06e5067e0068af0833300345a24193801a2d2a0c8c00d1625063e00685be831b0034590418b801a2b720c4c00d155d061600687e082bb003436c4155801a2cda0a2c00d0dad02de0148d131405023e2e385cb034602da02ac66916ae122402a407b8912055202acf33067d00863c2854302ba0ff44168f3100f6062c0109395049100860ae83fd0f0a150c4168f3100f6062c2f694410aca0fe41f0808f102e0d5c0108055200e1fac0a2818919de06120c5c5650cb65644215418984720f4c79b4055801a2bc40d98ac7166e2abc1ad8054830b0f8480387eb136226bc65a8c4916e657342c080cf028a060c9208fc703f636fca1e418395fa2aa45759175158105164d78b73136239f480d82e080f700340ae8f310aca1e142a1882d07f2023c40b87d10dae1f043e481450e223cdc205840f2b22491433185ed2692064473e82650b7e053c08181670fd626c44d789511e66343c03d4167801a2c4c0b38b2082bb003404788170f0a150c3e987d106ae559c6b88625261a18f4171900b083e0574808870f0e0e3e641358711005e0f4c937818503060dcc24c93b7298d060e00683530042166c1b984990926110c06681031c522c4c5a58b211ce6059e6bf8b3682bb1e146b895670c7a023c010815d0e761bf42798d9d003a08ca0aec00d05c63e4c9bf41579a1e269a047c785004219ec39b81570e0e023cab38d710a9218fc9bf8e3b0606289a047c7850a86023c33d87370e0e0594ae1882d106252ea047c1570f0a1cdc15e867b0e0e023c01083f918e2559c0978a2e82af1cdc4b54153a0b21f9c4d889870dda2b0c5998ed315b1035e2b384c080b70bc4130403fa692059a01bc30702b90056384808f0e0d00460d28140801f15fc2c080dd0af1003601b80111202004401f8015096e00dc00780d729a600345528abd048a410c1798f6506b60d2c88d88e08023016c0088153077a016c00881830c06055a0c1c8a300b5055e02d80110ade00fc24b80150b2e484c2c9415380b6004401f8497006e1a9436a8ce080b7002401f8497002a12dc007829500b61ac43148a9d048a0f9c609840680b700240078295002a12dc06b8031128e327c01fc153007e0774584403f801e1bfc0a9805b09ae00fc0068fde82a7005425b803702a6003c06b9045120216b414a82450ff62a8c73e8ad107ce0d4c018904882a7003c01b8e710b621a7c00a836d1cfa0dc425b9539052904f6010800881831bb42ab86ea80c319ec78c8b80802b0304030830b002a04f42d681531e4235520a9c03701ae018409e800f052a0914175801502a6416443d887913aa2ed40ab8e71133e3be47f641579002175c8e84153801200dc030813d19c20304007829506161b243f88629032504f606080d7001a018412282eb002a07bc84286ff00b5030603080d7001a003c12282eb002a00dc8228f572b92396c55e406181ae00340078295002a0914358806115b22b4c2d68ab50456213c3128629123a0022030c0d7001a003c122803712020a140f7404b83d633c2015c6f904b1005600a80d7001a00ac0078011048a012c358818c8097035c0068037138a49742dd81ee8057035c006842d001e0a5400a9549163608dc55e94b1140609141cb805b15a61ac482f8b0905d60d543638aa507720edc02389411bde2904455810917ea0dbc8eb4015802a00ac0778f630ade3d7c0c28019035603040cc838c805700ac00a8037027a0c1c5e587010742) (ReplayFast.packedGroup 6 0x2c743358b1a8af305841d484148aeb0bac6a18a810cea0b7c08782ae886f0bac4e5433d886e0cf2287c8230146350c12342318a1a143c2bf41e183c208c22b6c66d069514464d889b7135e32d44c388f7133a30e4703851088d7189476741e587960bfc632839b172a079423580e70ad915c62ac850f0f5515be1d48012867b0cf43d4445788ae48122abc633022238a226ac26f006d120622484d5090221ca288ce13243a1d9c28881a90aad15b69d080fb1b250b161c282c48acf2bfc55c945315c5049e45b81f681a303440828126851b0bbc14645638d02139c3834561870e002429dc53b02c21e222adcad904822b42131cc3f04c5155e0158bd8897f0bec17e4263a2e62d220f2c26303ca3b9c00c446b803a364c00d80911f1e3b9a208c411097d018e07a806281fb3f4c5cb833480c711ac03140e5801a3b1204ec1d50b5e0272056c0ad01c903060c686dd011e06c443c887b25f6262c4aa83eb0dda03042f980fc895f067c25782cc8aab0e5414a41158aca00741838ff917b609bc08a83c30a923b5c33045538cf61a0c46c40f980e64844198818f01f1108e1cc814927460b9439e82030845152e1c3870c8a8f002414a81b71ddd15162f891e88a8700545b3453b82b614dc7fc81628a6f0e343408706887310e414e43a78fb21a040b183a687fb099ca85835f07fa3fa2294c39506bd14966cb86ac845f3d84117867305bd08be7b086c10d7e08bc31644eb872a10cc75084ea8a3f4e0401b45138ee61ada284c70703e20e1c039450798722d6c7a082be84171a4434c866f0516082a277c5f107d913ae0a48385098b0e5425fc39f052911de1e083c31e55105e8dd866085930e5c1b98d34858b058c20a4233993a13120b6c07100da10b20a4c399073a01ca0a1c5650aa21f02096c5650a9656449c340d785c60b243e340bd803602f2047c711033e05240a1808f027a335c06b8d6b0326128c0068233077e05b412584ef0259092e1cc839d1b6612fa096c18902da04f411b812d0ad605943e582c500260e7c1f6854b082e0a5434b8384825b06d411581a50322515c4c08983195e215412682d319be04b20b6c1b5077e0bfc09e8cd7034a1b2c2758191130608ac42a847702da01bc03884ef0312011c1ad824b03f60cd407d93a10b4d13be1df81d506d60fb41af841c849b011c1ad824c82db11dc0d2813d19ae13ac4c08caf0d960bfc09682e505c64844039823703a60fb4009412d832206d41df82ff03ae05b40c481c103a6011c1ad8073025a08548b74477877e0bfc09e8399073a01cc172821503ae52f494280fb25b64e8414e9017070a1e6c23b82808467050c04780d71ad6064c251813d19ae00340cf81a503160bac132823307320e749c0807305ca06d411584ef177112fe7d887cb06be3e8a119c19f03160bac047813d19ae035c6b58193001a06942518149031a08cc25f81890ce23dba11bc3a9039a08da25fc49917c206421f6c565073e1982119c08f027a335c0cf823307de0fb41f0818b0286035c6b58193094606940d883ab07720a4414d8529097e0754730801302c20ea41d187db082912fe25f8013039a13a60d1841c897f0b8c0d1841a8467023c09e84e919ad035e04781430e2208cc1cd8a78811f050c04781930e223db205ace610025023e0d281490286063439180b501ae06c41488893034a067c1ba85f119ae06d40d88ef9011e25ea06bc0b519ae003425181b5029206342f881a5013220040a1819f0e2205a4338850700e6035c28486cb097d14262b481a50ce2335c3e587c105c6024c00985510a9e365c0af84bfa6da064206bc569036a06340e081cd03aa0624027835b01ba12fc365846d02ca1f2c06b82e30a9e004a283c169031a01c4172842d02da07040ea818906b6037425f85038ad6393225fc189031a39940c8416da81e313c76e829d00261ecc23b8660816b069439184a3013205240c6819f03621c4425f87630eee1de436f8165032206d424486710be208ac3fe869b05ea0bdc875813b016a044449c89050666277c0b693a4897f050c25181490132067c0d28711097e0bac0c583f916ce0efc09b857301f609141808e951e7e059225fc6710a06067a0a1c149031a067c0d281b1059a06cc25f819309e604f4338889b1196050c281ce5b0369050e3bb87790dbe050c9d244f3859a067c66b83e7034a06cc60f44eb9df206d20a4c4eb0292128c6b58192829305240d28191033e13cc0c4831d031606d417587fc89e713cc0c844fb8ce2122481744f98ebe06d2279c69b036913c617282e3269201cc24881d30cbd13be1f0841f083607540d144ed8ffa06d2275c71109d50526388814909d749cc11941498e22053425192730325050e0a181490d7913a60da819f28d20692272c22b1c4900ae15a802a880b19f423486ac877b10141de44e185d6067a26ed3a10601135e120819089a7132414a44cf8cfa1f721dec3bd00e512e600d801901cd11362268822896f204c40883bd18b912be0d992fe835f05240a181ae895b078c36044a3834a1c540cc41a18ce21ddc616414d8342097c3ac814c811f241442f89a305ee0984047447b936212b44d744798bfe1f92142c265050911964d786731a1e2fd42e744438ac64df2142c465159a062c4f98ab5088626c44db89af176a343c14282e91cfa)) (q (ReplayFast.packedGroup 6 0xa1409e85f11a821fac4d88c490b46190205bc5f1016e07920ddc041016208840108b4120b206ec14242219a820a12058c3dd00be02c2092c15b1e6e14ea058cb0d14161f94560834515d5017e1ee8b3b077a010424b8b3914161f9463d89b1189231e465e80b10ce619d46a0890b0dde017c1a5891308b6160a058c04116721f944d78d0f1872028c4db8bb5136200c468b8a0b024a02c43c0850f0d8102c682d82f105de350c3f289b1016213dc502412580822ce482d82f105de1f944d78d0f1872028c4d8803115fa26dc5da8c4918f6345c1b280df1b1e555448589df0bda0c7c212842717e2392411f86c30c4a4154a878221058a09ec09243dd877a0f74225433f8fd626c447b833e88970ef46a080410cd22d3c1de87eb136226dc4d78cb51e662ed461c8d0f19fa028c020866914362b24695848087bb1f944d888f70cd20cfe3f289b118f22f8c63d905b05e20cfc97c87c4877b2b5c1de8ae083cb07943f243bd80822b7c4f987e51a2e26c44db89af189231e45da8c391a1e420405186550e6245844b742398bda13ba095cf17025652da11bc7e9135e343c61c80a302fd07a63f482e103cb19dc4d841bb80822ce450d8ac91a561fac2d691ab247a26c438e871f05de32d46248cbd0d0a1a54259857d02fa2e820b0c0411646026458d858b02973b4c55e40bd878602f202cc161046e3b340a440419ad601642e18041029601640f48199034a06d40f282cd292e067a0a5d27900b1010602c9279008101e6086924280b3016430b8f2500f206d40c5815503760b341768c7f2452066203cc05918fe01e202cc81700b201040aa818b04720104047814a80b3205c02c42038406107a02cc059055b055411c808f0316052e0da8efb033d01660a58059055a350495b83bc855b0a14570405980b209941568ac11586170455a42ad80b20ab45998bb7256e2bf216dc35f0026073420e42ada56e01641328e7d055a2c7456c8aff040e1fac4d88c49197a23dc81c8457214615b418d42ad84ca134c2d68bb715f1016655b805915d507663f489af0c52366a02ccaed00b207540ec83531a823f9424c855a83b32b342d68ae680b3405402c8ac1158627bc55a8abd0cd6076202cd015256e01645998b1d15b22bfc555820705da1fac5de8e5e80b3405402c8aa5153a16b45544059a56e405402c8ad715fa0bb46314059a02a1e7402c84970cd61fac4d889af196a312465e90330b760ab45698acf247a32dc17d85b1204a003a156c7eb136232d48198cbd0cd6081c2d686950d262be438e82ed1b8a42348ee821080b340543f589b1136e32d46248cbd123640cc2dd82ad15a62b446e58455008e129c02c8582855b1fac4d88cb5206626dc4588cbd0cd6081c2d682ad0d2a2c246e2845307b90ab63f589b1196a40cc4db88b1197a19ac40085ad040e1a54584869318324004229844b055a0b6c019828d118d134e56c8acd156a2edc56744b7a0b241ca060c1a5001a19c406042618ce247b413086ea87bb086c02388c9242d0ef673e8c6283b31fac4d7924b0b4d052e25b875119ba0ef46ab40bd86be107a020c14b00f222d45fe85ed0e2235ac0f480bd0c2e319482c879704f6010480387eb136232d46248f331dfa0bcc17d82f915d62b9c0078a9e80f335ac0a5828504ca01e459a8aef05d6407203cc0790296205c82c8265050a04f43f589b1196a31241ee8cb503b101e60a5903100f239f482c826516ad104e2348412897751b455544338b7a2b9a1fec67b07fa0e54219440195ca428457b439ba4aa195a19cc555082a058400940cd9fea03320ecc339163501061b581d50081052e6b581d881730bcc0a5810501a602e21c0caef15b60bac80d4339963a503456941e583ca3c920ecc81703b22cec42d8b4306722b841c08cdb0fd50e065a489b1196a3b0c56543398b8a2c945a4871324be2c5c1c08a1f15ea007c75c840083b3416419c82650fd626c41cd81d90976350c57544bb84ca1fac28882eb18c507660ec8ad68737163c56d4339aa2241641c0839b0fca416c4d78c39134a0ce4411439baa223c1a1c0c39b116909fe709871b0c4a134a0ecc7e9135e343c61c89b1130e2b64880902714fa4a2490e8bd90976028c0ec838104fe00aa288c9b115da5324566866b207214422c7cb35167a163c57741e58c3a205c0f285b68b8b35ac81886171e4a41642e182652b95170e30b88b4852f4fbc37640af8dda0a5c3784039989202bc88a80388a672a042998f328b8319ac66945bf9eea3cca1eec5a31e66045c17582f1299212aa05ed27907ba02f22decabd1eae216464444018fd226bc68781cf839e0f2e33885bc817b2ff409e83cb05fe20546328299172a4b847d98401003202f2057cc49015d16f64d88f33136e2ed44d7813b17f2217c34740af920a160405785c88b7700a4012802725ce27ca170c2e113e516de1e5881289031fd410041e3834219c424484811b32504431581e28b6b0bc419f91d30d2916c63888cdd0d2205a419f45ad840e19ac3f5923d13620bbc1788cb51892381c34a85a3067d169e3ba87eb136226dc65a8c49130e3ccc47b8bb51c0e168c2d382f1111e098445b8e051799169e2d184571c0e07da2d1c5f3222d168631492028b3f0e7c3cd405981ba01621f4c3a907d116563b181652bb5163e33585948b17) (q (ReplayFast.packedGroup 6 0x1e1c14e408d800a335c0c5815503260124103808f034a08fc27a899913a603940cc808d24b6384c42587a506e60e5c3198b850536230c05f8ec312da261413f40e5800a062c0aa8193034a13d44e980e5001a4a2a072c049000a062c0aa8193034a13d44e9897b072e06940728e0902a60642103c00519ae07ac002818b02aa064c0248669062e1164166809b0c52081c2fa88051f3a271c27f904e840f0014024815503160c5c22c82cd0136064c11f8669036206d41038e6f1df631ac4b683b918722fd46878d4b042245cc64b8a71051a195c24592de81370e5c04d4459832619a41768d4d1b510c5e00281550cd21e740c581930e6206d410384e11e6614c40cf4203a6920b941e0820282db16ac956856b020254b424c8ff303a61e240278317270d0106020816c885b010421642198082086213bc04104ed115e0208852810701040414139808204e2229c04111f103b602080ec889701047ac442580822f021eec04117350f66020853c879b0104a9743bd808242221ddc0411fbd0e6e02091a083d701040f54381808253321bcc04128150db6020953c86d3010450d436580822d021b1c04115e5064e020819286b3010456f435780822ac21a3c04116450cfe0208b46867301045a742d780822c52145c0411671096e0208ac8849f010458241179c12213c4e98e052b490016020825b027a001459c8ad7049e2cd43f389b1141631e48b3814b1a1608444d78b7315d6045c5ab83df1581096e0028ad7049e01240208b3516763dec59c87e7135e30e4410862500062ccc61f83e1136200c457e926306e606ee1cb825b06720e341c3826d0375093e002824f0042416408b8b5684b70dcc1cb8294849f1f9c4d88005049e2cec3148a0b0fce32e44d7877f18722b0457581171e8205cc799424f800a2b5c0248041072e2ce459d87e7136226dc0188bb515fa026caec944b02a632e204dc373024a026c29480088137026c09293811fd20e8c133830700e60e3420380088137102439d8560800b317c127800501360a141c087251a6d08be020822e81370014142824f0042026a127c005050a19a412787ea83db35c41738d5d215906ee18392ba81771f1c14e856904da02ea0a8c731100e0a2c34940338fce26bc61c89b7176a26c401983b51a3d00ce63c89790cd2070c04b865506924942002c1ed02a2001402481bb0fce26c465a8acb040e32645a48e6f0e2200c45838cf5135e343c4db8bb511621b742bd803306e60e5c12d8579028a02c2019ccb5040e3264334926918f242c45f18d0b1e6607dc0198991180a1e0a0ddc005037607b2058c7890f821f0c2b280b083771f9c4d88cb519ea19a40dd41ed83da2b843f389b7176a26bc61c8a71135e30e416b89b086770d1456642d793e63ccc566836d1e820bdc17a838a84b70dcc1cb8579255a04041cf930d002508961cd917284472da403941538c4a4ab20a8c00502a2026e04c809a82a302645708ad9156a4b643f38c231972054c4d889af0452089465a8c79130e30e45bc89ab100e2f5441183790a6900ce3348d031c921162002c0410cd22d3c5648adf0fce0d5c4d889b7135e32d465e8bb5187229c40e1825b00662d1c0029089187e32240a88cb88067010456f8ac91a5630ac28686dd0f3a088c50d822f0065088e0208a1b0446428c265425b808219a45a781c314e2468465c88231cba06a42bb8656849f01044d88f33045f0bac5794223875e0f620a5c72b0bea39fa068c037002502f60e980bc80bb05f4392814b0f9a19ac337918b01a2225445c88f3124617f402e825b07760f9c1a3906883373a4c39287e7136231e4403817d0c8e02942fa84a90fce26dc458899d136232d414582d70d321eac127849d1a45052e0be86930abe0a2c19d40b185c6004a024c041016201240aa81eb033201040c9818d027a17c433487250316361c40289c712e224f464c84b50082064c09e89df0319034615f85131986458a02fc3691361012602080b100922b4c58d8b23163e1c947ba814a809302c4024828500be2cd41328041167204f42f88a0b1cfe31f43f3872b0e5a0ee44d889af04222dcc687857515d5017e02482851a820124142805f0cd20cfc142405f8cd201046a18af280930104058822300be0f745058b39161a2cd459d87e51ef639ec63d89b1136e26bc4dc8c790062246c5da8c39195e459c22088230422086c138820f0352217447f88a103360d8c1f883cd0862543c11784a516da01241ac80d086c7208c15c9570810302045c2833c8447010499580b1816205540c6818b04460994020802109c2023c0c9866901c20d8c02084e1027a3a240c943638cd2036486e84aa844702c40c6818b0446055211fc3b7041231aa070c3b90bf6038487942238082335c33481930362345c111894712f6274c0518a71053608fc43d8d4b138e25b45f180891d6607da11fc66903620bac17782f10716014c2d28293089e13dc1038c511b85088e65a8c4918f223dc7998be3011216d20b0c633044502c60588b1b1eea2b4c11f8b250042058211fc0411646280c0dd42218772453c63e41bb8fca26dc5da89af187229c40e189b118f22f8c6878cbd20b623dc05182eb05e20e2c32a85a5052613dc1038363249902c602080b1027a008482c81bb1672026408b8544837702c401081bb0132) (ReplayFast.packedGroup 6 0xa041698b09157a2b9ca58824d154901de3c4801306be0b8c05e8759017500b63f489b118920dd403b802d13bd02ce02f8375010602342b586cb029a02cc1b483470c5204c439b82ad02ca065c12d87630fd626c44db89af18922ed469491ed1c9211f401c815f0bda111424c836c826318a41b4839b06ca096c4e587eb035a26dc4d7848d09162ed461c8d0f0402048c41440b3811a017c041803781660fdc04681cd0d960dd409587e7136231e44fc8e8d07561c4420f816505ca024c7af8037042e118c35a412b829a0774314873718360592059c6cb055a053424b80770fce26c44d78c7918723a343888595251501de1ba81dc80bf017c66b82cd0326062c01888db05da06d4836819e80bf017c0d1833880bf020c02f89f306b22b3c03b8ad30be2242c3f48c5b1a2e26c412a8c7680ef02340a681a680bf020c046805f00ee041c0f9807706d215ac365862902560bb412983ad075e04c41a38369093202cc1ab86dd01be096c71787eb0bde26c44d781f7197a2414687892123020f2460284d884a715ac365836904a604ae2f6812b0e6e059412d876306e20d8a129c6cb068e126405983570cf61cdc492909683e7053403b810680bf1e74127805f011a053405a41a783b22b42095c24f05da0ce4314834701660d942dc8671025506764e58364820f076416b40b58da22bda02fc9fb00be2be2059c0b306722c1c55989cd164902ce05982ed00ee0da41ab834707360d9431480df0ce23c5c160887b25f612341d783ad12aa05d41a440b3a6e63c1a04dc39d07860fb405a40838136020c66b818b0166023406881a5001a19c4083819109c231ba083c18d036a03440d2808f0d0e125c11b8189020e236c0a9c16d033d041e3388c49130e268c6e18dad0dd60bbc178850b08520c7a041c0b3013602340418ae10d0e03445a1867115961fac4d889b7135e26e462489a3176a343c65782ef05e24c0c6078107162e366429181a71bc9041e19c8b25092e08dc55981f301be370c2fc819d063e148c5f84083810602cc1ba808d01a22b640a98ab48107023405980d10136020c1ba81dd0fce26c44db89af18922ed461c8c751fda056458783450195020e04d80b306ea023406881dd0d0e125c11b810706ae096c1cd836501be19c404187eb136226dc6248cbd1e662ed41b6918105e23924285831e820f023405980d1046e013c04d86cb0ad6125c1ba81dd0d0e317c6248cbd130e1fa44db89af137200b45da8c391a1e32bc129918102b22aac48585811b8617b42228a0d0982041c23e831f20fe392431285952b221d62129c7e9135e30e40ee8c751792250c56186330c62208c11f85830ce2195c48482b50de508dea2081d509320e7c1d481490612004a0eecabd02a62c72068c67b0e6e0494275835f01a23d8c3c483850af20e641fe8148816702cc19c8cd703470a5457040b38136023405981930362062c0c682cd05da00c44a3897b13a6068c0c88489090a03840ee81a5011e00343388ca9052e352c1598253127218d4043820e83bb023439b867b031606340d181930062274c0ee88230ec61c2438389b529761aca0eec1dd0369068e0c983b105da03a40d2808f0ce221ec16089c701be202c25081888167026c13d80b306b20d1c16b824f08ae1fac4d889b7135e312465e891b1872343c90c90c51b321214319824f06d23cd415f825b2146083a059c79d0fd226c44db89af189231e4475891b176a30e468781a313e62b4c5678ad121023cd448584891a2e028c6f28275057e09f411b8f97113224dc1d980b30aba270c24f8283089212fc1c441a38fd2068c4d8427b8136023413d8359049e03a4847836481d31b2c2b58737055a140c0e683a905ca03a213dc08d0d9615ac62f8c4918f2068c4f98ad3159e1fa484089af1872343c0518f3502fe09ec0de814915b20ab40e683a90cc1068e01889fb15f208fc57140e98292198204dc397011a05341b981a301360b340c9818b19ae06440188489122e25ec6ff81a50e6e131407487370cf606d40a68191072e0dcc0c4919f088a166c3599199136a0fa420a430d87521e2204dc08d0346026c183c339049e1fac4d78b7304b614e41b1429580ee2c1a04dc08d029a1f9c0d1809b13e62b4419d8ab4813705343f389b100622c1c04d830683470e5c1b98579052a004c17180bd06be1d640c28e2d147a068c210841b08ee4e0432c864f08e2149c1e282c4852b0e5c1b98565073e564414a8759072204b204dc397029a0dcc3ce809b0e6e131418b80e98b5e518c18685970752326c07443178fd226c44db89af006222c448d8c3915ee2ae45508c97091205840238494860f26c44db803116d50ab639b80b080bf17c43f4805f1c5d0a062f88d8f0ced00b64d78c39136e2ed406f802d04ff056454d423f8fd226bc6878c39014626c463c8089197a076c6a186ef02fd081e62485f11b5a19da068c1251ec61c2438385090a6e09b41ca83c301a107460928281071a0e54183898c802b1cdc33d8821002a20920b6c2eb09c9054e3f389b7135e2ed461c815881972bb40ac8ab6802b44741f0876303e2005410b80cb1ffe0c1c1e183a2811b00140468021055903ce92a829a81874d240ea809d270201cc0e880c301e503962d5856b020254b424c92ad03a6013c217854d1e6e3f340b640bf812a))))) (q (q (q (ReplayFast.packedGroup 6 0xbc41304089a4c62754729876b09121b14115819e80ff19ec12f846f2082289c3868f7f0d6613241af85cd027e3d8c0974047802a079a01fc2ed147100d61f59250804f2ab403c8aee804b08ac4d889af0ba23ccc5b9876d08ba0d32008cb5708ca1faa001c01500060cfc1ac83691a82096c3f389af16e600941ba822f00220d8a012c01500060cfc1ac8d410fce096c1b4824f05da0d8c25894b88007405400140078fca26bc0b08c391e6a047a001c003017e0a145708c3f002a43fc65c81a90fce26bc6878b73187226dc5da89f30c62392456681db1ec20afc15082fd006a043c15b4005871a3a62001c04706ea001434380bf0fce26c44db89af18f232f44828bb518722dcc8b380030296342c044802503ee08440b689211c920a3429989cb1e6601fc00383df134a2bb45b887d30faa009c05d8ae6804f0fe408584771ebe0e840558267007d001e003802504220a3413888810436229c10788fb156e08340b980df021e33cc056889d07e50096012802719e627da0b6c003008e02fc04487630eca1f9c4d88c791a16052c8b389af16e6083c108845f02da0fe45448d7112ce2bb456182eb07be3cca0b6caf5159604445144147857e0b5419e407f80fe18ac0a391a281ab4d242d580d4811325743f34003817e1f9c4d78b73008e0dd409e80031596287c57a8a2905d6174408881412971000e05f87e7135e30e44db8bb5136232f463c8047000a1a1c001876b187e20841f0862502da0bac60e81870ba202220c3c373072e06ec69a805e82db1dac00189b7176a26c465e8c7906ea1a1c0b68089055626bc61c876b104206a44db8bb5030e08843e682f1192e39242564187935e30e43b58821035226c463c9167136e2ed44ce8081041e1cac64b83250cad02063b58821035223ec1f882b92ae20202044d167157a27bc04484411c9205ca0b6c9af18721dac41081a90c4a0f8468789b7176a04c41b9839702da06ec69a8a0f161e2aaca178c971c920d3c6f2417384360844453828d16ae19d41a5820d063505b64d78c390ed620840d4862507c226dc5da8373072e06ec69a8b0f285e0ae408f4143a2ce1104044820e808f050c142804715c1050e05f87e7136226bc65e803116e62f9c55c8e7d15c6004611594b90ba2004454240bf802a2b6c6a087e7158a26bc5b980bf155a05b457741238af2131400940bf802a2b6c6a087e7017e26c45098123163e081c09e8b49047e2bba091c01515b635043f389af1a1e26c40028ac5142604c46028aef05d652e4799812302e504c609e8373072e28f40c28e2c821318cc1f5882481bf086c10888a7041a14ac16f40c3845a3d841a6810908bd02fe5808323158902ee2f890db0a65011e1328015159a2b6c8f78ace802b099400a8285008e067c01081a509c2268c46d809d031205b40da409d8042069404184ed0321011e00a8285008e08bc03bc0210339011e00a8285004204f40238077013a10dc57392f5153d027658e92f5155501de09e807701061fac4d889b7135e26e44d18bb51a1e0bc417589f7011b2b9c57281e3156d020e0ea856b0b721264a208ceb005e18f42488f31216501de0108a0f15da017c17594410fd6189424882a90a7d011e00a8285004204f4046879d029a017c02386710fd626c44db89af1162246c5da8d0f181e268c4d382eb0c562a7c5728ab700cf122400b4047811a005414280471cfa16bc426806719d602742788c8b03aa00840a6805f0ce23cc420f83ab1ece01ccab9836f106e19242cb80cf190a0c6202fca0f15da2c3c56183450fd500e64e58aaa806f1d641114015802a335c0c581b10326017c1ba8083011a18a403b818d0be200dc0c884891b3238f44a3894b089224145da85c7099209047cb81a5007219ec39b81970f121c1a01bc193031a17c466b862903161b2c05d818901be36b401b8939055a240c0e685c9027e030a05dc6cb0ad6335c0c584992882075405d83f7036e030c0d2808f001a024c33887c1005e02fa061c3f70d961cdc7b181c50d6a11b4231851e8177510424c85b90d9615ac66b8629055a10bc0d2808f001a050c2a686710eb200bc25e8187088a02ec4e9882907c202fe1d28251033e0bac14b40bb832606342f88c4918f2268c2c2830f101502ce625882080ef005402f808d029a06440238189036a016e34d819e808f053405f805100ed00de0c989df127226140d881a5011e00343388dfb1a961bac1db83b905de016a016c42719510056041808d002a287c5708acb006e2c5c01687ea806f0ce42b586cb029a2c942f88c611b1e1fac2228ab3135e057ca208d0f08d500b61a28af4802f005c023822905621b1200ac05f0106023400a835903b200dc568401580be020c3ce80b3020e00b43f389b1135e343c00a8c9f13fe081c5844015811a1f9c4d78d0f187226dc5da805106ea01dc09683f7039a1cdc00a8203017636e203bc1cd013a0b2c061402d810602cc083805f00ee00b408e81070fd21e740f48ae705c22c241a28abc80ef020c059805f011a0dd43f489b7135e2ed461c8d0f00ee04b67f681590b4101de33d87370f12005403b81f10e0e18949a484e3025902fe2d781d5013a01449c080c31cc21d341728439002502ee1fb81cd0ad24e04274402d8fd226e465789eb136e22c44d8808d0f3a00b403b8737017e) (ReplayFast.packedGroup 6 0xc1c00e8b0700622d243f38a1f15962bd4012c2f3004900c600e8b07143e00c45658af505e61fac1b889cb068a1d8c5a1803b162d0076022801d006a1f9c4d780a518720f9c1314035808a00740188185006a1f9c4d889af189231e461c8b73199e025c0848b5b06222bbc29c8ac4806b0b2400295110fce26dc4d78bb51872544c5b284011a0a2bb200ec04500621a1c3ce801d006e1f9c4d889af189231e461c8b73199e00d494580970be252d474689f90afe0ecc286869d0ef602a201bc00300621f9c4d78c39030a4a2c3b1803700de0f4c07b8619060203bc2cd846907b652f435187dc806f000c036847108d200dc1ed86a9297a16246e7406d80061d6411e806d07fe166c2cc816b269101b60018759047a1acc10a93491bf100760018031008a1f9c4d889af18f230e45b98185016a021404b82ab296a2d6c056867b003a1cdc037806d0102222c1c293470fba0e341ed401d800619ec3ac8089003a222ca5d84730a361484383830d043d0226001867b070a02243ee807305d20f6c10a84c3071a17b42a340ad9216042402f80ad037a1df40bf408580060e5c00280bf0eb2021400e888b042619fc1ed84711ffe2f949d182e5054e097405d856500260ea498740bb911a167c32d408580060dcc1cb80bf01761d64042859b07fe0312042c00308e211a43548084818b000c1cb83730d66166c134808b0ad20f1411d40bf80060e5c1b981d307a603dc0ca859b0602104a05dc0030eb23ca420287d90cfe0ffc090859b0d462f92002c003072e0dcc33d8fd7098a0f5c2498004816b01143f389af16e630e44d88c790062125c0a680e90ad6025c15594b512162d6c05687630b2a008c388875905c639fc0e9839d2b2208e42b740ad90462d941a481bd15d902a61d981f70d3a095422640a593ee02945774097a0865732044c0710cf641041c39346810352ec0628472808b005401887e71362312463c808915f2242c0408479008a27e2040c7e7135e30e40448d0f15f2028c4d88c791892420448589b7176a26744fd8097160230fc023817f041e31a40404097935e30e44db8bb513f62ae40ac8aff01d22bdc1a28ae2811326bc61c8c971a1e26dc5da891b1162022493180b5029a2c02044c00306e60b241cb8af72b0e12240b08aa101122c043b58c3f1d7e091c36240898f3a005c55c408587b6022ca5e40478ed63082018c031049e0a2c334931b06c500c60188b3b15fa2bac17983e729722b02018c031160e2bd4019c669263500c601986690fce26c44db89af196a312463c88eb176a30e467a815114e2070c02381090caa0ed4a5a880900622b9a023cae315f2155c23f40338006011c3f389b1135e32d46878cf5006609dc571831d0c5238ac550404780060dcc1cb9587030a19a43f389b1136e26bc4dc8cb518f223ac04b8bb5187232bc67a815114e2070c042804701323f5c03f81090caa0a841da88a9101205ec0b881771e962a7c572848906aa1b0c14981e122750216001958704ee2b8c55094e5010a16ac08085970382033c8ff40859a1e2dcc57b864309b61224443881f027613f203fc0030b5602a2024c01513f205e44ef400f8be2277c65b80d3001d011e3f389b1196a19a463c8151135e39fc4038b79076a0b44227823303ed00fe74987250bda29a2018c1711e950056185800384ca000c00a81990316067c1758031034a0c840da40318006011c018819f07f204f4024818b0326005433d8b710faa010c01f818d0be201fc0ea808909220b9c042841f02ba0f0c9c090410a4902263c88966810b16e40ea813d09220b9c221865f264602f428e842c80ff063417581891b5a043449c8b731a1e0abc6a5403f8062011c1fc800316e21f54021818b033e0bac0248015269200fa021c3c11f2900fe5b887d3011234d44a7824511c602b40424031808e04f40018049002a06640c58193059a00c41d8897b007e128c0d286710582492c7df80cf138223340c8880b17f617c40fd8d31031900fe00182cd00860634001818b05da064c1d88047027a17c40cf803111b600540cc81b1087e27e401f86730cea271c06c82fd036a08ac5d183e307ca117c03f40438006011c0cf8193031600c44a388db07620bb409e8049036200540449349015a06240868043174a095c54283e5045a0e2c45f40ad8e86067c33d81d5036a2e8c1f095730d5e1acc237815c81132dc43e9819f1a6a064424488bf031207542d7808500e21752024c0030092055400a80030332011c0c58089033e064c1c181b48113064c3928669027a06c417680310762251c4bd8e0310f62ea43e78209138e111469788d710160c642f6918d019e083c2ce85ab0b5e0644044845f1d89022692a8188808f000c0c5801519ae011c0448191033206347528633062a12243b581b1032606d40cf82eb0456089c36282bf12f631e40a14089892e000c0c580150332335c023818d0ed606c40c981b5033e0bac115822701c2396c72c867507de01fc4cd89c713aa471c0a1884b028d01fe46e8e53150a06fc36240478006335c00a81eb008e06d403f80030312062c04481911d1e067a044c003031200540f58cd70332062c164926313aa23740a9407f802a000c0cc81b50ed6062c0d881930262498c31489d513a6394c63c8905130e459c6858089032201fc25181a51346)) (q (ReplayFast.packedGroup 6 0xc42017c001200e008e00083530046014400181d5014d008e001802f00d24d2c1e88022800f01d43f289b7176a26bc61c8d0f012e246c79a80a30802428400340a396223c0c3bf80a30225025e03a8b0115c62bdc3b58fe6811b112c58b4061936226bc6248d0f21be0182044c35706ce096a042c7891fa101d603a800101030d8c1ae825a80eb000c3ce800100ea401c143811d003e0c7403b407d993e2c2203bc0b70da22c2203ac00300020d4c8038287003e07540288039239210841d593a307c201d42b484168073000c18e82e305ca01b40a4803929ba087a036c39f0add018e3658f5a80c3000c18e81d5068e04cc0678424804f009c5a4404d8006222c35686b3047a1b6c9a4859b0b26022c134832b065a139c026405f80060dac2d7840c809b16a411d403f802a1f9c4d88c4918fa05e42c3403980060dac0eb81d505c60b941f6841d002606e41d48133043e03c49c84035986e3bf2019cb25009a3a7a012c4dd0005008e001934900c601ca00ec2e30045003e10284a880030004007824f06ae01b41b140118fd626c44d780611e65003e007801d0002093c19f8369027a00dc16b807706c500060128011001e007409e803300021fac4d889af1372312463c8d0f195e27ac9998035007e17c4757857f100a1114388815d1de6017a000c003006600943438011001e007409e849700fa02045b8867b0faa1fa44d88c4918f22414667803923ee02142f88e2f088227e4a5a88050afe033c1d582110e22000419a8f7d099214cc1bf93a4810b1fa44d78b7315ce3d941798a090d762d5a01ccaf900721cb423c408180fa00740078011006604f404087e7029626c46248c7923ee10cc2f8838f296a3abc1088aab15da0bcc05c85328103004400e813d15f22bfc2f88db080fb003c0198b01155a2bbc036c10d0fd64c6c4d7806196e6343c157403380060074008800f027a0dac0ea803700661f9c4d88c4918f200d4667803f0be238bc4fc80cf0756324201fcb0900ee2b9a01ac00f0fce26c463c8c490022007409e8af9007217c43968e7e8067000c00e800f006e07541b58011027a2c7c58887e9136226bc6248d0f13be033c6f28103029d0096012800f0022007409e8033006a1f9c4d889b7135e32d45da8d0f19ea00fc2f88e931a262bac58684490b9d00fe57382f30b7d00ce59a8b01163e2bbc58885f11de90096008801d027a00dc044814b006a1f9c4d889b7135e32d45b98d0f19ea31e48fb80250be23a4c5548aeb00da0b6408686ba804b2c6c0408aa480230094007801d007e1f9c4d78b73006601f400180550fce26e465789eb136231e48fb813d029626bc5b989b7176a01841798a81002202145b8815d093605a41e9861901ee07dc1078d650602030c20280ab058502163f389af1a1e272c50c401180222a8a030c003027a121c0528b710fa60574030407d8fce26bc5b98d0f00aa2b8c550808529ca01f2019c055006500fe001801d004a00fc007801f027a1f9c4db89af176a2dcc0198567011a26bc6878b731946029404b86f51c5502964d88c7913ee2bb49a187651f0619c41da847a811b12ec54f403f800611bc5b886db0fa64d2469a403396022bbc556808d1589009600e802500aa003c01f87e7136231e401a91f7027a052c65a8cf5135e343c4db803301022bac7608b0c81032ed44ce87251d2614b4aa585f701e607da02ac0030b5e03d41b581d527d500fe59a8b0115de2c441798054804b000c00e800f0fce02244d88c79006a47dc09e801f196a33d44d78d0f130e00cc0128b7106f2416404083b516ae0bcc1be8aed24aa02ba012c5ab136232d43e9803f15d600945604033955200cc54f4035801e007409e814b0fce26c465a8cf518f22bf487186691d26201c2fb80348113003c59a8b0100662bba040c97f0fcd01de179801080cf4d1c3568515010100be001846f01ea16cc8e5859d01de08f401783008077284c0f28b1e807327ec5808af908820122007c00f003a093c1b182f300ed005e2448c05002d00de00f8002801f0074010879d027a019c007805f0fd619c44db89af010a22c448d8bb51a1e00ec0d08039263600dc55b4017a4aa005a01cc4d1153d003e00e8067001e008409e814d0fd626c44db89af189231e45da8b731a1e333c0448039012e19c44d182f305f20bec607925515ce2adc2f885812606037414d83330522274201cca9f05e600e204bcaed1586023617984e4811326c46248ccf0119019e001801d00420c74041805f0fd619c44d889b7135e26e46248bb5199e022201bd25500cd003e3f5801d004200dc82c813d136226dc4d789b9196a31240368bb519ea02246a5808d05e62a7c5738ab722d6003a046c9af1a1e2b8c0e78afe8113343c00e8021027a020c02f8d4b010a0bcc17d808c810b2b8c03d8af680db2bf49948aea808b000c4268f19026a0f4412482a30ad6387c02283fb1e62124424794e701fd0116001884d1e3204d41e88249053e107c2b58593098e192c3d6883680774c6c57240378006005400e802120b2026409e87e71cfe26c44d785ed0bea17dc65a8c7916e633d44038035076608444528037109a0c740c18b7917da11142c9810b264e2f4a01bc3771e6500d600a8afd02a212a2018c0030e6e19ec29b870707b61f741c2821311161abc36594ba803b) (ReplayFast.packedGroup 6 0x10c7af80e0813302640008029027a00ec01b80af07f200e47af804301c20b9c02b808b1aba006a04cc029004201b604c8007000200a480387e7136231e44038cb519ea26dc458813d1cfe17dc2fa837500da00545608aeb045635ba050c591291e033a034c00700020dd403481dd164900a60148007200e1fac4db8bb5096e01b63f589b1196a33d463c9059013200041ba8e7f246205442af817d002900a603680070052114c0008375200e0f343f389b1135e32d45b98d0f19ea009c03c9255159617441158141086901b601487e51362312463c80610776420465a8cf500020dd40368acb167654948b580a1002a201a036c02900c21f940008039006e26bc61c81070bda048c1c28f5f1e720f841ea88230ec62f6a030c00106e600ec01b8185020603dc66280f880530184036800700020dd43f28029136e26bc5528b2516363dd45da8c391a1e33f45388079044901b6000800f801e0e1401b803900da074200bc00715962acc00b8b1680c3001c0009007007200dc01d81851fa602fc3c48013016239fc38882bd01de022c07b806101c23314021870b0a8250f2058c001007200ec0c28fd3017e004c3c480cd0bda03940a280b1022a3a5c39e80ea817f00dc05f83f709a90336000803b1fa600dc0038373024a003c0e880e70199041e1dd87e5136231e46249081196a33d40008375100a36d4118807680531f944d88c790be200a4402403987ea09b406740298be200041ba87e51b6a344c4d8828f0052143401c408d8c52086201ac409080e023401a8072820700ec1b987dc81f31a0c1d3400381f2000a080c553000503fe445800281fb108c00140f781fa000a07ac543000503ae075800281e70f5c00140f18576000a073cb97000503860e5800281bf3b4400140dd8606000a06cc31d000500f601e800281a71b6c00140cf8ae6000a063c30100050316063800280d701ac00140c38252000a05fc1c7000502ee09b8002816f0b3c00140b587fe000a057cc710005022e0458002815b0f6c00140ab9e32000a054ceeb0005029e3aa8002814b526c0014015802a12a2051ce950005025e0f78002811b3adc0014087a746000a040d211000501de00a843c80eb1a5c00140719fae000a030c9e1000501761e9800280af03dc001405196ce000a023c32f000500fe19a800280770bfc0014037877e000a01ac215000500ce1b58002803f061400f402f80060bfc33d823529361b8a00fc003001e0e1476840098292000c17f8125001e0e140048123070e0b1a007c003024a09bc79c8683078e1cec2a540078006000409b8007067200dc0078081020d001e001836b00020bfc1df80070662033ca268071065e015c10e80e72b6e007c01781d50fca26c44d78c491872277c5928433000601bc00083bf05fe0cbc82092cb0ac64ee43b18ee8805f000c1b5800105fe0efc0038331043a039ca26838503aa0e642bc841106be111c009401f8006001c1b58001289a0bfc1df8331043a039c23380cf2b6e04743ce874b006e003c0ea85691cc20b6c26f852700ee17b459282871c5d003e001800700020efc17f836b289a0cc410e8071065e015c1c281850fb9001e00180012b6e001c011800f06d2096c145833f068e0ce40178081003e0d8c3f382d707ba26c44d782792aa232d461c872918d2083c283402f80060004adb80070046003c1a3828b04b6007c3f282d707ba26c44db8cb51892267448d8e2305ae0cfc1a3872906d200bcaa884b2805f1c9c2ac82430ae1008e001836b077e04f463883f90ae6331408d8337083203c40e484b8801f000c00380012b6e047400f800f007600cc00a8a03157a2c9458d802f0335003e00a80030002001cadb8375007e1f944d88cb5189231e4011800f166a110401a8db5100a298421e4035802a000c00095b7000e00fc2fd800f15d6007c3f289af18722cec59a8c69136231e42208ac106ba2c3465a802316e626dc5da899d06ea00d49188047095100d6396834116da0fbca87400f8006001c000801f2b6e00fc3f289b1196a008c007808c804700d4509400f804617ec00740239db2008a007c015189232d4043845500020dd4028872524624354007820a80a331240438ac50c022bbc22a8cb5045619a46158c3317f2120c21d403f94062c9458d802f163e2b9c3f38e930e4a26c44db89af196a31e4475899d18722dcc403801518d20172011c601004500e66248c79009100ce2f8800106ea1f9476c8d131362282c5868451189231e4024872d1d19008e63e8e7f051e00041ba872f08aa00fa003c0070102000c00080070f3a56dc1df811d006e01440eb802f016e00e2003c00300020dac1df8137000e0ce401b80510fd2075c0308038800f000c00081372b6e0dac1df803700a21fac4d889af189230e40ea81d7083a0f8401c9173006500060009007000202040018075000e04f400083530046007c01785f103aa025c6898db5088a0eac19481f504d5025e0008023005e001c08e813d0be21e74689802903c901d60008081000e04f40008075005e17c404b86011db2256a04bc00100ea001c017813d004204e423c40758006007c02a4007800e401c0004069957a0d9c552402fa2ca2af2003c00300ea007c0008081050e0a9408e802f000e1f941ae89b1135e2b9c4fb8aef15ca31e461c92ed02c2))) (q (q (ReplayFast.packedGroup 6 0x62402c810d0012036c3ac80250c4a001c12582c4803f009c00f800a801b0004013800b19ae007c0064029801600d4013c00109e600040138763001606d41668cd701d206440cf848904563a445b24027804e002c0c28030804f002c39b867b06e6061403880f308d20e3406993468033004400b85fb0036086c45e8019022d006e00880170bf217ec10740198c6618c415f400b8002335c0058019036a006c3148027034a00340148189033e3be47718e2a805300040da80370066075420e819f07c224ec77c402780020044314818d0be205547218191033e009c0c482dd1c55009e01c856b006e00ec0198fbd28820b6c02085510a9204047cc806f00d5006e000801102aa002c00c81b506ea19a466b80d90312067c0c2822b0d36064400d81a5011e003477c8e5b12f6260c17a8cb5130e238c8b586ed080610d41f7802a803715ac01d80e51fa64d2430c80bf05ca021200cc0010022005c00581550cd2335c1668019031a17c40da862903660964257887b12da1dfc3c0895522d63acc0d785c88033000416681550cd2335c06c8189036a067c0d983e706b64432007c9d91041002e0008011002e05543348cd70032063400d800f034a023c006819f036a3be44bd8bb5196a261c5fc89d713e23f8c37586ed03fe113c128800b019e24a41f08e6b1051006e00081550cd2335c166819f03660f9c0da822b1e66396c723897b001a0d4c1ad86c301fa06242448499032100660008cd701b2062400c800f034a023c00681b5033e08ac77c897b1306261c4718065086a09441f080ce8033000406c8189072e335c166819f036600640d2801b0e92275446e84e50369006e00081a50312043431292ad09f6064200cc001030a06cc0cf80d903120e5c1b981550cd201c403f84f90321005e00081b0802300040c9400983a6026a003c67d00c500060008011027a0024003803b006e02bc1fc80cf009e009c08d8019002e03ec063803f014600a40258f3f012a024405e841f106e006c03987eb0c4a1944327864b085626bc11d92e502ad00a6000801107f2033c013811b006e00e418240198012000400883f9019e009c08d80af006e04f46ae841f0302006400d80ef0116028c9a4927f00e5009e000801107f2033c05780370012001c01d8021004e03ec063803f01463cfc0258837012a0b8c7308651017a1d649bf40278022008400083f9019e02bc09e8009004e06040d587590032006c06e80d704e6022c0514027806e00ec20f8e6105ca3da4025803f00ae3ffa008c00700220d5c19c836906c602243f589b7135e2ed461c8b73004e0ef407683ef04b608ac644839303f21b12013c00700220d5c04487eb135e343c4db8bb506c60ce40048001070201e400f40118022005e003900680231f9c4d78c390012001c000803b002e00440138b5923a20f843128185006e18a4028815b005200941c284cf02c500a61cb8028804f004400b87e7136e2ed44ce89b1130e31e40008375143e4cb45a18b4910b639fc403828900ca3fac610817d1c0a14040934011802e1f9c4d78d0f136e2ed40048007000200ec0138a1f15662bd45a481851a02043403480110b4a49ac92a87cd05ea0bdc245838b01921dbc36040278002002401d81851a0201a400b87e7135e343c0038027029626c463c8c4906ea00bc0308ccf13f23a34147804880d30e1411a80a480c31f9c4d78c39163e280c5738f790c8e30fc63483ef05422af45738007154a1f9c4d78b73136e2ed4a588c891ec21b1433982df020a1aea014c373020638b433e82c4802f1f9c4dc8caf135e343c5b98007002e00a44f5806115962d0c57a822b013e0f2a030c7e7002e001c4dc8caf005227ac4d78c39136e2ed44d8800106ea032c0308671111e038c84d4061935e343c5b98ac3045638ac2e8881f0869005e00b80010f3a002400f80070fce26e465789eb136231e4624800106ea17c44fc81e51cfe15fc626850d00ed005e00480010f3a1f9c4d78d0f136e2ed448d88b100c201a401a814d002e26bc6878c39136e2ed40008375025900d61b98185020603c405a80350b3501863f38009000226bc687837500c22c94068812b00f90186004802f800206140174029935e30e44db8bb5000e00041ba8ab304fe2aaa004c02900c21f944d8807b067e00241458987000200ec01b83f9074209441b08007000202bc07d83f9006e00ec058836480f7001c01483570012008404487eb135e343c1b18365027a0da492a83ca801300a403d800901d501ee01480e08013000401480370672001c1ab800906c6022404c400980760494189800880c303dc000803700520a2c003803b0cd201841fc83630112039c03d836505ae010c7af80d480c300a407b8061011a0ce207bc02900c204f4070c28b077a0382073c029000e0d5c1b4810d0fd600444db89af05ea04ec17b8bb51a1e4954347406181ce00a403083d906ca001c1ab836906c6022412d810d0456318c1b887eb21d60bd417b8779135e0e2c687925481d7001c1ab833904b60e045da89b71c65039e0148061027a0ce41cd828b01c3001c12d8089184608ac1b1406180520d8c003808900c2008419c835701331f9c4d78d0f00f10186010806080b30fdc02c406d81f6033c662803e805301b401480990002001c01d80cd806e02bc1fc80fb0163) (ReplayFast.packedGroup 5 0x3c77c897b176a394c63c89d713362d6463491c70e2e1e8c7578f830862006c16840058006000400581eb19ae06d40ae80b7033e08ac0c28149000a0634053800d070a00e4091400b8002001c0088cd70ed6004c0cf800b034a19c40da8ef9079e003a005c00300020044003819f0026335c3b581eb002a06342f881b50c524a2c059800f099a274c396872b0cea24140054015800619ec23785ab009a034c820934900ae1672009c0030002001c0088cd70ed607ac164818d002a004c0d28671033e00740da8ef912f62ed47298c7913ae266c220880518d2471c00c401d8022001c338876b19424282009c003000207ac164818d0026335a00ac003002200040f582c9031a335c2518013836a067c0c2822b001a01a406f400d8002001c0088017033e1dac16681b321420f9c4ea89d311ba25247298c7906a21464088852e8017001c00b876b0b9205bc00a837b08ea0dfc33992fa800f000c0008198800700040018021000e06d40cf800d001606cc05d8037015e0fe4067824501f6031c0518f3f003a09ca005c001036a000c0cf8021034a268c04e88db00150036000805f029a062434d8190801713940c44007802200040018021034a19c4047813d033e001c0c685f102ce020c0c481b5021a08ac1ad8009007600dc05783f900d90026000819f059a06cc8268e40800f0004001819f02aa00840d28671011e213406c8189036a013c34d81910b5615ac12480ab008a046409a844508c2021c14c82a3175202b404b8047014206ca001c0010012335c00181a509ae0044000800919ae18a400181a50ce2002c0da800d031a17c4003803b0d0e125c0cf822b00261d2c3a68081031238ac4a3894b1892241442f8bf9176a15fc0ba802d063d004e008800119ae0024001800b033e15ac3658629001a06342f881650a06024c17180130aa2153ca20815f031211145ce8e2a8007001c01b800d0076002c33d87370072000c3c48787017e07343db8f9f05b6018c3318033031d000e01c87370cf600dc01d870703e203d414e816506be103c205856509c6000a003c001001a0b340048cd70c52001c0d980c0800f0044000800919ae18a4005800d031a17c433d8737000e064464f8489128e38f448284450b8e034c07f84c9268d001e000800b00121cdc33d8cd70c520b34365900d000e02dc0cf81b3010e01cc05683e7018602041a991210311003600080090016335c00681a5029a135a006c00b000219ec39b8ec9032206d402f805b031100260008029004e002c66b81b5001a007c0d280010ce2067c1158009032212246379123068643aa004c001033e00dc01d86cb046e)) (q (ReplayFast.packedGroup 3 0x390433a867311b6237c4708c4901722674460857f05fa4954602831f08be014c118850505aa1e9a006cb7100660754062800d00ba021c23683270a2e41040ef400d800607d4054400b8002067c0da822b000a05543348b710faa002c006818906b604340668008801b001c00180010022001409e81550cd2002c0c685f116e21c9401180330366096470189c103f6202c1d580a8801700040cf81b50456002c02a8244801700045b887d50fa6067c2d581fd015600f4039818906b6043400483f9008500160008007000a002c0c88c8719ad001600080030022001c00b800b0322335c3b580050946069433881b5033e) (q (ReplayFast.packedGroup 2 0x19c41908e5d036625ec1fc80cf130e1632004c003000200140cf81b5001619ec004819102ba1a6c05b8189006601d45b8805f03aa1f5406280810e82019a004c00100061a1c0da813d092e00540c68b710faa00340c48009006e0fe401c804303d9002600880170002001c0cf810d06b617c411582cd0012) (ReplayFast.packedGroup 0 0x440008003001206942518005036a001c000819f0eca))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462036 : (runProg 6 (evenMask 217) (s2462036,get4 s2462036 0) p2462036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h32 h41 h43 h44 h51 h52 h58 h59 h61 h64 h84 h91 h96 h107 h112 h115 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462036 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3158,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z854,Z3916,Z854,Z854⟩,Z1576,(R Z2353 u48 48)⟩,⟨⟨(R u7 Z297 7),Z3417,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1065 6),Z3998,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u43 Z1748 43),(R u121 Z2531 121)⟩,⟨⟨Z473,Z3613,Z473,Z473⟩,⟨(R u121 Z1251 121),Z4086,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1914 6),Z2739⟩,⟨⟨(R u70 Z661 70),Z3791,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1439,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u51 Z2824 51)⟩⟩,⟨⟨⟨Z35,(R (R (R Z3232 u59 59) u61 61) u64 64),Z35,Z35⟩,⟨Z898,Z3938,Z898,Z898⟩,(R (R u96 Z1638 96) u128 128),Z2374⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3472,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4018,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1822 u52 52),Z2573⟩,⟨⟨Z530,Z3661,Z530,Z530⟩,⟨Z1296,Z4120,Z1296,Z1296⟩,(R u70 Z1949 70),Z2761⟩,⟨⟨(R u7 Z700 7),Z3833,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z2869⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z962,Z3956,Z962,Z962⟩,(R u65 Z1684 65),Z2422⟩,⟨⟨(R u65 Z403 65),Z3534,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1142 71),(R Z4041 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1848,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z586,Z3713,Z586,Z586⟩,⟨Z1333,Z4160,Z1333,Z1333⟩,(R u71 Z1988 71),Z2785⟩,⟨⟨Z739,Z3873,Z739,Z739⟩,(R u96 Z1509 96),Z2276,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3373,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z3978,Z1034,Z1034⟩,Z1721,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z440,Z3578,Z440,Z440⟩,⟨Z1193,Z4062,Z1193,Z1193⟩,Z1880,Z2704⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,Z1389,Z2040,Z2805⟩,⟨⟨(R u1 Z806 1),Z3898,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,Z2320,(R (R (R Z3050 u91 91) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3922,Z863,Z863⟩,(R u96 Z1616 96),(R u112 Z2359 112)⟩,⟨⟨(R u71 Z303 71),Z3432,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z4006,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u51 (R u43 Z1754 43) 51),Z2547⟩,⟨⟨Z480,Z3632,Z480,Z480⟩,⟨(R Z1263 u91 91),Z4102,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1921 6),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3805,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1453 u61 61),Z2152,Z2836⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u51 Z905 51),Z3942,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1647 1),(R u43 Z2394 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3501,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4025,Z1110,Z1110⟩,Z1828,Z2583⟩,⟨⟨(R Z551 u44 44),Z3670,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1303,Z4135,Z1303,Z1303⟩,Z1958,Z2766⟩,⟨⟨(R u7 Z706 7),Z3840,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),(R (R u43 (R Z2196 u41 41) 43) u59 59),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨Z162,Z3327,Z162,Z162⟩,⟨(R Z974 u52 52),Z3962,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1695,(R u112 Z2463 112)⟩,⟨⟨(R u65 Z411 65),Z3550,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1152 71),(R Z4046 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1852,Z2684⟩,⟨⟨Z596,Z3719,Z596,Z596⟩,⟨(R Z1344 u59 59),Z4164,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1999 71),Z2790⟩,⟨⟨(R u96 Z771 96),Z3877,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1513,(R (R Z2299 u41 41) u61 61),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3380,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,(R Z3982 u84 84),Z1041,Z1041⟩,Z1727,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z451,Z3589,Z451,Z451⟩,⟨Z1216,(R Z4068 u91 91),Z1216,Z1216⟩,Z1886,Z2719⟩,⟨⟨Z633,Z3757,Z633,Z633⟩,(R Z1400 u32 32),(R u112 Z2051 112),Z2810⟩,⟨⟨(R u65 Z821 65),Z3902,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,(R Z2327 u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3930,Z878,Z878⟩,(R u96 Z1624 96),Z2363⟩,⟨⟨(R u71 Z311 71),Z3439,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1079,Z4010,Z1079,Z1079⟩,(R (R Z1796 u107 107) u115 115),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u43 Z493 43),Z3639,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨Z1277,Z4109,Z1277,Z1277⟩,Z1926,Z2753⟩,⟨⟨(R u70 Z677 70),Z3818,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2161,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3258 u125 125) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,(R Z3946 u84 84),Z919,Z919⟩,(R u1 Z1659 1),(R u43 Z2399 43)⟩,⟨⟨(R u1 Z376 1),Z3512,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4030,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1837,(R Z2591 u122 122)⟩,⟨⟨Z569,Z3689,Z569,Z569⟩,⟨(R Z1318 u122 122),Z4139,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1968 7),Z2771⟩,⟨⟨(R u71 Z721 71),Z3859,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1488,Z2263,Z2889⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3335,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1004,Z3970,Z1004,Z1004⟩,Z1704,(R u112 Z2470 112)⟩,⟨⟨Z424,Z3566,Z424,Z424⟩,⟨Z1158,Z4051,Z1158,Z1158⟩,Z1863,(R Z2694 u115 115)⟩,⟨⟨(R Z604 u5 5),Z3733,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1348 u59 59),(R u71 Z2004 71),Z2794⟩,⟨⟨(R u112 Z778 112),Z3881,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u96 Z1518 96),Z2304,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3386,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),(R Z3986 u91 91),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z459,Z3598,Z459,Z459⟩,⟨(R u57 Z1226 57),(R Z4074 u91 91),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,(R Z2725 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3778,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1420 96),(R u121 Z2098 121),Z2814⟩,⟨⟨(R u65 Z830 65),(R Z3906 u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1555 u32 32),Z2335,Z3087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z894 u84 84),Z3934,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u96 Z1634 96),(R u112 Z2368 112)⟩,⟨⟨Z315,Z3446,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4014,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3654,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨(R Z1292 u58 58),Z4114,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1941 70),Z2757⟩,⟨⟨(R u7 Z691 7),Z3827,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1465,(R Z2167 u122 122),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3263 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z953,(R Z3950 u91 91),Z953,Z953⟩,(R u65 Z1676 65),(R u112 Z2411 112)⟩,⟨⟨(R Z391 u41 41),Z3519,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1127 7),(R Z4034 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1842,(R u51 Z2607 51)⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,⟨Z1323,Z4151,Z1323,Z1323⟩,(R u7 Z1976 7),Z2781⟩,⟨⟨(R u71 Z729 71),Z3863,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1500,(R u112 Z2267 112),Z2897⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3351,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z3974,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1715,(R u112 Z2479 112)⟩,⟨⟨Z431,Z3572,Z431,Z431⟩,⟨(R Z1184 u32 32),Z4058,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R Z1875 u5 5),(R (R Z2698 u84 84) u115 115)⟩,⟨⟨Z613,Z3742,Z613,Z613⟩,Z1379,Z2023,Z2801⟩,⟨⟨(R u1 Z798 1),Z3885,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1523 96),Z2311,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3408,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),Z3992,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨Z468,Z3606,Z468,Z468⟩,⟨(R u57 Z1234 57),Z4079,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1904 u69 69),Z2732⟩,⟨⟨(R u6 Z650 6),Z3784,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,(R Z2112 u107 107),(R u51 Z2819 51)⟩,⟨⟨Z840,(R Z3910 u91 91),Z840,Z840⟩,(R u96 Z1564 96),Z2346,(R (R Z3100 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3178,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z856,Z3917,Z856,Z856⟩,(R Z1586 u91 91),(R u112 Z2356 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3422,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z4001,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u51 Z1749 51),(R u121 Z2532 121)⟩,⟨⟨Z474,Z3620,Z474,Z474⟩,⟨(R u121 Z1252 121),Z4087,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1915 6),Z2742⟩,⟨⟨(R u70 Z664 70),Z3792,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u61 61),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2830⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3939,Z900,Z900⟩,(R (R u96 Z1639 96) u128 128),Z2380⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3488,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4020,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1823 u44 44) u52 52),Z2577⟩,⟨⟨Z533,Z3663,Z533,Z533⟩,⟨Z1298,Z4121,Z1298,Z1298⟩,(R u70 Z1950 70),Z2762⟩,⟨⟨(R u7 Z701 7),Z3835,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,Z3957,Z963,Z963⟩,Z1687,Z2424⟩,⟨⟨(R u65 Z405 65),Z3545,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),(R Z4043 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1849,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z590,Z3715,Z590,Z590⟩,⟨Z1334,Z4161,Z1334,Z1334⟩,(R u71 Z1991 71),Z2786⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3874,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,(R u96 Z1510 96),Z2278,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3375,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z3979,Z1035,Z1035⟩,Z1722,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z442,Z3579,Z442,Z442⟩,⟨(R u96 Z1198 96),(R Z4063 u91 91),(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1881,Z2706⟩,⟨⟨Z625,Z3750,Z625,Z625⟩,Z1390,(R u112 Z2042 112),Z2806⟩,⟨⟨(R u1 Z808 1),Z3899,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1545,(R Z2323 u125 125),Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3183 u58 58) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3925,Z866,Z866⟩,(R u96 Z1618 96),Z2360⟩,⟨⟨(R u71 Z308 71),Z3433,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z4007,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u51 (R u43 Z1760 43) 51),Z2548⟩,⟨⟨(R u43 Z481 43),Z3633,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1269,Z4104,Z1269,Z1269⟩,(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3806,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1454 u61 61),Z2154,Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3255,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u51 Z907 51),Z3943,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u1 Z1650 1),(R u43 Z2395 43)⟩,⟨⟨Z368,Z3508,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4027,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1831,Z2586⟩,⟨⟨(R Z552 u44 44),Z3675,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1309,Z4136,Z1309,Z1309⟩,(R u7 Z1962 7),Z2767⟩,⟨⟨(R u71 Z714 71),Z3841,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R u112 Z2260 112),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨Z163,Z3328,Z163,Z163⟩,⟨(R Z975 u52 52),Z3965,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1696,(R u112 Z2465 112)⟩,⟨⟨(R u65 Z412 65),Z3560,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1153 71),(R Z4047 u84 84),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1854,Z2685⟩,⟨⟨Z599,Z3721,Z599,Z599⟩,⟨(R Z1345 u59 59),Z4165,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2000 71),Z2791⟩,⟨⟨(R u112 Z772 112),Z3878,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1514,(R (R Z2301 u41 41) u61 61),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3382,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z3983,Z1043,Z1043⟩,Z1730,(R u57 Z2493 57)⟩,⟨⟨Z453,Z3591,Z453,Z453⟩,⟨(R u57 Z1220 57),(R Z4070 u91 91),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1889,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3763,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1413 96),(R u112 Z2054 112),(R u51 Z2811 51)⟩,⟨⟨(R u65 Z824 65),Z3903,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,(R Z2328 u125 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3931,Z880,Z880⟩,(R u96 Z1625 96),Z2365⟩,⟨⟨(R u71 Z312 71),Z3441,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4011,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1797 u107 107) u115 115),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z495,Z3641,Z495,Z495⟩,⟨Z1280,Z4110,Z1280,Z1280⟩,(R u70 Z1935 70),Z2754⟩,⟨⟨(R u70 Z679 70),Z3821,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1459,(R Z2164 u122 122),(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z88,(R (R Z3259 u125 125) u128 128),Z88,Z88⟩,⟨(R (R (R Z948 u84 84) u91 91) u115 115),Z3947,(R (R (R Z948 u84 84) u91 91) u115 115),(R (R (R Z948 u84 84) u91 91) u115 115)⟩,(R Z1661 u41 41),(R u43 Z2401 43)⟩,⟨⟨(R u1 Z379 1),Z3514,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4031,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1838,(R Z2592 u122 122)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,⟨(R Z1319 u122 122),Z4148,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1971 7),Z2776⟩,⟨⟨(R u71 Z723 71),Z3860,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,Z2264,Z2891⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3337,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z3971,Z1013,Z1013⟩,Z1705,(R u112 Z2472 112)⟩,⟨⟨Z425,Z3568,Z425,Z425⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,Z1866,(R (R Z2695 u84 84) u115 115)⟩,⟨⟨Z609,Z3735,Z609,Z609⟩,Z1375,Z2005,Z2796⟩,⟨⟨(R u112 (R u96 Z781 96) 112),Z3882,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,(R u96 Z1519 96),Z2306,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3388,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z3987,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1741,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z460,Z3599,Z460,Z460⟩,⟨(R u57 Z1229 57),(R Z4075 u91 91),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3780,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1425 u84 84) u91 91),(R u121 Z2100 121),Z2815⟩,⟨⟨(R u65 Z832 65),Z3907,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1558 u32 32),Z2336,Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3210 u122 122) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z895 u84 84),Z3935,(R Z895 u84 84),(R Z895 u84 84)⟩,(R (R u96 Z1635 96) u128 128),(R u112 Z2369 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3456,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4015 u84 84),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1803,Z2568⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3656,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R Z1293 u58 58),Z4116,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1944 70),Z2758⟩,⟨⟨(R u7 Z694 7),Z3828,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,(R Z2168 u122 122),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z954,Z3951,Z954,Z954⟩,(R u65 Z1679 65),(R u112 Z2412 112)⟩,⟨⟨(R u65 Z396 65),Z3521,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),(R Z4036 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1844,(R u51 Z2610 51)⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,⟨Z1325,Z4152,Z1325,Z1325⟩,(R u7 Z1977 7),Z2782⟩,⟨⟨(R u71 Z730 71),Z3864,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1502 u32 32),(R u112 Z2268 112),Z2898⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3352,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z3975,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1716,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z433,Z3574,Z433,Z433⟩,⟨(R Z1187 u32 32),Z4059,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R Z1876 u5 5),(R Z2699 u84 84)⟩,⟨⟨Z616,Z3743,Z616,Z616⟩,Z1383,(R Z2033 u48 48),Z2802⟩,⟨⟨(R u1 Z800 1),Z3886,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,Z2313,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3410,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,Z3993,Z1057,Z1057⟩,Z1745,(R u121 Z2519 121)⟩,⟨⟨Z469,Z3608,Z469,Z469⟩,⟨(R u57 Z1235 57),Z4081,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1905,Z2733⟩,⟨⟨(R u6 Z651 6),Z3786,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,Z2117,Z2820⟩,⟨⟨Z845,Z3911,Z845,Z845⟩,(R u96 Z1569 96),Z2348,(R (R Z3101 u122 122) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z3918,Z858,Z858⟩,(R u96 Z1614 96),(R u112 Z2357 112)⟩,⟨⟨(R u71 Z301 71),Z3424,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4002,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u43 Z1751 43),(R Z2537 u115 115)⟩,⟨⟨Z477,Z3623,Z477,Z477⟩,⟨(R u121 Z1260 121),Z4088,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1918 6),Z2745⟩,⟨⟨(R u70 Z667 70),Z3801,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),(R (R Z2142 u41 41) u58 58),Z2834⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 Z902 51),Z3940,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1640,Z2382⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3491,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4021,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1824 u44 44) u52 52),Z2579⟩,⟨⟨Z535,Z3665,Z535,Z535⟩,⟨Z1300,Z4122,Z1300,Z1300⟩,(R u70 Z1951 70),Z2764⟩,⟨⟨(R u7 Z703 7),Z3837,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z141,Z3323,Z141,Z141⟩,⟨Z965,Z3958,Z965,Z965⟩,Z1693,(R Z2434 u107 107)⟩,⟨⟨(R u65 Z408 65),Z3546,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1146 71),(R Z4044 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1850,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z592,Z3716,Z592,Z592⟩,⟨Z1336,Z4162,Z1336,Z1336⟩,(R u71 Z1993 71),Z2787⟩,⟨⟨(R u96 Z768 96),Z3875,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1511 96),Z2280,Z2908⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3376,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z3980,Z1037,Z1037⟩,Z1724,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z443,Z3582,Z443,Z443⟩,⟨(R u96 Z1204 96),(R Z4065 u91 91),(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1883,Z2707⟩,⟨⟨(R Z627 u69 69),Z3753,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R u112 Z2045 112),(R u51 Z2807 51)⟩,⟨⟨(R u1 Z809 1),Z3900,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1546,(R Z2325 u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3184 u58 58) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3926,Z868,Z868⟩,(R u96 Z1619 96),Z2361⟩,⟨⟨(R u71 Z309 71),Z3434,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z4008,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u51 (R u43 Z1763 43) 51),Z2551⟩,⟨⟨(R u43 Z484 43),Z3635,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1274,Z4106,Z1274,Z1274⟩,(R u6 Z1924 6),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z674 70),Z3816,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1455,Z2156,Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3256,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u51 Z913 51),Z3944,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨(R u1 Z370 1),Z3509,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4028,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1833,(R Z2588 u122 122)⟩,⟨⟨(R Z553 u44 44),Z3680,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1312,Z4137,Z1312,Z1312⟩,(R u7 Z1965 7),Z2768⟩,⟨⟨(R u71 Z717 71),Z3854,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1486,(R u112 Z2261 112),Z2886⟩⟩,⟨⟨⟨Z164,Z3331,Z164,Z164⟩,⟨(R Z976 u52 52),Z3966,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1698,(R u112 Z2466 112)⟩,⟨⟨Z417,Z3563,Z417,Z417⟩,⟨(R u71 Z1155 71),(R Z4048 u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1857,Z2687⟩,⟨⟨(R Z601 u5 5),Z3722,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1346 u59 59),Z4166,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2002 71),Z2792⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3879,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,Z1516,(R (R Z2302 u41 41) u61 61),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3384,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z3984,Z1045,Z1045⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨Z454,Z3593,Z454,Z454⟩,⟨(R u57 Z1223 57),(R Z4072 u91 91),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3775,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1414 96),Z2060,(R u51 Z2812 51)⟩,⟨⟨(R u65 Z826 65),Z3904,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1552,Z2329,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z3932,Z889,Z889⟩,(R u96 Z1627 96),(R u112 Z2366 112)⟩,⟨⟨(R u71 Z313 71),Z3443,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4012,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1798 u107 107) u115 115),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R Z522 u107 107),Z3652,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1286,Z4111,Z1286,Z1286⟩,(R u70 Z1938 70),Z2755⟩,⟨⟨Z682,Z3823,Z682,Z682⟩,Z1460,Z2165,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3260 u125 125) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z949 u84 84) u91 91) u115 115),Z3948,(R (R (R Z949 u84 84) u91 91) u115 115),(R (R (R Z949 u84 84) u91 91) u115 115)⟩,(R u65 Z1670 65),(R Z2406 u48 48)⟩,⟨⟨(R u1 Z382 1),Z3515,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1124 7),(R Z4032 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1839,(R Z2593 u122 122)⟩,⟨⟨Z575,Z3694,Z575,Z575⟩,⟨(R Z1320 u122 122),Z4149,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1973 7),Z2777⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,Z2265,Z2892⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3339,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3972,Z1019,Z1019⟩,Z1707,(R u112 Z2474 112)⟩,⟨⟨Z427,Z3569,Z427,Z427⟩,⟨Z1170,Z4054,Z1170,Z1170⟩,Z1869,(R (R Z2696 u84 84) u115 115)⟩,⟨⟨Z610,Z3737,Z610,Z610⟩,Z1377,Z2011,Z2797⟩,⟨⟨(R u112 (R u96 Z784 96) 112),Z3883,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,(R u96 Z1520 96),Z2307,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3390,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1054 u69 69),Z3988,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1742,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z463,Z3602,Z463,Z463⟩,⟨(R u57 Z1231 57),(R Z4076 u91 91),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1901 u69 69),Z2729⟩,⟨⟨(R u6 Z647 6),Z3782,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,(R u121 Z2107 121),(R u51 Z2817 51)⟩,⟨⟨(R u65 Z835 65),Z3908,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1562 96),Z2337,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3936,Z896,Z896⟩,(R (R u96 Z1636 96) u128 128),(R u112 Z2371 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3469,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4016,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1812,Z2570⟩,⟨⟨Z527,Z3658,Z527,Z527⟩,⟨(R Z1294 u58 58),Z4118,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1946 70),Z2759⟩,⟨⟨(R u7 Z695 7),Z3829,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R Z2169 u122 122),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z956,Z3952,Z956,Z956⟩,(R u65 Z1681 65),(R u112 Z2416 112)⟩,⟨⟨(R u65 Z399 65),Z3524,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),(R Z4037 u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1846,(R u51 Z2613 51)⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,⟨Z1327,Z4158,Z1327,Z1327⟩,(R u7 Z1978 7),Z2783⟩,⟨⟨(R u71 Z732 71),Z3866,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1505 u32 32),Z2269,Z2901⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3353,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1031,Z3976,Z1031,Z1031⟩,Z1718,(R u112 Z2483 112)⟩,⟨⟨Z434,Z3575,Z434,Z434⟩,⟨(R Z1189 u32 32),Z4060,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1878 u5 5),Z2700⟩,⟨⟨Z618,Z3745,Z618,Z618⟩,Z1384,(R Z2035 u48 48),Z2803⟩,⟨⟨(R u1 Z802 1),Z3896,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,Z2315,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3413,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z3994,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1746,(R u121 Z2522 121)⟩,⟨⟨Z471,Z3610,Z471,Z471⟩,⟨Z1237,Z4083,Z1237,Z1237⟩,(R u6 Z1909 6),Z2736⟩,⟨⟨(R u6 Z653 6),Z3787,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1433,Z2135,Z2821⟩,⟨⟨Z847,Z3912,Z847,Z847⟩,(R u96 Z1570 96),(R Z2351 u48 48),(R Z3102 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3921,Z860,Z860⟩,(R u96 Z1615 96),(R u112 Z2358 112)⟩,⟨⟨(R u71 Z302 71),Z3427,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4005,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u51 Z1752 51),Z2541⟩,⟨⟨(R u43 Z478 43),Z3629,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u121 Z1261 121),Z4089,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1920 6),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3803,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1452 u61 61),(R (R Z2143 u44 44) u58 58),Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z3941,Z903,Z903⟩,(R u1 Z1644 1),(R u43 Z2393 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3495,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4023,Z1105,Z1105⟩,(R (R Z1825 u44 44) u52 52),Z2580⟩,⟨⟨(R Z550 u44 44),Z3668,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1301,Z4133,Z1301,Z1301⟩,Z1952,Z2765⟩,⟨⟨(R u7 Z704 7),Z3839,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),(R (R (R u43 Z2195 43) u44 44) u59 59),(R Z2882 u52 52)⟩⟩,⟨⟨⟨Z161,Z3325,Z161,Z161⟩,⟨(R Z973 u52 52),Z3961,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1694,(R u112 Z2462 112)⟩,⟨⟨(R u65 Z409 65),Z3547,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1150 71),(R Z4045 u84 84),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1851,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z593,Z3718,Z593,Z593⟩,⟨Z1339,Z4163,Z1339,Z1339⟩,(R u71 Z1994 71),Z2788⟩,⟨⟨(R u112 Z769 112),Z3876,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1512,(R (R Z2297 u41 41) u61 61),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3378,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,(R Z3981 u84 84),Z1039,Z1039⟩,Z1725,Z2488⟩,⟨⟨Z450,Z3583,Z450,Z450⟩,⟨(R Z1212 u84 84),(R Z4066 u91 91),(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1884,Z2713⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R u112 Z2048 112),Z2808⟩,⟨⟨(R u1 Z811 1),Z3901,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1547,(R Z2326 u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3204,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3929,Z876,Z876⟩,(R u96 Z1621 96),Z2362⟩,⟨⟨(R u71 Z310 71),Z3437,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z4009,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,Z2560⟩,⟨⟨(R u43 Z490 43),Z3637,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨Z1275,Z4108,Z1275,Z1275⟩,(R u6 Z1925 6),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2158,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3257,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u51 Z916 51),(R Z3945 u84 84),(R u51 Z916 51),(R u51 Z916 51)⟩,(R u1 Z1656 1),Z2398⟩,⟨⟨(R u1 Z373 1),Z3510,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4029,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1836,(R Z2589 u122 122)⟩,⟨⟨Z566,Z3684,Z566,Z566⟩,⟨(R Z1317 u122 122),Z4138,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1967 7),Z2770⟩,⟨⟨(R u71 Z720 71),Z3858,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1487,(R u112 Z2262 112),Z2888⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3333,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z977 u52 52),Z3969,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1701,(R u112 Z2468 112)⟩,⟨⟨Z421,Z3564,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4049,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1860,Z2690⟩,⟨⟨(R Z602 u5 5),Z3724,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1347 u59 59),Z4167,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2003 71),Z2793⟩,⟨⟨(R u96 Z777 96),Z3880,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1517,Z2303,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3385,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,(R Z3985 u91 91),Z1048,Z1048⟩,Z1733,(R u57 Z2497 57)⟩,⟨⟨Z457,Z3596,Z457,Z457⟩,⟨(R u57 Z1225 57),(R Z4073 u91 91),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3776,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,(R u121 Z2096 121),(R u51 Z2813 51)⟩,⟨⟨(R u65 Z828 65),(R Z3905 u84 84),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1553,Z2334,Z3086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3208 u125 125) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z892 u84 84),Z3933,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u96 Z1630 96),(R u112 Z2367 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3445,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4013,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1799,(R Z2566 u58 58)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3653,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨(R Z1291 u58 58),Z4112,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1940 70),Z2756⟩,⟨⟨Z686,Z3826,Z686,Z686⟩,Z1462,(R Z2166 u122 122),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3261 u125 125) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,(R Z3949 u91 91),Z952,Z952⟩,(R u65 Z1673 65),(R u112 Z2410 112)⟩,⟨⟨(R u1 Z385 1),Z3517,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1126 7),(R (R Z4033 u84 84) u91 91),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1841,(R u51 Z2606 51)⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,⟨(R Z1321 u122 122),Z4150,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1974 7),Z2780⟩,⟨⟨(R u71 Z727 71),Z3862,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1499,(R u112 Z2266 112),Z2895⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3341,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z3973,Z1022,Z1022⟩,Z1710,(R u112 Z2476 112)⟩,⟨⟨Z428,Z3570,Z428,Z428⟩,⟨Z1176,Z4056,Z1176,Z1176⟩,(R Z1874 u5 5),(R (R Z2697 u84 84) u115 115)⟩,⟨⟨Z612,Z3739,Z612,Z612⟩,Z1378,Z2017,Z2800⟩,⟨⟨Z792,Z3884,Z792,Z792⟩,(R u96 Z1522 96),Z2309,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3403,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z3991,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1743,(R u57 Z2505 57)⟩,⟨⟨Z466,Z3603,Z466,Z466⟩,⟨(R u57 Z1232 57),Z4078,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1902 u69 69),Z2730⟩,⟨⟨(R u6 Z648 6),Z3783,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1429,(R u121 Z2109 121),(R u51 Z2818 51)⟩,⟨⟨(R u65 Z837 65),(R Z3909 u91 91),(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1563 96),Z2339,(R (R Z3099 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3231,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z897 u84 84),Z3937,(R Z897 u84 84),(R Z897 u84 84)⟩,(R (R u96 Z1637 96) u128 128),Z2372⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3470,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),(R Z4017 u91 91),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R (R Z1820 u44 44) u52 52),Z2571⟩,⟨⟨Z529,Z3660,Z529,Z529⟩,⟨(R Z1295 u58 58),Z4119,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1947 70),Z2760⟩,⟨⟨(R u7 Z697 7),Z3830,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,(R u43 Z2188 43),Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z959,Z3955,Z959,Z959⟩,(R u65 Z1682 65),(R u112 Z2418 112)⟩,⟨⟨(R u65 Z402 65),Z3525,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1139 71),(R Z4039 u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1847,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z580,Z3712,Z580,Z580⟩,⟨Z1330,Z4159,Z1330,Z1330⟩,Z1979,Z2784⟩,⟨⟨Z735,Z3868,Z735,Z735⟩,(R u96 Z1508 96),(R Z2273 u107 107),Z2904⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3372,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z3977,Z1032,Z1032⟩,Z1720,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z437,Z3577,Z437,Z437⟩,⟨(R u96 Z1191 96),Z4061,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1879,Z2703⟩,⟨⟨Z619,Z3746,Z619,Z619⟩,Z1385,Z2038,Z2804⟩,⟨⟨(R u1 Z804 1),Z3897,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1532,Z2317,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3415,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z3997,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1747,(R u121 Z2523 121)⟩,⟨⟨Z472,Z3611,Z472,Z472⟩,⟨(R u121 Z1249 121),Z4085,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1912 6),Z2738⟩,⟨⟨Z656,Z3789,Z656,Z656⟩,Z1434,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u51 Z2823 51)⟩,⟨⟨Z849,Z3915,Z849,Z849⟩,Z1575,(R Z2352 u48 48),(R (R Z3104 u122 122) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462036 ok2462036)
